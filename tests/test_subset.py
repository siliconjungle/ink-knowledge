import json
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from ink_knowledge import Store, canonical, entry, identity
from ink_knowledge.store import immutable
from ink_knowledge.subset import Paths


class SubsetTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / 'proofs'
        self.cache = Path(tmp.name) / 'scratch'
        self.base = entry('definition', 'demo', {'v': 'seed'})
        self.child = entry('definition', 'demo', {'v': 'child'}, [identity(self.base)])
        self.key = identity(self.child)
        self.published = Store.publish(self.root, [self.base, self.child])

    def test_sparse_never_uses_index_or_enumerates_even_on_a_miss(self):
        normal = self.published.bundle([self.key])
        (self.root / 'index.sqlite').write_bytes(b'invalid database')
        reader = Store(self.root)
        with patch.object(Store, 'members', side_effect=AssertionError), \
                patch('sqlite3.connect', side_effect=AssertionError):
            self.assertEqual(reader.bundle([self.key], sparse=True), normal)
            self.assertEqual(reader.bundle([], sparse=True)['objects'], {})
            with self.assertRaisesRegex(ValueError, 'absent'):
                reader.bundle(['0' * 64], sparse=True)
        self.assertIsNone(reader._members)
        with self.assertRaises(sqlite3.DatabaseError):
            reader.bundle([self.key])

    def test_current_and_stale_index_missing_pin_read_only_selected_paths(self):
        self.published.rebuild()
        objects = [entry('definition', 'demo', {'index': i}) for i in range(2048)]
        grown = self.published.extend(objects, leaf_size=8)
        complete = grown.members()
        reader = Store(self.root)
        with patch.object(Store, 'members', side_effect=AssertionError):
            before = reader.bundle([self.key])
            self.assertEqual(set(before['objects']), {self.key, identity(self.base)})
            self.assertEqual(reader.witness(self.key), complete[self.key])
            paths = Paths(reader)
            for digest, expected in complete.items():
                self.assertEqual(paths.find(digest), expected)
            self.assertEqual(canonical(before), canonical(reader.bundle([self.key], sparse=True)))
        self.assertIsNone(reader._members)
        (self.root/'index.sqlite').unlink()
        self.assertEqual(reader.bundle([self.key]), before)
        self.assertIsNone(reader._members)

    def test_never_reuses_object_or_tree_authority_across_exports(self):
        reader = Store(self.root)
        known = reader.bundle([self.key])
        tree = self.root / 'store' / 'trees' / (reader.snapshot['root'] + '.json')
        object_file = self.root / 'store' / 'objects' / (identity(self.base) + '.json')
        for file in (tree, object_file):
            preserved = file.read_bytes()
            file.write_text('{}')
            for sparse in (False, True):
                with self.assertRaises(ValueError):
                    reader.bundle([self.key], sparse=sparse)
            file.write_bytes(preserved)
            self.assertEqual(reader.bundle([self.key]), known)

    def test_an_unpartitioned_historical_tree_has_an_explicit_fallback(self):
        published = self.published
        store = published.data
        # Place the desired valid leaf at the opposite end of an old-style
        # layout. Derived membership is authenticated regardless of layout.
        nodes = []
        for i in range(128):
            entries = [identity({'i': i})]
            if i == (0 if int(self.key[0], 16) >= 8 else 127):
                entries = sorted([self.key, identity(self.base)])
            leaf = dict(schema=1, entries=entries)
            immutable(store/'trees'/(identity(leaf)+'.json'), leaf)
            nodes.append(identity(leaf))
        while len(nodes) > 1:
            next_level = []
            for i in range(0, len(nodes), 2):
                branch = dict(schema=1, left=nodes[i], right=nodes[i+1])
                immutable(store/'trees'/(identity(branch)+'.json'), branch)
                next_level.append(identity(branch))
            nodes = next_level
        pin = self.root / 'old.json'
        pin.write_text(json.dumps(dict(published.snapshot, root=nodes[0])))
        reader = Store(self.root, pin)
        with self.assertRaisesRegex(ValueError, 'bounded'):
            reader.bundle([self.key], sparse=True)
        self.assertIsNone(reader._members)
        self.assertEqual(reader.bundle([self.key])['objects'], published.bundle([self.key])['objects'])
        self.assertIsNotNone(reader._members)

    def test_external_index_is_private_to_the_store_and_preserved_on_extension(self):
        a = Store(self.root, index_dir=self.cache)
        reference = self.published.bundle([self.key])
        self.assertEqual(a.bundle([self.key]), reference)
        self.assertFalse(self.cache.exists())
        self.assertEqual(a.rebuild(), 2)
        self.assertTrue(a.index_path.is_relative_to(self.cache.resolve()))
        other = Store(self.root.parent/'another', self.root/'store/snapshot.json', index_dir=self.cache)
        self.assertNotEqual(a.index_path, other.index_path)
        self.assertFalse(other.index_path.exists())
        self.assertFalse(a.ensure_index())
        grown = a.extend([entry('definition', 'demo', {'v': 'new'})])
        self.assertEqual(grown.index_path, a.index_path)
        self.assertTrue(grown.ensure_index())
        self.assertEqual(len(grown.query()), 3)
        self.assertEqual(len(a.query()), 2)
        self.assertEqual(a.bundle([self.key]), reference)
        self.assertFalse((self.root/'index.sqlite').exists())
        self.assertEqual(list(a.index_path.parent.glob('.ink-index-*')), [])
        with closing(sqlite3.connect(a.index_path)) as db:
            self.assertEqual(list(db.execute('PRAGMA foreign_key_check')), [])
            self.assertEqual(db.execute('PRAGMA integrity_check').fetchone(), ('ok',))

    def test_cli_sparse_and_separate_rebuild(self):
        exe = [sys.executable, '-m', 'ink_knowledge', '--root', str(self.root),
               '--index-dir', str(self.cache)]
        out = self.root.parent/'bundle.json'
        subprocess.run(exe + ['export', '--sparse', '--entries', self.key, '-o', str(out)], check=True)
        self.assertEqual(out.read_bytes(), canonical(self.published.bundle([self.key])) + b'\n')
        self.assertFalse(self.cache.exists())
        result = subprocess.check_output(exe + ['rebuild'])
        self.assertEqual(json.loads(result)['entries'], 2)
        self.assertFalse((self.root/'index.sqlite').exists())
        self.assertTrue(Store(self.root, index_dir=self.cache).index_path.exists())
        result = subprocess.run(exe + ['rebuild', '--sparse'], capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b'--sparse requires export', result.stderr)

    def test_compact_is_an_explicit_physical_choice_only(self):
        reader = Store(self.root, index_dir=self.cache)
        expected = self.published.bundle([self.key])
        for compact in (False, True, False):
            self.assertEqual(reader.rebuild(compact=compact), 2)
            with closing(sqlite3.connect(reader.index_path)) as db:
                tables = {row[1] for row in db.execute('PRAGMA table_list') if row[4]}
                self.assertEqual(tables, {'dependencies', 'operations', 'effects', 'applicability'}
                                 if compact else set())
                self.assertEqual(list(db.execute('PRAGMA foreign_key_check')), [])
            fresh = Store(self.root, index_dir=self.cache)
            self.assertEqual(fresh.bundle([self.key]), expected)
            self.assertEqual(fresh.query(), sorted(expected['objects']))
            self.assertFalse(fresh.ensure_index())
        reader.rebuild(compact=True)
        grown = reader.extend([entry('definition', 'demo', {'v': 'next'}, [self.key])])
        self.assertEqual(grown.refresh_index(), 1)
        self.assertEqual(len(grown.query()), 3)
