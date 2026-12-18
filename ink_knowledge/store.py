from contextlib import closing, nullcontext, contextmanager
import hashlib
import json
import os
import sqlite3
import tempfile
from pathlib import Path

MAX_VIEW_ENTRIES = 16_384
MAX_VIEW_BYTES = 512_000_000
MAX_ENTRY_BYTES = 16_000_000
SNAPSHOT = 'ink-knowledge-snapshot-v1'
KINDS = {'definition', 'theorem', 'rewrite', 'implementation', 'representation', 'maintenance', 'bridge'}

def canonical(value):
    def check(v,depth=0):
        if depth>128:raise ValueError("canonical object nesting limit")
        if isinstance(v, float): raise ValueError('canonical knowledge uses integer numbers; observations use decimal strings')
        if isinstance(v, int) and not -(1 << 63) <= v < (1 << 64): raise ValueError('integer outside canonical range')
        if isinstance(v, dict):
            if any(not isinstance(k, str) for k in v): raise ValueError('non-string object key')
            for x in v.values(): check(x,depth+1)
        elif isinstance(v, list):
            for x in v: check(x,depth+1)
    check(value)
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()

def identity(value): return hashlib.sha256(canonical(value)).hexdigest()
def hash_id(value):
    if not isinstance(value, str) or len(value) != 64 or any(x not in '0123456789abcdef' for x in value): raise ValueError('invalid content identity')
    return value

def fields(v, names):
    if not isinstance(v, dict) or set(v) != set(names): raise ValueError('invalid object fields')

def operations(term):
    result = set()
    def walk(t):
        if isinstance(t, dict):
            node = t.get('node', {})
            if isinstance(node, dict) and 'Op' in node: result.add(node['Op'][0])
            for key,prefix in [('Binary','binary:'),('Call','call:'),('Method','method:')]:
                v=t.get(key)
                if isinstance(v,list) and v: result.add(prefix+str(v[1] if key=='Method' else v[0]))
                elif isinstance(v,dict) and key=='Binary' and 'op' in v: result.add(prefix+v['op'])
                elif isinstance(v,dict) and key=='Call' and 'function' in v: result.add(prefix+v['function'])
            for x in t.values(): walk(x)
        elif isinstance(t, list):
            for x in t: walk(x)
    walk(term)
    return sorted(result)

def entry(kind, semantics, payload, dependencies=(), *, parameters=None, result=None, effects=(), conditions=()):
    if kind not in KINDS: raise ValueError('unknown entry kind')
    value = dict(schema=1, kind=kind, semantics=semantics, dependencies=sorted(set(dependencies)),
                 interface=dict(parameters=parameters or {}, result=result, operations=operations(payload),
                                effects=sorted(set(effects)), conditions=list(conditions)), payload=payload)
    validate_entry(value)
    return value

def semantic_entry(law):
    payload = {k: v for k, v in law.items() if k not in ('schema', 'semantics', 'dependencies')}
    return entry('rewrite', law['semantics'], payload, law['dependencies'], parameters=law['params'],
                 result=law['from']['sort'], conditions=law['conditions'])

def semantic_entry_identity(law):
    """semantic_entry(law) and its identity, encoding the entry once.

    The same checks run in the same order as semantic_entry followed by
    identity, which encoded the entry twice."""
    payload = {k: v for k, v in law.items() if k not in ('schema', 'semantics', 'dependencies')}
    kind, semantics, dependencies = 'rewrite', law['semantics'], law['dependencies']
    parameters, result, conditions = law['params'], law['from']['sort'], law['conditions']
    value = dict(schema=1, kind=kind, semantics=semantics, dependencies=sorted(set(dependencies)),
                 interface=dict(parameters=parameters or {}, result=result, operations=operations(payload),
                                effects=[], conditions=list(conditions)), payload=payload)
    _entry_fields(value)
    data = canonical(value)
    _entry_size(value, len(data))
    return value, hashlib.sha256(data).hexdigest()

def validate_entry(v):
    _entry_fields(v)
    _entry_size(v,len(canonical(v)))

def _entry_fields(v):
    fields(v, ('schema','kind','semantics','dependencies','interface','payload'))
    if type(v['schema']) is not int or v['schema'] != 1 or v['kind'] not in KINDS or not isinstance(v['semantics'],str) or not v['semantics']: raise ValueError('unsupported entry')
    fields(v['interface'], ('parameters','result','operations','effects','conditions'))
    if not isinstance(v['payload'],dict) or not isinstance(v['interface']['parameters'],dict) or not isinstance(v['interface']['conditions'],list): raise ValueError('invalid entry interface')
    for key in ['operations','effects']:
        a=v['interface'][key]
        if not isinstance(a,list) or any(not isinstance(x,str) for x in a) or a != sorted(set(a)): raise ValueError('invalid interface index')
    dependency_limit=MAX_VIEW_ENTRIES if v['semantics']=='ink-implementation-candidate-v1' else 512 if v['semantics']in ('ink-source-representation-v1','ink-source-representation-v2') else 128
    if not isinstance(v['dependencies'],list) or len(v['dependencies'])>dependency_limit or v['dependencies'] != sorted(set(v['dependencies'])): raise ValueError('dependencies must be unique and sorted')
    for i in v['dependencies']: hash_id(i)
def _entry_size(v,size):
    if size > (MAX_VIEW_BYTES if v['semantics']=='ink-implementation-candidate-v1' else MAX_ENTRY_BYTES): raise ValueError("knowledge object byte limit")

def immutable(path, value):
    data=canonical(value)+b'\n';path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        if path.read_bytes() != data: raise ValueError('immutable object collision')
        return
    # Complete bytes become visible in one no-replace operation. Two creators
    # of the same object may both succeed, but different bytes never overwrite.
    fd,temporary=tempfile.mkstemp(prefix='.ink-object-',dir=path.parent)
    try:
        with os.fdopen(fd,'wb') as output:output.write(data)
        try:os.link(temporary,path)
        except FileExistsError:
            if path.read_bytes()!=data:raise ValueError('immutable object collision')
    finally:
        Path(temporary).unlink(missing_ok=True)

@contextmanager
def _publication_lock(root):
    # A private SQLite write transaction provides an OS-released process lock,
    # including on platforms without flock. It holds no proof/index data and
    # must remain at a stable path; deleting a live lock would split writers.
    directory=Path(root).resolve()/'store';directory.mkdir(parents=True,exist_ok=True)
    with closing(sqlite3.connect(directory/'.publication.sqlite',timeout=60)) as lock:
        lock.execute('BEGIN IMMEDIATE')
        try:yield
        finally:lock.rollback()

def read(path):
    return _read_canonical(path)[0]

def _read_canonical(path):
    with path.open('rb') as f:
        # Size the allocation from the opened descriptor, not the admission
        # ceiling. A second read rejects growth rather than ignoring a suffix.
        size=os.fstat(f.fileno()).st_size
        if size>MAX_VIEW_BYTES+1:raise ValueError('knowledge object byte limit')
        raw=f.read(size+1)
        if len(raw)>size or f.read(1):raise ValueError('knowledge object changed while reading')
    if raw.endswith(b'\n'):raw=raw[:-1]
    if len(raw)>MAX_VIEW_BYTES: raise ValueError('knowledge object byte limit')
    value=json.loads(raw)
    encoded=canonical(value)
    return value,encoded

def discovery_index(store):
    """Read the configured location, preserving the small root-only reader API."""
    path = getattr(store, 'index_path', None)
    return Path(path) if path is not None else Path(store.root) / 'index.sqlite'


class Store:
    def __init__(self, root, snapshot=None, *, index_dir=None):
        self.root=Path(root).resolve(); self.data=self.root/'store'
        self.index_dir = Path(index_dir).resolve() if index_dir is not None else None
        # Scope a caller-selected cache by the canonical store location. Only
        # a rebuild creates directories. Reading a snapshot remains read-only.
        self.index_path = self.root / 'index.sqlite'
        if self.index_dir is not None:
            key = hashlib.sha256(os.fsencode(self.root)).hexdigest()
            self.index_path = self.index_dir / 'ink-knowledge' / key / 'index.sqlite'
        self._generation=None;self._names=None
        if snapshot is not None:
            # An explicit pin always means these exact bytes. Alias lookup is
            # separate and cannot change the pinned membership/proof context.
            self.snapshot=read(Path(snapshot))
        else:
            from .publication import capture
            self._generation,self._names=capture(self.data)
            self.snapshot=self._generation['snapshot']
            if self.snapshot is None:raise FileNotFoundError('knowledge publication absent')
        fields(self.snapshot, ('schema','semantics','root'))
        if self.snapshot['schema'] != 1 or self.snapshot['semantics'] != SNAPSHOT: raise ValueError('unsupported snapshot')
        hash_id(self.snapshot['root']);self.snapshot_id=identity(self.snapshot)
        self._members=None
        self._explicit_snapshot=snapshot is not None
    @property
    def publication_id(self):
        """Identity of captured snapshot AND aliases; explicit pins have none."""
        return identity(self._generation) if self._generation is not None else None
    @property
    def names(self):
        """Captured aliases, never proof authority; callers receive a copy.

        A historical snapshot does not pin aliases. On first alias access capture
        current aliases, restricted to that exact snapshot's members.
        """
        from .publication import capture,load_names
        if self._generation is not None:
            if self._names is None:self._names=load_names(self.data,self._generation)
        elif self._names is None:
            selected,cached=capture(self.data)
            self._names={k:v for k,v in load_names(self.data,selected,cached).items() if v in self.members()}
        return dict(self._names)
    @classmethod
    def is_published(cls, root):
        from .publication import capture
        return capture(Path(root).resolve()/'store')[0]['snapshot'] is not None
    @classmethod
    def recover(cls, root):
        """Restore legacy mirrors from the selected generation under the lock."""
        from .publication import capture,load_names,repair
        with _publication_lock(root):
            data=Path(root).resolve()/'store';selected,cached=capture(data)
            repair(data,selected,load_names(data,selected,cached))
        return selected['snapshot'] is not None
    @classmethod
    def publish(cls, root, objects, names=None, *, leaf_size=64, expected_publication=None):
        if type(leaf_size) is not int or not 1<=leaf_size<=64:raise ValueError('snapshot leaf size')
        with _publication_lock(root):
            root=Path(root);data=root/'store';ids=[]
            if expected_publication is not None:
                from .publication import capture
                hash_id(expected_publication)
                if identity(capture(data)[0])!=expected_publication:
                    raise ValueError('publication changed before replacement')
            for obj in objects:
                validate_entry(obj);i=identity(obj);immutable(data/'objects'/f'{i}.json',obj);ids.append(i)
            ids=sorted(set(ids)); known=set(ids)
            for i in ids:
                if not set(read(data/'objects'/f'{i}.json')['dependencies']) <= known: raise ValueError('dependency absent from snapshot')
            return cls._publish_ids(root,ids,names,leaf_size)
    def extend(self, objects, names=None, *, leaf_size=None):
        """Append to a current publication without reopening old proof bodies.

        Old content references retain their authenticated snapshot membership.
        Objects still authenticate on retrieval and all proofs still replay on
        admission. This operation never creates a checked executable context.
        """
        if self._explicit_snapshot:raise ValueError('extend requires current publication')
        with _publication_lock(self.root):
            members=self.members()
            if leaf_size is None:
                # Preserve an established compact transport topology for wide views.
                # Small publications keep the original 64-entry default.
                leaf_size=2 if len(members)>64 and all(len(w['entries'])<=2 for w in members.values()) else 64
            known=set(members);added=[]
            for obj in objects:
                validate_entry(obj);i=identity(obj)
                immutable(self.data/'objects'/f'{i}.json',obj)
                known.add(i);added.append(obj)
            for obj in added:
                if not set(obj['dependencies'])<=known:raise ValueError('dependency absent from snapshot')
            current=Store(self.root,index_dir=self.index_dir)
            if current.snapshot_id!=self.snapshot_id:raise ValueError('publication changed during extension')
            old_names=current.names
            names={**old_names,**(names or {})}
            if known==set(members) and names==old_names and all(len(w['entries'])<=leaf_size for w in members.values()):
                return self if current.publication_id==self.publication_id else current
            return self._publish_ids(self.root,known,names,leaf_size,self.index_dir)
    @classmethod
    def _publish_ids(cls, root, ids, names, leaf_size, index_dir=None):
        if type(leaf_size) is not int or not 1<=leaf_size<=64:raise ValueError('snapshot leaf size limit')
        # Called only while the public writer holds _publication_lock.
        root=Path(root);data=root/'store';ids=sorted(set(ids))
        # Stable hash-prefix buckets prevent an insertion shifting every later
        # leaf. Topology grows only at powers of two; an oversized bucket splits
        # locally. Nodes and membership witnesses keep the existing contract.
        bits=((max(1,len(ids))-1)//leaf_size).bit_length()
        buckets=[[] for _ in range(1<<bits)]
        for i in ids:buckets[int(i[:16],16)>>(64-bits) if bits else 0].append(i)
        constructed={}
        def node(value):
            i=identity(value);immutable(data/'trees'/f'{i}.json',value);constructed[i]=value;return i
        def leaf(items):
            if len(items)<=leaf_size:return node(dict(schema=1,entries=items))
            middle=len(items)//2
            return node(dict(schema=1,left=leaf(items[:middle]),right=leaf(items[middle:])))
        nodes=[leaf(items) for items in buckets]
        while len(nodes)>1:
            nodes=[node(dict(schema=1,left=nodes[at],right=nodes[at+1])) for at in range(0,len(nodes),2)]
        snapshot=dict(schema=1,semantics=SNAPSHOT,root=nodes[0]);sid=identity(snapshot)
        immutable(data/'snapshots'/f'{sid}.json',snapshot)
        from .publication import commit
        commit(data,snapshot,names or {})
        result=cls(root,index_dir=index_dir)
        # These exact nodes were constructed, hashed and collision-checked above.
        # Reuse them for immediate indexing; later Store instances read/authenticate
        # canonical files afresh, and exported objects/proofs still replay.
        result._constructed_trees=constructed
        result.members()
        del result._constructed_trees
        return result
    def members(self):
        if self._members is not None:return self._members
        members={};active=set()
        def walk(i,path,depth):
            if depth>64 or i in active:raise ValueError('invalid snapshot tree')
            active.add(i);hash_id(i)
            constructed=getattr(self,'_constructed_trees',None)
            node=constructed[i] if constructed is not None else read(self.data/'trees'/f'{i}.json')
            if identity(node)!=i or node['schema']!=1:raise ValueError('tree content mismatch')
            if 'entries' in node:
                fields(node,('schema','entries'));entries=node['entries']
                if len(entries)>64 or entries!=sorted(set(entries)):raise ValueError('invalid snapshot leaf')
                witness=dict(entries=entries,path=list(reversed(path)))
                for item in entries:
                    hash_id(item)
                    if item in members:raise ValueError('duplicate snapshot member')
                    members[item]=witness
            else:
                fields(node,('schema','left','right'))
                walk(node['left'],path+[dict(sibling=node['right'],left=False)],depth+1)
                if node['right']!=node['left']:walk(node['right'],path+[dict(sibling=node['left'],left=True)],depth+1)
            active.remove(i)
        walk(self.snapshot['root'],[],0);self._members=members;return members
    def _tree_witness(self, i, paths, *, sparse=False):
        if self._members is None or sparse:
            witness = paths.find(i)
            if witness is not None:
                return witness
            if sparse:
                raise ValueError('entry absent or outside bounded snapshot lookup')
        # Preserve complete lookup on unpartitioned historical snapshots.
        if i not in self.members():raise ValueError('entry absent from pinned snapshot')
        return self.members()[i]
    def witness(self,i):
        from .subset import Paths
        hash_id(i)
        index=self.index_path
        if self._members is not None or not index.exists():
            return self._tree_witness(i,Paths(self))
        with closing(sqlite3.connect(index.as_uri()+'?mode=ro',uri=True)) as db:
            if not db.execute('SELECT 1 FROM snapshots WHERE id=?',(self.snapshot_id,)).fetchone():
                return self._tree_witness(i,Paths(self))
            return self._indexed_witness(i,db)
    def _indexed_witness(self,i,db,verified=None):
        try:row=db.execute('SELECT w.witness FROM members m JOIN witnesses w ON w.id=m.witness_id WHERE m.snapshot_id=? AND m.entry_id=?',(self.snapshot_id,i)).fetchone()
        except sqlite3.OperationalError:
            # Read-only compatibility for a disposable v1 index. Refresh migrates
            # it; canonical publication/proof formats are unchanged.
            row=db.execute('SELECT witness FROM members WHERE snapshot_id=? AND entry_id=?',(self.snapshot_id,i)).fetchone()
        if row is None:raise ValueError('entry absent from indexed snapshot; rebuild index')
        w=json.loads(row[0])
        # Only identical proof bytes may share authentication within one export.
        # Every requested ID must still occur in that authenticated leaf.
        if verified is not None and row[0] in verified:
            if i not in w['entries']:raise ValueError('invalid indexed membership proof')
            return w
        fields(w,('entries','path'))
        if len(w['entries'])>64 or w['entries']!=sorted(set(w['entries'])) or i not in w['entries'] or len(w['path'])>64:raise ValueError('invalid indexed membership proof')
        for x in w['entries']:hash_id(x)
        node=identity(dict(schema=1,entries=w['entries']))
        for step in w['path']:
            fields(step,('sibling','left'));hash_id(step['sibling'])
            if not isinstance(step['left'],bool):raise ValueError('invalid membership direction')
            node=identity(dict(schema=1,left=step['sibling'] if step['left'] else node,right=node if step['left'] else step['sibling']))
        if node!=self.snapshot['root']:raise ValueError('indexed membership does not match pinned snapshot')
        if verified is not None:verified.add(row[0])
        return w
    def object(self, i):
        hash_id(i)
        self.witness(i)
        return self._read_object(i)
    def _read_object(self,i,pack_db=None):
        # Parse, validate canonical values, and serialize once. The exact same
        # bytes establish the size limit and content identity; no cached receipt
        # or unverified on-disk hash substitutes for either check.
        hash_id(i)
        from .object_pack import read as read_object
        obj,encoded=read_object(self,i,pack_db)
        _entry_fields(obj);_entry_size(obj,len(encoded))
        if hashlib.sha256(encoded).hexdigest()!=i:raise ValueError('entry content mismatch')
        return obj
    def bundle(self, roots, *, sparse=False):
        """Export selected dependencies. Sparse mode never opens the discovery
        index or falls back to enumerating the entire membership tree."""
        from .subset import Paths
        paths = Paths(self)
        roots=sorted(set(roots));objects={};active=set();membership={};verified=set()
        index=self.index_path
        indexed=not sparse and bool(roots) and self._members is None and index.exists()
        from .object_pack import reader as pack_reader
        with pack_reader(self) as pack_db, closing(sqlite3.connect(index.as_uri()+'?mode=ro',uri=True)) if indexed else nullcontext(None) as db:
            # Keep one SQLite read snapshot even if another process rebuilds or
            # writes the disposable index during traversal.
            if db is not None:db.execute('BEGIN')
            proof_db=db
            if db is not None and not db.execute('SELECT 1 FROM snapshots WHERE id=?',(self.snapshot_id,)).fetchone():
                proof_db=None
            object_bytes=0
            for root in roots:
                pending=[(root,False)]
                staged={}
                while pending:
                    i,leaving=pending.pop()
                    if leaving:
                        active.remove(i);objects[i]=staged.pop(i)
                        continue
                    if i in objects:continue
                    if i in active or len(objects)+len(active)>=MAX_VIEW_ENTRIES:
                        raise ValueError('active dependency closure limit')
                    hash_id(i);active.add(i)
                    membership[i]=self._indexed_witness(i,proof_db,verified) if proof_db is not None else self._tree_witness(i,paths,sparse=sparse)
                    obj=self._read_object(i,pack_db) if pack_db is not None else self._read_object(i)
                    object_bytes+=len(canonical(obj))
                    if object_bytes>MAX_VIEW_BYTES:raise ValueError('active dependency byte limit')
                    staged[i]=obj;pending.append((i,True))
                    pending.extend((d,False)for d in reversed(obj['dependencies']))
        result=dict(schema=1,snapshot=self.snapshot,roots=roots,objects=dict(sorted(objects.items())),
                    membership={i:membership[i] for i in sorted(objects)})
        encoded=canonical(result)
        if len(encoded)>MAX_VIEW_BYTES:raise ValueError('active dependency byte limit: '+str(len(encoded)))
        return result
    def rebuild(self, *, compact=False):
        target=self.index_path
        target.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        fd,tmp=tempfile.mkstemp(prefix='.ink-index-',dir=target.parent);os.close(fd)
        try:
            with closing(sqlite3.connect(tmp,uri=True)) as db, db:
                schema = Path(__file__).with_name("index.sql").read_text()
                if compact:
                    # Only the four named composite-key projections are
                    # eligible. Nullable columns on other tables stay intact.
                    schema = schema.replace("/*compact-key*/", ", WITHOUT ROWID")
                db.executescript(schema)
                from .template_index import SCHEMA as template_schema, insert as insert_template
                db.executescript(template_schema)
                from .family_evidence import SCHEMA as attribution_schema, insert as insert_attribution
                db.executescript(attribution_schema)
                from .published_bindings import ensure_schema as binding_schema, insert as insert_binding
                binding_schema(db)

                db.execute('INSERT INTO snapshots(id,root) VALUES(?,?)',(self.snapshot_id,self.snapshot['root']))
                objects=self.members();witness_cache={}
                from .index_cache import member as index_member
                for i in objects:
                    obj=self.object(i)
                    iface=obj['interface'];encode=lambda x:canonical(x).decode()
                    db.execute('INSERT INTO entries VALUES(?,?,?,?,?,?)',(i,obj['kind'],obj['semantics'],encode(iface['result']),encode(iface['parameters']),encode(iface['conditions'])))
                    from .pattern_index import insert as insert_pattern
                    insert_pattern(db,i,obj)
                    insert_template(db,i,obj)
                    insert_binding(db,i,obj)
                    index_member(db,self.snapshot_id,i,self.members()[i],witness_cache)
                    db.execute('INSERT INTO types VALUES(?,?,?,?)',(i,'result','',encode(iface['result'])))
                    db.executemany('INSERT INTO types VALUES(?,?,?,?)',[(i,'parameter',n,encode(t)) for n,t in iface['parameters'].items()])
                    db.executemany('INSERT INTO applicability VALUES(?,?,?)',[(i,n,encode(c)) for n,c in enumerate(iface['conditions'])])
                    db.executemany('INSERT INTO operations VALUES(?,?)',[(i,x) for x in iface['operations']]);db.executemany('INSERT INTO effects VALUES(?,?)',[(i,x) for x in iface['effects']])
                    db.executemany('INSERT INTO dependencies VALUES(?,?)',[(i,d) for d in obj['dependencies']])
                for name,i in self.names.items():
                    if i in objects:db.execute('INSERT INTO names VALUES(?,?)',(name,i))
                for p in sorted((self.data/'observations').glob('*.json')):
                    obj=read(p);self.validate_observation(obj)
                    if identity(obj)!=p.stem:raise ValueError('observation content mismatch')
                    db.execute('INSERT INTO observations VALUES(?,?,?,?,?,?)',(p.stem,obj['program'],obj['plan'],canonical(obj['target']).decode(),canonical(obj['workload']).decode(),canonical(obj['metrics']).decode()))
                    insert_attribution(db,p.stem,obj)
            os.replace(tmp,target)
        finally:
            if Path(tmp).exists():Path(tmp).unlink()
        return len(objects)
    def ensure_index(self):
        """Reuse a complete pinned discovery cache without rewriting all rows.

        This is a scheduling hint, never proof admission. Missing/legacy snapshots
        still refresh atomically; canonical objects and witnesses authenticate on
        export. Rebuild/refresh remain the explicit audit and repair operations.
        """
        index=self.index_path
        if index.exists():
            try:
                with closing(sqlite3.connect(index.as_uri()+'?mode=ro',uri=True))as db:
                    tables={r[0]for r in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
                    columns={r[1]for r in db.execute('PRAGMA table_info(members)')}
                    from .index_cache import INDEXES
                    indexes={r[0]for r in db.execute("SELECT name FROM sqlite_master WHERE type='index'")}
                    if {'published_bindings_v1','snapshots','entries','members','witnesses','pattern_roots','pattern_targets','template_heads','template_tokens','observations','observation_entries','observation_attribution'}<=tables and 'witness_id'in columns and set(INDEXES)<=indexes and 'published_binding_lookup_v1'in indexes:
                        found=db.execute('SELECT root FROM snapshots WHERE id=?',(self.snapshot_id,)).fetchone()
                        if found and found[0]==self.snapshot['root']:
                            from .index_cache import touch
                            touch(index,self.snapshot_id)
                            return False
            except sqlite3.DatabaseError:pass
        self.refresh_index();return True

    def refresh_index(self):
        """Refresh modern disposable caches in one atomic SQLite transaction.

        Historical pins remain concurrent read snapshots. Modern schemas need
        no whole-database backup; legacy migration still publishes a replacement.
        Every exported object/witness authenticates independently of this cache.
        """
        target=self.index_path
        if not target.exists():return self.rebuild()
        with closing(sqlite3.connect(target.as_uri()+'?mode=rw',uri=True))as db:
            tables={r[0]for r in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            columns={r[1]for r in db.execute('PRAGMA table_info(members)')}
            from .index_cache import INDEXES
            indexes={r[0]for r in db.execute("SELECT name FROM sqlite_master WHERE type='index'")}
            modern={'snapshots','entries','members','witnesses','pattern_roots','pattern_targets','template_heads','template_tokens','observations','observation_entries','observation_attribution'}<=tables and 'witness_id'in columns
            if modern:
                db.execute('PRAGMA foreign_keys=ON')
                with db:return self._refresh_rows(db)
        fd,tmp=tempfile.mkstemp(prefix='.ink-index-',dir=target.parent);os.close(fd)
        try:
            with closing(sqlite3.connect(target.as_uri()+'?mode=ro',uri=True))as source,closing(sqlite3.connect(Path(tmp).as_uri(),uri=True))as db:
                from .index_cache import copy as copy_index
                copy_index(source,target,db);db.execute('PRAGMA foreign_keys=ON')
                from .pattern_index import SCHEMA as pattern_schema
                from .template_index import SCHEMA as template_schema
                from .family_evidence import SCHEMA as attribution_schema
                db.executescript(pattern_schema+template_schema+attribution_schema)
                with db:added=self._refresh_rows(db)
            os.replace(tmp,target)
        finally:
            if Path(tmp).exists():Path(tmp).unlink()
        return added
    def _refresh_rows(self,db):
        from .index_cache import ensure_indexes
        ensure_indexes(db)
        from .published_bindings import ensure_schema as binding_schema, insert as insert_binding, refresh_missing as refresh_bindings
        binding_schema(db)
        from .family_evidence import insert as insert_attribution
        db.execute('INSERT OR IGNORE INTO snapshots(id,root) VALUES(?,?)',(self.snapshot_id,self.snapshot['root']))
        members=self.members();encode=lambda x:canonical(x).decode();witness_cache={}
        from .index_cache import member as index_member,prune as prune_index
        indexed={r[0] for r in db.execute('SELECT id FROM entries')}
        added=0
        for i in members:
            if i not in indexed:
                obj=self._read_object(i);iface=obj['interface'];added+=1
                db.execute('INSERT INTO entries VALUES(?,?,?,?,?,?)',(i,obj['kind'],obj['semantics'],encode(iface['result']),encode(iface['parameters']),encode(iface['conditions'])))
                from .pattern_index import insert as insert_pattern
                insert_pattern(db,i,obj)
                from .template_index import insert as insert_template
                insert_template(db,i,obj)
                insert_binding(db,i,obj)
                db.execute('INSERT INTO types VALUES(?,?,?,?)',(i,'result','',encode(iface['result'])))
                db.executemany('INSERT INTO types VALUES(?,?,?,?)',[(i,'parameter',n,encode(t)) for n,t in iface['parameters'].items()])
                db.executemany('INSERT INTO applicability VALUES(?,?,?)',[(i,n,encode(c)) for n,c in enumerate(iface['conditions'])])
                db.executemany('INSERT INTO operations VALUES(?,?)',[(i,x) for x in iface['operations']])
                db.executemany('INSERT INTO effects VALUES(?,?)',[(i,x) for x in iface['effects']])
                db.executemany('INSERT INTO dependencies VALUES(?,?)',[(i,d) for d in obj['dependencies']])
            index_member(db,self.snapshot_id,i,members[i],witness_cache)
        refresh_bindings(self,db)
        prune_index(db,self.snapshot_id)
        db.execute('DELETE FROM names')
        for name,i in self.names.items():
            if i in members:db.execute('INSERT INTO names VALUES(?,?)',(name,i))
        from .pattern_index import refresh as refresh_patterns
        refresh_patterns(self,db,schema_ready=True)
        from .template_index import refresh as refresh_templates
        refresh_templates(self,db,schema_ready=True)
        for p in sorted((self.data/'observations').glob('*.json')):
            if db.execute('SELECT 1 FROM observations WHERE id=?',(p.stem,)).fetchone():continue
            obj=read(p);self.validate_observation(obj)
            if identity(obj)!=p.stem:raise ValueError('observation content mismatch')
            db.execute('INSERT INTO observations VALUES(?,?,?,?,?,?)',(p.stem,obj['program'],obj['plan'],encode(obj['target']),encode(obj['workload']),encode(obj['metrics'])))
            insert_attribution(db,p.stem,obj)
        from .family_evidence import refresh as refresh_attribution
        refresh_attribution(self,db,schema_ready=True)
        return added
    def _canonical_query(self,kind,semantics,operation,result,effect,parameter_type,condition,after,limit):
        # Explicit immutable pins can coexist with the active disposable index.
        # Authenticate the pinned tree and each candidate object; no index write
        # or switch to a newer snapshot is needed for historical discovery.
        if after is not None:hash_id(after)
        result_key=None if result is None else canonical(result)
        parameter_key=None if parameter_type is None else canonical(parameter_type)
        condition_key=None if condition is None else canonical(condition)
        found=[]
        if limit==0:return found
        for ident in sorted(self.members()):
            if after is not None and ident<=after:continue
            obj=self.object(ident);iface=obj['interface']
            if kind is not None and obj['kind']!=kind:continue
            if semantics is not None and obj['semantics']!=semantics:continue
            if operation is not None and operation not in iface['operations']:continue
            if result_key is not None and canonical(iface['result'])!=result_key:continue
            if effect is not None and effect not in iface['effects']:continue
            if parameter_key is not None and not any(canonical(v)==parameter_key for v in iface['parameters'].values()):continue
            if condition_key is not None and not any(canonical(v)==condition_key for v in iface['conditions']):continue
            found.append(ident)
            if len(found)==limit:break
        return found

    def query(self, *, kind=None, semantics=None, operation=None, result=None, effect=None, parameter_type=None, condition=None, after=None, limit=1024):
        if not isinstance(limit,int) or not 0<=limit<=1024:raise ValueError('query limit')
        accelerator=getattr(self,'_discovery_accelerator',None)
        if accelerator is not None and accelerator.snapshot==self.snapshot_id:
            return accelerator.query(kind=kind,semantics=semantics,operation=operation,result=result,effect=effect,parameter_type=parameter_type,condition=condition,after=after,limit=limit)
        index=self.index_path
        constraints=(kind,semantics,operation,result,effect,parameter_type,condition,after,limit)
        if not index.exists():
            if self._explicit_snapshot:return self._canonical_query(*constraints)
            self.rebuild()
        with closing(sqlite3.connect(index.as_uri()+'?mode=ro',uri=True)) as db:
            if not db.execute('SELECT 1 FROM snapshots WHERE id=?',(self.snapshot_id,)).fetchone():
                return self._canonical_query(*constraints)
            where=['m.snapshot_id=?'];args=[self.snapshot_id]
            for column,value in [('kind',kind),('semantics',semantics),('result',None if result is None else canonical(result).decode())]:
                if value is not None:where.append('e.'+column+'=?');args.append(value)
            for table,column,value in [('operations','operation',operation),('effects','effect',effect)]:
                if value is not None:where.append(f'e.id IN (SELECT entry_id FROM {table} WHERE {column}=?)');args.append(value)
            if parameter_type is not None:
                where.append("e.id IN (SELECT entry_id FROM types WHERE role='parameter' AND type=?)");args.append(canonical(parameter_type).decode())
            if condition is not None:
                where.append('e.id IN (SELECT entry_id FROM applicability WHERE condition=?)');args.append(canonical(condition).decode())
            if after is not None:where.append('e.id>?');args.append(hash_id(after))
            args.append(limit)
            return [r[0] for r in db.execute('SELECT e.id FROM entries e JOIN members m ON m.entry_id=e.id WHERE '+' AND '.join(where)+' ORDER BY e.id LIMIT ?',args)]
    @staticmethod
    def validate_observation(obj):
        fields(obj,('schema','program','entries','plan','target','workload','metrics'))
        if type(obj['schema']) is not int or obj['schema']!=1:raise ValueError('unsupported observation')
        if not isinstance(obj['entries'],list) or len(obj['entries'])>1024 or obj['entries']!=sorted(set(obj['entries'])):raise ValueError('invalid observation entries')
        hash_id(obj['program']);hash_id(obj['plan'])
        for i in obj['entries']:hash_id(i)
        fields(obj['target'],('hardware','driver','toolchain','backend','bridge'))
        fields(obj['workload'],('shape','distribution','concurrency','residency'))
        fields(obj['metrics'],('complete_call_ns','peak_bytes'))
        if any(not isinstance(v,str) or not v for v in obj['target'].values()):raise ValueError('missing target provenance')
        w=obj['workload']
        if not isinstance(w['shape'],(list,dict)) or not isinstance(w['distribution'],(str,dict)) or not w['distribution'] or type(w['concurrency']) is not int or not 1<=w['concurrency']<=65536 or not isinstance(w['residency'],str) or not w['residency']:raise ValueError('invalid workload provenance')
        samples=obj['metrics']['complete_call_ns']
        if not isinstance(samples,list) or not 1<=len(samples)<=256 or any(not isinstance(x,str) or not x.isascii() or not x.isdigit() or len(x)>40 for x in samples):raise ValueError('invalid performance samples')
        peak=obj['metrics']['peak_bytes']
        # Timing-only evidence must not invent a zero-allocation measurement.
        if peak is not None and (type(peak) is not int or peak<0):raise ValueError('invalid memory metric')
        canonical(obj)
    def observe(self,obj):
        self.validate_observation(obj)
        for i in obj['entries']:self.witness(i)
        i=identity(obj);immutable(self.data/'observations'/f'{i}.json',obj)
        index=self.index_path
        if index.exists():
            with closing(sqlite3.connect(index)) as db,db:
                from .family_evidence import SCHEMA as attribution_schema,insert as insert_attribution
                db.executescript(attribution_schema)
                db.execute('INSERT OR IGNORE INTO observations VALUES(?,?,?,?,?,?)',(i,obj['program'],obj['plan'],canonical(obj['target']).decode(),canonical(obj['workload']).decode(),canonical(obj['metrics']).decode()))
                insert_attribution(db,i,obj)
        return i
    def _observation_page(self,program,plans,target,workload,limit=1024,after=None):
        hash_id(program)
        if not 0<=limit<=1024:raise ValueError('observation query limit')
        if after is not None:hash_id(after)
        plans=set(plans)
        if len(plans)>1024:raise ValueError('observation plan limit')
        for p in plans:hash_id(p)
        if not plans or limit==0:return [],None,0
        index=self.index_path
        if not index.exists():self.rebuild()
        with closing(sqlite3.connect(index.as_uri()+'?mode=ro',uri=True)) as db:
            # Filter candidates before limiting; unrelated plans must not exhaust
            # the evidence budget. Old disposable indexes remain query-compatible.
            placeholders=','.join('?' for _ in plans)
            cursor=' AND id>?'if after is not None else''
            values=[program,*sorted(plans),canonical(target).decode(),canonical(workload).decode()]
            if after is not None:values.append(after)
            rows=db.execute(f'SELECT id FROM observations WHERE program_id=? AND plan_id IN ({placeholders}) AND target=? AND workload=?{cursor} ORDER BY id LIMIT ?',values+[limit]).fetchall()
        result=[]
        for (i,) in rows:
            o=read(self.data/'observations'/f'{hash_id(i)}.json');self.validate_observation(o)
            if identity(o)!=i:raise ValueError('observation hash mismatch')
            # The disposable index cannot make incomparable measurements comparable.
            if o['program']==program and o['target']==target and o['workload']==workload and o['plan'] in plans:result.append(o)
        return result,rows[-1][0]if rows else None,len(rows)

    def observations(self,program,plans,target,workload,limit=1024,after=None):
        return self._observation_page(program,plans,target,workload,limit,after)[0]

    def iter_observations(self,program,plans,target,workload,page_size=512):
        """Page evidence independently of candidate/check budgets and SQLite's
        parameter limit. Every returned immutable observation is authenticated."""
        if not 1<=page_size<=1024:raise ValueError('observation page size')
        plans=sorted(set(plans))
        for offset in range(0,len(plans),512):
            group=plans[offset:offset+512];after=None
            while True:
                page,cursor,count=self._observation_page(program,group,target,workload,limit=page_size,after=after)
                yield from page
                if count<page_size:break
                after=cursor
