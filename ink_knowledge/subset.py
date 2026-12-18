"""Point membership without opening or creating an index.

The ID prefix is a traversal hint only. An entry is accepted only after
authenticating every node from the pinned root to the containing leaf.
Full validation and publication still use Store.members().
"""
from .store import fields, hash_id, identity


class Paths:
    # A selected path has at most 65 nodes. A small amount of backtracking
    # covers locally split buckets. Do not let a miss scan an entire old tree.
    PROBES = 96

    def __init__(self, store):
        self.store = store
        self.nodes = {}

    def _read(self, digest):
        if digest in self.nodes:
            return self.nodes[digest]
        from .store import read
        hash_id(digest)
        obj = read(self.store.data / 'trees' / (digest + '.json'))
        if identity(obj) != digest or not isinstance(obj, dict) or obj.get('schema') != 1:
            raise ValueError('tree content mismatch')
        if 'entries' in obj:
            fields(obj, ('schema', 'entries'))
            items = obj['entries']
            if not isinstance(items, list) or len(items) > 64:
                raise ValueError('invalid snapshot leaf')
            for item in items:
                hash_id(item)
            if items != sorted(set(items)):
                raise ValueError('invalid snapshot leaf')
        else:
            fields(obj, ('schema', 'left', 'right'))
            hash_id(obj['left'])
            hash_id(obj['right'])
        # Reuse authenticated prefixes within this request only.
        if len(self.nodes) < 4096:
            self.nodes[digest] = obj
        return obj

    def find(self, item):
        hash_id(item)
        prefix = int(item[:16], 16)
        stack = [(self.store.snapshot['root'], [])]
        seen = set()
        while stack and len(seen) < self.PROBES:
            digest, path = stack.pop()
            if digest in seen:
                continue
            seen.add(digest)
            node = self._read(digest)
            if 'entries' in node:
                if item in node['entries']:
                    # Callers may freely mutate returned data.
                    return dict(entries=node['entries'].copy(), path=path[::-1])
                continue
            depth = len(path)
            if depth >= 64:
                raise ValueError('invalid snapshot tree')
            preferred = bool((prefix >> (63 - depth)) & 1)
            for right in (not preferred, preferred):
                child, sibling = ('right', 'left') if right else ('left', 'right')
                stack.append((node[child], path + [dict(sibling=node[sibling], left=right)]))
        return None
