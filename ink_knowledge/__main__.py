import argparse,json
from pathlib import Path
from .store import Store,canonical
p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True);p.add_argument('--snapshot',type=Path)
p.add_argument('command',choices=['rebuild','query','export','pack']);p.add_argument('--kind');p.add_argument('--semantics');p.add_argument('--operation');p.add_argument('--effect');p.add_argument('--result');p.add_argument('--entries',nargs='*');p.add_argument('-o',type=Path)
p.add_argument('--index-dir',type=Path,help='optional private directory for disposable discovery indexes')
p.add_argument('--sparse',action='store_true',help='export only with bounded authenticated paths, without opening the discovery index')
p.add_argument('--compact',action='store_true',help='rebuild with smaller composite-key tables, trading off lookup speed')
a=p.parse_args()
if a.sparse and a.command!='export':p.error('--sparse requires export')
if a.compact and a.command!='rebuild':p.error('--compact requires rebuild')
s=Store(a.root,a.snapshot,index_dir=a.index_dir)
if a.command=='rebuild':print(json.dumps(dict(snapshot=s.snapshot_id,entries=s.rebuild(compact=a.compact))))
elif a.command=='pack':
 from .object_pack import pack
 print(json.dumps(pack(s)))
elif a.command=='query':print(json.dumps(s.query(kind=a.kind,semantics=a.semantics,operation=a.operation,effect=a.effect,result=json.loads(a.result) if a.result else None)))
else:
 if not a.o:p.error('export requires -o')
 a.o.write_bytes(canonical(s.bundle(a.entries or [],sparse=a.sparse))+b'\n')
