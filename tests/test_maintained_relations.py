import json,os,subprocess,sys,tempfile,unittest
from pathlib import Path
from ink_knowledge import Store
SOURCE='''module automatic_join;
record Row { amount:u64, bucket:u64, on:Bool, }
state Left:Table<u64,Row>=Table.empty();
state Right:Table<u64,Row>=Table.empty();
fn joined(left:List<Row>,right:List<Row>)->u64{return sum(left.filter(fn(a)=>a.on).map(fn(a)=>sum(right.filter(fn(b)=>b.on && a.bucket==b.bucket).map(fn(b)=>a.amount*b.amount+a.bucket*3+b.bucket*7))));}
keep total:u64=joined(Left.values(),Right.values());
query value()->u64 reads(total){return total;}
change put(key:u64,row:Row)->Unit writes(Left){Left.put(key,row);return ();}
'''
class AutomaticIndexes(unittest.TestCase):
    def setUp(self):
        self.compiler=Path(os.environ.get('INK_COMPILER','target/debug/ink')).resolve()
        if not self.compiler.is_file():self.skipTest('requires Ink compiler')
        self.env=dict(os.environ,PYTHONPATH=str(Path(__file__).resolve().parents[1]),INK_COMPILER=str(self.compiler))
    def command(self,*args):return subprocess.run(list(map(str,args)),capture_output=True,text=True,env=self.env,timeout=120)
    def test_registered_recipe_stream_proposes_and_replays_complete_source_plan(self):
        with tempfile.TemporaryDirectory()as temporary:
            root=Path(temporary);source=root/'source.ink';source.write_text(SOURCE);core=root/'core.json'
            result=self.command(self.compiler,'emit-core',source,'-o',core);self.assertEqual(result.returncode,0,result.stderr)
            store=Store.publish(root/'private-knowledge',[])
            context=dict(core=json.loads(core.read_text()),compiler=str(self.compiler),knowledge_root=str(store.root),knowledge_snapshot=store.snapshot_id,candidate_limit=4)
            path=root/'context.json';path.write_text(json.dumps(context));output=root/'recipe.jsonl'
            result=self.command(sys.executable,'-m','ink_knowledge.recipes','--recipe','private-row-index','--stream','--context',path,'-o',output)
            self.assertEqual(result.returncode,0,result.stderr)
            rows=[json.loads(line)for line in output.read_text().splitlines()];self.assertEqual(len(rows),2)
            self.assertEqual(rows[1]['status'],'proposal');step=rows[1]['step'];self.assertEqual(step['kind'],'maintained_relations')
            package=step['package'];self.assertEqual(len(package['projections']),2)
            plan=dict(schema=1,semantics='ink-compiled-plan-v1',input_core_sha256=package['input_core_sha256'],steps=[step]);packet=root/'plan.json';packet.write_text(json.dumps(plan,separators=(',',':')))
            result=self.command(self.compiler,'check-plan',core,packet,'--core','--target','javascript');self.assertEqual(result.returncode,0,result.stderr)
    def test_equal_singleton_behavior_cannot_admit_a_nonlinear_outer_fold(self):
        with tempfile.TemporaryDirectory()as temporary:
            root=Path(temporary);source=root/'source.ink'
            source.write_text(SOURCE.replace('return sum(left.filter','return max_words(left.filter')+'\nfn max_words(xs:List<u64>)->u64{return foldr(xs,0,fn(a)=>fn(best)=>if a>best {a}else{best});}\n')
            checked=self.command(self.compiler,'check',source);self.assertEqual(checked.returncode,0,checked.stderr)
            result=self.command(sys.executable,'-m','producers.maintained_relations',source,'--compiler',self.compiler,'-o',root/'proposal')
            self.assertNotEqual(result.returncode,0,'singleton prefilter must not replace a universal fold proof')
if __name__=='__main__':unittest.main()
