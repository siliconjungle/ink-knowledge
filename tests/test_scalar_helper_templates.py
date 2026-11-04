"""Generic templates must carry captured scalar helper definitions, too."""
import copy,json,os,subprocess,tempfile,unittest
from pathlib import Path
from ink_knowledge import Store,canonical,identity
from ink_knowledge.law_templates import generate
from ink_knowledge.proposal_views import ProposalViews
from ink_planner.semantic_search import match
from producers.pipeline_templates import templates

ROOT=Path(__file__).resolve().parents[2]
COMPILER=Path(os.environ.get('INK_COMPILER',ROOT/'target/debug/ink'))


class ScalarHelperTemplates(unittest.TestCase):
 def test_ordered_left_fold_captured_scalar_helper_and_forged_result(self):
  with tempfile.TemporaryDirectory()as temporary:
   directory=Path(temporary)
   source=directory/'model.ink'
   source.write_text('''module ScalarHelpers;
fn lookup(table:List<f32>,index:u32)->f32{return table.at_or(index,0.0);}
fn kernel(table:List<f32>,ids:List<u32>,seed:f32)->f32{
 let total=foldl(ids.map(fn(i)=>lookup(table,i)),seed,fn(value)=>fn(acc)=>acc+value);
 return total/1.0;
}''')
   def invoke(*args):
    result=subprocess.run([str(COMPILER),*map(str,args)],capture_output=True,text=True)
    self.assertEqual(result.returncode,0,result.stderr);return result
   core=directory/'core.json';semantic=directory/'semantic.json'
   invoke('emit-core',source,'-o',core);invoke('emit-semantic',core,'--core','-o',semantic)
   subject=json.loads(semantic.read_text());program=json.loads(core.read_text())
   row=next(r for r in templates()if r['name']=='foldl-map')
   store=Store.publish(directory/'store',[row['object']])
   objects,_=generate(store,subject,program)
   candidates=[(ident,obj)for ident,obj in objects.items()if obj['payload']['from']==subject['functions']['kernel']]
   self.assertEqual(len(candidates),1)
   ident,obj=candidates[0]
   self.assertIn('definition_context',obj['payload'])
   arguments={};self.assertTrue(match(obj['payload']['from'],subject['functions']['kernel'],obj['payload']['params'],arguments))
   package=dict(schema=1,semantics='ink-evidence-v1',input_core_sha256=subject['input_core_sha256'],
      knowledge=ProposalViews(store,objects,directory/'views').bundle([ident]),
      applications=[dict(function='kernel',path=[],law=ident,arguments=arguments,premises=[])])
   selection=directory/'selection.json';selection.write_bytes(canonical(package))
   invoke('check-selection',core,selection)
   for mode,args in [('literal',[]),('fused',['--selection',selection])]:
    invoke('build',source,*args,'--target','javascript','-o',directory/(mode+'.mjs'))
   # An ordered left fold produces 3 here; a reversed/reassociated sum gives
   # a different result. Include empty/repeated/out-of-range source cases.
   script=directory/'check.mjs'
   script.write_text('''import * as a from './literal.mjs';import * as b from './fused.mjs';
const inputs=[[[1e20,-1e20,3],[0,1,2],0],[[],[], -0],[[1.25,-2],[1,0,1],4],[[7],[12,0],3]];
for(const args of inputs){const x=a.functions.kernel(...args),y=b.functions.kernel(...args);if(!Object.is(x,y))throw Error('F32 mismatch');}
if(a.functions.kernel(...inputs[0])!==3)throw Error('wrong reduction order');''')
   result=subprocess.run(['node',str(script)],capture_output=True,text=True)
   self.assertEqual(result.returncode,0,result.stderr)
   # Rehashing an incorrect result cannot replace proof admission.
   forged=copy.deepcopy(obj);forged['payload']['to']={'sort':{'Value':'F32'},'node':{'Float':0}}
   bad_objects={**objects,identity(forged):forged}
   bad=directory/'bad.json';bad.write_bytes(canonical(ProposalViews(store,bad_objects,directory/'bad-views').bundle([identity(forged)])))
   result=subprocess.run([str(COMPILER),'knowledge-check',str(core),str(bad)],capture_output=True,text=True)
   self.assertNotEqual(result.returncode,0)
   self.assertNotIn('hash mismatch',result.stderr)


if __name__=='__main__':unittest.main()
