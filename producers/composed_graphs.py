"""Explicit checked-plan proposals for eager composed word-fold consumers."""
import argparse,json,subprocess
from pathlib import Path
from producers.representations import generate


def produce(compiler,source,output,query):
    output=Path(output);output.mkdir(parents=True,exist_ok=True)
    model_path=output/'model.json'
    subprocess.run([str(compiler),'emit-action-model',str(source),'-o',str(model_path)],check=True,capture_output=True)
    model=json.loads(model_path.read_text())
    result=generate(model,output/'database',cache_query=query,preserve_cache=True,composed_query=True)
    for index,request in enumerate(result['requests']):
        path=output/('request-'+str(index)+'.json')
        path.write_text(json.dumps(request,separators=(',',':'))+'\n')
        checked=subprocess.run([str(compiler),'check-representation',str(source),str(path)],capture_output=True,text=True)
        if checked.returncode:raise ValueError(checked.stderr[:2000])
        receipt=json.loads(checked.stdout)
        if receipt['status']!='checked'or receipt['source']!=model['source']or receipt['representation']!=request['representation']:
            raise ValueError('composed graph checker receipt mismatch')
    (output/'migration.json').write_text(json.dumps(result['migration'],separators=(',',':'))+'\n')
    (output/'graph.json').write_text(json.dumps(result['composed_graph'],indent=2)+'\n')
    return result['composed_graph']


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path);parser.add_argument('--compiler',type=Path,required=True)
    parser.add_argument('--query',required=True);parser.add_argument('-o','--output',type=Path,required=True)
    args=parser.parse_args();print(json.dumps(produce(args.compiler.resolve(),args.source.resolve(),args.output.resolve(),args.query)))
