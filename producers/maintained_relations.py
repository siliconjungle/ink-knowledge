"""Untrusted indexed-word-join candidates; every equation is replayed by core.

An explicit scalar callback specification supplies a candidate, never source facts.
The core independently binds source effects, exact callback carriers and meanings.
"""
import argparse,json,os,subprocess
from pathlib import Path
from ink_knowledge import Store,identity
from ink_knowledge.store import entry
from producers.representations import refs
from producers.action_replacement import var,call,cons,trans,convert
from producers.point_delta import normal,sub,match,binary,choice,replace
from producers.join_delta import Proofs

ZERO={'U64':0}
def generate(source,spec,compiler,directory,core=False):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    compiler=str(Path(compiler).resolve());os.environ['INK_COMPILER']=compiler
    mode=['--core']if core else[]
    exported=directory/'subjects.json'
    subprocess.run([compiler,'emit-relational-subjects',str(source),'-o',str(exported),*mode],check=True,capture_output=True)
    subjects=json.loads(exported.read_text());objects=dict(subjects['objects'])
    selected=[s for s in subjects['subjects']if s['name']==spec['name']and s['site']==spec['site']]
    if len(selected)!=1:raise ValueError('source observation unavailable')
    s=selected[0];carriers={i for i,o in objects.items()if 'Datatype'in o['payload'].get('declaration',{})}
    def add(decl,extra=()):
        payload={'declaration':decl};body=next(iter(decl.values()))
        obj=entry('theorem'if'Theorem'in decl else'definition','first-order-inductive-equality-v1',payload,refs(payload)|set(extra),parameters=dict(body.get('params',[])),result=body.get('result'),conditions=body.get('conditions',[]))
        key=identity(obj);objects[key]=obj;return key
    def function(params,result,body,recursive=None):return add({'Function':dict(params=params,result=result,body=body,recursive=recursive)})
    def theorem(params,a,z,proof):return add({'Theorem':dict(params=params,conditions=[],**{'from':a,'to':z},proof=proof)},carriers)
    use=lambda t,args:{'Use':dict(theorem=t,arguments=args,premises=[])}
    def induction(variable,a,z,cases):return {'Induction':dict(variable=variable,**{'from':a,'to':z},cases=[dict(bindings=ns,proof=p)for ns,p in cases])}
    nodes=[];payloads=[]
    for side in range(2):
        raw=s['row'][side];datatype=raw.get('Data')
        if datatype is None:raise ValueError('candidate requires flat scalar records')
        constructors=objects[datatype]['payload']['declaration']['Datatype']['constructors']
        if len(constructors)!=1:raise ValueError('candidate row constructors')
        fields=constructors[0]['fields']
        if not 1<=len(fields)<=16 or any(t not in ['U64','Bool']for t in fields):raise ValueError('candidate scalar carriers')
        policy=spec['projections'][side];a,g=policy['active'],policy['group']
        if type(a)is not int or type(g)is not int or not(0<=a<len(fields)and 0<=g<len(fields))or fields[a]!='Bool'or fields[g]!='U64':raise ValueError('candidate active/group field')
        # Identity policy acts on a freshly captured private scalar record.
        names=['field_'+str(i)for i in range(len(fields))]
        project=function([['key','U64'],['row',raw]],raw,var('row'))
        active=function([['key','U64'],['row',raw]],'Bool',match(var('row'),[(names,var(names[a]))]))
        group=function([['key','U64'],['row',raw]],'U64',match(var('row'),[(names,var(names[g]))]))
        nodes.append(dict(table=s['tables'][side],project=project,active=active,group=group));payloads.append(raw)
    left_names=['a'+str(i)for i in range(len(objects[payloads[0]['Data']]['payload']['declaration']['Datatype']['constructors'][0]['fields']))]
    right_names=['b'+str(i)for i in range(len(objects[payloads[1]['Data']]['payload']['declaration']['Datatype']['constructors'][0]['fields']))]
    pair=function([['left_key','U64'],['left',payloads[0]],['right_key','U64'],['right',payloads[1]]],'U64',match(var('left'),[(left_names,match(var('right'),[(right_names,spec['pair'])]))]))
    l,r=nodes;lp,rp=payloads;L,R=s['rows'];ld,rd=L['Data'],R['Data'];nil=[cons(ld,0,[]),cons(rd,0,[])]
    key_equal=binary('==',call(l['group'],[var('left_key'),var('left')]),call(r['group'],[var('right_key'),var('right')]))
    inner_step=function([['left_key','U64'],['left',lp],['right_key','U64'],['right',rp]],'U64',choice(binary('&&',call(r['active'],[var('right_key'),var('right')]),key_equal),call(pair,[var('left_key'),var('left'),var('right_key'),var('right')]),ZERO))
    inner=function([['rows',R],['left_key','U64'],['left',lp]],'U64',match(var('rows'),[([],ZERO),(['key','row','tail'],binary('+',call(inner_step,[var('left_key'),var('left'),var('key'),call(r['project'],[var('key'),var('row')])]),{'SelfCall':[var('tail'),var('left_key'),var('left')]}))]),0)
    outer_step=function([['left_key','U64'],['left',lp],['right',R]],'U64',choice(call(l['active'],[var('left_key'),var('left')]),call(inner,[var('right'),var('left_key'),var('left')]),ZERO))
    outer=function([['rows',L],['right',R]],'U64',match(var('rows'),[([],ZERO),(['key','row','tail'],binary('+',call(outer_step,[var('key'),call(l['project'],[var('key'),var('row')]),var('right')]),{'SelfCall':[var('tail'),var('right')]}))]),0)
    j=dict(name=s['name'],site=s['site'],left=0,right=1,pair=pair,inner_step=inner_step,inner=inner,outer_step=outer_step,outer=outer)
    for side in range(2):
        for replace in [False,True]:
            point=lambda row:call(outer,[cons(ld,1,[var('key'),row,nil[0]]),var('other')])if side==0 else call(outer,[var('other'),cons(rd,1,[var('key'),row,nil[1]])])
            params=[['rows',s['rows'][side]],['target','U64']]+([['new',s['row'][side]]]if replace else[])+[['other',s['rows'][1-side]]]
            recursive=[var('tail'),var('target')]+([var('new')]if replace else[])+[var('other')]
            delta=function(params,'U64',match(var('rows'),[([],ZERO),(['key','row','tail'],binary('+',choice(binary('==',var('target'),var('key')),binary('-',point(var('new'))if replace else ZERO,point(var('row'))),ZERO),{'SelfCall':recursive}))]),0)
            j[('left'if side==0 else'right')+('_replace'if replace else'_remove')]=delta
    proofs=Proofs(objects,lambda d:add(d,carriers if'Theorem'in d else()));proofs.deadline+=90
    derive=proofs.derive;q=lambda a,b:sub(s['value'],dict(zip([s['bindings'][i]for i in s['roots']],[a,b])))
    view=lambda a,b:call(outer,[a,b]);a,t,k=map(var,['row','tail','key']);right=var('right');left=var('left');one=cons(ld,1,[k,a,nil[0]]);head=cons(ld,1,[k,a,t])
    # Singleton left / arbitrary right, then arbitrary left / arbitrary right.
    rt=var('right_tail');rk=var('right_key');rv=var('right_row');rhead=cons(rd,1,[rk,rv,rt])
    pa=[['key','U64'],['row',s['row'][0]],['right',R]]
    def record_cases(variable,sort,a,z,build):
        fields=objects[sort['Data']]['payload']['declaration']['Datatype']['constructors'][0]['fields']
        names=[variable+'_part_'+str(i)for i in range(len(fields))]
        replacements={variable:cons(sort['Data'],0,[var(n)for n in names])}
        return {'Cases':dict(variable=variable,**{'from':a,'to':z},cases=[dict(bindings=names,proof=build(sub(a,replacements),sub(z,replacements),replacements))])}
    def singleton_row(a0,z0,replacements):
        q0=lambda rs:sub(q(one,rs),replacements);v0=lambda rs:sub(view(one,rs),replacements)
        step=record_cases('right_row',s['row'][1],q0(rhead),v0(rhead),lambda a,z,r:derive(a,z,[(q0(rt),v0(rt))]))
        return induction('right',a0,z0,[([],derive(q0(nil[1]),v0(nil[1]))),(['right_key','right_row','right_tail'],step)])
    singleton=theorem(pa,q(one,right),view(one,right),record_cases('row',s['row'][0],q(one,right),view(one,right),singleton_row))
    factor=theorem([['left',L],['right',R]],q(left,right),view(left,right),induction('left',q(left,right),view(left,right),[([],derive(q(nil[0],right),view(nil[0],right))),(['key','row','tail'],derive(q(head,right),view(head,right),[(q(t,right),view(t,right))],rules=[(q(one,right),view(one,right),use(singleton,[k,a,right]))]))]))
    # Factor proof is bound to the actual source state's lexical bindings.
    j['factorisation']=use(factor,[var(s['bindings'][s['roots'][0]]),var(s['bindings'][s['roots'][1]])])
    # Right prepend/zero supply the universal Cartesian multiplicity equations.
    lhs=lambda x:view(x,rhead);rhs=lambda x:binary('+',view(x,cons(rd,1,[rk,rv,nil[1]])),view(x,rt))
    prepend=theorem([['left',L],['right_key','U64'],['right_row',s['row'][1]],['right_tail',R]],lhs(left),rhs(left),induction('left',lhs(left),rhs(left),[([],derive(lhs(nil[0]),rhs(nil[0]))),(['key','row','tail'],derive(lhs(head),rhs(head),[(lhs(t),rhs(t))]))]))
    right_zero=theorem([['left',L]],view(left,nil[1]),ZERO,induction('left',view(left,nil[1]),ZERO,[([],derive(view(nil[0],nil[1]),ZERO)),(['key','row','tail'],derive(view(head,nil[1]),ZERO,[(view(t,nil[1]),ZERO)]))]))
    # The source table CRUD helper IDs are derived from the actual source model.
    model_path=directory/'model.json';subprocess.run([compiler,'emit-action-model',str(source),'-o',str(model_path),*mode],check=True,capture_output=True)
    model=json.loads(model_path.read_text());tables=[model['tables'][i]for i in s['roots']]
    for side in range(2):
        rows,tail,key,row,target,new,other=map(var,['rows','tail','key','row','target','new','other']);d=[ld,rd][side];node=cons(d,1,[key,row,tail]);empty=nil[side]
        query=lambda rs:view(rs,other)if side==0 else view(other,rs)
        point=lambda val:query(cons(d,1,[target,val,empty]))
        for op in ['insert','remove','replace']:
            args=[rows,target]+([new]if op!='remove'else[]);changed=lambda rs:call(tables[side][op],[rs,*args[1:]])
            delta=lambda rs:point(new)if op=='insert'else call(j[('left'if side==0 else'right')+'_'+op],[rs,*args[1:],other])
            a0=lambda rs:query(changed(rs));z0=lambda rs:binary('+',query(rs),delta(rs));rules=[]
            if side==1:
                rules=[(view(other,nil[1]),ZERO,use(right_zero,[other]))]
                for term in [node,cons(d,1,[key,row,changed(tail)]),cons(d,1,[key,new,changed(tail)]),cons(d,1,[target,new,node])]:
                    kk,vv,tt=term['Construct']['arguments'];rules.append((view(other,term),binary('+',view(other,cons(d,1,[kk,vv,empty])),view(other,tt)),use(prepend,[other,kk,vv,tt])))
            proof=induction('rows',a0(rows),z0(rows),[([],derive(a0(empty),z0(empty),rules=rules)),(['key','row','tail'],derive(a0(node),z0(node),[(a0(tail),z0(tail))],rules=rules))])
            # Keep obligations in the checked registry for bounded independent replay.
            params=[['rows',s['rows'][side]],['target','U64']]+([['new',s['row'][side]]]if op!='remove'else[])+[['other',s['rows'][1-side]]]
            law=theorem(params,a0(rows),z0(rows),proof)
            name=('left'if side==0 else'right')+'_'+op+('_proof'if op!='insert'else'')
            j[name]=use(law,[rows,target]+([new]if op!='remove'else[])+[other])
    store=Store.publish(directory/'database',list(objects.values()))
    package=dict(schema=1,semantics='ink-maintained-relations-v1',input_core_sha256=subjects['source'],knowledge=store.bundle(list(objects)),projections=nodes,joins=[j])
    packet=directory/'relations.json';packet.write_text(json.dumps(package,separators=(',',':'))+'\n')
    subprocess.run([compiler,'check-relations',str(source),str(packet),*mode],check=True,capture_output=True)
    (directory/'plan.json').write_text(json.dumps(dict(schema=1,semantics='ink-compiled-plan-v1',input_core_sha256=subjects['source'],steps=[dict(kind='maintained_relations',package=package)]),separators=(',',':'))+'\n')
    return package

def discover(source,compiler,directory,core=False):
    """Bounded untrusted field-policy discovery; complete proofs still decide.

    A singleton prefilter merely avoids useless proof attempts. It cannot admit
    a fold, nonlinear query, layout or cached value. All source folds and all
    future point changes still need the complete universal correspondence.
    """
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    compiler=str(Path(compiler).resolve());mode=['--core']if core else[]
    exported=directory/'discovery-subjects.json'
    subprocess.run([compiler,'emit-relational-subjects',str(source),'-o',str(exported),*mode],check=True,capture_output=True,timeout=30)
    data=json.loads(exported.read_text());objects=data['objects'];attempts=0;work=0
    def clean(term):
        if 'Binary'in term and term['Binary']['op']in ('+','-'):
            node=term['Binary'];a=clean(node['left']);b=clean(node['right'])
            if b==ZERO:return a
            if node['op']=='+'and a==ZERO:return b
            return binary(node['op'],a,b)
        return term
    for subject in data['subjects'][:8]:
        if len(json.dumps(subject['value'],separators=(',',':')))>262144:continue
        fields=[];rows=[]
        for side in range(2):
            sort=subject['row'][side]
            if 'Data'not in sort:break
            constructors=objects[sort['Data']]['payload']['declaration'].get('Datatype',{}).get('constructors',[])
            if len(constructors)!=1 or not 1<=len(constructors[0]['fields'])<=16:break
            fields.append(constructors[0]['fields']);rows.append(cons(sort['Data'],0,[var(('a'if side==0 else'b')+str(i))for i in range(len(fields[-1]))]))
        if len(fields)!=2:continue
        one=[cons(subject['rows'][side]['Data'],1,[var('left_key'if side==0 else'right_key'),rows[side],cons(subject['rows'][side]['Data'],0,[])])for side in range(2)]
        value=sub(subject['value'],{subject['bindings'][root]:one[side]for side,root in enumerate(subject['roots'])})
        point=normal(value,objects)
        policies=[[dict(active=a,group=g)for a,t in enumerate(fs)if t=='Bool'for g,u in enumerate(fs)if u=='U64']for fs in fields]
        for left in policies[0]:
            for right in policies[1]:
                work+=1
                if work>32:raise ValueError('relational discovery policy budget')
                active=[var('a'+str(left['active'])),var('b'+str(right['active']))]
                keys=[var('a'+str(left['group'])),var('b'+str(right['group']))]
                def assumed(a,b,equal):
                    term=point
                    for key,flag in zip(active,[a,b]):term=normal(replace(term,key,{'Bool':flag}),objects)
                    for lhs,rhs in [keys,keys[::-1]]:term=normal(replace(term,binary('==',lhs,rhs),{'Bool':equal}),objects)
                    return clean(term)
                if any(assumed(a,b,e)!=ZERO for a,b,e in [(False,True,True),(True,False,True),(True,True,False)]):continue
                pair=assumed(True,True,True)
                spec=dict(name=subject['name'],site=subject['site'],projections=[left,right],pair=pair)
                attempts+=1
                if attempts>2:raise ValueError('relational discovery proof-attempt budget')
                (directory/'discovered-spec.json').write_text(json.dumps(spec,indent=2)+'\n')
                try:return generate(source,spec,compiler,directory,core)
                except(ValueError,KeyError,subprocess.CalledProcessError):continue
    raise ValueError('no bounded source-bound indexed join candidate')

def propose(context):
    import tempfile
    from producers.planning_recipes import row,decline
    program=context['core']['program']
    if context.get('relations')or context.get('representation')or context.get('physical')or context.get('maintained')or context.get('protocol')or len(program['states'])<2:
        yield decline('private-row-index','requires independent two-root source storage');return
    try:
        with tempfile.TemporaryDirectory(prefix='ink-relational-recipe-')as temporary:
            directory=Path(temporary);source=directory/'core.json';source.write_text(json.dumps(context['core'],separators=(',',':')))
            package=discover(source,context['compiler'],directory,core=True)
            yield row('maintained_relations',package,'private-row-index')
    except(ValueError,KeyError,TypeError,ImportError,subprocess.CalledProcessError,subprocess.TimeoutExpired)as error:
        yield decline('private-row-index',getattr(error,'stderr',None)or error)

def main():
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('spec',nargs='?');p.add_argument('--compiler',default='target/debug/ink');p.add_argument('--core',action='store_true');p.add_argument('-o',required=True);a=p.parse_args()
    package=generate(a.source,json.loads(Path(a.spec).read_text()),a.compiler,a.o,a.core)if a.spec else discover(a.source,a.compiler,a.o,a.core)
    print(json.dumps(dict(status='checked',source=package['input_core_sha256'],joins=len(package['joins']),projections=len(package['projections']))))
if __name__=='__main__':main()
