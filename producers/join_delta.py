"""Untrusted two-root word-join deltas, replayed as ordinary whole-state proofs.

Every source fold, prepend identity and point update is proved for all row lists,
including duplicate keys. No append-only law is treated as signed deletion.
"""
import os,time
from pathlib import Path
from ink_knowledge import canonical
from producers.action_replacement import var,call,cons,trans,convert,alpha_normal
from producers.point_delta import normal,sub,match,binary,choice,replace,lift,free_variables
from producers.word_ring import Tactic


class Proofs:
    def __init__(self,objects,add):
        self.objects=objects;self.add=add;self.ring=Tactic(add,Path(os.environ.get('INK_COMPILER','target/debug/ink')).resolve())
        self.fuel=8192;self.deadline=time.monotonic()+30
    def arithmetic(self,a,z):
        atoms=[]
        def abstract(term):
            if 'U64'in term:return term
            if 'Binary'in term and term['Binary']['op']in ('+','-'):
                x=term['Binary'];return binary(x['op'],abstract(x['left']),abstract(x['right']))
            if term not in atoms:atoms.append(term)
            return var('word_'+str(atoms.index(term)))
        aa,zz=abstract(a),abstract(z)
        proof=self.ring.prove(aa,zz)
        theorem=self.add({'Theorem':dict(params=[['word_'+str(i),'U64']for i in range(len(atoms))],conditions=[],**{'from':aa,'to':zz},proof=proof)})
        return {'Use':dict(theorem=theorem,arguments=atoms,premises=[])}
    def derive(self,a,z,hypotheses=(),budget=256,rules=()):
        self.fuel-=1
        if self.fuel<0 or budget<=0 or time.monotonic()>self.deadline:raise ValueError('two-root proof authoring budget')
        n=lambda term:alpha_normal(normal(term,self.objects))
        aa,zz=n(a),n(z)
        if aa==zz:return convert(a,z)
        def under_decisions(term,skip=None):
            current=n(term);steps=[convert(term,current)]
            for _ in range(32):
                changed=False
                for fact_index,(condition,flag) in enumerate(hypotheses):
                    if fact_index==skip or not isinstance(flag,dict) or 'Bool'not in flag:continue
                    condition=n(condition)
                    updated=replace(current,condition,flag)
                    if updated==current:continue
                    steps.append(lift({'Hypothesis':fact_index},replace(current,condition,var('decision_hole')),'decision_hole'))
                    reduced=n(updated);steps.append(convert(updated,reduced));current=reduced;changed=True
                if not changed:break
            def clean_word(term):
                if 'Binary'not in term or term['Binary']['op']not in ('+','-'):return term
                node=term['Binary'];left=clean_word(node['left']);right=clean_word(node['right'])
                if right=={'U64':0}:return left
                if node['op']=='+'and left=={'U64':0}:return right
                return binary(node['op'],left,right)
            cleaned=clean_word(current)
            if cleaned!=current:steps.append(self.arithmetic(current,cleaned));current=cleaned
            return current,trans(*steps)
        for index,(x,y)in enumerate(hypotheses):
            x,x_proof=under_decisions(x,index);y,y_proof=under_decisions(y,index)
            if x==y or not free_variables(x):continue
            hypothesis=trans({'Sym':x_proof},{'Hypothesis':index},y_proof)
            for current,on_left in [(aa,True),(zz,False)]:
                context=replace(current,x,var('proof_hole'))
                if context==current:continue
                proof=lift(hypothesis,context,'proof_hole');updated=replace(current,x,y)
                if on_left:return trans(convert(a,aa),proof,self.derive(updated,z,hypotheses,budget-1,rules))
                return trans(self.derive(a,updated,hypotheses,budget-1,rules),{'Sym':proof},convert(zz,z))
        for x,y,proof in rules:
            x,x_proof=under_decisions(x);y,y_proof=under_decisions(y)
            if x==y or not free_variables(x):continue
            proof=trans({'Sym':x_proof},proof,y_proof)
            for current,on_left in [(aa,True),(zz,False)]:
                updated=replace(current,x,y)
                if updated==current:continue
                lifted=lift(proof,replace(current,x,var('rule_hole')),'rule_hole')
                if on_left:return trans(convert(a,aa),lifted,self.derive(updated,z,hypotheses,budget-1,rules))
                return trans(self.derive(a,updated,hypotheses,budget-1,rules),{'Sym':lifted},convert(zz,z))
        def boolean_atom(term):
            if 'Binary'in term and term['Binary']['op']in ('&&','||'):
                node=term['Binary']
                for key in ['left','right']:
                    if 'Bool'not in node[key]:return boolean_atom(node[key])
            return term
        def condition(term):
            if isinstance(term,dict):
                # Split the innermost decision first. Otherwise a later decision
                # could contradict an earlier observation of a conditional row.
                if 'If'in term:return condition(term['If']['condition'])or boolean_atom(term['If']['condition'])
                if 'Match'in term:return condition(term['Match']['scrutinee'])
                for child in term.values():
                    found=condition(child)
                    if found is not None:return found
            elif isinstance(term,list):
                for child in term:
                    found=condition(child)
                    if found is not None:return found
            return None
        guard=condition(aa)or condition(zz)
        if guard is None:
            return trans(convert(a,aa),self.arithmetic(aa,zz),convert(zz,z))
        branches={}
        for label,flag in [('on_false',False),('on_true',True)]:
            hole=var('decision');fact=(guard,{'Bool':flag})
            first=lift({'Hypothesis':len(hypotheses)},replace(aa,guard,hole),'decision')
            last={'Sym':lift({'Hypothesis':len(hypotheses)},replace(zz,guard,hole),'decision')}
            branches[label]=trans(convert(a,aa),first,self.derive(replace(aa,guard,{'Bool':flag}),replace(zz,guard,{'Bool':flag}),(*hypotheses,fact),budget-1,rules),last,convert(zz,z))
        return {'BoolSplit':dict(condition=guard,**{'from':a,'to':z},**branches)}


def setup(model,cache,add,objects):
    if len(model['tables'])!=2 or len(cache['case']['bindings'])!=2:raise ValueError('two-root join correspondence')
    bindings=cache['case']['bindings'];query=cache['case']['normal']['Construct']['arguments'][0]
    if free_variables(query)!=set(bindings)or len(canonical(query))>262144:raise ValueError('two-root join captures/size')
    carriers=[i for i,o in model['objects'].items()if'Datatype'in o['payload'].get('declaration',{})]
    original_add=add
    def add(decl):return original_add(decl,carriers if'Theorem'in decl else ())
    proofs=Proofs(objects,add);derive=proofs.derive
    lt,rt=model['tables'];ld,rd=lt['datatype'],rt['datatype'];L,R={'Data':ld},{'Data':rd}
    row=objects[lt['replace']]['payload']['declaration']['Function']['params'][2][1]
    right_row=objects[rt['replace']]['payload']['declaration']['Function']['params'][2][1]
    left,right,k,a,t=map(var,['left','right','key','row','tail']);nil=cons(ld,0,[]);head=cons(ld,1,[k,a,t]);zero={'U64':0}
    q=lambda l,r:sub(query,dict(zip(bindings,[l,r])))
    use=lambda theorem,args:{'Use':dict(theorem=theorem,arguments=args,premises=[])}
    contribution=add({'Function':dict(params=[['key','U64'],['row',row],['right',R]],result='U64',body=q(cons(ld,1,[k,a,nil]),right),recursive=None)})
    g=lambda k,a,r:call(contribution,[k,a,r])
    fold=add({'Function':dict(params=[['left',L],['right',R]],result='U64',body=match(left,[([],zero),(['key','row','tail'],binary('+',g(k,a,right),{'SelfCall':[t,right]}))]),recursive=0)})
    f=lambda l,r:call(fold,[l,r])
    fusion=add({'Theorem':dict(params=[['left',L],['right',R]],conditions=[],**{'from':q(left,right),'to':f(left,right)},proof={'Induction':dict(variable='left',**{'from':q(left,right),'to':f(left,right)},cases=[dict(bindings=[],proof=derive(q(nil,right),f(nil,right))),dict(bindings=['key','row','tail'],proof=derive(q(head,right),f(head,right),[(q(t,right),f(t,right))]))])})})
    rk,rv,rest=map(var,['right_key','right_row','right_tail']);nil_r=cons(rd,0,[]);node_r=cons(rd,1,[rk,rv,rest]);one_r=cons(rd,1,[rk,rv,nil_r])
    lhs=lambda l:q(l,node_r);rhs=lambda l:binary('+',q(l,one_r),q(l,rest))
    right_prepend=add({'Theorem':dict(params=[['left',L],['right_key','U64'],['right_row',right_row],['right_tail',R]],conditions=[],**{'from':lhs(left),'to':rhs(left)},proof={'Induction':dict(variable='left',**{'from':lhs(left),'to':rhs(left)},cases=[dict(bindings=[],proof=derive(lhs(nil),rhs(nil))),dict(bindings=['key','row','tail'],proof=derive(lhs(head),rhs(head),[(lhs(t),rhs(t))]))])})})
    right_zero=add({'Theorem':dict(params=[['left',L]],conditions=[],**{'from':q(left,nil_r),'to':zero},proof={'Induction':dict(variable='left',**{'from':q(left,nil_r),'to':zero},cases=[dict(bindings=[],proof=derive(q(nil,nil_r),zero)),dict(bindings=['key','row','tail'],proof=derive(q(head,nil_r),zero,[(q(t,nil_r),zero)]))])})})
    updates={};deltas={}
    for side,table,sort,rows_sort in [(0,lt,row,L),(1,rt,right_row,R)]:
        d=table['datatype'];rows0,tail0,key0,value0,target0,new0=map(var,['repair_rows','repair_tail','repair_head','repair_value','repair_target','repair_new'])
        nil0=cons(d,0,[]);node0=cons(d,1,[key0,value0,tail0]);one=lambda key,value:cons(d,1,[key,value,nil0])
        view=lambda rows:q(rows,right)if side==0 else q(left,rows)
        point=lambda key,value:view(one(key,value))
        fixed_params=[['right',R]]if side==0 else[['left',L]];fixed=right if side==0 else left
        for name in ['insert','remove','replace']:
            extra=[['repair_new',sort]]if name!='remove'else[];args=[target0]+([new0]if name!='remove'else[])
            op=lambda rows:call(table[name],[rows,*args]);guard=binary('<'if name=='insert'else'==',target0,key0)
            if name=='insert':delta=lambda rows:point(target0,new0)
            else:
                difference=binary('-',point(key0,new0)if name=='replace'else zero,point(key0,value0))
                recursive={'SelfCall':[tail0,target0,*([new0]if name=='replace'else[]),fixed]}
                ident=add({'Function':dict(params=[['repair_rows',rows_sort],['repair_target','U64'],*extra,*fixed_params],result='U64',body=match(rows0,[([],zero),(['repair_head','repair_value','repair_tail'],binary('+',choice(guard,difference,zero),recursive))]),recursive=0)})
                deltas[side,name]=ident
                delta=lambda rows:call(ident,[rows,target0,*([new0]if name=='replace'else[]),fixed])
            lhs=lambda rows:view(op(rows));rhs=lambda rows:binary('+',view(rows),delta(rows));rules=[]
            if side==1:
                rules.append((q(left,nil_r),zero,use(right_zero,[left])))
                # Do not rewrite singleton buckets to themselves plus zero.
                for term in [node0,cons(d,1,[key0,value0,op(tail0)]),cons(d,1,[key0,new0,op(tail0)]),cons(d,1,[target0,new0,node0])]:
                    kk,vv,tt=term['Construct']['arguments']
                    rules.append((q(left,term),binary('+',q(left,one(kk,vv)),q(left,tt)),use(right_prepend,[left,kk,vv,tt])))
            updates[side,name]=add({'Theorem':dict(params=[['repair_rows',rows_sort],['repair_target','U64'],*extra,*fixed_params],conditions=[],**{'from':lhs(rows0),'to':rhs(rows0)},proof={'Induction':dict(variable='repair_rows',**{'from':lhs(rows0),'to':rhs(rows0)},cases=[dict(bindings=[],proof=derive(lhs(nil0),rhs(nil0),rules=rules)),dict(bindings=['repair_head','repair_value','repair_tail'],proof=derive(lhs(node0),rhs(node0),[(lhs(tail0),rhs(tail0))],rules=rules))])})})
    tables=[lt,rt];sorts=[ld,rd]
    def operation(side,root):
        expression=root.get('Call',{});args=expression.get('arguments',[])
        name=next((name for name in ['insert','remove','replace']if tables[side][name]==expression.get('function')),None)
        if name is None or len(args)!=(2 if name=='remove'else 3):raise ValueError('unsupported two-root join update')
        return name,args
    def point(side,key,value,other):
        one=cons(sorts[side],1,[key,value,cons(sorts[side],0,[])])
        return q(one,other)if side==0 else q(other,one)
    def apply(side,changed,old,base,other,depth=0):
        if depth>32:raise ValueError('two-root update depth')
        if changed==base:return old
        name,args=operation(side,changed);prior=apply(side,args[0],old,base,other,depth+1)
        delta=point(side,args[1],args[2],other)if name=='insert'else call(deltas[side,name],[*args,other])
        return binary('+',prior,delta)
    def equality_side(side,changed,base,other,depth=0):
        if depth>32:raise ValueError('two-root update proof depth')
        if changed==base:return {'Refl':q(changed,other)if side==0 else q(other,changed)}
        name,args=operation(side,changed)
        proof=use(updates[side,name],[*args,other]);delta=point(side,args[1],args[2],other)if name=='insert'else call(deltas[side,name],[*args,other])
        return trans(proof,lift(equality_side(side,args[0],base,other,depth+1),binary('+',var('delta_hole'),delta)))
    def recipe(changed,old,names):
        if len(changed)!=2 or len(names)!=2:raise ValueError('two-root join transition')
        first=apply(0,changed[0],old,var(names[0]),var(names[1]))
        return apply(1,changed[1],first,var(names[1]),changed[0])
    def equality(changed,names):
        left_proof=equality_side(0,changed[0],var(names[0]),var(names[1]))
        right_proof=equality_side(1,changed[1],var(names[1]),changed[0])
        hole='two_root_join_hole'
        occupied=set().union(*(free_variables(t)for t in changed))|set(names)
        while hole in occupied:hole+='x'
        context=apply(1,changed[1],var(hole),var(names[1]),changed[0])
        return trans(right_proof,lift(left_proof,context,hole))
    return dict(recipe=recipe,equality=equality,join=True,fusion=fusion,fold=fold)
