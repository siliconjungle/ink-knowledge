"""Untrusted composition of independently proved word folds across source roots.

Only ordinary definitions, induction and complete representation proofs reach
the checker. This proposal graph is neither a source fact nor a runtime evaluator.
"""
import copy
from ink_knowledge import canonical
from producers.action_replacement import var,cons,call,trans,alpha_normal
from producers.point_delta import normal,sub,free_variables,choice,match

MAX_NODES=4096
MAX_LEAVES=64
MAX_ROOTS=8


def setup(model,cache,add,objects):
    from producers.aggregate_delta import setup as scalar_setup
    from producers.representations import unchanged_query
    if not 1<=len(model['tables'])<=MAX_ROOTS:raise ValueError('composed graph root budget')
    roots=cache['case']['bindings']
    if len(roots)!=len(model['tables']):raise ValueError('composed graph root correspondence')
    reply=cache['case']['normal']['Construct']['arguments'][0]
    source=normal(reply,objects)
    if len(canonical(source))>2_000_000:raise ValueError('composed graph source byte budget')
    nodes=[0];terms=[];components=[];indices=[];keys={};signatures={};alias_rules=[]
    fields=[]
    occupied=free_variables(source)|set(roots)
    prefix='composed_field_'
    while any(prefix+str(i)in occupied for i in range(MAX_LEAVES)):prefix+='x'
    def compose(expression,discover):
        nodes[0]+=1
        if nodes[0]>MAX_NODES:raise ValueError('composed graph traversal budget')
        dependencies=free_variables(expression)&set(roots)
        if not dependencies:return copy.deepcopy(expression)
        if 'Construct'in expression:
            x=expression['Construct']
            return cons(x['datatype'],x['constructor'],[compose(value,discover)for value in x['arguments']])
        if 'Binary'in expression and expression['Binary']['op']in {'+','-','*','&','==','!=','<','>','<=','>=','quot','rem'}:
            x=expression['Binary']
            return {'Binary':dict(op=x['op'],left=compose(x['left'],discover),right=compose(x['right'],discover))}
        # A selected arm, short circuit or multi-root opaque helper is not an
        # eager graph edge. Retain ordinary execution rather than hoisting it.
        if 'Call'not in expression or len(dependencies)not in (1,2):
            raise ValueError('composed graph needs an eager word fold leaf')
        declaration=objects.get(expression['Call']['function'],{}).get('payload',{}).get('declaration',{}).get('Function',{})
        if declaration.get('result')!='U64':raise ValueError('composed graph word leaf carrier')
        if free_variables(expression)!=dependencies:raise ValueError('composed fold captures a dynamic parameter')
        key=canonical(expression)
        if key not in keys and len(dependencies)==2:
            if not discover:raise ValueError('query needs an unavailable graph node')
            if len(terms)>=MAX_LEAVES:raise ValueError('composed graph leaf budget')
            from producers.join_delta import setup as join_setup
            selected=tuple(i for i,name in enumerate(roots)if name in dependencies)
            leaf=copy.deepcopy(cache);leaf['case']['bindings']=[roots[i]for i in selected]
            leaf['case']['normal']['Construct']['arguments'][0]=expression
            component=join_setup({**model,'tables':[model['tables'][i]for i in selected]},leaf,add,objects)
            keys[key]=len(terms);terms.append(expression);components.append(component);indices.append(selected);fields.append(prefix+str(len(fields)))
        if key not in keys:
            index=roots.index(next(iter(dependencies)))
            table=model['tables'][index];datatype=table['datatype'];row=var('aggregate_value')
            from producers.singleton_contribution import specialize
            singleton=sub(expression,{roots[index]:cons(datatype,1,[{'U64':0},row,cons(datatype,0,[])])})
            signature=canonical(alpha_normal(specialize(singleton,objects,'aggregate_value')))
            if len(signature)>262144:raise ValueError('composed contribution work budget')
            signature=(index,signature)
            if signature in signatures:
                if len(alias_rules)>=128:raise ValueError('composed alias proof budget')
                at=signatures[signature];component=components[at]
                rows,key_var,value,tail=map(var,['composed_rows','composed_key','composed_value','composed_tail'])
                q=lambda changed:sub(expression,{roots[index]:changed})
                folded=lambda changed:call(component['fold'],[changed])
                nil=cons(datatype,0,[]);node=cons(datatype,1,[key_var,value,tail])
                fusion=add({'Theorem':dict(params=[['composed_rows',{'Data':datatype}]],conditions=[],
                    **{'from':q(rows),'to':folded(rows)},proof={'Induction':dict(variable='composed_rows',
                    **{'from':q(rows),'to':folded(rows)},cases=[
                    dict(bindings=[],proof=component['prove_equality'](q(nil),folded(nil))),
                    dict(bindings=['composed_key','composed_value','composed_tail'],proof=component['prove_equality'](q(node),folded(node),[(q(tail),folded(tail),0)]))])})},
                    [i for i,obj in model['objects'].items()if 'Datatype'in obj['payload'].get('declaration',{})])
                use=lambda theorem:{'Use':dict(theorem=theorem,arguments=[var(roots[index])],premises=[])}
                proof=trans(use(fusion),{'Sym':use(component['fusion'])})
                alias_rules.append((expression,terms[at],proof));keys[key]=at
            else:
                if not discover:raise ValueError('query needs an unavailable graph node')
                if len(terms)>=MAX_LEAVES:raise ValueError('composed graph leaf budget')
                leaf=copy.deepcopy(cache);leaf['case']['bindings']=[roots[index]]
                leaf['case']['normal']['Construct']['arguments'][0]=expression
                component=scalar_setup({**model,'tables':[table]},leaf,add,objects,specialized=True)
                keys[key]=len(terms);signatures[signature]=len(terms);terms.append(expression);components.append(component);indices.append((index,));fields.append(prefix+str(len(fields)))
        return var(fields[keys[key]])
    read_body=compose(source,True)
    if not terms:raise ValueError('composed graph has no maintained work')
    datatype=add({'Datatype':dict(constructors=[dict(name='ComposedWordGraph',fields=['U64']*len(terms))])})
    body=cons(datatype,0,terms)
    def read(expression):return match(var('cached_reply'),[(fields,expression)])
    readers={cache['name']:read(read_body)}if 'name'in cache else {}
    for name,action in model['actions'].items():
        if not unchanged_query(model,action)or len(action['params'])!=2:continue
        try:
            expression=action['case']['normal']['Construct']['arguments'][0]
            expression=normal(sub(expression,dict(zip(action['case']['bindings'],map(var,roots)))),objects)
            readers[name]=read(compose(expression,False))
        except (ValueError,KeyError):continue
    def project(value,index):return match(value,[(fields,var(fields[index]))])
    def recipe(changed,old,bindings):
        if len(changed)!=len(roots)or len(bindings)!=len(roots):raise ValueError('composed graph transition roots')
        return cons(datatype,0,[component['recipe']([changed[j]for j in selected],project(old,i),[bindings[j]for j in selected])
            if component.get('join')else component['recipe'](changed[selected[0]],project(old,i),[bindings[selected[0]]])
            for i,(component,selected)in enumerate(zip(components,indices))])
    def action(source_action):
        def predict(term):
            if 'If'in term:
                x=term['If'];return choice(x['condition'],predict(x['on_true']),predict(x['on_false']))
            x=term['Construct'];args=x['arguments']
            if x['constructor']!=0 or args[1]!={'Bool':True}:return var('cached_reply')
            return recipe(args[3]['Construct']['arguments'],var('cached_reply'),source_action['case']['bindings'])
        try:return predict(source_action['case']['normal'])
        except (ValueError,KeyError):return None
    def equality(changed,bindings):
        return {'Construct':dict(datatype=datatype,constructor=0,arguments=[
            component['equality']([changed[j]for j in selected],[bindings[j]for j in selected])if component.get('join')
            else component['equality'](changed[selected[0]],[bindings[selected[0]]])for component,selected in zip(components,indices)])}
    def read_equality(left,right,bindings):
        from producers.state_laws import derive
        replacements=dict(zip(roots,map(var,bindings)))
        rules=[tuple(sub(part,replacements)for part in rule)for rule in alias_rules]
        return derive(left,right,objects,rules=rules,budget=256)
    return dict(sort={'Data':datatype},body=body,readers=readers,
        read_equality=read_equality,
        delta=dict(action=action,roots=True,recipe=recipe,equality=equality),
        disclosure=dict(nodes=len(terms),roots=len({index for selected in indices for index in selected}),consumers=sorted(readers),alias_proofs=len(alias_rules),
            scope='Proposed eager word-fold/two-root point-delta graph; universal component/whole-action/codec proofs still require replay. Per-key relational indexes and ordered/materialized join outputs remain unsupported.'))
