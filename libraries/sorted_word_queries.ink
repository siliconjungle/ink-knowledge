module ink.knowledge.sorted_word_queries;
import "invariant-values.ink" as values;

record Bounds { low:u32, high:u32, }

fn narrow(items:List<u32>,key:u32,state:Bounds)->Bounds {
    let middle=state.low+wrapping_shr(state.high-state.low,1);
    return if items.at_or(middle,0)<key {
        Bounds{low:middle+1,high:state.high}
    } else {
        Bounds{low:state.low,high:middle}
    };
}

// Ordinary bounded lower-bound search over the checked word-indexed interface.
// This authored algorithm grants no rewrite or automatic selection authority.
fn contains(value:values.SortedWords,key:u32)->Bool {
    let items=values.sorted_elements(value);
    let result=repeat_until(32,Bounds{low:0,high:length(items)},
        fn(state)=>state.low>=state.high,
        fn(iteration,state)=>narrow(items,key,state));
    return result.low<length(items)&&items.at_or(result.low,0)==key;
}
