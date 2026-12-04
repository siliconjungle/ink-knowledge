module ink.knowledge.procedural_words;
import "codecs.ink" as codec;

// Exact word-stream recipes. This format is separate from application ABIs.
// Tags: raw, affine, linear recurrence, xor/shift recurrence, periodic words.
// A planner must compare complete artifacts before adopting a recipe.
fn xor_step(value:u32,left:u32,right:u32,last:u32)->u32 {
 let a=value ^ wrapping_shl(value,left);
 let b=a ^ wrapping_shr(a,right);
 return b ^ wrapping_shl(b,last);
}

// Ordinary finite-list iteration drives the recurrence. Its temporary list and
// all output allocation/startup costs must be charged by the artifact benchmark.
fn linear(count:u32,seed:u32,scale:u32,offset:u32)->Result<List<u32>,codec.DecodeError> {
 if count>1048576 {return Err(codec.DecodeError.Limit);}
 let counter:Buffer<u32>=buffer_fill(count,0);let iterations=counter.freeze();
 var output:Buffer<u32>=buffer_fill(count,0);var value:u32=seed;var index:u32=0;
 for ignored in iterations {
  output=output.set(index,value);value=value*scale+offset;index=index+1;
 }
 return Ok(output.freeze());
}
fn shifted(count:u32,seed:u32,left:u32,right:u32,last:u32)->Result<List<u32>,codec.DecodeError> {
 if count>1048576 {return Err(codec.DecodeError.Limit);}
 if left==0 || right==0 || last==0 || left>31 || right>31 || last>31 {return Err(codec.DecodeError.Invalid);}
 let counter:Buffer<u32>=buffer_fill(count,0);let iterations=counter.freeze();
 var output:Buffer<u32>=buffer_fill(count,0);var value:u32=seed;var index:u32=0;
 for ignored in iterations {
  output=output.set(index,value);value=xor_step(value,left,right,last);index=index+1;
 }
 return Ok(output.freeze());
}

fn decode(words:List<u32>,maximum:u32)->Result<List<u32>,codec.DecodeError> {
 let size=length(words);
 if size<2 {return Err(codec.DecodeError.Invalid);}
 let tag=words.at_or(0,99);let count=words.at_or(1,0);
 if count>maximum || count>1048576 {return Err(codec.DecodeError.Limit);}
 if tag==0 {
  if count!=size-2 {return Err(codec.DecodeError.Invalid);}
  return Ok(words.drop(2));
 }
 if tag==1 {
  if size!=4 {return Err(codec.DecodeError.Invalid);}
  return linear(count,words.at_or(2,0),1,words.at_or(3,0));
 }
 if tag==2 {
  if size!=5 {return Err(codec.DecodeError.Invalid);}
  return linear(count,words.at_or(2,0),words.at_or(3,0),words.at_or(4,0));
 }
 if tag==3 {
  if size!=6 {return Err(codec.DecodeError.Invalid);}
  let left=words.at_or(3,0);let right=words.at_or(4,0);let last=words.at_or(5,0);
  if left==0 || right==0 || last==0 || left>31 || right>31 || last>31 {return Err(codec.DecodeError.Invalid);}
  return shifted(count,words.at_or(2,0),left,right,last);
 }
 if tag==4 {
  if size<4 {return Err(codec.DecodeError.Invalid);}
  let period=words.at_or(2,0);
  if period==0 || period!=size-3 {return Err(codec.DecodeError.Invalid);}
  let initial:Buffer<u32>=buffer_fill(count,0);
  let output=initial.map_indexed(fn(index)=>fn(value)=>words.at_or(3+rem_or(index,period,0),0));
  return Ok(output.freeze());
 }
 return Err(codec.DecodeError.Invalid);
}
