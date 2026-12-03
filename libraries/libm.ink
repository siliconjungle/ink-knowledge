module ink.knowledge.libm;

// Deterministic source algorithms, not implicit rewrites of host libm calls.
// Based on libm 0.2.16, commit dfd2203a4d6110820ad7bb65cafe1bf331a03a3d.
// See libraries/LIBM-NOTICE.md for attribution and the numerical contract.
// Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
// Developed at SunPro, a Sun Microsystems, Inc. business.
// Permission to use, copy, modify, and distribute this software is freely
// granted, provided that this notice is preserved.
// Copyright (C) 2004 by Sun Microsystems, Inc. All rights reserved.
// Permission to use, copy, modify, and distribute this software is freely
// granted, provided that this notice is preserved.

fn unsigned(n:i32)->u32{return u32_from_f64(f64_from_i32(n)).fold(fn(v)=>v,fn(unit)=>0);}

// Prescale without rounding to a subnormal before the final multiplication.
// All i32 exponents, including the extremes, avoid signed overflow.
pub fn scalbnf(x:f32,n:i32)->f32{
 if n>127{
  let x=x*f32_from_bits(2130706432);let n=n-127;
  if n>127{
   let x=x*f32_from_bits(2130706432);let n=n-127;
   return x*f32_from_bits(wrapping_shl(unsigned(127+choose(n>127,127,n)),23));
  }
  return x*f32_from_bits(wrapping_shl(unsigned(127+n),23));
 }
 if n< -126{
  let x=x*f32_from_bits(209715200);let n=n+102;
  if n< -126{
   let x=x*f32_from_bits(209715200);let n=n+102;
   return x*f32_from_bits(wrapping_shl(unsigned(127+choose(n< -126,-126,n)),23));
  }
  return x*f32_from_bits(wrapping_shl(unsigned(127+n),23));
 }
 return x*f32_from_bits(wrapping_shl(unsigned(127+n),23));
}

pub fn scalbn(x:f64,n:i32)->f64{
 if n>1023{
  let x=x*f64_from_bits(9214364837600034816);let n=n-1023;
  if n>1023{
   let x=x*f64_from_bits(9214364837600034816);let n=n-1023;
   return x*f64_from_bits(wrapping_shl(word_widen_u32_to_u64(unsigned(1023+choose(n>1023,1023,n))),52));
  }
  return x*f64_from_bits(wrapping_shl(word_widen_u32_to_u64(unsigned(1023+n)),52));
 }
 if n< -1022{
  let x=x*f64_from_bits(243194379878006784);let n=n+969;
  if n< -1022{
   let x=x*f64_from_bits(243194379878006784);let n=n+969;
   return x*f64_from_bits(wrapping_shl(word_widen_u32_to_u64(unsigned(1023+choose(n< -1022,-1022,n))),52));
  }
  return x*f64_from_bits(wrapping_shl(word_widen_u32_to_u64(unsigned(1023+n)),52));
 }
 return x*f64_from_bits(wrapping_shl(word_widen_u32_to_u64(unsigned(1023+n)),52));
}

record Reduced32{hi:f32,lo:f32,k:i32,}
fn exp_reduce32(x:f32,hx:u32,negative:Bool)->Reduced32{
 if hx<=1051816472{return Reduced32{hi:x,lo:0.0,k:0};}
 let k=if hx>1065686418{i32_from_f32(f32_from_bits(1069066811)*x+choose(negative,-0.5,0.5)).fold(fn(v)=>v,fn(unit)=>0)}else{choose(negative,-1,1)};
 let hi=x-f32_from_i32(k)*f32_from_bits(1060205056);
 let lo=f32_from_i32(k)*f32_from_bits(901758606);
 return Reduced32{hi:hi,lo:lo,k:k};
}
pub fn expf(x:f32)->f32{
 let bits=f32_bits(x);let hx=word_and(bits,2147483647);let negative=word_and(bits,2147483648)!=0;
 if hx>=1118743632{
  if hx>2139095040{return x;}
  if hx>=1118925336 && !negative{return x*f32_from_bits(2130706432);}
  if negative && hx>=1120924085{return 0.0;}
 }
 if hx<=956301312{return 1.0+x;}
 let p=exp_reduce32(x,hx,negative);let x=p.hi-p.lo;
 let xx=x*x;let c=x-xx*(0.16666625440+xx*(-0.0027667332906));
 let y=1.0+(x*c/(2.0-c)-p.lo+p.hi);
 return if p.k==0{y}else{scalbnf(y,p.k)};
}

record Reduced64{hi:f64,lo:f64,k:i32,}
fn exp_reduce64(x:f64,hx:u32,negative:Bool)->Reduced64{
 if hx<=1071001154{return Reduced64{hi:x,lo:0.0f64,k:0};}
 let k=if hx>=1072734898{i32_from_f64(1.44269504088896338700f64*x+choose(negative,-0.5f64,0.5f64)).fold(fn(v)=>v,fn(unit)=>0)}else{choose(negative,-1,1)};
 let hi=x-f64_from_i32(k)*0.693147180369123816490f64;
 let lo=f64_from_i32(k)*0.000000000190821492927058770002f64;
 return Reduced64{hi:hi,lo:lo,k:k};
}
pub fn exp(x:f64)->f64{
 let hx=word_narrow_u64_to_u32(wrapping_shr(word_and(f64_bits(x),9223372036854775807),32));
 if hx>=1082532651{
  if is_nan(x){return x;}
  if x>709.782712893383973096f64{return x*f64_from_bits(9214364837600034816);}
  if x< -745.13321910194110842f64{return 0.0f64;}
 }
 if hx<=1043333120{return 1.0f64+x;}
 let p=exp_reduce64(x,hx,x<0.0f64);let x=p.hi-p.lo;
 let xx=x*x;
 let c=x-xx*(0.166666666666666019037f64+xx*(-0.00277777777770155933842f64+xx*(0.0000661375632143793436117f64+xx*(-0.00000165339022054652515390f64+xx*0.0000000413813679705723846039f64))));
 let y=1.0f64+(x*c/(2.0f64-c)-p.lo+p.hi);
 return if p.k==0{y}else{scalbn(y,p.k)};
}

// A separately named wide-evaluation algorithm; no assumption that native
// expf is implemented as a double exponential followed by narrowing.
pub fn expf_wide(x:f32)->f32{return f32_from_f64(exp(f64_from_f32(x)));}

pub fn hypotf(x:f32,y:f32)->f32{
 let a=word_and(f32_bits(x),2147483647);let b=word_and(f32_bits(y),2147483647);
 let hi=choose(a<b,b,a);let lo=choose(a<b,a,b);
 let x=f32_from_bits(hi);let y=f32_from_bits(lo);
 if lo==2139095040{return y;}
 if hi>=2139095040 || lo==0 || hi-lo>=209715200{return x+y;}
 let scale=choose(hi>=1568669696,f32_from_bits(310378496),choose(lo<562036736,f32_from_bits(1820327936),1.0));
 let inverse=choose(hi>=1568669696,f32_from_bits(1820327936),choose(lo<562036736,f32_from_bits(310378496),1.0));
 let x=f64_from_f32(x*scale);let y=f64_from_f32(y*scale);
 return inverse*sqrt(f32_from_f64(x*x+y*y));
}
