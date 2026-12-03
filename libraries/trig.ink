module ink.knowledge.trig;
import "std:libm" as libm;

// F32 trigonometry with F64 kernels, ordinary authored source.
// Kernels and small/medium reduction derived from libm 0.2.16.
// Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
// Developed at SunPro, a Sun Microsystems, Inc. business.
// Permission to use, copy, modify, and distribute this software is freely
// granted, provided that this notice is preserved.
// Copyright 2004 Sun Microsystems, Inc. All Rights Reserved.
// Permission to use, copy, modify, and distribute this software is freely
// granted, provided that this notice is preserved.
// Attribution and explicit numerical/target limitations: LIBM-NOTICE.md.

fn sine_kernel(x:f64)->f32{
 let z=x*x;let w=z*z;let r= -0.000198393348360966317347f64+z*0.0000027183114939898219064f64;
 let s=z*x;
 return f32_from_f64((x+s*(-0.166666666416265235595f64+z*0.0083333293858894631756f64))+s*w*r);
}
fn cosine_kernel(x:f64)->f32{
 let z=x*x;let w=z*z;let r= -0.00138867637746099294692f64+z*0.0000243904487962774090654f64;
 return f32_from_f64(((1.0f64+z*(-0.499999997251031003120f64))+w*0.0416666233237390631894f64)+(w*z)*r);
}
fn tangent_kernel(x:f64,odd:Bool)->f32{
 let z=x*x;let r=0.00297435743359967304927f64+z*0.00946564784943673166728f64;
 let t=0.0533812378445670393523f64+z*0.0245283181166547278873f64;
 let w=z*z;let s=z*x;let u=0.333331395030791399758f64+z*0.133392002712976742718f64;
 let r=(x+s*u)+(s*w)*(t+w*r);
 return f32_from_f64(if odd{f64_div(-1.0f64,r)}else{r});
}

record Power{remaining:u32,factor:Int,value:Int,}
fn two_power(exponent:u32)->Int{
 let p=repeat(9,Power{remaining:exponent,factor:2,value:1},fn(i)=>fn(p)=>Power{
  remaining:wrapping_shr(p.remaining,1),factor:p.factor*p.factor,
  value:if word_and(p.remaining,1)==0{p.value}else{p.value*p.factor}});
 return p.value;
}
record Powers{next:Int,values:List<Int>,}
record Reduction{quadrant:u32,value:f64,}

// Large F32 values use exact integer significand * floor(2/pi * 2^384).
// The fixed input format bounds the whole quotient below 2^128, so 128
// binary subtraction steps suffice; no magnitude-dependent cutoff/fallback.
// This is a separate authored reduction, not the upstream rem_pio2_large
// operation sequence. It is compared independently; no universal error or
// equivalence proof is implied. Binary64 kernels make this a CPU algorithm.
fn large_reduction(x:f32)->Reduction{
 let bits=word_and(f32_bits(x),2147483647);
 let exponent=wrapping_shr(bits,23)-150;
 let shift=384-exponent;
 let denominator=two_power(shift);
 let significand=int_from_f64(f64_from_u32(word_or(word_and(bits,8388607),8388608))).fold(fn(v)=>v,fn(unit)=>0);
 let chunks:List<u32>=[10680707,7228996,1387004,2578385,16069853,12639074,9804092,4427841,16666979,11263675,12935607,2387514,4345298,14681673,3074569,13734428];
 let zero:Int=0;
 let reciprocal=foldl(chunks,zero,fn(chunk)=>fn(value)=>value*16777216+int_from_f64(f64_from_u32(chunk)).fold(fn(v)=>v,fn(unit)=>0));
 let product=significand*reciprocal;
 let powers=repeat(128,Powers{next:1,values:[]},fn(i)=>fn(p)=>Powers{next:p.next*2,values:p.values.concat([p.next])});
 let period=denominator*4;
 let rest=foldr(powers.values,product,fn(power)=>fn(value)=>if value>=power*period{value-power*period}else{value});
 let q:u32=if rest>=denominator*3{3}else{if rest>=denominator*2{2}else{if rest>=denominator{1}else{0}}};
 let fraction=rest-int_from_f64(f64_from_u32(q)).fold(fn(v)=>v,fn(unit)=>0)*denominator;
 let up=fraction*2>=denominator;
 let numerator=if up{fraction-denominator}else{fraction};
 let n=word_and(q+choose(up,1,0),3);
 let shift=i32_from_f64(f64_from_u32(shift)).fold(fn(v)=>v,fn(unit)=>0);
 let y=libm.scalbn(f64_from_int(numerator),-shift)*1.57079632679489661923f64;
 return if word_and(f32_bits(x),2147483648)==0{Reduction{quadrant:n,value:y}}else{Reduction{quadrant:word_and(4-n,3),value:-y}};
}
fn reduction(x:f32)->Reduction{
 if word_and(f32_bits(x),2147483647)>=1305022427{return large_reduction(x);}
 let x=f64_from_f32(x);
 let n=(x*0.636619772367581382433f64+6755399441055744.0f64)-6755399441055744.0f64;
 let count=i32_from_f64(n).fold(fn(v)=>v,fn(unit)=>0);
 let quadrant=u32_from_f64(f64_from_i32(rem_or(count,4,0)+4)).fold(fn(v)=>v,fn(unit)=>0);
 return Reduction{quadrant:word_and(quadrant,3),value:(x-n*1.57079631090164184570f64)-n*0.0000000158932547735281966916f64};
}

pub fn sinf(x:f32)->f32{
 let bits=f32_bits(x);let ix=word_and(bits,2147483647);let negative=word_and(bits,2147483648)!=0;
 let wide=f64_from_f32(x);
 if ix<=1061752794{
  if ix<964689920{return x;}
  return sine_kernel(wide);
 }
 if ix<=1081824209{
  if ix<=1075235811{return if negative{-cosine_kernel(wide+1.5707963267948966f64)}else{cosine_kernel(wide-1.5707963267948966f64)};}
  return sine_kernel(if negative{-(wide+3.141592653589793f64)}else{-(wide-3.141592653589793f64)});
 }
 if ix<=1088565717{
  if ix<=1085271519{return if negative{cosine_kernel(wide+4.71238898038469f64)}else{-cosine_kernel(wide-4.71238898038469f64)};}
  return sine_kernel(if negative{wide+6.283185307179586f64}else{wide-6.283185307179586f64});
 }
 if ix>=2139095040{return x-x;}
 let reduced=reduction(x);let q=reduced.quadrant;let y=reduced.value;
 return if q==0{sine_kernel(y)}else{if q==1{cosine_kernel(y)}else{if q==2{sine_kernel(-y)}else{-cosine_kernel(y)}}};
}
pub fn cosf(x:f32)->f32{
 let bits=f32_bits(x);let ix=word_and(bits,2147483647);let negative=word_and(bits,2147483648)!=0;
 let wide=f64_from_f32(x);
 if ix<=1061752794{
  if ix<964689920{return 1.0;}
  return cosine_kernel(wide);
 }
 if ix<=1081824209{
  if ix>1075235811{return -cosine_kernel(if negative{wide+3.141592653589793f64}else{wide-3.141592653589793f64});}
  return sine_kernel(if negative{wide+1.5707963267948966f64}else{1.5707963267948966f64-wide});
 }
 if ix<=1088565717{
  if ix>1085271519{return cosine_kernel(if negative{wide+6.283185307179586f64}else{wide-6.283185307179586f64});}
  return sine_kernel(if negative{-wide-4.71238898038469f64}else{wide-4.71238898038469f64});
 }
 if ix>=2139095040{return x-x;}
 let reduced=reduction(x);let q=reduced.quadrant;let y=reduced.value;
 return if q==0{cosine_kernel(y)}else{if q==1{sine_kernel(-y)}else{if q==2{-cosine_kernel(y)}else{sine_kernel(y)}}};
}
pub fn tanf(x:f32)->f32{
 let bits=f32_bits(x);let ix=word_and(bits,2147483647);let negative=word_and(bits,2147483648)!=0;
 let wide=f64_from_f32(x);
 if ix<=1061752794{
  if ix<964689920{return x;}
  return tangent_kernel(wide,false);
 }
 if ix<=1081824209{
  if ix<=1075235811{return tangent_kernel(if negative{wide+1.5707963267948966f64}else{wide-1.5707963267948966f64},true);}
  return tangent_kernel(if negative{wide+3.141592653589793f64}else{wide-3.141592653589793f64},false);
 }
 if ix<=1088565717{
  if ix<=1085271519{return tangent_kernel(if negative{wide+4.71238898038469f64}else{wide-4.71238898038469f64},true);}
  return tangent_kernel(if negative{wide+6.283185307179586f64}else{wide-6.283185307179586f64},false);
 }
 if ix>=2139095040{return x-x;}
 let reduced=reduction(x);
 return tangent_kernel(reduced.value,word_and(reduced.quadrant,1)!=0);
}
pub fn sincosf(x:f32)->Vec2<f32>{return vec2(sinf(x),cosf(x));}
