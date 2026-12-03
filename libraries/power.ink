module ink.knowledge.power;
import "std:libm" as libm;

// F32 power, derived from the pure libm 0.2.16 powf operation sequence.
// Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
// Developed at SunPro, a Sun Microsystems, Inc. business.
// Permission to use, copy, modify, and distribute this software is freely
// granted, provided that this notice is preserved.
// See LIBM-NOTICE.md. No implicit host-libm replacement authority.
record Split{hi:f32,lo:f32,}
fn high(x:f32)->f32{return f32_from_bits(word_and(f32_bits(x),4294963200));}
fn signed(x:u32)->i32{return i32_from_f32(f32_from_u32(x)).fold(fn(v)=>v,fn(unit)=>0);}
fn unsigned(x:i32)->u32{return u32_from_f32(f32_from_i32(x)).fold(fn(v)=>v,fn(unit)=>0);}
fn integer_kind(bits:u32)->u32{
 if bits>=1266679808{return 2;}
 if bits<1065353216{return 0;}
 let shift=150-wrapping_shr(bits,23);
 let integer=wrapping_shr(bits,shift);
 return if wrapping_shl(integer,shift)==bits{2-word_and(integer,1)}else{0};
}
fn huge_log(ax:f32)->Split{
 let t=ax-1.0;
 let w=(t*t)*(0.5-t*(0.333333333333-t*0.25));
 let u=1.4426879883*t;
 let v=t*0.0000070526075433-w*1.4426950216;
 let hi=high(u+v);
 return Split{hi:hi,lo:v-(hi-u)};
}
fn ordinary_log(ax:f32,ix:u32)->Split{
 let subnormal=ix<8388608;
 let ix=f32_bits(if subnormal{ax*16777216.0}else{ax});
 let n=signed(wrapping_shr(ix,23))-127-choose(subnormal,24,0);
 let j=word_and(ix,8388607);
 let k:u32=choose(j>1885297 && j<6140887,1,0);
 let carry=j>=6140887;
 let n=n+choose(carry,1,0);
 let ix=word_or(j,1065353216)-choose(carry,8388608,0);
 return normalized_log(Normalized{bits:ix,exponent:n,interval:k});
}
record Normalized{bits:u32,exponent:i32,interval:u32,}
fn normalized_log(input:Normalized)->Split{
 let ix=input.bits;let n=input.exponent;let k=input.interval;
 let ax=f32_from_bits(ix);let bp=choose(k==0,1.0,1.5);
 let u=ax-bp;let v=1.0/(ax+bp);let s=u*v;let sh=high(s);
 let th=f32_from_bits(word_or(word_and(wrapping_shr(ix,1),4294963200),536870912)+4194304+wrapping_shl(k,21));
 let tl=ax-(th-bp);
 let sl=v*((u-sh*th)-sh*tl);
 let s2=s*s;
 let r=s2*s2*(0.60000002384+s2*(0.42857143283+s2*(0.33333334327+s2*(0.27272811532+s2*(0.23066075146+s2*0.20697501302)))));
 let r=r+sl*(sh+s);let s2=sh*sh;let th=high(3.0+s2+r);
 let tl=r-((th-3.0)-s2);
 let u=sh*th;let v=sl*th+tl*s;
 let ph=high(u+v);let pl=v-(ph-u);
 let zh=0.96191406250*ph;
 let zl= -0.00011736857402*ph+pl*0.96179670095+choose(k==0,0.0,0.00000156322085);
 let t=f32_from_i32(n);let dp=choose(k==0,0.0,0.584960938);
 let hi=high(((zh+zl)+dp)+t);
 return Split{hi:hi,lo:zl-(((hi-t)-dp)-zh)};
}
fn signed_scale(value:f32,n:i32)->f32{
 let bits=f32_bits(value);
 if signed(wrapping_shr(bits,23))+n<=0{return libm.scalbnf(value,n);}
 let delta=wrapping_shl(unsigned(choose(n<0,-n,n)),23);
 return f32_from_bits(if n<0{bits-delta}else{bits+delta});
}
fn exponential_fraction(ph:f32,pl:f32,n:i32)->f32{
 let t=f32_from_bits(word_and(f32_bits(pl+ph),4294934528));
 let u=t*0.693145752;
 let v=(pl-(t-ph))*0.69314718246+t*0.00000142860654;
 let z=u+v;let w=v-(z-u);let t=z*z;
 let t1=z-t*(0.16666667163+t*(-0.0027777778450+t*(0.000066137559770+t*(-0.0000016533901999+t*0.000000041381369442))));
 let r=(z*t1)/(t1-2.0)-(w+z*w);
 return signed_scale(1.0-(r-z),n);
}
fn exponential(ph:f32,pl:f32)->f32{
 let z=pl+ph;let bits=f32_bits(z);let magnitude=word_and(bits,2147483647);
 if magnitude<=1056964608{return exponential_fraction(ph,pl,0);}
 let k=signed(wrapping_shr(magnitude,23))-127;
 let rounded=bits+wrapping_shr(8388608,unsigned(k+1));
 let exponent=signed(wrapping_shr(word_and(rounded,2147483647),23))-127;
 let t=f32_from_bits(word_and(rounded,word_not(wrapping_shr(8388607,unsigned(exponent)))));
 let n=signed(wrapping_shr(word_or(word_and(rounded,8388607),8388608),unsigned(23-exponent)));
 return exponential_fraction(ph-t,pl,choose(word_and(bits,2147483648)!=0,-n,n));
}
fn product(sign:f32,y:f32,log:Split)->f32{
 let y1=high(y);let pl=(y-y1)*log.hi+y*log.lo;let ph=y1*log.hi;
 let z=pl+ph;let bits=f32_bits(z);let magnitude=word_and(bits,2147483647);
 if word_and(bits,2147483648)==0{
  if bits>1124073472{return sign*1.0e30*1.0e30;}
  if bits==1124073472 && pl+0.000000042995665694>z-ph{return sign*1.0e30*1.0e30;}
 }
 if magnitude>1125515264{return sign*1.0e-30*1.0e-30;}
 if bits==3272998912 && pl<=z-ph{return sign*1.0e-30*1.0e-30;}
 return sign*exponential(ph,pl);
}
fn general(ax:f32,ix:u32,y:f32,iy:u32,sign:f32)->f32{
 if iy>1291845632{
  if ix<1065353208{return if y<0.0{sign*1.0e30*1.0e30}else{sign*1.0e-30*1.0e-30};}
  if ix>1065353223{return if y>0.0{sign*1.0e30*1.0e30}else{sign*1.0e-30*1.0e-30};}
  return product(sign,y,huge_log(ax));
 }
 return product(sign,y,ordinary_log(ax,ix));
}
pub fn powf(x:f32,y:f32)->f32{
 let xb=f32_bits(x);let yb=f32_bits(y);let ix=word_and(xb,2147483647);let iy=word_and(yb,2147483647);
 let negative=word_and(xb,2147483648)!=0;let inverse=word_and(yb,2147483648)!=0;
 if iy==0 || xb==1065353216{return 1.0;}
 if ix>2139095040 || iy>2139095040{return x+y;}
 let kind=if negative{integer_kind(iy)}else{0};
 if iy==2139095040{
  if ix==1065353216{return 1.0;}
  return if ix>1065353216{if inverse{0.0}else{y}}else{if inverse{-y}else{0.0}};
 }
 if iy==1065353216{return if inverse{f32_div(1.0,x)}else{x};}
 if yb==1073741824{return x*x;}
 if yb==1056964608 && !negative{return sqrt(x);}
 let ax=f32_from_bits(ix);
 if ix==2139095040 || ix==0 || ix==1065353216{
  let z=if inverse{f32_div(1.0,ax)}else{ax};
  if negative{
   if ix==1065353216 && kind==0{return f32_div(z-z,z-z);}
   if kind==1{return -z;}
  }
  return z;
 }
 if negative && kind==0{return f32_div(x-x,x-x);}
 return general(ax,ix,y,iy,choose(negative && kind==1,-1.0,1.0));
}
