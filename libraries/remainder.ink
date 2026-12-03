module Ink.Numerics.Remainder;

// Exact binary significand reduction. The callers bound the divisor to 24 or
// 53 bits, so doubling a proper remainder fits its selected unsigned word.
fn reduce_word<T>(numerator:T,divisor:T,steps:u32)->T {
    return repeat_until(steps,rem_or(numerator,divisor,0),fn(value)=>value==0,
        fn(index,value)=>rem_or(wrapping_shl(value,1),divisor,0));
}

// Truncated-quotient remainder, including signed zero. Arithmetic exceptional
// results use the language's canonical quiet NaN; no float division is used.
pub fn f32_remainder(x:f32,y:f32)->f32 {
    let xb=f32_bits(x);let yb=f32_bits(y);
    let sign=word_and(xb,2147483648);let ax=word_and(xb,2147483647);let ay=word_and(yb,2147483647);
    if ax>=2139095040 || ay>2139095040 || ay==0 {return f32_from_bits(2143289344);}
    if ax<ay {return x;}
    if ax==ay {return f32_from_bits(sign);}
    let ex=wrapping_shr(ax,23);let ey=wrapping_shr(ay,23);
    let mx=word_or(word_and(ax,8388607),choose(ex==0,0,8388608));
    let my=word_or(word_and(ay,8388607),choose(ey==0,0,8388608));
    let ex=choose(ex==0,1,ex);let ey=choose(ey==0,1,ey);
    if ex<ey {return x;}
    let r=reduce_word<u32>(mx,my,ex-ey);
    if r==0 {return f32_from_bits(sign);}
    let highest=31-leading_zeros(r);
    if ey+highest<24 {return f32_from_bits(word_or(sign,wrapping_shl(r,ey-1)));}
    let fraction=word_and(wrapping_shl(r,23-highest),8388607);
    let exponent=wrapping_shl(ey+highest-23,23);
    return f32_from_bits(word_or(sign,word_or(exponent,fraction)));
}

pub fn f64_remainder(x:f64,y:f64)->f64 {
    let xb=f64_bits(x);let yb=f64_bits(y);
    let sign=word_and(xb,9223372036854775808);let ax=word_and(xb,9223372036854775807);let ay=word_and(yb,9223372036854775807);
    if ax>=9218868437227405312 || ay>9218868437227405312 || ay==0 {return f64_from_bits(9221120237041090560);}
    if ax<ay {return x;}
    if ax==ay {return f64_from_bits(sign);}
    let ex=word_narrow_u64_to_u32(wrapping_shr(ax,52));let ey=word_narrow_u64_to_u32(wrapping_shr(ay,52));
    let mx=word_or(word_and(ax,4503599627370495),choose(ex==0,0,4503599627370496));
    let my=word_or(word_and(ay,4503599627370495),choose(ey==0,0,4503599627370496));
    let ex=choose(ex==0,1,ex);let ey=choose(ey==0,1,ey);
    if ex<ey {return x;}
    let r=reduce_word<u64>(mx,my,ex-ey);
    if r==0 {return f64_from_bits(sign);}
    let highest=63-leading_zeros(r);
    if ey+highest<53 {return f64_from_bits(word_or(sign,wrapping_shl(r,ey-1)));}
    let fraction=word_and(wrapping_shl(r,52-highest),4503599627370495);
    let exponent=wrapping_shl(word_widen_u32_to_u64(ey+highest-52),52);
    return f64_from_bits(word_or(sign,word_or(exponent,fraction)));
}
