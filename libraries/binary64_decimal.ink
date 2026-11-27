module ink.knowledge.binary64_decimal;

// Convert the exact IEEE 754 rounding interval to integer arithmetic.
// Number::toString's nearest, ties-to-even choice makes authoring JSON stable
// across hosts. No floating-point approximation chooses a digit.
record Interval {
    numerator: Int,
    denominator: Int,
    below: Int,
    above: Int,
    inclusive: Bool,
    exponent: i32,
}
record Power { remaining: u32, factor: Int, result: Int, }
record Digit { rest: Int, value: u64, }
record Search { interval: Interval, coefficient: u64, found: Bool, }

fn magnitude(n: i32) -> u32 {
    return u32_from_f64(f64_from_i32(if n < 0 { 0 - n } else { n })).fold(fn(value) => value, fn(unit) => 0);
}

fn pow(base: Int, exponent: u32) -> Int {
    let initial = Power { remaining: exponent, factor: base, result: 1 };
    let answer = repeat_until(11, initial, fn(p) => p.remaining == 0,
        fn(i) => fn(p) => Power {
            remaining: wrapping_shr(p.remaining, 1),
            factor: if p.remaining == 1 { p.factor } else { p.factor * p.factor },
            result: if (p.remaining & 1) == 0 { p.result } else { p.result * p.factor },
        });
    return answer.result;
}

fn multiply(interval: Interval, factor: Int) -> Interval {
    return Interval { ..interval, numerator: interval.numerator * factor,
        below: interval.below * factor, above: interval.above * factor };
}

fn normalize(interval: Interval) -> Interval {
    if interval.numerator < interval.denominator {
        return Interval { ..multiply(interval, 10), exponent: interval.exponent - 1 };
    }
    if interval.numerator >= interval.denominator * 10 {
        return Interval { ..interval, denominator: interval.denominator * 10, exponent: interval.exponent + 1 };
    }
    return interval;
}

fn interval(bits: u64) -> Interval {
    let encoded = i32_from_f64(f64_from_u64(wrapping_shr(bits, 52))).fold(fn(value) => value, fn(unit) => 0);
    let fraction = bits & 4503599627370495;
    let significand = if encoded == 0 { fraction } else { fraction + 4503599627370496 };
    let binary_exponent = if encoded == 0 { -1074 } else { encoded - 1075 };
    let leading = i32_from_f64(f64_from_u32(63 - leading_zeros(significand))).fold(fn(value) => value, fn(unit) => 0) + binary_exponent;
    let decimal_exponent = i32_from_f64(floor(f64_from_i32(leading) * 0.3010299956639812f64)).fold(fn(value) => value, fn(unit) => 0);
    let significand_int = int_from_f64(f64_from_u64(significand)).fold(fn(value) => value, fn(unit) => 0);
    // A normal power of two has half-sized spacing on the lower side.
    // At the normal/subnormal boundary the spacing remains uniform.
    let raw = Interval { numerator: significand_int * 4, denominator: 4,
        below: if encoded > 1 && fraction == 0 { 1 } else { 2 }, above: 2,
        inclusive: (significand & 1) == 0, exponent: decimal_exponent };
    let binary = if binary_exponent < 0 {
        Interval { ..raw, denominator: raw.denominator * pow(2, magnitude(binary_exponent)) }
    } else { multiply(raw, pow(2, magnitude(binary_exponent))) };
    let decimal = if decimal_exponent < 0 { multiply(binary, pow(10, magnitude(decimal_exponent))) }
        else { Interval { ..binary, denominator: binary.denominator * pow(10, magnitude(decimal_exponent)) } };
    return normalize(normalize(decimal));
}

fn digit(interval: Interval) -> Digit {
    let initial = Digit { rest: interval.numerator, value: 0 };
    return repeat_until(9, initial, fn(d) => d.rest < interval.denominator,
        fn(i) => fn(d) => Digit { rest: d.rest - interval.denominator, value: d.value + 1 });
}

fn inside(distance: Int, radius: Int, inclusive: Bool) -> Bool {
    return distance < radius || (inclusive && distance == radius);
}

fn next(search: Search) -> Search {
    let interval = search.interval;
    let digit = digit(interval);
    let coefficient = search.coefficient * 10 + digit.value;
    let lower = inside(digit.rest, interval.below, interval.inclusive);
    let upper_distance = interval.denominator - digit.rest;
    let upper = inside(upper_distance, interval.above, interval.inclusive);
    if lower || upper {
        let round_up = upper && (!lower || upper_distance < digit.rest ||
            (upper_distance == digit.rest && (coefficient & 1) != 0));
        return Search { ..search, coefficient: if round_up { coefficient + 1 } else { coefficient }, found: true };
    }
    let rest = Interval { ..interval, numerator: digit.rest };
    return Search { interval: Interval { ..multiply(rest, 10), exponent: interval.exponent - 1 },
        coefficient: coefficient, found: false };
}

fn digits(value: u64) -> String {
    let initial = Digits { value: value, text: "" };
    let result = repeat_until(20, initial, fn(item) => item.value == 0 && item.text != "",
        fn(i) => fn(item) => add_digit(item));
    return result.text;
}

record Digits { value: u64, text: String, }
fn add_digit(item: Digits) -> Digits {
    let index = word_narrow_u64_to_u32(rem_or(item.value, 10, 0));
    let char = string_slice("0123456789", index, index + 1).fold(fn(text) => text, fn(unit) => "");
    return Digits { value: quot_or(item.value, 10, 0), text: string_concat(char, item.text) };
}

record Decimal { coefficient: u64, exponent: i32, }
fn remove_zero(number: Decimal) -> Decimal {
    return Decimal { coefficient: quot_or(number.coefficient, 10, 0), exponent: number.exponent + 1 };
}

fn zeros(count: u32) -> String {
    return string_slice("000000000000000000000", 0, count).fold(fn(text) => text, fn(unit) => "");
}

fn display(number: Decimal) -> String {
    let decimal = repeat_until(17, number, fn(n) => rem_or(n.coefficient, 10, 0) != 0, fn(i) => fn(n) => remove_zero(n));
    let text = digits(decimal.coefficient);
    let size = string_byte_len(text);
    let point = i32_from_f64(f64_from_u32(size)).fold(fn(value) => value, fn(unit) => 0) + decimal.exponent;
    if point > 0 && point <= 21 {
        let index = magnitude(point);
        if index >= size { return string_concat(text, zeros(index - size)); }
        return string_concat(string_slice(text, 0, index).fold(fn(text) => text, fn(unit) => ""),
            string_concat(".", string_slice(text, index, size).fold(fn(text) => text, fn(unit) => "")));
    }
    if point > -6 && point <= 0 {
        return string_concat("0.", string_concat(zeros(magnitude(point)), text));
    }
    let exponent = point - 1;
    let mantissa = if size == 1 { text } else { string_concat(string_slice(text, 0, 1).fold(fn(text) => text, fn(unit) => ""),
        string_concat(".", string_slice(text, 1, size).fold(fn(text) => text, fn(unit) => ""))) };
    let marker = if exponent < 0 { "e-" } else { "e+" };
    return string_concat(mantissa, string_concat(marker, digits(word_widen_u32_to_u64(magnitude(exponent)))));
}

fn positive(value: f64) -> String {
    if value < 9007199254740992.0f64 && value == trunc(value) {
        return digits(u64_from_f64(value).fold(fn(value) => value, fn(unit) => 0));
    }
    let initial = Search { interval: interval(f64_bits(value)), coefficient: 0, found: false };
    // Every finite binary64 can round-trip through 17 significant digits.
    let result = repeat_until(17, initial, fn(s) => s.found, fn(i) => fn(s) => next(s));
    return display(Decimal { coefficient: result.coefficient, exponent: result.interval.exponent });
}

// Finite binary64 values map to a shortest decimal number token. Both zeros
// use "0", just as JSON.stringify does. Infinities and NaN return None.
fn finite(value: f64) -> Option<String> {
    if !is_finite(value) { return None; }
    if value == 0.0f64 { return Some("0"); }
    if value < 0.0f64 { return Some(string_concat("-", positive(0.0f64 - value))); }
    return Some(positive(value));
}
