# Authored deterministic mathematics

`libm.ink` contains ordinary Ink algorithms. Calling one selects its stated
floating-point operation sequence. It does not grant a compiler permission to
replace a host math call, relax a numerical contract, or choose a CPU/GPU plan.
These routines require round-to-nearest, ties-to-even, gradual underflow and
separate multiply/add operations, as provided by Ink's CPU float primitives.
Floating-point exception flags and errno are not observable Ink state.
Existing primitive arithmetic canonicalizes NaNs; a direct return preserves its
input bits. Binary64 intermediates currently require a CPU-capable target;
unsupported GPU lowering must reject rather than silently reduce precision.

The exponential, hypotenuse and exponent-scaling algorithms are derived from
the pure generic paths in Rust `libm` **0.2.16** (default features disabled),
commit `dfd2203a4d6110820ad7bb65cafe1bf331a03a3d`, directory `libm` in
<https://github.com/rust-lang/compiler-builtins>. Upstream numerical error
analysis is not an Ink proof. Finite comparison corpora do not prove correct
rounding for all inputs or equality with a platform's native math library.
`expf_wide` explicitly composes the binary64 exponential and F32 narrowing;
it is distinct from `expf` and neither is an automatic replacement for the other.

Upstream Sun notices (also retained in the source):

Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
Developed at SunPro, a Sun Microsystems, Inc. business.
Permission to use, copy, modify, and distribute this software is freely granted,
provided that this notice is preserved.

Copyright (C) 2004 by Sun Microsystems, Inc. All rights reserved.
Permission to use, copy, modify, and distribute this software is freely granted,
provided that this notice is preserved.

The remaining Rust libm code is MIT licensed:

Copyright (c) 2018 Jorge Aparicio

Copyright © 2005-2020 Rich Felker, et al.

Permission is hereby granted, free of charge, to any person obtaining a copy of
this software and associated documentation files (the "Software"), to deal in
the Software without restriction, including without limitation the rights to
use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of
the Software, and to permit persons to whom the Software is furnished to do so,
subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
