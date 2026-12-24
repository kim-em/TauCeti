/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Basic.Real.ConjExponents
import scripts.DocRoles

set_option doc.verso true

/-!
# Real powers

A finite weighted sum of real powers is positive when the weights are nonnegative with
positive total mass and the entries at positive weights are positive. Entries at zero weights
are unrestricted.

The inverse square root is the real power with exponent $`-1/2`: $`(\sqrt{x})^{-1} = x^{-1 / 2}`.
Like Mathlib's {name}`Real.sqrt_eq_rpow`, this holds for every real $`x`. For $`x < 0` both sides
vanish: the square root is $`0`, and
{forward_lean (ns := Real)}`x ^ y = exp (log x * y) * cos (y * π)` has the factor
$`\cos (-\pi / 2) = 0`. This is the form in which a kernel $`1 / \sqrt{d}` is compared with the
singular powers $`|x - c|^{-1/2}`. For $`0 \le t`, its natural powers are
$`(\sqrt{t}{)^{-1}}^n = t^{-n/2}`, the factor of a parabolic scaling, and likewise its real powers
are $`(\sqrt{t}{)^{-1}}^x = t^{-x/2}`. Splitting $`1 - x^2 = (1 - x) (1 + x)` gives
$`(1 - x) (1 - x^2)^{-1/2} = \sqrt{1 - x} / \sqrt{1 + x}`, again for every real $`x`.

Eventually along a filter on which $`x` is positive, the power $`x^q` is
{forward_lean (ns := Real)}`exp (q * log x)`. This is the form in which power weights $`x^q` are
compared with exponential tilting weights. In particular the two-ended power weight is a hyperbolic
cosine of the logarithm: {forward_lean (ns := Real)}`x ^ p + x ^ (-p) = 2 * cosh (p * log x)` for
$`0 < x`, that is, $`e^{py} + e^{-py} = 2 \cosh(p y)` at $`x = e^y`.

The square root of a natural power of a nonnegative real is the real power with half the exponent:
$`\sqrt{x^n} = x^{n / 2}`. This is the form in which a determinant $`\det (c \cdot G) = c^n \det G`
of an $`n \times n` matrix contributes to a volume density $`\sqrt{\det G}`.

In particular $`x^{3 / 2} = x \cdot \sqrt{x}`.

A real power of a nonnegative base can also be written as a power of its square:
$`(x^2)^{s / 2} = x^s`, and as the square of a power: $`(x^{s / 2})^2 = x^s`.

For $`i < d`, comparing the $`(d - i)`-th root $`x^{1 / (d - i)}` with $`y` is comparing $`x` with
the natural power $`y^{d - i}`, the form in which spectral values of polynomials are bounded.
For $`0 \le X`, a lower bound $`X^{1 / J} \le x` by a root gives $`X^{s / J} \le x^s` for every
$`s \ge 0`.

For $`n \ne 0`, the $`n`-th power of $`x^{1 - 1/n}` is $`x^{n - 1}` for nonnegative $`x`, the form
in which the volume factor $`V^{1 - 1/n}` of an isoperimetric inequality is raised to the $`n`-th
power. For $`n \ne 0` and nonnegative $`x`, a bound $`n \cdot x^{1 / n} \le t` on an $`n`-th root
gives $`x \le (t / n)^n`, the power form of an arithmetic-geometric mean inequality. Conversely, for
$`0 < b`, $`0 \le a`, $`0 \le D` and $`n \ne 0`, a bound
$`b^{\binom{n}{2}} m^n \le a^{\binom{n}{2}} D` gives $`m \le (a / b)^{(n - 1) / 2} D^{1 / n}`, the
root form of Hermite's inequality for the minimum of a form.

Rescaling a power law: if $`X \le N` and $`C = C_0 N / R^{\alpha} / 2`, then
$`C_0 (r / R)^{\alpha} X \le 2 (C r^{\alpha})` for $`r \ge 0`, $`R > 0` and $`C_0 \ge 0`.

A natural power $`b^n` with $`1 \le b` and $`n \le \delta r` is at most $`(b^{\delta})^r`, which
turns a degree bound with a real factor $`\delta` into a bound by an $`r`-th power.

For a positive base $`a`, the real powers $`(a^{n + 1})^B` and $`(a^n)^C` multiply to
$`a^B \cdot (a^{B + C})^n`, a geometric term in $`n`. This is how dyadic annuli are summed against a
geometric series. For $`1 \le b`, moving the exponent of $`b^{s y}` to $`s x` with $`|x - y| \le L`
costs at most the factor $`b^{|s| L}`. This compares dyadic weights $`2^{s j}` and $`2^{s k}` at
nearby indices. For $`1 \le b`, $`s \le 0` and $`y \le x`,
$`b^{s x} b^{-s y} = b^{s (x - y)} \le 1`: a weight of nonpositive regularity at a larger index
absorbs the inverse weight at a smaller one. For $`0 < b` the weights cancel exactly:
$`b^{-s x} b^{s x} = 1`. For $`0 < x`, exponents add along a chain,
$`x^{b - a} x^{c - b} = x^{c - a}`, and a natural power $`x^{n - j}` with $`j \le n` enters such a
chain as the real power $`x^{(n : \mathbb{R}) - j}`. This is the bookkeeping of the diameter powers
$`h^{j - n/p}` in scaled Sobolev estimates. For $`0 < x` and natural numbers $`a \le b`,
$`(x^a / x^b)^M = x^{-(M |b - a|)}`, the form of the off-diagonal decay $`2^{-M |j - k|}` between
dyadic indices $`j` and $`k`.

The geometric weight $`(b^{-s})^d` cancels the excess of the dyadic weight $`b^{s (d + k)}`
over $`b^{s k}`, which is how the pieces of higher index are summed against a geometric series.
For $`0 \le x`, the real powers $`((x^n)^{-1})^r = (x^{-r})^n` of the dyadic weights $`2^{-n}`
are likewise geometric in $`n`.

If $`0 \le x`, $`x \le R` and $`x^{-1} \le R`, then
{forward_lean}`(x : ℝ) ^ (a : ℝ) ≤ (R : ℝ) ^ |a|` for every real $`a`. This bounds powers of a level
confined to an interval bounded away from zero. At $`x = 0`, where $`0^{-1} = 0`, the hypotheses
reduce to $`0 \le R`.

A power $`x^y` of a nonnegative real with exponent $`0 \le y \le 1` is at most $`1 + x`, which
bounds the fractional powers $`T^{\alpha / 2}` and $`\sqrt{T}` of a time horizon uniformly by
$`1 + T`.

A positive power $`x \mapsto x^a` maps the open unit interval onto itself, with inverse
$`y \mapsto y^{a^{-1}}`. This is the image needed when a change of variables $`y = x^a` is performed
on $`(0, 1)`.

A real number whose natural powers grow at most polynomially, $`r^n \le C \cdot (1 + n)^s` for all
$`n`, is at most $`1`. This is how a spectral radius bound is read off from polynomially growing
norms, as for the monomials of a weighted Sobolev algebra.
Likewise, if $`n^b \le C \cdot n^a` for every natural number $`n`, then $`b \le a`; this is how a
power-law exponent is read off from testing an inequality on $`n` copies of one vector.
If $`c^e` is bounded for all $`c > 0`, then $`e = 0`; this is how a scaling argument pins an
exponent.

On $`(0, \infty)` every real power $`u \mapsto u^t` is quasiconvex, being monotone for $`t \ge 0`
and antitone for $`t \le 0`. On the whole real line, the positive part raised to a power,
$`t \mapsto (\max t 0)^q`, is monotone for $`0 \le q` and convex for $`1 \le q`.

A two-sided real exponential with positive decay rate is little-o of every real power of
$`|x|` outside compact subsets of the real line.

On a seminormed group, the truncated cusp $`x \mapsto \min (\|x\|^a) 1` is bounded by $`1`. On a
normed group and for $`x \ne 0`, the truncated power $`y \mapsto \max \|x\| \|y\|^p` is positive and
continuous.

A positive real raised to a finitely supported sum of exponents is the product of the powers:
$`a^{\sum_i f(i)} = \prod_i a^{f(i)}`, the {name}`finsum` form of {name}`Real.rpow_sum_of_pos`.
Likewise a real power of a finitely supported product of nonnegative reals is the product of the
powers: $`\left(\prod_i f(i)\right)^r = \prod_i f(i)^r`.

An exponential upper bound on a nonnegative base passes to its nonnegative real powers: if
$`0 \le A \le e^{-t}` and $`0 \le c`, then $`A^c \le e^{-c t}`. This is how a bound
$`|q| \le e^{-t}` on a nome is turned into bounds on the fractional powers $`|q|^c` in a product
estimate.

A nonnegative factor splits off a real power of any real number, including a negative one:
$`(a t)^z = a^z t^z` for $`0 \le a`. For $`t < 0` both sides carry the factor $`\cos(z(\pi))`. This
is the form in which a positive rescaling is pulled out of a power without a sign hypothesis.

A common nonnegative factor comes out of a product of two real powers whose exponents sum to $`1`:
$`(t x)^a (t y)^b = t x^a y^b` for $`0 \le t` and $`a + b = 1`, with no condition on the signs of
$`x`, $`y`, $`a` and $`b`. For nonnegative bases and weights this is the homogeneity of the
two-point weighted geometric mean, and it is how a common factor is pulled out of the bound
$`A^{1 - \theta} B^{\theta}` produced by an interpolation argument. The powers $`N^{\beta}_0` and
$`N^{\beta}_1` of a nonnegative base in such a bound recombine as
$`(N^{\beta}_0)^a (N^{\beta}_1)^b = N^{\beta_0 a + \beta_1 b}` when that exponent is nonzero,
typically $`N` itself when the boundary exponents interpolate to $`1`.

A bound $`s^p u \le M` with $`s, u \ge 0` splits as $`s^{p \theta} u \le M^{\theta} u^{1 - \theta}`
for every $`\theta \ge 0`. This trades part of a power of a cutoff for a power of its maximum.

For nonnegative $`a`, $`C`, $`I` and $`q > 0`, a bound $`a \le C \cdot I^{1 / q}` is equivalent to
its $`q`-th power $`a^q \le C^q \cdot I`. This is how a domination estimate by an $`L^q` norm is
compared with the corresponding integral of $`q`-th powers.

## Main results

* {forward}`ENNReal.toReal_rpow_inv_toReal_pos`: positivity of $`r^{1 / r}` for a nonzero exponent,
  including the convention $`\infty^{1 / \infty} = 1`.

* {forward}`Real.sum_mul_rpow_nonneg` and {forward}`Real.sum_mul_rpow_pos`: nonnegativity and
  positivity of finite weighted real-power sums on positive-weight support.
* {forward}`Real.prod_rpow_le_rpow_sum`: for $`0 \le p` and exponents of either sign,
  $`\prod_{j \in s} p^{r(j)} \le p^{\sum_{j \in s} r(j)}`, the finite form of
  {name}`Real.le_rpow_add`; for $`0 < p` it is the equality {name}`Real.rpow_sum_of_pos`. Adapted
  from Tau Ceti PR #49183 by sqrt-of-2.

* {forward}`Real.inv_sqrt_eq_rpow`: $`(\sqrt{x})^{-1} = x^{-1 / 2}` for every real $`x`.
* {forward}`Real.inv_sqrt_pow_eq_rpow`: $`(\sqrt{t}{)^{-1}}^n = t^{-n/2}` for $`0 \le t`.
* {forward}`Real.inv_sqrt_rpow_eq_rpow`: $`(\sqrt{t}{)^{-1}}^x = t^{-x/2}` for $`0 \le t` and real
  $`x`.
* {forward}`Real.one_sub_mul_one_sub_sq_rpow_neg_one_div_two`:
  $`(1 - x) (1 - x^2)^{-1/2} = \sqrt{1 - x} / \sqrt{1 + x}` for every real $`x`.
* {forward}`Real.rpow_eventuallyEq_exp_mul_log`:
  {forward_lean (ns := Real)}`x ^ q = exp (q * log x)` eventually along a filter on which $`x` is
  eventually positive.
* {forward}`Real.rpow_add_rpow_neg_eq_two_mul_cosh` and {forward}`Real.exp_rpow_add_exp_rpow_neg`:
  {forward_lean (ns := Real)}`x ^ p + x ^ (-p) = 2 * cosh (p * log x)` for $`0 < x`, and
  {forward_lean (ns := Real)}`exp y ^ p + exp y ^ (-p) = 2 * cosh (p * y)`.
* {forward}`Real.sqrt_pow_eq_rpow`: $`\sqrt{x^n} = x^{n / 2}` for $`0 \le x`.
* {forward}`Real.pow_sqrt_eq_rpow`: $`\sqrt{x}^n = x^{n / 2}` for $`0 \le x`.
* {forward}`Real.sq_rpow_div_two`: $`(x^2)^{s / 2} = x^s` for $`0 \le x`.
* {forward}`Real.rpow_div_two_sq`: $`(x^{s / 2})^2 = x^s` for $`0 \le x`.
* {forward}`Real.sqrt_rpow_sq`: $`(\sqrt{x}^y)^2 = x^y` for $`0 \le x`.
* {forward}`Real.rpow_one_div_natCast_sub_le_iff`:
  $`x^{1 / (d - i)} \le y \leftrightarrow x \le y^{d - i}` for $`i < d` and nonnegative $`x`, $`y`.
* {forward}`Real.rpow_div_le_rpow_of_rpow_one_div_le`: $`X^{1 / J} \le x \to X^{s / J} \le x^s` for
  $`0 \le X` and $`0 \le s`.
* {forward}`Real.rpow_one_sub_inv_natCast_pow`: $`(x^{1 - 1/n})^n = x^{n - 1}` for $`0 \le x` and
  $`n \ne 0`.
* {forward}`Real.le_div_pow_of_mul_rpow_inv_le`: $`n \cdot x^{1 / n} \le t \to x \le (t / n)^n` for
  $`0 \le x` and $`n \ne 0`.
* {forward}`Real.le_div_rpow_mul_rpow_of_pow_choose_two_mul_pow_le`:
  $`b^{\binom{n}{2}} m^n \le a^{\binom{n}{2}} D \to m \le (a / b)^{(n - 1) / 2} D^{1 / n}` for
  $`0 < b`, $`0 \le a`, $`0 \le D` and $`n \ne 0`.
* {forward}`Real.pow_le_rpow_pow_of_le_mul`: $`b^n \le (b^{\delta})^r` when $`1 \le b` and
  $`n \le \delta r`.
* {forward}`Real.pow_succ_rpow_mul_pow_rpow`:
  $`(a^{n + 1})^B \cdot (a^n)^C = a^B \cdot (a^{B + C})^n` for $`0 < a`.
* {forward}`Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul`: $`b^{s x} \le b^{|s| L} b^{s y}` when
  $`1 \le b` and $`|x - y| \le L`.
* {forward}`Real.rpow_mul_mul_rpow_neg_mul_le_one`: $`b^{s x} b^{-s y} \le 1` when $`1 \le b`,
  $`s \le 0` and $`y \le x`.
* {forward}`Real.pow_div_pow_pow_eq_rpow_of_le`: $`(x^a / x^b)^M = x^{-(M |b - a|)}` for $`0 < x`
  and $`a \le b`.
* {forward}`Real.rpow_mul_natCast_le_of_mem_Ico`, {forward}`Real.rpow_mul_natCast_le_of_mem_Ico'`:
  $`b^{s k} \le b^{|s| L} b^{s j}` and $`b^{s j} \le b^{|s| L} b^{s k}` when $`1 \le b` and
  the natural number $`k` lies in the window $`j - L \le k < j + L`.
* {forward}`Real.rpow_neg_pow_mul_rpow_mul_natCast_add`: $`(b^{-s})^d b^{s (d + k)} = b^{s k}` for
  $`0 < b` and natural numbers $`d`, $`k`.
* {forward}`Real.inv_pow_rpow`: $`((x^n)^{-1})^r = (x^{-r})^n` for $`0 \le x`.
* {forward}`Real.le_mul_rpow_neg_pow_of_rpow_mul_le`: $`x \le K (b^{-s})^j` when $`b^{s j} x \le K`
  and $`0 < b`.
* {forward}`Real.rpow_le_rpow_abs`: {forward_lean}`(x : ℝ) ^ (a : ℝ) ≤ (R : ℝ) ^ |a|` for
  $`0 \le x`, $`x \le R` and $`x^{-1} \le R`.
* {forward}`Real.rpow_le_rpow_abs_mul_rpow`: $`a^p \le L^{|p|} b^p` for positive $`a`, $`b` with
  $`a \le L b` and $`b \le L a`, and every real $`p`.
* {forward}`Real.rpow_le_one_add`: $`x^y \le 1 + x` for $`0 \le x` and $`0 \le y \le 1`.
* {forward}`Real.image_rpow_Ioo_zero_one`: a positive power maps the open unit interval onto itself.
* {forward}`Real.tendsto_pow_div_mul_sub_pow_atTop`:
  $`D^n / (n \omega (D^n - \rho^n)) \to (n \omega)^{-1}` as $`D \to \infty`.
* {forward}`Real.le_one_of_forall_pow_le_mul_rpow`: $`r \le 1` when $`r^n \le C \cdot (1 + n)^s` for
  all $`n`.
* {forward}`Real.le_of_forall_natCast_rpow_le_mul_rpow`: $`b \le a` when $`n^b \le C \cdot n^a` for
  all $`n`.
* {forward}`Real.eq_zero_of_forall_rpow_le`: $`e = 0` when $`c^e \le K` for all $`c > 0`.
* {forward}`Real.eq_zero_of_forall_zpow_rpow_le`: $`e = 0` when $`(b^k)^e \le K` for all
  $`k \in \mathbb{Z}` and some $`b > 1`.
* {forward}`Real.rpow_sub_le_div_of_ofReal_rpow_mul_le`: $`x^{a - b} \le C B / \Phi` in
  $`\mathbb{R}` from $`x^a \Phi \le C (x^b B)` in $`\mathbb{R}\ge0\infty`, for $`x > 0`,
  $`\Phi \ne 0` and $`B < \infty`.
* {forward}`TauCeti.exp_neg_mul_abs_isLittleO_abs_rpow_cocompact`: a positive-rate exponential beats
  every real power at both ends of the real line.
* {forward}`Real.rpow_le_exp_neg_mul`: $`A^c \le e^{-c t}` when $`0 \le A \le e^{-t}` and
  $`0 \le c`.
* {forward}`Real.rpow_eq_rpow_sub_one_mul`: $`t^s = t^{s - 1} t` for $`0 \le t` and $`s \ne 0`.
* {forward}`Real.rpow_one_sub_eq_inv_rpow_sub_one`: $`t^{1 - s} = (t^{s - 1})^{-1}` for $`0 \le t`.
* {forward}`Real.mul_rpow_of_nonneg_left`: $`(a t)^z = a^z t^z` for $`0 \le a` and every real $`t`.
* {forward}`Real.mul_rpow_mul_mul_rpow_of_add_eq_one`: $`(t x)^a (t y)^b = t x^a y^b` for $`0 \le t`
  and $`a + b = 1`, for all real $`x`, $`y`, $`a` and $`b`.
* {forward}`Real.rpow_rpow_mul_rpow_rpow_of_add_eq`: $`(x^y)^a (x^z)^b = x^w` for $`0 \le x` and
  $`y a + z b = w \ne 0`.
* {forward}`Real.le_rpow_mul_rpow_of_le_of_le`: $`P \le A` and $`P \le B` give
  $`P \le A^{\delta} B^{1 - \delta}` for $`0 \le P` and $`0 \le \delta \le 1`.
* {forward}`Real.le_mul_rpow_mul_rpow_of_le_of_le`: $`P \le K a^e` and $`P \le K a^{e - c} r` give
  $`P \le K a^{e - c \theta} r^{\theta}` for $`0 \le P`, $`0 \le K`, $`0 < a`, $`0 \le r` and
  $`0 \le \theta \le 1`.
* {forward}`Real.exists_rpow_mul_eq_geomMean_rpow`: for $`a, b, \theta > 0` and
  $`(1 - \theta) r_0 + \theta r_1 = 1`, a dilation factor $`c > 0` turns $`a`, $`b` into
  $`c^{\theta} a = m^r_0` and $`c^{\theta - 1} b = m^r_1`, where $`m = a^{1 - \theta} b^{\theta}`.
* {forward}`Real.rpow_mul_mul_le_rpow_mul_rpow`: $`s^p u \le M` gives
  $`s^{p \theta} u \le M^{\theta} u^{1 - \theta}` for $`0 \le s`, $`0 \le u` and $`0 \le \theta`.
* {forward}`Real.rpow_le_mul_of_mul_le_of_inv_le`: from $`a \cdot b \le K` and
  $`t^{-1} \le c \cdot b^q`, deduce $`a^q \le K^q \cdot c \cdot t`.
* {forward}`Real.le_mul_rpow_one_div_iff`:
  $`a \le C \cdot I^{1 / q} \leftrightarrow a^q \le C^q \cdot I` for nonnegative $`a`, $`C`, $`I`
  and $`0 < q`.
* {forward}`Real.exists_le_mul_rpow_lt_of_neg`: for $`0 < \varepsilon` and $`p < 0`, arbitrarily
  large $`R'` satisfy $`M \cdot R'^p < \varepsilon`.
* {forward}`Real.exists_pos_mul_rpow_lt`: for $`0 < \varepsilon` and a nonzero exponent $`\delta`,
  some $`r > 0` satisfies $`K \cdot r^{\delta} < \varepsilon`.
* {forward}`Real.rpow_sub_mul_mul_rpow_mul`: $`x^{(s - a) t} x^{a t} = x^{s t}` for $`0 < x`.
* {forward}`Real.rpow_sub_pow_mul_rpow_mul_natCast`: $`(x^{s - a})^n x^{a n} = x^{s n}` for
  $`0 < x`.
* {forward}`Real.rpow_sub_mul_rpow_sub`: $`x^{b - a} x^{c - b} = x^{c - a}` for $`0 < x`.
* {forward}`Real.pow_sub_eq_rpow_sub`: $`x^{n - j} = x^{(n : \mathbb{R}) - j}` for natural numbers
  $`j \le n`.
* {forward}`Real.rpow_neg_natCast_add`: $`x^{-(n + a)} = {x^{-1}}^n x^{-a}` for $`0 < x`.
* {forward}`Real.rpow_mul_le_rpow_add_one`: $`T^S \cdot x \le R'^{S + 1}` for $`0 < R' \le T`,
  $`x \le T` and $`S + 1 \le 0`.
* {forward}`Function.HasFiniteSupport.hasFiniteMulSupport_fun_rpow`: real powers with finitely
  supported exponents have finite multiplicative support.
* {forward}`Real.rpow_finsum_of_pos`: $`a^{\sum_i f(i)} = \prod_i a^{f(i)}` for $`0 < a` and
  finitely supported $`f`.
* {forward}`Real.finprod_rpow`: $`\left(\prod_i f(i)\right)^r = \prod_i f(i)^r` for nonnegative $`f`
  with finite multiplicative support.
* {forward}`Real.le_sqrt_mul_rpow_sub_one_of_sq_le`: $`x \le \sqrt{B} \cdot d^{\beta - 1}` when
  $`d^2 \cdot x^2 \le B \cdot d^{2 \cdot \beta}` with $`d > 0`, the step turning a mean-value bound
  on $`d^2 \cdot x^2` into a pointwise power bound on $`x`.
* {forward}`Real.exists_pos_le_sqrt_mul_rpow_sub_one_of_le_mul_rpow`: power decay
  $`E(r) \le A \cdot r^{2 \cdot \beta}` of an energy, with a small-energy bound
  $`d^2 \cdot x^2 \le K \cdot E(2 \cdot d)`, gives $`x \le \sqrt{B} \cdot d^{\beta - 1}` for small
  $`d`.
* {forward}`Real.le_rpow_inv_mul_of_rpow_le`: $`x \le r^{r^{-1}} n` when
  $`x^r \le (r - 1) y^r + z^r` with $`1 \le r` and $`0 \le y, z \le n`, the step turning an $`L^r`
  trace inequality into a linear bound.
* {forward}`Real.quasiconvexOn_rpow_Ioi`: $`u \mapsto u^t` is quasiconvex on $`(0, \infty)`.
* {forward}`Real.monotone_max_zero_rpow`, {forward}`Real.convexOn_max_zero_rpow`:
  $`t \mapsto (\max t 0)^q` is monotone for $`0 \le q` and convex for $`1 \le q`.
* {forward}`Real.natCast_mul_rpow_sub_one_div_two_le_sum_pow`:
  {forward_lean}`q * x ^ ((q - 1) / 2) ≤ ∑ j : Fin q, x ^ (j : ℕ)` for $`0 \le x`.
* {forward}`Finsupp.prod_pow_rpow`:
  $`\left(\prod_i c(i)^{\mu(i)}\right)^a = \prod_i \left(c(i)^a\right)^{\mu(i)}` for $`c`
  nonnegative on the support of $`\mu`.
* {forward}`TauCeti.continuousOn_rpow_mul_comp_add`: continuity on $`(0, \infty)` of
  $`t \mapsto t^q g(c t^p + \varphi)` for any continuous $`g : \mathbb{R} \to \mathbb{R}`.
* {forward}`TauCeti.abs_min_norm_rpow_one_le_one`: the truncated cusp $`x \mapsto \min (\|x\|^a) 1`
  is bounded by $`1`.
* {forward}`TauCeti.max_norm_rpow_pos`: for $`x \ne 0` the truncated power $`\max \|x\| \|y\|^p` is
  positive.
* {forward}`TauCeti.continuous_max_norm_rpow`: for $`x \ne 0` the map
  $`y \mapsto \max \|x\| \|y\|^p` is continuous.
* {forward}`TauCeti.isGLB_mul_rpow_of_ne_zero`: a single nonzero power $`P c^a` with $`P \ge 0` has
  infimum $`0` on $`(0, \infty)`.
* {forward}`TauCeti.isGLB_mul_rpow_of_mul_le`: for $`u < 0`, the infimum of $`a c^u` over the scales
  $`c > 0` with $`B c \le e` is $`a (B / e)^{-u}`, also when $`B = 0`.
-/

public section

open Filter Topology Asymptotics

open scoped ENNReal Real in
/-- The base $`r^{1 / r}` of the Gaussian constants is positive for every exponent $`r \ne 0`; for
$`r = \infty`, {name}`ENNReal.toReal` reads it as $`0^0 = 1`. -/
theorem ENNReal.toReal_rpow_inv_toReal_pos {r : ℝ≥0∞} (hr : r ≠ 0) :
    0 < r.toReal ^ (r⁻¹).toReal := by
  rcases eq_or_ne r ∞ with rfl | hr'
  · simp
  · exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hr hr') _

namespace Real

/-- A finite weighted sum of real powers is nonnegative when the weights are nonnegative
and the entries at positive weights are nonnegative. -/
theorem sum_mul_rpow_nonneg {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < w i → 0 ≤ x i) (r : ℝ) :
    0 ≤ ∑ i ∈ s, w i * x i ^ r := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg_iff_pos_imp_nonneg.mpr
    ⟨fun hwi ↦ rpow_nonneg (hx i hi hwi) r, fun _ ↦ hw i hi⟩

/-- A finite weighted sum of real powers is positive when the weights are nonnegative with
positive total mass and the entries at positive weights are positive. -/
theorem sum_mul_rpow_pos {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwpos : 0 < ∑ i ∈ s, w i)
    (hx : ∀ i ∈ s, 0 < w i → 0 < x i) (r : ℝ) : 0 < ∑ i ∈ s, w i * x i ^ r := by
  obtain ⟨i, hi, hwi⟩ := (Finset.sum_pos_iff_of_nonneg hw).mp hwpos
  refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨i, hi, mul_pos hwi (rpow_pos_of_pos (hx i hi hwi) r)⟩
  by_cases hwj : w j = 0
  · simp [hwj]
  · exact mul_nonneg (hw j hj)
      (rpow_pos_of_pos (hx j hj (lt_of_le_of_ne (hw j hj) (Ne.symm hwj))) r).le

/-- For $`0 \le p`, a finite product of real powers of {lean}`p` is at most the power of the sum of
the exponents. The exponents may have either sign; equality can fail only when $`p = 0`. -/
theorem prod_rpow_le_rpow_sum {ι : Type*} {p : ℝ} (hp : 0 ≤ p) (r : ι → ℝ) (s : Finset ι) :
    ∏ j ∈ s, p ^ r j ≤ p ^ ∑ j ∈ s, r j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, rpow_zero, le_refl]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (mul_le_mul_of_nonneg_left ih (rpow_nonneg hp _)).trans (le_rpow_add hp _ _)


/-- The inverse square root is the real power with exponent $`-1 / 2`:
$`(\sqrt{x})^{-1} = x^{-1 / 2}`, for every real {lean}`x`. -/
theorem inv_sqrt_eq_rpow (x : ℝ) : (√x)⁻¹ = x ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -2⁻¹ by norm_num]
  rcases le_or_gt 0 x with hx | hx
  · rw [sqrt_eq_rpow, rpow_neg hx, one_div]
  · rw [sqrt_eq_zero'.mpr hx.le, inv_zero, rpow_def_of_neg hx, neg_mul, cos_neg, inv_mul_eq_div,
      cos_pi_div_two, mul_zero]

/-- A natural power of the inverse square root is a real power: $`(\sqrt{t}{)^{-1}}^n = t^{-n/2}`
for $`0 \le t`. This is the factor of a parabolic scaling $`x \mapsto (\sqrt{t})^{-1} \cdot x` in
dimension {lean}`n`. -/
theorem inv_sqrt_pow_eq_rpow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (√t)⁻¹ ^ n = t ^ (-(n : ℝ) / 2) := by
  rw [rpow_div_two_eq_sqrt _ ht, rpow_neg (sqrt_nonneg t), rpow_natCast, inv_pow]

/-- A real power of the inverse square root: $`(\sqrt{t}{)^{-1}}^x = t^{-x/2}` for $`0 \le t`. This
is the factor of a parabolic scaling $`x \mapsto (\sqrt{t})^{-1} \cdot x` on an $`L^p` norm. -/
theorem inv_sqrt_rpow_eq_rpow {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : (√t)⁻¹ ^ x = t ^ (-x / 2) := by
  rw [sqrt_eq_rpow, ← rpow_neg ht, ← rpow_mul ht]
  congr 1
  ring

/-- For every real {lean}`x`, $`(1 - x) (1 - x^2)^{-1/2} = \sqrt{1 - x} / \sqrt{1 + x}`. For
$`|x| > 1` both sides vanish, and at $`x = -1` both are $`0` by the conventions $`0^y = 0` for
$`y \ne 0` and $`a / 0 = 0`. This is the form in which the integrand
$`(1 - k \sin \theta) (1 - k^2 \sin^2 \theta)^{-1/2}` of a complete elliptic integral is bounded. -/
theorem one_sub_mul_one_sub_sq_rpow_neg_one_div_two (x : ℝ) :
    (1 - x) * (1 - x ^ 2) ^ (-1 / 2 : ℝ) = √(1 - x) / √(1 + x) := by
  rw [← inv_sqrt_eq_rpow,
    show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  rcases le_or_gt 0 (1 - x) with h | h
  · have hs := mul_self_mul_inv √(1 - x)
    rw [mul_self_sqrt h] at hs
    rw [sqrt_mul h, mul_inv, ← mul_assoc, hs, div_eq_mul_inv]
  · rw [sqrt_eq_zero'.2 h.le, zero_div, sqrt_eq_zero'.2 (by nlinarith), inv_zero, mul_zero]

/-- Along a filter on which $`x` is eventually positive, $`x^q` is eventually
{forward_lean}`exp (q * log x)`. -/
theorem rpow_eventuallyEq_exp_mul_log {l : Filter ℝ} (hpos : ∀ᶠ x in l, 0 < x) (q : ℝ) :
    (fun x => x ^ q) =ᶠ[l] fun x => exp (q * log x) :=
  hpos.mono fun _ hx => (rpow_def_of_pos hx q).trans (congrArg exp (mul_comm _ _))

/-- For $`0 < x`, the two-ended power weight $`x^p + x^{-p}` is {lean}`2 * cosh (p * log x)`. -/
theorem rpow_add_rpow_neg_eq_two_mul_cosh {x : ℝ} (hx : 0 < x) (p : ℝ) :
    x ^ p + x ^ (-p) = 2 * cosh (p * log x) := by
  rw [rpow_def_of_pos hx, rpow_def_of_pos hx, cosh_eq]
  ring_nf

/-- The two-ended power weight at {lean}`exp y`:
{lean}`exp y ^ p + exp y ^ (-p) = 2 * cosh (p * y)`. -/
theorem exp_rpow_add_exp_rpow_neg (p y : ℝ) :
    exp y ^ p + exp y ^ (-p) = 2 * cosh (p * y) := by
  rw [rpow_add_rpow_neg_eq_two_mul_cosh (exp_pos y), log_exp]

/-- The square root of a natural power of a nonnegative real is the real power with half the
exponent: $`\sqrt{x^n} = x^{n / 2}`. -/
theorem sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = x ^ ((n : ℝ) / 2) := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx, mul_one_div]

/-- A natural power of the square root of a nonnegative real is the real power with half the
exponent: $`\sqrt{x}^n = x^{n / 2}`. -/
theorem pow_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √x ^ n = x ^ ((n : ℝ) / 2) := by
  rw [← rpow_natCast, ← rpow_div_two_eq_sqrt _ hx]

/-- The power $`x^{3 / 2}` is $`x \cdot \sqrt{x}` for every real {lean}`x`. For $`x < 0` both sides
vanish: the square root is $`0`, and $`x^{3 / 2}` has the factor $`\cos (3 \pi / 2) = 0`. -/
theorem rpow_three_div_two_eq_mul_sqrt (x : ℝ) : x ^ (3 / 2 : ℝ) = x * √x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' hx (by norm_num), rpow_one,
      ← sqrt_eq_rpow]
  · rw [sqrt_eq_zero'.mpr hx.le, mul_zero, rpow_def_of_neg hx,
      show 3 / 2 * π = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero, mul_zero]

/-- For a nonnegative real number {lean}`a`, taking the real power $`s / 2` of $`a^2` gives $`a^s`.
-/
@[simp]
theorem sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ 2) ^ (s / 2) = a ^ s := by
  rw [rpow_div_two_eq_sqrt s (sq_nonneg a), sqrt_sq ha]

/-- For a nonnegative real number {lean}`a`, squaring the real power $`a^{s / 2}` gives $`a^s`. -/
@[simp]
theorem rpow_div_two_sq {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ (s / 2)) ^ 2 = a ^ s := by
  rw [← rpow_mul_natCast ha, Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]

/-- For a nonnegative real number {lean}`x`, squaring the real power $`\sqrt{x}^y` gives $`x^y`. -/
theorem sqrt_rpow_sq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (√x ^ y) ^ 2 = x ^ y := by
  rw [← rpow_div_two_eq_sqrt _ hx, rpow_div_two_sq hx]

/-- For $`i < d`, the $`(d - i)`-th root of a nonnegative {lean}`x` is at most a nonnegative
{lean}`y` exactly when $`x \le y^{d - i}`. -/
theorem rpow_one_div_natCast_sub_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d i : ℕ}
    (h : i < d) : x ^ (1 / (d - i : ℝ)) ≤ y ↔ x ≤ y ^ (d - i) := by
  rw [← Nat.cast_sub h.le, one_div,
    rpow_inv_le_iff_of_pos hx hy (by exact_mod_cast Nat.sub_pos_of_lt h), rpow_natCast]

/-- A lower bound by a root transfers to nonnegative powers: if $`0 \le X` and
$`X^{1 / J} \le x`, then $`X^{s / J} \le x^s` for every $`s \ge 0`. -/
theorem rpow_div_le_rpow_of_rpow_one_div_le {X x J s : ℝ} (hX : 0 ≤ X)
    (hx : X ^ (1 / J) ≤ x) (hs : 0 ≤ s) : X ^ (s / J) ≤ x ^ s :=
  calc
    X ^ (s / J) = (X ^ (1 / J)) ^ s := by rw [← rpow_mul hX, one_div_mul_eq_div]
    _ ≤ x ^ s := rpow_le_rpow (rpow_nonneg hX _) hx hs

/-- For $`n \ne 0` and nonnegative {lean}`x`, the {lean}`n`-th power of $`x^{1 - 1/n}` is
$`x^{n - 1}`. -/
theorem rpow_one_sub_inv_natCast_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ (1 - (n : ℝ)⁻¹)) ^ n = x ^ (n - 1) := by
  rw [← rpow_mul_natCast hx, sub_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul,
    ← Nat.cast_pred (Nat.pos_of_ne_zero hn), rpow_natCast]

/-- If $`n \cdot x^{1 / n} \le t` for a nonnegative real {lean}`x` and $`n \ne 0`, then
$`x \le (t / n)^n`. This turns an arithmetic-geometric mean bound on an $`n`-th root, such as
$`n \cdot (\det A)^{1 / n} \le tr A`, into the power form $`\det A \le (tr A / n)^n`. -/
theorem le_div_pow_of_mul_rpow_inv_le {x t : ℝ} {k : ℕ} (hk : k ≠ 0) (hx : 0 ≤ x)
    (h : k * x ^ (k : ℝ)⁻¹ ≤ t) : x ≤ (t / k) ^ k := by
  rw [← rpow_inv_natCast_pow hx hk]
  exact pow_le_pow_left₀ (rpow_nonneg hx _) ((le_div_iff₀' (by positivity)).2 h) _

/-- Taking {lean}`n`-th roots in an inequality of Hermite's shape: if $`0 < b`, $`0 \le a`,
$`0 \le D`, $`n \ne 0` and {lean}`b ^ n.choose 2 * m ^ n ≤ a ^ n.choose 2 * D`, then
$`m \le (a / b)^{(n - 1) / 2} \cdot D^{1 / n}`. With $`a = 4` and $`b = 3` this turns
$`3^{\binom{n}{2}} (\min A)^n \le 4^{\binom{n}{2}} \det A` into Hermite's bound on the minimum. -/
theorem le_div_rpow_mul_rpow_of_pow_choose_two_mul_pow_le {a b m D : ℝ} {n : ℕ} (hb : 0 < b)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hn : n ≠ 0) (h : b ^ n.choose 2 * m ^ n ≤ a ^ n.choose 2 * D) :
    m ≤ (a / b) ^ (((n : ℝ) - 1) / 2) * D ^ (1 / (n : ℝ)) := by
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  have hexp : ((n : ℝ) - 1) / 2 * n = (n.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]
    ring
  rw [mul_pow, ← rpow_mul_natCast (div_nonneg ha hb.le), ← rpow_mul_natCast hD, hexp,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), rpow_one, rpow_natCast, div_pow,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- A natural power $`b^n` with $`1 \le b` and $`n \le \delta r` is at most $`(b^{\delta})^r`. This
converts a degree bound $`n \le \delta r` with a real factor {lean}`δ` into a bound by an
{lean}`r`-th power. -/
theorem pow_le_rpow_pow_of_le_mul {b δ : ℝ} (hb : 1 ≤ b) {n r : ℕ} (hn : (n : ℝ) ≤ δ * r) :
    b ^ n ≤ (b ^ δ) ^ r := by
  rw [← rpow_mul_natCast (by linarith), ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hb hn

/-- Real powers of consecutive natural powers of a positive base combine into a geometric term:
$`(a^{n + 1})^B \cdot (a^n)^C = a^B \cdot (a^{B + C})^n`. This is the form in which the
contributions of the annuli $`a^n \le r < a^{n + 1}` are compared with a geometric series. -/
theorem pow_succ_rpow_mul_pow_rpow {a : ℝ} (ha : 0 < a) (B C : ℝ) (n : ℕ) :
    (a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n := by
  rw [← rpow_natCast_mul ha.le, ← rpow_natCast_mul ha.le, ← rpow_add ha,
    ← rpow_mul_natCast ha.le, ← rpow_add ha]
  congr 1
  push_cast
  ring

/-- For $`1 \le b`, moving the exponent of $`b^{s y}` to $`s x` with $`|x - y| \le L` costs at most
the factor $`b^{|s| L}`. -/
theorem rpow_mul_le_rpow_abs_mul_mul_rpow_mul {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {x y L : ℝ}
    (h : |x - y| ≤ L) : b ^ (s * x) ≤ b ^ (|s| * L) * b ^ (s * y) := by
  rw [← rpow_add (by linarith)]
  refine rpow_le_rpow_of_exponent_le hb ?_
  have : s * (x - y) ≤ |s| * L := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg s)
  linarith

/-- For $`1 \le b` and a natural number {lean}`k` in the window $`j - L \le k < j + L`, moving the
exponent of $`b^{s j}` to {lean}`s * k` costs at most the factor $`b^{|s| L}`. -/
theorem rpow_mul_natCast_le_of_mem_Ico {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {j k L : ℕ}
    (hk : k ∈ Finset.Ico (j - L) (j + L)) : b ^ (s * k) ≤ b ^ (|s| * L) * b ^ (s * j) := by
  rw [Finset.mem_Ico] at hk
  refine rpow_mul_le_rpow_abs_mul_mul_rpow_mul hb s (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)

/-- For $`1 \le b` and a natural number {lean}`k` in the window $`j - L \le k < j + L`, moving the
exponent of $`b^{s k}` to {lean}`s * j` costs at most the factor $`b^{|s| L}`. -/
theorem rpow_mul_natCast_le_of_mem_Ico' {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {j k L : ℕ}
    (hk : k ∈ Finset.Ico (j - L) (j + L)) : b ^ (s * j) ≤ b ^ (|s| * L) * b ^ (s * k) := by
  rw [Finset.mem_Ico] at hk
  refine rpow_mul_le_rpow_abs_mul_mul_rpow_mul hb s (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)

/-- For $`1 \le b`, $`s \le 0` and $`y \le x`, $`b^{s x} b^{-s y} = b^{s (x - y)} \le 1`. -/
theorem rpow_mul_mul_rpow_neg_mul_le_one {b : ℝ} (hb : 1 ≤ b) {s : ℝ} (hs : s ≤ 0) {x y : ℝ}
    (hxy : y ≤ x) : b ^ (s * x) * b ^ (-s * y) ≤ 1 := by
  rw [← rpow_add (by linarith)]
  refine rpow_le_one_of_one_le_of_nonpos hb ?_
  nlinarith

/-- For $`0 < b`, the dyadic weights $`b^{-s x}` and $`b^{s x}` cancel. -/
theorem rpow_neg_mul_mul_rpow_mul {b : ℝ} (hb : 0 < b) (s x : ℝ) :
    b ^ (-s * x) * b ^ (s * x) = 1 := by
  rw [← rpow_add hb, neg_mul, neg_add_cancel, rpow_zero]

/-- For $`0 < b`, the dyadic weights $`b^{s x}` and $`b^{-s x}` cancel. -/
theorem rpow_mul_mul_rpow_neg_mul {b : ℝ} (hb : 0 < b) (s x : ℝ) :
    b ^ (s * x) * b ^ (-s * x) = 1 := by
  rw [mul_comm, rpow_neg_mul_mul_rpow_mul hb]

/-- For $`0 < b`, the geometric weight $`(b^{-s})^d` turns the dyadic weight $`b^{s (d + k)}`
back into $`b^{s k}`. -/
theorem rpow_neg_pow_mul_rpow_mul_natCast_add {b : ℝ} (hb : 0 < b) (s : ℝ) (d k : ℕ) :
    (b ^ (-s)) ^ d * b ^ (s * (d + k : ℕ)) = b ^ (s * k) := by
  rw [← rpow_mul_natCast hb.le, ← rpow_add hb]
  push_cast
  ring_nf

/-- For $`0 \le x`, the {lean}`r`-th power of $`(x^n)^{-1}` is the geometric term $`(x^{-r})^n`. -/
theorem inv_pow_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (r : ℝ) :
    (x ^ n)⁻¹ ^ r = (x ^ (-r)) ^ n := by
  rw [inv_rpow (by positivity), rpow_neg hx, inv_pow, rpow_pow_comm hx]

/-- For $`0 < b`, a weighted bound $`b^{s j} x \le K` gives the geometric bound
$`x \le K (b^{-s})^j`. -/
theorem le_mul_rpow_neg_pow_of_rpow_mul_le {b : ℝ} (hb : 0 < b) {s x K : ℝ} {j : ℕ}
    (h : b ^ (s * j) * x ≤ K) : x ≤ K * (b ^ (-s)) ^ j := by
  have hj : (b ^ (-s)) ^ j * b ^ (s * j) = 1 := by
    simpa using rpow_neg_pow_mul_rpow_mul_natCast_add hb s j 0
  calc x = (b ^ (-s)) ^ j * (b ^ (s * j) * x) := by rw [← mul_assoc, hj, one_mul]
    _ ≤ (b ^ (-s)) ^ j * K := by gcongr
    _ = K * (b ^ (-s)) ^ j := mul_comm _ _

/-- If both a nonnegative base and its reciprocal are at most {lean}`R`, every real power of that
base is bounded by {lean}`R` raised to the absolute value of the exponent. -/
theorem rpow_le_rpow_abs {x R : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) (hinvR : x⁻¹ ≤ R)
    (a : ℝ) : x ^ a ≤ R ^ |a| := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact rpow_le_rpow hx hxR ha
  · calc x ^ a = x⁻¹ ^ (-a) := by rw [← rpow_neg_eq_inv_rpow, neg_neg]
         _ ≤ R ^ (-a) := rpow_le_rpow (inv_nonneg.mpr hx) hinvR (neg_nonneg.mpr ha.le)
         _ = R ^ |a| := by rw [abs_of_neg ha]

/-- Comparable positive numbers have comparable real powers: if $`a \le L b` and $`b \le L a` for
positive {lean}`a` and {lean}`b`, then $`a^p \le L^{|p|} b^p` for every real exponent {lean}`p`. -/
theorem rpow_le_rpow_abs_mul_rpow {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ L * b)
    (hba : b ≤ L * a) (p : ℝ) : a ^ p ≤ L ^ |p| * b ^ p := by
  have h := Real.rpow_le_rpow_abs (div_pos ha hb).le ((div_le_iff₀ hb).2 hab)
    (by rwa [inv_div, div_le_iff₀ ha]) p
  rwa [Real.div_rpow ha.le hb.le, div_le_iff₀ (Real.rpow_pos_of_pos hb p)] at h

/-- A power of a nonnegative real with exponent in $`[0, 1]` is at most $`1 + x`: $`x^y \le 1` for
$`x \le 1` and $`x^y \le x` for $`1 \le x`. -/
theorem rpow_le_one_add {x y : ℝ} (hx : 0 ≤ x) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) : x ^ y ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · linarith [rpow_le_one hx h hy₀]
  · linarith [rpow_le_self_of_one_le h hy₁]

/-- A positive power $`x \mapsto x^a` maps the open unit interval onto itself. -/
theorem image_rpow_Ioo_zero_one {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ ↦ x ^ a) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y ^ a⁻¹, ⟨rpow_pos_of_pos hy.1 _,
    rpow_lt_one hy.1.le hy.2 (inv_pos.mpr ha)⟩, rpow_inv_rpow hy.1.le ha.ne'⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨rpow_pos_of_pos hx.1 a, rpow_lt_one hx.1.le hx.2 ha⟩

/-- A real number whose natural powers grow at most polynomially is at most $`1`: otherwise
{forward_lean}`r ^ x = exp (log r * x)` with {lean}`log r > 0` outgrows every power of $`1 + x`. -/
theorem le_one_of_forall_pow_le_mul_rpow {r C s : ℝ}
    (h : ∀ n : ℕ, r ^ n ≤ C * (1 + n) ^ s) : r ≤ 1 := by
  by_contra! h1
  have h0 : 0 < r := zero_lt_one.trans h1
  have hlim : Tendsto (fun n : ℕ ↦ C * r * ((1 + n) ^ s / r ^ (1 + (n : ℝ)))) atTop (𝓝 0) := by
    simpa [rpow_def_of_pos h0] using
      (((isLittleO_rpow_exp_pos_mul_atTop s (log_pos h1)).comp_tendsto
        (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero
          ).const_mul (C * r)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  refine hn.not_ge ?_
  rw [rpow_add h0, rpow_one, rpow_natCast, mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
  calc r * r ^ n ≤ r * (C * (1 + n) ^ s) := by gcongr; exact h n
    _ = C * r * (1 + n) ^ s := by ring

/-- If $`n^b \le C \cdot n^a` for every natural number $`n`, then $`b \le a`: otherwise
$`n^{b - a}` eventually exceeds {lean}`C`. -/
theorem le_of_forall_natCast_rpow_le_mul_rpow {a b C : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) ^ b ≤ C * (n : ℝ) ^ a) : b ≤ a := by
  by_contra! hab
  have hev := ((tendsto_rpow_atTop (sub_pos.2 hab)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop C)
  obtain ⟨n, hCn, hn⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := h n
  rw [← sub_add_cancel b a, rpow_add hn'] at hb
  have hpos := rpow_pos_of_pos hn' a
  simp only [Function.comp_apply] at hCn
  nlinarith

/-- If $`c^e` is bounded on $`(0, \infty)`, then $`e = 0`: otherwise $`c = (K + 1)^{e^{-1}}` gives
$`c^e = K + 1`. This is how a scaling argument pins an exponent. -/
theorem eq_zero_of_forall_rpow_le {e K : ℝ} (h : ∀ c : ℝ, 0 < c → c ^ e ≤ K) : e = 0 := by
  by_contra he
  have hK : 0 < K + 1 := by
    have := h 1 one_pos
    rw [one_rpow] at this
    linarith
  have := h ((K + 1) ^ e⁻¹) (rpow_pos_of_pos hK _)
  rw [← rpow_mul hK.le, inv_mul_cancel₀ he, rpow_one] at this
  linarith

/-- If $`(b^k)^e` is bounded over all integers $`k` for some $`b > 1`, then $`e = 0`:
$`(b^k)^e = (b^e)^k` is unbounded as $`k \to \infty` when $`e > 0` and as $`k \to -\infty` when
$`e < 0`. This pins an exponent by a scaling argument that only has the dilations by the powers of
{lean}`b`, such as the dyadic dilations. -/
theorem eq_zero_of_forall_zpow_rpow_le {b e K : ℝ} (hb : 1 < b) (h : ∀ k : ℤ, (b ^ k) ^ e ≤ K) :
    e = 0 := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb.le
  have hk : ∀ k : ℤ, (b ^ k) ^ e = (b ^ e) ^ k := fun k ↦ by
    rw [← rpow_intCast, ← rpow_intCast, ← rpow_mul hb0, ← rpow_mul hb0, mul_comm]
  by_contra he
  rcases lt_or_gt_of_ne he with he | he
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (one_lt_inv_iff₀.2
      ⟨rpow_pos_of_pos (zero_lt_one.trans hb) e, rpow_lt_one_of_one_lt_of_neg hb he⟩)
    have := h (-n)
    rw [hk, zpow_neg, zpow_natCast, ← inv_pow] at this
    linarith
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (one_lt_rpow hb he)
    have := h n
    rw [hk, zpow_natCast] at this
    linarith

open scoped ENNReal NNReal in
/-- *A scaling estimate in real terms.* If $`x^a \Phi \le C (x^b B)` in $`\mathbb{R}\ge0\infty` for
some $`x > 0`, with $`\Phi \ne 0` and $`B < \infty`, then {lean}`Φ` is finite and
$`x^{a - b} \le C B / \Phi` in $`\mathbb{R}`. Applied to every scale {lean}`x`, this turns a scaling
estimate, whose two sides are powers of the scale times fixed quantities, into a bound on
$`x^{a - b}` that pins the exponent $`a - b` ({name}`Real.eq_zero_of_forall_rpow_le`,
{name}`Real.eq_zero_of_forall_zpow_rpow_le`). -/
theorem rpow_sub_le_div_of_ofReal_rpow_mul_le {x a b : ℝ} (hx : 0 < x) {Φ B : ℝ≥0∞} {C : ℝ≥0}
    (hΦ : Φ ≠ 0) (hB : B ≠ ∞) (h : ENNReal.ofReal (x ^ a) * Φ ≤ C * (ENNReal.ofReal (x ^ b) * B)) :
    x ^ (a - b) ≤ C * B.toReal / Φ.toReal := by
  have hR : (C : ℝ≥0∞) * (ENNReal.ofReal (x ^ b) * B) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
  have hΦt : Φ ≠ ∞ := fun hΦt ↦ hR <| top_le_iff.1 <| h.trans_eq' <| by
    rw [hΦt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (rpow_pos_of_pos hx a)).ne']
  have hreal := ENNReal.toReal_mono hR h
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (rpow_nonneg hx.le _)]
    at hreal
  rw [le_div_iff₀ (ENNReal.toReal_pos hΦ hΦt)]
  refine le_of_mul_le_mul_left ?_ (rpow_pos_of_pos hx b)
  calc x ^ b * (x ^ (a - b) * Φ.toReal) = x ^ a * Φ.toReal := by
        rw [← mul_assoc, ← rpow_add hx, add_sub_cancel]
    _ ≤ C * (x ^ b * B.toReal) := hreal
    _ = x ^ b * (C * B.toReal) := mul_left_comm _ _ _

/-- If $`0 \le A \le e^{-t}` and $`0 \le c`, then $`A^c \le e^{-c t}`. -/
theorem rpow_le_exp_neg_mul {A t c : ℝ} (hA : 0 ≤ A) (hAt : A ≤ exp (-t)) (hc : 0 ≤ c) :
    A ^ c ≤ exp (-(c * t)) := by
  refine (rpow_le_rpow hA hAt hc).trans_eq ?_
  rw [← exp_mul]
  ring_nf

/-- Peeling one factor off a real power: $`t^s = t^{s - 1} \cdot t` for $`0 \le t` and $`s \ne 0`.
Unlike {name}`Real.rpow_sub_one`, it needs no $`t \ne 0`: at $`t = 0` both sides are $`0`. -/
theorem rpow_eq_rpow_sub_one_mul {t s : ℝ} (ht : 0 ≤ t) (hs : s ≠ 0) :
    t ^ s = t ^ (s - 1) * t := by
  rw [← rpow_add_one' ht (by rwa [sub_add_cancel]), sub_add_cancel]

/-- A real power with exponent $`1 - s` is the inverse of the power with exponent $`s - 1`:
$`t^{1 - s} = (t^{s - 1})^{-1}` for $`0 \le t`. -/
theorem rpow_one_sub_eq_inv_rpow_sub_one {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    t ^ (1 - s) = (t ^ (s - 1))⁻¹ := by
  rw [← rpow_neg ht, neg_sub]

/-- Real powers distribute over a product whose first factor is nonnegative, with no condition on
the second factor: for $`t < 0` both sides carry the same factor $`\cos(z(\pi))`. -/
theorem mul_rpow_of_nonneg_left {a : ℝ} (ha : 0 ≤ a) (t z : ℝ) :
    (a * t) ^ z = a ^ z * t ^ z := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [zero_rpow hz]
  · rcases le_or_gt 0 t with ht | ht
    · exact mul_rpow ha.le ht
    · rw [rpow_def_of_neg (mul_neg_of_pos_of_neg ha ht), rpow_def_of_neg ht, rpow_def_of_pos ha,
        log_mul ha.ne' ht.ne, add_mul, exp_add]
      ring

/-- A common factor $`t \ge 0` comes out of a product of two real powers whose exponents sum to
$`1`: $`(t x)^a (t y)^b = t (x^a y^b)` for all real {lean}`x`, {lean}`y`, {lean}`a` and {lean}`b`
with $`a + b = 1`. For nonnegative bases and weights this is the homogeneity of the two-point
weighted geometric mean. -/
theorem mul_rpow_mul_mul_rpow_of_add_eq_one {t x y a b : ℝ} (ht : 0 ≤ t) (hab : a + b = 1) :
    (t * x) ^ a * (t * y) ^ b = t * (x ^ a * y ^ b) := by
  simp only [mul_rpow_of_nonneg_left ht]
  rw [mul_mul_mul_comm, ← rpow_of_add_eq ht one_ne_zero hab, rpow_one]

/-- Normalizing the second base by a positive first base gives the product formula for the
scalar weighted geometric mean. The identity holds for any real second base and weight. -/
theorem mul_inv_mul_rpow_eq_rpow_one_sub_mul_rpow (t : ℝ) {a b : ℝ} (ha : 0 < a) :
    a * (a⁻¹ * b) ^ t = a ^ (1 - t) * b ^ t := by
  simpa only [mul_one, one_rpow, one_mul, mul_inv_cancel_left₀ ha.ne'] using
    (mul_rpow_mul_mul_rpow_of_add_eq_one (x := 1) (y := a⁻¹ * b)
      (a := 1 - t) (b := t) ha.le (sub_add_cancel 1 t)).symm

/-- Two real powers of a nonnegative base, each raised to a further real power, combine into one
power: $`(x^y)^a (x^z)^b = x^w` for $`0 \le x` and $`y a + z b = w \ne 0`. -/
theorem rpow_rpow_mul_rpow_rpow_of_add_eq {x y z a b w : ℝ} (hx : 0 ≤ x) (hw : w ≠ 0)
    (h : y * a + z * b = w) : (x ^ y) ^ a * (x ^ z) ^ b = x ^ w := by
  simp only [← rpow_mul hx]
  exact (rpow_of_add_eq hx hw h).symm

/-- *Interpolating two upper bounds.* If $`0 \le P \le A` and $`P \le B`, then
$`P \le A^{\delta} B^{1 - \delta}` for every $`0 \le \delta \le 1`; in particular
$`\min A B \le A^{\delta} B^{1 - \delta}` for $`A, B \ge 0`. -/
theorem le_rpow_mul_rpow_of_le_of_le {P A B δ : ℝ} (hP : 0 ≤ P) (hA : P ≤ A) (hB : P ≤ B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : P ≤ A ^ δ * B ^ (1 - δ) := by
  calc P = P ^ δ * P ^ (1 - δ) := by
        rw [← rpow_add' hP (by norm_num), add_sub_cancel, rpow_one]
    _ ≤ A ^ δ * B ^ (1 - δ) := mul_le_mul (rpow_le_rpow hP hA hδ0)
        (rpow_le_rpow hP hB (by linarith)) (by positivity)
        (rpow_nonneg (hP.trans hA) _)

/-- *Interpolating a size bound with a Lipschitz-type bound.* If $`0 \le P \le K a^e` and
$`P \le K a^{e - c} r`, then $`P \le K a^{e - c \theta} r^{\theta}` for every $`0 \le \theta \le 1`.
-/
theorem le_mul_rpow_mul_rpow_of_le_of_le {P K a e c r θ : ℝ} (hP : 0 ≤ P) (hK : 0 ≤ K)
    (ha : 0 < a) (hr : 0 ≤ r) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (h₁ : P ≤ K * a ^ e)
    (h₂ : P ≤ K * a ^ (e - c) * r) : P ≤ K * a ^ (e - c * θ) * r ^ θ := by
  calc P ≤ (K * a ^ e) ^ (1 - θ) * (K * (a ^ (e - c) * r)) ^ θ := by
        simpa [sub_sub_cancel, mul_assoc] using
          le_rpow_mul_rpow_of_le_of_le hP h₁ h₂ (sub_nonneg.2 hθ₁) (by linarith)
    _ = K * ((a ^ e) ^ (1 - θ) * (a ^ (e - c)) ^ θ) * r ^ θ := by
        rw [mul_rpow_mul_mul_rpow_of_add_eq_one hK (sub_add_cancel 1 θ),
          mul_rpow (rpow_nonneg ha.le _) hr]
        ring
    _ = K * a ^ (e - c * θ) * r ^ θ := by
        rw [← rpow_mul ha.le, ← rpow_mul ha.le, ← rpow_add ha]
        ring_nf

/-- *Balancing a geometric mean.* Given $`a, b > 0`, $`\theta > 0` and
$`(1 - \theta) r_0 + \theta r_1 = 1`, some $`c > 0` satisfies $`c^{\theta} a = m^r_0` and
$`c^{\theta - 1} b = m^r_1` for the geometric mean $`m = a^{1 - \theta} b^{\theta}`. -/
theorem exists_rpow_mul_eq_geomMean_rpow {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ)
    {r₀ r₁ : ℝ} (hr : (1 - θ) * r₀ + θ * r₁ = 1) :
    ∃ c : ℝ, 0 < c ∧ c ^ θ * a = (a ^ (1 - θ) * b ^ θ) ^ r₀ ∧
      c ^ (θ - 1) * b = (a ^ (1 - θ) * b ^ θ) ^ r₁ := by
  set m := a ^ (1 - θ) * b ^ θ with hm_def
  have hm : 0 < m := by positivity
  have hlog : log m = (1 - θ) * log a + θ * log b := by
    rw [hm_def, log_mul (by positivity) (by positivity), log_rpow ha, log_rpow hb]
  -- Take `c = exp ((r₀ log m - log a) / θ)`.
  set c := exp ((r₀ * log m - log a) / θ)
  have hc : 0 < c := exp_pos _
  refine ⟨c, hc, ?_, ?_⟩
  · rw [rpow_def_of_pos hc, log_exp, rpow_def_of_pos hm, ← exp_log ha, ← exp_add, log_exp]
    congr 1
    field_simp
    ring
  · rw [rpow_def_of_pos hc, log_exp, rpow_def_of_pos hm, ← exp_log hb, ← exp_add]
    congr 1
    field_simp
    linear_combination (-log m) * hr - hlog

/-- *Splitting a power bound.* If $`s^p u \le M` with $`s, u \ge 0`, then
$`s^{p \theta} u \le M^{\theta} u^{1 - \theta}` for every $`\theta \ge 0`: write $`s^{p \theta} u`
as $`(s^p u)^{\theta} u^{1 - \theta}`. -/
theorem rpow_mul_mul_le_rpow_mul_rpow {s u M p θ : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hθ : 0 ≤ θ)
    (hM : s ^ p * u ≤ M) : s ^ (p * θ) * u ≤ M ^ θ * u ^ (1 - θ) := by
  calc s ^ (p * θ) * u = (u * s ^ p) ^ θ * (u * 1) ^ (1 - θ) := by
        rw [mul_rpow_mul_mul_rpow_of_add_eq_one hu (add_sub_cancel θ 1), one_rpow,
          mul_one ((s ^ p) ^ θ), rpow_mul hs, mul_comm u]
    _ ≤ M ^ θ * u ^ (1 - θ) := by
        rw [mul_comm u (s ^ p), mul_one u]
        gcongr

/-- For $`a, C, I \ge 0` and $`q > 0`, $`a \le C \cdot I^{1 / q}` if and only if
$`a^q \le C^q \cdot I`. -/
theorem le_mul_rpow_one_div_iff {a C I q : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hq : 0 < q) : a ≤ C * I ^ (1 / q) ↔ a ^ q ≤ C ^ q * I := by
  rw [← rpow_le_rpow_iff ha (by positivity) hq, mul_rpow hC (by positivity), one_div,
    rpow_inv_rpow hI hq.ne']

/-- For $`0 < \varepsilon` and $`p < 0`, arbitrarily large $`R'` satisfy
$`M \cdot R'^p < \varepsilon`. -/
theorem exists_le_mul_rpow_lt_of_neg {M ε p : ℝ} (R : ℝ) (hε : 0 < ε) (hp : p < 0) :
    ∃ R', R ≤ R' ∧ M * R' ^ p < ε := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.2 hp)).const_mul M
  rw [mul_zero] at h
  simp only [neg_neg] at h
  exact ((Filter.eventually_ge_atTop R).and (h.eventually_lt_const hε)).exists

/-- For every {lean}`K`, every $`\varepsilon > 0` and every nonzero exponent {lean}`δ`, some
$`r > 0` has $`K \cdot r^{\delta} < \varepsilon`: small $`r` when $`\delta > 0`, large $`r` when
$`\delta < 0`. -/
theorem exists_pos_mul_rpow_lt (K : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ≠ 0) :
    ∃ r, 0 < r ∧ K * r ^ δ < ε := by
  rcases le_or_gt K 0 with hK | hK
  · exact ⟨1, one_pos, by rw [one_rpow, mul_one]; linarith⟩
  -- For `K > 0`, the radius `r = (ε / (2 K)) ^ δ⁻¹` has `K * r ^ δ = ε / 2`.
  refine ⟨(ε / (2 * K)) ^ δ⁻¹, by positivity, ?_⟩
  rw [rpow_inv_rpow (by positivity) hδ]
  field_simp
  linarith

/-- If $`0 < R' \le T`, $`x \le T` and $`S + 1 \le 0`, then $`T^S \cdot x \le R'^{S + 1}`: the bound
$`T^S \cdot x \le T^{S + 1}` followed by antitonicity of $`r \mapsto r^{S + 1}` for a nonpositive
exponent. -/
theorem rpow_mul_le_rpow_add_one {T S R' x : ℝ} (hR' : 0 < R') (hTR' : R' ≤ T)
    (hS1 : S + 1 ≤ 0) (hx : x ≤ T) : T ^ S * x ≤ R' ^ (S + 1) :=
  have hT : 0 < T := hR'.trans_le hTR'
  calc T ^ S * x ≤ T ^ S * T := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = T ^ (S + 1) := (rpow_add_one hT.ne' S).symm
    _ ≤ R' ^ (S + 1) := rpow_le_rpow_of_nonpos hR' hTR' hS1

/-- The limit of the ratio $`D^n / (n \omega (D^n - \rho^n))` as $`D \to \infty` is
$`(n \omega)^{-1}`, for every real {lean}`ρ` and $`n \ne 0`. -/
theorem tendsto_pow_div_mul_sub_pow_atTop {n : ℕ} {ω : ℝ} (hn0 : n ≠ 0) (ρ : ℝ) :
    Tendsto (fun D : ℝ => D ^ n / (n * ω * (D ^ n - ρ ^ n))) atTop (𝓝 ((n * ω)⁻¹)) := by
  have h₁ : Tendsto (fun D : ℝ => (ρ / D) ^ n) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := ρ)).div_atTop tendsto_id).pow n
    rwa [zero_pow hn0] at h
  have h₂ := (tendsto_const_nhds (x := (n * ω)⁻¹)).mul
    ((tendsto_const_nhds (x := (1 : ℝ)).sub h₁).inv₀ (by norm_num))
  rw [sub_zero, inv_one, mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop |ρ|] with D hD
  have hD0 : 0 < D := (abs_nonneg ρ).trans_lt hD
  have hDρ : D ^ n - ρ ^ n ≠ 0 := by
    have : ρ ^ n < D ^ n :=
      (le_abs_self _).trans_lt (by rw [abs_pow]; exact pow_lt_pow_left₀ hD (abs_nonneg ρ) hn0)
    exact (sub_pos.2 this).ne'
  rw [div_pow, one_sub_div (pow_pos hD0 n).ne', inv_div]
  field_simp

/-- Since $`\rho^{\gamma} = \rho^{\gamma - \beta} \rho^{\beta}` for $`0 < \rho`, a bound
$`\rho^{\gamma - \beta} \le R_1^{\gamma - \beta}` gives
$`\rho^{\gamma} \le R_1^{\gamma - \beta} \rho^{\beta}`, trading the power {lean}`γ` of {lean}`ρ` for
the power {lean}`β`. The bound holds, for instance, when $`\rho \le R_1` and $`\beta \le \gamma` (by
{name}`Real.rpow_le_rpow`), or when $`0 < R_1 \le \rho` and $`\gamma \le \beta` (by
{name}`Real.rpow_le_rpow_of_nonpos`). -/
theorem rpow_le_rpow_sub_mul_rpow {ρ R₁ β γ : ℝ} (hρ : 0 < ρ)
    (h : ρ ^ (γ - β) ≤ R₁ ^ (γ - β)) : ρ ^ γ ≤ R₁ ^ (γ - β) * ρ ^ β :=
  calc ρ ^ γ = ρ ^ (γ - β) * ρ ^ β := by rw [← rpow_add hρ, sub_add_cancel]
    _ ≤ R₁ ^ (γ - β) * ρ ^ β := by gcongr

/-- Trading {lean}`a` orders in a scaled exponent: $`x^{(s - a) t} x^{a t} = x^{s t}` for
$`0 < x`. -/
theorem rpow_sub_mul_mul_rpow_mul {x : ℝ} (hx : 0 < x) (s a t : ℝ) :
    x ^ ((s - a) * t) * x ^ (a * t) = x ^ (s * t) := by
  rw [← rpow_add hx, ← add_mul, sub_add_cancel]

/-- Trading {lean}`a` orders in a natural-number scaled exponent:
$`(x^{s - a})^n x^{a n} = x^{s n}` for $`0 < x`. -/
theorem rpow_sub_pow_mul_rpow_mul_natCast {x : ℝ} (hx : 0 < x) (s a : ℝ) (n : ℕ) :
    (x ^ (s - a)) ^ n * x ^ (a * n) = x ^ (s * n) := by
  rw [← rpow_mul_natCast hx.le, rpow_sub_mul_mul_rpow_mul hx]

/-- Exponents of a positive real add along a chain: $`x^{b - a} x^{c - b} = x^{c - a}` for
$`0 < x`. -/
theorem rpow_sub_mul_rpow_sub {x : ℝ} (hx : 0 < x) (a b c : ℝ) :
    x ^ (b - a) * x ^ (c - b) = x ^ (c - a) := by
  rw [← rpow_add hx, sub_add_sub_cancel']

/-- A natural power whose exponent is a natural difference $`n - j` with $`j \le n` is the real
power with exponent $`(n : \mathbb{R}) - j`. -/
theorem pow_sub_eq_rpow_sub (x : ℝ) {j n : ℕ} (hjn : j ≤ n) : x ^ (n - j) = x ^ ((n : ℝ) - j) := by
  rw [← rpow_natCast, Nat.cast_sub hjn]

/-- Splitting a negative exponent into a natural and a real part:
$`x^{-(n + a)} = {x^{-1}}^n x^{-a}` for $`0 < x`. -/
theorem rpow_neg_natCast_add {x : ℝ} (hx : 0 < x) (n : ℕ) (a : ℝ) :
    x ^ (-((n : ℝ) + a)) = x⁻¹ ^ n * x ^ (-a) := by
  rw [neg_add, rpow_add hx, rpow_neg hx.le, rpow_natCast, inv_pow]

/-- For $`0 < x` and natural numbers $`a \le b`, $`(x^a / x^b)^M = x^{-(M |b - a|)}`. -/
theorem pow_div_pow_pow_eq_rpow_of_le {x : ℝ} (hx : 0 < x) {a b : ℕ} (hab : a ≤ b) (M : ℕ) :
    (x ^ a / x ^ b) ^ M = x ^ (-(M * |(b : ℝ) - a|)) := by
  rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hab)), ← rpow_natCast _ M, ← rpow_natCast x a,
    ← rpow_natCast x b, ← rpow_sub hx, ← rpow_mul hx.le]
  congr 1
  ring

/-- If $`a \cdot b \le K` and $`t^{-1} \le c \cdot b^q` with $`a, b \ge 0`, $`t > 0` and $`q \ge 0`,
then $`a^q \le K^q \cdot c \cdot t`. -/
theorem rpow_le_mul_of_mul_le_of_inv_le {a b K c t q : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b ≤ K) (hx : t⁻¹ ≤ c * b ^ q) (ht : 0 < t) :
    a ^ q ≤ K ^ q * c * t := by
  have hc : 0 ≤ c := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hc).le (rpow_nonneg hb q)
    linarith [inv_pos.2 ht]
  have hone : 1 ≤ c * b ^ q * t := by
    rw [← inv_mul_cancel₀ ht.ne']
    exact mul_le_mul_of_nonneg_right hx ht.le
  calc a ^ q ≤ a ^ q * (c * b ^ q * t) := le_mul_of_one_le_right (by positivity) hone
    _ = (a * b) ^ q * (c * t) := by
        rw [mul_rpow ha hb]
        ring
    _ ≤ K ^ q * (c * t) := by gcongr
    _ = K ^ q * c * t := by ring

/-- Dividing the base of a real power by a positive number divides the power by the same power
of that number, whatever the sign of the base. Mathlib's {name}`Real.div_rpow` needs a nonnegative
base. -/
theorem div_rpow_of_pos_right {c : ℝ} (hc : 0 < c) (r a : ℝ) :
    (r / c) ^ a = r ^ a / c ^ a := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [rpow_def_of_neg hr, rpow_def_of_neg (div_neg_of_neg_of_pos hr hc),
      rpow_def_of_pos hc, log_div hr.ne hc.ne', sub_mul, exp_sub]
    ring
  · exact div_rpow hr hc.le a

/-- Rescaling a power law: if $`X \le N` and $`C = C_0 N / R^{\alpha} / 2`, then
$`C_0 (r / R)^{\alpha} X \le 2 (C r^{\alpha})` for $`r \ge 0`, $`R > 0` and $`C_0 \ge 0`. -/
lemma mul_rpow_div_mul_le_two_mul {α C₀ N R r X C : ℝ} (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r)
    (hR : 0 < R) (hX : X ≤ N) (hC : C = C₀ * N / R ^ α / 2) :
    C₀ * (r / R) ^ α * X ≤ 2 * (C * r ^ α) :=
  calc _ ≤ C₀ * (r / R) ^ α * N := by gcongr
    _ = 2 * (C * r ^ α) := by rw [hC, div_rpow hr hR.le]; field_simp

/-- If $`d^2 \cdot x^2 \le B \cdot d^{2 \cdot \beta}` with $`d > 0`, then
$`x \le \sqrt{B} \cdot d^{\beta - 1}`. -/
theorem le_sqrt_mul_rpow_sub_one_of_sq_le {x d B β : ℝ} (hd : 0 < d)
    (h : d ^ 2 * x ^ 2 ≤ B * d ^ (2 * β)) : x ≤ sqrt B * d ^ (β - 1) := by
  have hsq : (d * x) ^ 2 ≤ B * (d ^ β) ^ 2 := by
    have hp : d ^ (2 * β) = (d ^ β) ^ 2 := by
      simpa only [Nat.cast_ofNat, mul_comm] using rpow_mul_natCast hd.le β 2
    rwa [hp, ← mul_pow] at h
  have h' : d * x ≤ sqrt B * d ^ β := (le_sqrt_of_sq_le hsq).trans_eq
    (by rw [sqrt_mul_sq, abs_of_nonneg (rpow_nonneg hd.le β)])
  rw [rpow_sub_one hd.ne', ← mul_div_assoc, le_div_iff₀ hd]
  linarith

/-- *Power decay of a quantity from power decay of an energy.* Suppose
$`E(r) \le A \cdot r^{2 \cdot \beta}` for $`0 < r < R / 2`, with $`\beta > 0`. Then for every
threshold $`\delta > 0` there are $`0 < \varepsilon < R / 2` and $`B` such that for
$`0 < d < \varepsilon` the energy $`E(2 \cdot d)` is below {lean}`δ`, and every $`x` with
$`d^2 \cdot x^2 \le K \cdot E(2 \cdot d)` satisfies $`x \le \sqrt{B} \cdot d^{\beta - 1}`. This
turns energy decay and a small-energy mean-value inequality on the disc of radius $`2 \cdot d` into
a pointwise power bound. -/
theorem exists_pos_le_sqrt_mul_rpow_sub_one_of_le_mul_rpow {E : ℝ → ℝ} {R A K δ β : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hβ : 0 < β) (hδ : 0 < δ)
    (hpower : ∀ r ∈ Set.Ioo 0 (R / 2), E r ≤ A * r ^ (2 * β)) :
    ∃ ε > 0, ε < R / 2 ∧ ∃ B, ∀ d ∈ Set.Ioo 0 ε, E (2 * d) < δ ∧
      ∀ x, d ^ 2 * x ^ 2 ≤ K * E (2 * d) → x ≤ √B * d ^ (β - 1) := by
  -- Choose a radius on which the energy bound at the doubled radius is below `δ`.
  have ht : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2
  have hlim : Tendsto (fun r : ℝ ↦ A * (2 * r) ^ (2 * β)) (𝓝 0) (𝓝 0) := by
    simpa [zero_rpow (by positivity : 2 * β ≠ 0)] using
      (ht.rpow_const_nhds_zero (by positivity : 0 < 2 * β)).const_mul A
  obtain ⟨η, hη, hηbound⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨min η (R / 4), lt_min hη (by positivity), (min_le_right _ _).trans_lt (by linarith),
    K * A * 2 ^ (2 * β), fun d hd ↦ ?_⟩
  have hpow := hpower (2 * d) ⟨by linarith [hd.1], by linarith [hd.2.trans_le (min_le_right _ _)]⟩
  have hsmall : A * (2 * d) ^ (2 * β) < δ := hηbound (by
    rw [dist_eq, sub_zero, abs_of_pos hd.1]
    exact hd.2.trans_le (min_le_left _ _))
  refine ⟨hpow.trans_lt hsmall, fun x hx ↦ le_sqrt_mul_rpow_sub_one_of_sq_le hd.1 ?_⟩
  have h := hx.trans (mul_le_mul_of_nonneg_left hpow hK)
  rw [mul_rpow (by norm_num) hd.1.le] at h
  linarith

/-- If $`x^r \le (r - 1) y^r + z^r` for $`1 \le r` and nonnegative {lean}`y`, {lean}`z`, both at
most {lean}`n`, then $`x \le r^{r^{-1}} n`. This turns the $`L^r` trace inequality into a bound with
constant {lean}`r ^ r⁻¹` by the Sobolev norm. -/
theorem le_rpow_inv_mul_of_rpow_le {r x y z n : ℝ} (hr : 1 ≤ r) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyn : y ≤ n) (hzn : z ≤ n) (h : x ^ r ≤ (r - 1) * y ^ r + z ^ r) :
    x ≤ r ^ r⁻¹ * n := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hn : 0 ≤ n := hy.trans hyn
  -- A negative `x` is below the nonnegative right side.
  rcases lt_or_ge x 0 with hx | hx
  · exact hx.le.trans (by positivity)
  have h1 : y ^ r ≤ n ^ r := rpow_le_rpow hy hyn hr0.le
  have h2 : z ^ r ≤ n ^ r := rpow_le_rpow hz hzn hr0.le
  rw [← rpow_le_rpow_iff hx (by positivity) hr0, mul_rpow (by positivity) hn,
    rpow_inv_rpow hr0.le hr0.ne']
  nlinarith [sub_nonneg.2 hr]

/-- Move a positive power from a nonnegative left side to the right while keeping a
nonnegative coefficient {lean}`c` outside the power. -/
theorem rpow_inv_le_mul_iff {x c y r : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hr : 0 < r) : x ^ r⁻¹ ≤ c ^ r⁻¹ * y ↔ x ≤ c * y ^ r := by
  calc
    x ^ r⁻¹ ≤ c ^ r⁻¹ * y ↔ x ≤ (c ^ r⁻¹ * y) ^ r :=
      rpow_inv_le_iff_of_pos hx (mul_nonneg (rpow_nonneg hc _) hy) hr
    _ ↔ x ≤ c * y ^ r := by rw [mul_rpow (rpow_nonneg hc _) hy, rpow_inv_rpow hc hr.ne']

/-- On $`(0, \infty)`, every real power $`u \mapsto u^t` is quasiconvex: monotone for $`t \ge 0` and
antitone for $`t \le 0`. -/
theorem quasiconvexOn_rpow_Ioi (t : ℝ) : QuasiconvexOn ℝ (Set.Ioi 0) fun u : ℝ ↦ u ^ t := by
  rcases le_total 0 t with ht | ht
  · exact ((monotoneOn_rpow_Ici_of_exponent_nonneg ht).mono Set.Ioi_subset_Ici_self).quasiconvexOn
      (convex_Ioi 0)
  · exact (antitoneOn_rpow_Ioi_of_exponent_nonpos ht).quasiconvexOn (convex_Ioi 0)

/-- For $`0 \le q`, the function $`t \mapsto (\max t 0)^q` is monotone. -/
theorem monotone_max_zero_rpow {q : ℝ} (hq : 0 ≤ q) : Monotone fun t : ℝ ↦ max t 0 ^ q :=
  fun _ _ hst ↦ rpow_le_rpow (le_max_right _ _) (max_le_max hst le_rfl) hq

/-- For $`1 \le q`, the function $`t \mapsto (\max t 0)^q` is convex, as the composition of the
convex function $`t \mapsto \max t 0` with the monotone convex function $`t \mapsto t^q` on
$`[0, \infty)`. -/
theorem convexOn_max_zero_rpow {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ fun t : ℝ ↦ max t 0 ^ q := by
  have himage : (fun t : ℝ ↦ max t 0) '' Set.univ = Set.Ici 0 := by
    ext t
    exact ⟨fun ⟨s, _, hs⟩ ↦ hs ▸ le_max_right s 0, fun ht ↦ ⟨t, trivial, max_eq_left ht⟩⟩
  refine ConvexOn.comp (g := fun t : ℝ ↦ t ^ q) ?_
    ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)) ?_ <;> rw [himage]
  · exact convexOn_rpow hq
  · exact fun s hs t _ hst ↦ rpow_le_rpow hs hst (by linarith)

/-- Lower bound for a geometric sum:
{lean}`(q : ℝ) * x ^ (((q : ℝ) - 1) / 2) ≤ ∑ j : Fin q, x ^ (j : ℕ)` for every $`q : \mathbb{N}` and
$`0 \le x`. -/
theorem natCast_mul_rpow_sub_one_div_two_le_sum_pow (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
    (q : ℝ) * x ^ (((q : ℝ) - 1) / 2) ≤ ∑ j : Fin q, x ^ (j : ℕ) := by
  rcases q with _ | q
  · simp
  have hq_sub : ((q + 1 : ℕ) : ℝ) - 1 = q := by push_cast; ring
  rw [hq_sub]
  rcases hx.eq_or_lt with rfl | hx
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have hne : (q : ℝ) / 2 ≠ 0 := by positivity
      rw [zero_rpow hne, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg le_rfl _
  have hpair (j : Fin (q + 1)) :
      2 * x ^ ((q : ℝ) / 2) ≤ x ^ (j : ℕ) + x ^ (j.rev : ℕ) := by
    have hmul : x ^ ((j : ℝ) / 2) * x ^ ((j.rev : ℝ) / 2) = x ^ ((q : ℝ) / 2) := by
      rw [← rpow_add hx]
      congr 1
      have hcast : (j : ℝ) + (j.rev : ℝ) = q := by
        rw [← Nat.cast_add, j.add_rev_cast]
      linarith
    rw [← hmul, ← mul_assoc]
    refine (two_mul_le_add_sq _ _).trans_eq ?_
    simp only [rpow_div_two_sq hx.le, rpow_natCast]
  have h2sum :
      2 * (((q + 1 : ℕ) : ℝ) * x ^ ((q : ℝ) / 2)) ≤ 2 * ∑ j : Fin (q + 1), x ^ (j : ℕ) := by
    calc 2 * (((q + 1 : ℕ) : ℝ) * x ^ ((q : ℝ) / 2))
        = ∑ _j : Fin (q + 1), 2 * x ^ ((q : ℝ) / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin (q + 1), (x ^ (j : ℕ) + x ^ (j.rev : ℕ)) :=
          Finset.sum_le_sum fun j _ ↦ hpair j
      _ = ∑ j : Fin (q + 1), x ^ (j : ℕ) + ∑ j : Fin (q + 1), x ^ (j.rev : ℕ) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ j : Fin (q + 1), x ^ (j : ℕ) := by
          rw [Fintype.sum_bijective Fin.rev Fin.rev_bijective (fun j ↦ x ^ (j.rev : ℕ))
            (fun j ↦ x ^ (j : ℕ)) (fun _ ↦ rfl), two_mul]
  linarith

end Real

/-- Real powers $`g i^f i` with finitely supported exponents {lean}`f` have finite multiplicative
support. -/
theorem Function.HasFiniteSupport.hasFiniteMulSupport_fun_rpow {α : Type*} (g : α → ℝ)
    {f : α → ℝ} (hf : f.HasFiniteSupport) : (fun i ↦ g i ^ f i).HasFiniteMulSupport :=
  hf.subset fun i hi h ↦ hi (by simp [h])

/-- A positive real raised to a finitely supported sum is the product of the powers. -/
theorem Real.rpow_finsum_of_pos {α : Type*} {a : ℝ} (ha : 0 < a) {f : α → ℝ}
    (hf : f.HasFiniteSupport) : a ^ (∑ᶠ i, f i) = ∏ᶠ i, a ^ f i := by
  rw [finsum_eq_sum f hf, finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset)
    fun i hi ↦ hf.mem_toFinset.mpr fun h ↦ hi (by simp [h]), Real.rpow_sum_of_pos ha]

/-- A real power of a finitely supported product of nonnegative reals is the product of the
powers, the real-exponent form of {name}`finprod_pow`. -/
theorem Real.finprod_rpow {α : Type*} {f : α → ℝ} (hf : f.HasFiniteMulSupport)
    (h0 : ∀ i, 0 ≤ f i) (r : ℝ) : (∏ᶠ i, f i) ^ r = ∏ᶠ i, f i ^ r := by
  rw [finprod_eq_prod_of_mulSupport_subset _ hf.coe_toFinset.ge,
    finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset)
      fun i hi ↦ hf.mem_toFinset.mpr fun h ↦ hi (by simp [h]),
    Real.finsetProd_rpow _ _ fun i _ ↦ h0 i]

/-- Raising a finitely supported product of natural powers $`\prod_i c_i^{\mu_i}` of nonnegative
reals to a real exponent {lean}`a` raises each base $`c_i` to {lean}`a`. -/
theorem Finsupp.prod_pow_rpow {σ : Type*} (μ : σ →₀ ℕ) {c : σ → ℝ}
    (hc : ∀ i ∈ μ.support, 0 ≤ c i) (a : ℝ) :
    (μ.prod (c · ^ ·)) ^ a = μ.prod fun i k ↦ (c i ^ a) ^ k := by
  rw [Finsupp.prod, Finsupp.prod,
    ← Real.finsetProd_rpow _ _ fun i hi ↦ pow_nonneg (hc i hi) _]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hc i hi),
    ← Real.rpow_mul (hc i hi), mul_comm]

/-! ### Two-sided exponential decay -/

namespace TauCeti

/-- *Rapid decay of the two-sided real exponential.* For any positive real rate {lean}`a`,
$`\exp (-(a \cdot |x|))` is little-o of $`|x|^s` at {lean}`cocompact ℝ`, for every real exponent
{lean}`s`.

Adapted from
[ForTauCeti/Analysis/Fourier/ExponentialAbs.lean](https://github.com/AIQ-Kitware/aiq-dkps-formalization/blob/main/ForTauCeti/Analysis/Fourier/ExponentialAbs.lean)
in [AIQ-Kitware/aiq-dkps-formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(Apache-2.0; copyright 2026 Kitware, Inc.; authors Jon Crall and GPT 5.6 High). -/
theorem exp_neg_mul_abs_isLittleO_abs_rpow_cocompact {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (fun x : ℝ => Real.exp (-(a * |x|))) =o[cocompact ℝ]
      (fun x : ℝ => |x| ^ s) := by
  simpa only [Function.comp_def, Real.norm_eq_abs, neg_mul] using
    (isLittleO_exp_neg_mul_rpow_atTop ha s).comp_tendsto
      (tendsto_norm_cocompact_atTop (E := ℝ))

/-- For $`x \ge 1` and $`0 < q \le 1`, if $`k \ge B \cdot \log x` then $`x^d \cdot q^k` is
at most $`x^e` for any $`e \ge d + B \cdot \log q`. -/
theorem rpow_mul_pow_le_rpow_of_log_le {x q B d e : ℝ} {k : ℕ} (hx : 1 ≤ x)
    (hq : 0 < q) (hq' : q ≤ 1) (hk : B * Real.log x ≤ k) (he : d + B * Real.log q ≤ e) :
    x ^ d * q ^ k ≤ x ^ e := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg hx
  have hqlog := Real.log_nonpos hq.le hq'
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx₀, Real.rpow_def_of_pos hq,
    ← Real.exp_add, Real.rpow_def_of_pos hx₀, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonpos_right hk hqlog, mul_le_mul_of_nonneg_right he hlog]

/-- Continuity on $`(0, \infty)` of a power-weighted composition $`t \mapsto t^q g(c t^p + \varphi)`
for any continuous function $`g : \mathbb{R} \to \mathbb{R}`. -/
theorem continuousOn_rpow_mul_comp_add {c p q φ : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun t : ℝ ↦ t ^ q * g (c * t ^ p + φ)) (Set.Ioi 0) :=
  (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne').mul
    (hg.comp_continuousOn ((continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne')).add
      continuousOn_const))

/-- The truncated cusp {lean}`min (‖x‖ ^ a) 1` has absolute value at most $`1`. -/
theorem abs_min_norm_rpow_one_le_one {E : Type*} [SeminormedAddCommGroup E] (a : ℝ) (x : E) :
    |min (‖x‖ ^ a) 1| ≤ 1 := by
  rw [abs_of_nonneg (le_min (by positivity) zero_le_one)]
  exact min_le_right _ _

/-- For $`x \ne 0` in a normed group, the truncated power $`\max \|x\| \|y\|^p` is positive. -/
theorem max_norm_rpow_pos {E : Type*} [NormedAddGroup E] {x : E} (hx : x ≠ 0) (p : ℝ) (y : E) :
    0 < max ‖x‖ ‖y‖ ^ p :=
  Real.rpow_pos_of_pos ((norm_pos_iff.2 hx).trans_le (le_max_left _ _)) p

/-- For $`x \ne 0` in a normed group, the truncated power $`y \mapsto \max \|x\| \|y\|^p` is
continuous. -/
theorem continuous_max_norm_rpow {E : Type*} [NormedAddGroup E] {x : E} (hx : x ≠ 0) (p : ℝ) :
    Continuous fun y : E ↦ max ‖x‖ ‖y‖ ^ p :=
  (continuous_const.max continuous_norm).rpow_const fun _ ↦
    Or.inl ((norm_pos_iff.2 hx).trans_le (le_max_left _ _)).ne'

/-- A single power $`P c^a`, $`a \ne 0`, with $`P \ge 0`, has infimum $`0` on $`(0, \infty)`: the
power $`c \mapsto c^a` maps $`(0, \infty)` onto itself. -/
theorem isGLB_mul_rpow_of_ne_zero {P a : ℝ} (ha : a ≠ 0) (hP : 0 ≤ P) :
    IsGLB ((fun c ↦ P * c ^ a) '' Set.Ioi 0) 0 := by
  have himg : (fun c : ℝ ↦ c ^ a) '' Set.Ioi 0 = Set.Ioi 0 := by
    refine Set.Subset.antisymm ?_ fun y (hy : 0 < y) ↦ ⟨y ^ a⁻¹, Real.rpow_pos_of_pos hy _, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact Real.rpow_pos_of_pos hc a
    · exact Real.rpow_inv_rpow hy.le ha
  have h := (isGLB_Ioi (a := (0 : ℝ))).mul_left hP
  rwa [← himg, Set.image_image, mul_zero] at h

/-- For $`u < 0`, $`a \ge 0`, $`B \ge 0` and $`e > 0`, the infimum of $`a c^u` over the scales
$`c > 0` with $`B c \le e` is $`a (B / e)^{-u}`. For $`B > 0` it is attained at the largest
admissible scale $`c = e / B`; for $`B = 0` every scale is admissible and the infimum $`0` is
approached as $`c \to \infty`. -/
theorem isGLB_mul_rpow_of_mul_le {a u B e : ℝ} (ha : 0 ≤ a) (hu : u < 0) (hB : 0 ≤ B)
    (he : 0 < e) :
    IsGLB ((fun c ↦ a * c ^ u) '' {c | 0 < c ∧ B * c ≤ e}) (a * (B / e) ^ (-u)) := by
  rcases hB.eq_or_lt with rfl | hB
  · have hS : {c : ℝ | 0 < c ∧ 0 * c ≤ e} = Set.Ioi 0 := by
      ext c
      simp [he.le]
    rw [hS, zero_div, Real.zero_rpow (neg_pos.2 hu).ne', mul_zero]
    exact isGLB_mul_rpow_of_ne_zero hu.ne ha
  · have hpow : (B / e) ^ (-u) = (e / B) ^ u := by
      rw [Real.rpow_neg (div_pos hB he).le, ← Real.inv_rpow (div_pos hB he).le, inv_div]
    rw [hpow]
    refine IsLeast.isGLB ⟨⟨e / B, ⟨div_pos he hB, (mul_div_cancel₀ e hB.ne').le⟩, rfl⟩, ?_⟩
    rintro _ ⟨c, ⟨hc, hBc⟩, rfl⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc
      ((le_div_iff₀ hB).2 (by rwa [mul_comm])) hu.le) ha

/-- Raising a base greater than one to the conjugate exponent of $`r > 1`
strictly increases it. -/
theorem self_lt_rpow_div_sub_one {x r : ℝ} (hx : 1 < x) (hr : 1 < r) :
    x < x ^ (r / (r - 1)) := by
  exact Real.self_lt_rpow_of_one_lt hx (Real.HolderConjugate.conjExponent hr).symm.lt

/-- The conjugate-power identity for a positive base, written as a product of powers.
The identity holds for every real exponent other than one. -/
theorem rpow_div_sub_one_rpow {x r : ℝ} (hx : 0 < x) (hr : r ≠ 1) :
    (x ^ (r / (r - 1))) ^ r = x ^ r * x ^ (r / (r - 1)) := by
  rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1
  rw [← sub_eq_iff_eq_add, ← mul_sub_one, div_mul_cancel₀ _ (sub_ne_zero.mpr hr)]

end TauCeti
