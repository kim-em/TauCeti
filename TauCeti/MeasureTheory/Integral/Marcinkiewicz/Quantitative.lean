/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Superlevel
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.TruncationMoments
import TauCeti.Analysis.MeanInequalities.TwoPowerSum
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Topology.Instances.ENNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Marcinkiewicz interpolation with explicit constants

Let $`T` act on $`L^s(\mu; E) + L^r(\mu; E)` for a real or complex normed space $`E`, with values in
$`[0, \infty]`-valued functions on $`\beta` (typically $`T g = \|S g(\cdot)\|` for an operator $`S`
into $`Y`-valued functions). Suppose that $`T` is subadditive almost everywhere on that sum, of weak
type $`(s, s)` with constant $`A_0` and either of weak type $`(r, r)` with constant $`A_1` or
bounded on $`L^{\infty}` with constant $`B`:

$`c^s \nu\{T g > c\} \le A_0 \int \|g\|^s \, d\mu`,
$`c^r \nu\{T g > c\} \le A_1 \int \|g\|^r \, d\mu`, $`T g \le B \|g\|_{\infty}` a.e.

Then for $`0 < s < p < r` the operator is bounded on $`L^p`, and on weak $`L^p` for inputs with
a.e. measurable image, on an arbitrary pair of measure spaces, with explicit constants built from

$`a(s, p) = \Gamma(s + 1) \Gamma(p - s) / \Gamma(p)` and $`b(r, p) = r / (r - p)`.

At each height $`t > 0` the input is split by the radial retraction $`R_\lambda` at the radius
$`\lambda = c t` into $`f - R_\lambda f \in L^s` and $`R_\lambda f \in L^r`. A weak $`L^p` input
lies in the domain of $`T` because of this splitting
({name}`TauCeti.MemLorentz.memLp_sub_radialRetraction`,
{name}`TauCeti.MemLorentz.memLp_radialRetraction`). Subadditivity and the two endpoint bounds bound
the superlevel set $`\{T f > t\}` by the moments of the two parts, and those moments were computed
in {module}`TauCeti.MeasureTheory.Integral.Marcinkiewicz.TruncationMoments`. For any splitting
weights $`d, e > 0` with $`d + e \le 1` and any scale $`c > 0`:

* $`\int (T f)^p \, d\nu \le K \int \|f\|^p \, d\mu` for $`f \in L^p`, where
  $`K = a(s, p) c^{s - p} d^{-s} A_0 + b(r, p) c^{r - p} e^{-r} A_1`;
* $`t^p \nu\{T f > t\} \le K \|f\|_{p, \infty}^p` at every height $`t > 0` for
  $`f \in L^{p, \infty}`, hence $`\|T f\|_{p, \infty}^p \le K \|f\|_{p, \infty}^p` when moreover
  $`T f` is a.e. measurable.

With $`1 / p = (1 - \theta) / s + \theta / r`, the weights $`d = 1 - \theta`, $`e = \theta` give the
coefficient $`a(s, p) (A_0 / (1 - \theta)^s) c^{s - p} + b(r, p) (A_1 / \theta^r) c^{r - p}`, to be
minimized over $`c`. For finite $`A_0`, $`A_1` the coefficient is a sum of a decreasing and an
increasing power of $`c`, and its infimum over $`c > 0` is
$`(r - s) (a(s, p) d^{-s} A_0 / (r - p))^{(r - p) / (r - s)} (b(r, p) e^{-r} A_1 / (p - s))^{(p - s) / (r - s)}`
({name}`TauCeti.isGLB_mul_rpow_add_mul_rpow`); both bounds hold with this constant. The infimum is
attained when $`A_0` and $`A_1` are positive; when one of them vanishes it is $`0`, approached as
$`c \to 0` or $`c \to \infty`. When the second endpoint is the $`L^{\infty}` bound, the scales with
$`B c \le e` make the image of $`R_{c t} f` stay below $`e t`, so only the first moment contributes.
For $`B > 0` the best of them is $`c = e / B`, and the constant becomes
$`a(s, p) (B / e)^{p - s} d^{-s} A_0`. For $`B = 0` every scale is admissible, and for finite $`A_0`
the constants tend to $`0` as $`c \to \infty`, so the same formula holds. This gives optimized
strong and weak bounds alike. For $`s = 1` and $`\theta = 1 - 1 / p` the $`p`-th root of the
constant is $`p' A_0^{1 / p} B^{1 / p'}`.

Writing the weak-type constants between two finite exponents as $`A_0 = A_s^s` and $`A_1 = A_r^r`
and taking $`d = 1 - \theta`, $`e = \theta`, the factors $`d^{-s}` and $`e^{-r}` combine with $`A_s`
and $`A_r`, and the infimum of the constants becomes the classical form of the Marcinkiewicz
constant, $`K_0 (A_s / (1 - \theta))^{p (1 - \theta)} (A_r / \theta)^{p \theta}`, with the
$`\theta`-free constant
$`K_0 = (r - s) (a(s, p) / (r - p))^{(r - p) / (r - s)} (b(r, p) / (p - s))^{(p - s) / (r - s)}`.
Its $`p`-th root is $`K_0^{1 / p} (A_s / (1 - \theta))^{1 - \theta} (A_r / \theta)^{\theta}`.

Compared with the hard truncation $`f 1_{\|f\| > c t}` used in
{module -checked}`TauCeti.MeasureTheory.Integral.Marcinkiewicz.General`, the radial retraction
trades one coefficient for the other: the first coefficient improves to $`a(s, p)` from
$`p / (p - s)`, while the second becomes $`r / (r - p)` instead of $`p / (r - p)`. In return $`T`
only needs to be defined on $`L^s + L^r` (or $`L^s + L^{\infty}`), since both parts of the splitting
lie in the endpoint spaces.

## Main statements

* {forward}`TauCeti.meas_ofReal_lt_le_add_lintegral_radialRetraction`: the superlevel-set estimate
  between two finite exponents.
* {forward}`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp`: the strong $`L^p` bound.
* {forward}`TauCeti.rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLorentz`,
  {forward}`TauCeti.eLorentzNorm_top_rpow_le_of_rpow_mul_meas_lt_le_of_memLorentz`: the weak $`L^p`
  bound.
* {forward}`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp_of_ne_top`,
  {forward}`TauCeti.rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLorentz_of_ne_top`,
  {forward}`TauCeti.eLorentzNorm_top_rpow_le_of_rpow_mul_meas_lt_le_of_memLorentz_of_ne_top`: the
  strong and weak bounds with the infimum of the constants over all scales.
* {forward}`TauCeti.lintegral_rpow_le_mul_div_rpow_mul_div_rpow_of_rpow_mul_meas_lt_le_of_memLp`,
  {forward}`TauCeti.eLorentzNorm_top_rpow_le_mul_div_rpow_mul_div_rpow_of_rpow_mul_meas_lt_le_of_memLorentz`:
  the strong and weak bounds with the constant
  $`K_0 (A_s / (1 - \theta))^{p (1 - \theta)} (A_r / \theta)^{p \theta}`.
* {forward}`TauCeti.meas_ofReal_lt_le_lintegral_sub_radialRetraction`,
  {forward}`TauCeti.lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp`,
  {forward}`TauCeti.lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp`,
  {forward}`TauCeti.rpow_mul_meas_lt_le_of_le_eLpNormEssSup_of_memLorentz`,
  {forward}`TauCeti.eLorentzNorm_top_rpow_le_of_le_eLpNormEssSup_of_memLorentz`,
  {forward}`TauCeti.rpow_mul_meas_lt_le_div_rpow_of_le_eLpNormEssSup_of_memLorentz`,
  {forward}`TauCeti.eLorentzNorm_top_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLorentz`: the same
  with an $`L^{\infty}` endpoint.
* {forward}`TauCeti.lintegral_rpow_le_mul_of_le_eLpNormEssSup_of_memLp`: the strong bound between
  weak type $`(1, 1)` with constant $`A_0` and the $`L^{\infty}` bound with constant $`1`, with the
  constant $`A_0 (p / (p - 1))^p`.
* {forward}`TauCeti.eLorentzNorm_top_rpow_apply_rpow_neg_inv_smul_le_of_rpow_mul_meas_lt_le`,
  {forward}`TauCeti.eLorentzNorm_top_rpow_apply_rpow_neg_inv_smul_le_of_le_eLpNormEssSup`: the weak
  bounds for the input $`t \mapsto t^{-1 / p} \cdot x` on $`(0, \infty)`, which lies in
  $`L^{p, \infty}` with gauge $`\|x\|` but, when $`\|x\| > 0`, not in $`L^p`, so that only the weak
  bounds apply to it.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, _Analysis in Banach Spaces_, Vol. I,
  Springer, 2016, Theorems 2.2.3–2.2.5.
* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., GTM 249, Springer, 2014, §1.3.
-/

public section

namespace TauCeti

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Elementary identities for the powers of the height -/

/-- $`(d t)^{-s} t^{p - 1} = d^{-s} t^{p - s - 1}` in $`\mathbb{R}\ge0\infty`. -/
private theorem ofReal_mul_rpow_neg_mul_ofReal_rpow_sub_one {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (s p : ℝ) :
    ENNReal.ofReal ((d * t) ^ (-s)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (d ^ (-s)) * ENNReal.ofReal (t ^ (p - s - 1)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow hd.le ht.le, mul_assoc, ← Real.rpow_add ht, show -s + (p - 1) = p - s - 1 by ring]

/-- $`t^p (d t)^{-s} a (c t)^{s - p} = a c^{s - p} d^{-s}` in $`\mathbb{R}\ge0\infty`: at the scale
$`\lambda = c t` the powers of the height {lean}`t` cancel in the weak-type bound. -/
private theorem ofReal_rpow_mul_ofReal_mul_rpow_neg_mul_ofReal_mul_rpow {a c d t : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (ht : 0 < t) (s p : ℝ) :
    ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((d * t) ^ (-s)) *
        ENNReal.ofReal (a * (c * t) ^ (s - p)) =
      ENNReal.ofReal (a * c ^ (s - p)) * ENNReal.ofReal (d ^ (-s)) := by
  have hpow : t ^ p * t ^ (-s) * t ^ (s - p) = 1 := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, show p + -s + (s - p) = 0 by ring,
      Real.rpow_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hd.le ht.le, Real.mul_rpow hc.le ht.le]
  congr 1
  calc t ^ p * (d ^ (-s) * t ^ (-s)) * (a * (c ^ (s - p) * t ^ (s - p)))
      = a * c ^ (s - p) * d ^ (-s) * (t ^ p * t ^ (-s) * t ^ (s - p)) := by ring
    _ = a * c ^ (s - p) * d ^ (-s) := by rw [hpow, mul_one]

/-- The radial retraction splits {lean}`f` as $`(f - R_l f) + R_l f`. -/
private theorem sub_radialRetraction_add_radialRetraction {α E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (l : ℝ) (f : α → E) :
    ((fun x => f x - radialRetraction l (f x)) + fun x => radialRetraction l (f x)) = f :=
  funext fun _ => sub_add_cancel _ _

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : (α → E) → β → ℝ≥0∞} {f : α → E}
  {s p r c d e t l : ℝ} {A₀ A₁ : ℝ≥0∞}

/-! ### The constants at a given scale -/

/-- For finite {lean}`A₀` and {lean}`A₁`, the constant of the bounds between two finite exponents at
the scale {lean}`c` is the sum of two real powers of {lean}`c`. -/
private theorem coeff_eq_ofReal (hs : 0 < s) (hsp : s < p) (hpr : p < r) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hA₀ : A₀ ≠ ∞) (hA₁ : A₁ ≠ ∞) :
    ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
          (A₀ * ENNReal.ofReal (d ^ (-s))) +
        ENNReal.ofReal (r / (r - p) * c ^ (r - p)) * (A₁ * ENNReal.ofReal (e ^ (-r))) =
      ENNReal.ofReal
        (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * A₀.toReal * d ^ (-s) *
            c ^ (s - p) +
          r / (r - p) * A₁.toReal * e ^ (-r) * c ^ (r - p)) := by
  -- `ofReal x * (A * ofReal y) = ofReal (x * A.toReal * y)` for `x, y ≥ 0` and finite `A`.
  have key : ∀ {x y : ℝ} {A : ℝ≥0∞}, 0 ≤ x → 0 ≤ y → A ≠ ∞ →
      ENNReal.ofReal x * (A * ENNReal.ofReal y) = ENNReal.ofReal (x * A.toReal * y) :=
    fun hx _ hA => by
      rw [ENNReal.ofReal_mul (mul_nonneg hx ENNReal.toReal_nonneg), ENNReal.ofReal_mul hx,
        ENNReal.ofReal_toReal hA, mul_assoc]
  have ha := mul_nonneg (gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le
    (Real.rpow_nonneg hc.le (s - p))
  have hb := mul_nonneg (div_nonneg (hs.trans (hsp.trans hpr)).le (sub_pos.2 hpr).le)
    (Real.rpow_nonneg hc.le (r - p))
  rw [key ha (Real.rpow_nonneg hd.le _) hA₀, key hb (Real.rpow_nonneg he.le _) hA₁,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The infimum over the scales $`c > 0` of the real expression
$`a(s, p) \operatorname{toReal}(A_0) d^{-s} c^{s - p} + b(r, p) \operatorname{toReal}(A_1) e^{-r} c^{r - p}`,
by {name}`TauCeti.isGLB_mul_rpow_add_mul_rpow`. For finite {lean}`A₀` and {lean}`A₁` this expression
represents the constant of the bounds between two finite exponents at the scale $`c`
({name}`coeff_eq_ofReal`). -/
private theorem isGLB_coeff (hs : 0 < s) (hsp : s < p) (hpr : p < r) (hd : 0 < d) (he : 0 < e) :
    IsGLB ((fun c : ℝ =>
        Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * A₀.toReal * d ^ (-s) *
            c ^ (s - p) +
          r / (r - p) * A₁.toReal * e ^ (-r) * c ^ (r - p)) '' Ioi 0)
      ((r - s) *
        (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * A₀.toReal * d ^ (-s) /
          (r - p)) ^ ((r - p) / (r - s)) *
        (r / (r - p) * A₁.toReal * e ^ (-r) / (p - s)) ^ ((p - s) / (r - s))) := by
  have h := isGLB_mul_rpow_add_mul_rpow (sub_neg.2 hsp) (sub_pos.2 hpr)
    (mul_nonneg (mul_nonneg ((gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le)
      (ENNReal.toReal_nonneg (a := A₀))) (Real.rpow_nonneg hd.le (-s)))
    (mul_nonneg (mul_nonneg (div_nonneg (hs.trans (hsp.trans hpr)).le (sub_pos.2 hpr).le)
      (ENNReal.toReal_nonneg (a := A₁))) (Real.rpow_nonneg he.le (-r)))
  rwa [sub_sub_sub_cancel_right, neg_sub] at h

/-- With an $`L^{\infty}` endpoint the admissible scales are those with $`B c \le e`. If
$`X \le a c^{s - p} K` at each of them and {lean}`K` is finite, then $`X \le a (B / e)^{p - s} K`,
also when $`B = 0`. -/
private theorem le_ofReal_mul_div_rpow {X K : ℝ≥0∞} {a B : ℝ} (ha : 0 ≤ a) (hsp : s < p)
    (hB : 0 ≤ B) (he : 0 < e) (hK : K ≠ ∞)
    (h : ∀ c, 0 < c → B * c ≤ e → X ≤ ENNReal.ofReal (a * c ^ (s - p)) * K) :
    X ≤ ENNReal.ofReal (a * (B / e) ^ (p - s)) * K := by
  have hM := isGLB_mul_rpow_of_mul_le ha (sub_neg.2 hsp) hB he
  rw [neg_sub] at hM
  exact ENNReal.le_ofReal_mul_of_isGLB hK hM (forall_mem_image.2 fun c hc => h c hc.1 hc.2)

/-- For $`0 < s < p < r`, the interpolation parameter {lean}`θ` with
$`1 / p = (1 - \theta) / s + \theta / r` satisfies $`s (r - p) / (r - s) = p (1 - \theta)` and
$`r (p - s) / (r - s) = p \theta`, and $`0 < \theta < 1`. -/
private theorem mul_div_eq_and_pos_and_lt_one_of_inv_eq {θ : ℝ} (hs : 0 < s) (hsp : s < p)
    (hpr : p < r) (hθ : p⁻¹ = (1 - θ) / s + θ / r) :
    s * ((r - p) / (r - s)) = p * (1 - θ) ∧ r * ((p - s) / (r - s)) = p * θ ∧ 0 < θ ∧ θ < 1 := by
  have hp : 0 < p := hs.trans hsp
  have hr : 0 < r := hp.trans hpr
  have hrs : 0 < r - s := by linarith
  have hθ' : p * θ * (r - s) = r * (p - s) := by
    field_simp at hθ
    linarith
  have hα : s * ((r - p) / (r - s)) = p * (1 - θ) := by
    field_simp
    linarith
  have hβ : r * ((p - s) / (r - s)) = p * θ := by
    field_simp
    linarith
  refine ⟨hα, hβ, ?_, ?_⟩
  · have : 0 < p * θ := by rw [← hβ]; exact mul_pos hr (div_pos (by linarith) hrs)
    exact pos_of_mul_pos_right this hp.le
  · have : 0 < p * (1 - θ) := by rw [← hα]; exact mul_pos hs (div_pos (by linarith) hrs)
    linarith [pos_of_mul_pos_right this hp.le]

/-- $`a (X^s) t^{-s} / y = a / y (X / t)^s` for $`X \ge 0` and $`t > 0`. -/
private theorem mul_toReal_rpow_mul_rpow_neg_div {a y t : ℝ} (X : ℝ≥0) (ht : 0 < t) (s : ℝ) :
    a * ((X : ℝ≥0∞) ^ s).toReal * t ^ (-s) / y = a / y * (X / t) ^ s := by
  rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal, Real.div_rpow X.coe_nonneg ht.le,
    Real.rpow_neg ht.le]
  ring

/-- For $`0 < s < p < r` and $`1 / p = (1 - \theta) / s + \theta / r`, the infimum of the constants
between two finite exponents with the weights $`d = 1 - \theta`, $`e = \theta` and the weak-type
constants $`A_0 = A_s^s`, $`A_1 = A_r^r` is
$`(r - s) (a / (r - p))^{(r - p) / (r - s)} (b / (p - s))^{(p - s) / (r - s)} (A_s / (1 - \theta))^{p (1 - \theta)} (A_r / \theta)^{p \theta}`.
-/
private theorem coeff_eq_of_inv_eq {a b θ : ℝ} (hs : 0 < s) (hsp : s < p) (hpr : p < r)
    (hθ : p⁻¹ = (1 - θ) / s + θ / r) (ha : 0 ≤ a) (hb : 0 ≤ b) (As Ar : ℝ≥0) :
    (r - s) * (a * ((As : ℝ≥0∞) ^ s).toReal * (1 - θ) ^ (-s) / (r - p)) ^ ((r - p) / (r - s)) *
        (b * ((Ar : ℝ≥0∞) ^ r).toReal * θ ^ (-r) / (p - s)) ^ ((p - s) / (r - s)) =
      (r - s) * (a / (r - p)) ^ ((r - p) / (r - s)) * (b / (p - s)) ^ ((p - s) / (r - s)) *
        (As / (1 - θ)) ^ (p * (1 - θ)) * (Ar / θ) ^ (p * θ) := by
  obtain ⟨hα, hβ, hθ0, hθ1⟩ := mul_div_eq_and_pos_and_lt_one_of_inv_eq hs hsp hpr hθ
  have hθ1 : 0 < 1 - θ := sub_pos.2 hθ1
  have hX₀ : 0 ≤ (As : ℝ) / (1 - θ) := div_nonneg As.coe_nonneg hθ1.le
  have hX₁ : 0 ≤ (Ar : ℝ) / θ := div_nonneg Ar.coe_nonneg hθ0.le
  rw [mul_toReal_rpow_mul_rpow_neg_div As hθ1 s, mul_toReal_rpow_mul_rpow_neg_div Ar hθ0 r,
    Real.mul_rpow (div_nonneg ha (sub_pos.2 hpr).le) (Real.rpow_nonneg hX₀ _),
    Real.mul_rpow (div_nonneg hb (sub_pos.2 hsp).le) (Real.rpow_nonneg hX₁ _),
    ← Real.rpow_mul hX₀, ← Real.rpow_mul hX₁, hα, hβ]
  ring

/-! ### Two finite exponents -/

section Finite

variable
    (hadd : ∀ g h : α → E, MemLp g (ENNReal.ofReal s) μ → MemLp h (ENNReal.ofReal r) μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → E, MemLp g (ENNReal.ofReal s) μ → ∀ c : ℝ≥0∞,
      c ^ s * ν {y | c < T g y} ≤ A₀ * ∫⁻ x, ‖g x‖ₑ ^ s ∂μ)
    (hweak₁ : ∀ g : α → E, MemLp g (ENNReal.ofReal r) μ → ∀ c : ℝ≥0∞,
      c ^ r * ν {y | c < T g y} ≤ A₁ * ∫⁻ x, ‖g x‖ₑ ^ r ∂μ)
include hadd hweak₀ hweak₁

/-- *The superlevel-set estimate between two finite exponents.* Let {lean}`T` be subadditive on
$`L^s + L^r`, of weak type $`(s, s)` with constant {lean}`A₀` and of weak type $`(r, r)` with
constant {lean}`A₁`. If the radial retraction splits {lean}`f` into $`f - R_l f \in L^s` and
$`R_l f \in L^r`, then for $`t > 0` and splitting weights $`d, e > 0` with $`d + e \le 1`

$`\nu\{T f > t\} \le A_0 (d t)^{-s} \int \|f - R_l f\|^s \, d\mu + A_1 (e t)^{-r} \int \|R_l f\|^r \, d\mu`.
-/
theorem meas_ofReal_lt_le_add_lintegral_radialRetraction (ht : 0 < t) (hd : 0 < d) (he : 0 < e)
    (hde : d + e ≤ 1) (hf₀ : MemLp (fun x => f x - radialRetraction l (f x)) (ENNReal.ofReal s) μ)
    (hf₁ : MemLp (fun x => radialRetraction l (f x)) (ENNReal.ofReal r) μ) :
    ν {y | ENNReal.ofReal t < T f y} ≤
      A₀ * ENNReal.ofReal ((d * t) ^ (-s)) * ∫⁻ x, ‖f x - radialRetraction l (f x)‖ₑ ^ s ∂μ +
        A₁ * ENNReal.ofReal ((e * t) ^ (-r)) * ∫⁻ x, ‖radialRetraction l (f x)‖ₑ ^ r ∂μ := by
  have hTf := hadd _ _ hf₀ hf₁
  rw [sub_radialRetraction_add_radialRetraction] at hTf
  refine (measure_mono_ae (setOf_ofReal_lt_ae_le_union ht.le hd.le he.le hde hTf)).trans
    ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (meas_ofReal_lt_le_of_weak (mul_pos hd ht) (hweak₀ _ hf₀ _)).trans_eq (by ring)
  · exact (meas_ofReal_lt_le_of_weak (mul_pos he ht) (hweak₁ _ hf₁ _)).trans_eq (by ring)

/-- The superlevel-set estimate at the radius $`c t`, weighted by $`t^{p - 1}` and written with
the scalar truncations of $`\|f\|`, ready for the layer cake formula. -/
private theorem meas_ofReal_lt_mul_ofReal_rpow_le_add (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ)
    (hs : 0 < s) (hsp : s < p) (hpr : p < r) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hde : d + e ≤ 1) (ht : 0 < t) :
    ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1)) ≤
      A₀ * ENNReal.ofReal (d ^ (-s)) * ((∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
          ENNReal.ofReal (t ^ (p - s - 1))) +
        A₁ * ENNReal.ofReal (e ^ (-r)) * ((∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ) *
          ENNReal.ofReal (t ^ (p - r - 1))) := by
  have hct : 0 < c * t := mul_pos hc ht
  have h := meas_ofReal_lt_le_add_lintegral_radialRetraction hadd hweak₀ hweak₁ ht hd he hde
    (hf.memLp_sub_radialRetraction hs hsp hct)
    (hf.memLp_radialRetraction (hs.trans hsp) hpr hct.le)
  simp_rw [enorm_sub_radialRetraction hct.le, enorm_radialRetraction hct.le] at h
  generalize ∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ = M₀ at h ⊢
  generalize ∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ = M₁ at h ⊢
  calc ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1))
      ≤ (A₀ * ENNReal.ofReal ((d * t) ^ (-s)) * M₀ +
          A₁ * ENNReal.ofReal ((e * t) ^ (-r)) * M₁) * ENNReal.ofReal (t ^ (p - 1)) :=
        mul_le_mul_left h _
    _ = A₀ * (ENNReal.ofReal ((d * t) ^ (-s)) * ENNReal.ofReal (t ^ (p - 1))) * M₀ +
          A₁ * (ENNReal.ofReal ((e * t) ^ (-r)) * ENNReal.ofReal (t ^ (p - 1))) * M₁ := by
        ring
    _ = _ := by
        rw [ofReal_mul_rpow_neg_mul_ofReal_rpow_sub_one hd ht,
          ofReal_mul_rpow_neg_mul_ofReal_rpow_sub_one he ht]
        ring

/-- *Marcinkiewicz interpolation with explicit constant, strong form.* Let {lean}`T` be subadditive
on $`L^s + L^r`, of weak type $`(s, s)` with constant {lean}`A₀` and of weak type $`(r, r)` with
constant {lean}`A₁`, where $`0 < s < p < r`. Then for every $`f \in L^p`, every scale $`c > 0` and
all splitting weights $`d, e > 0` with $`d + e \le 1`

$`\int (T f)^p \, d\nu \le (a(s, p) c^{s - p} d^{-s} A_0 + r / (r - p) c^{r - p} e^{-r} A_1) \int \|f\|^p \, d\mu`

with $`a(s, p) = \Gamma(s + 1) \Gamma(p - s) / \Gamma(p)`. With
$`1 / p = (1 - \theta) / s + \theta / r`, the weights $`d = 1 - \theta`, $`e = \theta` give the
constant $`a(s, p) (A_0 / (1 - \theta)^s) c^{s - p} + r / (r - p) (A_1 / \theta^r) c^{r - p}`. -/
theorem lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp (hf : MemLp f (ENNReal.ofReal p) μ)
    (hs : 0 < s) (hsp : s < p) (hpr : p < r) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hde : d + e ≤ 1) :
    ∫⁻ y, T f y ^ p ∂ν ≤
      (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
          (A₀ * ENNReal.ofReal (d ^ (-s))) +
        ENNReal.ofReal (r / (r - p) * c ^ (r - p)) * (A₁ * ENNReal.ofReal (e ^ (-r)))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp : 0 < p := hs.trans hsp
  have hr : 0 < r := hp.trans hpr
  have hfL : MemLorentz f (ENNReal.ofReal p) ∞ μ :=
    hf.memLorentz_top (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  have hm₀ : Measurable fun t => (∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
      ENNReal.ofReal (t ^ (p - s - 1)) :=
    (measurable_lintegral_tsub_rpow_comp_mul _ hs.le hc.le).mul (by fun_prop)
  have hm₁ : Measurable fun t => (∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ) *
      ENNReal.ofReal (t ^ (p - r - 1)) :=
    (measurable_lintegral_min_rpow_comp_mul _ hr.le hc.le).mul (by fun_prop)
  calc ∫⁻ y, T f y ^ p ∂ν
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1)) :=
        ν.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hp
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          (A₀ * ENNReal.ofReal (d ^ (-s)) * ((∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
              ENNReal.ofReal (t ^ (p - s - 1))) +
            A₁ * ENNReal.ofReal (e ^ (-r)) * ((∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ) *
              ENNReal.ofReal (t ^ (p - r - 1)))) := by
        gcongr ENNReal.ofReal p * ?_
        exact setLIntegral_mono' measurableSet_Ioi fun t ht =>
          meas_ofReal_lt_mul_ofReal_rpow_le_add hadd hweak₀ hweak₁ hfL hs hsp hpr hc hd he hde ht
    _ = A₀ * ENNReal.ofReal (d ^ (-s)) * (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) * ENNReal.ofReal (t ^ (p - s - 1))) +
          A₁ * ENNReal.ofReal (e ^ (-r)) * (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ) *
              ENNReal.ofReal (t ^ (p - r - 1))) := by
        rw [lintegral_add_left (hm₀.const_mul _), lintegral_const_mul _ hm₀,
          lintegral_const_mul _ hm₁]
        ring
    _ = _ := by
        rw [ofReal_mul_setLIntegral_lintegral_tsub_rpow_comp_mul hf.aestronglyMeasurable.eNorm hs
            hsp hc,
          ofReal_mul_setLIntegral_lintegral_min_rpow_comp_mul hf.aestronglyMeasurable.eNorm hp hpr
            hc]
        ring

/-- *Marcinkiewicz interpolation with explicit constant, distributional weak form.* Under the
hypotheses of {name}`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp`, for every
$`f \in L^{p, \infty}` and every height $`t > 0`

$`t^p \nu\{T f > t\} \le (a(s, p) c^{s - p} d^{-s} A_0 + r / (r - p) c^{r - p} e^{-r} A_1) \|f\|_{p, \infty}^p`.

No measurability of {lean}`T f` is needed. -/
theorem rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLorentz
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hs : 0 < s) (hsp : s < p) (hpr : p < r)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) (ht : 0 < t) :
    ENNReal.ofReal t ^ p * ν {y | ENNReal.ofReal t < T f y} ≤
      (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
          (A₀ * ENNReal.ofReal (d ^ (-s))) +
        ENNReal.ofReal (r / (r - p) * c ^ (r - p)) * (A₁ * ENNReal.ofReal (e ^ (-r)))) *
        eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  have hp : 0 < p := hs.trans hsp
  have hct : 0 < c * t := mul_pos hc ht
  set W := eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p
  have h := meas_ofReal_lt_le_add_lintegral_radialRetraction hadd hweak₀ hweak₁ ht hd he hde
    (hf.memLp_sub_radialRetraction hs hsp hct) (hf.memLp_radialRetraction hp hpr hct.le)
  calc ENNReal.ofReal t ^ p * ν {y | ENNReal.ofReal t < T f y}
      ≤ ENNReal.ofReal (t ^ p) *
          (A₀ * ENNReal.ofReal ((d * t) ^ (-s)) *
              (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p *
                (c * t) ^ (s - p)) * W) +
            A₁ * ENNReal.ofReal ((e * t) ^ (-r)) *
              (ENNReal.ofReal (r / (r - p) * (c * t) ^ (r - p)) * W)) := by
        rw [ENNReal.ofReal_rpow_of_pos ht]
        gcongr ENNReal.ofReal (t ^ p) * ?_
        exact h.trans (add_le_add
          (mul_le_mul_right (lintegral_enorm_sub_radialRetraction_rpow_le hs hsp hct f) _)
          (mul_le_mul_right (lintegral_enorm_radialRetraction_rpow_le hp hpr hct.le f) _))
    _ = A₀ * (ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((d * t) ^ (-s)) *
            ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p *
              (c * t) ^ (s - p))) * W +
          A₁ * (ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((e * t) ^ (-r)) *
            ENNReal.ofReal (r / (r - p) * (c * t) ^ (r - p))) * W := by ring
    _ = _ := by
        rw [ofReal_rpow_mul_ofReal_mul_rpow_neg_mul_ofReal_mul_rpow
            (gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le hc hd ht,
          ofReal_rpow_mul_ofReal_mul_rpow_neg_mul_ofReal_mul_rpow
            (div_pos (hp.trans hpr) (sub_pos.2 hpr)).le hc he ht]
        ring

/-- *Marcinkiewicz interpolation with explicit constant, weak form.* Under the hypotheses of
{name}`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp`, for every $`f \in L^{p, \infty}`
with a.e. measurable image {lean}`T f`

$`\|T f\|_{p, \infty}^p \le (a(s, p) c^{s - p} d^{-s} A_0 + r / (r - p) c^{r - p} e^{-r} A_1) \|f\|_{p, \infty}^p`,

with the same constant as the strong bound. -/
theorem eLorentzNorm_top_rpow_le_of_rpow_mul_meas_lt_le_of_memLorentz
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hTf : AEMeasurable (T f) ν) (hs : 0 < s)
    (hsp : s < p) (hpr : p < r) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) :
    eLorentzNorm (T f) (ENNReal.ofReal p) ∞ ν ^ p ≤
      (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
          (A₀ * ENNReal.ofReal (d ^ (-s))) +
        ENNReal.ofReal (r / (r - p) * c ^ (r - p)) * (A₁ * ENNReal.ofReal (e ^ (-r)))) *
        eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p :=
  eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le (hs.trans hsp) hTf.aestronglyMeasurable
    fun t ht => by
      simpa only [eNorm_eq_self] using rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLorentz
        hadd hweak₀ hweak₁ hf hs hsp hpr hc hd he hde ht

/-- *Marcinkiewicz interpolation between two finite exponents with the infimum over scales, strong
form.* Under the hypotheses of {name}`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp`,
with finite weak-type constants {lean}`A₀` and {lean}`A₁`, for every $`f \in L^p`

$`\int (T f)^p \, d\nu \le M \int \|f\|^p \, d\mu`, where
$`M = (r - s) (a(s, p) A_0 d^{-s} / (r - p))^{(r - p) / (r - s)} (b(r, p) A_1 e^{-r} / (p - s))^{(p - s) / (r - s)}`

with $`a(s, p) = \Gamma(s + 1) \Gamma(p - s) / \Gamma(p)` and $`b(r, p) = r / (r - p)`. The constant
$`M` is the infimum over all scales $`c > 0` of the constant
$`a(s, p) c^{s - p} d^{-s} A_0 + b(r, p) c^{r - p} e^{-r} A_1`
({name}`TauCeti.isGLB_mul_rpow_add_mul_rpow`). It is attained at some scale when {lean}`A₀` and
{lean}`A₁` are positive; when one of them vanishes, $`M = 0` is only approached as $`c \to 0` or
$`c \to \infty`. For $`1 / p = (1 - \theta) / s + \theta / r`, the weights $`d = 1 - \theta`,
$`e = \theta` and weak-type bounds $`A_0 = A_s^s`, $`A_1 = A_r^r`, it is
$`\inf_{c > 0} [a(s, p) (A_s / (1 - \theta))^s c^{s - p} + b(r, p) (A_r / \theta)^r c^{r - p}]`. -/
theorem lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp_of_ne_top
    (hf : MemLp f (ENNReal.ofReal p) μ) (hs : 0 < s) (hsp : s < p) (hpr : p < r) (hd : 0 < d)
    (he : 0 < e) (hde : d + e ≤ 1) (hA₀ : A₀ ≠ ∞) (hA₁ : A₁ ≠ ∞) :
    ∫⁻ y, T f y ^ p ∂ν ≤
      ENNReal.ofReal ((r - s) *
        (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * A₀.toReal * d ^ (-s) /
          (r - p)) ^ ((r - p) / (r - s)) *
        (r / (r - p) * A₁.toReal * e ^ (-r) / (p - s)) ^ ((p - s) / (r - s))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
  ENNReal.le_ofReal_mul_of_isGLB (hf.lintegral_enorm_rpow_ne_top (hs.trans hsp))
    (isGLB_coeff hs hsp hpr hd he) <| forall_mem_image.2 fun c hc =>
      (lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp hadd hweak₀ hweak₁ hf hs hsp hpr hc hd
        he hde).trans_eq (by rw [coeff_eq_ofReal hs hsp hpr hc hd he hA₀ hA₁])

/-- *Marcinkiewicz interpolation between two finite exponents with the infimum over scales,
distributional weak form.* Under the hypotheses of
{name}`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp_of_ne_top`, for every
$`f \in L^{p, \infty}` and every height $`t > 0`

$`t^p \nu\{T f > t\} \le M \|f\|_{p, \infty}^p`

with the same constant $`M` as for the strong bound. No measurability of {lean}`T f` is needed. -/
theorem rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLorentz_of_ne_top
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hs : 0 < s) (hsp : s < p) (hpr : p < r)
    (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) (hA₀ : A₀ ≠ ∞) (hA₁ : A₁ ≠ ∞) (ht : 0 < t) :
    ENNReal.ofReal t ^ p * ν {y | ENNReal.ofReal t < T f y} ≤
      ENNReal.ofReal ((r - s) *
        (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * A₀.toReal * d ^ (-s) /
          (r - p)) ^ ((r - p) / (r - s)) *
        (r / (r - p) * A₁.toReal * e ^ (-r) / (p - s)) ^ ((p - s) / (r - s))) *
        eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p :=
  ENNReal.le_ofReal_mul_of_isGLB
    (ENNReal.rpow_ne_top_of_nonneg (hs.trans hsp).le hf.eLorentzNorm_ne_top)
    (isGLB_coeff hs hsp hpr hd he) <| forall_mem_image.2 fun c hc =>
      (rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLorentz hadd hweak₀ hweak₁ hf hs hsp hpr
        hc hd he hde ht).trans_eq (by rw [coeff_eq_ofReal hs hsp hpr hc hd he hA₀ hA₁])

/-- *Marcinkiewicz interpolation between two finite exponents with the infimum over scales, weak
form.* Under the hypotheses of
{name}`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp_of_ne_top`, for every
$`f \in L^{p, \infty}` with a.e. measurable image

$`\|T f\|_{p, \infty}^p \le M \|f\|_{p, \infty}^p`

with the same constant $`M` as for the strong bound. -/
theorem eLorentzNorm_top_rpow_le_of_rpow_mul_meas_lt_le_of_memLorentz_of_ne_top
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hTf : AEMeasurable (T f) ν) (hs : 0 < s)
    (hsp : s < p) (hpr : p < r) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) (hA₀ : A₀ ≠ ∞)
    (hA₁ : A₁ ≠ ∞) :
    eLorentzNorm (T f) (ENNReal.ofReal p) ∞ ν ^ p ≤
      ENNReal.ofReal ((r - s) *
        (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * A₀.toReal * d ^ (-s) /
          (r - p)) ^ ((r - p) / (r - s)) *
        (r / (r - p) * A₁.toReal * e ^ (-r) / (p - s)) ^ ((p - s) / (r - s))) *
        eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p :=
  eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le (hs.trans hsp) hTf.aestronglyMeasurable
    fun t ht => by
      simpa only [eNorm_eq_self] using
        rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLorentz_of_ne_top hadd hweak₀ hweak₁ hf
          hs hsp hpr hd he hde hA₀ hA₁ ht

end Finite

/-! ### Two finite exponents and the interpolation parameter -/

section Parameter

variable {θ : ℝ} {Aₛ Aᵣ : ℝ≥0}
    (hadd : ∀ g h : α → E, MemLp g (ENNReal.ofReal s) μ → MemLp h (ENNReal.ofReal r) μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → E, MemLp g (ENNReal.ofReal s) μ → ∀ c : ℝ≥0∞,
      c ^ s * ν {y | c < T g y} ≤ (Aₛ : ℝ≥0∞) ^ s * ∫⁻ x, ‖g x‖ₑ ^ s ∂μ)
    (hweak₁ : ∀ g : α → E, MemLp g (ENNReal.ofReal r) μ → ∀ c : ℝ≥0∞,
      c ^ r * ν {y | c < T g y} ≤ (Aᵣ : ℝ≥0∞) ^ r * ∫⁻ x, ‖g x‖ₑ ^ r ∂μ)
include hadd hweak₀ hweak₁

/-- *The Marcinkiewicz interpolation theorem with explicit constant, strong form.* Let {lean}`T` be
a.e. subadditive on pairs $`g \in L^s`, $`h \in L^r`, of weak type $`(s, s)` with norm constant
{lean}`Aₛ` and of weak type $`(r, r)` with norm constant {lean}`Aᵣ`, where $`0 < s < p < r` and
$`1 / p = (1 - \theta) / s + \theta / r`. Then for every $`f \in L^p`

$`\int (T f)^p \, d\nu \le K_0 (A_s / (1 - \theta))^{p (1 - \theta)} (A_r / \theta)^{p \theta} \int \|f\|^p \, d\mu`,

$`K_0 = (r - s) (a(s, p) / (r - p))^{(r - p) / (r - s)} (r / (r - p) / (p - s))^{(p - s) / (r - s)}`,

with $`a(s, p) = \Gamma(s + 1) \Gamma(p - s) / \Gamma(p)`. Taking {lean}`p`-th roots, the $`L^p`
norm of {lean}`T f` is at most
$`K_0^{1 / p} (A_s / (1 - \theta))^{1 - \theta} (A_r / \theta)^{\theta} \|f\|_p`. The {lean}`p`-th
power of this constant is
$`\inf_{\alpha > 0} (a(s, p) (A_s / (1 - \theta))^s \alpha^{s - p} + r / (r - p) (A_r / \theta)^r \alpha^{r - p})`,
the optimal choice of the splitting scale with the weights $`1 - \theta` and {lean}`θ`
({name}`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp_of_ne_top`). -/
theorem lintegral_rpow_le_mul_div_rpow_mul_div_rpow_of_rpow_mul_meas_lt_le_of_memLp
    (hf : MemLp f (ENNReal.ofReal p) μ) (hs : 0 < s) (hsp : s < p) (hpr : p < r)
    (hθ : p⁻¹ = (1 - θ) / s + θ / r) :
    ∫⁻ y, T f y ^ p ∂ν ≤
      ENNReal.ofReal ((r - s) *
          (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p / (r - p)) ^
            ((r - p) / (r - s)) *
          (r / (r - p) / (p - s)) ^ ((p - s) / (r - s)) *
          (Aₛ / (1 - θ)) ^ (p * (1 - θ)) * (Aᵣ / θ) ^ (p * θ)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  obtain ⟨-, -, hθ0, hθ1⟩ := mul_div_eq_and_pos_and_lt_one_of_inv_eq hs hsp hpr hθ
  have h := lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp_of_ne_top hadd hweak₀ hweak₁ hf hs
    hsp hpr (sub_pos.2 hθ1) hθ0 (by linarith)
    (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top)
  rwa [coeff_eq_of_inv_eq hs hsp hpr hθ (gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le
    (div_pos ((hs.trans hsp).trans hpr) (sub_pos.2 hpr)).le] at h

/-- *The Marcinkiewicz interpolation theorem with explicit constant, weak form.* Under the operator
and exponent hypotheses of
{name}`TauCeti.lintegral_rpow_le_mul_div_rpow_mul_div_rpow_of_rpow_mul_meas_lt_le_of_memLp`, but
with $`f \in L^{p, \infty}` ({name}`MemLorentz`) in place of $`f \in L^p`, and with a.e. measurable
image {lean}`T f`

$`\|T f\|_{p, \infty}^p \le K_0 (A_s / (1 - \theta))^{p (1 - \theta)} (A_r / \theta)^{p \theta} \|f\|_{p, \infty}^p`,

with the same constant $`K_0` as the strong bound. -/
theorem eLorentzNorm_top_rpow_le_mul_div_rpow_mul_div_rpow_of_rpow_mul_meas_lt_le_of_memLorentz
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hTf : AEMeasurable (T f) ν) (hs : 0 < s)
    (hsp : s < p) (hpr : p < r) (hθ : p⁻¹ = (1 - θ) / s + θ / r) :
    eLorentzNorm (T f) (ENNReal.ofReal p) ∞ ν ^ p ≤
      ENNReal.ofReal ((r - s) *
          (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p / (r - p)) ^
            ((r - p) / (r - s)) *
          (r / (r - p) / (p - s)) ^ ((p - s) / (r - s)) *
          (Aₛ / (1 - θ)) ^ (p * (1 - θ)) * (Aᵣ / θ) ^ (p * θ)) *
        eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  obtain ⟨-, -, hθ0, hθ1⟩ := mul_div_eq_and_pos_and_lt_one_of_inv_eq hs hsp hpr hθ
  have h := eLorentzNorm_top_rpow_le_of_rpow_mul_meas_lt_le_of_memLorentz_of_ne_top hadd hweak₀
    hweak₁ hf hTf hs hsp hpr (sub_pos.2 hθ1) hθ0 (by linarith)
    (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.coe_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top)
  rwa [coeff_eq_of_inv_eq hs hsp hpr hθ (gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le
    (div_pos ((hs.trans hsp).trans hpr) (sub_pos.2 hpr)).le] at h

end Parameter

/-! ### An $`L^{\infty}` endpoint -/

section Infinite

variable {B : ℝ}
    (hadd : ∀ g h : α → E, MemLp g (ENNReal.ofReal s) μ → MemLp h ∞ μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → E, MemLp g (ENNReal.ofReal s) μ → ∀ c : ℝ≥0∞,
      c ^ s * ν {y | c < T g y} ≤ A₀ * ∫⁻ x, ‖g x‖ₑ ^ s ∂μ)
    (hinfty : ∀ g : α → E, MemLp g ∞ μ → T g ≤ᵐ[ν] fun _ => ENNReal.ofReal B * eLpNormEssSup g μ)
include hadd hweak₀ hinfty

/-- *The superlevel-set estimate with an $`L^{\infty}` endpoint.* Let {lean}`T` be subadditive on
$`L^s + L^{\infty}`, of weak type $`(s, s)` with constant {lean}`A₀` and bounded on $`L^{\infty}`
with constant {lean}`B`. If $`f - R_l f \in L^s` and the radius obeys $`B l \le e t`, then the image
of $`R_l f` stays below $`e t`, and for splitting weights $`d > 0`, $`e \ge 0` with $`d + e \le 1`

$`\nu\{T f > t\} \le A_0 (d t)^{-s} \int \|f - R_l f\|^s \, d\mu`. -/
theorem meas_ofReal_lt_le_lintegral_sub_radialRetraction (hf : AEStronglyMeasurable f μ)
    (ht : 0 < t) (hl : 0 ≤ l) (hd : 0 < d) (he : 0 ≤ e) (hde : d + e ≤ 1) (hBl : B * l ≤ e * t)
    (hf₀ : MemLp (fun x => f x - radialRetraction l (f x)) (ENNReal.ofReal s) μ) :
    ν {y | ENNReal.ofReal t < T f y} ≤
      A₀ * ENNReal.ofReal ((d * t) ^ (-s)) * ∫⁻ x, ‖f x - radialRetraction l (f x)‖ₑ ^ s ∂μ := by
  have hbound : ∀ᵐ x ∂μ, ‖radialRetraction l (f x)‖ₑ ≤ ENNReal.ofReal l :=
    .of_forall fun x => by
      rw [enorm_radialRetraction hl]
      exact min_le_right _ _
  have hf₁ : MemLp (fun x => radialRetraction l (f x)) ∞ μ :=
    memLp_top_of_bound_eNorm
      ((lipschitzWith_radialRetraction hl).continuous.comp_aestronglyMeasurable hf) l.toNNReal
      hbound
  have hTf := hadd _ _ hf₀ hf₁
  rw [sub_radialRetraction_add_radialRetraction] at hTf
  -- The image of the retracted part never exceeds `e t`.
  have hnull : ν {y | ENNReal.ofReal (e * t) < T (fun x => radialRetraction l (f x)) y} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hinfty _ hf₁] with y hy hlt
    refine not_lt.2 (hy.trans ?_) (mem_ofPred.1 hlt)
    calc ENNReal.ofReal B * eLpNormEssSup (fun x => radialRetraction l (f x)) μ
        ≤ ENNReal.ofReal B * ENNReal.ofReal l := by
          gcongr
          exact eLpNormEssSup_le_of_ae_eNorm_bound hbound
      _ ≤ ENNReal.ofReal (e * t) := by
          rw [← ENNReal.ofReal_mul' hl]
          exact ENNReal.ofReal_le_ofReal hBl
  refine (measure_mono_ae (setOf_ofReal_lt_ae_le_union ht.le hd.le he hde hTf)).trans
    ((measure_union_le _ _).trans ?_)
  rw [hnull, add_zero]
  exact (meas_ofReal_lt_le_of_weak (mul_pos hd ht) (hweak₀ _ hf₀ _)).trans_eq (by ring)

/-- The superlevel-set estimate with an $`L^{\infty}` endpoint at the radius $`c t`, where
$`B c \le e` makes the radius admissible. -/
private theorem meas_ofReal_lt_le_lintegral_sub_radialRetraction_mul
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hs : 0 < s) (hsp : s < p) (hc : 0 < c)
    (hd : 0 < d) (he : 0 ≤ e) (hde : d + e ≤ 1) (hBc : B * c ≤ e) (ht : 0 < t) :
    ν {y | ENNReal.ofReal t < T f y} ≤ A₀ * ENNReal.ofReal ((d * t) ^ (-s)) *
      ∫⁻ x, ‖f x - radialRetraction (c * t) (f x)‖ₑ ^ s ∂μ :=
  meas_ofReal_lt_le_lintegral_sub_radialRetraction hadd hweak₀ hinfty hf.aestronglyMeasurable ht
    (mul_pos hc ht).le hd he hde (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBc ht.le)
    (hf.memLp_sub_radialRetraction hs hsp (mul_pos hc ht))

/-- The superlevel-set estimate with an $`L^{\infty}` endpoint at the radius $`c t`, weighted by
$`t^{p - 1}` and written with the scalar truncation of $`\|f\|`, ready for the layer cake formula.
-/
private theorem meas_ofReal_lt_mul_ofReal_rpow_le (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ)
    (hs : 0 < s) (hsp : s < p) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) (hde : d + e ≤ 1)
    (hBc : B * c ≤ e) (ht : 0 < t) :
    ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1)) ≤
      A₀ * ENNReal.ofReal (d ^ (-s)) * ((∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
        ENNReal.ofReal (t ^ (p - s - 1))) := by
  have h := meas_ofReal_lt_le_lintegral_sub_radialRetraction_mul hadd hweak₀ hinfty hf hs hsp hc
    hd he hde hBc ht
  simp_rw [enorm_sub_radialRetraction (mul_pos hc ht).le] at h
  generalize ∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ = M₀ at h ⊢
  calc ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1))
      ≤ A₀ * ENNReal.ofReal ((d * t) ^ (-s)) * M₀ * ENNReal.ofReal (t ^ (p - 1)) :=
        mul_le_mul_left h _
    _ = A₀ * (ENNReal.ofReal ((d * t) ^ (-s)) * ENNReal.ofReal (t ^ (p - 1))) * M₀ := by ring
    _ = _ := by
        rw [ofReal_mul_rpow_neg_mul_ofReal_rpow_sub_one hd ht]
        ring

/-- *Marcinkiewicz interpolation with an $`L^{\infty}` endpoint and explicit constant, strong form.*
Let {lean}`T` be subadditive on $`L^s + L^{\infty}`, of weak type $`(s, s)` with constant {lean}`A₀`
and bounded on $`L^{\infty}` with constant {lean}`B`, where $`0 < s < p`. Then for every
$`f \in L^p`, every scale $`c > 0` with $`B c \le e` and all splitting weights $`d > 0`, $`e \ge 0`
with $`d + e \le 1`

$`\int (T f)^p \, d\nu \le a(s, p) c^{s - p} d^{-s} A_0 \int \|f\|^p \, d\mu`

with $`a(s, p) = \Gamma(s + 1) \Gamma(p - s) / \Gamma(p)`. -/
theorem lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp (hf : MemLp f (ENNReal.ofReal p) μ)
    (hs : 0 < s) (hsp : s < p) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) (hde : d + e ≤ 1)
    (hBc : B * c ≤ e) :
    ∫⁻ y, T f y ^ p ∂ν ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp : 0 < p := hs.trans hsp
  have hfL : MemLorentz f (ENNReal.ofReal p) ∞ μ :=
    hf.memLorentz_top (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  have hm₀ : Measurable fun t => (∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
      ENNReal.ofReal (t ^ (p - s - 1)) :=
    (measurable_lintegral_tsub_rpow_comp_mul _ hs.le hc.le).mul (by fun_prop)
  calc ∫⁻ y, T f y ^ p ∂ν
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1)) :=
        ν.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hp
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          A₀ * ENNReal.ofReal (d ^ (-s)) * ((∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
            ENNReal.ofReal (t ^ (p - s - 1))) := by
        gcongr ENNReal.ofReal p * ?_
        exact setLIntegral_mono' measurableSet_Ioi fun t ht =>
          meas_ofReal_lt_mul_ofReal_rpow_le hadd hweak₀ hinfty hfL hs hsp hc hd he hde hBc ht
    _ = _ := by
        rw [lintegral_const_mul _ hm₀, mul_left_comm,
          ofReal_mul_setLIntegral_lintegral_tsub_rpow_comp_mul hf.aestronglyMeasurable.eNorm hs
            hsp hc]
        ring

/-- *Marcinkiewicz interpolation with an $`L^{\infty}` endpoint, the optimal scale.* Let {lean}`T`
be subadditive on $`L^s + L^{\infty}`, of weak type $`(s, s)` with finite constant {lean}`A₀` and
bounded on $`L^{\infty}` with constant $`B \ge 0`, where $`0 < s < p`. Then for every $`f \in L^p`
and all splitting weights $`d, e > 0` with $`d + e \le 1`

$`\int (T f)^p \, d\nu \le a(s, p) (B / e)^{p - s} d^{-s} A_0 \int \|f\|^p \, d\mu`

with $`a(s, p) = \Gamma(s + 1) \Gamma(p - s) / \Gamma(p)`; in particular $`\int (T f)^p \, d\nu = 0`
when $`B = 0`. The finiteness of {lean}`A₀` matters only in that case. With $`s = 1`, $`d = 1 / p`
and $`e = 1 - 1 / p`, the {lean}`p`-th root of the constant is $`p' A_0^{1 / p} B^{1 / p'}`. -/
theorem lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp
    (hf : MemLp f (ENNReal.ofReal p) μ) (hs : 0 < s) (hsp : s < p) (hB : 0 ≤ B) (hd : 0 < d)
    (he : 0 < e) (hde : d + e ≤ 1) (hA₀ : A₀ ≠ ∞) :
    ∫⁻ y, T f y ^ p ∂ν ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * (B / e) ^ (p - s)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [mul_assoc]
  exact le_ofReal_mul_div_rpow ((gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le) hsp hB he
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA₀ ENNReal.ofReal_ne_top)
      (hf.lintegral_enorm_rpow_ne_top (hs.trans hsp)))
    fun c hc hBc => (lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp hadd hweak₀ hinfty hf hs hsp hc
      hd he.le hde hBc).trans_eq (mul_assoc _ _ _)

/-- *Marcinkiewicz interpolation with an $`L^{\infty}` endpoint and explicit constant,
distributional weak form.* Under the hypotheses of
{name}`TauCeti.lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp`, for every $`f \in L^{p, \infty}` and
every height $`t > 0`

$`t^p \nu\{T f > t\} \le a(s, p) c^{s - p} d^{-s} A_0 \|f\|_{p, \infty}^p`.

No measurability of {lean}`T f` is needed. -/
theorem rpow_mul_meas_lt_le_of_le_eLpNormEssSup_of_memLorentz
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hs : 0 < s) (hsp : s < p) (hc : 0 < c)
    (hd : 0 < d) (he : 0 ≤ e) (hde : d + e ≤ 1) (hBc : B * c ≤ e) (ht : 0 < t) :
    ENNReal.ofReal t ^ p * ν {y | ENNReal.ofReal t < T f y} ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  have h := meas_ofReal_lt_le_lintegral_sub_radialRetraction_mul hadd hweak₀ hinfty hf hs hsp hc
    hd he hde hBc ht
  calc ENNReal.ofReal t ^ p * ν {y | ENNReal.ofReal t < T f y}
      ≤ ENNReal.ofReal (t ^ p) * (A₀ * ENNReal.ofReal ((d * t) ^ (-s)) *
          (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p *
            (c * t) ^ (s - p)) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p)) := by
        rw [ENNReal.ofReal_rpow_of_pos ht]
        gcongr ENNReal.ofReal (t ^ p) * ?_
        exact h.trans (mul_le_mul_right
          (lintegral_enorm_sub_radialRetraction_rpow_le hs hsp (mul_pos hc ht) f) _)
    _ = A₀ * (ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((d * t) ^ (-s)) *
          ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p *
            (c * t) ^ (s - p))) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by ring
    _ = _ := by
        rw [ofReal_rpow_mul_ofReal_mul_rpow_neg_mul_ofReal_mul_rpow
          (gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le hc hd ht]
        ring

/-- *Marcinkiewicz interpolation with an $`L^{\infty}` endpoint and explicit constant, weak form.*
Under the hypotheses of {name}`TauCeti.lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp`, for every
$`f \in L^{p, \infty}` with a.e. measurable image {lean}`T f`

$`\|T f\|_{p, \infty}^p \le a(s, p) c^{s - p} d^{-s} A_0 \|f\|_{p, \infty}^p`,

with the same constant as the strong bound. -/
theorem eLorentzNorm_top_rpow_le_of_le_eLpNormEssSup_of_memLorentz
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hTf : AEMeasurable (T f) ν) (hs : 0 < s)
    (hsp : s < p) (hc : 0 < c) (hd : 0 < d) (he : 0 ≤ e) (hde : d + e ≤ 1) (hBc : B * c ≤ e) :
    eLorentzNorm (T f) (ENNReal.ofReal p) ∞ ν ^ p ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p :=
  eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le (hs.trans hsp) hTf.aestronglyMeasurable
    fun t ht => by
      simpa only [eNorm_eq_self] using rpow_mul_meas_lt_le_of_le_eLpNormEssSup_of_memLorentz
        hadd hweak₀ hinfty hf hs hsp hc hd he hde hBc ht

/-- *Marcinkiewicz interpolation with an $`L^{\infty}` endpoint, optimized bound, distributional
weak form.* Under the hypotheses of
{name}`TauCeti.lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp`, for every
$`f \in L^{p, \infty}` and every height $`t > 0`

$`t^p \nu\{T f > t\} \le a(s, p) (B / e)^{p - s} d^{-s} A_0 \|f\|_{p, \infty}^p`,

the same constant as for the strong bound. No measurability of {lean}`T f` is needed. -/
theorem rpow_mul_meas_lt_le_div_rpow_of_le_eLpNormEssSup_of_memLorentz
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hs : 0 < s) (hsp : s < p) (hB : 0 ≤ B)
    (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) (hA₀ : A₀ ≠ ∞) (ht : 0 < t) :
    ENNReal.ofReal t ^ p * ν {y | ENNReal.ofReal t < T f y} ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * (B / e) ^ (p - s)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  rw [mul_assoc]
  exact le_ofReal_mul_div_rpow ((gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le) hsp hB he
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA₀ ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (hs.trans hsp).le hf.eLorentzNorm_ne_top))
    fun c hc hBc => (rpow_mul_meas_lt_le_of_le_eLpNormEssSup_of_memLorentz hadd hweak₀ hinfty hf
      hs hsp hc hd he.le hde hBc ht).trans_eq (mul_assoc _ _ _)

/-- *Marcinkiewicz interpolation with an $`L^{\infty}` endpoint, optimized bound, weak form.* Under
the hypotheses of {name}`TauCeti.lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp`, for every
$`f \in L^{p, \infty}` with a.e. measurable image

$`\|T f\|_{p, \infty}^p \le a(s, p) (B / e)^{p - s} d^{-s} A_0 \|f\|_{p, \infty}^p`,

the same constant as for the strong bound; in particular $`\|T f\|_{p, \infty} = 0` when $`B = 0`.
-/
theorem eLorentzNorm_top_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLorentz
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hTf : AEMeasurable (T f) ν) (hs : 0 < s)
    (hsp : s < p) (hB : 0 ≤ B) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) (hA₀ : A₀ ≠ ∞) :
    eLorentzNorm (T f) (ENNReal.ofReal p) ∞ ν ^ p ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * (B / e) ^ (p - s)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p :=
  eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le (hs.trans hsp) hTf.aestronglyMeasurable
    fun t ht => by
      simpa only [eNorm_eq_self] using
        rpow_mul_meas_lt_le_div_rpow_of_le_eLpNormEssSup_of_memLorentz hadd hweak₀ hinfty hf hs
          hsp hB hd he hde hA₀ ht

end Infinite

/-- The constant of the strong bound at $`s = 1`, $`B = 1`, $`d = 1 / p` and $`e = 1 - 1 / p`:
$`\Gamma(2) \Gamma(p - 1) / \Gamma(p) (1 / (1 - 1 / p))^{p - 1} (1 / p)^{-1} = (p / (p - 1))^p`. -/
private theorem gamma_mul_rpow_mul_inv_rpow_neg_one (hp : 1 < p) :
    Real.Gamma (1 + 1) * Real.Gamma (p - 1) / Real.Gamma p * (1 / (1 - p⁻¹)) ^ (p - 1) *
      p⁻¹ ^ (-1 : ℝ) = (p / (p - 1)) ^ p := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.2 hp.ne'
  have hr : 1 / (1 - p⁻¹) = p / (p - 1) := by
    field_simp
  rw [gamma_one_add_one_mul_gamma_sub_one_div_gamma hp, hr, Real.rpow_neg_one, inv_inv,
    Real.rpow_sub_one (div_pos (by linarith) (sub_pos.2 hp)).ne']
  field_simp

/-- *Marcinkiewicz interpolation between weak type $`(1, 1)` and a contraction on $`L^{\infty}`.*
Let {lean}`T` be subadditive on $`L^1 + L^{\infty}`, of weak type $`(1, 1)` with constant
{lean}`A₀`, and bounded on $`L^{\infty}` with constant $`1`. Then for $`1 < p < \infty` and every
$`f \in L^p`

$`\int (T f)^p \, d\nu \le A_0 (p / (p - 1))^p \int \|f\|^p \, d\mu`.

For $`A_0 < \infty` this is {name}`TauCeti.lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp`
with $`s = 1`, $`B = 1` and splitting weights $`d = 1 / p`, $`e = 1 - 1 / p`. The bound also holds
for $`A_0 = \infty`. -/
theorem lintegral_rpow_le_mul_of_le_eLpNormEssSup_of_memLp
    (hadd : ∀ g h : α → E, MemLp g 1 μ → MemLp h ∞ μ → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak : ∀ g : α → E, MemLp g 1 μ → ∀ c : ℝ≥0∞, c * ν {y | c < T g y} ≤ A₀ * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (hinfty : ∀ g : α → E, MemLp g ∞ μ → T g ≤ᵐ[ν] fun _ => eLpNormEssSup g μ)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hp : 1 < p) :
    ∫⁻ y, T f y ^ p ∂ν ≤ A₀ * ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rcases eq_or_ne A₀ ∞ with rfl | hA₀
  · -- The right-hand side is infinite unless `f = 0` a.e., and then `T f ≤ ‖f‖_∞ = 0` a.e.
    rw [ENNReal.top_mul (ENNReal.ofReal_pos.2
      (Real.rpow_pos_of_pos (div_pos hp₀ (sub_pos.2 hp)) p)).ne']
    rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) 0 with h0 | h0
    · have hf0 : (‖f ·‖ₑ) =ᵐ[μ] 0 := by
        rw [lintegral_eq_zero_iff' (hf.aestronglyMeasurable.eNorm.pow_const p)] at h0
        exact h0.mono fun x hx => (ENNReal.rpow_eq_zero_iff_of_pos hp₀).1 hx
      have hsup : eLpNormEssSup f μ = 0 := by
        rw [eLpNormEssSup_eq_essSup_eNorm]
        exact (essSup_congr_ae hf0).trans (by simp)
      have hf' : MemLp f ∞ μ := by
        rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero,
          eLpNorm_exponent_top hf.aestronglyMeasurable, hsup]
        exact ENNReal.zero_lt_top
      rw [lintegral_congr_ae ((hinfty f hf').mono fun y hy => by
        rw [nonpos_iff_eq_zero.1 (hy.trans_eq hsup), ENNReal.zero_rpow_of_pos hp₀])]
      simp
    · simp [ENNReal.top_mul h0]
  have key := lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp (T := T) (ν := ν) (s := 1)
    (B := 1) (d := p⁻¹) (e := 1 - p⁻¹) (by simpa using hadd) (by simpa using hweak)
    (by simpa using hinfty) hf one_pos hp zero_le_one (inv_pos.2 hp₀)
    (sub_pos.2 (inv_lt_one_of_one_lt₀ hp)) (by linarith) hA₀
  rwa [mul_left_comm, ← ENNReal.ofReal_mul' (by positivity),
    gamma_mul_rpow_mul_inv_rpow_neg_one hp] at key

/-! ### The weak power function

On $`(0, \infty)` the function $`t \mapsto t^{-1 / p} \cdot x` lies in $`L^{p, \infty}` with gauge
$`\|x\|` ({name}`TauCeti.memLorentz_rpow_neg_inv_smul_Ioi`,
{name}`TauCeti.eLorentzNorm_rpow_neg_inv_smul_Ioi`) but, for $`\|x\| > 0`, not in $`L^p`
({name}`TauCeti.not_memLp_rpow_neg_inv_smul_Ioi`, stated for a normed fibre, where $`\|x\| > 0`
means $`x \ne 0`). The strong bounds therefore say nothing about it, while the weak bounds apply and
bound $`\|T (t \mapsto t^{-1 / p} \cdot x)\|_{p, \infty}` by the Marcinkiewicz constant times
$`\|x\|`. -/

section WeakPower

/-- With the real exponent $`p > 0`, the power $`t \mapsto t^{-1 / p} \cdot x` lies in
$`L^{p, \infty}((0, \infty))` ({name}`TauCeti.memLorentz_rpow_neg_inv_smul_Ioi`) with gauge $`\|x\|`
({name}`TauCeti.eLorentzNorm_rpow_neg_inv_smul_Ioi`), so a bound by its gauge is a bound by
$`\|x\|`. -/
private theorem le_mul_eNorm_rpow_of_memLorentz_rpow_neg_inv_smul_Ioi (hp : 0 < p) (x : E)
    {X K : ℝ≥0∞} (h : MemLorentz (fun t : ℝ => t ^ (-p⁻¹) • x) (ENNReal.ofReal p) ∞
      (volume.restrict (Ioi 0)) → X ≤ K * eLorentzNorm (fun t : ℝ => t ^ (-p⁻¹) • x)
        (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) ^ p) :
    X ≤ K * ‖x‖ₑ ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hf := memLorentz_rpow_neg_inv_smul_Ioi hp0 ENNReal.ofReal_ne_top x
  have hfx := eLorentzNorm_rpow_neg_inv_smul_Ioi hp0 ENNReal.ofReal_ne_top x
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le] at hf hfx
  exact hfx ▸ h hf

/-- *Marcinkiewicz interpolation of the weak power function between two finite exponents.* Let
{lean}`T` be a.e. subadditive on pairs $`g \in L^s((0, \infty); E)`, $`h \in L^r((0, \infty); E)`,
of weak type $`(s, s)` with norm constant {lean}`Aₛ` and of weak type $`(r, r)` with norm constant
{lean}`Aᵣ`, where $`0 < s < p < r` and $`1 / p = (1 - \theta) / s + \theta / r`. For every $`x : E`
the function $`f t = t^{-1 / p} \cdot x`, which is not in $`L^p` when $`\|x\| > 0`
({name}`TauCeti.not_memLp_rpow_neg_inv_smul_Ioi`), has, when $`T f` is a.e. measurable,

$`\|T f\|_{p, \infty}^p \le K_0 (A_s / (1 - \theta))^{p (1 - \theta)} (A_r / \theta)^{p \theta} \|x\|^p`,

with the constant $`K_0` of
{name}`TauCeti.eLorentzNorm_top_rpow_le_mul_div_rpow_mul_div_rpow_of_rpow_mul_meas_lt_le_of_memLorentz`,
which applies to $`f` because $`f \in L^{p, \infty}`. -/
theorem eLorentzNorm_top_rpow_apply_rpow_neg_inv_smul_le_of_rpow_mul_meas_lt_le
    {T : (ℝ → E) → β → ℝ≥0∞} {θ : ℝ} {Aₛ Aᵣ : ℝ≥0}
    (hadd : ∀ g h : ℝ → E, MemLp g (ENNReal.ofReal s) (volume.restrict (Ioi 0)) →
      MemLp h (ENNReal.ofReal r) (volume.restrict (Ioi 0)) → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : ℝ → E, MemLp g (ENNReal.ofReal s) (volume.restrict (Ioi 0)) → ∀ c : ℝ≥0∞,
      c ^ s * ν {y | c < T g y} ≤ (Aₛ : ℝ≥0∞) ^ s * ∫⁻ t in Ioi 0, ‖g t‖ₑ ^ s)
    (hweak₁ : ∀ g : ℝ → E, MemLp g (ENNReal.ofReal r) (volume.restrict (Ioi 0)) → ∀ c : ℝ≥0∞,
      c ^ r * ν {y | c < T g y} ≤ (Aᵣ : ℝ≥0∞) ^ r * ∫⁻ t in Ioi 0, ‖g t‖ₑ ^ r)
    (x : E) (hTx : AEMeasurable (T fun t => t ^ (-p⁻¹) • x) ν) (hs : 0 < s) (hsp : s < p)
    (hpr : p < r) (hθ : p⁻¹ = (1 - θ) / s + θ / r) :
    eLorentzNorm (T fun t => t ^ (-p⁻¹) • x) (ENNReal.ofReal p) ∞ ν ^ p ≤
      ENNReal.ofReal ((r - s) *
          (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p / (r - p)) ^
            ((r - p) / (r - s)) *
          (r / (r - p) / (p - s)) ^ ((p - s) / (r - s)) *
          (Aₛ / (1 - θ)) ^ (p * (1 - θ)) * (Aᵣ / θ) ^ (p * θ)) * ‖x‖ₑ ^ p :=
  le_mul_eNorm_rpow_of_memLorentz_rpow_neg_inv_smul_Ioi (hs.trans hsp) x fun hf =>
    eLorentzNorm_top_rpow_le_mul_div_rpow_mul_div_rpow_of_rpow_mul_meas_lt_le_of_memLorentz
      hadd hweak₀ hweak₁ hf hTx hs hsp hpr hθ

/-- *Marcinkiewicz interpolation of the weak power function with an $`L^{\infty}` endpoint.* Let
{lean}`T` be a.e. subadditive on pairs $`g \in L^s((0, \infty); E)`,
$`h \in L^{\infty}((0, \infty); E)`, of weak type $`(s, s)` with constant {lean}`A₀` and bounded on
$`L^{\infty}` with constant $`B \ge 0`, where $`0 < s < p`. For every $`x : E` the function
$`f t = t^{-1 / p} \cdot x`, which is not in $`L^p` when $`\|x\| > 0`
({name}`TauCeti.not_memLp_rpow_neg_inv_smul_Ioi`), has, when $`T f` is a.e. measurable and for all
splitting weights $`d, e > 0` with $`d + e \le 1`,

$`\|T f\|_{p, \infty}^p \le a(s, p) (B / e)^{p - s} d^{-s} A_0 \|x\|^p`,

with $`a(s, p) = \Gamma(s + 1) \Gamma(p - s) / \Gamma(p)`, as in
{name}`TauCeti.eLorentzNorm_top_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLorentz`. -/
theorem eLorentzNorm_top_rpow_apply_rpow_neg_inv_smul_le_of_le_eLpNormEssSup
    {T : (ℝ → E) → β → ℝ≥0∞} {B : ℝ}
    (hadd : ∀ g h : ℝ → E, MemLp g (ENNReal.ofReal s) (volume.restrict (Ioi 0)) →
      MemLp h ∞ (volume.restrict (Ioi 0)) → T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : ℝ → E, MemLp g (ENNReal.ofReal s) (volume.restrict (Ioi 0)) → ∀ c : ℝ≥0∞,
      c ^ s * ν {y | c < T g y} ≤ A₀ * ∫⁻ t in Ioi 0, ‖g t‖ₑ ^ s)
    (hinfty : ∀ g : ℝ → E, MemLp g ∞ (volume.restrict (Ioi 0)) →
      T g ≤ᵐ[ν] fun _ => ENNReal.ofReal B * eLpNormEssSup g (volume.restrict (Ioi 0)))
    (x : E) (hTx : AEMeasurable (T fun t => t ^ (-p⁻¹) • x) ν) (hs : 0 < s) (hsp : s < p)
    (hB : 0 ≤ B) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) (hA₀ : A₀ ≠ ∞) :
    eLorentzNorm (T fun t => t ^ (-p⁻¹) • x) (ENNReal.ofReal p) ∞ ν ^ p ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * (B / e) ^ (p - s)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * ‖x‖ₑ ^ p :=
  le_mul_eNorm_rpow_of_memLorentz_rpow_neg_inv_smul_Ioi (hs.trans hsp) x fun hf =>
    eLorentzNorm_top_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLorentz hadd hweak₀ hinfty hf
      hTx hs hsp hB hd he hde hA₀

end WeakPower

end TauCeti
