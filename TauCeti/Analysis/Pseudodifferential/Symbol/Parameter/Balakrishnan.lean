/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.HomogeneousAbove
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Contour
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Homogeneous
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.TruncatedParametrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
import scripts.DocRoles

set_option doc.verso true

/-!
# Balakrishnan integrals of parameter-dependent symbols

For a strictly positive operator $`A` and $`0 < \sigma < 1`, Balakrishnan's formula writes the
negative power $`A^{-\sigma}` as an integral of the resolvent along the negative real axis,

$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} (A + t)^{-1} \, dt`

({name}`CFC.rpow_neg_eq_integral_ringInverse_add` for bounded $`A`,
{name (scope := "TauCeti.Analysis.InnerProductSpace.LinearPMap.Power")}`LinearPMap.negPow_eq_integral_resolvent`
for operators with compact resolvent). It is Seeley's contour integral
$`\frac{i}{2\pi} \int_\Gamma \lambda^{-\sigma} (A - \lambda)^{-1} \, d\lambda` around the spectrum,
collapsed onto the cut. Replacing the resolvent by a strongly parameter-dependent symbol
$`b((x, \xi), \lambda)` ({name}`TauCeti.ParameterSymbol`) of order $`m`, for instance a parametrix
of $`A - \lambda` (of order $`-2` for an operator $`A` of order $`2`), gives the symbol

$`(x, \xi) \mapsto \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} b((x, \xi), -t) \, dt`

({forward}`TauCeti.ParameterSymbol.balakrishnanIntegral`). It is a symbol of order
$`m - 2 \sigma + 2`, the spectral parameter counting as two frequency orders, as soon as
$`\sigma < 1`, $`m - 2 \sigma + 2 < 0` and the closed negative real axis lies in the set $`\Lambda`
of spectral parameters. This is the contour integral {name}`TauCeti.ParameterSymbol.contourIntegral`
along the path $`t \mapsto -|t|` with the weight $`t^{-\sigma}` on $`t > 0`, which has an integrable
singularity at $`t = 0`.

At a point $`(x, \xi)` where the symbol is the inverse of $`A + t` along the axis, $`A` a strictly
positive operator on a complex Hilbert space $`V`, the integral is the power $`A^{-\sigma}` of the
continuous functional calculus
({forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_eq_rpow`). So for a symbol $`a`
elliptic with parameter whose values along the axis are $`a((x, \xi), -t) = A + t` with $`A`
strictly positive, the integral of the inverse symbol $`a^{-1}` is the pointwise power
$`A^{-\sigma}` ({forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse`), and
the integral of a truncated right parametrix $`B_n` of $`a` with at least one term
({name}`TauCeti.ParameterSymbol.rightParametrix`) is $`A^{-\sigma}` up to a symbol of order
$`-m - 2 \sigma + 1`, one order lower
({forward}`TauCeti.ParameterSymbol.exists_coefficient_balakrishnanIntegral_rightParametrix_eq_rpow_add`).
For $`m = 2` this identifies the leading term of Seeley's symbol of the power $`A^{-\sigma}`, of
order $`-2 \sigma`, with the pointwise power of the full symbol wherever the latter is strictly
positive. Where the symbol inverts a positive scalar $`(q + t) \cdot 1` along the axis, the integral
is $`q^{-\sigma} \cdot 1` on any complex Banach space $`V`, with no functional calculus
({forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_eq_rpow_smul_one`,
{forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse_of_smul_one`); this
covers matrix-valued symbols on $`\mathbb{C}^{\iota}` with its sup norm, which is not a Hilbert
space.

*Quantization.* Write $`B_{\sigma}(b)` for the Balakrishnan integral of $`b`. Its quantization is
the integral of the quantizations, the operator form of Balakrishnan's formula with $`(A + t)^{-1}`
replaced by $`\operatorname{Op}(b(-t))`:

$`\operatorname{Op}(B_\sigma(b)) = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} \operatorname{Op}(b(-t)) \, dt`,

on Schwartz functions at each point
({forward}`TauCeti.ParameterSymbol.quantizeSchwartzValue_balakrishnanIntegral`) and, for $`b`
vanishing at the positions outside a compact set, as a Bochner integral of operators
$`H^s \to H^{s - m'}` for $`m - 2 \sigma + 2 < m' \le 0`
({forward}`TauCeti.ParameterSymbol.quantizeSobolev_balakrishnanIntegral`). These are cases of
{name}`TauCeti.ParameterSymbol.quantizeSchwartzValue_contourIntegral` and
{name}`TauCeti.ParameterSymbol.quantizeSobolev_contourIntegral`. The comparison of these operators
with the spectral power of an operator, which needs the resolvent $`(A + t)^{-1}` to be the
quantization $`\operatorname{Op}(b(-t))` up to remainders decaying in $`t`, is not made here; for
operators of Laplace type on a compact manifold it is
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub`.
For the shifted Laplacian $`s - \Delta`, $`s > 0`, the integral of its resolvent symbol is the
Fourier multiplier $`(s + \|\xi\|^2)^{-\sigma}`
({forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse_shiftedLaplacian`); the
symbol of $`s - \Delta - z` is elliptic with parameter near the closed negative real axis
({name}`TauCeti.ParameterSymbol.isElliptic_shiftedLaplacian_of_re_le`).

*Classical expansions.* Since the spectral parameter counts as two frequency orders, the
substitution $`t \mapsto s^2 t` turns quasi-homogeneity of $`b` under
$`(\xi, \lambda) \mapsto (s \xi, s^2 \lambda)` into homogeneity of its integral in $`\xi`: if $`b`
is quasi-homogeneous of degree $`\mu` at frequencies of norm at least $`R`
({name}`TauCeti.ParameterSymbol.IsQuasiHomogeneousAbove`), its integral is homogeneous of degree
$`\mu - 2 \sigma + 2` there
({forward}`TauCeti.ParameterSymbol.IsQuasiHomogeneousAbove.isHomogeneousAbove_balakrishnanIntegral`).
Hence if $`b \sim \sum_j b_j` is an asymptotic expansion into terms $`b_j` of orders $`m - j`, each
quasi-homogeneous of degree $`m - j` at large frequencies, as are the terms of Seeley's resolvent
parametrix, the integral of $`b` is a classical symbol of order $`m - 2 \sigma + 2`, whose
homogeneous terms are the integrals of the $`b_j` at large frequencies
({forward}`TauCeti.ParameterSymbol.classicalBalakrishnanIntegral`). Where $`b_0` inverts $`A + t`
along the axis, its principal symbol is $`A^{-\sigma}`
({forward}`TauCeti.ParameterSymbol.coefficient_principal_classicalBalakrishnanIntegral_eq_rpow`).
Applied to the formal right inverse of an expansion $`a \sim \sum_j a_j` of orders $`m - j` whose
terms are quasi-homogeneous at large frequencies, the cut-off terms of Seeley's resolvent
parametrix, this shows that Seeley's symbol of the negative power is classical of order
$`-m - 2 \sigma + 2`, with principal symbol the Balakrishnan integral of the inverse of the leading
term
({forward}`TauCeti.ParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_expansionRightInverseTerms`),
that is $`\sigma(A)^{-\sigma}` where $`\sigma(A)` is strictly positive, and $`q^{-\sigma} \cdot 1`
where it is a positive scalar $`q \cdot 1`. The partial sums of an asymptotic sum
$`b \sim \sum_j b_j`, such as the truncations $`B_n = \sum_{j < N} q_j` of the formal right inverse
from which resolvent parametrices are built, have Balakrishnan integrals equal to that of $`b` up to
a symbol of order $`m - N - 2 \sigma + 2`
({forward}`TauCeti.ParameterSymbol.IsAsymptoticSum.exists_balakrishnanIntegral_sum_eq_sub`). Since
the integral commutes with composition on the left by smooth functions of the position
({forward}`TauCeti.ParameterSymbol.balakrishnanIntegral_ofSpatial_comp`), the same holds for the
cut-off truncations $`\psi B_n` with $`\psi(x)` multiplying both sides.

## Main declarations

* {forward}`TauCeti.ParameterSymbol.balakrishnanIntegral`: the symbol
  $`(x, \xi) \mapsto \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} b((x, \xi), -t) \, dt`
  of order $`m - 2 \sigma + 2`, with
  {forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral` for its coefficient. It is
  linear in the parameter-dependent symbol
  ({forward}`TauCeti.ParameterSymbol.balakrishnanIntegralₗ`) and commutes with the order inclusions
  and with composition on the left by smooth functions of the position
  ({forward}`TauCeti.ParameterSymbol.balakrishnanIntegral_ofSpatial_comp`).
* {forward}`TauCeti.ParameterSymbol.quantizeSchwartzValue_balakrishnanIntegral`,
  {forward}`TauCeti.ParameterSymbol.quantizeSobolev_balakrishnanIntegral`: its quantization is the
  Balakrishnan integral of the quantizations, on Schwartz functions and on Sobolev spaces, with an
  integrable integrand
  ({forward}`TauCeti.ParameterSymbol.integrableOn_rpow_smul_quantizeSobolev_toSymbol`).
* {forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_eq_rpow`: the integral of a
  left inverse of $`A + t` along the axis is $`A^{-\sigma}`.
* {forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse`: the integral of the
  inverse of a symbol $`a` elliptic with parameter, equal to $`A + t` along the axis, is
  $`A^{-\sigma}`.
* {forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_eq_rpow_smul_one`,
  {forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse_of_smul_one`: the same
  for a scalar symbol, equal to $`(q + t) \cdot 1` along the axis, whose integral is
  $`q^{-\sigma} \cdot 1`, on any complex Banach space.
* {forward}`TauCeti.ParameterSymbol.exists_coefficient_balakrishnanIntegral_rightParametrix_eq_rpow_add`:
  the integral of a truncated right parametrix is $`A^{-\sigma}` up to one fixed symbol of lower
  order.
* {forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse_shiftedLaplacian`: the
  integral of the resolvent symbol of $`s - \Delta` is $`(s + \|\xi\|^2)^{-\sigma}`.
* {forward}`TauCeti.ParameterSymbol.IsQuasiHomogeneousAbove.isHomogeneousAbove_balakrishnanIntegral`:
  the integral of a symbol quasi-homogeneous at large frequencies is homogeneous there.
* {forward}`TauCeti.ParameterSymbol.IsAsymptoticSum.balakrishnanIntegral`: the integral of an
  asymptotic sum is the asymptotic sum of the integrals.
* {forward}`TauCeti.ParameterSymbol.IsAsymptoticSum.exists_balakrishnanIntegral_sum_eq_sub`: the
  integral of a partial sum $`\sum_{j < N} b_j` is that of $`b \sim \sum_j b_j` up to a symbol of
  order $`m - N - 2 \sigma + 2`.
* {forward}`TauCeti.ParameterSymbol.classicalBalakrishnanIntegral`: the integral of a
  quasi-homogeneous expansion as a classical symbol, with its homogeneous terms
  ({forward}`TauCeti.ParameterSymbol.coefficient_term_classicalBalakrishnanIntegral`) and principal
  symbol ({forward}`TauCeti.ParameterSymbol.coefficient_principal_classicalBalakrishnanIntegral`,
  {forward}`TauCeti.ParameterSymbol.coefficient_principal_classicalBalakrishnanIntegral_eq_rpow`).
* {forward}`TauCeti.ParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_expansionRightInverseTerms`:
  the Balakrishnan integral of an asymptotic sum of the formal right inverse of an expansion that is
  quasi-homogeneous at large frequencies is classical, with principal symbol the integral of the
  inverse of the leading term.

## References

* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by
  them*, Pacific J. Math. 10 (1960), 419–437.
* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, Chapter II, §§10–11.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace TauCeti

namespace ParameterSymbol

/-! ### The integral along the negative real axis -/

section Integral

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m σ : ℝ}

/-- The path $`t \mapsto -|t|` runs through the closed negative real axis. -/
private theorem continuous_neg_abs : Continuous fun t : ℝ ↦ -((|t| : ℝ) : ℂ) := by
  fun_prop

private theorem neg_abs_mem (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (t : ℝ) :
    -((|t| : ℝ) : ℂ) ∈ Λ := by
  simpa using hΛ (-|t|) (neg_nonpos.2 (abs_nonneg t))

private theorem exists_one_add_abs_le_neg_abs :
    ∃ c, ∀ t : ℝ, 1 + |t| ≤ c * (1 + ‖-((|t| : ℝ) : ℂ)‖) :=
  ⟨1, fun t ↦ by simp⟩

/-- The weight $`t^{-\sigma}` on $`t > 0`, extended by $`0`. -/
private theorem aestronglyMeasurable_indicator_rpow (σ : ℝ) :
    AEStronglyMeasurable (Set.indicator (Ioi 0) fun t : ℝ ↦ ((t ^ (-σ) : ℝ) : ℂ)) :=
  ((by fun_prop : Measurable fun t : ℝ ↦ ((t ^ (-σ) : ℝ) : ℂ)).indicator
    measurableSet_Ioi).aestronglyMeasurable

private theorem exists_norm_indicator_rpow_le (σ : ℝ) :
    ∃ C, ∀ t : ℝ, ‖Set.indicator (Ioi 0) (fun t : ℝ ↦ ((t ^ (-σ) : ℝ) : ℂ)) t‖ ≤
      C * (|t| ^ (-σ) + (1 + |t|) ^ (-σ)) := by
  refine ⟨1, fun t ↦ ?_⟩
  rcases lt_or_ge 0 t with ht | ht
  · rw [indicator_of_mem (mem_Ioi.2 ht), Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), abs_of_pos ht, one_mul]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
  · rw [indicator_of_notMem (notMem_Ioi.2 ht), norm_zero, one_mul]
    positivity

/-- The integral against the weight $`t^{-\sigma}` on $`t > 0` along the path $`t \mapsto -|t|` is
the integral over $`t > 0` along $`t \mapsto -t`. -/
private theorem integral_indicator_rpow_smul_neg_abs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (σ : ℝ) (f : ℂ → E) :
    ∫ t : ℝ, (Ioi 0).indicator (fun t : ℝ ↦ ((t ^ (-σ) : ℝ) : ℂ)) t • f (-((|t| : ℝ) : ℂ)) =
      ∫ t in Ioi (0 : ℝ), t ^ (-σ) • f (-(t : ℂ)) := by
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rcases lt_or_ge 0 t with ht | ht
  · rw [indicator_of_mem (mem_Ioi.2 ht), indicator_of_mem (mem_Ioi.2 ht), abs_of_pos ht,
      Complex.coe_smul]
  · rw [indicator_of_notMem (notMem_Ioi.2 ht), indicator_of_notMem (notMem_Ioi.2 ht), zero_smul]

variable (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1)

section

variable (hm : m - 2 * σ + 2 < 0)

/-- *The Balakrishnan integral of a parameter-dependent symbol.* For a parameter-dependent symbol
{lean}`b` of order {lean}`m` whose set of spectral parameters contains the closed negative real
axis, and $`\sigma < 1` with $`m - 2 \sigma + 2 < 0`, the symbol

$`(x, \xi) \mapsto \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} b((x, \xi), -t) \, dt`

of order $`m - 2 \sigma + 2` ({forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral`).
For a resolvent parametrix {lean}`b` of an operator $`A` of order $`2` (so $`m = -2`) and
$`0 < \sigma < 1`, it is the symbol-level analogue of Balakrishnan's resolvent integral for the
negative power $`A^{-\sigma}`, of order $`-2 \sigma`. Pointwise, where {lean}`b` inverts $`A + t`
along the axis, it is the power $`A^{-\sigma}`
({forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_eq_rpow`,
{forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse`). -/
def balakrishnanIntegral (b : ParameterSymbol n Λ V W m) : Symbol n V W (m - 2 * σ + 2) :=
  Symbol.inclusion (le_of_eq (by ring)) (((Real.sin (Real.pi * σ) / Real.pi : ℝ) : ℂ) •
    b.contourIntegral continuous_neg_abs (neg_abs_mem hΛ) (aestronglyMeasurable_indicator_rpow σ)
      exists_one_add_abs_le_neg_abs (exists_norm_indicator_rpow_le σ) (by linarith)
      (by linarith))

/-- The coefficient of the Balakrishnan integral:
$`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} b((x, \xi), -t) \, dt`. -/
@[simp]
theorem coefficient_balakrishnanIntegral (b : ParameterSymbol n Λ V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (b.balakrishnanIntegral hΛ hσ hm).coefficient p = (Real.sin (Real.pi * σ) / Real.pi) •
      ∫ t in Ioi (0 : ℝ), t ^ (-σ) • b.coefficient (p, -(t : ℂ)) := by
  simp only [balakrishnanIntegral, Symbol.coefficient_inclusion, Symbol.coefficient_smul,
    Pi.smul_apply, coefficient_contourIntegral]
  rw [integral_indicator_rpow_smul_neg_abs σ fun z ↦ b.coefficient (p, z), Complex.coe_smul]

@[simp]
theorem balakrishnanIntegral_zero :
    (0 : ParameterSymbol n Λ V W m).balakrishnanIntegral hΛ hσ hm = 0 := by
  simp [balakrishnanIntegral]

@[simp]
theorem balakrishnanIntegral_add (b c : ParameterSymbol n Λ V W m) :
    (b + c).balakrishnanIntegral hΛ hσ hm =
      b.balakrishnanIntegral hΛ hσ hm + c.balakrishnanIntegral hΛ hσ hm := by
  simp [balakrishnanIntegral]

@[simp]
theorem balakrishnanIntegral_smul (c : ℂ) (b : ParameterSymbol n Λ V W m) :
    (c • b).balakrishnanIntegral hΛ hσ hm = c • b.balakrishnanIntegral hΛ hσ hm := by
  simp [balakrishnanIntegral, smul_comm c]

@[simp]
theorem balakrishnanIntegral_neg (b : ParameterSymbol n Λ V W m) :
    (-b).balakrishnanIntegral hΛ hσ hm = -b.balakrishnanIntegral hΛ hσ hm := by
  simp [balakrishnanIntegral]

@[simp]
theorem balakrishnanIntegral_sub (b c : ParameterSymbol n Λ V W m) :
    (b - c).balakrishnanIntegral hΛ hσ hm =
      b.balakrishnanIntegral hΛ hσ hm - c.balakrishnanIntegral hΛ hσ hm := by
  simp [balakrishnanIntegral, smul_sub]

/-- The Balakrishnan integral as a $`\mathbb{C}`-linear map from parameter-dependent symbols of
order {lean}`m` to symbols of order $`m - 2 \sigma + 2`. -/
def balakrishnanIntegralₗ : ParameterSymbol n Λ V W m →ₗ[ℂ] Symbol n V W (m - 2 * σ + 2) where
  toFun b := b.balakrishnanIntegral hΛ hσ hm
  map_add' := balakrishnanIntegral_add hΛ hσ hm
  map_smul' := balakrishnanIntegral_smul hΛ hσ hm

@[simp]
theorem balakrishnanIntegralₗ_apply (b : ParameterSymbol n Λ V W m) :
    balakrishnanIntegralₗ hΛ hσ hm b = b.balakrishnanIntegral hΛ hσ hm :=
  (rfl)

/-- The Balakrishnan integral of a finite sum is the sum of the Balakrishnan integrals, so a
finite parametrix expansion may be integrated term by term. -/
@[simp]
theorem balakrishnanIntegral_sum {ι : Type*} (s : Finset ι) (b : ι → ParameterSymbol n Λ V W m) :
    (∑ i ∈ s, b i).balakrishnanIntegral hΛ hσ hm = ∑ i ∈ s, (b i).balakrishnanIntegral hΛ hσ hm :=
  map_sum (balakrishnanIntegralₗ hΛ hσ hm) b s

end

/-- The Balakrishnan integral commutes with the order inclusions. -/
@[simp]
theorem balakrishnanIntegral_inclusion {m' : ℝ} (h : m ≤ m') (hm' : m' - 2 * σ + 2 < 0)
    (b : ParameterSymbol n Λ V W m) :
    (inclusion h b).balakrishnanIntegral hΛ hσ hm' =
      Symbol.inclusion (by linarith) (b.balakrishnanIntegral hΛ hσ (by linarith)) :=
  Symbol.ext <| funext fun p ↦ by
    simp only [coefficient_balakrishnanIntegral, coefficient_inclusion,
      Symbol.coefficient_inclusion]

/-- The Balakrishnan integral commutes with composition on the left by a smooth function {lean}`f`
of the position: $`B_{\sigma}(f b)(x, \xi) = f(x) B_{\sigma}(b)(x, \xi)`. In particular it commutes
with multiplication by a cutoff $`\psi(x)`, as in the local parametrices $`\psi B_n` of a manifold.
-/
@[simp]
theorem balakrishnanIntegral_ofSpatial_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [CompleteSpace U] [CompleteSpace W]
    (f : CoordinateSpace n → W →L[ℂ] U) (hf : ContDiff ℝ ∞ f) (b : ParameterSymbol n Λ V W m)
    (hm' : 0 + m - 2 * σ + 2 < 0) :
    ((ofSpatial f hf).comp b).balakrishnanIntegral hΛ hσ hm' =
      Symbol.inclusion (le_of_eq (by ring))
        ((Symbol.ofSpatial f hf).comp (b.balakrishnanIntegral hΛ hσ (by linarith))) :=
  Symbol.ext <| funext fun p ↦ by
    simp [balakrishnanIntegral, Symbol.coefficient_inclusion]

/-- The Balakrishnan integral commutes with the image under a complex-linear map {lean}`Φ` of the
coefficient spaces ({name}`TauCeti.ParameterSymbol.map`):
$`B_{\sigma}(\Phi \circ b) = \Phi \circ B_{\sigma}(b)`. For instance the scalar entries
$`\mathcal{l} \circ B_{\sigma}(b) \circ e` are the Balakrishnan integrals of the entries of
{lean}`b`. -/
@[simp]
theorem balakrishnanIntegral_map {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] [CompleteSpace W] [CompleteSpace W']
    (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W')) (b : ParameterSymbol n Λ V W m)
    (hm : m - 2 * σ + 2 < 0) :
    (b.map (Φ.restrictScalars ℝ)).balakrishnanIntegral hΛ hσ hm =
      (b.balakrishnanIntegral hΛ hσ hm).map (Φ.restrictScalars ℝ) :=
  Symbol.ext <| funext fun p ↦ by
    simp [balakrishnanIntegral, Symbol.coefficient_inclusion]

end Integral

/-! ### Quantization -/

section Quantization

open scoped SchwartzMap

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {m σ : ℝ}
  (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : m - 2 * σ + 2 < 0)

section Schwartz

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- *Quantization of a Balakrishnan integral, on Schwartz functions.* For a Schwartz function
{lean}`u` and a position {lean}`x`,

$`\operatorname{Op}(B_\sigma(b)) u(x) = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} \operatorname{Op}(b(-t)) u(x) \, dt`,

where $`B_{\sigma}(b)` is the Balakrishnan integral of {lean}`b`. For a resolvent parametrix
{lean}`b` of an operator $`A`, the right side is Balakrishnan's formula for $`A^{-\sigma}` with the
resolvents $`(A + t)^{-1}` replaced by the quantizations $`\operatorname{Op}(b(-t))`. -/
theorem quantizeSchwartzValue_balakrishnanIntegral (b : ParameterSymbol n Λ V W m)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (b.balakrishnanIntegral hΛ hσ hm).coefficient u x =
      (Real.sin (Real.pi * σ) / Real.pi) •
        ∫ t in Ioi (0 : ℝ),
          t ^ (-σ) • quantizeSchwartzValue (b.toSymbol (-(t : ℂ))).coefficient u x := by
  rw [balakrishnanIntegral, Symbol.coefficient_inclusion, Symbol.coefficient_smul,
    quantizeSchwartzValue_smul_left, quantizeSchwartzValue_contourIntegral,
    integral_indicator_rpow_smul_neg_abs σ fun z ↦
      quantizeSchwartzValue (b.toSymbol z).coefficient u x, Complex.coe_smul]

/-- If {lean}`b` vanishes at the positions outside a compact set {lean}`K`, for every frequency and
spectral parameter, then so does its Balakrishnan integral. -/
theorem hasCompactSpatialSupport_balakrishnanIntegral (b : ParameterSymbol n Λ V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hb : ∀ x ∉ K, ∀ ξ z, b.coefficient ((x, ξ), z) = 0) :
    (b.balakrishnanIntegral hΛ hσ hm).HasCompactSpatialSupport :=
  ((b.hasCompactSpatialSupport_contourIntegral continuous_neg_abs (neg_abs_mem hΛ)
    (aestronglyMeasurable_indicator_rpow σ) exists_one_add_abs_le_neg_abs
    (exists_norm_indicator_rpow_le σ) (by linarith) (by linarith) hK hb).smul _).inclusion _

end Schwartz

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m' : ℝ}

/-- *Quantization of a Balakrishnan integral, on Sobolev spaces.* Let {lean}`b` vanish at the
positions outside a compact set {lean}`K`, and let $`m - 2 \sigma + 2 < m' \le 0`. As bounded
operators $`H^s \to H^{s - m'}`, the quantization of the Balakrishnan integral $`B_{\sigma}(b)` of
{lean}`b` is

$`\operatorname{Op}(B_\sigma(b)) = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} \operatorname{Op}(b(-t)) \, dt`,

a Bochner integral of operators. For a resolvent parametrix {lean}`b` of an operator $`A`, this is
Balakrishnan's formula for $`A^{-\sigma}` with the resolvents $`(A + t)^{-1}` replaced by the
operators $`\operatorname{Op}(b(-t))`. -/
theorem quantizeSobolev_balakrishnanIntegral (b : ParameterSymbol n Λ V W m)
    (hm' : m - 2 * σ + 2 < m') (hm'0 : m' ≤ 0) (K : TopologicalSpace.Compacts (CoordinateSpace n))
    (hb : ∀ x ∉ K, ∀ ξ z, b.coefficient ((x, ξ), z) = 0) (s : ℝ) :
    (Symbol.inclusion hm'.le (b.balakrishnanIntegral hΛ hσ hm)).quantizeSobolev
        ((b.hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm K.isCompact hb).inclusion
          hm'.le) s =
      (Real.sin (Real.pi * σ) / Real.pi) • ∫ t in Ioi (0 : ℝ), t ^ (-σ) •
        (Symbol.inclusion (m' := m') (by linarith) (b.toSymbol (-(t : ℂ)))).quantizeSobolev
          ((b.hasCompactSpatialSupport_toSymbol _ K.isCompact fun x hx ξ ↦ hb x hx ξ _).inclusion
            (by linarith)) s := by
  have hσ' : -1 < -σ := by linarith
  have hm₁ : m + 2 * -σ + 2 < 0 := by linarith
  have hm₂ : m + 2 * -σ + 2 < m' := by linarith
  set c := b.contourIntegral continuous_neg_abs (neg_abs_mem hΛ)
    (aestronglyMeasurable_indicator_rpow σ) exists_one_add_abs_le_neg_abs
    (exists_norm_indicator_rpow_le σ) hσ' hm₁
  have hc := (b.hasCompactSpatialSupport_contourIntegral continuous_neg_abs (neg_abs_mem hΛ)
    (aestronglyMeasurable_indicator_rpow σ) exists_one_add_abs_le_neg_abs
    (exists_norm_indicator_rpow_le σ) hσ' hm₁ K.isCompact hb).inclusion hm₂.le
  have heq : Symbol.inclusion hm'.le (b.balakrishnanIntegral hΛ hσ hm) =
      ((Real.sin (Real.pi * σ) / Real.pi : ℝ) : ℂ) • Symbol.inclusion hm₂.le c :=
    Symbol.ext <| funext fun p ↦ by
      simp only [balakrishnanIntegral, Symbol.coefficient_inclusion, Symbol.coefficient_smul, c]
  calc _ = (((Real.sin (Real.pi * σ) / Real.pi : ℝ) : ℂ) •
        Symbol.inclusion hm₂.le c).quantizeSobolev (hc.smul _) s := by congr 1
    _ = _ := by
      rw [Symbol.quantizeSobolev_smul hc, b.quantizeSobolev_contourIntegral continuous_neg_abs
        (neg_abs_mem hΛ) (aestronglyMeasurable_indicator_rpow σ) exists_one_add_abs_le_neg_abs
        (exists_norm_indicator_rpow_le σ) hσ' hm₁ hm₂ hm'0 K hb s,
        integral_indicator_rpow_smul_neg_abs σ fun z ↦
          (Symbol.inclusion (m' := m') (by linarith) (b.toSymbol z)).quantizeSobolev
            ((b.hasCompactSpatialSupport_toSymbol _ K.isCompact fun x hx ξ ↦ hb x hx ξ _).inclusion
              (by linarith)) s,
        Complex.coe_smul]

include hΛ hσ in
/-- *The quantized integrand of a Balakrishnan integral is Bochner integrable.* Let {lean}`b` vanish
at the positions outside a compact set {lean}`K`, and let $`m - 2 \sigma + 2 < m' \le 0`. The
operators $`t^{-\sigma} \operatorname{Op}(b(-t)) : H^s \to H^{s - m'}` of
{name}`TauCeti.ParameterSymbol.quantizeSobolev_balakrishnanIntegral` are integrable over $`t > 0` in
operator norm. -/
theorem integrableOn_rpow_smul_quantizeSobolev_toSymbol (b : ParameterSymbol n Λ V W m)
    (hm' : m - 2 * σ + 2 < m') (hm'0 : m' ≤ 0) (K : TopologicalSpace.Compacts (CoordinateSpace n))
    (hb : ∀ x ∉ K, ∀ ξ z, b.coefficient ((x, ξ), z) = 0) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) •
      (Symbol.inclusion (m' := m') (by linarith) (b.toSymbol (-(t : ℂ)))).quantizeSobolev
        ((b.hasCompactSpatialSupport_toSymbol _ K.isCompact fun x hx ξ ↦ hb x hx ξ _).inclusion
          (by linarith)) s) (Ioi 0) := by
  have hσ' : -1 < -σ := by linarith
  have hm₂ : m + 2 * -σ + 2 < m' := by linarith
  have h := b.integrable_smul_quantizeSobolev_toSymbol continuous_neg_abs (neg_abs_mem hΛ)
    (aestronglyMeasurable_indicator_rpow σ) exists_one_add_abs_le_neg_abs
    (exists_norm_indicator_rpow_le σ) hσ' hm₂ hm'0 K hb s
  refine h.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht' : -((|t| : ℝ) : ℂ) = -(t : ℂ) := by rw [abs_of_pos (mem_Ioi.1 ht)]
  simp only [indicator_of_mem ht, ht', Complex.coe_smul]

end Quantization

/-! ### Homogeneous expansions -/

section Classical

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m σ μ R : ℝ}
  (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1)

/-- *Quasi-homogeneity becomes homogeneity.* If {lean}`b` is quasi-homogeneous of degree {lean}`μ`
above the radius {lean}`R` under $`(\xi, z) \mapsto (t \xi, t^2 z)`, its Balakrishnan integral is
homogeneous of degree $`\mu - 2 \sigma + 2` in the frequency above {lean}`R`. -/
theorem IsQuasiHomogeneousAbove.isHomogeneousAbove_balakrishnanIntegral
    (hm : m - 2 * σ + 2 < 0) {b : ParameterSymbol n Λ V W m}
    (hb : b.IsQuasiHomogeneousAbove μ R) :
    (b.balakrishnanIntegral hΛ hσ hm).IsHomogeneousAbove (μ - 2 * σ + 2) R := by
  refine Symbol.isHomogeneousAbove_iff.2 fun x ξ hξ t ht ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ht2 : 0 < t ^ 2 := by positivity
  rw [coefficient_balakrishnanIntegral, coefficient_balakrishnanIntegral,
    smul_comm (t ^ (μ - 2 * σ + 2))]
  congr 1
  -- Substitute `s = t² u` in `∫₀^∞ s ^ (-σ) b((x, t ξ), -s) ds`, then use
  -- `b((x, t ξ), -t² u) = t ^ μ b((x, ξ), -u)`.
  have hsub := integral_comp_mul_left_Ioi'
    (fun s : ℝ ↦ s ^ (-σ) • b.coefficient ((x, t • ξ), -(s : ℂ))) 0 ht2
  rw [mul_zero] at hsub
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi (g := fun u : ℝ ↦
      (t ^ ((2 : ℕ) * -σ) * t ^ μ) • u ^ (-σ) • b.coefficient ((x, ξ), -(u : ℂ)))
      fun u (hu : 0 < u) ↦ ?_, integral_smul, smul_smul]
  · congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    congr 1
    push_cast
    ring
  -- The dilated spectral parameter `-t² u` stays on the negative real axis.
  have hz : -(((t ^ 2 * u : ℝ)) : ℂ) = (t ^ 2 : ℝ) • -(u : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    ring
  have hu' : -(u : ℂ) ∈ Λ := by simpa using hΛ (-u) (by linarith)
  have htu : (t ^ 2 : ℝ) • -(u : ℂ) ∈ Λ := by
    rw [← hz, ← Complex.ofReal_neg]
    exact hΛ _ (by nlinarith)
  dsimp only
  rw [hz, isQuasiHomogeneousAbove_iff.1 hb x ξ hξ _ hu' t ht htu,
    Real.mul_rpow ht2.le hu.le, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, smul_smul,
    smul_smul]
  congr 1
  ring

variable (hm : m - 2 * σ + 2 < 0)

include hm in
/-- The orders $`m - j` of the terms of an expansion stay in the range of the Balakrishnan
integral. -/
private theorem sub_natCast_sub_two_mul_add_two_neg (j : ℕ) : m - j - 2 * σ + 2 < 0 := by
  have := Nat.cast_nonneg (α := ℝ) j
  linarith

/-- *The Balakrishnan integral preserves asymptotic expansions.* If $`b \sim \sum_j b_j` with $`b_j`
of order $`m - j`, the Balakrishnan integral of {lean}`b`, of order $`m - 2 \sigma + 2`, is the
asymptotic sum of the Balakrishnan integrals of the $`b_j`, of orders $`m - 2 \sigma + 2 - j`. -/
theorem IsAsymptoticSum.balakrishnanIntegral {b : ParameterSymbol n Λ V W m}
    {bs : ∀ j : ℕ, ParameterSymbol n Λ V W (m - j)}
    (hb : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) b) bs) :
    (Symbol.inclusion (by simp) (b.balakrishnanIntegral hΛ hσ hm) :
      Symbol n V W (m - 2 * σ + 2 - ((0 : ℕ) : ℝ))).IsAsymptoticSum
        fun j ↦ (Symbol.inclusion (le_of_eq (by ring))
          ((bs j).balakrishnanIntegral hΛ hσ (by linarith [Nat.cast_nonneg (α := ℝ) j])) :
            Symbol n V W (m - 2 * σ + 2 - j)) := by
  refine Symbol.isAsymptoticSum_iff.2 fun N ↦ ?_
  have hm' := sub_natCast_sub_two_mul_add_two_neg hm (σ := σ)
  obtain ⟨r, hr⟩ := isAsymptoticSum_iff.1 hb N
  -- Integrate the decomposition `b = r + ∑_{j < N} bⱼ` term by term.
  have hdecomp : b = inclusion (by simp) r +
      ∑ j ∈ Finset.range N, inclusion (by simp) (bs j) :=
    coefficient_injective (by
      simp only [coefficient_add, coefficient_sum, coefficient_inclusion, ← hr]
      abel)
  refine ⟨Symbol.inclusion (le_of_eq (by ring)) (r.balakrishnanIntegral hΛ hσ (hm' N)), ?_⟩
  rw [sub_eq_iff_eq_add, hdecomp]
  ext p
  simp only [balakrishnanIntegral_add, balakrishnanIntegral_sum, Symbol.coefficient_add,
    Symbol.coefficient_sum, Symbol.coefficient_inclusion, Pi.add_apply, Finset.sum_apply,
    coefficient_balakrishnanIntegral, coefficient_inclusion]

/-- *The Balakrishnan integral of a partial sum.* If $`b \sim \sum_j b_j` with $`b_j` of order
$`m - j`, then for every {lean}`N` the Balakrishnan integral of the partial sum $`\sum_{j < N} b_j`
is that of {lean}`b` up to a symbol $`d` of order $`m - N - 2 \sigma + 2`. For the terms of the
formal right inverse of an expansion, the partial sums are the truncated parametrices
({name}`TauCeti.ParameterSymbol.expansionRightParametrix`) from which resolvent parametrices are
built, while the integral of {lean}`b` is classical
({forward}`TauCeti.ParameterSymbol.classicalBalakrishnanIntegral`). -/
theorem IsAsymptoticSum.exists_balakrishnanIntegral_sum_eq_sub {b : ParameterSymbol n Λ V W m}
    {bs : ∀ j : ℕ, ParameterSymbol n Λ V W (m - j)}
    (hb : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) b) bs) (N : ℕ) :
    ∃ d : Symbol n V W (m - N - 2 * σ + 2),
      (∑ j ∈ Finset.range N,
          inclusion (sub_le_self m (Nat.cast_nonneg j)) (bs j)).balakrishnanIntegral hΛ hσ hm =
        b.balakrishnanIntegral hΛ hσ hm -
          Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) d := by
  obtain ⟨r, hr⟩ := isAsymptoticSum_iff.1 hb N
  refine ⟨r.balakrishnanIntegral hΛ hσ (sub_natCast_sub_two_mul_add_two_neg hm N), ?_⟩
  -- The partial sum is `b - r`, for the remainder `r` of order `m - N` of the asymptotic sum.
  have hbr : ∑ j ∈ Finset.range N, inclusion (sub_le_self m (Nat.cast_nonneg j)) (bs j) =
      b - inclusion (sub_le_self m (Nat.cast_nonneg N)) r :=
    coefficient_injective (by simp [coefficient_sum, ← hr])
  rw [hbr, balakrishnanIntegral_sub, balakrishnanIntegral_inclusion]

/-- *The Balakrishnan integral of a quasi-homogeneous expansion is classical.* Let {lean}`b` be a
parameter-dependent symbol of order {lean}`m` with an asymptotic expansion $`b \sim \sum_j b_j`
({name}`TauCeti.ParameterSymbol.IsAsymptoticSum`) into symbols $`b_j` of orders $`m - j`, each
quasi-homogeneous of degree $`m - j` above some radius, as are the terms of Seeley's resolvent
parametrix once they are cut off near $`(\xi, z) = (0, 0)`. Then the Balakrishnan integral of
{lean}`b`, of order $`m - 2 \sigma + 2`, is a classical symbol: it is the asymptotic sum
({name}`TauCeti.ClassicalSymbol.ofIsAsymptoticSum`) of the integrals of the $`b_j`, each classical
with a single homogeneous term ({name}`TauCeti.ClassicalSymbol.ofIsHomogeneousAbove`). Its
homogeneous term of degree $`m - 2 \sigma + 2 - j` is the Balakrishnan integral of $`b_j` at large
frequencies ({forward}`TauCeti.ParameterSymbol.coefficient_term_classicalBalakrishnanIntegral`); in
particular its principal symbol is the Balakrishnan integral of $`b_0` there
({forward}`TauCeti.ParameterSymbol.coefficient_principal_classicalBalakrishnanIntegral`). -/
def classicalBalakrishnanIntegral (b : ParameterSymbol n Λ V W m)
    (bs : ∀ j : ℕ, ParameterSymbol n Λ V W (m - j))
    (hbs : ∀ j, ∃ R, (bs j).IsQuasiHomogeneousAbove (m - j) R)
    (hb : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) b) bs) :
    ClassicalSymbol n V W (m - 2 * σ + 2) :=
  ClassicalSymbol.ofIsAsymptoticSum
    (fun j ↦ ClassicalSymbol.ofIsHomogeneousAbove (Symbol.inclusion (le_of_eq (by ring))
      ((bs j).balakrishnanIntegral hΛ hσ (sub_natCast_sub_two_mul_add_two_neg hm j)))
      ((hbs j).imp fun _ hR ↦
        ((hR.isHomogeneousAbove_balakrishnanIntegral hΛ hσ _).congr_degree (by ring)).inclusion _))
    (by simpa only [ClassicalSymbol.toSymbol_ofIsHomogeneousAbove] using
      hb.balakrishnanIntegral hΛ hσ hm)

variable (b : ParameterSymbol n Λ V W m) (bs : ∀ j : ℕ, ParameterSymbol n Λ V W (m - j))
  (hbs : ∀ j, ∃ R, (bs j).IsQuasiHomogeneousAbove (m - j) R)
  (hb : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) b) bs)

@[simp]
theorem toSymbol_classicalBalakrishnanIntegral :
    (classicalBalakrishnanIntegral hΛ hσ hm b bs hbs hb).toSymbol =
      b.balakrishnanIntegral hΛ hσ hm :=
  ClassicalSymbol.toSymbol_ofIsAsymptoticSum _ _

/-- The homogeneous term of degree $`m - 2 \sigma + 2 - j` of the Balakrishnan integral of an
expansion $`b \sim \sum_j b_j` is the Balakrishnan integral of $`b_j` at every nonzero frequency of
norm at least a radius above which $`b_j` is quasi-homogeneous. -/
theorem coefficient_term_classicalBalakrishnanIntegral (j : ℕ)
    (hR : (bs j).IsQuasiHomogeneousAbove (m - j) R) {x ξ : CoordinateSpace n} (hξ : R ≤ ‖ξ‖)
    (hξ0 : ξ ≠ 0) :
    ((classicalBalakrishnanIntegral hΛ hσ hm b bs hbs hb).term j).coefficient (x, ξ) =
      ((bs j).balakrishnanIntegral hΛ hσ
        (by linarith [Nat.cast_nonneg (α := ℝ) j])).coefficient (x, ξ) := by
  rw [classicalBalakrishnanIntegral,
    ClassicalSymbol.coefficient_term_ofIsAsymptoticSum_ofIsHomogeneousAbove _ _ j
      (((hR.isHomogeneousAbove_balakrishnanIntegral hΛ hσ _).congr_degree (by ring)).inclusion _)
      hξ hξ0,
    Symbol.coefficient_inclusion]

/-- The principal symbol of the Balakrishnan integral of an expansion $`b \sim \sum_j b_j` is the
Balakrishnan integral of the leading term $`b_0` at every nonzero frequency of norm at least a
radius above which $`b_0` is quasi-homogeneous. -/
theorem coefficient_principal_classicalBalakrishnanIntegral
    (hR : (bs 0).IsQuasiHomogeneousAbove (m - (0 : ℕ)) R) {x ξ : CoordinateSpace n}
    (hξ : R ≤ ‖ξ‖) (hξ0 : ξ ≠ 0) :
    (classicalBalakrishnanIntegral hΛ hσ hm b bs hbs hb).principal.coefficient (x, ξ) =
      ((bs 0).balakrishnanIntegral hΛ hσ (by simpa using hm)).coefficient (x, ξ) := by
  rw [ClassicalSymbol.coefficient_principal]
  exact coefficient_term_classicalBalakrishnanIntegral hΛ hσ hm b bs hbs hb 0 hR hξ hξ0

end Classical

/-! ### Scalar negative powers and classicality on Banach spaces -/

section Scalar

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] {m σ : ℝ}
  (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1)

/-- *The Balakrishnan integral of a scalar resolvent.* Let $`q > 0` and let {lean}`r` be a
parameter-dependent symbol, with values in the operators on a complex Banach space {lean}`V`, whose
value at $`(x, \xi)` is, at each point $`-t`, $`t > 0`, of the negative real axis, a left inverse of
$`(q + t) \cdot 1`. Then for $`0 < \sigma < 1` the Balakrishnan integral of {lean}`r` at $`(x, \xi)`
is $`q^{-\sigma} \cdot 1`:

$`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} (q + t)^{-1} \, dt = q^{-\sigma}`.

This is the scalar case of
{forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_eq_rpow`, which needs a Hilbert
space for the continuous functional calculus; here {lean}`V` is any complete space, such as
$`\mathbb{C}^{\iota}` with its sup norm, on which matrix-valued symbols act. -/
theorem coefficient_balakrishnanIntegral_eq_rpow_smul_one (hσ0 : 0 < σ) (hm : m - 2 * σ + 2 < 0)
    (r : ParameterSymbol n Λ V V m) {p : CoordinateSpace n × CoordinateSpace n} {q : ℝ}
    (hq : 0 < q) (hr : ∀ t : ℝ, 0 < t → r.coefficient (p, -(t : ℂ)) * ((q + t) • 1) = 1) :
    (r.balakrishnanIntegral hΛ hσ hm).coefficient p = q ^ (-σ) • (1 : V →L[ℂ] V) := by
  -- Along the axis, `r` is `(q + t)⁻¹ • 1`, so the integrand is a scalar multiple of `1`.
  have hint : ∀ t ∈ Ioi (0 : ℝ), t ^ (-σ) • r.coefficient (p, -(t : ℂ)) =
      (t ^ (-σ) / (t + q)) • (1 : V →L[ℂ] V) := fun t (ht : 0 < t) ↦ by
    have hqt : q + t ≠ 0 := by positivity
    have hinv : r.coefficient (p, -(t : ℂ)) = (q + t)⁻¹ • (1 : V →L[ℂ] V) := by
      calc r.coefficient (p, -(t : ℂ))
          = r.coefficient (p, -(t : ℂ)) * ((q + t) • 1) * ((q + t)⁻¹ • 1) := by
            rw [mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ hqt, one_mul, one_smul, mul_one]
        _ = (q + t)⁻¹ • 1 := by rw [hr t ht, one_mul]
    rw [hinv, smul_smul, div_eq_mul_inv, add_comm t q]
  have hsin : Real.sin (Real.pi * σ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  rw [coefficient_balakrishnanIntegral, setIntegral_congr_fun measurableSet_Ioi hint,
    integral_smul_const, integral_rpow_neg_div_add σ q hσ0 hσ hq, smul_smul]
  congr 1
  field_simp

/-- *The Balakrishnan integral of the inverse of a scalar symbol.* Let {lean}`a` be a symbol of
order {lean}`m` elliptic with parameter whose value at {lean}`p` along the negative real axis is the
scalar $`a(p, -t) = (q + t) \cdot 1`, $`t > 0`, for a real $`q > 0`. Then for $`0 < \sigma < 1` the
Balakrishnan integral of the inverse symbol $`a^{-1}` at {lean}`p` is $`q^{-\sigma} \cdot 1`. On a
Hilbert space this is the case $`A = q \cdot 1` of
{forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse`. -/
theorem coefficient_balakrishnanIntegral_inverse_of_smul_one (hσ0 : 0 < σ)
    (hm : -m - 2 * σ + 2 < 0) {a : ParameterSymbol n Λ V V m} (ha : a.IsElliptic)
    {p : CoordinateSpace n × CoordinateSpace n} {q : ℝ} (hq : 0 < q)
    (hpq : ∀ t : ℝ, 0 < t → a.coefficient (p, -(t : ℂ)) = (q + t) • (1 : V →L[ℂ] V)) :
    ((a.inverse ha).balakrishnanIntegral hΛ hσ hm).coefficient p =
      q ^ (-σ) • (1 : V →L[ℂ] V) := by
  refine coefficient_balakrishnanIntegral_eq_rpow_smul_one hΛ hσ hσ0 hm _ hq fun t ht ↦ ?_
  have hmem : -(t : ℂ) ∈ Λ := by simpa using hΛ (-t) (by linarith)
  rw [← hpq t ht]
  exact coefficient_inverse_comp_coefficient ha p.1 p.2 hmem

/-- *Seeley's symbol of a negative power is classical.* Let $`a \sim \sum_j a_j` be an expansion
into parameter-dependent symbols $`a_j` of orders $`m - j`, each quasi-homogeneous of degree
$`m - j` above the radius {lean}`R`, whose leading term is elliptic with parameter: for an elliptic
differential operator $`P` of order $`m = 2`, the symbol of $`P - \lambda` split into its
homogeneous parts, the leading part modified near $`(\xi, \lambda) = (0, 0)` so that it is
invertible there. The terms of its formal right inverse
({name}`TauCeti.ParameterSymbol.expansionRightInverseTerms`) are then the terms of Seeley's
resolvent parametrix, quasi-homogeneous at large frequencies
({name}`TauCeti.ParameterSymbol.isQuasiHomogeneousAbove_expansionRightInverseTerms`). They have an
asymptotic sum $`b` of order $`-m`, and for $`\sigma < 1` with $`-m - 2 \sigma + 2 < 0` the
Balakrishnan integral of $`b` is a classical symbol $`c` of order $`-m - 2 \sigma + 2`
({name}`TauCeti.ParameterSymbol.classicalBalakrishnanIntegral`). At every nonzero frequency $`\xi`
with $`R < \|\xi\|`, the principal symbol of $`c` is the Balakrishnan integral of the inverse
$`a_0^{-1}` of the leading term. Where $`a_0((x, \xi), -t) = A + t` along the negative real axis,
for a strictly positive operator $`A` on a Hilbert space and $`0 < \sigma`, this is $`A^{-\sigma}`
({forward}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse`), and where
$`a_0((x, \xi), -t) = (q + t) \cdot 1` for a real $`q > 0`, it is $`q^{-\sigma} \cdot 1` on any
Banach space ({name}`TauCeti.ParameterSymbol.coefficient_balakrishnanIntegral_inverse_of_smul_one`).
-/
theorem exists_classicalSymbol_balakrishnanIntegral_expansionRightInverseTerms
    (hm : -m - 2 * σ + 2 < 0) (a : (j : ℕ) → ParameterSymbol n Λ V V (m - j))
    (ha : (a 0).IsElliptic) {R : ℝ} (hhom : ∀ j, (a j).IsQuasiHomogeneousAbove (m - j) R) :
    ∃ (b : ParameterSymbol n Λ V V (-m)) (c : ClassicalSymbol n V V (-m - 2 * σ + 2)),
      IsAsymptoticSum (m := fun j : ℕ ↦ -m - j) (inclusion (by simp) b)
        (expansionRightInverseTerms a ha) ∧
      c.toSymbol = b.balakrishnanIntegral hΛ hσ hm ∧
      ∀ x ξ, R < ‖ξ‖ → ξ ≠ 0 → c.principal.coefficient (x, ξ) =
        (((a 0).inverse ha).balakrishnanIntegral hΛ hσ (by simpa using hm)).coefficient (x, ξ) := by
  have hbs : ∀ j, ∃ R', (expansionRightInverseTerms a ha j).IsQuasiHomogeneousAbove (-m - j) R' :=
    fun j ↦ ⟨R + 1, isQuasiHomogeneousAbove_expansionRightInverseTerms a ha hhom (by linarith) j⟩
  obtain ⟨b, hb⟩ := exists_asymptoticSum_sub_natCast (expansionRightInverseTerms a ha)
  refine ⟨b, classicalBalakrishnanIntegral hΛ hσ hm b _ hbs hb, hb,
    toSymbol_classicalBalakrishnanIntegral .., fun x ξ hξ hξ0 ↦ ?_⟩
  -- The principal symbol is the integral of the leading term `a₀⁻¹` of the formal right inverse.
  rw [coefficient_principal_classicalBalakrishnanIntegral hΛ hσ hm b _ hbs hb
    (isQuasiHomogeneousAbove_expansionRightInverseTerms a ha hhom hξ 0) le_rfl hξ0]
  simp [coefficient_expansionRightInverseTerms_zero, coefficient_inverse]

end Scalar

/-! ### Negative powers -/

section Power

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V] {m σ : ℝ}
  (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1)

/-- *The Balakrishnan integral of a resolvent is a negative power.* Let {lean}`A` be a strictly
positive operator on a complex Hilbert space {lean}`V`, and let {lean}`r` be a parameter-dependent
symbol whose value at $`(x, \xi)` is, at each point $`-t`, $`t > 0`, of the negative real axis, a
left inverse of $`A + t`. Then for $`0 < \sigma < 1` the Balakrishnan integral of {lean}`r` at
$`(x, \xi)` is the power $`A^{-\sigma}` of the continuous functional calculus:

$`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} (A + t)^{-1} \, dt = A^{-\sigma}`. -/
theorem coefficient_balakrishnanIntegral_eq_rpow (hσ0 : 0 < σ) (hm : m - 2 * σ + 2 < 0)
    (r : ParameterSymbol n Λ V V m) {p : CoordinateSpace n × CoordinateSpace n}
    {A : V →L[ℂ] V} (hA : IsStrictlyPositive A)
    (hr : ∀ t : ℝ, 0 < t → r.coefficient (p, -(t : ℂ)) * (A + t • 1) = 1) :
    (r.balakrishnanIntegral hΛ hσ hm).coefficient p = A ^ (-σ) := by
  rw [coefficient_balakrishnanIntegral, CFC.rpow_neg_eq_integral_ringInverse_add hA hσ0 hσ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  -- Along the axis, `r` is a left inverse of the unit `A + t`, so it is `(A + t)⁻¹`.
  have hunit : IsUnit (A + t • (1 : V →L[ℂ] V)) :=
    (hA.add_nonneg (smul_nonneg ht.le zero_le_one)).isUnit
  rw [hunit.mul_left_inj.1 ((hr t ht).trans (Ring.inverse_mul_cancel _ hunit).symm)]

/-- *The principal symbol of a negative power.* Let $`b \sim \sum_j b_j` be an expansion into
symbols quasi-homogeneous above some radius, as in
{name}`TauCeti.ParameterSymbol.classicalBalakrishnanIntegral`, with $`b_0` quasi-homogeneous above
the radius {lean}`R`, and let $`0 < \sigma < 1`. At a nonzero frequency {lean}`ξ` with
$`\|\xi\| \ge R` where the leading term $`b_0` is, along the negative real axis, a left inverse of
$`A + t` for a strictly positive operator {lean}`A`, the principal symbol of the Balakrishnan
integral of {lean}`b` is $`A^{-\sigma}`. For the resolvent parametrix of an elliptic operator of
order $`2` with principal symbol {lean}`A` at $`(x, \xi)`, this is the principal symbol
$`\sigma(A)^{-\sigma}` of the power. -/
theorem coefficient_principal_classicalBalakrishnanIntegral_eq_rpow (hσ0 : 0 < σ)
    (hm : m - 2 * σ + 2 < 0) (b : ParameterSymbol n Λ V V m)
    (bs : ∀ j : ℕ, ParameterSymbol n Λ V V (m - j))
    (hbs : ∀ j, ∃ R, (bs j).IsQuasiHomogeneousAbove (m - j) R)
    (hb : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) b) bs) {R : ℝ}
    (hR : (bs 0).IsQuasiHomogeneousAbove (m - (0 : ℕ)) R) {x ξ : CoordinateSpace n}
    (hξ : R ≤ ‖ξ‖) (hξ0 : ξ ≠ 0) {A : V →L[ℂ] V} (hA : IsStrictlyPositive A)
    (hr : ∀ t : ℝ, 0 < t → (bs 0).coefficient ((x, ξ), -(t : ℂ)) * (A + t • 1) = 1) :
    (classicalBalakrishnanIntegral hΛ hσ hm b bs hbs hb).principal.coefficient (x, ξ) =
      A ^ (-σ) := by
  rw [coefficient_principal_classicalBalakrishnanIntegral hΛ hσ hm b bs hbs hb hR hξ hξ0]
  exact coefficient_balakrishnanIntegral_eq_rpow hΛ hσ hσ0 _ (bs 0) hA hr

/-- *The Balakrishnan integral of the inverse of a parameter-elliptic symbol.* Let {lean}`a` be a
symbol of order {lean}`m` elliptic with parameter whose value at $`(x, \xi)` along the negative real
axis is $`a((x, \xi), -t) = A + t`, $`t > 0`, for a strictly positive operator {lean}`A`, as for the
symbol of $`P - \lambda` with $`P` an elliptic operator whose full symbol at $`(x, \xi)` is
{lean}`A`. Then for $`0 < \sigma < 1` the Balakrishnan integral of the inverse symbol $`a^{-1}` at
$`(x, \xi)` is $`A^{-\sigma}`. -/
theorem coefficient_balakrishnanIntegral_inverse (hσ0 : 0 < σ) (hm : -m - 2 * σ + 2 < 0)
    {a : ParameterSymbol n Λ V V m} (ha : a.IsElliptic)
    {p : CoordinateSpace n × CoordinateSpace n} {A : V →L[ℂ] V} (hA : IsStrictlyPositive A)
    (hpA : ∀ t : ℝ, 0 < t → a.coefficient (p, -(t : ℂ)) = A + t • 1) :
    ((a.inverse ha).balakrishnanIntegral hΛ hσ hm).coefficient p = A ^ (-σ) := by
  refine coefficient_balakrishnanIntegral_eq_rpow hΛ hσ hσ0 hm _ hA fun t ht ↦ ?_
  have hmem : -(t : ℂ) ∈ Λ := by simpa using hΛ (-t) (by linarith)
  rw [← hpA t ht]
  exact coefficient_inverse_comp_coefficient ha p.1 p.2 hmem

/-- *The principal part of Seeley's symbol of a negative power.* Let {lean}`a` be a symbol of order
{lean}`m` elliptic with parameter, and $`N : \mathbb{N}`. The Balakrishnan integral of its truncated
right parametrix $`B_{n+1}` ({name}`TauCeti.ParameterSymbol.rightParametrix`) satisfies: there is
one symbol $`d` of order $`-m - 2 \sigma + 1` such that at every $`(x, \xi)` where
$`a((x, \xi), -t) = A + t` along the negative real axis, for a strictly positive operator $`A`, the
integral of $`B_{n+1}` at $`(x, \xi)` is $`A^{-\sigma} + d(x, \xi)`. For $`m = 2` it is pointwise
the power $`A^{-\sigma}`, of order $`-2 \sigma`, up to the value of a symbol of order
$`-2 \sigma - 1`. -/
theorem exists_coefficient_balakrishnanIntegral_rightParametrix_eq_rpow_add (hσ0 : 0 < σ)
    (hm : -m - 2 * σ + 2 < 0) {a : ParameterSymbol n Λ V V m} (ha : a.IsElliptic) (N : ℕ) :
    ∃ d : Symbol n V V (-m - 1 - 2 * σ + 2), ∀ (p : CoordinateSpace n × CoordinateSpace n)
      (A : V →L[ℂ] V), IsStrictlyPositive A →
        (∀ t : ℝ, 0 < t → a.coefficient (p, -(t : ℂ)) = A + t • 1) →
        ((a.rightParametrix ha (N + 1)).balakrishnanIntegral hΛ hσ hm).coefficient p =
          A ^ (-σ) + d.coefficient p := by
  obtain ⟨d, hd⟩ := exists_coefficient_rightParametrix_eq_inverse_add ha N
  have hm' : -m - 1 - 2 * σ + 2 < 0 := by linarith
  have hsum : a.rightParametrix ha (N + 1) =
      a.inverse ha + inclusion (by linarith : -m - 1 ≤ -m) d :=
    coefficient_injective (by rw [hd, coefficient_add, coefficient_inclusion])
  refine ⟨d.balakrishnanIntegral hΛ hσ hm', fun p A hA hpA ↦ ?_⟩
  rw [hsum, balakrishnanIntegral_add, balakrishnanIntegral_inclusion, Symbol.coefficient_add,
    Pi.add_apply, coefficient_balakrishnanIntegral_inverse hΛ hσ hσ0 hm ha hA hpA,
    Symbol.coefficient_inclusion]

end Power

/-! ### The shifted Laplacian -/

section ShiftedLaplacian

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {σ : ℝ}

/-- *The Balakrishnan integral of the resolvent of the shifted Laplacian.* For $`s > 0` and
$`0 < \sigma < 1` (the hypothesis $`-2 - 2 \sigma + 2 < 0` is $`0 < \sigma`), the Balakrishnan
integral of the resolvent symbol $`((s + \|\xi\|^2) - z)^{-1}` of $`s - \Delta` is the Fourier
multiplier $`(s + \|\xi\|^2)^{-\sigma}`, the symbol of $`(s - \Delta)^{-\sigma}`. -/
theorem coefficient_balakrishnanIntegral_inverse_shiftedLaplacian {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {s : ℝ} (hs : 0 < s)
    (h : (shiftedLaplacian V s : ParameterSymbol n Λ V V 2).IsElliptic)
    (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : -2 - 2 * σ + 2 < 0)
    (x ξ : CoordinateSpace n) :
    (((shiftedLaplacian V s).inverse h).balakrishnanIntegral hΛ hσ hm).coefficient (x, ξ) =
      ((s + ‖ξ‖ ^ 2) ^ (-σ) : ℝ) • (1 : V →L[ℂ] V) := by
  refine coefficient_balakrishnanIntegral_inverse_of_smul_one hΛ hσ (by linarith) hm h
    (by positivity) fun t ht ↦ ?_
  have hmem : -(t : ℂ) ∈ Λ := by simpa using hΛ (-t) (by linarith)
  rw [coefficient_shiftedLaplacian s x ξ hmem, ← ContinuousLinearMap.one_def, ← Complex.coe_smul]
  congr 1
  push_cast
  ring

end ShiftedLaplacian

end ParameterSymbol

end TauCeti
