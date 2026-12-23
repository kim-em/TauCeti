/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subgradient.Image
public import TauCeti.Analysis.Convex.Differentiability
public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.SubSumBound
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.InnerProductSpace.LinearApproximation
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import scripts.DocRoles

set_option doc.verso true

/-!
# Alexandrov's theorem: convex functions are twice differentiable almost everywhere

Let $`E` be a finite-dimensional real inner product space with an additive Haar measure $`\mu`, and
let $`f : E \to \operatorname{EReal}` be convex (convex real epigraph, never {lean}`(⊥ : EReal)`),
with real representative $`F(x) = \operatorname{toReal}(f(x))`. *Alexandrov's theorem* says that at
$`\mu`-almost every point $`x` of the effective domain, $`F` has a second-order Taylor expansion

  $`F(x') = F(x) + \langle \nabla F(x), x' - x\rangle + \langle A(x' - x), x' - x\rangle / 2 + o(\|x' - x\|^2)`

with a positive (symmetric, positive semidefinite) operator $`A`, the Alexandrov Hessian of $`F` at
$`x`; it is the only symmetric operator giving such an expansion. The stronger statement proved here
is that the subdifferential $`\partial f` itself is differentiable at $`x` with derivative $`A`:
every subgradient $`y'` of $`f` at a point $`x'` near $`x` satisfies
$`y' = \nabla F x + A (x' - x) + o(\|x' - x\|)`. Such expansions are stated as
{name}`Asymptotics.IsLittleO` along the filter {name}`TauCeti.subdifferentialNhds` applied to
{name}`innerₗ` $`E`, $`f` and $`x` of pairs $`(x', y')` with $`y' \in \partial f(x')` and $`x'` near
$`x`.

The proof goes through the resolvent of the subdifferential. If $`y_1 \in \partial f(x_1)` and
$`y_2 \in \partial f(x_2)`, then $`\|x_1 - x_2\| \le \|(x_1 + y_1) - (x_2 + y_2)\|`, by monotonicity
of $`\partial f`; so $`x + y \mapsto x` is a well-defined $`1`-Lipschitz map $`J` on the set of
points $`x + y` with $`y \in \partial f(x)`, the resolvent $`(I + \partial f)^{-1}`. Extend it to a
Lipschitz map on $`E`. By Rademacher's theorem it is differentiable off a null set, and Lipschitz
maps send null sets to null sets; by Sard's lemma it sends the points where its derivative is
singular to a null set. At almost every $`x` the real representative is differentiable and $`x`
avoids both of these null images; since $`J(x + \nabla F(x)) = x`, the map $`J` is then
differentiable at $`z = x + \nabla F x` with invertible derivative $`L`. Inverting the expansion of
$`J` at $`z` gives the expansion of $`\partial f` at $`x`, with $`A = L^{-1} - I`.

The second-order expansion of $`F` follows from that of $`\partial f` with no convexity: on the
segment from $`x` to $`x'`, split into $`n` steps, the increments of $`F` are squeezed between the
subgradient inequalities at the ends of each step, and summing them gives the expansion up to an
error of order $`(\|A\| / n + \varepsilon) \cdot \|x' - x\|^2`. Comparing that expansion with the
subgradient inequality at nearby points shows that $`A` is symmetric and positive semidefinite. Both
expansions determine $`A`: two derivatives of the subdifferential differ by a map that is
$`o(\|x' - x\|)`, and two symmetric second-order terms differ by a quadratic form that is
$`o(\|x' - x\|^2)`, hence zero.

## Main statements

* {forward}`TauCeti.mul_norm_sub_le_norm_smul_add_smul_sub_of_mem_subdifferential` — the
  interpolation $`x \mapsto (1 - t) \cdot x + t \cdot y`, $`y \in \partial f(x)`, expands distances
  by at least the factor $`1 - t`;
* {forward}`TauCeti.norm_sub_le_norm_add_sub_add_of_mem_subdifferential` — the resolvent of the
  subdifferential is nonexpansive;
* {forward}`TauCeti.isLittleO_of_isLittleO_subdifferentialNhds` — a first-order expansion of the
  subdifferential at $`x` gives a second-order Taylor expansion of $`F` at $`x`;
* {forward}`TauCeti.hasGradientAt_toReal_of_isLittleO_subdifferentialNhds` — the centre $`y` of a
  first-order expansion of the subdifferential at $`x` is the gradient of $`F` at $`x`;
* {forward}`TauCeti.subdifferential_eq_singleton_gradient_of_isLittleO_subdifferentialNhds` — the
  subdifferential at such a point $`x` is the single gradient $`\nabla F x`;
* {forward}`TauCeti.hasFDerivWithinAt_gradient_toReal_of_isLittleO_subdifferentialNhds` — the
  derivative of the subdifferential at $`x` is the derivative of $`\nabla F` at $`x` within any set
  of points where $`\nabla F` is a subgradient;
* {forward}`TauCeti.isPositive_of_isLittleO_subdifferentialNhds` — the derivative of the
  subdifferential is a positive operator;
* {forward}`TauCeti.eq_of_isLittleO_subdifferentialNhds` — the derivative of the subdifferential
  is unique;
* {forward}`TauCeti.apply_sub_eq_zero_of_isLittleO_subdifferentialNhds` — the derivative of the
  subdifferential vanishes along a segment on which a subgradient is shared;
* {forward}`TauCeti.ae_existsUnique_isPositive_isLittleO_subdifferentialNhds` — *Alexandrov's
  theorem* for the subdifferential: it is differentiable, with a unique and positive derivative,
  almost everywhere on the effective domain;
* {forward}`TauCeti.ae_existsUnique_isPositive_isLittleO` — *Alexandrov's theorem*: $`F` has a
  second-order Taylor expansion with a unique positive Hessian almost everywhere on the effective
  domain;
* {forward}`ConvexOn.ae_existsUnique_isPositive_isLittleO` — the same for a real convex function on
  a set.

## References

* A. D. Alexandrov, *Almost everywhere existence of the second differential of a convex function
  and some properties of convex surfaces connected with it*, Leningrad State Univ. Annals
  \[Uchenye Zapiski\] Math. Ser. 6 (1939), 3–35.
* F. Mignot, _Contrôle dans les inéquations variationelles elliptiques_, J. Functional Analysis 22
  (1976), 130–185, for the route through the resolvent of a monotone operator.
* G. Alberti and L. Ambrosio, _A geometrical approach to monotone functions in $`\mathbb{R}^n`_,
  Math. Z. 230 (1999), 259–316, Theorem 7.10.
* R. T. Rockafellar and R. J.-B. Wets, _Variational Analysis_, Grundlehren 317, Springer 1998,
  Theorem 13.51.
-/

public section

namespace TauCeti

open Filter Set Metric Asymptotics MeasureTheory MeasureTheory.Measure Function
open scoped Topology InnerProductSpace

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → EReal}

/-- *The interpolation towards the subdifferential is expanding.* If $`y_1 \in \partial f(x_1)`,
$`y_2 \in \partial f(x_2)` and $`0 \le t`, then
$`(1 - t) \cdot \|x_1 - x_2\| \le \|((1 - t) \cdot x_1 + t \cdot y_1) - ((1 - t) \cdot x_2 + t \cdot y_2)\|`.
In particular, for $`t < 1` the interpolating map $`x \mapsto (1 - t) \cdot x + t \cdot y`,
$`y \in \partial f(x)`, is injective. -/
theorem mul_norm_sub_le_norm_smul_add_smul_sub_of_mem_subdifferential {x₁ x₂ y₁ y₂ : E} {t : ℝ}
    (ht : 0 ≤ t) (h₁ : y₁ ∈ subdifferential (innerₗ E) f x₁)
    (h₂ : y₂ ∈ subdifferential (innerₗ E) f x₂) :
    (1 - t) * ‖x₁ - x₂‖ ≤ ‖(1 - t) • x₁ + t • y₁ - ((1 - t) • x₂ + t • y₂)‖ := by
  have hmono := apply_le_apply_of_mem_subdifferential (innerₗ E) h₁ h₂
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hpos : 0 ≤ ⟪x₁ - x₂, y₁ - y₂⟫_ℝ := by
    rw [← neg_sub x₂ x₁, inner_neg_left, inner_sub_right]
    linarith
  have hinner : ⟪(1 - t) • x₁ + t • y₁ - ((1 - t) • x₂ + t • y₂), x₁ - x₂⟫_ℝ =
      (1 - t) * ‖x₁ - x₂‖ ^ 2 + t * ⟪x₁ - x₂, y₁ - y₂⟫_ℝ := by
    rw [show (1 - t) • x₁ + t • y₁ - ((1 - t) • x₂ + t • y₂) =
        (1 - t) • (x₁ - x₂) + t • (y₁ - y₂) by simp only [smul_sub]; abel,
      inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm (y₁ - y₂)]
    simp
  rcases (norm_nonneg (x₁ - x₂)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  refine le_of_mul_le_mul_right ?_ h0
  calc (1 - t) * ‖x₁ - x₂‖ * ‖x₁ - x₂‖ ≤ (1 - t) * ‖x₁ - x₂‖ ^ 2 + t * ⟪x₁ - x₂, y₁ - y₂⟫_ℝ := by
        nlinarith [mul_nonneg ht hpos]
    _ ≤ _ := by rw [← hinner]; exact real_inner_le_norm _ _

/-- *The resolvent of the subdifferential is nonexpansive.* If $`y_1 \in \partial f(x_1)` and
$`y_2 \in \partial f(x_2)`, then $`\|x_1 - x_2\| \le \|(x_1 + y_1) - (x_2 + y_2)\|`. Thus
$`x + y \mapsto x`, for $`y \in \partial f(x)`, is a well-defined $`1`-Lipschitz map, the resolvent
$`(I + \partial f)^{-1}`. -/
theorem norm_sub_le_norm_add_sub_add_of_mem_subdifferential {x₁ x₂ y₁ y₂ : E}
    (h₁ : y₁ ∈ subdifferential (innerₗ E) f x₁) (h₂ : y₂ ∈ subdifferential (innerₗ E) f x₂) :
    ‖x₁ - x₂‖ ≤ ‖x₁ + y₁ - (x₂ + y₂)‖ := by
  have h := mul_norm_sub_le_norm_smul_add_smul_sub_of_mem_subdifferential (t := 1 / 2)
    (by norm_num) h₁ h₂
  rw [show (1 - 1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • y₁ - ((1 - 1 / 2 : ℝ) • x₂ + (1 / 2 : ℝ) • y₂) =
      (1 / 2 : ℝ) • (x₁ + y₁ - (x₂ + y₂)) by module, norm_smul] at h
  norm_num at h
  linarith

/-- The increment of {lean}`EReal.toReal ∘ f` between two points {lean}`p₀`,
$`p_1 = p_0 + a \cdot h` with subgradients {lean}`y₀`, {lean}`y₁` is within
$`M \cdot a^2 / 2 + B \cdot a` of {lean}`a * ⟪h, y⟫_ℝ + (s₀ + a / 2) * a * X`, provided the
subgradients follow the expansion $`\langle h, y\rangle + s X` up to {lean}`B`, with $`s = s_0` and
$`s = s_0 + a` respectively, and $`|X| \le M`. -/
private theorem abs_toReal_sub_toReal_sub_le_of_mem_subdifferential {p₀ p₁ y₀ y₁ y h : E}
    {a s₀ B M X : ℝ} (ha : 0 ≤ a) (hp : p₁ - p₀ = a • h)
    (h₀ : y₀ ∈ subdifferential (innerₗ E) f p₀) (h₁ : y₁ ∈ subdifferential (innerₗ E) f p₁)
    (e₀ : |⟪h, y₀⟫_ℝ - ⟪h, y⟫_ℝ - s₀ * X| ≤ B)
    (e₁ : |⟪h, y₁⟫_ℝ - ⟪h, y⟫_ℝ - (s₀ + a) * X| ≤ B) (hX : |X| ≤ M) :
    |(f p₁).toReal - (f p₀).toReal - (a * ⟪h, y⟫_ℝ + (s₀ + a / 2) * a * X)| ≤
      M * a ^ 2 / 2 + B * a := by
  have hlow := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) h₀
    (ne_top_of_mem_subdifferential _ h₁)
  have hup := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) h₁
    (ne_top_of_mem_subdifferential _ h₀)
  rw [innerₗ_apply_apply, hp, real_inner_smul_left] at hlow
  rw [innerₗ_apply_apply, ← neg_sub, hp, inner_neg_left, real_inner_smul_left] at hup
  have l₀ := mul_le_mul_of_nonneg_left (abs_le.1 e₀).1 ha
  have u₁ := mul_le_mul_of_nonneg_left (abs_le.1 e₁).2 ha
  have a₂ := mul_le_mul_of_nonneg_left (abs_le.1 hX).2 (sq_nonneg a)
  rw [abs_le]
  constructor <;> nlinarith

/-- *A first-order expansion of the subdifferential gives a second-order expansion of the function.*
Suppose {lean}`f : E → EReal` has subgradients at every point near {lean}`x`, and that these follow
the expansion $`y' = y + A (x' - x) + o(\|x' - x\|)` uniformly over the subdifferential at $`x'`.
Then the real representative of {lean}`f` has the second-order Taylor expansion
$`F(x') = F(x) + \langle y, x' - x\rangle + \langle A(x' - x), x' - x\rangle / 2 + o(\|x' - x\|^2)`.
No convexity is needed. -/
theorem isLittleO_of_isLittleO_subdifferentialNhds {x y : E} {A : E →L[ℝ] E}
    (hne : ∀ᶠ x' in 𝓝 x, (subdifferential (innerₗ E) f x').Nonempty)
    (hexp : (fun p : E × E => p.2 - y - A (p.1 - x)) =o[subdifferentialNhds (innerₗ E) f x]
      fun p => p.1 - x) :
    (fun x' => (f x').toReal - (f x).toReal - ⟪y, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] fun x' => ‖x' - x‖ ^ 2 := by
  -- Split the segment from `x` to `x' = x + h` into `n` steps of length `a = 1 / n`. Across
  -- each step the increment of `F = toReal ∘ f` lies between the subgradient inequalities at its
  -- two ends, and the subgradients there follow the linear expansion up to `(c / 2) * ‖h‖`.
  -- Summing, the increments of the expansion add up to `⟪y, h⟫ + ⟪A h, h⟫ / 2`, with an error
  -- of at most `(‖A‖ / (2 * n) + c / 2) * ‖h‖ ^ 2`.
  refine IsLittleO.of_bound fun c hc => ?_
  set F : E → ℝ := fun x' => (f x').toReal
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hne.and
    (isLittleO_subdifferentialNhds_iff.1 hexp (c / 2) (by positivity)))
  have : (𝓟 (ball x r)).NeBot := principal_neBot_iff.2 ⟨x, mem_ball_self hr⟩
  obtain ⟨Y, hY⟩ := (eventually_principal.2 fun z (hz : z ∈ ball x r) => (hball hz).1).choice
  replace hY := eventually_principal.1 hY
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr, fun x' hx' => ?_⟩
  set h := x' - x
  set X := ⟪h, A h⟫_ℝ
  obtain ⟨n, hn₀, hAa⟩ := exists_pos_nat_mul_inv_lt ‖A‖ hc
  set a : ℝ := (n : ℝ)⁻¹
  have hn : (0 : ℝ) < n := by exact_mod_cast hn₀
  have ha : 0 < a := inv_pos.2 hn
  have hna : (n : ℝ) * a = 1 := mul_inv_cancel₀ hn.ne'
  set p : ℕ → E := fun k => x + ((k : ℝ) * a) • h
  have hpx : ∀ k ≤ n, ‖p k - x‖ ≤ ‖h‖ := fun k hk => by
    simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [← hna]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha.le
  have hp : ∀ k ≤ n, dist (p k) x < r := fun k hk =>
    (dist_eq_norm _ _).trans_lt ((hpx k hk).trans_lt (by rwa [← dist_eq_norm]))
  have hX : |X| ≤ ‖A‖ * ‖h‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [A.le_opNorm h, norm_nonneg h]
  -- Along the segment, `⟪h, Y (p k)⟫` follows the expansion up to `(c / 2) * ‖h‖ ^ 2`.
  have hY' : ∀ k ≤ n, |⟪h, Y (p k)⟫_ℝ - ⟪h, y⟫_ℝ - k * a * X| ≤ c / 2 * ‖h‖ ^ 2 :=
    fun k hk => abs_inner_sub_inner_sub_mul_le (A := A.toLinearMap) (by positivity)
      (by simp only [p, add_sub_cancel_left]) (hpx k hk) ((hball (hp k hk)).2 _ (hY _ (hp k hk)))
  have hstep : ∀ k < n, |F (p (k + 1)) - F (p k) - (a * ⟪h, y⟫_ℝ + (k * a + a / 2) * a * X)| ≤
      ‖A‖ * ‖h‖ ^ 2 * a ^ 2 / 2 + c / 2 * ‖h‖ ^ 2 * a := fun k hk => by
    have e₁ := hY' (k + 1) hk
    rw [Nat.cast_succ, add_mul, one_mul] at e₁
    refine abs_toReal_sub_toReal_sub_le_of_mem_subdifferential ha.le ?_ (hY _ (hp k hk.le))
      (hY _ (hp (k + 1) hk)) (hY' k hk.le) e₁ hX
    simp only [p, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    push_cast
    ring
  have hbound := TauCeti.abs_sub_sub_sum_range_le_of_forall_lt (G := fun k => F (p k)) hstep
  rw [Finset.sum_range_add_mul_add_div_two, nsmul_eq_mul] at hbound
  simp only [hna, one_pow, one_mul] at hbound
  have hpn : F (p n) - F (p 0) = F x' - F x := by
    simp only [p, Nat.cast_zero, zero_mul, zero_smul, add_zero, hna, one_smul, h, add_sub_cancel]
  have : (n : ℝ) * (‖A‖ * ‖h‖ ^ 2 * a ^ 2 / 2 + c / 2 * ‖h‖ ^ 2 * a) =
      ‖A‖ * a * ‖h‖ ^ 2 / 2 + c / 2 * ‖h‖ ^ 2 := by
    linear_combination (‖A‖ * ‖h‖ ^ 2 * a / 2 + c / 2 * ‖h‖ ^ 2) * hna
  rw [this, hpn, ← sub_sub] at hbound
  have : ‖A‖ * a * ‖h‖ ^ 2 ≤ c * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hAa.le (sq_nonneg _)
  rw [Real.norm_eq_abs, norm_pow, norm_norm, real_inner_comm h (A h), real_inner_comm h y]
  linarith

/-- *A first-order expansion of the subdifferential gives the gradient.* Suppose
{lean}`f : E → EReal` has subgradients at every point near {lean}`x`, and that these follow the
expansion $`y' = y + A (x' - x) + o(\|x' - x\|)` uniformly over the subdifferential at $`x'`. Then
the real representative of {lean}`f` has gradient {lean}`y` at {lean}`x`. No convexity is needed. -/
theorem hasGradientAt_toReal_of_isLittleO_subdifferentialNhds [CompleteSpace E]
    {x y : E} {A : E →L[ℝ] E}
    (hne : ∀ᶠ x' in 𝓝 x, (subdifferential (innerₗ E) f x').Nonempty)
    (hexp : (fun p : E × E => p.2 - y - A (p.1 - x)) =o[subdifferentialNhds (innerₗ E) f x]
      fun p => p.1 - x) :
    HasGradientAt (fun x' => (f x').toReal) y x := by
  have hT := isLittleO_of_isLittleO_subdifferentialNhds hne hexp
  -- Both `‖x' - x‖ ^ 2` and the quadratic term of the second-order expansion are `o(x' - x)`.
  have hsq : (fun x' => ‖x' - x‖ ^ 2) =o[𝓝 x] fun x' => x' - x :=
    (isLittleO_norm_pow_id (E' := E) one_lt_two).comp_tendsto
      (tendsto_sub_nhds_zero_iff.2 tendsto_id)
  have hq : (fun x' => ⟪A (x' - x), x' - x⟫_ℝ / 2) =o[𝓝 x] fun x' => x' - x := by
    refine (IsBigO.of_bound (‖A‖ / 2) (Eventually.of_forall fun x' => ?_)).trans_isLittleO hsq
    calc ‖⟪A (x' - x), x' - x⟫_ℝ / 2‖ = ‖⟪A (x' - x), x' - x⟫_ℝ‖ / 2 := by simp
      _ ≤ ‖A (x' - x)‖ * ‖x' - x‖ / 2 := by gcongr; exact norm_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖x' - x‖ * ‖x' - x‖ / 2 := by gcongr; exact A.le_opNorm _
      _ = ‖A‖ / 2 * ‖‖x' - x‖ ^ 2‖ := by simp only [norm_pow, norm_norm]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleO (((hT.trans hsq).add hq).congr_left fun x' => ?_)
  rw [InnerProductSpace.toDual_apply_apply]
  ring

/-- *A first-order expansion of the subdifferential makes it the single gradient.* Suppose
{lean}`f : E → EReal` has subgradients at every point near {lean}`x`, and that these follow the
expansion $`y' = y + A (x' - x) + o(\|x' - x\|)` uniformly over the subdifferential at $`x'`. Then
the subdifferential of {lean}`f` at {lean}`x` is the single gradient of the real representative of
{lean}`f` at {lean}`x`. No convexity is needed. -/
theorem subdifferential_eq_singleton_gradient_of_isLittleO_subdifferentialNhds
    [CompleteSpace E] {x y : E} {A : E →L[ℝ] E}
    (hne : ∀ᶠ x' in 𝓝 x, (subdifferential (innerₗ E) f x').Nonempty)
    (hexp : (fun p : E × E => p.2 - y - A (p.1 - x)) =o[subdifferentialNhds (innerₗ E) f x]
      fun p => p.1 - x) :
    subdifferential (innerₗ E) f x = {gradient (fun x' => (f x').toReal) x} := by
  rw [(hasGradientAt_toReal_of_isLittleO_subdifferentialNhds hne hexp).gradient]
  refine eq_singleton_iff_nonempty_unique_mem.2 ⟨hne.self_of_nhds, fun y' hy' => ?_⟩
  simpa [sub_eq_zero] using (isLittleO_subdifferentialNhds_iff.1 hexp 1 one_pos).self_of_nhds y' hy'

/-- *The derivative of the gradient within a set of subgradients.* Let {lean}`t` be a set at each
point of which the gradient of the real representative $`F` of {lean}`f : E → EReal` is a
subgradient of {lean}`f`. If the subdifferential of {lean}`f` has the expansion
$`y' = \nabla F x + A (x' - x) + o(\|x' - x\|)` at {lean}`x`, then the gradient $`\nabla F` has
derivative {lean}`A` within {lean}`t` at {lean}`x`. No convexity is needed. -/
theorem hasFDerivWithinAt_gradient_toReal_of_isLittleO_subdifferentialNhds
    [CompleteSpace E] {t : Set E} {x : E} {A : E →L[ℝ] E}
    (ht : ∀ x' ∈ t, gradient (fun x' => (f x').toReal) x' ∈ subdifferential (innerₗ E) f x')
    (hexp : (fun p : E × E => p.2 - gradient (fun x' => (f x').toReal) x - A (p.1 - x))
      =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x) :
    HasFDerivWithinAt (gradient fun x' => (f x').toReal) A t x :=
  HasFDerivWithinAt.of_isLittleO <| hexp.comp_tendsto <| tendsto_subdifferentialNhds (u := id)
    (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono ht)

/-- The comparison behind {forward}`isPositive_of_isLittleO_subdifferentialNhds`: under its
hypotheses, {lean}`⟪A b, a⟫_ℝ - ⟪A a, b⟫_ℝ + ⟪A b, b⟫_ℝ ≥ 0` for all {lean}`a` and {lean}`b`. The
second-order expansion of $`F = \operatorname{toReal} \circ f` about {lean}`x`, compared with the
subgradient inequality at $`x + t \cdot a` in the direction $`t \cdot b`, gives this inequality up
to an error of order $`\varepsilon \cdot t^2`. -/
private theorem inner_sub_inner_add_inner_nonneg {x y : E} {A : E →L[ℝ] E}
    (hne : ∀ᶠ x' in 𝓝 x, (subdifferential (innerₗ E) f x').Nonempty)
    (hexp : (fun p : E × E => p.2 - y - A (p.1 - x)) =o[subdifferentialNhds (innerₗ E) f x]
      fun p => p.1 - x) (a b : E) :
    0 ≤ ⟪A b, a⟫_ℝ - ⟪A a, b⟫_ℝ + ⟪A b, b⟫_ℝ := by
  have hT := isLittleO_of_isLittleO_subdifferentialNhds hne hexp
  set M := ‖a + b‖ ^ 2 + ‖a‖ ^ 2 + ‖a‖ * ‖b‖
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' := ε / (2 * M + 1)
  have hε' : 0 < ε' := by positivity
  have hlim : ∀ v : E, Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := fun v =>
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  have hev := (hlim a).eventually (hne.and
    ((isLittleO_subdifferentialNhds_iff.1 hexp ε' hε').and (hT.def hε')))
  have hev' := (hlim (a + b)).eventually (hne.and (hT.def hε'))
  obtain ⟨t, ⟨⟨⟨yh, hyh⟩, hexpa, hTa⟩, ⟨yab, hyab⟩, hTab⟩, ht⟩ :=
    ((hev.and hev').and self_mem_nhdsWithin).exists
  replace ht : 0 < t := mem_Ioi.1 ht
  simp only [add_sub_cancel_left, Real.norm_eq_abs, norm_pow, norm_smul,
    abs_of_pos ht, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hTa hTab
  have he := hexpa yh hyh
  dsimp only at he
  rw [add_sub_cancel_left, map_smul] at he
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hyh
    (ne_top_of_mem_subdifferential _ hyab)
  rw [innerₗ_apply_apply, add_sub_add_left_eq_sub, ← smul_sub, add_sub_cancel_left,
    real_inner_smul_left] at hsub
  -- The subgradient `yh` at `x + t • a` is `y + t • A a` up to `ε' * t * ‖a‖`.
  have hyb : ⟪b, yh⟫_ℝ ≥ ⟪y, b⟫_ℝ + t * ⟪A a, b⟫_ℝ - t * (ε' * (‖a‖ * ‖b‖)) := by
    have hsplit : ⟪b, yh⟫_ℝ = ⟪y, b⟫_ℝ + t * ⟪A a, b⟫_ℝ + ⟪b, yh - y - t • A a⟫_ℝ := by
      simp only [inner_sub_right, real_inner_smul_right, real_inner_comm b]
      ring
    have hbe : |⟪b, yh - y - t • A a⟫_ℝ| ≤ t * (ε' * (‖a‖ * ‖b‖)) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at he
      calc ‖b‖ * ‖yh - y - t • A a‖ ≤ ‖b‖ * (ε' * (t * ‖a‖)) :=
            mul_le_mul_of_nonneg_left he (norm_nonneg b)
        _ = t * (ε' * (‖a‖ * ‖b‖)) := by ring
    linarith [(abs_le.1 hbe).1]
  have hTa' := (abs_le.1 hTa).1
  have hTab' := (abs_le.1 hTab).2
  rw [sq_abs, mul_pow] at hTa' hTab'
  simp only [inner_add_right, map_add, inner_add_left] at hTab'
  have hkey : t ^ 2 * 0 ≤ t ^ 2 * (⟪A b, a⟫_ℝ - ⟪A a, b⟫_ℝ + ⟪A b, b⟫_ℝ + 2 * ε' * M) := by
    have := mul_le_mul_of_nonneg_left hyb ht.le
    have hab : ‖a + b‖ ^ 2 = M - ‖a‖ ^ 2 - ‖a‖ * ‖b‖ := by simp only [M]; ring
    rw [hab] at hTab'
    nlinarith [real_inner_comm (A a) b]
  have hM : 2 * ε' * M ≤ ε := by
    rw [show 2 * ε' * M = ε * (2 * M / (2 * M + 1)) by simp only [ε']; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  linarith [le_of_mul_le_mul_left hkey (by positivity)]

/-- *The derivative of the subdifferential is positive.* If the subgradients of
{lean}`f : E → EReal` near {lean}`x` follow the expansion $`y' = y + A (x' - x) + o(\|x' - x\|)`,
and exist at every point near {lean}`x`, then {lean}`A` is a positive operator: symmetric with
{lean}`∀ v, ⟪A v, v⟫_ℝ ≥ 0`. -/
theorem isPositive_of_isLittleO_subdifferentialNhds {x y : E} {A : E →L[ℝ] E}
    (hne : ∀ᶠ x' in 𝓝 x, (subdifferential (innerₗ E) f x').Nonempty)
    (hexp : (fun p : E × E => p.2 - y - A (p.1 - x)) =o[subdifferentialNhds (innerₗ E) f x]
      fun p => p.1 - x) :
    A.IsPositive := by
  -- With `Q a b = ⟪A b, a⟫ - ⟪A a, b⟫ + ⟪A b, b⟫ ≥ 0`, `Q 0 b ≥ 0` is positivity, and
  -- `Q a (s • b) ≥ 0` for small `s > 0` forces `⟪A b, a⟫ ≥ ⟪A a, b⟫`, hence symmetry.
  have hQ := inner_sub_inner_add_inner_nonneg hne hexp
  have hD : ∀ a b : E, ⟪A a, b⟫_ℝ ≤ ⟪A b, a⟫_ℝ := by
    intro a b
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set s := ε / (|⟪A b, b⟫_ℝ| + 1)
    have hs : 0 < s := by positivity
    have h := hQ a (s • b)
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at h
    have h' : 0 ≤ ⟪A b, a⟫_ℝ - ⟪A a, b⟫_ℝ + s * ⟪A b, b⟫_ℝ :=
      nonneg_of_mul_nonneg_right (by linarith) hs
    have hsb : s * ⟪A b, b⟫_ℝ ≤ ε := by
      calc s * ⟪A b, b⟫_ℝ ≤ s * |⟪A b, b⟫_ℝ| := mul_le_mul_of_nonneg_left (le_abs_self _) hs.le
        _ ≤ s * (|⟪A b, b⟫_ℝ| + 1) := by linarith
        _ = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  refine (A.isPositive_iff).2 ⟨fun u v => ?_, fun b => by simpa using hQ 0 b⟩
  rw [ContinuousLinearMap.coe_coe, real_inner_comm (A v) u]
  exact le_antisymm (hD u v) (hD v u)

/-- *The derivative of the subdifferential is unique.* If {lean}`f : E → EReal` has subgradients at
every point near {lean}`x`, and these follow both expansions $`y' = y + A (x' - x) + o(\|x' - x\|)`
and $`y' = y + B (x' - x) + o(\|x' - x\|)`, then $`A = B`. -/
theorem eq_of_isLittleO_subdifferentialNhds {x y : E} {A B : E →L[ℝ] E}
    (hne : ∀ᶠ x' in 𝓝 x, (subdifferential (innerₗ E) f x').Nonempty)
    (hA : (fun p : E × E => p.2 - y - A (p.1 - x)) =o[subdifferentialNhds (innerₗ E) f x]
      fun p => p.1 - x)
    (hB : (fun p : E × E => p.2 - y - B (p.1 - x)) =o[subdifferentialNhds (innerₗ E) f x]
      fun p => p.1 - x) :
    A = B := by
  -- The map `x' ↦ (A - B) (x' - x)` has derivative `A - B` at `x`, and also derivative `0`:
  -- along a selection `Y` of subgradients near `x`, the difference of the two expansions is
  -- `(A - B) (x' - x) = o(‖x' - x‖)`.
  obtain ⟨Y, hY⟩ := hne.choice
  have h₀ : HasFDerivAt (fun x' => (A - B) (x' - x)) (0 : E →L[ℝ] E) x :=
    HasFDerivAt.of_isLittleO <| ((hB.sub hA).comp_tendsto
      (tendsto_subdifferentialNhds (u := id) tendsto_id hY)).congr_left fun x' => by
        simp only [Function.comp_apply, id, _root_.sub_apply, sub_self, map_zero,
          _root_.zero_apply, sub_zero]
        abel
  have h₁ : HasFDerivAt (fun x' => (A - B) (x' - x)) (A - B) x := by
    have h := (A - B).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    rwa [ContinuousLinearMap.comp_id] at h
  exact sub_eq_zero.1 (h₁.unique h₀)

/-- *The derivative of the subdifferential kills the direction of a flat segment.* Let
{lean}`f : E → EReal` be convex, and let {lean}`y` be a subgradient of {lean}`f` at both {lean}`x₁`
and {lean}`x₂`. If the subgradients of {lean}`f` near {lean}`x₁` follow the expansion
$`y' = y + A (x' - x_1) + o(\|x' - x_1\|)`, then {lean}`A (x₂ - x₁) = 0`. So when $`x_1 \ne x_2` the
operator {lean}`A` is singular: a point at which the derivative of the subdifferential is invertible
shares none of its subgradients with another point. -/
theorem apply_sub_eq_zero_of_isLittleO_subdifferentialNhds
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {x₁ x₂ y : E} {A : E →L[ℝ] E}
    (h₁ : y ∈ subdifferential (innerₗ E) f x₁) (h₂ : y ∈ subdifferential (innerₗ E) f x₂)
    (hexp : (fun p : E × E => p.2 - y - A (p.1 - x₁)) =o[subdifferentialNhds (innerₗ E) f x₁]
      fun p => p.1 - x₁) :
    A (x₂ - x₁) = 0 := by
  set v := x₂ - x₁
  -- `y` is a subgradient at every point `x₁ + t • v` of the segment, so the expansion at a small
  -- `t > 0` gives `t * ‖A v‖ ≤ ε * (t * ‖v‖)`.
  have hε : ∀ ε > 0, ‖A v‖ ≤ ε * ‖v‖ := by
    intro ε hε
    have hp : Tendsto (fun t : ℝ => x₁ + t • v) (𝓝[>] 0) (𝓝 x₁) := by
      have : Continuous fun t : ℝ => x₁ + t • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0, ht1⟩ := ((hp.eventually (isLittleO_subdifferentialNhds_iff.1 hexp ε hε)).and
      (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    have hy := (convex_setOf_mem_subdifferential (innerₗ E) hf y).add_smul_sub_mem h₁ h₂
      ⟨ht0.le, ht1⟩
    have h : t * ‖A v‖ ≤ ε * (t * ‖v‖) := by
      simpa [norm_smul, abs_of_nonneg ht0.le] using ht y hy
    exact le_of_mul_le_mul_left (by linarith) ht0
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
  calc ‖A v‖ ≤ δ / (‖v‖ + 1) * ‖v‖ := hε _ (by positivity)
    _ ≤ 0 + δ := by
      rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]

/-- The expansion of the subdifferential at {lean}`x` obtained by inverting that of the resolvent.
Let {lean}`g` agree with the resolvent, $`g(x' + y') = x'` whenever $`y' \in \partial f(x')`, let
$`y \in \partial f(x)`, and let {lean}`g` have the invertible derivative {lean}`L` at $`x + y`. If
the subgradients at points near {lean}`x` tend to {lean}`y`, they follow the expansion
$`y' = y + (L^{-1} - 1) (x' - x) + o(\|x' - x\|)`. -/
private theorem isLittleO_subdifferentialNhds_of_hasFDerivAt
    {g : E → E} {L : E ≃L[ℝ] E} {x y : E} (hy : y ∈ subdifferential (innerₗ E) f x)
    (hg : HasFDerivAt g (L : E →L[ℝ] E) (x + y))
    (hgx : ∀ x' y', y' ∈ subdifferential (innerₗ E) f x' → g (x' + y') = x')
    (hcont : Tendsto Prod.snd (subdifferentialNhds (innerₗ E) f x) (𝓝 y)) :
    (fun p : E × E => p.2 - y - ((L.symm : E →L[ℝ] E) - 1) (p.1 - x))
      =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x := by
  -- With `w = (x' + y') - (x + y)` and `e = (x' - x) - L w`, the expansion of `g` at `x + y`
  -- gives `e = o(w)`. Then `L⁻¹ (x' - x) = w + L⁻¹ e`, so `w = O(x' - x)`, and the error in the
  -- expansion of `y' = (x' + y') - x'` is `-L⁻¹ e`.
  set l := subdifferentialNhds (innerₗ E) f x
  set w : E × E → E := fun p => p.1 + p.2 - (x + y)
  have he : (fun p : E × E => L.symm (p.1 - x - L (w p))) =o[l] w := by
    refine (L.symm : E →L[ℝ] E).isBigO_comp _ _ |>.trans_isLittleO <|
      (hg.isLittleO.comp_tendsto (tendsto_fst_subdifferentialNhds.add hcont)).congr' ?_
        EventuallyEq.rfl
    filter_upwards [eventually_mem_subdifferentialNhds] with p hp
    simp only [Function.comp_apply, hgx _ _ hp, hgx _ _ hy, ContinuousLinearEquiv.coe_coe, w]
  have hw : w =O[l] fun p => p.1 - x := by
    refine (he.right_isBigO_add.congr_right fun p => ?_).trans
      ((L.symm : E →L[ℝ] E).isBigO_comp _ _)
    simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.coe_coe]
    abel
  refine (he.trans_isBigO hw).neg_left.congr_left fun p => ?_
  simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply, _root_.sub_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id', id_eq,
    w]
  abel

end InnerProduct

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {f : E → EReal}

/-- *Alexandrov's theorem for the subdifferential.* Let {lean}`f : E → EReal` be convex (convex real
epigraph, never {lean}`(⊥ : EReal)`) on a finite-dimensional real inner product space with an
additive Haar measure {lean}`μ`. At {lean}`μ`-almost every point $`x` of the effective domain, the
subdifferential of {lean}`f` is differentiable with a positive derivative $`A`: every subgradient
$`y'` of {lean}`f` at a point $`x'` near $`x` satisfies
$`y' = \nabla F x + A (x' - x) + o(\|x' - x\|)`, where $`F(x) = \operatorname{toReal}(f(x))`. The
operator $`A` is the only positive operator with this expansion; uniqueness among all operators is
{name}`eq_of_isLittleO_subdifferentialNhds`. -/
theorem ae_existsUnique_isPositive_isLittleO_subdifferentialNhds
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) :
    ∀ᵐ x ∂μ, f x ≠ ⊤ → ∃! A : E →L[ℝ] E, A.IsPositive ∧
      (fun p : E × E => p.2 - gradient (fun x' => (f x').toReal) x - A (p.1 - x))
        =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x := by
  -- The resolvent `R : x + y ↦ x` (for `y ∈ ∂f(x)`) is `1`-Lipschitz on its domain; extend it to
  -- a Lipschitz map `g` on `E`.
  have hR : ∀ z, ∃ x, (∃ x', z - x' ∈ subdifferential (innerₗ E) f x') →
      z - x ∈ subdifferential (innerₗ E) f x := fun z => by
    by_cases h : ∃ x', z - x' ∈ subdifferential (innerₗ E) f x'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose R hR using hR
  have hRx : ∀ x y, y ∈ subdifferential (innerₗ E) f x → R (x + y) = x := fun x y hy => by
    have h := norm_sub_le_norm_add_sub_add_of_mem_subdifferential
      (hR (x + y) ⟨x, by rwa [add_sub_cancel_left]⟩) hy
    rwa [add_sub_cancel, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
  have hRlip : LipschitzOnWith 1 R {z | ∃ x, z - x ∈ subdifferential (innerₗ E) f x} :=
    LipschitzOnWith.of_dist_le_mul fun z₁ h₁ z₂ h₂ => by
      have h := norm_sub_le_norm_add_sub_add_of_mem_subdifferential (hR z₁ h₁) (hR z₂ h₂)
      rw [add_sub_cancel, add_sub_cancel] at h
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h
  obtain ⟨g, hglip, hgR⟩ := hRlip.extend_finite_dimension
  have hgx : ∀ x y, y ∈ subdifferential (innerₗ E) f x → g (x + y) = x := fun x y hy => by
    rw [← hgR ⟨x, by rwa [add_sub_cancel_left]⟩, hRx x y hy]
  -- `g` maps the points where it is not differentiable, and those where its derivative is not
  -- surjective, to null sets.
  have hgN : μ (g '' {z | ¬DifferentiableAt ℝ g z}) = 0 :=
    hglip.lipschitzOnWith.addHaar_image_eq_zero μ μ le_rfl
      (measure_eq_zero_iff_ae_notMem.2 (hglip.ae_differentiableAt.mono fun _ h h' => h' h))
  have hgC : μ (g '' {z | DifferentiableAt ℝ g z ∧ ¬Surjective (fderiv ℝ g z)}) = 0 :=
    addHaar_image_eq_zero_of_not_surjective_fderivWithin μ rfl
      (fun z hz => hz.1.hasFDerivAt.hasFDerivWithinAt) fun z hz => hz.2
  filter_upwards [ae_eventually_ne_top_and_differentiableAt_toReal hf hbot,
    measure_eq_zero_iff_ae_notMem.1 hgN, measure_eq_zero_iff_ae_notMem.1 hgC]
    with x hx hxN hxC hfx
  obtain ⟨hdom, hdiff⟩ := hx hfx
  -- At such an `x`, with `y = ∇F x ∈ ∂f(x)`, `g` is differentiable at `x + y` with invertible
  -- derivative, since `g (x + y) = x`.
  set y := gradient (fun x' => (f x').toReal) x
  have hy : y ∈ subdifferential (innerₗ E) f x :=
    gradient_toReal_mem_subdifferential hf hbot hfx hdiff
  have hdz : DifferentiableAt ℝ g (x + y) := by
    by_contra h
    exact hxN ⟨x + y, h, hgx x y hy⟩
  have hsurj : Surjective (fderiv ℝ g (x + y)) := by
    by_contra h
    exact hxC ⟨x + y, ⟨hdz, h⟩, hgx x y hy⟩
  set L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ g (x + y))
    (LinearMap.ker_eq_bot.2 (LinearMap.injective_iff_surjective.2 hsurj))
    (LinearMap.range_eq_top.2 hsurj)
  have hL : HasFDerivAt g (L : E →L[ℝ] E) (x + y) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hdz.hasFDerivAt
  have hexp := isLittleO_subdifferentialNhds_of_hasFDerivAt hy hL hgx
    (tendsto_snd_subdifferentialNhds hdom hdiff.hasGradientAt)
  have hne := eventually_nonempty_subdifferential hf hbot hdom
  exact ⟨_, ⟨isPositive_of_isLittleO_subdifferentialNhds hne hexp, hexp⟩,
    fun B hB => eq_of_isLittleO_subdifferentialNhds hne hB.2 hexp⟩

/-- *Alexandrov's theorem.* Let {lean}`f : E → EReal` be convex (convex real epigraph, never
{lean}`(⊥ : EReal)`) on a finite-dimensional real inner product space with an additive Haar measure
{lean}`μ`, and let $`F(x) = \operatorname{toReal}(f(x))`. At {lean}`μ`-almost every point $`x` of
the effective domain, $`F` has a second-order Taylor expansion
$`F(x') = F(x) + \langle \nabla F(x), x' - x\rangle + \langle A(x' - x), x' - x\rangle / 2 + o(\|x' - x\|^2)`
with a positive operator $`A`, the only positive operator giving such an expansion. -/
theorem ae_existsUnique_isPositive_isLittleO
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) :
    ∀ᵐ x ∂μ, f x ≠ ⊤ → ∃! A : E →L[ℝ] E, A.IsPositive ∧
      (fun x' => (f x').toReal - (f x).toReal -
          ⟪gradient (fun x' => (f x').toReal) x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' => ‖x' - x‖ ^ 2 := by
  filter_upwards
    [ae_existsUnique_isPositive_isLittleO_subdifferentialNhds (μ := μ) hf hbot,
    ae_eventually_ne_top_and_differentiableAt_toReal (μ := μ) hf hbot] with x h₁ h₂ hfx
  obtain ⟨A, ⟨hA, hexp⟩, -⟩ := h₁ hfx
  have hT := isLittleO_of_isLittleO_subdifferentialNhds
    (eventually_nonempty_subdifferential hf hbot (h₂ hfx).1) hexp
  exact ⟨A, ⟨hA, hT⟩, fun B hB => eq_of_isSymmetric_of_isLittleO hB.1.isSymmetric
    hA.isSymmetric hB.2 hT⟩

/-- *Alexandrov's theorem* for a real convex function. Let {lean}`u` be convex on a set {lean}`Ω` of
a finite-dimensional real inner product space with an additive Haar measure {lean}`μ`. At
{lean}`μ`-almost every point $`x` of {lean}`Ω`, {lean}`u` is differentiable and has a second-order
Taylor expansion
$`u(x') = u(x) + \langle \nabla u(x), x' - x\rangle + \langle A(x' - x), x' - x\rangle / 2 + o(\|x' - x\|^2)`
with a positive operator $`A`, the only positive operator giving such an expansion. -/
theorem _root_.ConvexOn.ae_existsUnique_isPositive_isLittleO {Ω : Set E} {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) :
    ∀ᵐ x ∂μ, x ∈ Ω → DifferentiableAt ℝ u x ∧ ∃! A : E →L[ℝ] E, A.IsPositive ∧
      (fun x' => u x' - u x - ⟪gradient u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' => ‖x' - x‖ ^ 2 := by
  classical
  -- Extend `u` by `⊤` off `Ω`. Almost every point of `Ω` is interior, and near an interior point
  -- the real representative of the extension is `u` itself.
  filter_upwards [TauCeti.ae_existsUnique_isPositive_isLittleO (μ := μ)
    (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot, hu.ae_differentiableAt_of_mem,
    hu.1.ae_mem_interior] with x h₁ h₂ h₃ hx
  have heq : (fun x' => ((if x' ∈ Ω then (u x' : EReal) else ⊤)).toReal) =ᶠ[𝓝 x] u :=
    eventually_of_mem (isOpen_interior.mem_nhds (h₃ hx)) fun x' hx' => by
      simp [interior_subset hx']
  obtain ⟨A, ⟨hA, hT⟩, -⟩ := h₁ (by simp [hx])
  have hT' : (fun x' => u x' - u x - ⟪gradient u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] fun x' => ‖x' - x‖ ^ 2 := by
    refine hT.congr' ?_ EventuallyEq.rfl
    filter_upwards [heq] with x' hx'
    rw [hx', heq.gradient_eq, heq.eq_of_nhds]
  exact ⟨h₂ hx, A, ⟨hA, hT'⟩, fun B hB => eq_of_isSymmetric_of_isLittleO hB.1.isSymmetric
    hA.isSymmetric hB.2 hT'⟩

end FiniteDimensional

end TauCeti
