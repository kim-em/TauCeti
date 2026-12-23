/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.FieldTheory.Perfect
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
import TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate's algorithm: the additive normal form and the non-minimality test

Let $`R` be a discrete valuation ring with uniformiser $`\varpi` and perfect residue field $`k`.
Once Step 2 of Tate's algorithm has moved the singular point of the reduction to the origin
({name}`WeierstrassCurve.exists_map_residue_variableChange_isSingular_zero`), the reduction is
additive exactly when $`\varpi \mid b_2`, and the algorithm then runs three divisibility tests:

* Step 3: if $`\varpi^2 \nmid a_6`, the reduction symbol is $`\mathrm{II}`;
* Step 4: if $`\varpi^3 \nmid b_8`, it is $`\mathrm{III}`;
* Step 5: if $`\varpi^3 \nmid b_6`, it is $`\mathrm{IV}`.

If all three fail, Step 6 changes coordinates over $`R` so that

  $`\varpi \mid a_1`, $`\varpi \mid a_2`, $`\varpi^2 \mid a_3`, $`\varpi^2 \mid a_4`,
  $`\varpi^3 \mid a_6`,

which is the normal form from which the cubic
$`T^3 + (a_2/\varpi) T^2 + (a_4/\varpi^2) T + a_6/\varpi^3` of Steps 6–8 is read. This file proves
that Step 6 succeeds, with a change of variables $`y \mapsto y + s x + t` fixing $`x`. Each of its
two halves completes a square modulo $`\varpi`: first $`T^2 + a_1 T - a_2`, whose discriminant is
$`b_2`, then $`T^2 + (a_3/\varpi) T - a_6/\varpi^2`, whose discriminant is $`b_6/\varpi^2`. A
quadratic with vanishing discriminant over the perfect field $`k` has a double root in $`k`, which
lifts to $`R`
({name}`TauCeti.IsLocalRing.exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal`);
in characteristic $`2` this is a square root, which is where perfectness enters. The conditions on
$`a_3` and $`a_4` that Step 2 provides are not needed as hypotheses: $`\varpi \mid a_3` follows from
$`b_6 = a_3^2 + 4 a_6`, and $`\varpi^2 \mid a_4` in the normal form from
$`b_8 \equiv -a_4^2(\operatorname{mod}(\varpi^3))`.

The algorithm stops at Step 11 when $`\varpi^i \mid a_i` for every $`i`. The substitution
$`x \mapsto \varpi^2 x`, $`y \mapsto \varpi^3 y` then divides each $`a_i` by $`\varpi^i` and the
discriminant by $`\varpi^{12}`, so the equation was not minimal;
{forward}`WeierstrassCurve.not_isMinimal_baseChange_of_pow_dvd` records this. Conversely, every
non-minimal equation is carried to this form by a translation over $`R`
({forward}`WeierstrassCurve.exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal`): a
change of variables to an integral model of smaller discriminant has $`\varpi \mid u`, and its
translation part is integral. So an equation with nonzero discriminant is minimal exactly when no
translation over $`R` brings it to the form of Step 11.

## Main results

* {forward}`WeierstrassCurve.exists_variableChange_dvd_a₁_a₂_a₃_a₄_a₆`: *Step 6 of Tate's
  algorithm*. If $`\varpi \mid b_2`, $`\varpi^2 \mid a_6`, $`\varpi^3 \mid b_6` and
  $`\varpi^3 \mid b_8`, a change of variables $`y \mapsto y + s x + t` over $`R` produces
  $`\varpi \mid a_1, a_2`, $`\varpi^2 \mid a_3, a_4` and $`\varpi^3 \mid a_6`.
* {forward}`WeierstrassCurve.not_isMinimal_baseChange_of_pow_dvd`: *Step 11 of Tate's algorithm*. An
  equation over $`R` with nonzero discriminant and $`\varpi^i \mid a_i` for $`i = 1, 2, 3, 4, 6` is
  not minimal over the fraction field.
* {forward}`WeierstrassCurve.exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal` and
  {forward}`WeierstrassCurve.isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆`:
  conversely, a non-minimal equation is carried to the form of Step 11 by a change of variables over
  $`R`.

* {forward}`WeierstrassCurve.pow_three_dvd_Δ_of_dvd_b₂_of_dvd_a₃_of_dvd_a₄_of_sq_dvd_a₆`,
  {forward}`WeierstrassCurve.pow_four_dvd_Δ_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈`, and
  {forward}`WeierstrassCurve.pow_five_dvd_Δ_of_dvd_b₂_of_pow_three_dvd_b₆_of_pow_three_dvd_b₈`:
  discriminant bounds at the early additive tests;
  {forward}`WeierstrassCurve.sq_dvd_b₄_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈` supplies the Step
  4 bound.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, IV.9,
  Steps 3 to 6 and Step 11 of Tate's algorithm.
* J. H. Silverman, _The Arithmetic of Elliptic Curves_, GTM 106, VII.1.3.
* J. Tate, _Algorithm for determining the type of a singular fibre in an elliptic pencil_, in
  _Modular Functions of One Variable IV_, LNM 476 (1975), 33–52.
-/

public section

namespace WeierstrassCurve

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}

omit [IsDiscreteValuationRing R] in
/-- If {lean}`ϖ` is prime, $`\varpi \mid a_1`, $`\varpi \mid a_2`, $`\varpi^2 \mid a_3`,
$`\varpi^3 \mid a_6` and $`\varpi^3 \mid b_8`, then $`\varpi^2 \mid a_4`. Indeed
$`b_8 = a_1^2 a_6 + 4 a_2 a_6 - a_1 a_3 a_4 + a_2 a_3^2 - a_4^2` and every term but $`a_4^2` is
divisible by $`\varpi^3`, so $`\varpi^3 \mid a_4^2`; then $`\varpi \mid a_4`, and writing
$`a_4 = \varpi c` gives $`\varpi \mid c^2`, so $`\varpi \mid c`. -/
private theorem dvd_a₄_of_dvd_b₈ (hp : Prime ϖ) (V : WeierstrassCurve R) (h₁ : ϖ ∣ V.a₁)
    (h₂ : ϖ ∣ V.a₂) (h₃ : ϖ ^ 2 ∣ V.a₃) (h₆ : ϖ ^ 3 ∣ V.a₆) (hb₈ : ϖ ^ 3 ∣ V.b₈) :
    ϖ ^ 2 ∣ V.a₄ := by
  have h₄ : ϖ ^ 2 * ϖ ∣ V.a₄ ^ 2 := by
    obtain ⟨x₁, hx₁⟩ := h₁
    obtain ⟨x₂, hx₂⟩ := h₂
    obtain ⟨x₃, hx₃⟩ := h₃
    obtain ⟨x₆, hx₆⟩ := h₆
    obtain ⟨y, hy⟩ := hb₈
    refine ⟨ϖ ^ 2 * x₁ ^ 2 * x₆ + 4 * ϖ * x₂ * x₆ - x₁ * x₃ * V.a₄ + ϖ ^ 2 * x₂ * x₃ ^ 2 - y, ?_⟩
    have hb := hy
    rw [b₈, hx₁, hx₂, hx₃, hx₆] at hb
    linear_combination -hb
  obtain ⟨c, hc⟩ := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_left ϖ _) h₄)
  rw [hc, mul_pow, mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)] at h₄
  rw [hc, sq ϖ]
  exact mul_dvd_mul_left ϖ (hp.dvd_of_dvd_pow h₄)

/-- *Tate's algorithm, Step 6.* Over a discrete valuation ring with uniformiser {lean}`ϖ` and
perfect residue field, let {lean}`W` be a Weierstrass equation over {lean}`R` on which Steps 3–5 do
not stop: $`\varpi \mid b_2`, $`\varpi^2 \mid a_6`, $`\varpi^3 \mid b_8` and $`\varpi^3 \mid b_6`.
(After Step 2, $`\varpi \mid b_2` says the reduction is additive; the normal form of Step 2 itself
is not assumed.) Then a change of variables $`y \mapsto y + s x + t` with $`s, t \in R` carries
{lean}`W` to an equation with $`\varpi \mid a_1`, $`\varpi \mid a_2`, $`\varpi^2 \mid a_3`,
$`\varpi^2 \mid a_4` and $`\varpi^3 \mid a_6`. -/
theorem exists_variableChange_dvd_a₁_a₂_a₃_a₄_a₆ [PerfectField (ResidueField R)]
    (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) (hb₂ : ϖ ∣ W.b₂) (ha₆ : ϖ ^ 2 ∣ W.a₆)
    (hb₆ : ϖ ^ 3 ∣ W.b₆) (hb₈ : ϖ ^ 3 ∣ W.b₈) :
    ∃ s t : R, ϖ ∣ (VariableChange.mk 1 0 s t • W).a₁ ∧ ϖ ∣ (VariableChange.mk 1 0 s t • W).a₂ ∧
      ϖ ^ 2 ∣ (VariableChange.mk 1 0 s t • W).a₃ ∧ ϖ ^ 2 ∣ (VariableChange.mk 1 0 s t • W).a₄ ∧
      ϖ ^ 3 ∣ (VariableChange.mk 1 0 s t • W).a₆ := by
  have hp : Prime ϖ := hϖ.prime
  have key (x : R) : x ∈ maximalIdeal R ↔ ϖ ∣ x := by
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  -- First half: `s` clears `a₁` and `a₂` modulo `ϖ`, since `b₂ = a₁² + 4 a₂`.
  obtain ⟨s, hs₁, hs₂⟩ :=
    TauCeti.IsLocalRing.exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal
      (a := W.a₁) (b := W.a₂) ((key _).2 (by rwa [b₂] at hb₂))
  rw [key] at hs₁ hs₂
  -- `b₆ = a₃² + 4 a₆` and `ϖ² ∣ a₆` give `ϖ ∣ a₃`; write `a₃ = ϖ α` and `a₆ = ϖ² β`.
  obtain ⟨α, hα⟩ : ϖ ∣ W.a₃ := hp.dvd_of_dvd_pow (n := 2) <| by
    have : W.a₃ ^ 2 = W.b₆ - 4 * W.a₆ := by rw [b₆]; ring
    rw [this]
    exact dvd_sub ((dvd_pow_self ϖ three_ne_zero).trans hb₆)
      (((dvd_pow_self ϖ two_ne_zero).trans ha₆).mul_left 4)
  obtain ⟨β, hβ⟩ := ha₆
  -- Second half: `ϖ ∣ α² + 4 β = b₆ / ϖ²`, so `t = ϖ τ` clears `a₃ / ϖ` and `a₆ / ϖ²` modulo `ϖ`.
  have hαβ : ϖ ∣ α ^ 2 + 4 * β := by
    have h : ϖ ^ 2 * ϖ ∣ ϖ ^ 2 * (α ^ 2 + 4 * β) := by
      rw [← pow_succ]
      convert hb₆ using 1
      rw [b₆, hα, hβ]
      ring
    rwa [mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)] at h
  obtain ⟨τ, hτ₁, hτ₂⟩ :=
    TauCeti.IsLocalRing.exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal
      ((key _).2 hαβ)
  rw [key] at hτ₁ hτ₂
  refine ⟨s, ϖ * τ, ?_⟩
  set V := VariableChange.mk 1 0 s (ϖ * τ) • W with hV
  have hV₁ : V.a₁ = W.a₁ + 2 * s := by simp [hV, variableChange_a₁]
  have hV₂ : V.a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by simp [hV, variableChange_a₂]
  have hV₃ : V.a₃ = ϖ * (α + 2 * τ) := by simp [hV, variableChange_a₃, hα]; ring
  have hV₆ : V.a₆ = ϖ ^ 2 * (β - τ * α - τ ^ 2) := by
    simp [hV, variableChange_a₆, hα, hβ]; ring
  have hV₈ : V.b₈ = W.b₈ := by simp [hV, variableChange_b₈]
  have h₁ : ϖ ∣ V.a₁ := hV₁ ▸ hs₁
  have h₂ : ϖ ∣ V.a₂ := hV₂ ▸ hs₂
  have h₃ : ϖ ^ 2 ∣ V.a₃ := by rw [hV₃, sq]; exact mul_dvd_mul_left ϖ hτ₁
  have h₆ : ϖ ^ 3 ∣ V.a₆ := by rw [hV₆, pow_succ ϖ 2]; exact mul_dvd_mul_left _ hτ₂
  refine ⟨h₁, h₂, h₃, ?_, h₆⟩
  exact dvd_a₄_of_dvd_b₈ hp V h₁ h₂ h₃ h₆ (by rw [hV₈]; exact hb₈)

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- *Tate's algorithm, Step 11.* If a Weierstrass equation over a discrete valuation ring {lean}`R`
has nonzero discriminant and $`\varpi \mid a_1`, $`\varpi^2 \mid a_2`, $`\varpi^3 \mid a_3`,
$`\varpi^4 \mid a_4`, $`\varpi^6 \mid a_6`, then its base change to the fraction field {lean}`K` is
not minimal over {lean}`R`: the substitution $`x \mapsto \varpi^2 x`, $`y \mapsto \varpi^3 y`
divides each $`a_i` by $`\varpi^i`, so the result is again integral, and divides the discriminant by
$`\varpi^{12}`. -/
theorem not_isMinimal_baseChange_of_pow_dvd (hϖ : Irreducible ϖ) (W : WeierstrassCurve R)
    (hΔ : W.Δ ≠ 0) (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂) (h₃ : ϖ ^ 3 ∣ W.a₃) (h₄ : ϖ ^ 4 ∣ W.a₄)
    (h₆ : ϖ ^ 6 ∣ W.a₆) : ¬ IsMinimal R (W.baseChange K) := by
  intro hmin
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨c₃, hc₃⟩ := h₃
  obtain ⟨c₄, hc₄⟩ := h₄
  obtain ⟨c₆, hc₆⟩ := h₆
  have hϖ₀ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ.ne_zero
  let C : VariableChange K := ⟨Units.mk0 _ hϖ₀, 0, 0, 0⟩
  -- The scaled equation is the base change of `⟨c₁, c₂, c₃, c₄, c₆⟩`, hence integral.
  have hC : C • W.baseChange K = (⟨c₁, c₂, c₃, c₄, c₆⟩ : WeierstrassCurve R).baseChange K := by
    ext <;> simp [C, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, baseChange, hc₁, hc₂, hc₃, hc₄, hc₆] <;> field_simp
  have : IsIntegral R (C • W.baseChange K) := ⟨⟨_, hC⟩⟩
  have hle := valuation_Δ_le_of_isMinimal_smul R (W₁ := W.baseChange K) C rfl
  rw [variableChange_Δ, map_mul, map_pow] at hle
  have hvΔ : valuation K (maximalIdeal R) (W.baseChange K).Δ ≠ 0 := by
    rw [Valuation.ne_zero_iff, baseChange, map_Δ]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hΔ
  have hv : valuation K (maximalIdeal R) (algebraMap R K ϖ) < 1 :=
    (valuation_lt_one_iff_mem _ _).2 ((mem_maximalIdeal _).2 hϖ.not_isUnit)
  have hv' : 1 < valuation K (maximalIdeal R) ↑(C.u⁻¹) := by
    simp only [C, Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀]
    exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hϖ₀, hv⟩
  have := mul_lt_mul_of_pos_right (one_lt_pow₀ hv' (by norm_num : (12 : ℕ) ≠ 0))
    (pos_iff_ne_zero.2 hvΔ)
  rw [one_mul] at this
  exact (this.trans_le hle).false

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- *The converse of Step 11 of Tate's algorithm.* If the base change of a Weierstrass equation over
{lean}`R` to the fraction field {lean}`K` is not minimal over {lean}`R`, then a translation
$`x \mapsto x + r`, $`y \mapsto y + s x + t` with $`r`, $`s`, $`t \in R` carries it to an equation
with $`\varpi \mid a_1`, $`\varpi^2 \mid a_2`, $`\varpi^3 \mid a_3`, $`\varpi^4 \mid a_4` and
$`\varpi^6 \mid a_6`. -/
theorem exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal (hϖ : Irreducible ϖ)
    (W : WeierstrassCurve R) (h : ¬ IsMinimal R (W.baseChange K)) :
    ∃ r s t : R, ϖ ∣ (VariableChange.mk 1 r s t • W).a₁ ∧
      ϖ ^ 2 ∣ (VariableChange.mk 1 r s t • W).a₂ ∧ ϖ ^ 3 ∣ (VariableChange.mk 1 r s t • W).a₃ ∧
      ϖ ^ 4 ∣ (VariableChange.mk 1 r s t • W).a₄ ∧ ϖ ^ 6 ∣ (VariableChange.mk 1 r s t • W).a₆ := by
  have : IsIntegral R (W.baseChange K) := ⟨⟨W, rfl⟩⟩
  -- Non-minimality provides an integral model `D • W` whose discriminant has larger valuation.
  obtain ⟨D, hD, hlt⟩ : ∃ D : VariableChange K, IsIntegral R (D • W.baseChange K) ∧
      valuation K (maximalIdeal R) (W.baseChange K).Δ <
        valuation K (maximalIdeal R) (D • W.baseChange K).Δ := by
    by_contra! hD
    refine h ⟨⟨by simpa using ‹IsIntegral R (W.baseChange K)›, fun C hC _ ↦ ?_⟩⟩
    have : IsIntegral R (C • W.baseChange K) := hC
    simp only [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral]
    exact hD C hC
  -- So `v (u⁻¹) > 1`, and `u` is the image of an element `u₀` of `R` divisible by `ϖ`.
  rw [variableChange_Δ, map_mul, map_pow] at hlt
  have hu : 1 < valuation K (maximalIdeal R) ↑D.u⁻¹ := by
    by_contra! hu
    exact (mul_le_of_le_one_left' (pow_le_one hu 12)).not_gt hlt
  obtain ⟨u₀, hu₀⟩ : IsLocalization.IsInteger R (D.u : K) := by
    refine (ValuationRing.isInteger_or_isInteger R (D.u : K)).resolve_right fun ⟨w, hw⟩ ↦ ?_
    rw [Units.val_inv_eq_inv_val, ← hw] at hu
    exact (valuation_le_one _ w).not_gt hu
  have hϖu : ϖ ∣ u₀ := by
    rw [← hϖ.valuation_algebraMap_lt_one_iff_dvd (K := K), hu₀]
    rw [Units.val_inv_eq_inv_val, map_inv₀] at hu
    simpa using inv_lt_one_of_one_lt₀ hu
  -- The translation part of `D` is integral, and `W` translated by it has the coefficients
  -- `u₀ⁱ aᵢ'`, where `aᵢ'` are those of the integral model `D • W`.
  obtain ⟨⟨r₀, hr⟩, ⟨s₀, hs⟩, ⟨t₀, ht⟩⟩ :=
    VariableChange.isInteger_r_s_t_of_smul_eq R (W₁ := W.baseChange K) D rfl u₀ hu₀
  have : IsIntegral R (D • W.baseChange K) := hD
  set W' := (D • W.baseChange K).integralModel R
  have hW' : W'.baseChange K = D • W.baseChange K := baseChange_integralModel_eq R _
  have key (i : ℕ) (x y : R) (hxy : algebraMap R K x = algebraMap R K u₀ ^ i * algebraMap R K y) :
      ϖ ^ i ∣ x := by
    rw [← map_pow, ← map_mul] at hxy
    rw [IsFractionRing.injective R K hxy]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hϖu i) _
  have e₁ : algebraMap R K W'.a₁ = (D • W.baseChange K).a₁ := by rw [← hW', baseChange, map_a₁]
  have e₂ : algebraMap R K W'.a₂ = (D • W.baseChange K).a₂ := by rw [← hW', baseChange, map_a₂]
  have e₃ : algebraMap R K W'.a₃ = (D • W.baseChange K).a₃ := by rw [← hW', baseChange, map_a₃]
  have e₄ : algebraMap R K W'.a₄ = (D • W.baseChange K).a₄ := by rw [← hW', baseChange, map_a₄]
  have e₆ : algebraMap R K W'.a₆ = (D • W.baseChange K).a₆ := by rw [← hW', baseChange, map_a₆]
  refine ⟨r₀, s₀, t₀, pow_one ϖ ▸ key 1 _ W'.a₁ ?_, key 2 _ W'.a₂ ?_, key 3 _ W'.a₃ ?_,
    key 4 _ W'.a₄ ?_, key 6 _ W'.a₆ ?_⟩
  all_goals
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, e₁, e₂, e₃, e₄, e₆, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      hu₀, hr, hs, ht, map_add, map_sub, map_mul, map_pow, map_ofNat, inv_one, Units.val_one,
      one_mul, one_pow, Units.val_inv_eq_inv_val]
    field_simp

/-- *Step 11 of Tate's algorithm decides minimality.* A Weierstrass equation over {lean}`R` with
nonzero discriminant is minimal over the fraction field exactly when no change of variables over
{lean}`R` carries it to an equation with $`\varpi \mid a_1`, $`\varpi^2 \mid a_2`,
$`\varpi^3 \mid a_3`, $`\varpi^4 \mid a_4` and $`\varpi^6 \mid a_6`. -/
theorem isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆ (hϖ : Irreducible ϖ)
    (W : WeierstrassCurve R) (hΔ : W.Δ ≠ 0) :
    IsMinimal R (W.baseChange K) ↔ ∀ C : VariableChange R, ¬ (ϖ ∣ (C • W).a₁ ∧
      ϖ ^ 2 ∣ (C • W).a₂ ∧ ϖ ^ 3 ∣ (C • W).a₃ ∧ ϖ ^ 4 ∣ (C • W).a₄ ∧ ϖ ^ 6 ∣ (C • W).a₆) := by
  refine ⟨fun _ C ⟨h₁, h₂, h₃, h₄, h₆⟩ ↦ ?_, fun h ↦ by_contra fun hmin ↦ ?_⟩
  · refine not_isMinimal_baseChange_of_pow_dvd (K := K) hϖ (C • W)
      (by simpa [variableChange_Δ] using hΔ) h₁ h₂ h₃ h₄ h₆ ?_
    rw [← baseChange_smul_baseChange]
    infer_instance
  · obtain ⟨r, s, t, hC⟩ := exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal hϖ W hmin
    exact h _ hC

end WeierstrassCurve

namespace TauCeti

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (ϖ : R)

/-- If the Step 3 test fails ($`\varpi^2 \mid a_6`), the discriminant is divisible by $`\varpi^3`.
The coefficient conditions are those of the Step 2 normal form. -/
theorem _root_.WeierstrassCurve.pow_three_dvd_Δ_of_dvd_b₂_of_dvd_a₃_of_dvd_a₄_of_sq_dvd_a₆
    (hb₂ : ϖ ∣ W.b₂) (h₃ : ϖ ∣ W.a₃) (h₄ : ϖ ∣ W.a₄) (h₆ : ϖ ^ 2 ∣ W.a₆) :
    ϖ ^ 3 ∣ W.Δ := by
  have h₆one : ϖ ∣ W.a₆ := (dvd_pow_self ϖ (by decide : 2 ≠ 0)).trans h₆
  have hb₈ : ϖ ^ 2 ∣ W.b₈ :=
    (W.dvd_b₄_and_dvd_b₆_and_sq_dvd_b₈_of_dvd_b₂_of_dvd_a₃_of_dvd_a₄_of_dvd_a₆
      ϖ hb₂ h₃ h₄ h₆one).2.2
  obtain ⟨B₂, hB₂⟩ := hb₂
  obtain ⟨A₃, hA₃⟩ := h₃
  obtain ⟨A₄, hA₄⟩ := h₄
  obtain ⟨A₆, hA₆⟩ := h₆
  have hB₄ : W.b₄ = ϖ * (W.a₁ * A₃ + 2 * A₄) := by
    rw [WeierstrassCurve.b₄, hA₃, hA₄]; ring
  have hB₆ : W.b₆ = ϖ ^ 2 * (A₃ ^ 2 + 4 * A₆) := by
    rw [WeierstrassCurve.b₆, hA₃, hA₆]; ring
  obtain ⟨B₈, hB₈⟩ := hb₈
  refine ⟨-ϖ * B₂ ^ 2 * B₈ - 8 * (W.a₁ * A₃ + 2 * A₄) ^ 3 -
    27 * ϖ * (A₃ ^ 2 + 4 * A₆) ^ 2 +
    9 * ϖ * B₂ * (W.a₁ * A₃ + 2 * A₄) * (A₃ ^ 2 + 4 * A₆), ?_⟩
  rw [WeierstrassCurve.Δ, hB₂, hB₄, hB₆, hB₈]
  ring

/-- From $`4 b_8 = b_2 b_6 - b_4^2`: if $`b_2 = \varpi B_2`, $`b_6 = \varpi^2 B_6` and
$`b_8 = \varpi^3 B_8`, then $`b_4^2 = \varpi^3 (B_2 B_6 - 4 B_8)`. -/
theorem _root_.WeierstrassCurve.b₄_sq_eq_pow_three_mul {B₂ B₆ B₈ : R}
    (hB₂ : W.b₂ = ϖ * B₂) (hB₆ : W.b₆ = ϖ ^ 2 * B₆) (hB₈ : W.b₈ = ϖ ^ 3 * B₈) :
    W.b₄ ^ 2 = ϖ ^ 3 * (B₂ * B₆ - 4 * B₈) := by
  have heq : W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ := by
    linear_combination W.b_relation
  rw [heq, hB₂, hB₆, hB₈]
  ring

/-- At Step 4, the failed $`b_8` test forces $`\varpi \mid b_4` for a prime {lean}`ϖ`. No domain
hypothesis is needed. -/
theorem _root_.WeierstrassCurve.dvd_b₄_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈
    (hϖ : Prime ϖ) (hb₂ : ϖ ∣ W.b₂) (hb₆ : ϖ ^ 2 ∣ W.b₆) (hb₈ : ϖ ^ 3 ∣ W.b₈) :
    ϖ ∣ W.b₄ := by
  obtain ⟨B₂, hB₂⟩ := hb₂
  obtain ⟨B₆, hB₆⟩ := hb₆
  obtain ⟨B₈, hB₈⟩ := hb₈
  exact hϖ.dvd_of_dvd_pow (n := 2)
    ⟨ϖ ^ 2 * (B₂ * B₆ - 4 * B₈), by rw [W.b₄_sq_eq_pow_three_mul ϖ hB₂ hB₆ hB₈]; ring⟩

/-- At Step 4, the failed $`b_8` test forces $`\varpi^2 \mid b_4` from
$`4 b_8 = b_2 b_6 - b_4^2`. No restriction on the residue characteristic is needed. -/
theorem _root_.WeierstrassCurve.sq_dvd_b₄_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈
    [IsDomain R]
    (hϖ : Prime ϖ) (hb₂ : ϖ ∣ W.b₂) (hb₆ : ϖ ^ 2 ∣ W.b₆)
    (hb₈ : ϖ ^ 3 ∣ W.b₈) : ϖ ^ 2 ∣ W.b₄ := by
  obtain ⟨B₄, hB₄⟩ := W.dvd_b₄_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈ ϖ hϖ hb₂ hb₆ hb₈
  have hsq : ϖ ^ 3 ∣ W.b₄ ^ 2 := by
    obtain ⟨B₂, hB₂⟩ := hb₂
    obtain ⟨B₆, hB₆⟩ := hb₆
    obtain ⟨B₈, hB₈⟩ := hb₈
    exact ⟨_, W.b₄_sq_eq_pow_three_mul ϖ hB₂ hB₆ hB₈⟩
  have hB₄sq : ϖ ∣ B₄ ^ 2 := by
    rw [hB₄, mul_pow] at hsq
    rw [pow_succ ϖ 2] at hsq
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hϖ.ne_zero)).1 hsq
  obtain ⟨C₄, hC₄⟩ := hϖ.dvd_of_dvd_pow hB₄sq
  exact ⟨C₄, by rw [hB₄, hC₄]; ring⟩

/-- If the Step 4 test fails ($`\varpi^3 \mid b_8`), then $`\varpi^4` divides the discriminant.
The $`\varpi^2 \mid b_6` hypothesis already follows from the failed Step 3 test. -/
theorem _root_.WeierstrassCurve.pow_four_dvd_Δ_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈
    (hϖ : Prime ϖ) (hb₂ : ϖ ∣ W.b₂) (hb₆ : ϖ ^ 2 ∣ W.b₆)
    (hb₈ : ϖ ^ 3 ∣ W.b₈) : ϖ ^ 4 ∣ W.Δ := by
  obtain ⟨B₄, hB₄⟩ := W.dvd_b₄_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈ ϖ hϖ hb₂ hb₆ hb₈
  obtain ⟨B₂, hB₂⟩ := hb₂
  obtain ⟨B₆, hB₆⟩ := hb₆
  obtain ⟨B₈, hB₈⟩ := hb₈
  have hsq := W.b₄_sq_eq_pow_three_mul ϖ hB₂ hB₆ hB₈
  refine ⟨-ϖ * B₂ ^ 2 * B₈ - 8 * B₄ * (B₂ * B₆ - 4 * B₈) - 27 * B₆ ^ 2 +
    9 * B₂ * B₄ * B₆, ?_⟩
  have hb₄₃ : W.b₄ ^ 3 = ϖ ^ 4 * (B₄ * (B₂ * B₆ - 4 * B₈)) := by
    rw [pow_succ, hsq, hB₄]
    ring
  rw [WeierstrassCurve.Δ, hb₄₃, hB₂, hB₄, hB₆, hB₈]
  ring

/-- If the Step 5 test also fails ($`\varpi^3 \mid b_6`), then $`\varpi^5` divides the discriminant.
This is the discriminant bound at the entry to Step 6, before its normalising change of
variables. -/
theorem _root_.WeierstrassCurve.pow_five_dvd_Δ_of_dvd_b₂_of_pow_three_dvd_b₆_of_pow_three_dvd_b₈
    [IsDomain R] (hϖ : Prime ϖ) (hb₂ : ϖ ∣ W.b₂) (hb₆ : ϖ ^ 3 ∣ W.b₆)
    (hb₈ : ϖ ^ 3 ∣ W.b₈) : ϖ ^ 5 ∣ W.Δ := by
  have hb₆two : ϖ ^ 2 ∣ W.b₆ :=
    (pow_dvd_pow ϖ (by decide : 2 ≤ 3)).trans hb₆
  have hb₄ := W.sq_dvd_b₄_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈ ϖ hϖ hb₂ hb₆two hb₈
  obtain ⟨B₂, hB₂⟩ := hb₂
  obtain ⟨B₄, hB₄⟩ := hb₄
  obtain ⟨B₆, hB₆⟩ := hb₆
  obtain ⟨B₈, hB₈⟩ := hb₈
  refine ⟨-B₂ ^ 2 * B₈ - 8 * ϖ * B₄ ^ 3 - 27 * ϖ * B₆ ^ 2 +
    9 * ϖ * B₂ * B₄ * B₆, ?_⟩
  rw [WeierstrassCurve.Δ, hB₂, hB₄, hB₆, hB₈]
  ring

end TauCeti

end
