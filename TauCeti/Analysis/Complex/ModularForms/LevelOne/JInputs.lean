/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.Analysis.Contour.Residue.Quotient
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.NumberTheory.ModularForms.EllipticPoints
public import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import scripts.DocRoles

set_option doc.verso true

/-!
# The level-one modular invariant

The classical modular invariant is the quotient $`E_4^3 / \Delta`.  The denominator has no zeros in
the upper half-plane, so the quotient is holomorphic there.  Its weight is zero: the weight
factors of its numerator and denominator cancel under the modular group.  The identity
$`j - 1728 = E_6^2 / \Delta` identifies the fibres above $`0` and $`1728` with the zero loci of
$`E_4` and $`E_6`, respectively.

At the two elliptic points $`\rho = e^{2\pi i/3}` and $`i` the orders are exact: $`E_4` vanishes at
$`\rho` and $`E_6` at $`i`, both to order one, so {forward (full := TauCeti.ModularForm.j)}`j`
vanishes to order $`3` at $`\rho` and $`j - 1728` to order $`2` at $`i`. These are the ramification
data of {forward (full := TauCeti.ModularForm.j)}`j` over the elliptic points. Orders are read in
the coordinate of $`\mathbb{C}`, as the analytic order of the composite with
{name (full := UpperHalfPlane.ofComplex)}`ofComplex`.

At the cusp {forward (full := TauCeti.ModularForm.j)}`j` has a simple pole. In the coordinate
$`q = e^{2\pi i \tau}` the product $`q j` is holomorphic, and its $`q`-expansion is pinned down by
$`q j \cdot \Delta = q E_4^3`; dividing by $`q` gives the $`q`-expansion of
{forward (full := TauCeti.ModularForm.j)}`j`, which begins $`j = q^{-1} + 744 + 196884 q + \cdots`.
The same coefficients form the Laurent $`q`-expansion of
{forward (full := TauCeti.ModularForm.j)}`j` at $`i\infty`, a Laurent series of order $`-1`.

## Implementation notes

The vanishing comes from the stabilizers: $`S` fixes $`i` and $`S \cdot T` fixes $`\rho`, with
automorphy factors $`i^k` and $`(\rho + 1)^k` in weight $`k`, so a form invariant under $`S`
vanishes at $`i` unless $`4 \mid k`, and one invariant under $`S \cdot T` vanishes at $`\rho` unless
$`6 \mid k` ({module}`TauCeti.NumberTheory.ModularForms.EllipticPoints`); in particular $`E_6`
vanishes at $`i` and $`E_4` at $`\rho`. That the zeros are simple comes from Ramanujan's formulas
$`D E_4 = (E_2 E_4 - E_6) / 3` and $`D E_6 = (E_2 E_6 - E_4^2) / 2` (Mathlib's
{name}`Derivative.normalizedDerivOfComplex_E₄` and {name}`Derivative.normalizedDerivOfComplex_E₆`):
at a zero of $`E_4` the derivative is $`-E_6 / 3`, and at a zero of $`E_6` it is $`-E_4^2 / 2`,
neither of which vanishes because $`\Delta = (E_4^3 - E_6^2) / 1728` has no zeros.

## Main results

* {forward}`TauCeti.ModularForm.j`, {forward}`TauCeti.ModularForm.j_smul`,
  {forward}`TauCeti.ModularForm.j_smul_SL2Z`, {forward}`TauCeti.ModularForm.j_sub_1728`: the
  invariant, its modular invariance, and the identity $`j - 1728 = E_6^2 / \Delta`.
* {forward}`TauCeti.ModularForm.E₄_ρ`, {forward}`TauCeti.ModularForm.E₆_I`: the elliptic zeros of
  $`E_4` and $`E_6`.
* {forward}`TauCeti.ModularForm.j_ρ`, {forward}`TauCeti.ModularForm.j_I`: $`j \rho = 0` and
  {forward_lean (ns := TauCeti.ModularForm)}`j i = 1728`.
* {forward}`TauCeti.ModularForm.analyticOrderAt_j_comp_ofComplex_ρ`:
  {forward (full := TauCeti.ModularForm.j)}`j` vanishes to order $`3` at $`\rho`.
* {forward}`TauCeti.ModularForm.analyticOrderAt_j_sub_1728_comp_ofComplex_I`: $`j - 1728` vanishes
  to order $`2` at $`i`.
* {forward}`TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty`,
  {forward}`TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j`: $`q j \to 1` at $`i\infty`,
  and $`q j` is analytic in $`q` at the cusp.
* {forward}`TauCeti.ModularForm.infinite_range_j`: {forward (full := TauCeti.ModularForm.j)}`j`
  takes infinitely many values.
* {forward}`TauCeti.ModularForm.meromorphicAt_cuspFunction_j`,
  {forward}`TauCeti.ModularForm.meromorphicOrderAt_cuspFunction_j`:
  {forward (full := TauCeti.ModularForm.j)}`j` is meromorphic in its width-one q-coordinate, with a
  simple pole at zero.
* {forward}`TauCeti.ModularForm.hasSum_j_sub_inv_qParam`: the $`q`-expansion
  $`j = q^{-1} + \sum_m c_{m+1} q^m`, with $`c_m` the coefficients of $`q j`.
* {forward}`TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_one`,
  {forward}`TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_two`: the coefficients $`744` and
  $`196884`.
* {forward}`TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast`,
  {forward}`TauCeti.ModularForm.exists_laurentQExpansion_j_coeff_eq_intCast`,
  {forward}`TauCeti.ModularForm.laurentQExpansion_j_mem_map_rangeS`: these coefficients are
  integers, so the Laurent $`q`-expansion of {forward (full := TauCeti.ModularForm.j)}`j` lifts
  along any ring homomorphism to $`\mathbb{C}`.
* {forward}`TauCeti.ModularForm.j_J_smul`:
  $`j(-\operatorname{conj}(\tau)) = \operatorname{conj}(j(\tau))`, from the integrality of these
  coefficients; hence $`j \tau` is real whenever $`2 \operatorname{Re}(\tau)` is an integer
  ({forward}`TauCeti.ModularForm.im_j_eq_zero_of_two_mul_re_eq_intCast`).
* {forward}`TauCeti.ModularForm.laurentQExpansion_j`,
  {forward}`TauCeti.ModularForm.orderTop_laurentQExpansion_j` and
  {forward}`TauCeti.ModularForm.order_laurentQExpansion_j`: the Laurent $`q`-expansion of
  {forward (full := TauCeti.ModularForm.j)}`j`, of order $`-1` and leading coefficient $`1`
  ({forward}`TauCeti.ModularForm.leadingCoeff_laurentQExpansion_j`); its first coefficients are
  {forward}`TauCeti.ModularForm.laurentQExpansion_j_coeff_neg_one`,
  {forward}`TauCeti.ModularForm.laurentQExpansion_j_coeff_zero` and
  {forward}`TauCeti.ModularForm.laurentQExpansion_j_coeff_one`.

## References

* J.-P. Serre, _A Course in Arithmetic_, VII.3 — the normalization of
  {forward (full := TauCeti.ModularForm.j)}`j` and the discriminant identity; the orders of $`E_4`,
  $`E_6` and {forward (full := TauCeti.ModularForm.j)}`j` at the elliptic points; VII.4 — the
  expansion $`j = q^{-1} + 744 + 196884 q + \cdots`.
* D. Zagier, _Elliptic modular forms and their applications_, in _The 1-2-3 of Modular Forms_,
  §5.2 — Ramanujan's differential equations for $`E_2`, $`E_4`, $`E_6`.
-/

public noncomputable section

open UpperHalfPlane MatrixGroups ModularForm Matrix.SpecialLinearGroup Filter Topology Function Set
open _root_.UpperHalfPlane (I)
open scoped Manifold MatrixGroups

namespace TauCeti.ModularForm

/-- The normalized modular invariant $`j = E_4^3 / \Delta` on the upper half-plane. -/
def j (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

-- A simp attribute here would make the `j_smul` and fibre simp lemmas fail `simpNF`.
theorem j_apply (z : ℍ) : j z = E₄ z ^ 3 / discriminant z := by rfl

/-- The modular invariant is holomorphic on the upper half-plane. -/
theorem j_mdifferentiable : MDiff j := by
  exact (ModularForm.holo' E₄).pow 3 |>.div (CuspForm.discriminant.holo') discriminant_ne_zero

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.
/-- The weight factors cancel, so {name}`j` is invariant under the action of
$`\operatorname{SL}_2(\mathbb{Z})` on the upper half-plane: $`j(\gamma \tau) = j(\tau)`. -/
theorem j_smul_SL2Z (γ : SL(2, ℤ)) (z : ℍ) : j (γ • z) = j z := by
  have hγ : mapGL ℝ γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨γ, rfl⟩
  have hE : (⇑(E₄.pow 3) ∣[(12 : ℤ)] (mapGL ℝ γ)) = ⇑(E₄.pow 3) := by
    simpa using SlashInvariantForm.slash_action_eqn (E₄.pow 3) _ hγ
  have hΔ : (⇑CuspForm.discriminant ∣[(12 : ℤ)] (mapGL ℝ γ)) =
      ⇑CuspForm.discriminant := by
    simpa using SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ hγ
  have h : (⇑(E₄.pow 3) / ⇑CuspForm.discriminant) ∣[(12 : ℤ) - 12] γ =
      ⇑(E₄.pow 3) / ⇑CuspForm.discriminant := by
    rw [div_slash_SL2]
    -- The `SL₂` slash action uses `mapGL ℝ γ` definitionally, as in `hE` and `hΔ`.
    change (⇑(E₄.pow 3) ∣[(12 : ℤ)] (mapGL ℝ γ)) /
      (⇑CuspForm.discriminant ∣[(12 : ℤ)] (mapGL ℝ γ)) = _
    rw [hE, hΔ]
  have hpow (w : ℍ) : (E₄.pow 3) w = E₄ w ^ 3 := by
    exact congrFun (ModularForm.coe_pow E₄ 3) w
  simpa [SL_slash_apply, j, hpow] using congrFun h z

/-- The weight factors cancel, so {name}`j` is invariant under $`\operatorname{SL}_2(\mathbb{Z})`,
acting through $`\operatorname{SL}_2(\mathbb{R})`. -/
@[simp]
theorem j_smul (γ : SL(2, ℤ)) (z : ℍ) :
    j ((map (Int.castRingHom ℝ) γ) • z) = j z := by
  rw [map_intCastRingHom_smul]
  exact j_smul_SL2Z γ z

/-- The identity $`j - 1728 = E_6^2 / \Delta`. -/
theorem j_sub_1728 (z : ℍ) : j z - 1728 = E₆ z ^ 2 / discriminant z := by
  have hΔ : (1728 : ℂ) * discriminant z = E₄ z ^ 3 - E₆ z ^ 2 := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [j_apply]
  field_simp [discriminant_ne_zero z]
  linear_combination -hΔ

/-- The zero fibre of {name}`j` is exactly the zero locus of {name}`E₄`. -/
@[simp]
theorem j_eq_zero_iff (z : ℍ) : j z = 0 ↔ E₄ z = 0 := by
  simp [j_apply, discriminant_ne_zero z]

/-- The fibre of {name}`j` above $`1728` is exactly the zero locus of {name}`E₆`. -/
@[simp]
theorem j_eq_1728_iff (z : ℍ) : j z = 1728 ↔ E₆ z = 0 := by
  rw [← sub_eq_zero, j_sub_1728]
  simp [discriminant_ne_zero z]

/-! ### The elliptic points -/

open _root_.ModularGroup

/-- {name}`E₄` vanishes at {name}`ρ`. -/
@[simp]
theorem E₄_ρ : E₄ ρ = 0 :=
  apply_ρ_eq_zero_of_not_dvd (Γ := 𝒮ℒ) ⟨S * T, rfl⟩ E₄ (by decide)

/-- {name}`E₆` vanishes at $`i`. -/
@[simp]
theorem E₆_I : E₆ I = 0 :=
  apply_I_eq_zero_of_not_dvd (Γ := 𝒮ℒ) ⟨S, rfl⟩ E₆ (by decide)

/-- {name}`E₆` does not vanish at {name}`ρ`. -/
theorem E₆_ρ_ne_zero : E₆ ρ ≠ 0 := by
  intro h
  have hΔ := discriminant_eq_E₄_cube_sub_E₆_sq ρ
  simp [E₄_ρ, h, discriminant_ne_zero] at hΔ

/-- {name}`E₄` does not vanish at $`i`. -/
theorem E₄_I_ne_zero : E₄ I ≠ 0 := by
  intro h
  have hΔ := discriminant_eq_E₄_cube_sub_E₆_sq I
  simp [E₆_I, h, discriminant_ne_zero] at hΔ

/-- The value {lean}`j ρ = 0`. -/
@[simp]
theorem j_ρ : j ρ = 0 := by
  simp

/-- The value {forward_lean}`j i = 1728`. -/
@[simp]
theorem j_I : j I = 1728 := by
  simp

/-- {name}`E₄` has a simple zero at {name}`ρ`. -/
@[simp]
theorem analyticOrderAt_E₄_comp_ofComplex_ρ :
    analyticOrderAt (E₄ ∘ ofComplex) (ρ : ℂ) = 1 := by
  refine (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo E₄) ρ.im_pos)
    |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simp [ofComplex_apply]) fun h ↦ E₆_ρ_ne_zero ?_
  have hD := congrFun Derivative.normalizedDerivOfComplex_E₄ ρ
  rw [Derivative.normalizedDerivOfComplex, h, mul_zero] at hD
  simpa using hD

/-- {name}`E₆` has a simple zero at $`i`. -/
@[simp]
theorem analyticOrderAt_E₆_comp_ofComplex_I :
    analyticOrderAt (E₆ ∘ ofComplex) Complex.I = 1 := by
  rw [← coe_I]
  refine (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo E₆) I.im_pos)
    |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by rw [Function.comp_apply, ofComplex_apply]; exact E₆_I) fun h ↦ E₄_I_ne_zero ?_
  have hD := congrFun Derivative.normalizedDerivOfComplex_E₆ I
  rw [Derivative.normalizedDerivOfComplex, h, mul_zero] at hD
  simpa using hD

/-- The order of $`f^n / \Delta` is {lean}`n` times the order of {lean}`f`, as $`\Delta` has no
zeros. -/
private lemma analyticOrderAt_pow_div_discriminant {f : ℍ → ℂ} (hf : MDiff f) (n : ℕ)
    (z : ℍ) :
    analyticOrderAt (fun w ↦ f (ofComplex w) ^ n / discriminant (ofComplex w)) z =
      n • analyticOrderAt (f ∘ ofComplex) z := by
  have hf' := UpperHalfPlane.analyticAt_comp_ofComplex hf z.im_pos
  have hΔ : (discriminant ∘ ofComplex) (z : ℂ) ≠ 0 := by
    simpa [ofComplex_apply] using discriminant_ne_zero z
  have hΔinv : AnalyticAt ℂ (discriminant ∘ ofComplex)⁻¹ z :=
    (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo CuspForm.discriminant)
      z.im_pos).inv hΔ
  have heq : (fun w ↦ f (ofComplex w) ^ n / discriminant (ofComplex w)) =
      (f ∘ ofComplex) ^ n * (discriminant ∘ ofComplex)⁻¹ := by
    funext w
    simp [div_eq_mul_inv]
  rw [heq, analyticOrderAt_mul (hf'.pow n) hΔinv, analyticOrderAt_pow hf',
    hΔinv.analyticOrderAt_eq_zero.mpr (inv_ne_zero hΔ), add_zero]

/-- The modular invariant vanishes to order exactly $`3` at the elliptic point {name}`ρ`. -/
@[simp]
theorem analyticOrderAt_j_comp_ofComplex_ρ : analyticOrderAt (j ∘ ofComplex) (ρ : ℂ) = 3 := by
  have heq : j ∘ ofComplex = fun w ↦ E₄ (ofComplex w) ^ 3 / discriminant (ofComplex w) := by
    funext w
    simp [j_apply]
  rw [heq, analyticOrderAt_pow_div_discriminant (ModularFormClass.holo E₄),
    analyticOrderAt_E₄_comp_ofComplex_ρ]
  simp

/-- The function $`j - 1728` vanishes to order exactly $`2` at the elliptic point $`i`. -/
@[simp]
theorem analyticOrderAt_j_sub_1728_comp_ofComplex_I :
    analyticOrderAt ((j - 1728) ∘ ofComplex) Complex.I = 2 := by
  have heq : (j - 1728) ∘ ofComplex =
      fun w ↦ E₆ (ofComplex w) ^ 2 / discriminant (ofComplex w) := by
    funext w
    simp [j_sub_1728]
  rw [heq, ← coe_I, analyticOrderAt_pow_div_discriminant (ModularFormClass.holo E₆), coe_I,
    analyticOrderAt_E₆_comp_ofComplex_I]
  simp

/-! ### The $`q`-expansion

{forward}`j` has a simple pole at the cusp, so its expansion is that of the holomorphic function
$`q j`, divided by $`q`. Writing $`q = e^{2\pi i \tau}`, the expansion begins
$`j = q^{-1} + 744 + 196884 q + \cdots`. -/

local notation "𝕢" => Function.Periodic.qParam

/-- The modular invariant is $`1`-periodic, read on $`\mathbb{C}` through {name}`ofComplex`. -/
theorem periodic_j_comp_ofComplex : Function.Periodic (j ∘ ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    have hE := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ τ one_mem_strictPeriods_SL
    have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
      one_mem_strictPeriods_SL
    rw [CuspForm.coe_discriminant] at hΔ
    rw [j_apply, j_apply, hE, hΔ]

/-- The function $`q j` is $`1`-periodic, read on $`\mathbb{C}` through {name}`ofComplex`. -/
theorem periodic_qParam_mul_j_comp_ofComplex :
    Function.Periodic ((fun τ : ℍ ↦ 𝕢 1 τ * j τ) ∘ ofComplex) 1 := by
  simpa using (TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex).mul
    periodic_j_comp_ofComplex

/-- The function $`q j` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_qParam_mul_j : MDiff (fun τ : ℍ ↦ 𝕢 1 τ * j τ) :=
  (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul
    j_mdifferentiable

/-- The pole of {name}`j` at the cusp is simple with leading coefficient $`1`: $`q j \to 1` at
$`i\infty`.
-/
theorem tendsto_qParam_mul_j_atImInfty :
    Tendsto (fun τ : ℍ ↦ 𝕢 1 τ * j τ) atImInfty (𝓝 1) := by
  have h := ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).pow 3).div
    tendsto_discriminant_div_qParam_atImInfty one_ne_zero
  simp only [one_pow, div_one] at h
  refine h.congr fun τ ↦ ?_
  simp only [Pi.div_apply, j_apply]
  field_simp [Function.Periodic.qParam_ne_zero, discriminant_ne_zero]

/-- The function $`q j` is bounded at $`i\infty`. -/
theorem isBoundedAtImInfty_qParam_mul_j : IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ * j τ) :=
  tendsto_qParam_mul_j_atImInfty.isBigO_one ℝ

/-- The modular invariant takes infinitely many values: $`q j \to 1` at $`i\infty` while $`q \to 0`,
so {name}`j` is unbounded. -/
theorem infinite_range_j : (Set.range j).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.isBounded.exists_norm_le
  have h0 : Tendsto (fun τ : ℍ ↦ 𝕢 1 τ * j τ) atImInfty (𝓝 0) :=
    squeeze_zero_norm (a := fun τ : ℍ ↦ ‖𝕢 1 τ‖ * B) (fun τ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _ ⟨τ, rfl⟩) (norm_nonneg _))
      (by simpa using (qParam_tendsto_atImInfty one_pos).norm.mul_const B)
  exact one_ne_zero (tendsto_nhds_unique tendsto_qParam_mul_j_atImInfty h0)

/-- The cusp function of $`q j` is analytic at $`q = 0`, so {name}`j`, read in the coordinate $`q`,
is meromorphic at the cusp. -/
theorem analyticAt_cuspFunction_qParam_mul_j :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)) 0 :=
  analyticAt_cuspFunction_zero one_pos periodic_qParam_mul_j_comp_ofComplex
    mdifferentiable_qParam_mul_j isBoundedAtImInfty_qParam_mul_j

/-- The $`q`-expansion of $`q j` converges to $`q j` on the whole upper half-plane. -/
theorem hasSum_qExpansion_qParam_mul_j (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff m • 𝕢 1 τ ^ m)
      (𝕢 1 τ * j τ) :=
  hasSum_qExpansion one_pos periodic_qParam_mul_j_comp_ofComplex mdifferentiable_qParam_mul_j
    isBoundedAtImInfty_qParam_mul_j τ

/-- The $`q`-expansion of $`q j` is determined by $`q j \cdot \Delta = q E_4^3`: its product with
the expansion of $`\Delta` is $`X` times the cube of the expansion of {name}`E₄`. -/
theorem qExpansion_qParam_mul_j_mul_qExpansion_discriminant :
    qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ) * qExpansion 1 discriminant =
      PowerSeries.X * qExpansion 1 E₄ ^ 3 := by
  have hΔ := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hE := ModularFormClass.analyticAt_cuspFunction_zero (E₄.pow 3) one_pos
    one_mem_strictPeriods_SL
  have hq := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1
  have hfun : (fun τ : ℍ ↦ 𝕢 1 τ * j τ) * ⇑CuspForm.discriminant =
      (fun τ : ℍ ↦ 𝕢 1 τ) * ⇑(E₄.pow 3) := by
    rw [ModularForm.coe_pow]
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply, CuspForm.coe_discriminant, j_apply]
    field_simp [discriminant_ne_zero]
  rw [← CuspForm.coe_discriminant, ← qExpansion_mul analyticAt_cuspFunction_qParam_mul_j hΔ,
    hfun, qExpansion_mul hq hE, TauCeti.UpperHalfPlane.qExpansion_qParam one_pos,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-- The coefficient of $`q^{n+1}` in $`q j \cdot \Delta = q E_4^3`, as an identity of power-series
coefficients. -/
private lemma coeff_succ_qExpansion_qParam_mul_j_mul (n : ℕ) :
    (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ) * qExpansion 1 discriminant).coeff (n + 1) =
      (qExpansion 1 E₄ ^ 3).coeff n := by
  rw [qExpansion_qParam_mul_j_mul_qExpansion_discriminant, PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of $`q j` is $`1`: the leading term of {name}`j` is $`q^{-1}`. -/
theorem qExpansion_qParam_mul_j_coeff_zero :
    (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff 0 = 1 := by
  have h := coeff_succ_qExpansion_qParam_mul_j_mul 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  simpa [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, discriminant_qExpansion_coeff_zero,
    discriminant_qExpansion_coeff_one] using h

/-- The analytic cusp function of $`q j` takes the value $`1` at zero. -/
@[simp]
theorem cuspFunction_qParam_mul_j_zero :
    cuspFunction 1 (fun τ : ℍ ↦ Periodic.qParam 1 τ * j τ) 0 = 1 := by
  simpa [UpperHalfPlane.qExpansion_coeff] using qExpansion_qParam_mul_j_coeff_zero

/-- In a punctured neighbourhood of zero, {name}`j` in its width-one q-coordinate is the
analytic cusp function of $`q j` divided by $`q`. -/
theorem cuspFunction_j_eventuallyEq :
    cuspFunction 1 j =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction 1 (fun τ : ℍ ↦ Periodic.qParam 1 τ * j τ) q / q := by
  filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq one_pos 1 j,
    self_mem_nhdsWithin] with q h₁ hq
  simp only [pow_one] at h₁
  rw [h₁, mul_div_cancel_left₀ _ hq]

/-- The modular invariant is meromorphic at zero in its width-one q-coordinate. -/
theorem meromorphicAt_cuspFunction_j : _root_.MeromorphicAt (cuspFunction 1 j) 0 :=
  (analyticAt_cuspFunction_qParam_mul_j.meromorphicAt.div analyticAt_id.meromorphicAt).congr
    cuspFunction_j_eventuallyEq.symm

/-- The modular invariant has order exactly $`-1` at zero in its width-one q-coordinate. -/
@[simp]
theorem meromorphicOrderAt_cuspFunction_j :
    _root_.meromorphicOrderAt (cuspFunction 1 j) 0 = -1 := by
  rw [_root_.meromorphicOrderAt_congr cuspFunction_j_eventuallyEq]
  exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one
    analyticAt_cuspFunction_qParam_mul_j
    (by rw [cuspFunction_qParam_mul_j_zero]; exact one_ne_zero)
    (h := id) analyticAt_id rfl (by simp)

/-- {name}`qExpansion_qParam_mul_j_coeff_zero` in the
{name (full := PowerSeries.constantCoeff)}`constantCoeff` form {tactic}`simp` normalizes to. -/
private lemma constantCoeff_qExpansion_qParam_mul_j :
    PowerSeries.constantCoeff (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, qExpansion_qParam_mul_j_coeff_zero]

/-- The $`q`-coefficient of $`q j` is $`744`, the constant term of {name}`j`. -/
theorem qExpansion_qParam_mul_j_coeff_one :
    (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff 1 = 744 := by
  have h := coeff_succ_qExpansion_qParam_mul_j_mul 1
  simp [constantCoeff_qExpansion_qParam_mul_j, pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ, discriminant_qExpansion_coeff_zero,
    discriminant_qExpansion_coeff_one, discriminant_qExpansion_coeff_two, E₄_qExpansion_coeff_one,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  linear_combination h

/-- The $`q^2`-coefficient of $`q j` is $`196884`, the coefficient of $`q` in {name}`j`. -/
theorem qExpansion_qParam_mul_j_coeff_two :
    (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff 2 = 196884 := by
  have h := coeff_succ_qExpansion_qParam_mul_j_mul 2
  simp [constantCoeff_qExpansion_qParam_mul_j, qExpansion_qParam_mul_j_coeff_one, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, discriminant_qExpansion_coeff_zero,
    discriminant_qExpansion_coeff_one, discriminant_qExpansion_coeff_two,
    discriminant_qExpansion_coeff_three, E₄_qExpansion_coeff_one, E₄_qExpansion_coeff_two,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  linear_combination h

/-- *The $`q`-expansion of {name}`j`.* For every {lean}`τ` in the upper half-plane,
$`j(\tau) - q^{-1} = \sum_m c_{m+1} q^m`, where $`c_m` are the $`q`-expansion coefficients of
$`q j`; thus $`j = q^{-1} + 744 + 196884 q + \cdots`. -/
theorem hasSum_j_sub_inv_qParam (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff (m + 1) • 𝕢 1 τ ^ m)
      (j τ - (𝕢 1 τ)⁻¹) := by
  have hq : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have h := ((hasSum_nat_add_iff' 1).mpr (hasSum_qExpansion_qParam_mul_j τ)).mul_left
    (𝕢 1 τ)⁻¹
  convert h using 1
  · funext m
    simp only [smul_eq_mul, pow_succ]
    field_simp
  · simp only [Finset.range_one, Finset.sum_singleton, qExpansion_qParam_mul_j_coeff_zero,
      pow_zero, smul_eq_mul, mul_one]
    field_simp

/-- The constant term of {name}`j` is $`744`: $`j - q^{-1} \to 744` at $`i\infty`. -/
theorem tendsto_j_sub_inv_qParam_atImInfty :
    Tendsto (fun τ : ℍ ↦ j τ - (𝕢 1 τ)⁻¹) atImInfty (𝓝 744) := by
  simpa [qExpansion_qParam_mul_j_coeff_one] using
    tendsto_atImInfty_of_hasSum_qExpansion one_pos hasSum_j_sub_inv_qParam

/-- The Laurent $`q`-expansion of {name}`j` is $`q^{-1}` times the $`q`-expansion of $`q j`. -/
theorem laurentQExpansion_j :
    UpperHalfPlane.laurentQExpansion 1 j =
      HahnSeries.single (-1) 1 * (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ) : LaurentSeries ℂ) := by
  simpa using UpperHalfPlane.laurentQExpansion_eq one_pos meromorphicAt_cuspFunction_j (k := 1)
    (by simp)

/-- The Laurent $`q`-expansion of {name}`j` has order $`-1`: {name}`j` has a simple pole at
$`i\infty`. -/
@[simp]
theorem orderTop_laurentQExpansion_j : (UpperHalfPlane.laurentQExpansion 1 j).orderTop = -1 := by
  rw [UpperHalfPlane.orderTop_laurentQExpansion meromorphicAt_cuspFunction_j,
    meromorphicOrderAt_cuspFunction_j]

/-- The Laurent $`q`-coefficients of {name}`j` are those of $`q j`, shifted down by one. -/
theorem laurentQExpansion_j_coeff_natCast_sub_one (n : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 j).coeff ((n : ℤ) - 1) =
      (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff n := by
  simpa using UpperHalfPlane.laurentQExpansion_coeff_natCast_sub one_pos
    meromorphicAt_cuspFunction_j (k := 1) (by simp) n

/-- The leading Laurent $`q`-coefficient of {name}`j` is $`1`, the coefficient of $`q^{-1}`. -/
@[simp]
theorem laurentQExpansion_j_coeff_neg_one :
    (UpperHalfPlane.laurentQExpansion 1 j).coeff (-1) = 1 := by
  simpa [constantCoeff_qExpansion_qParam_mul_j] using laurentQExpansion_j_coeff_natCast_sub_one 0

/-- The Laurent $`q`-expansion of {name}`j` has order $`-1`. -/
@[simp]
theorem order_laurentQExpansion_j : (UpperHalfPlane.laurentQExpansion 1 j).order = -1 := by
  have hne : UpperHalfPlane.laurentQExpansion 1 j ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, orderTop_laurentQExpansion_j]
    exact WithTop.coe_ne_top
  exact WithTop.coe_injective (by
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, orderTop_laurentQExpansion_j]
    norm_num)

/-- The Laurent $`q`-expansion of {name}`j` has leading coefficient $`1`. -/
@[simp]
theorem leadingCoeff_laurentQExpansion_j :
    (UpperHalfPlane.laurentQExpansion 1 j).leadingCoeff = 1 := by
  rw [HahnSeries.leadingCoeff_eq, order_laurentQExpansion_j, laurentQExpansion_j_coeff_neg_one]

/-- The constant Laurent $`q`-coefficient of {name}`j` is $`744`. -/
@[simp]
theorem laurentQExpansion_j_coeff_zero : (UpperHalfPlane.laurentQExpansion 1 j).coeff 0 = 744 := by
  simpa [qExpansion_qParam_mul_j_coeff_one] using laurentQExpansion_j_coeff_natCast_sub_one 1

/-- The Laurent $`q`-coefficient of $`q` in {name}`j` is $`196884`. -/
@[simp]
theorem laurentQExpansion_j_coeff_one :
    (UpperHalfPlane.laurentQExpansion 1 j).coeff 1 = 196884 := by
  simpa [qExpansion_qParam_mul_j_coeff_two] using laurentQExpansion_j_coeff_natCast_sub_one 2

/-- *The $`q`-expansion of $`q j` has integer coefficients.* It is the quotient of $`q E_4^3` by
$`\Delta = q + \cdots`, and both have integer coefficients. -/
theorem exists_qExpansion_qParam_mul_j_coeff_eq_intCast (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff n = m := by
  have hE : qExpansion 1 E₄ ∈ (PowerSeries.map (Int.castRingHom ℂ)).range :=
    (PowerSeries.mem_map_range _).mpr fun n ↦ by
      obtain ⟨m, hm⟩ := exists_E₄_qExpansion_coeff_eq_intCast n
      exact ⟨m, hm.symm⟩
  have hE₃ := (PowerSeries.mem_map_range _).mp (pow_mem hE 3)
  have h := PowerSeries.coeff_mem_of_coeff_mul_mem (R := (Int.castRingHom ℂ).range) (m := 1)
    (D := qExpansion 1 discriminant) (by simp [discriminant_qExpansion_coeff_zero])
    discriminant_qExpansion_coeff_one
    (fun i ↦ by
      obtain ⟨m, hm⟩ := exists_discriminant_qExpansion_coeff_eq_intCast i
      exact ⟨m, hm.symm⟩)
    (fun i ↦ by
      rw [qExpansion_qParam_mul_j_mul_qExpansion_discriminant]
      cases i with
      | zero => simp
      | succ i => simpa [PowerSeries.coeff_succ_X_mul] using hE₃ i) n
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.symm⟩

/-- *The Laurent $`q`-expansion of {name}`j` has integer coefficients.* -/
theorem exists_laurentQExpansion_j_coeff_eq_intCast (n : ℤ) :
    ∃ m : ℤ, (UpperHalfPlane.laurentQExpansion 1 j).coeff n = m := by
  rcases lt_or_ge n (-1) with hn | hn
  · refine ⟨0, ?_⟩
    have h : ((n : ℤ) : WithTop ℤ) < ((-1 : ℤ) : WithTop ℤ) := WithTop.coe_lt_coe.mpr hn
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (by simpa using h), Int.cast_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k - 1 := ⟨(n + 1).toNat, by omega⟩
    rw [laurentQExpansion_j_coeff_natCast_sub_one]
    exact exists_qExpansion_qParam_mul_j_coeff_eq_intCast k

/-- *The Laurent $`q`-expansion of {name}`j` lies in the image of {lean}`LaurentSeries R`* along any
ring homomorphism {lean}`R →+* ℂ`, as its coefficients are integers. -/
theorem laurentQExpansion_j_mem_map_rangeS {R : Type*} [NonAssocRing R] (f : R →+* ℂ) :
    UpperHalfPlane.laurentQExpansion 1 j ∈
      (HahnSeries.mapRingHom f : LaurentSeries R →+* LaurentSeries ℂ).rangeS :=
  HahnSeries.mem_map_rangeS.mpr fun n ↦ by
    obtain ⟨m, hm⟩ := exists_laurentQExpansion_j_coeff_eq_intCast n
    exact ⟨m, (map_intCast f m).trans hm.symm⟩

/-- *{name}`j` commutes with complex conjugation*:
$`j(-\operatorname{conj}(\tau)) = \operatorname{conj}(j(\tau))`, where
$`J \cdot \tau = -\operatorname{conj}(\tau)` is the reflection in the imaginary axis. The
$`q`-parameter of $`-\operatorname{conj}(\tau)` is the conjugate of that of {lean}`τ`, and the
$`q`-expansion of {name}`j` has integer coefficients. -/
@[simp]
theorem j_J_smul (τ : ℍ) : j (J • τ) = starRingEnd ℂ (j τ) := by
  have hq : 𝕢 1 ((J • τ : ℍ) : ℂ) = starRingEnd ℂ (𝕢 1 τ) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, coe_J_smul, ← Complex.exp_conj]
    simp [map_ofNat]
  have hc (m : ℕ) : starRingEnd ℂ ((qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff (m + 1)) =
      (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff (m + 1) := by
    obtain ⟨k, hk⟩ := exists_qExpansion_qParam_mul_j_coeff_eq_intCast (m + 1)
    rw [hk, map_intCast]
  have h₁ := hasSum_j_sub_inv_qParam (J • τ)
  have h₂ := Complex.hasSum_conj'.2 (hasSum_j_sub_inv_qParam τ)
  rw [hq] at h₁
  simp only [smul_eq_mul, map_mul, map_pow, hc] at h₂
  have h := h₁.unique h₂
  rw [map_sub, map_inv₀] at h
  simpa using h

/-- *$`j(\tau)` is real whenever {lean}`2 * τ.re` is an integer*: if {lean}`2 * τ.re = k`
($`k \in \mathbb{Z}`), then $`-\operatorname{conj}(\tau) = \tau - k = T^{-k} \cdot \tau`, so
$`\operatorname{conj}(j(\tau)) = j(J \cdot \tau) = j(\tau)`. -/
theorem im_j_eq_zero_of_two_mul_re_eq_intCast {τ : ℍ} {k : ℤ} (h : 2 * τ.re = k) :
    (j τ).im = 0 := by
  have hJT : J • τ = _root_.ModularGroup.T ^ (-k) • τ := by
    apply UpperHalfPlane.ext
    rw [coe_J_smul, modular_T_zpow_smul, coe_vadd]
    apply Complex.ext <;> simp
    linarith
  exact Complex.conj_eq_iff_im.mp ((j_J_smul τ).symm.trans (by rw [hJT, j_smul_SL2Z]))

end TauCeti.ModularForm
