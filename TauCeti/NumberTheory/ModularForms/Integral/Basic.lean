/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import Mathlib.LinearAlgebra.FreeModule.PID

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Modular forms with integral $`q`-expansions at every cusp

For a subring $`R \subseteq \mathbb{C}` and an arithmetic subgroup $`\Gamma` of determinant one, the
forms of weight $`k` whose $`q`-expansions at _every_ cusp have all their coefficients in $`R` form
a $`\mathbb{Z}`-submodule {forward}`TauCeti.ModularForm.integralAtCusps` (of $`R`, $`\Gamma` and
$`k`) of $`M_k(\Gamma)`. The cusp expansions are those of the translates $`f \mid \gamma` for
$`\gamma \in \operatorname{SL}_2(\mathbb{Z})` ({name}`ModularForm.qExpansionAt`), so no choice of
cusp representatives is involved.

This is the integral structure of Deligne–Serre's lattice argument for the algebraicity of the
Hecke eigenvalues, which works in every weight, including weight one, where no cohomological
lattice is available. Integrality is required at all cusps, and not only at $`\infty`, because the
operators of that argument move the cusps: a diamond operator turns the expansion at one cusp
into the expansion at another, and so preserves the submodule; in Deligne–Serre the expansion of
$`T_p f` at a cusp is likewise assembled from expansions of $`f` at other cusps.

## Main definitions

* {forward}`TauCeti.ModularForm.integralAtCusps` (of $`R`, $`\Gamma` and $`k`): the forms in
  $`M_k(\Gamma)` whose $`q`-expansions at every cusp have coefficients in $`R`.

## Main results

* {forward}`TauCeti.ModularForm.integralAtCusps_inf`: integrality over an intersection of subrings
  is integrality over each of them.
* {forward}`TauCeti.ModularForm.mem_integralAtCusps_SL2Z_iff`,
  {forward}`TauCeti.ModularForm.mem_integralAtCusps_intCast_SL2Z_iff`: at level one
  ($`\mathcal{SL}`), cusp integrality reduces to $`\operatorname{qExpansion}(1)` having coefficients
  in $`R` (for $`\mathbb{Z}`, lying in the image of $`\mathbb{Z}[\![X]\!]`).
* {forward}`TauCeti.ModularForm.mem_integralAtCusps_iff_qExpansion_coeff_mem`: on a group containing
  $`\Gamma(N)`, integrality can be tested on the expansions of all the translates $`f \mid \gamma`
  at the single common period $`N`.
* {forward}`TauCeti.ModularForm.restrict_mem_integralAtCusps_iff`: restriction to a smaller
  arithmetic subgroup preserves and reflects integrality at every cusp.
* {forward}`TauCeti.ModularForm.smul_mem_integralAtCusps`: the submodule is stable under scaling by
  $`R`.
* {forward}`TauCeti.ModularForm.mul_mem_integralAtCusps`: products of integral forms are integral.
* {forward}`TauCeti.ModularForm.instFiniteIntegralAtCusps`,
  {forward}`TauCeti.ModularForm.instFreeIntegralAtCusps`: when $`R` is a finitely generated abelian
  group, as is the ring of integers of a number field, the integral forms make up a finite free
  $`\mathbb{Z}`-module. Finiteness comes from the Sturm bound, which embeds them into finitely many
  copies of $`R` through the first coefficients at $`\infty`.
* {forward}`TauCeti.ModularForm.diamondOp_mem_integralAtCusps`: on $`\Gamma_1(N)` the integral forms
  are stable under the diamond operators.

## References

* P. Deligne and J.-P. Serre, _Formes modulaires de poids 1_, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Proposition 2.7.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularForm

variable (R : Subring ℂ) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] [Γ.IsArithmetic] (k : ℤ)

/-- The modular forms of weight {lean}`k` on {lean}`Γ` whose $`q`-expansions at every cusp have all
their coefficients in the subring {lean}`R` of $`\mathbb{C}`, as a $`\mathbb{Z}`-submodule of
$`M_k(\Gamma)`. The expansion at the cusp represented by
$`\gamma \in \operatorname{SL}_2(\mathbb{Z})` is {name}`ModularForm.qExpansionAt` at $`\gamma`. -/
noncomputable def integralAtCusps : Submodule ℤ (ModularForm Γ k) where
  carrier := {f | ∀ (γ : SL(2, ℤ)) (n : ℕ), (qExpansionAt γ f).coeff n ∈ R}
  add_mem' hf hg γ n := by simpa only [map_add] using R.add_mem (hf γ n) (hg γ n)
  zero_mem' γ n := by
    rw [map_zero, map_zero]
    exact R.zero_mem
  smul_mem' c f hf γ n := by
    rw [map_zsmul, map_zsmul]
    exact R.zsmul_mem (hf γ n) c

variable {R Γ k}

/-- Membership in the integral forms: every coefficient of every cusp expansion lies in {lean}`R`.
-/
@[simp]
theorem mem_integralAtCusps_iff {f : ModularForm Γ k} :
    f ∈ integralAtCusps R Γ k ↔ ∀ (γ : SL(2, ℤ)) (n : ℕ), (qExpansionAt γ f).coeff n ∈ R :=
  Iff.rfl

/-- Integrality at every cusp over the intersection of two subrings of $`\mathbb{C}` is integrality
over each of them. -/
@[simp]
theorem integralAtCusps_inf (R S : Subring ℂ) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
    [Γ.IsArithmetic] (k : ℤ) :
    integralAtCusps (R ⊓ S) Γ k = integralAtCusps R Γ k ⊓ integralAtCusps S Γ k := by
  ext f
  simp only [Submodule.mem_inf, mem_integralAtCusps_iff, Subring.mem_inf, forall_and]

/-- The coefficients at $`\infty` of an integral form lie in {lean}`R`. -/
theorem qExpansion_coeff_mem_of_mem_integralAtCusps {f : ModularForm Γ k}
    (hf : f ∈ integralAtCusps R Γ k) (n : ℕ) :
    (qExpansion Γ.strictWidthInfty f).coeff n ∈ R := by
  simpa only [qExpansionAt_one] using hf 1 n

/-- At level one ({forward_lean}`Γ = 𝒮ℒ`), $`\operatorname{SL}_2(\mathbb{Z})` has a single cusp
$`\infty` of width $`1`, so a form lies in {lean}`integralAtCusps R 𝒮ℒ k` if and only if every
coefficient of {lean}`qExpansion 1 f` lies in {lean}`R`. -/
theorem mem_integralAtCusps_SL2Z_iff {f : ModularForm 𝒮ℒ k} :
    f ∈ integralAtCusps R 𝒮ℒ k ↔ ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ R := by
  simp

/-- A level-one modular form is $`\mathbb{Z}`-integral at the cusp
({lean}`(Int.castRingHom ℂ).range`) if and only if its $`q`-expansion is the image of a formal power
series in $`\mathbb{Z}[\![X]\!]`. -/
theorem mem_integralAtCusps_intCast_SL2Z_iff {f : ModularForm 𝒮ℒ k} :
    f ∈ integralAtCusps (Int.castRingHom ℂ).range 𝒮ℒ k ↔
      ∃ P : PowerSeries ℤ, qExpansion 1 f = P.map (Int.castRingHom ℂ) := by
  rw [mem_integralAtCusps_SL2Z_iff]
  refine ⟨fun hf ↦ ⟨PowerSeries.mk fun n ↦ (hf n).choose, ?_⟩, ?_⟩
  · ext n
    simpa only [PowerSeries.coeff_map, PowerSeries.coeff_mk, Int.coe_castRingHom] using
      (hf n).choose_spec.symm
  · rintro ⟨P, hP⟩ n
    rw [hP, PowerSeries.coeff_map]
    exact ⟨P.coeff n, rfl⟩

/-- *Integrality at a common period.* If {lean}`Γ` contains $`\Gamma(N)`, a form is integral at
every cusp exactly when every translate $`f \mid \gamma` has its expansion at period {lean}`N` in
{lean}`R`: at each cusp that expansion is $`\operatorname{qExpansionAt}(\gamma, f)` in a power of
$`q`. -/
theorem mem_integralAtCusps_iff_qExpansion_coeff_mem {N : ℕ} [NeZero N]
    (hΓ : (Γ(N) : Subgroup (GL (Fin 2) ℝ)) ≤ Γ) {f : ModularForm Γ k} :
    f ∈ integralAtCusps R Γ k ↔
      ∀ (γ : SL(2, ℤ)) (n : ℕ), (qExpansion N (translate f (mapGL ℝ γ))).coeff n ∈ R := by
  refine forall_congr' fun γ ↦ ?_
  obtain ⟨m, hm, he⟩ := exists_qExpansion_translate_eq_expand_qExpansionAt
    (Nat.pos_of_ne_zero (NeZero.ne N)) (natCast_mem_strictPeriods_conjAct_of_Gamma_le hΓ γ) f
  rw [he, PowerSeries.forall_coeff_expand_mem_iff]

section Restrict

variable {Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ'.HasDetOne] [Γ'.IsArithmetic]

/-- *Integrality at every cusp does not depend on the group.* For arithmetic subgroups
$`\Gamma' \le \Gamma`, a form on {lean}`Γ` has all its cusp expansions in {lean}`R` exactly when its
restriction to {lean}`Γ'` does: at each cusp, the expansion for {lean}`Γ'` is the expansion for
{lean}`Γ` in a power of $`q`. -/
theorem restrict_mem_integralAtCusps_iff (h : Γ' ≤ Γ) {f : ModularForm Γ k} :
    ModularForm.restrict h f ∈ integralAtCusps R Γ' k ↔ f ∈ integralAtCusps R Γ k := by
  rw [mem_integralAtCusps_iff, mem_integralAtCusps_iff]
  refine forall_congr' fun γ ↦ ?_
  -- read both expansions at a common period, the integer cusp width of the conjugate of `Γ'`
  set Γ'γ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ'
  have : Γ'γ.IsArithmetic := by
    simpa [Γ'γ, ← (Rat.castHom ℝ).algebraMap_toAlgebra, map_inv, map_mapGL]
      using Subgroup.IsArithmetic.conj Γ' (mapGL ℚ γ)⁻¹
  have hN := TauCeti.Subgroup.integerCuspWidth_mem_strictPeriods (𝒢 := Γ'γ)
  have hNΓ : (TauCeti.Subgroup.integerCuspWidth Γ'γ : ℝ) ∈
      (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictPeriods :=
    Subgroup.mem_strictPeriods_iff.mpr
      (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h (Subgroup.mem_strictPeriods_iff.mp hN))
  obtain ⟨m', hm', he'⟩ := exists_qExpansion_translate_eq_expand_qExpansionAt
    (TauCeti.Subgroup.integerCuspWidth_pos (𝒢 := Γ'γ)) hN (ModularForm.restrict h f)
  obtain ⟨m, hm, he⟩ := exists_qExpansion_translate_eq_expand_qExpansionAt
    (TauCeti.Subgroup.integerCuspWidth_pos (𝒢 := Γ'γ)) hNΓ f
  have heq : qExpansion (TauCeti.Subgroup.integerCuspWidth Γ'γ : ℝ)
      (translate (ModularForm.restrict h f) (mapGL ℝ γ)) =
        qExpansion (TauCeti.Subgroup.integerCuspWidth Γ'γ : ℝ) (translate f (mapGL ℝ γ)) := by
    rw [coe_translate, coe_translate, ModularForm.coe_restrict]
  rw [he', he] at heq
  rw [← PowerSeries.forall_coeff_expand_mem_iff hm'.ne', heq,
    PowerSeries.forall_coeff_expand_mem_iff]

end Restrict

/-- The integral forms are stable under scaling by elements of {lean}`R`. -/
theorem smul_mem_integralAtCusps {r : ℂ} (hr : r ∈ R) {f : ModularForm Γ k}
    (hf : f ∈ integralAtCusps R Γ k) : r • f ∈ integralAtCusps R Γ k := fun γ n ↦ by
  rw [map_smul, PowerSeries.coeff_smul, smul_eq_mul]
  exact R.mul_mem hr (hf γ n)

/-- The product of integral forms is integral. -/
theorem mul_mem_integralAtCusps {k₁ k₂ : ℤ} {f : ModularForm Γ k₁} {g : ModularForm Γ k₂}
    (hf : f ∈ integralAtCusps R Γ k₁) (hg : g ∈ integralAtCusps R Γ k₂) :
    f.mul g ∈ integralAtCusps R Γ (k₁ + k₂) := fun γ n ↦ by
  rw [qExpansionAt_mul, PowerSeries.coeff_mul]
  exact R.sum_mem fun x _ ↦ R.mul_mem (hf γ x.1) (hg γ x.2)

section Finite

variable (R Γ k)

/-- The first {lean}`sturmLength Γ k` coefficients at $`\infty` of an integral form, as elements of
{lean}`R`. -/
private noncomputable def truncCoeffs : integralAtCusps R Γ k →ₗ[ℤ] Fin (sturmLength Γ k) → R where
  toFun f i := ⟨(qExpansionAt 1 (f : ModularForm Γ k)).coeff i, f.property 1 i⟩
  map_add' f g := by
    ext i
    simp [-qExpansionAt_one]
  map_smul' c f := by
    ext i
    simp [-qExpansionAt_one]

private theorem truncCoeffs_injective : Function.Injective (truncCoeffs R Γ k) :=
  fun f g h ↦ Subtype.ext <| eq_of_coeff_eq_of_lt_sturmLength _ _ fun i hi ↦ by
    simpa [truncCoeffs] using congrArg (fun F ↦ (F ⟨i, hi⟩ : ℂ)) h

/-- When {lean}`R` is a finitely generated abelian group, the integral forms make up a finitely
generated $`\mathbb{Z}`-module: by the Sturm bound they embed into finitely many copies of
{lean}`R`. -/
instance instFiniteIntegralAtCusps [Module.Finite ℤ R] : Module.Finite ℤ (integralAtCusps R Γ k) :=
  Module.Finite.of_injective (truncCoeffs R Γ k) (truncCoeffs_injective R Γ k)

/-- When {lean}`R` is a finitely generated abelian group, the integral forms make up a free
$`\mathbb{Z}`-module of finite rank. -/
instance instFreeIntegralAtCusps [Module.Finite ℤ R] : Module.Free ℤ (integralAtCusps R Γ k) :=
  haveI : Module.IsTorsionFree ℤ (ModularForm Γ k) := Module.IsTorsionFree.trans ℂ
  inferInstance

end Finite

/-- On $`\Gamma_1(N)` the integral forms are stable under the diamond operators, which permute the
cusp expansions. -/
theorem diamondOp_mem_integralAtCusps {N : ℕ} [NeZero N] (d : (ZMod N)ˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) k) :
    diamondOp k d f ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) k := fun γ n ↦ by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  rw [qExpansionAt_diamondOp k d g hg]
  exact hf _ n

end TauCeti.ModularForm
