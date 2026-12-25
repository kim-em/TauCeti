/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.NormTrace
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by the discriminant at general level

For a subgroup $`\Gamma \le \operatorname{SL}_2(\mathbb{Z})` (inside
$`\operatorname{GL}_2(\mathbb{R})`), multiplication by the discriminant $`\Delta` is an injective
linear map $`M_k(\Gamma) \to M_{k+12}(\Gamma)` ({forward}`ModularForm.mulDiscriminant`). Since
$`\Delta` vanishes nowhere on $`\mathbb{H}` and is invariant under
$`\operatorname{SL}_2(\mathbb{Z})`, its image consists exactly of the forms that are $`O(\Delta)` at
every cusp, that is, $`O(q)` after every translate by $`\operatorname{SL}_2(\mathbb{Z})`
({forward}`ModularForm.mem_range_mulDiscriminant_iff`).

This generalises Mathlib's level-one isomorphism
{name (scope := "Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula")}`CuspForm.discriminantEquiv`
(Chris Birkbeck) to arbitrary level, and the construction of the quotient $`g / \Delta` follows it.
Dividing by $`\Delta` lowers the weight by $`12` while keeping a modular form, which is how
statements about forms of low weight, such as weight one, are reduced to higher weight.

## Main declarations

* {forward}`ModularForm.mulDiscriminant`: multiplication by $`\Delta`, from weight $`k` to
  $`k + 12`.
* {forward}`ModularForm.mulDiscriminant_injective`: it is injective.
* {forward}`ModularForm.discriminant_slash`: $`\Delta` is invariant under slashing by
  $`\operatorname{SL}_2(\mathbb{Z})` in weight $`12`.
* {forward}`ModularForm.div_discriminant_slash`: slashing $`g / \Delta` in weight $`k` slashes $`g`
  in weight $`k + 12`.
* {forward}`ModularForm.mem_range_mulDiscriminant_iff`: its range consists of the forms that are
  $`O(\Delta)` at every cusp.
-/

public section

open UpperHalfPlane ModularForm SlashInvariantFormClass Filter Asymptotics
open Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ}

/-- Multiplication by the discriminant $`\Delta`, as a linear map from forms of weight {lean}`k` on
$`\Gamma \le \operatorname{SL}_2(\mathbb{Z})` to forms of weight $`k + 12`. -/
noncomputable def mulDiscriminant (hΓ : Γ ≤ 𝒮ℒ) :
    ModularForm Γ k →ₗ[ℂ] ModularForm Γ (k + 12) where
  toFun f := f.mul (ModularForm.restrict hΓ (CuspForm.toModularFormₗ CuspForm.discriminant))
  map_add' f g := by
    ext τ
    simp [add_mul]
  map_smul' c f := by
    ext τ
    simp [mul_assoc]

/-- The product of {lean}`f` with the discriminant, as a function. -/
@[simp]
theorem coe_mulDiscriminant (hΓ : Γ ≤ 𝒮ℒ) (f : ModularForm Γ k) :
    ⇑(mulDiscriminant hΓ f) = ⇑f * discriminant :=
  (rfl)

/-- Multiplication by the discriminant is injective, since $`\Delta` vanishes nowhere on
$`\mathbb{H}`. -/
theorem mulDiscriminant_injective (hΓ : Γ ≤ 𝒮ℒ) :
    Function.Injective (mulDiscriminant (k := k) hΓ) := fun f g h ↦ by
  ext τ
  simpa [discriminant_ne_zero τ] using congr($h τ)

/-- The discriminant is invariant under slashing by $`\operatorname{SL}_2(\mathbb{Z})` in weight
$`12`. -/
theorem discriminant_slash (γ : SL(2, ℤ)) : discriminant ∣[(12 : ℤ)] γ = discriminant :=
  CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩

/-- Slashing $`g / \Delta` in weight {lean}`k` by $`\gamma \in \operatorname{SL}_2(\mathbb{Z})`
slashes {lean}`g` in weight $`k + 12`. -/
theorem div_discriminant_slash (g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (g / discriminant) ∣[k] γ = (g ∣[k + 12] γ) / discriminant := by
  simpa [discriminant_slash] using div_slash_SL2 (k + 12) 12 γ g discriminant

variable [Γ.IsArithmetic]

/-- *The range of multiplication by the discriminant.* A form of weight $`k + 12` on
$`\Gamma \le \operatorname{SL}_2(\mathbb{Z})` is $`\Delta` times a form of weight {lean}`k` exactly
when it is $`O(\Delta)` at every cusp, that is, when each of its translates by
$`\operatorname{SL}_2(\mathbb{Z})` is $`O(\Delta)` at $`i\infty`. -/
theorem mem_range_mulDiscriminant_iff (hΓ : Γ ≤ 𝒮ℒ) {g : ModularForm Γ (k + 12)} :
    g ∈ LinearMap.range (mulDiscriminant hΓ) ↔
      ∀ γ : SL(2, ℤ), (⇑g ∣[k + 12] γ) =O[atImInfty] discriminant := by
  constructor
  · rintro ⟨f, rfl⟩ γ
    rw [coe_mulDiscriminant, mul_slash_SL2, discriminant_slash]
    have hc : IsCusp (mapGL ℝ γ • OnePoint.infty) 𝒮ℒ := isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩
    have hf : IsBoundedAtImInfty (⇑f ∣[k] γ) :=
      (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mp (ModularFormClass.bdd_at_cusps f
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mpr hc)) γ rfl
    have hf' : (⇑f ∣[k] γ) =O[atImInfty] fun _ ↦ (1 : ℂ) :=
      hf.trans (isBigO_of_le _ fun _ ↦ by simp)
    exact (hf'.mul (isBigO_refl discriminant atImInfty)).congr (fun _ ↦ rfl) fun _ ↦ one_mul _
  · intro hg
    let f : ModularForm Γ k :=
      { toFun := ⇑g / discriminant
        slash_action_eq' γ hγ := by
          obtain ⟨γ, rfl⟩ := hΓ hγ
          have hg : ⇑g ∣[k + 12] γ = ⇑g := SlashInvariantFormClass.slash_action_eq g _ hγ
          exact (div_discriminant_slash _ γ).trans (by rw [hg])
        holo' := g.holo'.div CuspForm.discriminant.holo' discriminant_ne_zero
        bdd_at_cusps' {c} hc := by
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
          rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
          intro γ _
          rw [div_discriminant_slash, IsBoundedAtImInfty, BoundedAtFilter]
          exact (div_isBoundedUnder_of_isBigO (hg γ)).isBigO_one ℝ }
    refine ⟨f, ?_⟩
    ext τ
    exact div_mul_cancel₀ (g τ) (discriminant_ne_zero τ)

end ModularForm
