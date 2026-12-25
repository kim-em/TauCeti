/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Primitive
public import TauCeti.NumberTheory.ModularForms.CuspComplementDescent
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Span
import scripts.DocRoles

set_option doc.verso true

/-!
# The weight-two cusp–Eisenstein decomposition for congruence subgroups

At level $`\Gamma(N)` the weight-two series $`G_2^W` ({name}`TauCeti.EisensteinSeries.weightedG2MF`)
with weights $`W` in {name}`TauCeti.EisensteinSeries.primitiveG2Weights` of $`N`, supported on the
residues of coprime pairs and of total mass zero, span a complement of the cusp forms in
$`M_2(\Gamma(N))` ({name}`TauCeti.EisensteinSeries.isCompl_primitiveG2Subspace_cuspFormSubmodule`).
This file descends that decomposition to every subgroup $`\Gamma` of
$`\operatorname{SL}(2, \mathbb{Z})` containing $`\Gamma(N)`, such as $`\Gamma_1(N)` and
$`\Gamma_0(N)`, and to each nebentypus space $`M_2(N, \chi)`.

Slashing by $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` replaces the weight $`W` of $`G_2^W` by
$`a \mapsto W(a \gamma^{-1})` ({name}`TauCeti.EisensteinSeries.weightedG2_slash_apply`). Right
multiplication by $`\operatorname{SL}(2, \mathbb{Z})` permutes the residues of coprime pairs, so it
preserves both conditions on $`W`, and the subspace of $`M_2(\Gamma(N))` is stable under slashing.
The descent is then {name}`ModularForm.isCompl_comap_restrictₗ_cuspFormSubmodule` and its nebentypus
form.

## Main definitions

* {forward}`TauCeti.EisensteinSeries.congruenceG2Subspace`: the weight-two Eisenstein subspace of
  $`M_2(\Gamma)`, the forms whose restriction to $`\Gamma(N)` lies in the primitive weight-two
  Eisenstein subspace.

## Main results

* {forward}`TauCeti.EisensteinSeries.gammaSlashₗ_weightedG2MF`: slashing $`G_2^W` by
  $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`.
* {forward}`TauCeti.EisensteinSeries.gammaSlashₗ_mem_primitiveG2Subspace`: the primitive weight-two
  Eisenstein subspace of $`M_2(\Gamma(N))` is stable under slashing by
  $`\operatorname{SL}(2, \mathbb{Z})`.
* {forward}`TauCeti.EisensteinSeries.mem_congruenceG2Subspace_of_coe_eq_weightedG2`: a form that is
  a weighted weight-two series of a level dividing $`N` lies in the weight-two Eisenstein subspace.
* {forward}`TauCeti.EisensteinSeries.isCompl_congruenceG2Subspace_cuspFormSubmodule`: the weight-two
  cusp–Eisenstein decomposition of $`M_2(\Gamma)` for $`\Gamma \supseteq \Gamma(N)`.
* {forward}`TauCeti.EisensteinSeries.isCompl_congruenceG2Subspace_charSpace_range_cuspToModFormCharSpace`:
  the weight-two cusp–Eisenstein decomposition of $`M_2(N, \chi)`, with Eisenstein part the forms of
  nebentypus $`\chi` in the weight-two Eisenstein subspace of $`M_2(\Gamma_1(N))`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §4.2
  and §4.6.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup ModularForm CongruenceSubgroup
open _root_.EisensteinSeries
open scoped MatrixGroups

namespace TauCeti.EisensteinSeries

variable {N : ℕ} [NeZero N] {Γ : Subgroup SL(2, ℤ)}

/-- Slashing the weight-two series $`G_2^W` of level $`\Gamma(N)` by
$`\gamma \in \operatorname{SL}(2, \mathbb{Z})` replaces the weight {lean}`W` by
$`a \mapsto W(a \gamma^{-1})`. -/
theorem gammaSlashₗ_weightedG2MF (W : (Fin 2 → ZMod N) → ℂ) (γ : SL(2, ℤ)) :
    gammaSlashₗ γ (weightedG2MF W) = weightedG2MF (fun a ↦
      W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  apply DFunLike.coe_injective
  rw [coe_gammaSlashₗ, coe_weightedG2MF, coe_weightedG2MF]
  exact (ModularForm.SL_slash _ γ).symm.trans (weightedG2_slash_apply W γ)

/-- The primitive weight-two Eisenstein subspace of $`M_2(\Gamma(N))` is stable under slashing by
$`\operatorname{SL}(2, \mathbb{Z})`. -/
theorem gammaSlashₗ_mem_primitiveG2Subspace (γ : SL(2, ℤ))
    {f : ModularForm ((Gamma N).map (mapGL ℝ)) 2} (hf : f ∈ primitiveG2Subspace N) :
    gammaSlashₗ γ f ∈ primitiveG2Subspace N := by
  obtain ⟨W, hW, rfl⟩ := mem_primitiveG2Subspace_iff.mp hf
  rw [gammaSlashₗ_weightedG2MF]
  exact mem_primitiveG2Subspace_iff.mpr ⟨_, comp_vecMul_mem_primitiveG2Weights hW γ⁻¹, rfl⟩

/-- The weight-two Eisenstein subspace of $`M_2(\Gamma)`, for a subgroup {lean}`Γ` of
$`\operatorname{SL}(2, \mathbb{Z})` containing $`\Gamma(N)`: a form belongs to it exactly when its
restriction to $`\Gamma(N)` lies in the primitive weight-two Eisenstein subspace. -/
def congruenceG2Subspace (hΓ : Gamma N ≤ Γ) : Submodule ℂ (ModularForm (Γ.map (mapGL ℝ)) 2) :=
  (primitiveG2Subspace N).comap (ModularForm.restrictₗ _ ℂ (Subgroup.map_mono hΓ))

/-- The defining pullback of the primitive weight-two Eisenstein subspace along restriction to
$`\Gamma(N)`. -/
theorem congruenceG2Subspace_def (hΓ : Gamma N ≤ Γ) :
    congruenceG2Subspace hΓ =
      (primitiveG2Subspace N).comap (ModularForm.restrictₗ _ ℂ (Subgroup.map_mono hΓ)) :=
  (rfl)

/-- Membership in the weight-two Eisenstein subspace of $`M_2(\Gamma)` is detected after restriction
to $`\Gamma(N)`. -/
theorem mem_congruenceG2Subspace_iff (hΓ : Gamma N ≤ Γ) (f : ModularForm (Γ.map (mapGL ℝ)) 2) :
    f ∈ congruenceG2Subspace hΓ ↔
      ModularForm.restrict (Subgroup.map_mono hΓ) f ∈ primitiveG2Subspace N := by
  rw [congruenceG2Subspace_def, Submodule.mem_comap, ModularForm.restrictₗ_apply]

/-- A form on $`\Gamma \supseteq \Gamma(N)` that is, as a function, the weighted weight-two series
$`G_2^W` of a weight {lean}`W` modulo a divisor {lean}`M` of {lean}`N` lies in the weight-two
Eisenstein subspace of $`M_2(\Gamma)`. -/
theorem mem_congruenceG2Subspace_of_coe_eq_weightedG2 {M : ℕ} [NeZero M]
    (hMN : M ∣ N) (hΓ : Gamma N ≤ Γ) {f : ModularForm (Γ.map (mapGL ℝ)) 2}
    {W : (Fin 2 → ZMod M) → ℂ} (hf : ⇑f = weightedG2 W) :
    f ∈ congruenceG2Subspace hΓ := by
  rw [mem_congruenceG2Subspace_iff]
  have h : ModularForm.restrict (Subgroup.map_mono hΓ) f =
      weightedG2MF fun c : Fin 2 → ZMod N ↦ W (ZMod.castHom hMN (ZMod M) ∘ c) := by
    apply DFunLike.coe_injective
    rw [ModularForm.coe_restrict, coe_weightedG2MF, weightedG2_comp_castHom, hf]
  rw [h]
  exact weightedG2MF_mem_primitiveG2Subspace _

/-- *The weight-two cusp–Eisenstein decomposition on a congruence subgroup*: for a subgroup
{lean}`Γ` of $`\operatorname{SL}(2, \mathbb{Z})` containing $`\Gamma(N)`, the weight-two Eisenstein
subspace is a complement of the cusp forms in $`M_2(\Gamma)`. For $`\Gamma_1(N)`, take
{lean}`hΓ` to be {lean}`CongruenceSubgroup.Gamma_le_Gamma1 N`. -/
theorem isCompl_congruenceG2Subspace_cuspFormSubmodule (hΓ : Gamma N ≤ Γ) :
    IsCompl (congruenceG2Subspace hΓ) (cuspFormSubmodule (Γ.map (mapGL ℝ)) 2) :=
  isCompl_comap_restrictₗ_cuspFormSubmodule isCompl_primitiveG2Subspace_cuspFormSubmodule
    (fun γ _ _ hf ↦ gammaSlashₗ_mem_primitiveG2Subspace γ hf) hΓ

/-- *The weight-two cusp–Eisenstein decomposition with nebentypus*: the forms of nebentypus
{lean}`χ` in the weight-two Eisenstein subspace of $`M_2(\Gamma_1(N))` form a complement of the
image of $`S_2(N, \chi)` in $`M_2(N, \chi)`. -/
theorem isCompl_congruenceG2Subspace_charSpace_range_cuspToModFormCharSpace
    (χ : (ZMod N)ˣ →* ℂˣ) :
    IsCompl ((congruenceG2Subspace (Gamma_le_Gamma1 N)).comap (modFormCharSpace 2 χ).subtype)
      (LinearMap.range (cuspToModFormCharSpace 2 χ)) :=
  isCompl_comap_restrictₗ_charSpace_range_cuspToModFormCharSpace
    isCompl_primitiveG2Subspace_cuspFormSubmodule
    (fun γ _ _ hf ↦ gammaSlashₗ_mem_primitiveG2Subspace γ hf) χ

end TauCeti.EisensteinSeries
