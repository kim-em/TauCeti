/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.GroupTheory.Index.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting an induced representation to a supplement

Let $`H` and $`G_1` be subgroups of a group $`G` with $`G = G_1 H`. Then $`G_1` acts transitively on
$`G / H`, so the Mackey decomposition of the restriction to $`G_1` of a representation induced from
$`H` has a single double coset, and restricting gives the representation induced from
$`H_1 = H \cap G_1`:
$`\operatorname{Res}_{G_1} \operatorname{Ind}_H^G \sigma \cong \operatorname{Ind}_{H_1}^{G_1} (\operatorname{Res}_{H_1} \sigma)`,
through $`[\![g_1 \otimes w]\!] \mapsto [\![g_1 \otimes w]\!]`
({forward}`Representation.nonempty_equiv_ind_comp_subtype_of_mul_eq_univ`). The statement takes
$`H_1` to be any subgroup of $`G_1` together with its identification with $`H \cap G_1`, and
$`\sigma_1` any representation of $`H_1` acting through $`\sigma`. This is the form needed to
compare a representation of $`H_1` with an extension of it to $`H`.

The two sides have the same dimension, since $`[G_1 : H_1] = [G : H]`
({name}`Subgroup.index_eq_index_of_mul_eq_univ`), so the statement is made for a
finite-dimensional $`\sigma` and a finite-index $`H`.

## References

* C. W. Curtis and I. Reiner, _Methods of Representation Theory_, Vol. I, §10.
-/

public section

namespace Representation

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

open scoped Pointwise in
/-- *Restricting an induced representation to a supplement.* Let {lean}`G₁` and {lean}`H` be
subgroups of {lean}`G` with $`G = G_1 H`, {lean}`H` of finite index, and let {lean}`H₁` be a
subgroup of {lean}`G₁` whose elements are those of {lean}`G₁` lying in {lean}`H`. For a
finite-dimensional representation {lean}`σ` of {lean}`H` and a representation {lean}`σ₁` of
{lean}`H₁` acting as {lean}`σ` does, the restriction of $`\operatorname{Ind}_H^G \sigma` to
{lean}`G₁` is equivalent to $`\operatorname{Ind}_{H_1}^{G_1} \sigma_1`. -/
theorem nonempty_equiv_ind_comp_subtype_of_mul_eq_univ {G₁ H : Subgroup G} {H₁ : Subgroup G₁}
    (hG : (G₁ : Set G) * (H : Set G) = Set.univ) (hH₁ : ∀ g : G₁, g ∈ H₁ ↔ (g : G) ∈ H)
    [H.FiniteIndex] [FiniteDimensional k W] (σ : Representation k H W)
    (σ₁ : Representation k H₁ W) (hσ : ∀ h : H₁, σ₁ h = σ ⟨h, (hH₁ h).mp h.property⟩) :
    Nonempty ((ind H₁.subtype σ₁).Equiv ((ind H.subtype σ).comp G₁.subtype)) := by
  have hidx : H₁.index = H.index := Subgroup.index_eq_index_of_mul_eq_univ hG hH₁
  have : H₁.FiniteIndex := ⟨hidx ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  -- The generator map `w ↦ ⟦1 ⊗ w⟧` is `H₁`-equivariant, so it lifts to `⟦g₁ ⊗ w⟧ ↦ ⟦g₁ ⊗ w⟧`.
  have hf (h : H₁) : IndV.mk H.subtype σ 1 ∘ₗ σ₁ h =
      ((ind H.subtype σ).comp G₁.subtype) (H₁.subtype h) ∘ₗ IndV.mk H.subtype σ 1 :=
    LinearMap.ext fun w ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hσ]
      exact (ind_apply_map_mk_one H.subtype σ ⟨h, (hH₁ h).mp h.property⟩ w).symm
  let F := IndV.lift H₁.subtype (τ := (ind H.subtype σ).comp G₁.subtype) _ hf
  have hF (g₁ : G₁) (w : W) : F (IndV.mk H₁.subtype σ₁ g₁ w) = IndV.mk H.subtype σ g₁ w := by
    rw [IndV.lift_mk, MonoidHom.comp_apply, ind_mk]
    congr 1
    simp
  -- Every generator `⟦g ⊗ w⟧` is in the range: write `g⁻¹ = g₁ h`, so `⟦g ⊗ w⟧ = ⟦g₁⁻¹ ⊗ h w⟧`.
  have hsurj : Function.Surjective F := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← iSup_range_indV_mk_eq_top]
    refine iSup_le fun g ↦ ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨g₁, hg₁, h, hh, hgh⟩ : g⁻¹ ∈ (G₁ : Set G) * (H : Set G) := hG ▸ Set.mem_univ _
    refine ⟨IndV.mk H₁.subtype σ₁ ⟨g₁, hg₁⟩⁻¹ (σ ⟨h, hh⟩ w), ?_⟩
    rw [hF, indV_mk_apply_eq_ind, ind_mk, ← inv_inv g, ← hgh]
    congr 1
    simp [mul_assoc]
  have hbij : Function.Bijective F := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_indV, finrank_indV, hidx])).mpr hsurj, hsurj⟩
  exact ⟨.mk (LinearEquiv.ofBijective F hbij) fun g ↦ IndV.lift_comp_ind _ _ hf g⟩

end Representation
