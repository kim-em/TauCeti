/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingTorus.Section
import TauCeti.Topology.Instances.AddCircle.UnitInterval
import scripts.DocRoles

set_option doc.verso true

/-!
# The mapping torus of the inverse

The mapping torus of a homeomorphism $`\varphi : F \simeq_t F` and that of its inverse are
homeomorphic, by reversing the circle coordinate: $`[x, t] \mapsto [x, 1 - t]`
({forward}`TauCeti.MappingTorus.symmHomeomorph`). The identification
$`(\varphi(x), t + 1) \sim (x, t)` defining $`Y_{\varphi}` becomes
$`(\varphi(x), -t) \sim (x, 1 - t)`, which is the identification
$`(\varphi^{-1}(y), s + 1) \sim (y, s)` defining $`Y_{\varphi^{-1}}`, for $`y = \varphi x` and
$`s = -t`. The homeomorphism is the identity on the fibre coordinate and covers the reflection
$`\theta \mapsto -\theta` of the circle ({forward}`TauCeti.MappingTorus.proj_symmHomeomorph`).

Reversing time in a $`\varphi`-seamed path gives a $`\varphi^{-1}`-seamed path
({name}`TauCeti.SeamedPath.symmHomeomorph`). On sections of the two mapping tori, reversal is this
homeomorphism together with the reflection of the circle: the section of the reversed path at
$`\theta` is the image of the section of the path at $`-\theta`
({forward}`TauCeti.SeamedPath.sectionHomeomorph_symmHomeomorph_apply`). So a family of seamed paths
and its reversal sweep out the same set, related by the homeomorphism, with the circle coordinate
reversed ({forward}`TauCeti.SeamedPath.sectionFamily_symmHomeomorph_comp`). This is how the Floer
data of a symplectomorphism are compared with those of its inverse: the torus swept out by a loop of
reversed seamed paths is the image of the torus swept out by the loop, with the opposite
orientation.

## Main definitions

* {forward}`TauCeti.MappingTorus.symmHomeomorph` applied to φ: the homeomorphism
  $`Y_{\varphi} \simeq_t Y_{\varphi^{-1}}`, $`[x, t] \mapsto [x, 1 - t]`.

## Main results

* {forward}`TauCeti.MappingTorus.proj_symmHomeomorph`: it covers the reflection of the circle.
* {forward}`TauCeti.SeamedPath.sectionHomeomorph_symmHomeomorph_apply`: the section of a reversed
  seamed path is the image of the section of the path, read backwards.
* {forward}`TauCeti.SeamedPath.sectionFamily_symmHomeomorph_comp`: the same for families of seamed
  paths.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.2, for the mapping torus.
-/

public section

noncomputable section

open Set Topology unitInterval

namespace TauCeti

variable {F : Type*} [TopologicalSpace F] (φ : F ≃ₜ F)

namespace MappingTorus

/-- Reversing the height is compatible with the identifications of the mapping tori of {lean}`ψ` and
of its inverse {lean}`χ`: $`[(\psi^n) x, t + n] \mapsto [(\psi^n) x, 1 - (t + n)]` and
$`[x, t] \mapsto [x, 1 - t]` agree in $`Y_{\chi}`. -/
private theorem mk_one_sub_add {ψ χ : F ≃ₜ F} (h : ψ.symm = χ) (n : ℤ) (x : F) (t : ℝ) :
    mk χ ((ψ ^ n) x) (1 - (t + n)) = mk χ x (1 - t) := by
  subst h
  -- `ψ.symm` is the inverse of `ψ` in the group of homeomorphisms, by definition.
  have hpow : (ψ.symm ^ (-n)) x = (ψ ^ n) x := by
    rw [show ψ.symm = ψ⁻¹ from rfl, inv_zpow', neg_neg]
  rw [← hpow, show 1 - (t + n) = (1 - t) + ((-n : ℤ) : ℝ) by push_cast; ring, mk_vadd]

/-- Reversing the circle coordinate, $`[x, t] \mapsto [x, 1 - t]`, from the mapping torus of
{lean}`ψ` to that of its inverse {lean}`χ`. -/
private def symmFun {ψ χ : F ≃ₜ F} (h : ψ.symm = χ) : MappingTorus ψ → MappingTorus χ :=
  lift ψ (fun p ↦ mk χ p.1 (1 - p.2)) (mk_one_sub_add h)

private theorem symmFun_mk {ψ χ : F ≃ₜ F} (h : ψ.symm = χ) (x : F) (t : ℝ) :
    symmFun h (mk ψ x t) = mk χ x (1 - t) :=
  lift_mk ψ _ _ x t

private theorem continuous_symmFun {ψ χ : F ≃ₜ F} (h : ψ.symm = χ) : Continuous (symmFun h) :=
  continuous_lift ψ _ <|
    (continuous_mk χ).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))

/-- *The mapping torus of the inverse.* Reversing the circle coordinate,
$`[x, t] \mapsto [x, 1 - t]`, is a homeomorphism from the mapping torus of {lean}`φ` to the mapping
torus of $`\varphi^{-1}`. -/
def symmHomeomorph : MappingTorus φ ≃ₜ MappingTorus φ.symm where
  toFun := symmFun (rfl : φ.symm = φ.symm)
  invFun := symmFun φ.symm_symm
  left_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
    rw [symmFun_mk, symmFun_mk, sub_sub_cancel]
  right_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ.symm z
    rw [symmFun_mk, symmFun_mk, sub_sub_cancel]
  continuous_toFun := continuous_symmFun _
  continuous_invFun := continuous_symmFun _

/-- The homeomorphism $`Y_{\varphi} \simeq_t Y_{\varphi^{-1}}` sends $`[x, t]` to $`[x, 1 - t]`. -/
@[simp]
theorem symmHomeomorph_mk (x : F) (t : ℝ) : symmHomeomorph φ (mk φ x t) = mk φ.symm x (1 - t) :=
  symmFun_mk rfl x t

/-- The inverse of the homeomorphism $`Y_{\varphi} \simeq_t Y_{\varphi^{-1}}` sends $`[x, t]` to
$`[x, 1 - t]`. -/
@[simp]
theorem symmHomeomorph_symm_mk (x : F) (t : ℝ) :
    (symmHomeomorph φ).symm (mk φ.symm x t) = mk φ x (1 - t) :=
  symmFun_mk φ.symm_symm x t

/-- The homeomorphism $`Y_{\varphi} \simeq_t Y_{\varphi^{-1}}` covers the reflection
$`\theta \mapsto -\theta` of the circle. -/
@[simp]
theorem proj_symmHomeomorph (z : MappingTorus φ) :
    proj φ.symm (symmHomeomorph φ z) = -proj φ z := by
  obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
  simp [AddCircle.coe_period]

end MappingTorus

namespace SeamedPath

open MappingTorus

/-- *The section of a reversed seamed path.* The section of the $`\varphi^{-1}`-seamed path obtained
by reversing a {lean}`φ`-seamed path {lean}`γ` passes at {lean}`θ` through the image under
$`Y_{\varphi} \simeq_t Y_{\varphi^{-1}}` of the point of the section of {lean}`γ` at $`-\theta`. -/
theorem sectionHomeomorph_symmHomeomorph_apply (γ : SeamedPath φ) (θ : UnitAddCircle) :
    (sectionHomeomorph φ.symm (SeamedPath.symmHomeomorph φ γ)).val θ =
      MappingTorus.symmHomeomorph φ ((sectionHomeomorph φ γ).val (-θ)) := by
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval (p := 1) θ
  have hθ : -AddCircle.ofUnitInterval 1 t = (((σ t : I) : ℝ) : UnitAddCircle) := by
    simp [AddCircle.ofUnitInterval_apply, AddCircle.coe_period]
  have ht : AddCircle.ofUnitInterval 1 t = (((t : I) : ℝ) : UnitAddCircle) := by
    simp [AddCircle.ofUnitInterval_apply]
  rw [hθ, ht, sectionHomeomorph_apply, sectionHomeomorph_apply, symmHomeomorph_apply,
    symmHomeomorph_mk, coe_symm_eq, sub_sub_cancel]

variable {K : Type*} [TopologicalSpace K]

/-- *The family of sections of reversed seamed paths.* For a family {lean}`ℓ` of {lean}`φ`-seamed
paths, the family of sections of the reversed $`\varphi^{-1}`-seamed paths is the image under
$`Y_{\varphi} \simeq_t Y_{\varphi^{-1}}` of the family of sections of {lean}`ℓ`, with the circle
coordinate reversed: $`(k, \theta) \mapsto s_k (-\theta)`. -/
theorem sectionFamily_symmHomeomorph_comp (ℓ : C(K, SeamedPath φ)) :
    sectionFamily φ.symm ((SeamedPath.symmHomeomorph φ).toContinuousMap.comp
        ℓ) =
      (MappingTorus.symmHomeomorph φ).toContinuousMap.comp
        ((sectionFamily φ ℓ).comp
          ((ContinuousMap.id K).prodMap (Homeomorph.neg UnitAddCircle).toContinuousMap)) := by
  ext ⟨k, θ⟩
  simp [sectionHomeomorph_symmHomeomorph_apply]

end SeamedPath

end TauCeti
