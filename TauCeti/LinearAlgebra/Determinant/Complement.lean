/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.LinearAlgebra.Determinant.Line
import TauCeti.LinearAlgebra.Submodule.Compl
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant lines through a complement of the range

The determinant line of a linear map $`f : M \to N` is
$`\det(\ker f) \otimes (\det(N / \operatorname{range} f))^*` ({name}`LinearMap.detLine`). When a
submodule $`H` of $`N` is a complement of $`\operatorname{range} f`, the projection along
$`\operatorname{range} f` identifies the cokernel $`N / \operatorname{range} f` with $`H`
({name}`Submodule.quotientEquivOfIsCompl`), and hence the determinant line of $`f` with
$`\det(\ker f) \otimes (\det H)^*` ({forward}`LinearMap.detLineEquivOfIsCompl`). For an elliptic
operator on a closed manifold, $`H` is the space of harmonic sections of the target, the kernel of
the formal adjoint, and this is the identification of the determinant line with the determinant of
its harmonic model, through which a homology orientation orients the determinant line.

Transport of determinant lines along a commuting square $`g \circ e_1 = e_2 \circ f`
({name}`LinearMap.detLineCongr`) is read through complements $`H` of $`\operatorname{range} f` and
$`H'` of $`\operatorname{range} g` with $`e_2 (H) = H'` as the transport of the kernel line by
$`e_1` tensored with the dual of the inverse transport of $`\det H` by the restriction of $`e_2`
({forward}`LinearMap.detLineEquivOfIsCompl_detLineCongr`). In particular, when $`e_2` is an
automorphism of $`N` preserving $`H`, the cokernel factor is multiplied by $`\det (e_2|_H)^{-1}`
({forward}`LinearMap.detLineEquivOfIsCompl_detLineCongr_of_map_eq_self`): the transport preserves
the orientations induced by orientations of the kernel and of $`H` exactly when that determinant is
positive.

## Main definitions

* {forward}`LinearMap.detLineEquivOfIsCompl`:
  $`\operatorname{detLine}(f) \simeq \det(\ker f) \otimes (\det H)^*` for a complement $`H` of
  $`\operatorname{range} f`.

## Main results

* {forward}`LinearMap.detLineEquivOfIsCompl_detLineCongr`: transport along a commuting square, read
  through complements of the ranges matched by the target isomorphism.
* {forward}`LinearMap.detLineEquivOfIsCompl_detLineCongr_of_map_eq_self`: an automorphism of the
  target preserving the complement acts on the cokernel factor by the inverse of its determinant
  there.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* S. K. Donaldson, P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, §7.1.6 (orientations of determinant lines through harmonic forms).
-/

public section

noncomputable section

open Module TensorProduct

namespace LinearMap

variable {R : Type*} [CommRing R] {M N M' N' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  {f : M →ₗ[R] N} {H : Submodule R N}

/-- The *determinant line of {lean}`f` through a complement {lean}`H` of its range*: the
identification $`\operatorname{detLine}(f) \simeq \det(\ker f) \otimes (\det H)^*` induced by the
isomorphism {lean}`N ⧸ range f ≃ H` of the projection along {lean}`range f`
({name}`Submodule.quotientEquivOfIsCompl`). It is the identity on the kernel factor. -/
def detLineEquivOfIsCompl (hH : IsCompl (range f) H) :
    f.detLine ≃ₗ[R] TauCeti.detLine R (ker f) ⊗[R] Dual R (TauCeti.detLine R H) :=
  TensorProduct.congr (LinearEquiv.refl R _)
    (LinearEquiv.detLineCongr (Submodule.quotientEquivOfIsCompl _ _ hH)).symm.dualMap

@[simp]
theorem detLineEquivOfIsCompl_tmul (hH : IsCompl (range f) H) (x : TauCeti.detLine R (ker f))
    (φ : Dual R (TauCeti.detLine R (N ⧸ range f))) :
    detLineEquivOfIsCompl hH (x ⊗ₜ φ) =
      x ⊗ₜ (φ ∘ₗ (LinearEquiv.detLineCongr
        (Submodule.quotientEquivOfIsCompl _ _ hH)).symm.toLinearMap) :=
  (rfl)

@[simp]
theorem detLineEquivOfIsCompl_symm_tmul (hH : IsCompl (range f) H)
    (x : TauCeti.detLine R (ker f)) (ψ : Dual R (TauCeti.detLine R H)) :
    (detLineEquivOfIsCompl hH).symm (x ⊗ₜ ψ) =
      x ⊗ₜ (ψ ∘ₗ (LinearEquiv.detLineCongr
        (Submodule.quotientEquivOfIsCompl _ _ hH)).toLinearMap) := by
  rw [LinearEquiv.symm_apply_eq, detLineEquivOfIsCompl_tmul, comp_assoc, ← LinearEquiv.coe_trans,
    LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, comp_id]

/-- *Transport of determinant lines through complements of the ranges.* Let
$`g \circ e_1 = e_2 \circ f` with {lean}`e₁`, {lean}`e₂` linear isomorphisms, and let {lean}`H` and
{lean}`H'` be complements of {lean}`range f` and {lean}`range g` with $`e_2 (H) = H'`. Read through
{lean}`H` and {lean}`H'`, transport of determinant lines along the square is the transport of the
kernel line by the restriction of {lean}`e₁` tensored with the dual of the inverse transport of
$`\det H` by the restriction of {lean}`e₂`. -/
theorem detLineEquivOfIsCompl_detLineCongr {g : M' →ₗ[R] N'} {H' : Submodule R N'}
    (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (hH : IsCompl (range f) H) (hH' : IsCompl (range g) H')
    (hHH' : H.map (e₂ : N →ₗ[R] N') = H') (z : f.detLine) :
    detLineEquivOfIsCompl hH' (f.detLineCongr e₁ e₂ h z) =
      TensorProduct.congr
        (LinearEquiv.detLineCongr
          (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)))
        (LinearEquiv.detLineCongr (e₂.ofSubmodules H H' hHH')).symm.dualMap
        (detLineEquivOfIsCompl hH z) := by
  have key := congrArg (fun e ↦ (LinearEquiv.detLineCongr (R := R) e).symm.toLinearMap)
    (Submodule.quotientEquiv_trans_quotientEquivOfIsCompl e₂
      (f.map_range_eq_range_of_comp_eq e₁.surjective h) hH hH' hHH')
  simp only [LinearEquiv.detLineCongr_trans, LinearEquiv.trans_symm, LinearEquiv.coe_trans] at key
  induction z using TensorProduct.inductionOn with
  | tmul x φ =>
    rw [detLineCongr_tmul, detLineEquivOfIsCompl_tmul, detLineEquivOfIsCompl_tmul,
      TensorProduct.congr_tmul]
    congr 1
    rw [comp_assoc, key]
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearEquiv.dualMap_apply, comp_apply, LinearEquiv.coe_toLinearMap]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- *An automorphism of the target preserving the complement.* If $`g \circ e_1 = e_2 \circ f` for
an automorphism {lean}`e₂` of {lean}`N` with $`e_2 (H) = H`, where {lean}`H` is a complement of both
{lean}`range f` and {lean}`range g`, then, read through {lean}`H`, transport of determinant lines
along the square is the transport of the kernel line by the restriction of {lean}`e₁` multiplied by
$`\det (e_2|_H)^{-1}`. -/
theorem detLineEquivOfIsCompl_detLineCongr_of_map_eq_self [Module.Free R H] {g : M' →ₗ[R] N}
    (e₁ : M ≃ₗ[R] M') {e₂ : N ≃ₗ[R] N} (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (hH : IsCompl (range f) H) (hH' : IsCompl (range g) H) (hHH : H.map (e₂ : N →ₗ[R] N) = H)
    (z : f.detLine) :
    detLineEquivOfIsCompl hH' (f.detLineCongr e₁ e₂ h z) =
      LinearMap.det ((e₂.ofSubmodules H H hHH).symm : H →ₗ[R] H) •
        (LinearEquiv.detLineCongr
          (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h))).rTensor
          _ (detLineEquivOfIsCompl hH z) := by
  rw [detLineEquivOfIsCompl_detLineCongr e₁ e₂ h hH hH' hHH, ← map_smul,
    ← LinearEquiv.lTensor_detLineCongr_symm_dualMap_apply, ← LinearEquiv.lTensor_trans_rTensor,
    LinearEquiv.trans_apply]

end LinearMap
