/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Gluing
public import TauCeti.LinearAlgebra.Determinant.Surjective
import TauCeti.LinearAlgebra.Determinant.DirectSum.Bijective
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing surjective operators without stabilizers

The determinant line of a surjective operator $`D` is the determinant line of its kernel
({name}`LinearMap.detLineEquivOfSurjective`), so an orientation of a regular operator is an
orientation of its kernel. This file shows that, for surjective operators, the stabilized
constructions of {module}`TauCeti.Analysis.Fredholm.DeterminantLine.Basic` and
{module}`TauCeti.Analysis.Fredholm.DeterminantLine.Gluing` reduce to the kernels when the
stabilizing spaces are zero, as for the stabilizations by the zero maps on {name}`Unit` that are
used for regular pieces.

* *Stabilization*
  ({forward}`ContinuousLinearMap.detLineEquivOfSurjective_detLineStabilizationEquiv`). If the
  stabilizing space $`\Lambda` of $`D` is zero, the inclusion $`x \mapsto (x, 0)` is an isomorphism
  $`\ker D \simeq \ker(\operatorname{coprod}(D, D_2))`
  ({name}`ContinuousLinearMap.kerCoprodHomEquiv`), and the normalized stabilization isomorphism
  sends $`a \otimes \varphi`, for $`a \in \det(\ker D)` transported along it, to $`a` times the
  value of $`\varphi` at the empty exterior product of $`\Lambda`.
* *Gluing* ({forward}`ContinuousLinearMap.detLineEquivOfSurjective_detLineGluingEquiv`). If the
  operators $`D_1`, $`D_2` and $`D` are onto and their stabilizing spaces are zero, a gluing map
  $`g : \ker(\operatorname{coprod}(D_1, \iota_1)) \times \ker(\operatorname{coprod}(D_2, \iota_2)) \simeq \ker(\operatorname{coprod}(D, j))`
  is an isomorphism $`g' : \ker D_1 \times \ker D_2 \simeq \ker D` on the kernels themselves, and
  the gluing isomorphism $`\det D_1 \otimes \det D_2 \simeq \det D`
  ({name}`ContinuousLinearMap.detLineGluingEquiv`) is, read through the kernels, the exterior
  product $`\det(\ker D_1) \otimes \det(\ker D_2) \simeq \det(\ker D_1 \times \ker D_2)`
  ({name}`TauCeti.detLineProdEquiv`) transported along $`g'`. No sign appears.

So the orientation glued from orientations $`a` of $`\ker D_1` and $`b` of $`\ker D_2` is the
orientation of $`\ker D` given by the images under $`g'` of an oriented basis of $`\ker D_1`
followed by one of $`\ker D_2`. For a rigid piece, $`\ker D_1 = 0`, this is the transport of $`b`
along the gluing map $`\ker D_2 \simeq \ker D`. In particular, if $`\ker D_2` is a line, the glued
orientation of $`\ker D` is the one given by the glued kernel vector; the intended application is at
the boundary of one-dimensional moduli spaces, which this file does not treat.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles and stabilization).
-/

public section

open Module TensorProduct

namespace ContinuousLinearMap

section Stabilization

variable {𝕜 E Λ F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F] [Subsingleton Λ]

variable {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ]

/-- *Stabilizing a surjective operator by a zero space.* Let {lean}`D₁` be onto, with
finite-dimensional kernel, and let {lean}`Λ` be zero. Read through the identification of the
determinant line of {lean}`D₁` with that of its kernel ({name}`LinearMap.detLineEquivOfSurjective`),
the normalized stabilization isomorphism ({name}`ContinuousLinearMap.detLineStabilizationEquiv`)
sends $`a \otimes \varphi`, for {lean}`a` in the determinant line of $`\ker D_1` transported to the
stabilized kernel along {name}`ContinuousLinearMap.kerCoprodHomEquiv`, to {lean}`a` times the value
of {lean}`φ` at the empty exterior product of {lean}`Λ`. -/
theorem detLineEquivOfSurjective_detLineStabilizationEquiv (hD₁ : Function.Surjective D₁)
    (h : Function.Surjective (D₁.coprod D₂)) (a : TauCeti.detLine 𝕜 D₁.ker)
    (φ : Dual 𝕜 (TauCeti.detLine 𝕜 Λ)) :
    LinearMap.detLineEquivOfSurjective (f := (D₁ : E →ₗ[𝕜] F)) hD₁
        (detLineStabilizationEquiv D₁ D₂ h ((kerCoprodHomEquiv D₁ D₂).detLineCongr a ⊗ₜ φ)) =
      φ ((TauCeti.detLineEquivOfFinrankEqZero finrank_zero_of_subsingleton).symm 1) • a := by
  have hcoker := LinearMap.finrank_quotient_range_eq_zero_of_surjective
    (f := (D₁ : E →ₗ[𝕜] F)) hD₁
  have hpar : finrank 𝕜 (parameterProj D₁ D₂).range = 0 := finrank_zero_of_subsingleton
  have hΛ : finrank 𝕜 Λ = 0 := finrank_zero_of_subsingleton
  -- The determinant line of `ker D₁` is spanned by exterior products, on which both sides are
  -- computed by `ContinuousLinearMap.detLineCoprodEquiv_tmul`.
  have hmem : a ∈ Submodule.span 𝕜 (Set.range (exteriorPower.ιMulti 𝕜 (M := D₁.ker) _)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hmem using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    let v : Fin (finrank 𝕜 (parameterProj D₁ D₂).range) → (D₁.coprod D₂).ker :=
      fun i ↦ (Fin.cast hpar i).elim0
    let z : Fin (finrank 𝕜 (F ⧸ D₁.range)) → Λ := fun i ↦ (Fin.cast hcoker i).elim0
    have h₁ := detLineCoprodEquiv_tmul h u v z
      (β := (kerCoprodHomEquiv D₁ D₂).detLineCongr (exteriorPower.ιMulti 𝕜 _ u))
      (γ := (TauCeti.detLineEquivOfFinrankEqZero hΛ).symm 1) ?_ ?_ φ
    · rw [detLineStabilizationEquiv_apply, map_smul,
        LinearMap.detLineEquivOfSurjective_apply hD₁ (parameterToCoker D₁ D₂ ∘ z), h₁, hcoker,
        zero_mul, pow_zero, one_smul]
    · rw [LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ (exteriorPower.ιMulti_apply_coe _ _ u),
        TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_right hpar, coe_kerCoprodHomEquiv]
    · rw [TauCeti.detLineEquivOfFinrankEqZero_symm_one, exteriorPower.ιMulti_apply_coe,
        TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero hΛ, TauCeti.ExteriorAlgebra.ιMulti_of_eq_zero]
      rw [hpar, hcoker]
  | zero =>
    rw [LinearEquiv.map_zero, TensorProduct.zero_tmul, LinearEquiv.map_zero, LinearEquiv.map_zero,
      smul_zero]
  | add a b _ _ ha hb =>
    rw [LinearEquiv.map_add, TensorProduct.add_tmul, LinearEquiv.map_add, LinearEquiv.map_add, ha,
      hb, smul_add]
  | smul c a _ ha =>
    rw [LinearEquiv.map_smul, ← TensorProduct.smul_tmul', LinearEquiv.map_smul,
      LinearEquiv.map_smul, ha, smul_comm]

end Stabilization

section Gluing

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {𝕜 E₁ S₁ F₁ E₂ S₂ F₂ E F : Type*} [Field 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup S₁] [Module 𝕜 S₁] [TopologicalSpace S₁]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁] [ContinuousAdd F₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup S₂] [Module 𝕜 S₂] [TopologicalSpace S₂]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂] [ContinuousAdd F₂]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  {D₁ : E₁ →L[𝕜] F₁} {ι₁ : S₁ →L[𝕜] F₁} {D₂ : E₂ →L[𝕜] F₂} {ι₂ : S₂ →L[𝕜] F₂}
  {D : E →L[𝕜] F} {j : S₁ × S₂ →L[𝕜] F}
  [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 D₂.ker] [FiniteDimensional 𝕜 D.ker]
  [Subsingleton S₁] [Subsingleton S₂] [FiniteDimensional 𝕜 S₁] [FiniteDimensional 𝕜 S₂]

/-- *Gluing surjective operators stabilized by zero spaces.* Let {lean}`D₁`, {lean}`D₂` and
{lean}`D` be onto, with finite-dimensional kernels, and stabilized by zero spaces {lean}`S₁`,
{lean}`S₂` and $`S_1 \times S_2`. Let
$`g : \ker(\operatorname{coprod}(D_1, \iota_1)) \times \ker(\operatorname{coprod}(D_2, \iota_2)) \simeq \ker(\operatorname{coprod}(D, j))`
be a gluing isomorphism of the stabilized kernels, and
$`g' : \ker D_1 \times \ker D_2 \simeq \ker D` the isomorphism it induces on the kernels: the first
component of $`g ((k_1, 0), (k_2, 0))` is $`g' (k_1, k_2)`. Then, read through the identifications
of the determinant lines of {lean}`D₁`, {lean}`D₂` and {lean}`D` with those of their kernels
({name}`LinearMap.detLineEquivOfSurjective`), the gluing isomorphism
({name}`ContinuousLinearMap.detLineGluingEquiv`) sends $`a \otimes b` to the exterior product
{name}`TauCeti.detLineProdEquiv` of {lean}`a` and {lean}`b` transported along {lean}`g'`, with no
sign. -/
theorem detLineEquivOfSurjective_detLineGluingEquiv (hD₁ : Function.Surjective D₁)
    (hD₂ : Function.Surjective D₂) (hD : Function.Surjective D)
    (h₁ : Function.Surjective (D₁.coprod ι₁)) (h₂ : Function.Surjective (D₂.coprod ι₂))
    (h : Function.Surjective (D.coprod j))
    (g : ((D₁.coprod ι₁).ker × (D₂.coprod ι₂).ker) ≃ₗ[𝕜] (D.coprod j).ker)
    (g' : (D₁.ker × D₂.ker) ≃ₗ[𝕜] D.ker)
    (hg : ∀ k : D₁.ker × D₂.ker,
      (g (kerCoprodHom D₁ ι₁ k.1, kerCoprodHom D₂ ι₂ k.2) : E × (S₁ × S₂)).1 = (g' k : E))
    (a : TauCeti.detLine 𝕜 D₁.ker) (b : TauCeti.detLine 𝕜 D₂.ker) :
    LinearMap.detLineEquivOfSurjective (f := (D : E →ₗ[𝕜] F)) hD
        (detLineGluingEquiv h₁ h₂ h g
          ((LinearMap.detLineEquivOfSurjective (f := (D₁ : E₁ →ₗ[𝕜] F₁)) hD₁).symm a ⊗ₜ
            (LinearMap.detLineEquivOfSurjective (f := (D₂ : E₂ →ₗ[𝕜] F₂)) hD₂).symm b)) =
      g'.detLineCongr (TauCeti.detLineProdEquiv 𝕜 _ _ (a ⊗ₜ b)) := by
  have hS₁ : finrank 𝕜 S₁ = 0 := finrank_zero_of_subsingleton
  have hS₂ : finrank 𝕜 S₂ = 0 := finrank_zero_of_subsingleton
  -- The functionals taking the value `1` at the empty exterior products of the stabilizing spaces.
  set φ₁ : Dual 𝕜 (TauCeti.detLine 𝕜 S₁) := (TauCeti.detLineEquivOfFinrankEqZero hS₁).toLinearMap
  set φ₂ : Dual 𝕜 (TauCeti.detLine 𝕜 S₂) := (TauCeti.detLineEquivOfFinrankEqZero hS₂).toLinearMap
  -- Each piece is the stabilization of its kernel line tensored with that functional.
  have hpiece₁ : (LinearMap.detLineEquivOfSurjective (f := (D₁ : E₁ →ₗ[𝕜] F₁)) hD₁).symm a =
      detLineStabilizationEquiv D₁ ι₁ h₁ ((kerCoprodHomEquiv D₁ ι₁).detLineCongr a ⊗ₜ φ₁) := by
    rw [LinearEquiv.symm_apply_eq, detLineEquivOfSurjective_detLineStabilizationEquiv hD₁ h₁]
    simp [φ₁]
  have hpiece₂ : (LinearMap.detLineEquivOfSurjective (f := (D₂ : E₂ →ₗ[𝕜] F₂)) hD₂).symm b =
      detLineStabilizationEquiv D₂ ι₂ h₂ ((kerCoprodHomEquiv D₂ ι₂).detLineCongr b ⊗ₜ φ₂) := by
    rw [LinearEquiv.symm_apply_eq, detLineEquivOfSurjective_detLineStabilizationEquiv hD₂ h₂]
    simp [φ₂]
  -- The stabilized gluing map restricts to `g'` on the kernels.
  have hgg : ((kerCoprodHomEquiv D₁ ι₁).prodCongr (kerCoprodHomEquiv D₂ ι₂)).trans g =
      g'.trans (kerCoprodHomEquiv D j) :=
    LinearEquiv.ext fun k ↦ Subtype.ext (Prod.ext (by
      simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, coe_kerCoprodHomEquiv,
        kerCoprodHom_apply]
      exact hg k) (Subsingleton.elim _ _))
  -- The product of the two functionals takes the value `1` at the empty exterior product.
  have hφ : TauCeti.detLineDualProdEquiv 𝕜 S₁ S₂ (φ₁ ⊗ₜ φ₂)
      ((TauCeti.detLineEquivOfFinrankEqZero finrank_zero_of_subsingleton).symm 1) = 1 := by
    rw [← TauCeti.detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul_symm_one hS₁ hS₂,
      TauCeti.detLineDualProdEquiv_tmul_apply]
    simp [φ₁, φ₂]
  rw [hpiece₁, hpiece₂, detLineGluingEquiv_detLineStabilizationEquiv_tmul]
  simp only [hS₁, zero_mul, pow_zero, one_smul]
  have hnat := TauCeti.detLineCongr_prodCongr_detLineProdEquiv (kerCoprodHomEquiv D₁ ι₁)
    (kerCoprodHomEquiv D₂ ι₂) (a ⊗ₜ b)
  rw [TensorProduct.congr_tmul] at hnat
  -- Transporting along `g` after the inclusions of the kernels is transporting along `g'`.
  have hk : ∀ x, g.detLineCongr
      (((kerCoprodHomEquiv D₁ ι₁).prodCongr (kerCoprodHomEquiv D₂ ι₂)).detLineCongr x) =
        (kerCoprodHomEquiv D j).detLineCongr (g'.detLineCongr x) := fun x ↦ by
    rw [← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans, hgg,
      LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply]
  rw [TauCeti.detLineTensorDualProdEquiv_tmul, LinearEquiv.rTensor_tmul, ← hnat, hk,
    detLineEquivOfSurjective_detLineStabilizationEquiv hD h, hφ, one_smul]

end Gluing

end ContinuousLinearMap
