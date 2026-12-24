/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Orbit
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Reindexing the weight model

The weight model
$`\mathbb{C}^{\iota} = \operatorname{EuclideanSpace}(\mathbb{R}, \iota) \times \operatorname{EuclideanSpace}(\mathbb{R}, \iota)`
of a torus action at a fixed point ({name}`TauCeti.weightRotation`, {name}`TauCeti.weightMomentMap`)
depends on its index set only up to relabelling. For an equivalence $`e : \iota \simeq \kappa`, the
coordinate permutation
{forward}`TauCeti.weightReindex` $`e : \mathbb{C}^{\iota} \simeq \mathbb{C}^{\kappa}` sends the
coordinate $`z_i` to the coordinate $`e(i)`. It preserves the standard symplectic form and the
squared radius $`\|q\|^2 + \|p\|^2`, and it carries the weight model with weights $`\alpha` to the
weight model with the relabelled weights $`\alpha \circ e^{-1}`: it intertwines the rotations by
the angles $`\theta` and $`\theta \circ e^{-1}`, and the moment maps of $`\alpha` and of
$`\alpha \circ e^{-1}`.

This is how two weight normal forms with the same weights, listed in different orders, are
compared.

## Main definitions

* {forward}`TauCeti.weightReindex` $`e`: the coordinate permutation
  $`\mathbb{C}^{\iota} \simeq \mathbb{C}^{\kappa}` along $`e : \iota \simeq \kappa`.

## Main results

* {forward}`TauCeti.stdSymplecticForm_weightReindex`: it preserves the standard symplectic form.
* {forward}`TauCeti.norm_fst_sq_add_norm_snd_sq_weightReindex`: it preserves the squared radius.
* {forward}`TauCeti.weightReindex_weightRotation`, {forward}`TauCeti.weightReindex_torusRotation`:
  it intertwines the rotations by $`\theta` and $`\theta \circ e^{-1}`.
* {forward}`TauCeti.trans_weightReindex_trans_apply`: conjugated by linear equivalences $`S_1` and
  $`S_2` out of the weight models, it intertwines the maps that $`S_1` and $`S_2` carry the matched
  rotations to.
* {forward}`TauCeti.weightMomentMap_weightReindex`: it intertwines the moment maps of $`\alpha` and
  $`\alpha \circ e^{-1}`.
-/

public section

noncomputable section

namespace TauCeti

variable {ι κ : Type*} {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]

/-- *Reindexing the weight model.* The coordinate permutation
$`\mathbb{C}^{\iota} \simeq \mathbb{C}^{\kappa}` along $`e : \iota \simeq \kappa`, sending the
coordinate $`z_i = (q_i, p_i)` of a point to the coordinate $`e(i)` of its image. -/
def weightReindex [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃L[ℝ] EuclideanSpace ℝ κ × EuclideanSpace ℝ κ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toContinuousLinearEquiv.prodCongr
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toContinuousLinearEquiv

variable [Fintype ι] [Fintype κ] (e : ι ≃ κ)

/-- The reindexing along {lean}`e` relabels both components $`q` and $`p` of a point with
{name}`LinearIsometryEquiv.piLpCongrLeft`. -/
theorem weightReindex_apply (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightReindex e x = Prod.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) x :=
  (rfl)

/-- The coordinate {lean}`k` of the first component of the reindexed point is the coordinate
{lean}`e.symm k` of the original point. -/
@[simp]
theorem weightReindex_apply_fst (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : κ) :
    (weightReindex e x).1 k = x.1 (e.symm k) := by
  simp [weightReindex, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The coordinate {lean}`k` of the second component of the reindexed point is the coordinate
{lean}`e.symm k` of the original point. -/
@[simp]
theorem weightReindex_apply_snd (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : κ) :
    (weightReindex e x).2 k = x.2 (e.symm k) := by
  simp [weightReindex, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The inverse of the reindexing along {lean}`e` is the reindexing along {lean}`e.symm`. -/
@[simp]
theorem weightReindex_symm : (weightReindex e).symm = weightReindex e.symm := by
  ext x k <;> simp [weightReindex, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The reindexing along the identity is the identity. -/
@[simp]
theorem weightReindex_refl :
    weightReindex (Equiv.refl ι) = ContinuousLinearEquiv.refl ℝ _ := by
  ext x k <;> simp

/-- *Reindexing preserves the standard symplectic form.* -/
theorem stdSymplecticForm_weightReindex (x y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm (weightReindex e x) (weightReindex e y) = stdSymplecticForm x y := by
  simp only [stdSymplecticForm_apply, weightReindex, ContinuousLinearEquiv.prodCongr_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.inner_map_map]

/-- *Reindexing preserves the squared radius* $`\|q\|^2 + \|p\|^2`. -/
@[simp]
theorem norm_fst_sq_add_norm_snd_sq_weightReindex (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖(weightReindex e x).1‖ ^ 2 + ‖(weightReindex e x).2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  simp only [weightReindex, ContinuousLinearEquiv.prodCongr_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]

/-- *Reindexing intertwines the rotations*: rotating the coordinate $`z_i` by the angle $`\theta i`
and then reindexing along {lean}`e` is rotating the coordinate $`e(i)` of the reindexed point by the
same angle. -/
theorem weightReindex_weightRotation (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightReindex e (weightRotation θ x) = weightRotation (θ ∘ e.symm) (weightReindex e x) := by
  ext k <;> simp

/-- *Relabelling weight coordinates.* Let $`S_1 : \mathbb{C}^{\iota} \simeq V_1` and
$`S_2 : \mathbb{C}^{\kappa} \simeq V_2` carry the rotations by angles {lean}`θ₁` and {lean}`θ₂` to
maps {lean}`ρ₁` and {lean}`ρ₂`. If $`e : \iota \simeq \kappa` matches the angles, then
$`S_2 \circ e \circ S_1^{-1}` intertwines {lean}`ρ₁` and {lean}`ρ₂`. -/
theorem trans_weightReindex_trans_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (S₁ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ₗ[ℝ] V₁)
    (S₂ : (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) ≃ₗ[ℝ] V₂) {θ₁ : ι → ℝ} {θ₂ : κ → ℝ}
    (hθ : θ₁ ∘ e.symm = θ₂) {ρ₁ : V₁ → V₁} {ρ₂ : V₂ → V₂}
    (hρ₁ : ∀ z, S₁ (weightRotation θ₁ z) = ρ₁ (S₁ z))
    (hρ₂ : ∀ z, S₂ (weightRotation θ₂ z) = ρ₂ (S₂ z)) (v : V₁) :
    (S₁.symm ≪≫ₗ (weightReindex e).toLinearEquiv ≪≫ₗ S₂) (ρ₁ v) =
      ρ₂ ((S₁.symm ≪≫ₗ (weightReindex e).toLinearEquiv ≪≫ₗ S₂) v) := by
  obtain ⟨z, rfl⟩ := S₁.surjective v
  simp only [LinearEquiv.trans_apply, ← hρ₁, LinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, weightReindex_weightRotation, hθ, hρ₂]

/-- *Reindexing intertwines the torus rotations*: rotating $`\mathbb{C}^{\iota}` by
$`\theta \in (\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` and then reindexing along {lean}`e` is rotating
the reindexed point by the relabelled angles {lean}`θ ∘ e.symm`. -/
theorem weightReindex_torusRotation (θ : ι → AddCircle (2 * Real.pi))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightReindex e (torusRotation θ x) = torusRotation (θ ∘ e.symm) (weightReindex e x) := by
  ext k <;> simp [torusRotation_apply_fst, torusRotation_apply_snd]

/-- *Reindexing intertwines the moment maps*: the moment map of the relabelled weights
{lean}`α ∘ e.symm` at the reindexed point is the moment map of {lean}`α` at the original point. -/
theorem weightMomentMap_weightReindex (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap (α ∘ e.symm) (weightReindex e x) = weightMomentMap α x := by
  rw [weightMomentMap_def, weightMomentMap_def]
  exact (Fintype.sum_equiv e.symm _ _ fun k ↦ by simp)

end TauCeti
