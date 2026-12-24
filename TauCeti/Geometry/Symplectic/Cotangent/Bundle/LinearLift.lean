/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Cotangent
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
public import TauCeti.Geometry.Symplectic.Cotangent.InnerProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Cotangent lifts of linear isomorphisms in global coordinates

A continuous linear equivalence
{lean}`∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (g : V ≃L[ℝ] W), True`
of real normed spaces is a diffeomorphism ({name}`ContinuousLinearEquiv.toDiffeomorph`), so it has a
cotangent lift $`T\cdot V \to T\cdot W` ({name}`Diffeomorph.cotangent`),
$`(x, p) \mapsto (g x, p \circ (dg_x)^{-1})`. The cotangent bundle of a normed space has the global
coordinates $`T\cdot V \simeq V \times V^*` ({name}`TauCeti.CotangentBundle.modelSpaceDiffeomorph`),
and in these coordinates the cotangent lift is the linear map

$`(q, p) \mapsto (g q, p \circ g^{-1})`

({name}`ContinuousLinearEquiv.cotangent`), since the differential of $`g^{-1}` is $`g^{-1}` at every
point ({forward}`ContinuousLinearEquiv.modelSpaceDiffeomorph_cotangent_toDiffeomorph`). As
diffeomorphisms, the cotangent lift of $`g` is the linear cotangent lift conjugated by the global
coordinates ({forward}`ContinuousLinearEquiv.toDiffeomorph_cotangent`). So the linear results on the
model $`V \times V^*`, such as the invariance of the Liouville form and of the canonical symplectic
form under {name}`ContinuousLinearEquiv.cotangent`, are the coordinate form of the corresponding
results on the cotangent bundle.

Two families of linear isomorphisms have explicit lifts.

* *Dilations.* Multiplication by a unit $`u` of $`\mathbb{R}` lifts to
  $`(q, p) \mapsto (u q, u^{-1} p)` ({name}`ContinuousLinearEquiv.cotangent_smulLeft`,
  {forward}`ContinuousLinearEquiv.modelSpaceDiffeomorph_cotangent_toDiffeomorph_smulLeft`):
  covectors are rescaled by the inverse factor, so that the pairing $`p(v)` of a covector with a
  tangent vector is preserved. On the line, in the coordinates
  $`T\cdot\mathbb{R} \simeq \mathbb{R} \times \mathbb{R}`, $`(q, p) \mapsto (q, p 1)`
  ({name}`TauCeti.CotangentBundle.lineDiffeomorph`), the lift of $`x \mapsto u x` is
  $`(q, a) \mapsto (u q, a / u)`
  ({forward}`ContinuousLinearEquiv.lineDiffeomorph_cotangent_toDiffeomorph_smulLeft`).
* *Isometries.* For finite-dimensional inner product spaces, identify the covector $`p` with the
  vector $`y` such that $`p = \langle y, \cdot \rangle` ({name}`TauCeti.cotangentInnerEquiv`). A
  linear isometry equivalence $`R` then lifts to $`(x, y) \mapsto (R x, R y)`
  ({name}`LinearIsometryEquiv.cotangent_cotangentInnerEquiv`,
  {forward}`LinearIsometryEquiv.cotangentInnerEquiv_symm_modelSpaceDiffeomorph_cotangent`): the lift
  of a rotation rotates position and momentum together.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.3 (cotangent lifts and their coordinate form).
-/

public section

noncomputable section

open Bundle TauCeti TauCeti.CotangentBundle
open scoped Manifold InnerProductSpace

namespace ContinuousLinearEquiv

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- *The cotangent lift of a linear isomorphism in global coordinates.* In the coordinates
$`T\cdot V \simeq V \times V^*` and $`T\cdot W \simeq W \times W^*`, the cotangent lift of a
continuous linear equivalence {lean}`g : V ≃L[ℝ] W` is the linear cotangent lift
$`(q, p) \mapsto (g q, p \circ g^{-1})`. -/
theorem modelSpaceDiffeomorph_cotangent_toDiffeomorph (g : V ≃L[ℝ] W)
    (z : CotangentBundle 𝓘(ℝ, V) V) :
    modelSpaceDiffeomorph W (g.toDiffeomorph.cotangent z) =
      g.cotangent (modelSpaceDiffeomorph V z) := by
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun w ↦ ?_)
  · rw [cotangent_apply_fst, fst_modelSpaceDiffeomorph, fst_modelSpaceDiffeomorph,
      Diffeomorph.proj_cotangent, coe_toDiffeomorph]
  · have hd : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, V) g.toDiffeomorph.symm (g z.proj) w = g.symm w := by
      rw [← symm_toDiffeomorph, coe_toDiffeomorph, mfderiv_eq_fderiv, g.symm.fderiv]
      -- `g.symm` conjugated by the identifications `NormedSpace.fromTangentSpace` of the tangent
      -- spaces of the model spaces with the spaces themselves, which are identities.
      rfl
    rw [cotangent_apply_snd_apply, snd_modelSpaceDiffeomorph, snd_modelSpaceDiffeomorph]
    exact (Diffeomorph.cotangent_snd_apply _ z w).trans (congrArg z.snd hd)

/-- *The cotangent lift of a linear isomorphism is linear.* The cotangent lift of a continuous
linear equivalence {lean}`g : V ≃L[ℝ] W` is the linear cotangent lift
$`(q, p) \mapsto (g q, p \circ g^{-1})`, conjugated by the global coordinates
$`T\cdot V \simeq V \times V^*` and $`T\cdot W \simeq W \times W^*`. -/
theorem toDiffeomorph_cotangent (g : V ≃L[ℝ] W) :
    g.toDiffeomorph.cotangent = (modelSpaceDiffeomorph V).trans
      (g.cotangent.toDiffeomorph.trans (modelSpaceDiffeomorph W).symm) :=
  Diffeomorph.ext fun z ↦ by
    rw [Diffeomorph.coe_trans, Diffeomorph.coe_trans, Function.comp_apply, Function.comp_apply,
      coe_toDiffeomorph, ← modelSpaceDiffeomorph_cotangent_toDiffeomorph,
      Diffeomorph.symm_apply_apply]

/-- *The cotangent lift of a dilation.* In the coordinates $`T\cdot V \simeq V \times V^*`, the
cotangent lift of the dilation $`x \mapsto u x` by a unit {lean}`u` of $`\mathbb{R}` is
$`(q, p) \mapsto (u q, u^{-1} p)`. -/
theorem modelSpaceDiffeomorph_cotangent_toDiffeomorph_smulLeft (u : ℝˣ)
    (z : CotangentBundle 𝓘(ℝ, V) V) :
    modelSpaceDiffeomorph V ((smulLeft u : V ≃L[ℝ] V).toDiffeomorph.cotangent z) =
      (u • (modelSpaceDiffeomorph V z).1, u⁻¹ • (modelSpaceDiffeomorph V z).2) := by
  rw [modelSpaceDiffeomorph_cotangent_toDiffeomorph, cotangent_smulLeft]

/-- *The cotangent lift of a dilation of the line.* In the coordinates
$`T\cdot\mathbb{R} \simeq \mathbb{R} \times \mathbb{R}`, $`(q, p) \mapsto (q, p 1)`, the cotangent
lift of $`x \mapsto u x` for a unit {lean}`u` of $`\mathbb{R}` is $`(q, a) \mapsto (u q, a / u)`. -/
theorem lineDiffeomorph_cotangent_toDiffeomorph_smulLeft (u : ℝˣ)
    (z : CotangentBundle 𝓘(ℝ) ℝ) :
    lineDiffeomorph ℝ ((smulLeft u : ℝ ≃L[ℝ] ℝ).toDiffeomorph.cotangent z) =
      (u * (lineDiffeomorph ℝ z).1, (lineDiffeomorph ℝ z).2 / u) := by
  have h := modelSpaceDiffeomorph_cotangent_toDiffeomorph_smulLeft u z
  have h₁ : ((smulLeft u : ℝ ≃L[ℝ] ℝ).toDiffeomorph.cotangent z).proj = u * z.proj := by
    have h' := congrArg Prod.fst h
    rwa [fst_modelSpaceDiffeomorph, fst_modelSpaceDiffeomorph, Units.smul_def, smul_eq_mul] at h'
  have h₂ : ((smulLeft u : ℝ ≃L[ℝ] ℝ).toDiffeomorph.cotangent z).snd (1 : ℝ) =
      z.snd (1 : ℝ) / u := by
    have h' := congrArg (fun x : ℝ × (ℝ →L[ℝ] ℝ) ↦ x.2 1) h
    simp only [snd_modelSpaceDiffeomorph] at h'
    rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
    -- The action of the unit `u⁻¹` on covectors is that of the real number `↑u⁻¹`.
    exact h'.trans rfl
  rw [lineDiffeomorph_apply, lineDiffeomorph_apply]
  exact Prod.ext h₁ h₂

end ContinuousLinearEquiv

namespace LinearIsometryEquiv

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- *The cotangent lift of an isometry applies it to both position and momentum.* Read the cotangent
bundles of finite-dimensional inner product spaces in the coordinates $`(x, y)`, with the covector
$`p = \langle y, \cdot \rangle` at $`x` ({name}`TauCeti.CotangentBundle.modelSpaceDiffeomorph`
followed by the inverse of {name}`TauCeti.cotangentInnerEquiv`). Then the cotangent lift of a linear
isometry equivalence {lean}`R` is $`(x, y) \mapsto (R x, R y)`. For a rotation of the plane, it is
the same rotation of both factors. -/
theorem cotangentInnerEquiv_symm_modelSpaceDiffeomorph_cotangent (R : V ≃ₗᵢ[ℝ] W)
    (z : CotangentBundle 𝓘(ℝ, V) V) :
    cotangentInnerEquiv.symm
        (modelSpaceDiffeomorph W (R.toContinuousLinearEquiv.toDiffeomorph.cotangent z)) =
      Prod.map R R (cotangentInnerEquiv.symm (modelSpaceDiffeomorph V z)) := by
  rw [ContinuousLinearEquiv.modelSpaceDiffeomorph_cotangent_toDiffeomorph,
    ContinuousLinearEquiv.symm_apply_eq, ← cotangent_cotangentInnerEquiv,
    ContinuousLinearEquiv.apply_symm_apply]

end LinearIsometryEquiv
