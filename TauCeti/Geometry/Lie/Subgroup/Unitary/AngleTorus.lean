/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Kostant
public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.Algebra.Pi
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Projectivization.Signs
import TauCeti.Algebra.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal torus of $`U(n)` in angle coordinates

The torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` of angles, as the multiplicative Lie group
$`\operatorname{Multiplicative}(\iota \to \operatorname{AddCircle}(2\pi))`, parametrizes the
diagonal torus of the unitary group $`U(\iota)` by

$`\theta \mapsto \operatorname{diag}(e^{i\theta_1}, \ldots, e^{i\theta_n})`
({forward}`TauCeti.unitaryAngleTorusHom`),

the composite of the angle maps {name}`AddCircle.toCircle` with the parametrization
{name}`TauCeti.unitaryTorusHom` of the diagonal torus by circles. This file shows that it is a
smooth homomorphism ({forward}`TauCeti.contMDiff_unitaryAngleTorusHom`), and that its differential
at the identity sends $`\theta \in \mathbb{R}^{\iota}`, the Lie algebra of the angle torus, to the
diagonal skew-Hermitian matrix $`i \operatorname{diag}(\theta)`
({forward}`TauCeti.unitaryLieAlgebraEquiv_groupLieAlgebraMap_unitaryAngleTorusHom`), the matrix
{name}`TauCeti.unitaryTorusLieMap` ι θ.

Acting on the projective space $`\mathbb{P}(\mathbb{C}^{\iota})` through
{name}`Matrix.UnitaryGroup.toGL`, the diagonal torus fixes exactly the coordinate points $`[e_i]`
({forward}`TauCeti.toGL_unitaryAngleTorusHom_smul_mk_single`,
{forward}`TauCeti.forall_toGL_unitaryAngleTorusHom_smul_eq_iff`): the class of $`\pi e_k` acts as
the reflection negating the $`k`-th coordinate, whose only fixed point off the hyperplane $`v_k = 0`
is $`[e_k]` ({name}`TauCeti.eq_mk_single_of_mulSingle_neg_one_smul_eq`).

So an action of $`U(\iota)` with moment map $`\mu : M \to \mathfrak{u}(\iota)^*`, restricted to the
angle torus along this homomorphism
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_monoidHom`),
has the moment map $`x \mapsto (\theta \mapsto \mu(x)(i \operatorname{diag}(\theta)))`, whose
coordinates are the diagonal of the Hermitian matrix of $`\mu(x)`
({name}`TauCeti.apply_unitaryTorusLieMap`).

## Main declarations

* {forward}`TauCeti.unitaryAngleTorusHom` ι: the homomorphism
  $`\theta \mapsto \operatorname{diag}(e^{i\theta_k})` from the angle torus onto the diagonal torus
  of $`U(\iota)`.
* {forward}`TauCeti.contMDiff_unitaryAngleTorusHom`: it is smooth.
* {forward}`TauCeti.unitaryLieAlgebraEquiv_groupLieAlgebraMap_unitaryAngleTorusHom`: its
  differential at the identity is $`\theta \mapsto i \operatorname{diag}(\theta)`.
* {forward}`TauCeti.forall_toGL_unitaryAngleTorusHom_smul_eq_iff`: the points of
  $`\mathbb{P}(\mathbb{C}^{\iota})` fixed by the diagonal torus are the coordinate points.
-/

public section

noncomputable section

open Complex Matrix Manifold
open scoped Matrix.Norms.L2Operator ContDiff Manifold Real LinearAlgebra.Projectivization

attribute [local instance] Matrix.l2OpNormedAlgebraReal

local instance factTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

namespace TauCeti

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The *diagonal torus of $`U(\iota)` in angle coordinates*: the homomorphism
$`\theta \mapsto \operatorname{diag}(e^{i\theta_k})` from the angle torus
$`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` to the unitary group. -/
def unitaryAngleTorusHom : Multiplicative (ι → AddCircle (2 * π)) →* unitaryGroup ι ℂ where
  toFun θ := unitaryTorusHom ι fun k ↦ (θ.toAdd k).toCircle
  map_one' := by
    rw [← map_one (unitaryTorusHom ι)]
    congr 1
    funext k
    simp
  map_mul' θ θ' := by
    rw [← map_mul]
    congr 1
    funext k
    simp [AddCircle.toCircle_add]

variable {ι}

theorem unitaryAngleTorusHom_apply (θ : Multiplicative (ι → AddCircle (2 * π))) :
    unitaryAngleTorusHom ι θ = unitaryTorusHom ι fun k ↦ (θ.toAdd k).toCircle :=
  (rfl)

/-- As a matrix, {lean}`TauCeti.unitaryAngleTorusHom ι θ` is the diagonal matrix with entries the
points $`e^{i\theta_k}` of the unit circle. -/
@[simp]
theorem coe_unitaryAngleTorusHom (θ : Multiplicative (ι → AddCircle (2 * π))) :
    (unitaryAngleTorusHom ι θ : Matrix ι ι ℂ) = diagonal fun k ↦ ((θ.toAdd k).toCircle : ℂ) := by
  rw [unitaryAngleTorusHom_apply, coe_unitaryTorusHom]

/-- The diagonal unitary matrix of $`\theta^{-1}` is the entrywise conjugate of that of {lean}`θ`.
-/
theorem coe_unitaryAngleTorusHom_inv (θ : Multiplicative (ι → AddCircle (2 * π))) :
    (unitaryAngleTorusHom ι θ⁻¹ : Matrix ι ι ℂ) =
      diagonal fun k ↦ (starRingEnd ℂ) ((θ.toAdd k).toCircle : ℂ) := by
  rw [coe_unitaryAngleTorusHom]
  congr 1
  funext k
  rw [toAdd_inv, Pi.neg_apply, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

/-- At the class of $`t \in \mathbb{R}^{\iota}`, the angle torus homomorphism is the diagonal matrix
$`\operatorname{diag}(e^{i t_k})`. -/
theorem coe_unitaryAngleTorusHom_ofAdd_coe (t : ι → ℝ) :
    (unitaryAngleTorusHom ι (Multiplicative.ofAdd fun k ↦ (t k : AddCircle (2 * π))) :
        Matrix ι ι ℂ) = diagonal fun k ↦ exp (t k * I) := by
  rw [unitaryAngleTorusHom_apply, coe_unitaryTorusHom]
  congr 1
  funext k
  rw [toAdd_ofAdd, AddCircle.toCircle_apply_mk, div_self (by positivity), one_mul, Circle.coe_exp]

/-- *The angle torus homomorphism is smooth.* -/
theorem contMDiff_unitaryAngleTorusHom :
    ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (Unitary.model (Matrix ι ι ℂ)) ∞
      (unitaryAngleTorusHom ι) := by
  rw [Unitary.contMDiff_iff]
  -- Read on the cover `ℝ^ι`, the homomorphism is `t ↦ diag(e^{i tₖ})`.
  refine ((AddCircle.isLocalDiffeomorph_coe_pi (fun _ : ι ↦ 2 * π) ∞).contMDiff_comp_iff
    (fun θ ↦ AddCircle.exists_pi_coe_eq θ) le_rfl).1 ?_
  have h : ContDiff ℝ ∞ fun t : ι → ℝ ↦ diagonal fun k ↦ exp (t k * I) :=
    (diagonalLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun k ↦ ((ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).contDiff).mul
          (contDiff_const (c := I))).cexp)
  exact h.contMDiff.congr fun t ↦ coe_unitaryAngleTorusHom_ofAdd_coe t

/-- Into the matrices, the angle torus homomorphism has derivative
$`\theta \mapsto i \operatorname{diag}(\theta)` at the identity. -/
private theorem hasMFDerivAt_val_comp_unitaryAngleTorusHom :
    HasMFDerivAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ, Matrix ι ι ℂ)
      (Subtype.val ∘ unitaryAngleTorusHom ι) 1
      ((diagonalLinearMap ι ℝ ℂ).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ (ContinuousLinearMap.proj k).smulRight I)) := by
  have hdiff : MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 𝓘(ℝ, Matrix ι ι ℂ)
      (Subtype.val ∘ unitaryAngleTorusHom ι) 1 :=
    (Unitary.contMDiff_val.comp contMDiff_unitaryAngleTorusHom).mdifferentiableAt (by simp)
  -- On the cover `ℝ^ι` the composite is `t ↦ diag(e^{i tₖ})`, and the covering map has derivative
  -- the identity at `0`.
  have h₁ := hdiff.hasMFDerivAt.comp (0 : ι → ℝ)
    (AddCircle.hasMFDerivAt_coe_pi (fun _ : ι ↦ 2 * π) 0)
  have h₂ : HasMFDerivAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, Matrix ι ι ℂ)
      ((Subtype.val ∘ unitaryAngleTorusHom ι) ∘ fun t : ι → ℝ ↦ fun k ↦ (t k : AddCircle (2 * π)))
      0 ((diagonalLinearMap ι ℝ ℂ).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ (ContinuousLinearMap.proj k).smulRight I)) := by
    have hd : HasFDerivAt (fun t : ι → ℝ ↦ diagonal fun k ↦ exp (t k * I))
        ((diagonalLinearMap ι ℝ ℂ).toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k ↦ (ContinuousLinearMap.proj k).smulRight I)) 0 := by
      refine (diagonalLinearMap ι ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp 0
        (hasFDerivAt_pi.2 fun k ↦ ?_)
      refine ((((ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k)
        ).hasFDerivAt (x := 0)).mul_const I).cexp).congr_fderiv ?_
      ext v
      simp [mul_comm]
    exact hd.hasMFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall coe_unitaryAngleTorusHom_ofAdd_coe)
  exact hdiff.hasMFDerivAt.congr_mfderiv
    ((ContinuousLinearMap.comp_id _).symm.trans (h₁.mfderiv.symm.trans h₂.mfderiv))

/-- *The differential of the angle torus homomorphism.* At the identity, the homomorphism
$`\theta \mapsto \operatorname{diag}(e^{i\theta_k})` has differential
$`\theta \mapsto i \operatorname{diag}(\theta)`: under the identification of the Lie algebra of
$`U(\iota)` with the skew-Hermitian matrices, it sends $`\theta \in \mathbb{R}^{\iota}` to
{lean}`TauCeti.unitaryTorusLieMap ι θ`. -/
theorem unitaryLieAlgebraEquiv_groupLieAlgebraMap_unitaryAngleTorusHom (θ : ι → ℝ) :
    unitaryLieAlgebraEquiv ι ((unitaryAngleTorusHom ι).groupLieAlgebraMap
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (Unitary.model (Matrix ι ι ℂ)) θ) =
      unitaryTorusLieMap ι θ := by
  set φ := unitaryAngleTorusHom ι
  have hφ : MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (Unitary.model (Matrix ι ι ℂ)) φ 1 :=
    contMDiff_unitaryAngleTorusHom.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (Unitary.model (Matrix ι ι ℂ)) 𝓘(ℝ, Matrix ι ι ℂ)
      (Subtype.val : unitaryGroup ι ℂ → Matrix ι ι ℂ) (φ 1) :=
    Unitary.contMDiff_val.mdifferentiableAt (by simp)
  have hd : φ.groupLieAlgebraMap (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (Unitary.model (Matrix ι ι ℂ)) θ =
      mfderiv (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (Unitary.model (Matrix ι ι ℂ)) φ 1 θ :=
    MonoidHom.groupLieAlgebraMap_apply _ _ θ
  refine Subtype.ext ?_
  rw [coe_unitaryLieAlgebraEquiv_apply, coe_unitaryTorusLieMap_apply, hd]
  -- `tangentSpaceCastModel` is the identity of the model space; Mathlib states no lemma for it.
  change mfderiv (Unitary.model (Matrix ι ι ℂ)) 𝓘(ℝ, Matrix ι ι ℂ) Subtype.val
    (1 : unitaryGroup ι ℂ)
    (mfderiv (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (Unitary.model (Matrix ι ι ℂ)) φ 1 θ) = _
  have hL : ((diagonalLinearMap ι ℝ ℂ).toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k ↦ (ContinuousLinearMap.proj k).smulRight I)) θ =
      diagonal fun k ↦ I * θ k := by
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      diagonalLinearMap_apply]
    funext k
    simp [mul_comm]
  rw [← map_one φ]
  exact (mfderiv_comp_apply (1 : Multiplicative (ι → AddCircle (2 * π))) hval hφ θ).symm.trans
    ((congrArg (· θ) hasMFDerivAt_val_comp_unitaryAngleTorusHom.mfderiv).trans hL)

/-! ### Fixed points on projective space -/

/-- *The diagonal torus fixes the coordinate points.* Every diagonal unitary matrix
$`\operatorname{diag}(e^{i\theta_k})` fixes the coordinate point $`[e_i]` of
$`\mathbb{P}(\mathbb{C}^{\iota})`. -/
theorem toGL_unitaryAngleTorusHom_smul_mk_single (θ : Multiplicative (ι → AddCircle (2 * π)))
    (i : ι) :
    UnitaryGroup.toGL (unitaryAngleTorusHom ι θ) •
        Projectivization.mk ℂ (Pi.single i 1 : ι → ℂ) (by simp) =
      Projectivization.mk ℂ (Pi.single i 1 : ι → ℂ) (by simp) := by
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨((θ.toAdd i).toCircle : ℂ), funext fun j ↦ ?_⟩
  rw [UnitaryGroup.toGL_smul, coe_unitaryAngleTorusHom, mulVec_diagonal]
  rcases eq_or_ne j i with rfl | hj <;> simp [*]

/-- *The fixed points of the diagonal torus on $`\mathbb{P}(\mathbb{C}^{\iota})` are the coordinate
points.* A point of $`\mathbb{P}(\mathbb{C}^{\iota})` is fixed by every diagonal unitary matrix
$`\operatorname{diag}(e^{i\theta_k})` exactly when it is a coordinate point $`[e_i]`. -/
theorem forall_toGL_unitaryAngleTorusHom_smul_eq_iff {p : ℙ ℂ (ι → ℂ)} :
    (∀ θ, UnitaryGroup.toGL (unitaryAngleTorusHom ι θ) • p = p) ↔
      ∃ i, p = Projectivization.mk ℂ (Pi.single i 1 : ι → ℂ) (by simp) := by
  refine ⟨fun hp ↦ ?_, fun ⟨i, hi⟩ θ ↦ hi ▸ toGL_unitaryAngleTorusHom_smul_mk_single θ i⟩
  -- The matrix `diag(-1 at k, 1 elsewhere)`, the class of `π eₖ`, acts as the reflection
  -- negating the `k`-th coordinate.
  have hrefl (k : ι) (q : ℙ ℂ (ι → ℂ)) :
      UnitaryGroup.toGL (unitaryAngleTorusHom ι
          (Multiplicative.ofAdd fun l ↦ ((Pi.single k π : ι → ℝ) l : AddCircle (2 * π)))) • q =
        (Pi.mulSingle k (-1) : ι → ℤˣ) • q := by
    induction q using Projectivization.ind with | h v hv => ?_
    rw [Projectivization.smul_mk, Projectivization.smul_mk]
    congr 1
    funext j
    rw [UnitaryGroup.toGL_smul, coe_unitaryAngleTorusHom_ofAdd_coe, mulVec_diagonal]
    rcases eq_or_ne j k with rfl | hj <;>
      simp [*, Pi.mulSingle_eq_of_ne, Units.smul_def, exp_pi_mul_I]
  obtain ⟨k, hk⟩ := Projectivization.exists_mem_affineOpen p
  exact ⟨k, eq_mk_single_of_mulSingle_neg_one_smul_eq ((hrefl k p).symm.trans (hp _)) hk⟩

end TauCeti
