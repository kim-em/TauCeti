/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Family
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The volume form of the standard contact form

Let $`V` be a real inner product space with an orthonormal basis $`b_0, \ldots, b_{n-1}`, and let
$`\alpha = dz - \langle p, dq \rangle` be the standard contact form
{name}`TauCeti.innerProductContactForm` on $`V \times V \times \mathbb{R}`, with coordinates
$`(q, p, z)`. Reading $`q` and $`p` in the basis gives coordinates $`q_i = \langle b_i, q \rangle`
and $`p_i = \langle b_i, p \rangle`, with coordinate one-forms
$`dz, dq_0, dp_0, \ldots, dq_{n-1}, dp_{n-1}` ({forward}`TauCeti.innerProductContactCoordForm`
$`b`). In these coordinates the contact volume form is

$`\alpha \wedge (d\alpha)^n = n!\, dz \wedge dq_0 \wedge dp_0 \wedge \cdots \wedge dq_{n-1} \wedge dp_{n-1}`

({forward}`TauCeti.wedge_innerProductContactForm_wedgePow_mextDerivₗ`). For
{forward_lean}`V = EuclideanSpace ℝ (Fin n)` and its standard basis this is the volume form of
$`dz - \Sigma_i p_i dq_i` on $`\mathbb{R}^{2n+1}`. It is nowhere zero, as the contact volume
criterion
{name (scope := "TauCeti.Geometry.Contact.Volume")}`TauCeti.SmoothForm.isContactForm_iff_wedge_wedgePow_apply_ne_zero`
requires of a contact form, and its coefficient $`n!` is positive.

Both sides are top-degree forms, so they agree once they agree on the coordinate frame
$`(\partial_z, \partial_{q_0}, \partial_{p_0}, \ldots)`, which is dual to the coordinate one-forms.
There the right side takes the value $`n!`. On the left, $`\partial_z` lies in the kernel of
$`d\alpha = \Sigma_i dq_i \wedge dp_i` and $`\alpha(\partial_z) = 1`, so inserting $`\partial_z`
gives $`(d\alpha)^n` on the remaining vectors
({name}`ContinuousAlternatingMap.pairedWedge_wedgePow_apply_vecCons_of_forall`), and $`(d\alpha)^n`
takes the value $`n!` on the standard pairs $`(\partial_{q_i}, \partial_{p_i})`
({name}`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv`).

## Main definitions

* {forward}`TauCeti.innerProductContactCoordForm` $`b`: the coordinate one-forms
  $`dz, dq_0, dp_0, \ldots, dq_{n-1}, dp_{n-1}` on $`V \times V \times \mathbb{R}` for an
  orthonormal basis $`b` of $`V`.

## Main results

* {forward}`TauCeti.wedge_innerProductContactForm_wedgePow_mextDerivₗ`: the standard contact form
  satisfies
  $`\alpha \wedge (d\alpha)^n = n!\, dz \wedge dq_0 \wedge dp_0 \wedge \cdots \wedge dq_{n-1} \wedge dp_{n-1}`.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008, Chapter 2
  (the standard contact structure on $`\mathbb{R}^{2n+1}`).
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The index $`1 + 2i + j` (after the $`dz` slot) of the pair slot $`(i, j)`, with $`j = 0` for
$`dq_i` and $`j = 1` for $`dp_i`. -/
private def innerProductContactIndex (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

/-- The coordinate covectors $`dz, dq_0, dp_0, \ldots` on $`V \times V \times \mathbb{R}` of an
orthonormal basis {lean}`b` of {lean}`V`: $`dz` reads the last coordinate, and $`dq_i`, $`dp_i` pair
the first and second coordinates with $`b_i`. -/
private def innerProductContactCoord (b : OrthonormalBasis (Fin n) ℝ V) :
    Fin (1 + 2 * n) → (V × V × ℝ →L[ℝ] ℝ) :=
  Fin.append ![(ContinuousLinearMap.snd ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ V (V × ℝ))]
    fun s ↦ (innerSL ℝ (b ((innerProductContactIndex n).symm s).1)).comp
      (![ContinuousLinearMap.fst ℝ V (V × ℝ),
        (ContinuousLinearMap.fst ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ V (V × ℝ))]
          ((innerProductContactIndex n).symm s).2)

/-- The coordinate vectors $`\partial_{q_i} = (b_i, 0, 0)` and $`\partial_{p_i} = (0, b_i, 0)`,
indexed by $`(i, 0)` and $`(i, 1)`. -/
private def innerProductContactPair (b : OrthonormalBasis (Fin n) ℝ V) (x : V × V × ℝ)
    (p : Fin n × Fin 2) : TangentSpace 𝓘(ℝ, V × V × ℝ) x :=
  ![(b p.1, 0, 0), (0, b p.1, 0)] p.2

/-- The coordinate frame $`(\partial_z, \partial_{q_0}, \partial_{p_0}, \ldots)` of
$`V \times V \times \mathbb{R}`, dual to the coordinate covectors. -/
private def innerProductContactFrame (b : OrthonormalBasis (Fin n) ℝ V) (x : V × V × ℝ) :
    Fin (1 + 2 * n) → TangentSpace 𝓘(ℝ, V × V × ℝ) x :=
  Fin.append ![((0 : V), (0 : V), (1 : ℝ))]
    fun s ↦ innerProductContactPair b x ((innerProductContactIndex n).symm s)

/-- The coordinate frame is dual to the coordinate covectors. -/
private theorem innerProductContactCoord_frame (b : OrthonormalBasis (Fin n) ℝ V)
    (x : V × V × ℝ) (r s : Fin (1 + 2 * n)) :
    innerProductContactCoord b r (innerProductContactFrame b x s) = if r = s then 1 else 0 := by
  -- Split both indices into the `dz` slot and the slots `(i, j)` of the pairs `(dqᵢ, dpᵢ)`.
  refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) r <;>
    refine Fin.addCases (fun s ↦ ?_) (fun s ↦ ?_) s
  · simp [innerProductContactCoord, innerProductContactFrame, Fin.fin_one_eq_zero]
  · obtain ⟨⟨i, j⟩, rfl⟩ := (innerProductContactIndex n).surjective s
    simp only [innerProductContactCoord, innerProductContactFrame, Fin.append_left,
      Fin.append_right, Equiv.symm_apply_apply]
    fin_cases j <;> simp [innerProductContactPair, Fin.ext_iff] <;> omega
  · obtain ⟨⟨i, j⟩, rfl⟩ := (innerProductContactIndex n).surjective r
    simp only [innerProductContactCoord, innerProductContactFrame, Fin.append_left,
      Fin.append_right, Equiv.symm_apply_apply]
    fin_cases j <;> simp [Fin.ext_iff, Fin.fin_one_eq_zero]
  · obtain ⟨⟨i, j⟩, rfl⟩ := (innerProductContactIndex n).surjective r
    obtain ⟨⟨i', j'⟩, rfl⟩ := (innerProductContactIndex n).surjective s
    simp only [innerProductContactCoord, innerProductContactFrame, Fin.append_right,
      Equiv.symm_apply_apply, (Fin.natAdd_injective _ _).eq_iff, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq]
    fin_cases j <;> fin_cases j' <;> simp [innerProductContactPair,
      orthonormal_iff_ite.1 b.orthonormal]

/-- The coordinate frame is linearly independent: the coordinate covectors map it to the standard
basis of {lean}`Fin (1 + 2 * n) → ℝ`. -/
private theorem linearIndependent_innerProductContactFrame (b : OrthonormalBasis (Fin n) ℝ V)
    (x : V × V × ℝ) : LinearIndependent ℝ (innerProductContactFrame b x) := by
  refine LinearIndependent.of_comp
    (ContinuousLinearMap.pi (innerProductContactCoord b)).toLinearMap ?_
  convert (Pi.basisFun ℝ (Fin (1 + 2 * n))).linearIndependent
  ext s r
  refine (innerProductContactCoord_frame b x r s).trans ?_
  rw [Pi.basisFun_apply, Pi.single_apply]

/-- The *coordinate one-forms* $`dz, dq_0, dp_0, \ldots, dq_{n-1}, dp_{n-1}` on
$`V \times V \times \mathbb{R}`, for an orthonormal basis {lean}`b` of {lean}`V`: the coordinates of
a point $`(q, p, z)` are $`z`, $`q_i = \langle b_i, q \rangle` and $`p_i = \langle b_i, p \rangle`.
The index $`0` is $`dz`, and the pair $`(dq_i, dp_i)` follows at the indices $`1 + 2i` and
$`2 + 2i`. -/
def innerProductContactCoordForm (b : OrthonormalBasis (Fin n) ℝ V) (r : Fin (1 + 2 * n)) :
    SmoothForm 𝓘(ℝ, V × V × ℝ) (V × V × ℝ) ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (V × V × ℝ) ℝ 0
    (innerProductContactCoord b r))

private theorem innerProductContactCoordForm_apply (b : OrthonormalBasis (Fin n) ℝ V)
    (r : Fin (1 + 2 * n)) (x : V × V × ℝ) (v : TangentSpace 𝓘(ℝ, V × V × ℝ) x) :
    (innerProductContactCoordForm b r).val x ![v] = innerProductContactCoord b r v := by
  rw [innerProductContactCoordForm, SmoothForm.const_apply]
  -- On the model space `NormedSpace.fromTangentSpace` is the identity.
  rfl

/-- The coordinate one-form $`dz` reads the last coordinate of a tangent vector. -/
@[simp]
theorem innerProductContactCoordForm_castAdd_apply (b : OrthonormalBasis (Fin n) ℝ V)
    (x : V × V × ℝ) (v : TangentSpace 𝓘(ℝ, V × V × ℝ) x) :
    (innerProductContactCoordForm b (Fin.castAdd (2 * n) 0)).val x ![v] = v.2.2 := by
  rw [innerProductContactCoordForm_apply, innerProductContactCoord, Fin.append_left]
  -- The tangent space of the model space is `V × V × ℝ`, on which the coordinate covectors act
  -- by the projections.
  rfl

/-- The coordinate one-form $`dq_i` pairs the first coordinate of a tangent vector with $`b_i`. -/
@[simp]
theorem innerProductContactCoordForm_natAdd_zero_apply (b : OrthonormalBasis (Fin n) ℝ V)
    (i : Fin n) (x : V × V × ℝ) (v : TangentSpace 𝓘(ℝ, V × V × ℝ) x) :
    (innerProductContactCoordForm b
        (Fin.natAdd 1 (Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (i, 0))))).val x ![v] =
      ⟪b i, v.1⟫ := by
  rw [show Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (i, 0)) = innerProductContactIndex n (i, 0)
      from rfl, innerProductContactCoordForm_apply, innerProductContactCoord, Fin.append_right,
    Equiv.symm_apply_apply]
  -- The tangent space of the model space is `V × V × ℝ`, on which the coordinate covectors act
  -- by the projections.
  rfl

/-- The coordinate one-form $`dp_i` pairs the second coordinate of a tangent vector with $`b_i`. -/
@[simp]
theorem innerProductContactCoordForm_natAdd_one_apply (b : OrthonormalBasis (Fin n) ℝ V)
    (i : Fin n) (x : V × V × ℝ) (v : TangentSpace 𝓘(ℝ, V × V × ℝ) x) :
    (innerProductContactCoordForm b
        (Fin.natAdd 1 (Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (i, 1))))).val x ![v] =
      ⟪b i, v.2.1⟫ := by
  rw [show Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (i, 1)) = innerProductContactIndex n (i, 1)
      from rfl, innerProductContactCoordForm_apply, innerProductContactCoord, Fin.append_right,
    Equiv.symm_apply_apply]
  -- The tangent space of the model space is `V × V × ℝ`, on which the coordinate covectors act
  -- by the projections.
  rfl

/-- The wedge product of the coordinate one-forms takes the value $`1` on the coordinate frame. -/
private theorem wedgeFamily_innerProductContactCoordForm_apply_frame [FiniteDimensional ℝ V]
    (b : OrthonormalBasis (Fin n) ℝ V) (x : V × V × ℝ) :
    (SmoothForm.wedgeFamily (innerProductContactCoordForm b)).val x
      (innerProductContactFrame b x) = 1 := by
  rw [SmoothForm.wedgeFamily_apply, ← Matrix.det_one (n := Fin (1 + 2 * n)) (R := ℝ)]
  congr 1
  ext r s
  rw [Matrix.of_apply, innerProductContactCoordForm_apply, innerProductContactCoord_frame,
    Matrix.one_apply]

/-- The volume form of the standard contact form takes the value $`n!` on the coordinate frame. -/
private theorem wedge_innerProductContactForm_apply_frame (b : OrthonormalBasis (Fin n) ℝ V)
    (x : V × V × ℝ) :
    (SmoothForm.wedge (innerProductContactForm V)
        ((mextDerivₗ 𝓘(ℝ, V × V × ℝ) 1 (innerProductContactForm V)).wedgePow n)).val x
      (innerProductContactFrame b x) = n.factorial := by
  simp only [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    SmoothForm.wedgePow_apply, mextDerivₗ_apply]
  rw [innerProductContactFrame, Fin.append_left_eq_cons]
  -- `∂_z` lies in the kernel of `dα`, so inserting it into `α ∧ (dα)ⁿ` leaves `α(∂_z) (dα)ⁿ`.
  refine (ContinuousAlternatingMap.pairedWedge_wedgePow_apply_vecCons_of_forall _ _ n
    (fun w ↦ ?_) _).trans ?_
  · rw [mextDeriv_innerProductContactForm_apply]
    simp
  -- `α(∂_z) = 1`, and `(dα)ⁿ` takes the value `n!` on the standard pairs `(∂_{qᵢ}, ∂_{pᵢ})`.
  simp only [innerProductContactIndex, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  rw [innerProductContactForm_apply, ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv]
  · simp
  · intro i j
    refine (mextDeriv_innerProductContactForm_apply V x
      (innerProductContactPair b x (i, 0)) (innerProductContactPair b x (j, 0))).trans ?_
    simp [innerProductContactPair]
  · intro i j
    refine (mextDeriv_innerProductContactForm_apply V x
      (innerProductContactPair b x (i, 0)) (innerProductContactPair b x (j, 1))).trans ?_
    simp [innerProductContactPair, orthonormal_iff_ite.1 b.orthonormal]

/-- *The volume form of the standard contact form.* For an orthonormal basis {lean}`b` of {lean}`V`,
the standard contact form $`\alpha = dz - \langle p, dq \rangle` on $`V \times V \times \mathbb{R}`
satisfies

$`\alpha \wedge (d\alpha)^n = n!\, dz \wedge dq_0 \wedge dp_0 \wedge \cdots \wedge dq_{n-1} \wedge dp_{n-1}`

in the coordinates $`q_i = \langle b_i, q \rangle`, $`p_i = \langle b_i, p \rangle` and $`z`. -/
theorem wedge_innerProductContactForm_wedgePow_mextDerivₗ [FiniteDimensional ℝ V]
    (b : OrthonormalBasis (Fin n) ℝ V) :
    SmoothForm.wedge (innerProductContactForm V)
        ((mextDerivₗ 𝓘(ℝ, V × V × ℝ) 1 (innerProductContactForm V)).wedgePow n) =
      (n.factorial : ℝ) • SmoothForm.wedgeFamily (innerProductContactCoordForm b) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  -- Both sides are top-degree forms, determined by their values on the coordinate frame.
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, V × V × ℝ) x) :=
    inferInstanceAs (FiniteDimensional ℝ (V × V × ℝ))
  have hrank : Fintype.card (Fin (1 + 2 * n)) = finrank ℝ (V × V × ℝ) := by
    simp [Module.finrank_prod, Module.finrank_eq_card_basis b.toBasis]
    ring
  set B := basisOfLinearIndependentOfCardEqFinrank' _
    (linearIndependent_innerProductContactFrame b x) hrank
  have hB : ⇑B = innerProductContactFrame b x :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  refine ContinuousAlternatingMap.ext fun v ↦
    (ContinuousAlternatingMap.apply_eq_det_mul _ B v).trans
      ((congrArg _ ?_).trans (ContinuousAlternatingMap.apply_eq_det_mul _ B v).symm)
  rw [hB, wedge_innerProductContactForm_apply_frame,
    Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply,
    wedgeFamily_innerProductContactCoordForm_apply_frame, smul_eq_mul, mul_one]

end TauCeti
