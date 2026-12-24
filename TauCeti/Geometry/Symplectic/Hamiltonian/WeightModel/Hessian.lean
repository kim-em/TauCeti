/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
import TauCeti.Data.Set.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Morse–Bott data of the components of the weight-model moment map

Let $`\alpha : \iota \to \operatorname{StrongDual}(\mathbb{R}, \mathfrak{t})` be the weights of the
linear torus action on $`\mathbb{C}^{\iota}`, written in real coordinates $`z_i = q_i + i p_i`, with
moment map $`\mu(q, p) = -\tfrac{1}{2} \sum_i (q_i^2 + p_i^2) \alpha_i`
({name}`TauCeti.weightMomentMap`). For $`\xi \in \mathfrak{t}`, the component

$`\mu^{\xi}(q, p) = -\tfrac{1}{2} \sum_i \alpha_i(\xi) (q_i^2 + p_i^2)`

is a quadratic function, so its Hessian is the same quadratic form

$`v \mapsto -\Sigma_i \alpha_i(\xi) (v_{q,i}^2 + v_{p,i}^2)`

at every point. This is a weighted sum of squares in which every weight $`-\alpha_i(\xi)` appears
twice, once for $`q_i` and once for $`p_i`. Sylvester's law of inertia then reads off its indices of
inertia:

* the Morse index of $`\mu^{\xi}` is twice the number of $`i` with $`\alpha_i(\xi) > 0`;
* the positive index of its Hessian (the coindex) is twice the number of $`i` with
  $`\alpha_i(\xi) < 0`;
* the null space of its Hessian is the kernel of the generator $`\xi_M`, the subspace of $`z` with
  $`z_i = 0` whenever $`\alpha_i(\xi) \ne 0`, of dimension twice the number of $`i` with
  $`\alpha_i(\xi) = 0`.

The critical points of $`\mu^{\xi}` are exactly the zeros of the generator $`\xi_M`, so the critical
set of $`\mu^{\xi}` is that same linear subspace. Hence $`\mu^{\xi}` is a Morse–Bott function: at
each critical point, the null space of the Hessian is the tangent space of the critical set. Its
index and coindex are even. By the equivariant Darboux theorem the weight model is the local form of
a Hamiltonian torus action near a fixed point, so these are the local Morse–Bott data of the
components of a torus moment map there.

## Main results

* {forward}`TauCeti.hessianQuadraticForm_weightMomentMap_apply`: the Hessian of $`\mu^{\xi}`.
* {forward}`TauCeti.equivalent_hessianQuadraticForm_weightMomentMap_apply`: the Hessian is
  equivalent to the weighted sum of squares with each weight $`-\alpha_i(\xi)` repeated twice.
* {forward}`TauCeti.morseIndex_weightMomentMap_apply`: the Morse index is
  $`2 \#\{i \mid 0 < \alpha_i(\xi)\}`.
* {forward}`TauCeti.sigPos_hessianQuadraticForm_weightMomentMap_apply`: the coindex is
  $`2 \#\{i \mid \alpha_i(\xi) < 0\}`.
* {forward}`TauCeti.radical_hessianQuadraticForm_weightMomentMap_apply`: the null space of the
  Hessian is the kernel of the generator $`\xi_M`, that is the critical set
  ({name}`TauCeti.fderiv_weightMomentMap_apply_eq_zero_iff`), of dimension
  $`2 \#\{i \mid \alpha_i(\xi) = 0\}` ({name}`TauCeti.finrank_ker_weightGenerator`).

## References

* Victor Guillemin and Shlomo Sternberg, _Convexity properties of the moment mapping_, Invent.
  Math. 67 (1982), Section 2.
* Ana Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Math. 1764, Springer
  (2001), Section 27.
-/

public section

noncomputable section

namespace TauCeti

open QuadraticForm QuadraticMap

variable {ι : Type*} [Fintype ι] {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]

/-- The coordinate $`z \mapsto q_i` of $`\mathbb{C}^{\iota} =`
{lean}`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
private abbrev coordFst (i : ι) : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The coordinate $`z \mapsto p_i` of $`\mathbb{C}^{\iota} =`
{lean}`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
private abbrev coordSnd (i : ι) : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The component $`\mu^{\xi}` is the quadratic function $`z \mapsto B z z` of a continuous bilinear
form. -/
private theorem weightMomentMap_apply_eq_bilinear (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱) :
    (fun y ↦ weightMomentMap α y ξ) = fun z ↦
      (∑ i, (-(1 / 2) * α i ξ) •
        ((coordFst i).smulRight (coordFst i) + (coordSnd i).smulRight (coordSnd i))) z z := by
  funext z
  simp only [weightMomentMap_apply, sum_apply, smul_apply,
    add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- *The Hessian of a component of the weight-model moment map.* At every point, the Hessian of
$`\mu^{\xi}` is $`v \mapsto -\Sigma_i \alpha_i(\xi) (v_{q,i}^2 + v_{p,i}^2)`. -/
theorem hessianQuadraticForm_weightMomentMap_apply (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hessianQuadraticForm (fun y ↦ weightMomentMap α y ξ) x v =
      -∑ i, α i ξ * (v.1 i ^ 2 + v.2 i ^ 2) := by
  rw [hessianQuadraticForm_apply, weightMomentMap_apply_eq_bilinear,
    ContinuousLinearMap.fderiv_fderiv_apply_self]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The isometry of the Hessian of $`\mu^{\xi}` with the doubled weighted sum of squares, given by
the real coordinates $`(q_i)_i \sqcup (p_i)_i`. -/
private def hessianIsometryEquiv (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (hessianQuadraticForm (fun y ↦ weightMomentMap α y ξ) x).IsometryEquiv
      (weightedSumSquares ℝ (Sum.elim (fun i ↦ -α i ξ) fun i ↦ -α i ξ)) where
  __ := weightModelCoords
  map_app' v := by
    simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, weightedSumSquares_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, weightModelCoords_apply_inl,
      weightModelCoords_apply_inr, smul_eq_mul,
      hessianQuadraticForm_weightMomentMap_apply, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- *The Hessian of $`\mu^{\xi}` is a doubled weighted sum of squares.* In the real coordinates
$`(q_i)_i \sqcup (p_i)_i`, indexed by $`\iota \oplus \iota`, the Hessian of $`\mu^{\xi}` at any
point is the weighted sum of squares in which the weight $`-\alpha_i(\xi)` is attached to both
$`q_i` and $`p_i`. -/
theorem equivalent_hessianQuadraticForm_weightMomentMap_apply (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (hessianQuadraticForm (fun y ↦ weightMomentMap α y ξ) x).Equivalent
      (weightedSumSquares ℝ (Sum.elim (fun i ↦ -α i ξ) fun i ↦ -α i ξ)) :=
  ⟨hessianIsometryEquiv α ξ x⟩

/-- *The Morse index of a component of the weight-model moment map.* At every point, the Morse
index of $`\mu^{\xi}` is twice the number of weights with $`\alpha_i(\xi) > 0`. -/
theorem morseIndex_weightMomentMap_apply (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    morseIndex (fun y ↦ weightMomentMap α y ξ) x = 2 * {i | 0 < α i ξ}.ncard := by
  rw [morseIndex_def, sigNeg_of_equiv_weightedSumSquares
    (equivalent_hessianQuadraticForm_weightMomentMap_apply α ξ x),
    Set.ncard_setOf_sumElim (fun i ↦ -α i ξ) (· < 0)]
  simp

/-- *The coindex of a component of the weight-model moment map.* At every point, the positive index
of inertia of the Hessian of $`\mu^{\xi}` is twice the number of weights with $`\alpha_i(\xi) < 0`.
-/
theorem sigPos_hessianQuadraticForm_weightMomentMap_apply (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    sigPos (hessianQuadraticForm (fun y ↦ weightMomentMap α y ξ) x) =
      2 * {i | α i ξ < 0}.ncard := by
  rw [sigPos_of_equiv_weightedSumSquares
    (equivalent_hessianQuadraticForm_weightMomentMap_apply α ξ x),
    Set.ncard_setOf_sumElim (fun i ↦ -α i ξ) (0 < ·)]
  simp

/-- *The Morse–Bott property of a component of the weight-model moment map.* At every point, the
null space of the Hessian of $`\mu^{\xi}` is the kernel of the generator $`\xi_M`. By
{name}`TauCeti.fderiv_weightMomentMap_apply_eq_zero_iff` this kernel is the critical set of
$`\mu^{\xi}`, so at each critical point the null space of the Hessian is the tangent space of the
critical set. -/
theorem radical_hessianQuadraticForm_weightMomentMap_apply (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (hessianQuadraticForm (fun y ↦ weightMomentMap α y ξ) x).radical =
      LinearMap.ker (weightGenerator fun i ↦ α i ξ).toLinearMap := by
  refine Submodule.map_injective_of_injective (f := weightModelCoords.toLinearMap)
    weightModelCoords.injective ?_
  rw [map_weightModelCoords_ker_weightGenerator]
  -- The linear equivalence underlying `hessianIsometryEquiv` is `weightModelCoords`, by
  -- construction.
  have h := (hessianIsometryEquiv α ξ x).map_radical
  rw [radical_weightedSumSquares] at h
  refine h.trans (congrArg _ ?_)
  ext (i | i) <;> simp

end TauCeti
