/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.HomogenizeEquiv
public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Homogeneous partial derivatives and affine first jets

A form $`F` of degree $`d` in the variables {forward_lean}`Option σ` (the homogenizing variable
$`X_0 = X(\operatorname{none})` and the affine variables $`X_j = X(\operatorname{some}(j))`) has, at
a point $`Q`, the vector of homogeneous partial derivatives $`(\partial_v F(Q))_v`. The homogeneous
first-jet map {forward}`TauCeti.homogeneousJetMap` at $`Q` in degree $`d` collects these vectors at
a family of points $`Q(i)`; this is the first-jet map of forms of degree $`d`, the projective
counterpart of the affine first-jet map {name}`TauCeti.firstJetMap`.

At a point $`(1, x)` of the affine chart $`X_0 = 1`, write $`f(x) = F(1, x)`. Euler's identity
$`\sum_v X_v \partial_v F = d F` and the fact that the affine partial derivatives commute with
setting $`X_0 = 1` give

  $`\partial_0 F(1, x) = d f(x) - \sum_j x_j \partial_j f(x)`,
  $`\partial_j F(1, x) = \partial_j f(x)`.

So the homogeneous partial vector is the product of the matrix {forward}`TauCeti.eulerJetMatrix` at
$`x` in degree $`d`, with first row $`(d, -x_1, \ldots, -x_r)` and remaining rows $`(0, I)`, with
the affine value-and-gradient vector
({forward}`TauCeti.homogeneousJetMap_eq_eulerJetMatrix_mulVec`). This holds over every commutative
ring and in every degree. The matrix has determinant $`d` ({forward}`TauCeti.det_eulerJetMatrix`),
so when $`d` is a unit, for instance when $`d \ne 0` over a field of characteristic zero, the
transformation is invertible at every point. Under fixed homogenization
{name}`MvPolynomial.homogenizeEquiv`, the homogeneous first-jet map at the chart points $`(1, P(i))`
then has the same rank as the affine first-jet matrix of the points $`P(i)`, and it is onto exactly
when the points are well poised in degree $`d`. No condition on the points is needed.

The unit hypothesis cannot be dropped: in degree zero the constant form $`1` has affine value $`1`
and all homogeneous partial derivatives zero.

## Main definitions

* {forward}`TauCeti.homogeneousJetMap` at $`Q` in degree $`d`: the homogeneous partial derivatives
  of the forms of degree $`d` at the points $`Q(i)`.
* {forward}`TauCeti.eulerJetMatrix` at $`x` in degree $`d`: the matrix turning the value and affine
  partial derivatives at $`x` into the homogeneous partial derivatives at $`(1, x)`.

## Main results

* {forward}`TauCeti.det_eulerJetMatrix`: the determinant of {forward}`TauCeti.eulerJetMatrix` at
  $`x` in degree $`d` is $`d`.
* {forward}`TauCeti.homogeneousJetMap_eq_eulerJetMatrix_mulVec`,
  {forward}`TauCeti.homogeneousJetMap_homogenizeEquiv`: the homogeneous first jet of a form $`F` of
  degree $`d` at $`(1, P(i))` is {forward}`TauCeti.eulerJetMatrix` at $`P(i)` in degree $`d` applied
  to the affine first jet of $`F(1, \cdot)` at $`P(i)`; in particular this holds for the
  homogenization of a polynomial $`f`.
* {forward}`TauCeti.homogeneousJetMap_surjective_iff_wellPoised`: if $`d` is a unit, the homogeneous
  first-jet map at the chart points is onto exactly when the points are well poised.
* {forward}`TauCeti.finrank_range_homogeneousJetMap`: if $`d` is a unit, the rank of the homogeneous
  first-jet map at the chart points is the rank of the affine first-jet matrix.

## References

* M. C. Brambilla, G. Ottaviani, _On the Alexander–Hirschowitz theorem_, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, Proposition 2.1.
* J.-M. Couveignes, _Enumerating number fields_, Ann. of Math. 192 (2020), no. 2, 487–497, §3.
-/

public section

namespace TauCeti

open MvPolynomial

open scoped Matrix

variable {ι σ τ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The homogeneous first-jet map of the points $`Q(i)` in degree {lean}`d`: a form $`F` of degree
{lean}`d` is sent to the family whose $`(i, v)` entry is the homogeneous partial derivative
$`\partial_v F(Q(i))`. -/
noncomputable def homogeneousJetMap (Q : ι → τ → R) (d : ℕ) :
    homogeneousSubmodule τ R d →ₗ[R] ι → τ → R :=
  LinearMap.pi fun i ↦ LinearMap.pi fun v ↦
    (aeval (Q i)).toLinearMap ∘ₗ (pderiv v).toLinearMap ∘ₗ (homogeneousSubmodule τ R d).subtype

/-- An entry of the homogeneous first jet is a homogeneous partial derivative at a point. -/
@[simp]
theorem homogeneousJetMap_apply (Q : ι → τ → R) (d : ℕ) (F : homogeneousSubmodule τ R d) (i : ι)
    (v : τ) : homogeneousJetMap Q d F i v = eval (Q i) (pderiv v (F : MvPolynomial τ R)) := by
  simp [homogeneousJetMap]

end CommSemiring

section CommRing

variable [CommRing R] [DecidableEq σ]

/-- The Euler matrix at an affine point {lean}`x` in degree {lean}`d`, indexed by {lean}`Option σ`:
its {name}`none` row is $`(d, -x_1, \ldots, -x_r)` and its {forward_lean}`some j` row is the $`j`-th
standard basis row $`(0, e_j)`. It sends the value and affine partial derivatives at {lean}`x` of a
polynomial of degree at most {lean}`d` to the homogeneous partial derivatives at $`(1, x)` of its
homogenization in degree {lean}`d` ({forward}`TauCeti.homogeneousJetMap_homogenizeEquiv`). -/
def eulerJetMatrix (x : σ → R) (d : ℕ) : Matrix (Option σ) (Option σ) R :=
  Matrix.of fun v w ↦ match v, w with
    | none, none => d
    | none, some k => -x k
    | some _, none => 0
    | some j, some k => if j = k then 1 else 0

/-- The corner entry of the Euler matrix is the degree. -/
@[simp]
theorem eulerJetMatrix_none_none (x : σ → R) (d : ℕ) : eulerJetMatrix x d none none = d :=
  (rfl)

/-- The {name}`none` row of the Euler matrix has $`-x_k` in the column {lean}`some k`. -/
@[simp]
theorem eulerJetMatrix_none_some (x : σ → R) (d : ℕ) (k : σ) :
    eulerJetMatrix x d none (some k) = -x k :=
  (rfl)

/-- The {lean}`some j` rows of the Euler matrix vanish in the column {name}`none`. -/
@[simp]
theorem eulerJetMatrix_some_none (x : σ → R) (d : ℕ) (j : σ) :
    eulerJetMatrix x d (some j) none = 0 :=
  (rfl)

/-- On the affine variables the Euler matrix is the identity matrix. -/
@[simp]
theorem eulerJetMatrix_some_some (x : σ → R) (d : ℕ) (j k : σ) :
    eulerJetMatrix x d (some j) (some k) = if j = k then 1 else 0 :=
  (rfl)

variable [Fintype σ]

/-- The Euler matrix applied to a vector {lean}`y`: the {name}`none` entry is
$`d y_0 - \sum_j x_j y_j` and the other entries are unchanged. -/
theorem eulerJetMatrix_mulVec (x : σ → R) (d : ℕ) (y : Option σ → R) :
    eulerJetMatrix x d *ᵥ y =
      fun v ↦ v.elim (d * y none - ∑ j, x j * y (some j)) fun j ↦ y (some j) := by
  ext (_ | j)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_option, sub_eq_add_neg]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_option]

/-- The determinant of the Euler matrix in degree {lean}`d` is {lean}`d`. -/
@[simp]
theorem det_eulerJetMatrix (x : σ → R) (d : ℕ) : (eulerJetMatrix x d).det = d := by
  -- After moving `none` to the end, the matrix is block lower triangular with diagonal blocks
  -- the identity and the `1 × 1` matrix `d`.
  let e := Equiv.optionEquivSumPUnit.{0} σ
  have h : Matrix.reindex e e (eulerJetMatrix x d) =
      Matrix.fromBlocks 1 0 (Matrix.of fun _ k ↦ -x k) (Matrix.of fun _ _ ↦ (d : R)) := by
    ext (j | _) (k | _) <;> simp [e, Matrix.one_apply]
  rw [← Matrix.det_reindex_self e, h, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- *Homogeneous partials and affine first jets.* Let {lean}`F` be a form of degree {lean}`d` and
$`f = F(1, \cdot)` the polynomial of total degree at most {lean}`d` obtained by setting $`X_0 = 1`.
At the point {lean}`(1, P i)` of the chart $`X_0 = 1`, the homogeneous partial derivatives of
{lean}`F` are obtained from the value and affine partial derivatives of $`f` at {lean}`P i` by the
Euler matrix: $`\partial_0 F(1, x) = d f(x) - \sum_j x_j \partial_j f(x)` and
$`\partial_j F(1, x) = \partial_j f(x)`. -/
theorem homogeneousJetMap_eq_eulerJetMatrix_mulVec (P : ι → σ → R) (d : ℕ)
    (F : homogeneousSubmodule (Option σ) R d) (i : ι) :
    homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d F i =
      eulerJetMatrix (P i) d *ᵥ firstJetMap P d ((homogenizeEquiv σ R d).symm F) i := by
  -- Euler's identity `∑ᵥ Xᵥ ∂ᵥ F = d F` at the point `(1, P i)`.
  have hE := congrArg (eval (Option.elim' 1 (P i))) F.property.sum_X_mul_pderiv
  simp only [map_add, map_sum, map_mul, map_natCast, eval_X, Fintype.sum_option,
    Option.elim'_none, Option.elim'_some, one_mul, nsmul_eq_mul] at hE
  rw [eulerJetMatrix_mulVec]
  ext (_ | j)
  · simp only [homogeneousJetMap_apply, firstJetMap_apply_none, firstJetMap_apply_some,
      coe_homogenizeEquiv_symm_apply, pderiv_aeval_option_elim_one_X, eval_aeval_option_elim_one_X,
      Option.elim_none]
    linear_combination hE
  · simp only [homogeneousJetMap_apply, firstJetMap_apply_some, coe_homogenizeEquiv_symm_apply,
      pderiv_aeval_option_elim_one_X, eval_aeval_option_elim_one_X, Option.elim_some]

/-- In particular, at the point {lean}`(1, P i)` the homogeneous partial derivatives of the
homogenization in degree {lean}`d` of {lean}`f` are the Euler matrix applied to the first jet of
{lean}`f` at {lean}`P i`. -/
theorem homogeneousJetMap_homogenizeEquiv (P : ι → σ → R) (d : ℕ)
    (f : restrictTotalDegree σ R d) (i : ι) :
    homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d (homogenizeEquiv σ R d f) i =
      eulerJetMatrix (P i) d *ᵥ firstJetMap P d f i := by
  rw [homogeneousJetMap_eq_eulerJetMatrix_mulVec, LinearEquiv.symm_apply_apply]

end CommRing

section Rank

variable [CommRing R]

/-- When the degree {lean}`d` is a unit, the homogeneous first-jet map at the chart points
$`(1, P(i))` is, up to fixed homogenization in the source and an automorphism of the target, the
affine first-jet map of the points $`P(i)`. -/
private theorem exists_homogeneousJetMap_eq_comp [Finite σ] (P : ι → σ → R) {d : ℕ}
    (hd : IsUnit (d : R)) :
    ∃ E : (ι → Option σ → R) ≃ₗ[R] (ι → Option σ → R),
      homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d =
        E.toLinearMap ∘ₗ firstJetMap P d ∘ₗ (homogenizeEquiv σ R d).symm.toLinearMap := by
  classical
  have := Fintype.ofFinite σ
  have hinv (i : ι) : Invertible (eulerJetMatrix (P i) d) :=
    Matrix.invertibleOfIsUnitDet _ (by rwa [det_eulerJetMatrix])
  refine ⟨LinearEquiv.piCongrRight fun i ↦ (eulerJetMatrix (P i) d).toLinearEquiv' (hinv i), ?_⟩
  ext F i : 2
  rw [homogeneousJetMap_eq_eulerJetMatrix_mulVec]
  -- `Matrix.toLinearEquiv'_apply` describes the equivalence as an endomorphism `mulVecLin`.
  exact (LinearMap.congr_fun (Matrix.toLinearEquiv'_apply _ (hinv i)) _).symm

/-- When the degree {lean}`d` is a unit, for instance $`d \ne 0` over a field of characteristic
zero, the homogeneous first-jet map in degree {lean}`d` at the chart points $`(1, P(i))` is onto
exactly when the points $`P(i)` are well poised in degree {lean}`d`. -/
theorem homogeneousJetMap_surjective_iff_wellPoised [Finite σ] {P : ι → σ → R} {d : ℕ}
    (hd : IsUnit (d : R)) :
    Function.Surjective (homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d) ↔
      WellPoised P d := by
  obtain ⟨E, hE⟩ := exists_homogeneousJetMap_eq_comp P hd
  rw [hE, wellPoised_iff, LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, EquivLike.comp_surjective, EquivLike.surjective_comp]

/-- When the degree {lean}`d` is a unit, for instance $`d \ne 0` over a field of characteristic
zero, the homogeneous first-jet map in degree {lean}`d` at the chart points $`(1, P(i))` has the
rank of the affine first-jet matrix of the points $`P(i)`. -/
theorem finrank_range_homogeneousJetMap [Finite ι] [Finite σ] {P : ι → σ → R} {d : ℕ}
    (hd : IsUnit (d : R)) :
    Module.finrank R (LinearMap.range (homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d)) =
      (firstJetMatrix P d).rank := by
  obtain ⟨E, hE⟩ := exists_homogeneousJetMap_eq_comp P hd
  rw [hE, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearEquiv.finrank_map_eq, rank_firstJetMatrix_eq_finrank_range]

end Rank

end TauCeti
