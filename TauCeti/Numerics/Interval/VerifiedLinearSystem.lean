/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Numerics.Interval.Matrix
import TauCeti.Analysis.Matrix.ApproximateInverse
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.Analysis.Matrix.StationaryIteration
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Numerics.Interval.InteriorInclusion
import scripts.DocRoles

set_option doc.verso true

/-!
# Verified solution of linear systems

Let $`A` and $`R` be real square matrices, $`b` and $`x` real vectors, and $`X` a family of nonempty
compact intervals. If the affine map $`y \mapsto R(b - A x) + (I - R A) y` sends {name}`TauCeti.box`
of $`X` into its interior, then $`A` and $`R` are nonsingular and the error $`A^{-1} b - x` of the
approximate solution $`x` is the image under this map of a point of $`\operatorname{box}(X)`.

For an interval matrix $`A`, an interval vector $`b`, a matrix $`R` and a vector $`x`, the interval
residual $`\operatorname{linearResidual}(A, b, R, x, X)` evaluates $`R(b - A x) + (I - R A) X` in
interval arithmetic, computing the entries of $`I - R A` by interval operations. If, for real square
data, its box lies in the interior of $`\operatorname{box}(X)`, then $`R` and every real matrix
$`A_0` with entries in $`A` are nonsingular, and $`A_0^{-1} b_0 - x` lies in the box of the interval
residual for every real vector $`b_0` with entries in $`b`.

If some interval of $`X` is a single point, the interior of $`\operatorname{box}(X)` is empty, and
the hypotheses of the verification theorems fail because {name}`TauCeti.box` of $`X` and the box of
the interval residual are nonempty. For an empty index type, the only square matrix is the empty
matrix, whose determinant is one, and {name}`TauCeti.box` of $`X` is the whole space, which has
exactly one point, so the hypotheses and the conclusions of the verification theorems all hold.

## Main definitions

* $`\operatorname{linearResidual}(A, b, R, x, X)`: the interval residual
  $`R(b - A x) + (I - R A) X`, with {forward}`TauCeti.linearResidual_apply`.

## Main results

* {forward}`Matrix.linearResidual_pointMatrix_pure`: for the point interval matrix of $`A` and the
  vectors of point intervals of $`b` and $`y`, the interval residual is the vector of point
  intervals of $`R(b - A x) + (I - R A) y`.
* {forward}`TauCeti.linearResidual_mono`: in a nonassociative ring with a linear order, ordered
  addition and {name}`PosMulMono`, if every entry of $`A`, $`b` and $`X` is contained in the
  corresponding entry of $`A'`, $`b'` and $`X'`, then every coordinate of
  $`\operatorname{linearResidual}(A, b, R, x, X)` is contained in the same coordinate of
  $`\operatorname{linearResidual}(A', b', R, x, X')`.
* {forward}`TauCeti.mulVec_add_mulVec_mem_box_linearResidual`: under the same scalar hypotheses, for
  $`A_0 \in \operatorname{matrixBox}(A)`, $`b_0 \in \operatorname{box}(b)` and
  $`y \in \operatorname{box}(X)`, the residual $`R(b_0 - A_0 x) + (I - R A_0) y` lies in
  $`\operatorname{box}(\operatorname{linearResidual}(A, b, R, x, X))`.
* {forward}`Matrix.det_ne_zero_and_sub_mem_of_mapsTo_interior_of_fintype`: over any finite index
  type, if $`y \mapsto R(b - A x) + (I - R A) y` maps $`\operatorname{box}(X)` into its interior,
  then $`\det A \ne 0`, $`\det R \ne 0`, and $`A^{-1} b - x` is the image of a point of
  $`\operatorname{box}(X)` under this map.
* {forward}`Matrix.det_ne_zero_and_sub_mem_of_mapsTo_interior`: the same verification for matrices
  indexed by {forward_lean}`Fin n`.
* {forward}`TauCeti.verified_linearSystem_of_fintype`: over any finite index type, if
  $`\operatorname{box}(\operatorname{linearResidual}(A, b, R, x, X))` lies in the interior of
  $`\operatorname{box}(X)`, then $`\det R \ne 0`, and every $`A_0 \in \operatorname{matrixBox}(A)`
  has $`\det A_0 \ne 0` and
  $`A_0^{-1}(b_0) - x \in \operatorname{box}(\operatorname{linearResidual}(A, b, R, x, X))` for
  every $`b_0 \in \operatorname{box}(b)`.
* {forward}`TauCeti.verified_linearSystem`: the same verification for interval data indexed by
  {forward_lean}`Fin n`.

## Implementation notes

The interval residual and its rules allow rectangular data, with $`A` indexed by
$`\kappa \times \iota` and $`R` by $`\iota \times \kappa`, and scalars other than $`\mathbb{R}`,
such as $`\mathbb{Q}`. The verification theorems are for real square matrices.

If the affine map sends $`\operatorname{box}(X)` into its interior, then the spectral radius of
$`I - R A`, viewed as a complex matrix, is less than one
({name}`Matrix.spectralRadius_lt_one_of_mapsTo_interior_of_fintype`). Hence $`A` and $`R` are
nonsingular ({name}`Matrix.det_ne_zero_of_spectralRadius_lt_one`), and the iterates of the affine
map from any starting vector tend to its fixed point $`A^{-1} b - x`
({name}`Matrix.mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub`,
{name}`Matrix.tendsto_stationaryIterate_of_isFixedPt`). The iterates from a point of
$`\operatorname{box}(X)` stay in this closed set, so $`A^{-1} b - x` belongs to it.

## References

* S. M. Rump, _Verification methods: rigorous results using floating-point arithmetic_,
  Acta Numerica 19 (2010), 287–449, Theorem 10.6 and (10.14), p. 343, and Theorem 10.8, p. 344.
* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations* (2019), Theorem 12.7, p. 435.
-/

public section

open scoped Matrix

namespace TauCeti

open Matrix (pointMatrix)

section LinearResidual

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [Mul α] [One α] [AddCommGroup α]
  [Lattice α] [IsOrderedAddMonoid α]

/-- The interval residual $`R(b - A x) + (I - R A) X`, by interval operations. Entry $`(k, j)` of
$`I - R A` is the point interval of $`1_{k j}` minus the interval product of row $`k`
of {lean}`R` with column $`j` of {lean}`A`. -/
def linearResidual (A : κ → ι → NonemptyInterval α) (b : κ → NonemptyInterval α)
    (R : Matrix ι κ α) (x : ι → α) (X : ι → NonemptyInterval α) : ι → NonemptyInterval α :=
  fun i ↦
    intervalMulVec (pointMatrix R)
        (fun k ↦ b k - intervalMulVec A (fun j ↦ NonemptyInterval.pure (x j)) k) i +
      intervalMulVec
        (fun k j ↦ NonemptyInterval.pure ((1 : Matrix ι ι α) k j) -
          intervalMulVec (pointMatrix R) (fun l ↦ A l j) k) X i

/-- The coordinates of the interval residual. Like {name}`intervalMulVec`, the interval residual is
not unfolded by {tactic}`simp`; the {tactic}`simp` lemma
{forward}`Matrix.linearResidual_pointMatrix_pure` evaluates it on point data. -/
theorem linearResidual_apply (A : κ → ι → NonemptyInterval α) (b : κ → NonemptyInterval α)
    (R : Matrix ι κ α) (x : ι → α) (X : ι → NonemptyInterval α) (i : ι) :
    linearResidual A b R x X i =
      intervalMulVec (pointMatrix R)
          (fun k ↦ b k - intervalMulVec A (fun j ↦ NonemptyInterval.pure (x j)) k) i +
        intervalMulVec
          (fun k j ↦ NonemptyInterval.pure ((1 : Matrix ι ι α) k j) -
            intervalMulVec (pointMatrix R) (fun l ↦ A l j) k) X i := by
  rw [linearResidual]

end LinearResidual

end TauCeti

namespace Matrix

open TauCeti

/-- For the point interval matrix of {lean}`A` and the vectors of point intervals of {lean}`b` and
{lean}`y`, the interval residual is the vector of point intervals of $`R(b - A x) + (I - R A) y`. -/
@[simp]
theorem linearResidual_pointMatrix_pure {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [NonAssocRing α] [Lattice α] [IsOrderedAddMonoid α] (A : Matrix κ ι α) (b : κ → α)
    (R : Matrix ι κ α) (x y : ι → α) :
    linearResidual (pointMatrix A) (fun k ↦ NonemptyInterval.pure (b k)) R x
        (fun j ↦ NonemptyInterval.pure (y j)) =
      fun i ↦ NonemptyInterval.pure ((R *ᵥ (b - A *ᵥ x) + (1 - R * A) *ᵥ y : ι → α) i) := by
  have hC : (fun k j ↦ NonemptyInterval.pure ((1 : Matrix ι ι α) k j) -
      intervalMulVec (pointMatrix R) (fun l ↦ pointMatrix A l j) k) =
        pointMatrix (1 - R * A : Matrix ι ι α) := by
    funext k j
    simp only [pointMatrix_apply, intervalMulVec_pointMatrix_pure, NonemptyInterval.pure_sub_pure,
      mulVec_apply_eq_sum, Matrix.sub_apply, Matrix.mul_apply]
  funext i
  simp only [linearResidual_apply, hC, intervalMulVec_pointMatrix_pure,
    NonemptyInterval.pure_sub_pure, NonemptyInterval.pure_add_pure, ← Pi.sub_apply, ← Pi.add_apply]

end Matrix

namespace TauCeti

open Matrix (pointMatrix)

section Inclusion

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [NonAssocRing α] [LinearOrder α]
  [IsOrderedAddMonoid α] [PosMulMono α] {A : κ → ι → NonemptyInterval α}
  {b : κ → NonemptyInterval α} {X : ι → NonemptyInterval α}

/-- *Monotonicity of the interval residual*, coordinatewise. In a nonassociative ring with a linear
order, ordered addition and {name}`PosMulMono`, if $`A k j \le A' k j` for all $`k` and $`j`,
$`b k \le b' k` for every $`k` and $`X j \le X' j` for every $`j`, then the interval
{lean}`linearResidual A b R x X i` is contained in {lean}`linearResidual A' b' R x X' i` for every
{lean}`i`. -/
theorem linearResidual_mono {A' : κ → ι → NonemptyInterval α} {b' : κ → NonemptyInterval α}
    {X' : ι → NonemptyInterval α} (hA : ∀ k j, A k j ≤ A' k j) (hb : ∀ k, b k ≤ b' k)
    (hX : ∀ j, X j ≤ X' j) (R : Matrix ι κ α) (x : ι → α) (i : ι) :
    linearResidual A b R x X i ≤ linearResidual A' b' R x X' i := by
  rw [linearResidual_apply, linearResidual_apply]
  exact NonemptyInterval.add_le_add
    (intervalMulVec_mono (fun _ _ ↦ le_rfl)
      (fun k ↦ NonemptyInterval.sub_le_sub (hb k) (intervalMulVec_mono hA (fun _ ↦ le_rfl) k)) i)
    (intervalMulVec_mono (fun k j ↦ NonemptyInterval.sub_le_sub le_rfl
      (intervalMulVec_mono (fun _ _ ↦ le_rfl) (fun l ↦ hA l j) k)) hX i)

/-- *Enclosure of the residual.* In a nonassociative ring with a linear order, ordered addition
and {name}`PosMulMono`, if {lean}`A₀ ∈ matrixBox A`, {lean}`b₀ ∈ box b` and {lean}`y ∈ box X`, then
$`R(b_0 - A_0 x) + (I - R A_0) y` lies in {lean}`box (linearResidual A b R x X)`. -/
theorem mulVec_add_mulVec_mem_box_linearResidual {R : Matrix ι κ α} {x : ι → α}
    {A₀ : Matrix κ ι α} (hA₀ : A₀ ∈ matrixBox A) {b₀ : κ → α} (hb₀ : b₀ ∈ box b) {y : ι → α}
    (hy : y ∈ box X) :
    R *ᵥ (b₀ - A₀ *ᵥ x) + (1 - R * A₀) *ᵥ y ∈ box (linearResidual A b R x X) := by
  have h := linearResidual_mono (A := pointMatrix A₀) (A' := A)
    (b := fun k ↦ NonemptyInterval.pure (b₀ k)) (b' := b)
    (X := fun j ↦ NonemptyInterval.pure (y j)) (X' := X)
  -- Evaluate the residual on the point data, and rewrite each `pure a ≤ s` as `a ∈ s`.
  simp only [Matrix.linearResidual_pointMatrix_pure, Matrix.pointMatrix_apply,
    ← NonemptyInterval.coe_subset_coe, NonemptyInterval.coe_pure, Set.singleton_subset_iff,
    SetLike.mem_coe] at h
  exact mem_box.2 (h (mem_matrixBox.1 hA₀) (mem_box.1 hb₀) (mem_box.1 hy) R x)

end Inclusion

end TauCeti

namespace Matrix

open TauCeti

/-- *Verification of a point linear system.* Over any finite index type, if the affine map
$`y \mapsto R(b - A x) + (I - R A) y` sends {lean}`box X` into its interior, then {lean}`A` and
{lean}`R` are nonsingular and $`A^{-1} b - x` is the image under this map of a point of
{lean}`box X`. -/
theorem det_ne_zero_and_sub_mem_of_mapsTo_interior_of_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A R : Matrix ι ι ℝ) (b x : ι → ℝ) (X : ι → NonemptyInterval ℝ)
    (h : ∀ y ∈ box X, R *ᵥ (b - A *ᵥ x) + (1 - R * A) *ᵥ y ∈ interior (box X)) :
    A.det ≠ 0 ∧ R.det ≠ 0 ∧
      A⁻¹ *ᵥ b - x ∈ (fun y ↦ R *ᵥ (b - A *ᵥ x) + (1 - R * A) *ᵥ y) '' box X := by
  have hρ := spectralRadius_lt_one_of_mapsTo_interior_of_fintype _ _ X h
  obtain ⟨hA, hR⟩ := det_ne_zero_of_spectralRadius_lt_one A R hρ
  -- `A⁻¹ b` solves `A y = b`, so the error is a fixed point of the affine map.
  have hfix : R *ᵥ (b - A *ᵥ x) + (1 - R * A) *ᵥ (A⁻¹ *ᵥ b - x) = A⁻¹ *ᵥ b - x :=
    mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub A R
      (mulVec_nonsing_inv_mulVec (isUnit_iff_ne_zero.2 hA) b)
  -- The iterates of the affine map from a point of the box stay in it and tend to the error.
  have hmaps : Set.MapsTo (fun y ↦ (1 - R * A) *ᵥ y + R *ᵥ (b - A *ᵥ x)) (box X) (box X) :=
    fun y hy ↦ Set.mem_of_eq_of_mem (add_comm _ _) (interior_subset (h y hy))
  have hiter (k : ℕ) :
      stationaryIterate (1 - R * A) (R *ᵥ (b - A *ᵥ x)) (fun i ↦ (X i).fst) k ∈ box X := by
    rw [stationaryIterate_def]
    exact hmaps.iterate k (fst_mem_box X)
  rw [Complex.coe_algebraMap, ← isTopologicallyNilpotent_iff_spectralRadius_map_lt_one] at hρ
  have hlim := tendsto_stationaryIterate_of_isFixedPt (1 - R * A) (R *ᵥ (b - A *ᵥ x))
    (fun i ↦ (X i).fst) hρ
    (Function.mem_fixedPoints.1 (Function.mem_fixedPoints_iff.2 ((add_comm _ _).trans hfix)))
  exact ⟨hA, hR, _, (isClosed_box X).mem_of_tendsto hlim (.of_forall hiter), hfix⟩

/-- *Verification of a point linear system.* If the affine map $`y \mapsto R(b - A x) + (I - R A) y`
sends {lean}`box X` into its interior, then {lean}`A` and {lean}`R` are nonsingular and
$`A^{-1} b - x` is the image under this map of a point of {lean}`box X`. This is the specialization
of {name}`det_ne_zero_and_sub_mem_of_mapsTo_interior_of_fintype` to {lean}`Fin n`. -/
theorem det_ne_zero_and_sub_mem_of_mapsTo_interior {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ) (X : Fin n → NonemptyInterval ℝ)
    (h : ∀ y ∈ box X, R *ᵥ (b - A *ᵥ x) + (1 - R * A) *ᵥ y ∈ interior (box X)) :
    A.det ≠ 0 ∧ R.det ≠ 0 ∧
      A⁻¹ *ᵥ b - x ∈ (fun y ↦ R *ᵥ (b - A *ᵥ x) + (1 - R * A) *ᵥ y) '' box X :=
  det_ne_zero_and_sub_mem_of_mapsTo_interior_of_fintype A R b x X h

end Matrix

namespace TauCeti

/-- *Verification of an interval linear system.* Over any finite index type, if the interval
residual $`Y = R(b - A x) + (I - R A) X` has its box in the interior of {lean}`box X`, then
{lean}`R` and every real matrix $`A_0` with entries in {lean}`A` are nonsingular, and
$`A_0^{-1}(b_0) - x \in \operatorname{box}(Y)` for every such $`A_0` and every
$`b_0 \in \operatorname{box}(b)`. -/
theorem verified_linearSystem_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → NonemptyInterval ℝ) (b : ι → NonemptyInterval ℝ) (R : Matrix ι ι ℝ) (x : ι → ℝ)
    (X : ι → NonemptyInterval ℝ) (h : box (linearResidual A b R x X) ⊆ interior (box X)) :
    R.det ≠ 0 ∧ ∀ A₀ ∈ matrixBox A, A₀.det ≠ 0 ∧
      ∀ b₀ ∈ box b, A₀⁻¹ *ᵥ b₀ - x ∈ box (linearResidual A b R x X) := by
  have key : ∀ A₀ ∈ matrixBox A, ∀ b₀ ∈ box b, A₀.det ≠ 0 ∧ R.det ≠ 0 ∧
      A₀⁻¹ *ᵥ b₀ - x ∈ box (linearResidual A b R x X) := by
    intro A₀ hA₀ b₀ hb₀
    have hmem : ∀ y ∈ box X,
        R *ᵥ (b₀ - A₀ *ᵥ x) + (1 - R * A₀) *ᵥ y ∈ box (linearResidual A b R x X) :=
      fun y hy ↦ mulVec_add_mulVec_mem_box_linearResidual hA₀ hb₀ hy
    obtain ⟨hA, hR, hsub⟩ :=
      Matrix.det_ne_zero_and_sub_mem_of_mapsTo_interior_of_fintype A₀ R b₀ x X
        fun y hy ↦ h (hmem y hy)
    exact ⟨hA, hR, Set.image_subset_iff.2 hmem hsub⟩
  -- `R.det ≠ 0` comes from the lower corners of `matrixBox A` and `box b`.
  have hb := fst_mem_box b
  exact ⟨(key _ (fst_mem_matrixBox A) _ hb).2.1, fun A₀ hA₀ ↦
    ⟨(key A₀ hA₀ _ hb).1, fun b₀ hb₀ ↦ (key A₀ hA₀ b₀ hb₀).2.2⟩⟩

/-- *Verification of an interval linear system.* If the interval residual
$`Y = R(b - A x) + (I - R A) X` has its box in the interior of {lean}`box X`, then {lean}`R` and
every real matrix $`A_0` with entries in {lean}`A` are nonsingular, and
$`A_0^{-1}(b_0) - x \in \operatorname{box}(Y)` for every such $`A_0` and every
$`b_0 \in \operatorname{box}(b)`. This is the specialization of
{name}`verified_linearSystem_of_fintype` to {lean}`Fin n`. -/
theorem verified_linearSystem {n : ℕ} (A : Fin n → Fin n → NonemptyInterval ℝ)
    (b : Fin n → NonemptyInterval ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (X : Fin n → NonemptyInterval ℝ) (h : box (linearResidual A b R x X) ⊆ interior (box X)) :
    R.det ≠ 0 ∧ ∀ A₀ ∈ matrixBox A, A₀.det ≠ 0 ∧
      ∀ b₀ ∈ box b, A₀⁻¹ *ᵥ b₀ - x ∈ box (linearResidual A b R x X) :=
  verified_linearSystem_of_fintype A b R x X h

end TauCeti
