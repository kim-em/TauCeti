/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.Logic.Equiv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tucker format of tensors

A tensor of order $`d` with dimensions {forward_lean (ns := TauCeti)}`(n : Fin d → ℕ)` is a function
$`T : (\forall i, \operatorname{Fin}(n(i))) \to \Bbbk`. Its mode-$`j` unfolding
{forward_lean (ns := TauCeti)}`modeUnfold T j` is the matrix with rows indexed by mode $`j` and
columns by the other modes; $`\operatorname{modeApply}(j, M, T)` applies a matrix $`M` along mode
$`j`, and $`\operatorname{kronApply}(P, T)` applies one matrix $`P(j)` along every mode $`j`. The
tensor $`T` is in the Tucker format {forward_lean (ns := TauCeti)}`(r : Fin d → ℕ)`,
$`\operatorname{IsTuckerLE}(r, T)`, when it has a core tensor $`C` of dimensions $`r` and one factor
matrix $`U(j)` with $`r(j)` columns per mode: $`T(x) = \sum_y C(y) \cdot \prod_j U(j)(x(j), y(j))`.

Over a field, the Tucker format $`r` is the set of tensors whose mode-$`j` unfolding has rank at
most $`r(j)` for every $`j` ({forward}`TauCeti.isTuckerLE_iff_rank_modeUnfold_le`). One direction
factors each unfolding through $`U(j)`; for the other, a product $`U(j) \cdot W(j)` through
$`\operatorname{Fin}(r(j))` fixes the columns of the $`j`-th unfolding, so the Kronecker action of
all these products fixes $`T` ({forward}`TauCeti.kronApply_eq_self_of_forall_modeApply_eq_self`),
and its core is the action of the $`W(j)` on $`T`. The Kronecker action is multiplication by the
Kronecker product {name}`Matrix.kroneckerPi` ({forward}`TauCeti.kronApply_eq_kroneckerPi_mulVec`).
Since rank is lower semicontinuous, the format is closed
({forward}`TauCeti.isClosed_setOf_isTuckerLE`), and over a proper normed field every tensor has a
nearest tensor in the Tucker format for the squared Frobenius distance
{forward (full := TauCeti.sqDist)}`sqDist` ({forward}`TauCeti.exists_isMinOn_sqDist_isTuckerLE`).

## Main definitions

* {forward}`TauCeti.sqDist`: the squared Frobenius distance of two tensors.
* {forward}`TauCeti.modeUnfold`: the mode-$`j` unfolding of a tensor.
* {forward}`TauCeti.modeApply`: the action of a matrix along mode $`j`.
* {forward}`TauCeti.kronApply`: the action of one matrix per mode.
* {forward}`TauCeti.IsTuckerLE`: the Tucker format with core dimensions $`r`.

## Main results

* {forward}`TauCeti.sqDist_self`, {forward}`TauCeti.sqDist_comm`,
  {forward}`TauCeti.sqDist_eq_zero_iff`: basic properties of the squared Frobenius distance.
* {forward}`TauCeti.exists_isMinOn_sqDist_of_isClosed`: every nonempty closed set of tensors
  contains a nearest tensor to any given tensor.
* {forward}`TauCeti.sqDist_eq_frobenius_norm_modeUnfold_sub_sq`: unfolding preserves squared
  Frobenius distances.
* {forward}`TauCeti.modeUnfold_injective`, {forward}`TauCeti.modeUnfold_modeApply`,
  {forward}`TauCeti.modeApply_one`, {forward}`TauCeti.modeApply_modeApply`: a tensor is determined
  by its mode-$`j` unfolding, on which the action along mode $`j` is matrix multiplication.
* {forward}`TauCeti.kronApply_eq_kroneckerPi_mulVec`, {forward}`TauCeti.kronApply_kronApply`,
  {forward}`TauCeti.kronApply_one`, {forward}`TauCeti.kronApply_mulSingle`: the Kronecker action is
  multiplication by {name}`Matrix.kroneckerPi`, so it is multiplicative, the identity matrices act
  trivially, and a single matrix acts along its mode.
* {forward}`TauCeti.isTuckerLE_iff_rank_modeUnfold_le`: Tucker ranks are unfolding ranks.
* {forward}`TauCeti.isClosed_setOf_isTuckerLE`: the Tucker format is closed.
* {forward}`TauCeti.exists_isMinOn_sqDist_isTuckerLE`: every tensor has a best approximation in the
  Tucker format.

The mode-$`j` unfolding is adapted from B. Braams, lean-NASC
({url}`https://github.com/bjbraams/lean-NASC`), the file NASC/LowRankApproximation/Tensors.lean
({forward (full := TauCeti.modeUnfold)}`modeUnfold`,
{forward (full := TauCeti.modeUnfold_apply)}`modeUnfold_apply`), here written through
{name}`Equiv.piSplitAt`.

## References

* W. Hackbusch, _Tensor Spaces and Numerical Tensor Calculus_, Springer Series in Computational
  Mathematics 42, Springer, 2012: §8.1, Definition 8.1, Remark 8.4 and Lemma 8.6, pp. 218–219,
  and Theorem 10.8, p. 290.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

section SqDist

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- The squared Frobenius distance {lean}`∑ x, ‖T x - u x‖ ^ 2` of two tensors {lean}`T` and
{lean}`u`. -/
noncomputable def sqDist {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T u : (∀ p, Fin (n p)) → 𝕜) : ℝ :=
  ∑ x, ‖T x - u x‖ ^ 2

/-- Unfolding {name}`sqDist`. -/
theorem sqDist_def {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T u : (∀ p, Fin (n p)) → 𝕜) : sqDist T u = ∑ x, ‖T x - u x‖ ^ 2 := (rfl)

/-- The squared Frobenius distance is nonnegative. -/
theorem sqDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T u : (∀ p, Fin (n p)) → 𝕜) : 0 ≤ sqDist T u :=
  sum_nonneg fun _ _ ↦ by positivity

/-- The squared Frobenius distance to a fixed tensor is continuous. -/
@[fun_prop]
theorem continuous_sqDist {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T : (∀ p, Fin (n p)) → 𝕜) : Continuous (sqDist T) := by
  unfold sqDist
  fun_prop

/-- The squared Frobenius distance of a tensor to itself is $`0`. -/
@[simp]
theorem sqDist_self {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T : (∀ p, Fin (n p)) → 𝕜) : sqDist T T = 0 := by
  simp [sqDist_def]

/-- The squared Frobenius distance is symmetric. -/
theorem sqDist_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T u : (∀ p, Fin (n p)) → 𝕜) : sqDist T u = sqDist u T := by
  simp only [sqDist_def, norm_sub_rev]

end SqDist

/-- For tensors over a normed group, the squared Frobenius distance vanishes exactly on equal
tensors. -/
@[simp]
theorem sqDist_eq_zero_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ι → ℕ} {T u : (∀ p, Fin (n p)) → 𝕜} : sqDist T u = 0 ↔ T = u := by
  rw [sqDist_def, sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity, funext_iff]
  simp [sub_eq_zero]

/-- Over a proper normed group, the squared Frobenius distance to a fixed tensor tends to
infinity outside compact sets. -/
theorem tendsto_sqDist_cocompact_atTop {𝕜 : Type*} [NormedAddCommGroup 𝕜] [ProperSpace 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T : (∀ i, Fin (n i)) → 𝕜) :
    Filter.Tendsto (sqDist T) (Filter.cocompact ((∀ i, Fin (n i)) → 𝕜)) Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun b ↦ ?_
  have hR : 0 ≤ ‖T‖ + |b| + 1 := by positivity
  refine (tendsto_norm_cocompact_atTop.eventually_gt_atTop (‖T‖ + |b| + 1)).mono
    fun w hw ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x, ‖T‖ + |b| + 1 < ‖w x‖ := by
    by_contra! H
    exact hw.not_ge ((pi_norm_le_iff_of_nonneg hR).mpr H)
  have h1 : ‖T x‖ ≤ ‖T‖ := norm_le_pi_norm T x
  have h2 : ‖w x‖ - ‖T x‖ ≤ ‖T x - w x‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have h3 : ‖T x - w x‖ ≤ ‖T x - w x‖ ^ 2 :=
    le_self_pow₀ (by linarith [abs_nonneg b]) two_ne_zero
  have h4 : ‖T x - w x‖ ^ 2 ≤ sqDist T w :=
    single_le_sum (f := fun x ↦ ‖T x - w x‖ ^ 2) (fun _ _ ↦ by positivity) (mem_univ x)
  linarith [le_abs_self b]

/-- Over a proper normed group, every tensor {lean}`T` has a nearest tensor $`u`, for the squared
Frobenius distance, in every nonempty closed set {lean}`s` of tensors. -/
theorem exists_isMinOn_sqDist_of_isClosed {𝕜 : Type*} [NormedAddCommGroup 𝕜] [ProperSpace 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (T : (∀ i, Fin (n i)) → 𝕜)
    {s : Set ((∀ i, Fin (n i)) → 𝕜)} (hs : IsClosed s) (hne : s.Nonempty) :
    ∃ u ∈ s, IsMinOn (sqDist T) s u := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hfar := (tendsto_sqDist_cocompact_atTop T).eventually_ge_atTop (sqDist T u₀)
  exact (continuous_sqDist T).continuousOn.exists_isMinOn' hs hu₀ (hfar.filter_mono inf_le_left)

variable {𝕜 : Type*} {d : ℕ} {n : Fin d → ℕ}

/-- The mode-{lean}`j` unfolding of a tensor {lean}`T`: the matrix with rows indexed by mode
{lean}`j` and columns by the other modes, whose entry at $`(a, b)` is {lean}`T` at the index that is
$`a` at mode {lean}`j` and $`b` elsewhere. -/
def modeUnfold (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) :
    Matrix (Fin (n j)) (∀ k : {k : Fin d // k ≠ j}, Fin (n k.val)) 𝕜 :=
  of fun a b ↦ T ((Equiv.piSplitAt j fun i ↦ Fin (n i)).symm (a, b))

/-- Unfolding {name}`modeUnfold`. -/
theorem modeUnfold_def (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) :
    modeUnfold T j = of fun a b ↦ T ((Equiv.piSplitAt j fun i ↦ Fin (n i)).symm (a, b)) :=
  (rfl)

/-- The entries of the mode-{lean}`j` unfolding. -/
@[simp]
theorem modeUnfold_apply (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) (a : Fin (n j))
    (b : ∀ k : {k : Fin d // k ≠ j}, Fin (n k.val)) :
    modeUnfold T j a b = T ((Equiv.piSplitAt j fun i ↦ Fin (n i)).symm (a, b)) := (rfl)

/-- The entry of the mode-{lean}`j` unfolding at the row {lean}`x j` and the column given by the
other coordinates of {lean}`x` is {lean}`T x`. -/
theorem modeUnfold_apply_self (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) (x : ∀ i, Fin (n i)) :
    modeUnfold T j (x j) (fun k ↦ x k.val) = T x := by
  rw [modeUnfold_apply, ← Equiv.piSplitAt_apply, Equiv.symm_apply_apply]

/-- A tensor is determined by its mode-{lean}`j` unfolding. -/
theorem modeUnfold_injective (j : Fin d) :
    Function.Injective fun T : (∀ i, Fin (n i)) → 𝕜 ↦ modeUnfold T j := by
  intro T u h
  funext x
  rw [← modeUnfold_apply_self T j x, ← modeUnfold_apply_self u j x]
  exact congrFun₂ h _ _

/-- The squared Frobenius distance of two tensors is the squared Frobenius norm of the difference
of their mode-{lean}`j` unfoldings, for every mode {lean}`j`. -/
theorem sqDist_eq_frobenius_norm_modeUnfold_sub_sq [SeminormedAddCommGroup 𝕜]
    (T u : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) :
    sqDist T u = ‖modeUnfold T j - modeUnfold u j‖ ^ 2 := by
  rw [sqDist_def, frobenius_norm_sq_eq_sum_norm_sq,
    ← (Equiv.piSplitAt j fun i ↦ Fin (n i)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.sub_apply, modeUnfold_apply]

/-- The mode-{lean}`j` unfolding depends continuously on the tensor. -/
@[fun_prop]
theorem continuous_modeUnfold [TopologicalSpace 𝕜] (j : Fin d) :
    Continuous fun T : (∀ i, Fin (n i)) → 𝕜 ↦ modeUnfold T j :=
  continuous_matrix fun _ _ ↦ continuous_apply _

section Semiring

variable [NonUnitalNonAssocSemiring 𝕜]

/-- The action of a matrix {lean}`M` along mode {lean}`j`: the tensor whose mode-{lean}`j` unfolding
is {lean}`M * modeUnfold T j`. -/
def modeApply (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) :
    (∀ i, Fin (n i)) → 𝕜 :=
  fun x ↦ (M * modeUnfold T j) (x j) (fun k ↦ x k.val)

/-- Unfolding {name}`modeApply`. -/
theorem modeApply_def (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) :
    modeApply j M T = fun x ↦ (M * modeUnfold T j) (x j) (fun k ↦ x k.val) := (rfl)

/-- The mode-{lean}`j` unfolding of {lean}`modeApply j M T` is {lean}`M * modeUnfold T j`. -/
@[simp]
theorem modeUnfold_modeApply (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) : modeUnfold (modeApply j M T) j = M * modeUnfold T j := by
  ext a b
  rw [modeUnfold_apply, modeApply_def]
  exact congrArg₂ (M * modeUnfold T j) (Equiv.piSplitAt_symm_apply_self ..)
    (funext fun k ↦ Equiv.piSplitAt_symm_apply_val ..)

/-- A matrix acts trivially along mode {lean}`j` exactly when it fixes the mode-{lean}`j` unfolding.
-/
theorem modeApply_eq_self_iff (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) : modeApply j M T = T ↔ M * modeUnfold T j = modeUnfold T j := by
  rw [← (modeUnfold_injective j).eq_iff, modeUnfold_modeApply]

end Semiring

/-- The identity matrix acts trivially along mode {lean}`j`. -/
@[simp]
theorem modeApply_one [NonAssocSemiring 𝕜] (j : Fin d) (T : (∀ i, Fin (n i)) → 𝕜) :
    modeApply j 1 T = T :=
  (modeApply_eq_self_iff j 1 T).mpr (Matrix.one_mul _)

/-- Acting by {lean}`N` and then by {lean}`M` along mode {lean}`j` is acting by $`M \cdot N`. -/
@[simp]
theorem modeApply_modeApply [NonUnitalSemiring 𝕜] (j : Fin d)
    (M N : Matrix (Fin (n j)) (Fin (n j)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) :
    modeApply j M (modeApply j N T) = modeApply j (M * N) T :=
  modeUnfold_injective j <| by simp only [modeUnfold_modeApply, Matrix.mul_assoc]

section CommSemiring

variable [CommSemiring 𝕜]

/-- The Kronecker action $`(P_0 \otimes \cdots \otimes P_{d-1}) T` of one matrix $`P(j)` along every
mode $`j`. -/
def kronApply (P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) :
    (∀ i, Fin (n i)) → 𝕜 :=
  fun x ↦ ∑ y, (∏ j, P j (x j) (y j)) * T y

/-- Unfolding {name}`kronApply`. -/
theorem kronApply_def (P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) :
    kronApply P T = fun x ↦ ∑ y, (∏ j, P j (x j) (y j)) * T y := (rfl)

/-- The Kronecker action of the $`P(j)` is multiplication by their Kronecker product. -/
theorem kronApply_eq_kroneckerPi_mulVec (P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) : kronApply P T = kroneckerPi P *ᵥ T := by
  funext x
  simp only [kronApply_def, mulVec, dotProduct, kroneckerPi_apply]

/-- The Kronecker action is multiplicative: acting by {lean}`Q` and then by {lean}`P` is acting by
the products $`P(j) \cdot Q(j)`. -/
theorem kronApply_kronApply (P Q : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) :
    kronApply P (kronApply Q T) = kronApply (fun j ↦ P j * Q j) T := by
  simp only [kronApply_eq_kroneckerPi_mulVec, mulVec_mulVec, kroneckerPi_mul]

/-- The identity matrices act trivially. -/
@[simp]
theorem kronApply_one (T : (∀ i, Fin (n i)) → 𝕜) :
    kronApply (fun j ↦ (1 : Matrix (Fin (n j)) (Fin (n j)) 𝕜)) T = T := by
  rw [kronApply_eq_kroneckerPi_mulVec, kroneckerPi_one, one_mulVec]

/-- A single matrix {lean}`M` at mode {lean}`j`, with identity matrices at the other modes, acts as
{lean}`modeApply j M`. -/
@[simp]
theorem kronApply_mulSingle (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) : kronApply (Pi.mulSingle j M) T = modeApply j M T := by
  funext x
  simp only [kronApply_def, modeApply_def]
  rw [← (Equiv.piSplitAt j fun i ↦ Fin (n i)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, modeUnfold_apply]
  refine sum_congr rfl fun a _ ↦
    (Fintype.sum_eq_single (fun k : {k // k ≠ j} ↦ x k.val) fun b hb ↦ ?_).trans ?_
  · obtain ⟨k, hbk⟩ := Function.ne_iff.mp hb
    simp only [Fintype.prod_eq_mul_prod_subtype_ne _ j, Equiv.piSplitAt_symm_apply_val]
    rw [prod_eq_zero (i := k) (mem_univ _)
      (by simp [Pi.mulSingle_eq_of_ne k.property, Ne.symm hbk]), mul_zero,
      zero_mul]
  · have hone : ∏ k : {k // k ≠ j},
        Pi.mulSingle (M := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) 𝕜) j M k (x k) (x k) = 1 :=
      prod_eq_one fun k _ ↦ by rw [Pi.mulSingle_eq_of_ne k.property, one_apply_eq]
    simp only [Fintype.prod_eq_mul_prod_subtype_ne _ j, Equiv.piSplitAt_symm_apply_self,
      Equiv.piSplitAt_symm_apply_val, hone, Pi.mulSingle_eq_same, mul_one]

/-- If each $`P(j)` acts trivially on {lean}`T` along mode $`j`, then the Kronecker action of all
the $`P(j)` fixes {lean}`T`. -/
theorem kronApply_eq_self_of_forall_modeApply_eq_self
    (P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜)
    (h : ∀ j, modeApply j (P j) T = T) : kronApply P T = T := by
  classical
  have key (S : Finset (Fin d)) : kronApply (fun j ↦ if j ∈ S then P j else 1) T = T := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      have hfac : (fun j ↦ if j ∈ insert i S then P j else 1) =
          fun j ↦ (if j ∈ S then P j else 1) *
            Pi.mulSingle (M := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) 𝕜) i (P i) j := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
      rw [hfac, ← kronApply_kronApply, kronApply_mulSingle, h, ih]
  simpa using key univ

/-- {lean}`IsTuckerLE r T`: the tensor {lean}`T` is in the Tucker format with core dimensions
{lean}`r`, that is, $`T(x) = \sum_y C(y) \cdot \prod_j U(j)(x(j), y(j))` for a core tensor $`C` of
dimensions {lean}`r` and one factor matrix $`U(j)` with $`r(j)` columns per mode. -/
def IsTuckerLE (r : Fin d → ℕ) (T : (∀ i, Fin (n i)) → 𝕜) : Prop :=
  ∃ (C : (∀ j, Fin (r j)) → 𝕜) (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜),
    T = fun x ↦ ∑ y, C y * ∏ j, U j (x j) (y j)

/-- Unfolding {name}`IsTuckerLE`. -/
theorem isTuckerLE_def (r : Fin d → ℕ) (T : (∀ i, Fin (n i)) → 𝕜) :
    IsTuckerLE r T ↔ ∃ (C : (∀ j, Fin (r j)) → 𝕜) (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜),
      T = fun x ↦ ∑ y, C y * ∏ j, U j (x j) (y j) := Iff.rfl

/-- The zero tensor is in every Tucker format. -/
@[simp]
theorem isTuckerLE_zero (r : Fin d → ℕ) : IsTuckerLE r (0 : (∀ i, Fin (n i)) → 𝕜) :=
  ⟨0, 0, funext fun _ ↦ by simp⟩

/-- In the Tucker format, the mode-{lean}`j` unfolding factors through the factor matrix
{lean}`U j`. -/
theorem modeUnfold_sum_mul_prod_eq_mul {r : Fin d → ℕ} (C : (∀ j, Fin (r j)) → 𝕜)
    (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜) (j : Fin d) :
    modeUnfold (fun x ↦ ∑ y, C y * ∏ j, U j (x j) (y j)) j =
      U j * of fun c b ↦
        ∑ y, if y j = c then C y * ∏ k : {k : Fin d // k ≠ j}, U k (b k) (y k) else 0 := by
  ext a b
  simp only [modeUnfold_apply, Matrix.mul_apply, of_apply, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [sum_ite_eq, mem_univ, ite_true, Fintype.prod_eq_mul_prod_subtype_ne _ j,
    Equiv.piSplitAt_symm_apply_self, Equiv.piSplitAt_symm_apply_val]
  ring

end CommSemiring

/-- *Tucker ranks are unfolding ranks* (Hackbusch, Remark 8.4). Over a field, {lean}`T` is in the
Tucker format {lean}`r` exactly when every mode-$`j` unfolding of {lean}`T` has rank at most
$`r(j)`.
-/
theorem isTuckerLE_iff_rank_modeUnfold_le [Field 𝕜] (r : Fin d → ℕ)
    (T : (∀ i, Fin (n i)) → 𝕜) : IsTuckerLE r T ↔ ∀ j, (modeUnfold T j).rank ≤ r j := by
  refine ⟨fun ⟨C, U, hT⟩ j ↦ ?_, fun h ↦ ?_⟩
  · rw [rank_le_iff_exists_eq_mul, hT]
    exact ⟨U j, _, modeUnfold_sum_mul_prod_eq_mul C U j⟩
  choose U W hUW using fun j ↦ exists_mul_mul_eq_self_of_rank_le (modeUnfold T j) (h j)
  have hP : kronApply (fun j ↦ U j * W j) T = T :=
    kronApply_eq_self_of_forall_modeApply_eq_self _ T fun j ↦
      (modeApply_eq_self_iff j _ T).mpr (hUW j)
  rw [kronApply_eq_kroneckerPi_mulVec, kroneckerPi_mul, ← mulVec_mulVec] at hP
  refine ⟨kroneckerPi W *ᵥ T, U, ?_⟩
  conv_lhs => rw [← hP]
  funext x
  simp only [mulVec, dotProduct, kroneckerPi_apply]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- *The Tucker format is closed* (Hackbusch, Lemma 8.6): over a field with continuous ring
operations and closed points, the Tucker format {lean}`r` is a closed set of tensors. -/
theorem isClosed_setOf_isTuckerLE [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [T1Space 𝕜] (r : Fin d → ℕ) : IsClosed {T : (∀ i, Fin (n i)) → 𝕜 | IsTuckerLE r T} := by
  simp_rw [isTuckerLE_iff_rank_modeUnfold_le, Set.ofPred_forall]
  exact isClosed_iInter fun j ↦
    (isClosed_setOfPred_rank_le (r j)).preimage (continuous_modeUnfold j)

/-- *Best approximation in the Tucker format* (Hackbusch, Theorem 10.8): over a proper normed field,
every tensor {lean}`T` has a nearest tensor $`u` in the Tucker format {lean}`r` for the squared
Frobenius distance. -/
theorem exists_isMinOn_sqDist_isTuckerLE [NormedField 𝕜] [ProperSpace 𝕜] (r : Fin d → ℕ)
    (T : (∀ i, Fin (n i)) → 𝕜) :
    ∃ u, IsTuckerLE r u ∧ ∀ w, IsTuckerLE r w → sqDist T u ≤ sqDist T w := by
  obtain ⟨u, hu, hmin⟩ :=
    exists_isMinOn_sqDist_of_isClosed T (isClosed_setOf_isTuckerLE r) ⟨0, isTuckerLE_zero r⟩
  exact ⟨u, hu, fun w hw ↦ hmin hw⟩

end TauCeti
