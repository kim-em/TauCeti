/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity
import scripts.DocRoles

set_option doc.verso true

/-!
# The restricted nullspace property and exact recovery by basis pursuit

A design $`X` of type {forward_lean}`Matrix m ι ℝ` acts on {forward_lean}`EuclideanSpace ℝ ι` by
{name}`Matrix.toEuclideanLin` applied to $`X`. Basis pursuit estimates a vector $`\beta` from its
noiseless measurements $`y = X\beta` by minimizing the $`\mathcal{l}^1` norm $`\|b\|_1` over all
$`b` with $`Xb = y`. The restricted nullspace property of $`X` with respect to a set $`S` of
coordinates says that the kernel of $`X` meets the cone
$`C_1(S) = \{\delta \mid \|\delta_{S^c}\|_1 \le \|\delta_S\|_1\}` only at $`0`, where
$`\|\delta_S\|_1` is the restricted $`\mathcal{l}^1` norm
{forward_lean}`EuclideanSpace.restrictedL1Norm δ S`. It is exactly the condition under which basis
pursuit recovers every vector supported in $`S`.

## Main definitions

* {forward}`Matrix.HasRestrictedNullspace` $`X` $`S`: $`X\delta = 0` and
  $`\|\delta_{S^c}\|_1 \le \|\delta_S\|_1` imply $`\delta = 0`.
* {forward}`Matrix.IsBasisPursuitSolution` $`X` $`y` $`b`: $`Xb = y` and $`b` minimizes
  $`\|\cdot\|_1` on $`\{b' \mid Xb' = y\}`.

## Main results

* {forward}`Matrix.hasRestrictedNullspace_iff_basisPursuit`: $`X` has the restricted nullspace
  property with respect to $`S` iff every $`\beta` supported in $`S` is the unique basis pursuit
  solution for $`y = X\beta` (Wainwright, Thm 7.8).
* {forward}`Matrix.HasRestrictedNullspace.isBasisPursuitSolution`,
  {forward}`Matrix.HasRestrictedNullspace.eq_of_isBasisPursuitSolution`: the two halves of exact
  recovery.
* {forward}`Matrix.hasRestrictedNullspace_empty`, {forward}`Matrix.HasRestrictedNullspace.anti`: the
  property holds for $`S = \emptyset` and passes to subsets of $`S`.
* {forward}`Matrix.HasRestrictedNullspace.of_smul`: the property passes from $`c \cdot X` to $`X`.

## References

* M. J. Wainwright, _High-Dimensional Statistics: A Non-Asymptotic Viewpoint_, Cambridge
  University Press, 2019, Def 7.7 and Thm 7.8 (p. 202).
* S. Foucart and H. Rauhut, _A Mathematical Introduction to Compressive Sensing_, Birkhäuser,
  2013, Def 4.1 and Thm 4.5 (p. 79).

The results are adapted from the lean-CKSD project ({url}`https://github.com/bjbraams/lean-CKSD`),
file
[CKSD/Nonparametric/SparseRecovery/Basic.lean](https://github.com/bjbraams/lean-CKSD/blob/main/CKSD/Nonparametric/SparseRecovery/Basic.lean)
(the source's nullspace property definition, the source's characterization lemma for it), restated
for the non-strict cone and for basis pursuit solutions.
-/

public section

noncomputable section

open Finset EuclideanSpace

namespace Matrix

variable {m ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The restricted nullspace property -/

/-- The restricted nullspace property of {lean}`X` with respect to {lean}`S`: the kernel of
{lean}`X` meets the cone $`C_1(S) = \{\delta \mid \|\delta_{S^c}\|_1 \le \|\delta_S\|_1\}` only at
$`0`. -/
def HasRestrictedNullspace (X : Matrix m ι ℝ) (S : Finset ι) : Prop :=
  ∀ δ : EuclideanSpace ℝ ι, toEuclideanLin X δ = 0 →
    δ.restrictedL1Norm Sᶜ ≤ δ.restrictedL1Norm S → δ = 0

/-- The restricted nullspace property says that $`X\delta = 0` and
$`\|\delta_{S^c}\|_1 \le \|\delta_S\|_1` imply $`\delta = 0`. -/
theorem hasRestrictedNullspace_def (X : Matrix m ι ℝ) (S : Finset ι) :
    X.HasRestrictedNullspace S ↔ ∀ δ : EuclideanSpace ℝ ι, toEuclideanLin X δ = 0 →
      δ.restrictedL1Norm Sᶜ ≤ δ.restrictedL1Norm S → δ = 0 :=
  Iff.rfl

/-- Every matrix has the restricted nullspace property with respect to {lean}`(∅ : Finset ι)`, since
the cone $`C_1(\emptyset)` is $`\{0\}`. -/
@[simp]
theorem hasRestrictedNullspace_empty (X : Matrix m ι ℝ) : X.HasRestrictedNullspace ∅ := by
  intro δ _ hδ
  rw [compl_empty, restrictedL1Norm_empty] at hδ
  have h0 := restrictedL1Norm_eq_zero_iff.1 (le_antisymm hδ (δ.restrictedL1Norm_nonneg _))
  ext j
  exact h0 j (mem_univ j)

/-- The restricted nullspace property with respect to {lean}`S` passes to every subset of {lean}`S`,
since the cone $`C_1(T)` is contained in $`C_1(S)` for $`T \subseteq S`. -/
theorem HasRestrictedNullspace.anti {X : Matrix m ι ℝ} {S T : Finset ι}
    (h : X.HasRestrictedNullspace S) (hTS : T ⊆ S) : X.HasRestrictedNullspace T :=
  fun δ hXδ hδ ↦ h δ hXδ <| calc
    δ.restrictedL1Norm Sᶜ ≤ δ.restrictedL1Norm Tᶜ :=
        δ.restrictedL1Norm_mono (compl_subset_compl.2 hTS)
    _ ≤ δ.restrictedL1Norm T := hδ
    _ ≤ δ.restrictedL1Norm S := δ.restrictedL1Norm_mono hTS

/-- The restricted nullspace property passes from $`c \cdot X` to {lean}`X`, since the kernel of
{lean}`X` is contained in the kernel of $`c \cdot X`. -/
theorem HasRestrictedNullspace.of_smul {X : Matrix m ι ℝ} {S : Finset ι} {c : ℝ}
    (h : (c • X).HasRestrictedNullspace S) : X.HasRestrictedNullspace S := by
  rw [hasRestrictedNullspace_def] at h ⊢
  exact fun v hv hcone ↦ h v (by rw [map_smul, LinearMap.smul_apply, hv, smul_zero]) hcone

/-! ### Basis pursuit -/

/-- Basis pursuit: {lean}`b` satisfies $`Xb = y` and minimizes the $`\mathcal{l}^1` norm on the
affine set $`\{b' \mid Xb' = y\}`. Mathlib's {name}`IsMinOn` (for $`f`, $`s`, $`b`) does not ask for
$`b \in s`, so feasibility is a separate conjunct. -/
def IsBasisPursuitSolution (X : Matrix m ι ℝ) (y : EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ ι) : Prop :=
  toEuclideanLin X b = y ∧
    IsMinOn (fun b' : EuclideanSpace ℝ ι ↦ b'.restrictedL1Norm univ)
      {b' | toEuclideanLin X b' = y} b

/-- A basis pursuit solution is a feasible point minimizing the $`\mathcal{l}^1` norm on the
feasible set. -/
theorem isBasisPursuitSolution_def (X : Matrix m ι ℝ) (y : EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ ι) :
    X.IsBasisPursuitSolution y b ↔ toEuclideanLin X b = y ∧
      IsMinOn (fun b' : EuclideanSpace ℝ ι ↦ b'.restrictedL1Norm univ)
        {b' | toEuclideanLin X b' = y} b :=
  Iff.rfl

/-- {lean}`b` is a basis pursuit solution for {lean}`y` iff $`Xb = y` and $`\|b\|_1 \le \|b'\|_1`
whenever $`Xb' = y`. -/
theorem isBasisPursuitSolution_iff {X : Matrix m ι ℝ} {y : EuclideanSpace ℝ m}
    {b : EuclideanSpace ℝ ι} :
    X.IsBasisPursuitSolution y b ↔ toEuclideanLin X b = y ∧
      ∀ b' : EuclideanSpace ℝ ι, toEuclideanLin X b' = y →
        b.restrictedL1Norm univ ≤ b'.restrictedL1Norm univ :=
  and_congr_right' isMinOn_iff

/-- A basis pursuit solution has $`\mathcal{l}^1` norm at most that of every feasible point. -/
theorem IsBasisPursuitSolution.restrictedL1Norm_le {X : Matrix m ι ℝ} {y : EuclideanSpace ℝ m}
    {b b' : EuclideanSpace ℝ ι} (hb : X.IsBasisPursuitSolution y b)
    (hb' : toEuclideanLin X b' = y) : b.restrictedL1Norm univ ≤ b'.restrictedL1Norm univ :=
  (isBasisPursuitSolution_iff.1 hb).2 b' hb'

/-! ### Exact recovery -/

/-- Under the restricted nullspace property with respect to {lean}`S`, a vector {lean}`b` with the
same measurements as a vector {lean}`β` supported in {lean}`S` and with $`\|b\|_1 \le \|\beta\|_1`
equals {lean}`β`. -/
theorem HasRestrictedNullspace.eq_of_restrictedL1Norm_le {X : Matrix m ι ℝ} {S : Finset ι}
    (h : X.HasRestrictedNullspace S) {β b : EuclideanSpace ℝ ι} (hβ : ∀ j ∉ S, β j = 0)
    (hXb : toEuclideanLin X b = toEuclideanLin X β)
    (hb : b.restrictedL1Norm univ ≤ β.restrictedL1Norm univ) : b = β := by
  have hcone := restrictedL1Norm_univ_add_restrictedL1Norm_compl_le hβ (b - β)
  rw [add_sub_cancel] at hcone
  exact sub_eq_zero.1 (h (b - β) (by rw [map_sub, hXb, sub_self]) (by linarith))

/-- Under the restricted nullspace property with respect to {lean}`S`, every vector supported in
{lean}`S` is a basis pursuit solution for its own measurements. -/
theorem HasRestrictedNullspace.isBasisPursuitSolution {X : Matrix m ι ℝ} {S : Finset ι}
    (h : X.HasRestrictedNullspace S) {β : EuclideanSpace ℝ ι} (hβ : ∀ j ∉ S, β j = 0) :
    X.IsBasisPursuitSolution (toEuclideanLin X β) β := by
  refine isBasisPursuitSolution_iff.2 ⟨rfl, fun b hb ↦ ?_⟩
  by_contra hlt
  have hbβ := h.eq_of_restrictedL1Norm_le hβ hb (not_le.1 hlt).le
  rw [hbβ] at hlt
  exact hlt le_rfl

/-- Under the restricted nullspace property with respect to {lean}`S`, the only basis pursuit
solution for the measurements of a vector {lean}`β` supported in {lean}`S` is {lean}`β` itself. -/
theorem HasRestrictedNullspace.eq_of_isBasisPursuitSolution {X : Matrix m ι ℝ} {S : Finset ι}
    (h : X.HasRestrictedNullspace S) {β b : EuclideanSpace ℝ ι} (hβ : ∀ j ∉ S, β j = 0)
    (hb : X.IsBasisPursuitSolution (toEuclideanLin X β) b) : b = β :=
  h.eq_of_restrictedL1Norm_le hβ hb.1 (hb.restrictedL1Norm_le rfl)

/-- *Exact recovery by basis pursuit* (Wainwright, Thm 7.8): {lean}`X` has the restricted nullspace
property with respect to {lean}`S` iff, for every $`\beta` supported in {lean}`S`, $`\beta` is the
unique basis pursuit solution for its measurements $`y = X\beta`. -/
theorem hasRestrictedNullspace_iff_basisPursuit (X : Matrix m ι ℝ) (S : Finset ι) :
    X.HasRestrictedNullspace S ↔
      ∀ β : EuclideanSpace ℝ ι, (∀ j ∉ S, β j = 0) →
        ∀ b, X.IsBasisPursuitSolution (toEuclideanLin X β) b ↔ b = β := by
  refine ⟨fun h β hβ b ↦ ⟨h.eq_of_isBasisPursuitSolution hβ, ?_⟩, fun h δ hXδ hδ ↦ ?_⟩
  · rintro rfl
    exact h.isBasisPursuitSolution hβ
  -- Split `δ` as `β - b` with `β = δ_S` supported in `S` and `b = -δ_{Sᶜ}`.
  set β : EuclideanSpace ℝ ι := WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp δ))
  set b : EuclideanSpace ℝ ι :=
    -WithLp.toLp 2 (((Sᶜ : Finset ι) : Set ι).indicator (WithLp.ofLp δ))
  have hβ : ∀ j ∉ S, β j = 0 := fun j hj ↦ by simp [β, hj]
  have hδβb : δ = β - b := by
    ext j
    simp only [β, b, sub_neg_eq_add, PiLp.add_apply, coe_compl]
    exact (congrFun (Set.indicator_self_add_compl (S : Set ι) (WithLp.ofLp δ)) j).symm
  have hXb : toEuclideanLin X b = toEuclideanLin X β := by
    refine (sub_eq_zero.1 ?_).symm
    rw [← map_sub, ← hδβb, hXδ]
  have hβsol : X.IsBasisPursuitSolution (toEuclideanLin X β) β := (h β hβ β).2 rfl
  have hbsol : X.IsBasisPursuitSolution (toEuclideanLin X β) b := by
    refine isBasisPursuitSolution_iff.2
      ⟨hXb, fun b' hb' ↦ le_trans ?_ (hβsol.restrictedL1Norm_le hb')⟩
    rw [restrictedL1Norm_neg, restrictedL1Norm_toLp_indicator, restrictedL1Norm_toLp_indicator,
      univ_inter, univ_inter]
    exact hδ
  rw [hδβb, (h β hβ b).1 hbsol, sub_self]

end Matrix
