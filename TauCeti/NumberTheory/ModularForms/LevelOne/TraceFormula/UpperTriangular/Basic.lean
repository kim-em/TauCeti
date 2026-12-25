/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper-triangular representatives of $`\Gamma \backslash \mathcal{M}_n`

For a nonzero integer $`n`, every orbit of $`\operatorname{SL}(2, \mathbb{Z})` on the projective
determinant-$`n` matrix module $`\mathcal{M}_n` contains exactly one class of an upper-triangular
matrix $`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` with $`ad = n`, $`0 < a` and
$`0 \le b < |d|`. Popa and Zagier write $`\mathcal{M}_n^{\infty}` for this set of representatives
and $`T_n^{\infty}` for its formal sum. The matrices themselves are Mathlib's
{forward_lean}`FixedDetMatrices.reps n`, which
{module}`TauCeti.LinearAlgebra.Matrix.FixedDetMatrices` shows to be a transversal of the
$`\operatorname{SL}(2, \mathbb{Z})`-orbits of determinant-$`n` matrices and counts
({name}`FixedDetMatrices.ncard_reps`). This file takes their projective classes, proves that they
form a transversal of the orbits of $`\mathcal{M}_n`, and deduces
$`|\Gamma \backslash \mathcal{M}_n| = \sigma_1(|n|)`.

Popa and Zagier take $`\Gamma = \operatorname{PSL}(2, \mathbb{Z})`. Since $`-1` acts trivially on
$`\mathcal{M}_n`, the $`\operatorname{PSL}(2, \mathbb{Z})`-orbits are the
$`\operatorname{SL}(2, \mathbb{Z})`-orbits, and this file works with the latter throughout:
$`\Gamma \backslash \mathcal{M}_n` denotes the quotient {name}`MulAction.orbitRel.Quotient` of
$`\mathcal{M}_n` by the action of $`\operatorname{SL}(2, \mathbb{Z})`.

## Main definitions

* {forward_lean}`TauCeti.TraceFormulaMatrixModule.upperTriangularReps n`: the set
  $`\mathcal{M}_n^{\infty}` of projective classes of the matrices in
  {forward_lean}`FixedDetMatrices.reps n`.
* {forward}`TauCeti.TraceFormulaMatrixModule.upperTriangularRepsEquiv`: for $`n \ne 0`,
  $`\mathcal{M}_n^{\infty}` is in bijection with the orbit space $`\Gamma \backslash \mathcal{M}_n`.

## Main results

* {forward}`TauCeti.TraceFormulaMatrixModule.exists_smul_mem_upperTriangularReps`: for $`n \ne 0`,
  every $`\operatorname{SL}(2, \mathbb{Z})`-orbit of $`\mathcal{M}_n` meets
  $`\mathcal{M}_n^{\infty}`.
* {forward}`TauCeti.TraceFormulaMatrixModule.exists_T_zpow_smul_mk_mem_upperTriangularReps`: for
  $`n \ne 0`, the class of an upper-triangular matrix can be moved into $`\mathcal{M}_n^{\infty}` by
  a power of $`T`.
* {forward}`TauCeti.TraceFormulaMatrixModule.smul_eq_self_of_mem_upperTriangularReps`: an element of
  $`\operatorname{SL}(2, \mathbb{Z})` that moves one element of $`\mathcal{M}_n^{\infty}` into
  $`\mathcal{M}_n^{\infty}` fixes it.
* {forward}`TauCeti.TraceFormulaMatrixModule.ncard_upperTriangularReps`:
  $`|\mathcal{M}_n^{\infty}| = \sigma_1(|n|)`.
* {forward}`TauCeti.TraceFormulaMatrixModule.card_orbitRel_quotient`:
  $`|\Gamma \backslash \mathcal{M}_n| = \sigma_1(|n|)`, for every integer $`n` (both sides vanish
  for $`n = 0`, where the orbit space is infinite).

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler--Selberg trace formula_,
  J. Reine Angew. Math. 762 (2020), 105--122, arXiv:1711.00327, Section 2.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti

/-! ### The representative set $`\mathcal{M}_n^{\infty}` -/

namespace TraceFormulaMatrixModule

variable {n : ℤ}

/-- Popa--Zagier's set $`\mathcal{M}_n^{\infty}` of upper-triangular representatives of
$`\Gamma \backslash \mathcal{M}_n`: the projective classes of the matrices
$`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` with $`ad = n`, $`0 < a` and $`0 \le b < |d|`. -/
def upperTriangularReps (n : ℤ) : Set (TraceFormulaMatrixModule n) :=
  mk '' FixedDetMatrices.reps n

/-- The elements of $`\mathcal{M}_n^{\infty}` are exactly the classes of the matrices in
{lean}`FixedDetMatrices.reps n`. -/
theorem mem_upperTriangularReps {x : TraceFormulaMatrixModule n} :
    x ∈ upperTriangularReps n ↔ ∃ A ∈ FixedDetMatrices.reps n, mk A = x :=
  Iff.rfl

/-- The class of {lean}`A` lies in $`\mathcal{M}_n^{\infty}` exactly when {lean}`A` or $`-A` is an
upper-triangular representative. -/
@[simp]
theorem mk_mem_upperTriangularReps {A : TraceFormulaMatrix n} :
    mk A ∈ upperTriangularReps n ↔ A ∈ FixedDetMatrices.reps n ∨ -A ∈ FixedDetMatrices.reps n := by
  simp [mem_upperTriangularReps, and_or_left, exists_or]

/-- $`\mathcal{M}_0^{\infty}` is empty: there are no upper-triangular representatives of determinant
$`0`. -/
@[simp]
theorem upperTriangularReps_zero : upperTriangularReps 0 = ∅ := by
  simp [upperTriangularReps]

/-- Distinct upper-triangular representatives have distinct projective classes. -/
theorem mk_injOn_reps : Set.InjOn (mk (n := n)) (FixedDetMatrices.reps n) := by
  intro A hA B hB h
  -- the sign is fixed by the positivity of the upper-left entry
  refine (mk_eq_iff.mp h).resolve_right fun hAB ↦ hB.2.1.not_gt ?_
  simpa [hAB] using hA.2.1

/-- $`\mathcal{M}_n^{\infty}` is finite. -/
instance (n : ℤ) : Finite (upperTriangularReps n) :=
  Finite.Set.finite_image _ _

/-- $`\mathcal{M}_n^{\infty}` has $`\sigma_1(|n|)` elements, as many as
{lean}`FixedDetMatrices.reps n`. -/
@[simp]
theorem ncard_upperTriangularReps (n : ℤ) :
    (upperTriangularReps n).ncard = ArithmeticFunction.sigma 1 n.natAbs :=
  mk_injOn_reps.ncard_image.trans (FixedDetMatrices.ncard_reps n)

/-- *Existence of upper-triangular representatives*: for $`n \ne 0`, every element of
$`\mathcal{M}_n` can be moved into $`\mathcal{M}_n^{\infty}` by $`\operatorname{SL}(2, \mathbb{Z})`.
-/
theorem exists_smul_mem_upperTriangularReps (hn : n ≠ 0) (x : TraceFormulaMatrixModule n) :
    ∃ g : SL(2, ℤ), g • x ∈ upperTriangularReps n := by
  induction x using TraceFormulaMatrixModule.induction with | h A => ?_
  exact (FixedDetMatrices.exists_smul_mem_reps hn A).imp fun g hg ↦ ⟨g • A, hg, (smul_mk g A).symm⟩

open ModularGroup in
/-- For $`n \ne 0`, the class of an upper-triangular matrix of determinant {lean}`n` can be moved
into $`\mathcal{M}_n^{\infty}` by a power of {name}`T`. -/
theorem exists_T_zpow_smul_mk_mem_upperTriangularReps (hn : n ≠ 0) {A : TraceFormulaMatrix n}
    (hA : A.val 1 0 = 0) : ∃ m : ℤ, T ^ m • mk A ∈ upperTriangularReps n := by
  -- `FixedDetMatrices.reduce A` is `T ^ m • A` or `T ^ m • S • S • A`, and `S * S = -1`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, T ^ m • mk A = mk (FixedDetMatrices.reduce A) := by
    by_cases ha : 0 < A.val 0 0
    · exact ⟨_, by rw [FixedDetMatrices.reduce_of_pos hA ha, smul_mk]⟩
    · exact ⟨_, by rw [FixedDetMatrices.reduce_of_not_pos hA ha, ← smul_mk, ← smul_mk,
        ← smul_mk, ← mul_smul S S, S_mul_S_eq, neg_one_smul]⟩
  exact ⟨m, _, FixedDetMatrices.reduce_mem_reps hn A, hm.symm⟩

/-- *Uniqueness of upper-triangular representatives*: if $`g : \operatorname{SL}(2, \mathbb{Z})`
moves an element of $`\mathcal{M}_n^{\infty}` into $`\mathcal{M}_n^{\infty}`, then it fixes that
element. -/
theorem smul_eq_self_of_mem_upperTriangularReps {x : TraceFormulaMatrixModule n} {g : SL(2, ℤ)}
    (hx : x ∈ upperTriangularReps n) (hgx : g • x ∈ upperTriangularReps n) : g • x = x := by
  obtain ⟨A, hA, rfl⟩ := hx
  obtain ⟨B, hB, hBA⟩ := hgx
  -- `B = ±(g • A)`, and a sign is absorbed into the group element: `-(g • A) = (-g) • A`
  obtain ⟨g', hg'⟩ : ∃ g' : SL(2, ℤ), g' • A = B := (mk_eq_iff.mp (hBA.trans (smul_mk g A))).elim
    (⟨g, ·.symm⟩) fun h ↦ ⟨-g, Subtype.ext <| by simp [h, FixedDetMatrices.smul_coe]⟩
  rw [← hBA, FixedDetMatrices.eq_of_smul_eq_of_mem_reps hA hB hg']

/-- For $`n \ne 0`, $`\mathcal{M}_n^{\infty}` is a transversal of the
$`\operatorname{SL}(2, \mathbb{Z})`-orbits of $`\mathcal{M}_n` (Popa--Zagier, Section 2): sending a
representative to its orbit is a bijection onto $`\Gamma \backslash \mathcal{M}_n`. -/
noncomputable def upperTriangularRepsEquiv (hn : n ≠ 0) :
    upperTriangularReps n ≃ MulAction.orbitRel.Quotient SL(2, ℤ) (TraceFormulaMatrixModule n) :=
  MulAction.transversalEquivOrbitRelQuotient (exists_smul_mem_upperTriangularReps hn)
    fun _ hx _ ↦ smul_eq_self_of_mem_upperTriangularReps hx

/-- The transversal bijection sends a representative to its orbit. -/
@[simp]
theorem upperTriangularRepsEquiv_apply (hn : n ≠ 0) (x : upperTriangularReps n) :
    upperTriangularRepsEquiv hn x = Quotient.mk'' (x : TraceFormulaMatrixModule n) :=
  MulAction.transversalEquivOrbitRelQuotient_apply _ _ x

/-- The inverse of the transversal bijection picks the representative in the given orbit. -/
theorem upperTriangularRepsEquiv_symm_mk_mem_orbit (hn : n ≠ 0) (x : TraceFormulaMatrixModule n) :
    ((upperTriangularRepsEquiv hn).symm (Quotient.mk'' x) : TraceFormulaMatrixModule n) ∈
      MulAction.orbit SL(2, ℤ) x :=
  MulAction.transversalEquivOrbitRelQuotient_symm_mk_mem_orbit _ _ x

/-- The inverse of the transversal bijection sends the orbit of a representative back to it. -/
@[simp]
theorem upperTriangularRepsEquiv_symm_mk (hn : n ≠ 0) (x : upperTriangularReps n) :
    (upperTriangularRepsEquiv hn).symm (Quotient.mk'' (x : TraceFormulaMatrixModule n)) = x :=
  MulAction.transversalEquivOrbitRelQuotient_symm_mk _ _ x

/-- For $`n \ne 0`, the orbit space $`\Gamma \backslash \mathcal{M}_n` is finite. -/
theorem finite_orbitRel_quotient (hn : n ≠ 0) :
    Finite (MulAction.orbitRel.Quotient SL(2, ℤ) (TraceFormulaMatrixModule n)) :=
  .of_equiv _ (upperTriangularRepsEquiv hn)

/-- For $`n = 0`, the orbit space $`\Gamma \backslash \mathcal{M}_0` is infinite: the classes of
$`\begin{pmatrix} 1 & k \\ 0 & 0 \end{pmatrix}`, for $`k : \mathbb{N}`, lie in different orbits. -/
theorem infinite_orbitRel_quotient_zero :
    Infinite (MulAction.orbitRel.Quotient SL(2, ℤ) (TraceFormulaMatrixModule 0)) := by
  let B : ℕ → TraceFormulaMatrix 0 := fun k ↦ ⟨!![1, (k : ℤ); 0, 0], by simp⟩
  refine Infinite.of_injective (fun k : ℕ ↦ Quotient.mk'' (mk (B k))) fun k j hkj ↦ ?_
  obtain ⟨g, hg⟩ := Quotient.exact' hkj
  simp only at hg
  rw [smul_mk, mk_eq_iff] at hg
  have key (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
      (h0 : (g • B j).val 0 0 = ε * (B k).val 0 0) (h1 : (g • B j).val 0 1 = ε * (B k).val 0 1) :
      k = j := by
    rw [FixedDetMatrices.smul_coe_apply] at h0 h1
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, mul_one,
      cons_val_one, mul_zero, add_zero, B] at h0 h1
    rw [h0] at h1
    have := mul_left_cancel₀ (by rcases hε with rfl | rfl <;> norm_num) h1
    omega
  rcases hg with h | h
  · exact key 1 (Or.inl rfl) (by simp [h]) (by simp [h])
  · exact key (-1) (Or.inr rfl) (by simp [h]) (by simp [h])

/-- *The number of orbits* (Popa--Zagier, Section 2): $`\Gamma \backslash \mathcal{M}_n` has
$`\sigma_1(|n|)` elements. For $`n = 0` both sides are $`0`, the orbit space being infinite. -/
@[simp]
theorem card_orbitRel_quotient :
    Nat.card (MulAction.orbitRel.Quotient SL(2, ℤ) (TraceFormulaMatrixModule n)) =
      ArithmeticFunction.sigma 1 n.natAbs := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := infinite_orbitRel_quotient_zero
    simp
  rw [← Nat.card_congr (upperTriangularRepsEquiv hn), Nat.card_coe_set_eq,
    ncard_upperTriangularReps]

end TraceFormulaMatrixModule

end TauCeti
