/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.RankTwo
public import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import scripts.DocRoles

set_option doc.verso true

/-!
# The Coxeter matrix of a base

A base of a finite crystallographic root pairing has a Cartan matrix, and the Cartan matrix
determines a Coxeter matrix: the entry attached to a pair of distinct simple roots is read off their
Cartan product $`\langle \alpha_i, \alpha_j^\vee \rangle \langle \alpha_j, \alpha_i^\vee \rangle` by
$`0 \mapsto 2`, $`1 \mapsto 3`, $`2 \mapsto 4`, $`3 \mapsto 6`. This file proves that the Cartan
product of two distinct simple roots really does lie in {lean}`({0, 1, 2, 3} : Set ℤ)`, and packages
the resulting assignment as a genuine {name}`CoxeterMatrix` indexed by the simple roots.

The numerical content is the exclusion of the value $`4`. Mathlib bounds the Coxeter weight of a
finite crystallographic pairing by $`4` and pins it to {lean}`({0, 1, 2, 3, 4} : Set ℤ)`
({name}`RootPairing.coxeterWeightIn_mem_set_of_isCrystallographic`), and the value $`4` is attained
exactly by linearly dependent pairs of roots
({name}`RootPairing.linearIndependent_iff_coxeterWeightIn_ne_four`); distinct simple roots are
independent, so $`4` is unavailable to them.

The translation {forward}`TauCeti.coxeterOrder` is defined on all of $`\mathbb{Z}` and takes the
Cartan product $`4` to $`1`, which is the mathematically correct value rather than a junk one:
product $`4` means the two roots are proportional, so the two reflections coincide and their product
is the identity. That choice makes every entry of the Coxeter matrix of a base, the diagonal
included, the Coxeter order of the Cartan product, since a simple root has Cartan product $`4` with
itself. Products outside {lean}`({0, 1, 2, 3, 4} : Set ℤ)` do not occur here and are sent to $`0`,
Mathlib's encoding of an infinite Coxeter order.

The final section checks the smallest of the intended braid relations, the one available before the
Coxeter presentation of the Weyl group is built: an entry is $`2` exactly for orthogonal simple
roots, and there the two simple reflections commute
({name}`RootPairing.weylGroup.commute_ofIdx_of_isOrthogonal`) and their product has order exactly
$`2`, as the entry asserts.

## Main definitions

* {forward}`TauCeti.coxeterOrder` translates a Cartan product into the order of the product of the
  two reflections.
* {forward}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix` performs that translation on an
  arbitrary integer matrix, sending the Cartan products $`c \ge 4` of distinct nodes to an infinite
  order; this is the Coxeter matrix of the Weyl group of a Kac–Moody realization.
* {forward}`TauCeti.coxeterMatrixOfBase` is the Coxeter matrix of a base, indexed by its simple
  roots.

## Main results

* {forward}`TauCeti.cartanMatrix_mul_cartanMatrix_mem_of_ne`: the Cartan product of two distinct
  simple roots lies in {lean}`({0, 1, 2, 3} : Set ℤ)`, so {forward}`TauCeti.coxeterOrder` reads a
  genuine Coxeter order off it.
* {forward}`TauCeti.coxeterMatrixOfBase_eq_two_iff`: an entry is $`2` exactly for orthogonal simple
  roots. In particular the diagonal entries are not $`2`, since no root is orthogonal to itself.
* {forward}`TauCeti.isSimplyLaced_iff_forall_coxeterMatrixOfBase_le_three`: the Cartan matrix is
  simply laced exactly when all entries are at most $`3`.
* {forward}`TauCeti.coxeterMatrixOfBase_eq_three_of_hasCartanType_A_two` and its $`B_2` and $`G_2`
  companions evaluate the Coxeter entries of the three rank-two Cartan types.
* {forward}`RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_two_of_coxeterMatrixOfBase_eq_two`:
  where the matrix entry is $`2`, the product of the two simple reflections does have order $`2`.

## References

The classification of rank-two crystallographic configurations behind this file is Bourbaki,
_Lie Groups and Lie Algebras_, Chapters 4--6, Ch. VI, §1.3. The Coxeter matrix of a generalized
Cartan matrix, with its infinite entries for Cartan products at least $`4`, follows V. G. Kac,
_Infinite-dimensional Lie algebras_, third edition, Proposition 3.13.
-/

public section

open scoped Matrix

namespace TauCeti

open Set

universe u v w x

/-! ## Reading a Coxeter order off a Cartan product -/

/-- The order of the product of the reflections in two roots of Cartan product {lean}`c`.

For a finite crystallographic pairing the only products that occur are $`0`, $`1`, $`2`, $`3` and
$`4`. The first four are the rank-two configurations $`A_1 \times A_1`, $`A_2`, $`B_2` and $`G_2`,
whose products of reflections are rotations of order $`2`, $`3`, $`4` and $`6`. Product $`4` means
the two roots are proportional, so the two reflections agree and their product is the identity, of
order $`1`; this is in particular the value taken by a root against itself. Every other integer is
sent to $`0`, Mathlib's encoding of an infinite order. -/
def coxeterOrder (c : ℤ) : ℕ :=
  if c = 0 then 2 else if c = 1 then 3 else if c = 2 then 4 else if c = 3 then 6 else
    if c = 4 then 1 else 0

@[simp] lemma coxeterOrder_zero : coxeterOrder 0 = 2 := by norm_num [coxeterOrder]

@[simp] lemma coxeterOrder_one : coxeterOrder 1 = 3 := by norm_num [coxeterOrder]

@[simp] lemma coxeterOrder_two : coxeterOrder 2 = 4 := by norm_num [coxeterOrder]

@[simp] lemma coxeterOrder_three : coxeterOrder 3 = 6 := by norm_num [coxeterOrder]

@[simp] lemma coxeterOrder_four : coxeterOrder 4 = 1 := by norm_num [coxeterOrder]

/-- Outside {lean}`({0, 1, 2, 3, 4} : Set ℤ)` the translation falls back to $`0`, Mathlib's encoding
of an infinite order. No such Cartan product occurs for a finite crystallographic pairing; this
lemma pins the value down at the remaining integers, so the five equation lemmas above determine
{name}`coxeterOrder` everywhere. -/
lemma coxeterOrder_eq_zero_iff {c : ℤ} : coxeterOrder c = 0 ↔ c ∉ ({0, 1, 2, 3, 4} : Set ℤ) := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or, coxeterOrder]
  split_ifs with h₀ h₁ h₂ h₃ h₄ <;> simp_all

/-- On the products that occur for a pair of independent roots, {name}`coxeterOrder` takes the four
dihedral values. -/
lemma coxeterOrder_mem {c : ℤ} (hc : c ∈ ({0, 1, 2, 3} : Set ℤ)) :
    coxeterOrder c ∈ ({2, 3, 4, 6} : Set ℕ) := by
  simp only [mem_insert_iff, mem_singleton_iff] at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl <;> simp

/-- The dihedral values are all at least $`2`; in particular none of them is $`1`, which is what a
{name}`CoxeterMatrix` demands off the diagonal. -/
lemma two_le_coxeterOrder {c : ℤ} (hc : c ∈ ({0, 1, 2, 3} : Set ℤ)) : 2 ≤ coxeterOrder c := by
  have := coxeterOrder_mem hc
  simp only [mem_insert_iff, mem_singleton_iff] at this
  omega

/-- The Coxeter order is at most $`6`: the dihedral values are at most $`6`, and the fallback value
$`0` for an integer outside {lean}`({0, 1, 2, 3, 4} : Set ℤ)` is too. -/
lemma coxeterOrder_le_six (c : ℤ) : coxeterOrder c ≤ 6 := by
  unfold coxeterOrder
  split_ifs <;> omega

/-- The products with at most one edge, namely $`0` (no edge) and $`1` (a single edge), are exactly
those of Coxeter order at most $`3`. -/
lemma coxeterOrder_le_three_iff {c : ℤ} (hc : c ∈ ({0, 1, 2, 3} : Set ℤ)) :
    coxeterOrder c ≤ 3 ↔ c = 0 ∨ c = 1 := by
  simp only [mem_insert_iff, mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp

/-- The products $`0`, $`1`, $`2`, $`3` that occur for a pair of independent roots are exactly the
integers in $`[0, 4)`. -/
lemma mem_zero_one_two_three_iff {c : ℤ} : c ∈ ({0, 1, 2, 3} : Set ℤ) ↔ 0 ≤ c ∧ c < 4 := by
  simp only [mem_insert_iff, mem_singleton_iff]
  omega

/-- The product $`0` is the only one of Coxeter order $`2`. -/
lemma coxeterOrder_eq_two_iff {c : ℤ} : coxeterOrder c = 2 ↔ c = 0 := by
  unfold coxeterOrder
  split_ifs <;> simp_all

/-! ## The Coxeter matrix of a generalized Cartan matrix -/

section OfCartanMatrix

/-- *The Coxeter matrix of a generalized Cartan matrix.* Off the diagonal, the entry at a pair of
nodes is read off their Cartan product $`c = A(i, j) \cdot A(j, i)`: it is
{forward_lean}`TauCeti.coxeterOrder c`, that is $`2`, $`3`, $`4`, $`6` for $`c = 0`, $`1`, $`2`,
$`3`, when $`c < 4`, and $`0`, Mathlib's encoding of an infinite order, when $`c \ge 4`. The
diagonal entries are $`1`.

For a generalized Cartan matrix the Cartan product of two distinct nodes is a nonnegative integer,
and the product of the two simple reflections of a realization over a field of characteristic zero
has infinite order exactly when it is at least $`4`, as in affine type $`A_1^{(1)}`, where it is
$`4`. This is why the value $`4`, which {name}`TauCeti.coxeterOrder` sends to $`1` for two
proportional roots of a finite root pairing, is sent to $`0` here. The construction needs no
hypothesis on the matrix. In finite type, where the diagonal entries are $`2` and the Cartan
products of distinct nodes lie in {lean}`({0, 1, 2, 3} : Set ℤ)`, every entry is
{name}`TauCeti.coxeterOrder` of the Cartan product
({forward}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix_apply_eq_coxeterOrder`); this is the
Coxeter matrix {forward}`TauCeti.coxeterMatrixOfBase` of a base and
{name (scope := "TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType")}`TauCeti.DynkinType.coxeterMatrix`
of a Dynkin type.

The body is not exposed: {forward}`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix_apply_of_ne` is
the entry API off the diagonal, and {name}`CoxeterMatrix.diagonal` gives the diagonal. -/
def coxeterMatrixOfGeneralizedCartanMatrix {B : Type*} [DecidableEq B] (A : Matrix B B ℤ) :
    CoxeterMatrix B where
  M := .of fun i j ↦
    if i = j then 1 else if A i j * A j i < 4 then coxeterOrder (A i j * A j i) else 0
  isSymm := by
    ext i j
    simp [Matrix.transpose_apply, eq_comm, mul_comm]
  diagonal i := by simp
  off_diagonal i j hij := by
    simp only [Matrix.of_apply, hij, ite_false]
    split_ifs
    · unfold coxeterOrder
      split_ifs <;> omega
    · omega

variable {B : Type*} [DecidableEq B] (A : Matrix B B ℤ)

/-- The entry of the Coxeter matrix of a generalized Cartan matrix at two distinct nodes:
{name}`TauCeti.coxeterOrder` of their Cartan product when it is less than $`4`, and $`0` otherwise.
-/
lemma coxeterMatrixOfGeneralizedCartanMatrix_apply_of_ne {i j : B} (hij : i ≠ j) :
    coxeterMatrixOfGeneralizedCartanMatrix A i j =
      if A i j * A j i < 4 then coxeterOrder (A i j * A j i) else 0 := by
  simp [coxeterMatrixOfGeneralizedCartanMatrix, hij]

/-- Two distinct nodes of Cartan product less than $`4` carry the entry {name}`TauCeti.coxeterOrder`
of that product. -/
@[simp]
lemma coxeterMatrixOfGeneralizedCartanMatrix_apply_of_lt_four {i j : B} (hij : i ≠ j)
    (h : A i j * A j i < 4) :
    coxeterMatrixOfGeneralizedCartanMatrix A i j = coxeterOrder (A i j * A j i) := by
  rw [coxeterMatrixOfGeneralizedCartanMatrix_apply_of_ne A hij, ite_eq_left h]

/-- Two distinct nodes of Cartan product at least $`4` carry the entry $`0`, an infinite order. -/
@[simp]
lemma coxeterMatrixOfGeneralizedCartanMatrix_apply_of_four_le {i j : B} (hij : i ≠ j)
    (h : 4 ≤ A i j * A j i) : coxeterMatrixOfGeneralizedCartanMatrix A i j = 0 := by
  rw [coxeterMatrixOfGeneralizedCartanMatrix_apply_of_ne A hij, ite_eq_right (not_lt.mpr h)]

/-- *In finite type every entry is the Coxeter order of the Cartan product*: when the diagonal entry
at {lean}`i` is $`2` and, if $`i \ne j`, the Cartan product of {lean}`i` and {lean}`j` is less than
$`4`, the entry at {lean}`i` and {lean}`j` is {name}`TauCeti.coxeterOrder` of their Cartan product.
On the diagonal that is {lean}`TauCeti.coxeterOrder 4 = 1`. -/
lemma coxeterMatrixOfGeneralizedCartanMatrix_apply_eq_coxeterOrder (i j : B) (hdiag : A i i = 2)
    (hlt : i ≠ j → A i j * A j i < 4) :
    coxeterMatrixOfGeneralizedCartanMatrix A i j = coxeterOrder (A i j * A j i) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag]
  · exact coxeterMatrixOfGeneralizedCartanMatrix_apply_of_lt_four A hij (hlt hij)

/-- *Two nodes carry the Coxeter entry $`2` exactly when the Cartan entry between them vanishes*,
provided the diagonal entry at {lean}`i` is nonzero and {lean}`A i j` vanishes whenever
{lean}`A j i` does: the product of the two entries then vanishes exactly when the first of them
does. On the diagonal both sides fail. -/
lemma coxeterMatrixOfGeneralizedCartanMatrix_apply_eq_two_iff {i j : B} (hdiag : A i i ≠ 0)
    (hsymm : A j i = 0 → A i j = 0) :
    coxeterMatrixOfGeneralizedCartanMatrix A i j = 2 ↔ A i j = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag]
  rw [coxeterMatrixOfGeneralizedCartanMatrix_apply_of_ne A hij]
  split_ifs with h4
  · rw [coxeterOrder_eq_two_iff, mul_eq_zero]
    exact or_iff_left_iff_imp.mpr hsymm
  · refine ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd ?_ h4⟩
    simp [h]

end OfCartanMatrix

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-! ## The Cartan product of two simple roots -/

section CartanProduct

variable [P.IsCrystallographic] (b : P.Base)

/-- The Cartan product of a pair of simple roots is their Coxeter weight. -/
lemma cartanMatrix_mul_cartanMatrix_eq_coxeterWeightIn (i j : b.support) :
    b.cartanMatrix i j * b.cartanMatrix j i = P.coxeterWeightIn ℤ i j := rfl

variable [CharZero R] [IsDomain R]

/-- The Cartan product of two simple roots vanishes exactly when the first Cartan entry does: both
entries vanish together, since the zero pattern of a Cartan matrix is symmetric. -/
lemma cartanMatrix_mul_cartanMatrix_eq_zero_iff (i j : b.support) :
    b.cartanMatrix i j * b.cartanMatrix j i = 0 ↔ b.cartanMatrix i j = 0 := by
  rw [mul_eq_zero]
  exact or_iff_left_iff_imp.mpr fun h ↦ b.cartanMatrix_apply_eq_zero_iff_symm.mpr h

/-- The Cartan product of two simple roots vanishes exactly when they are orthogonal. -/
lemma cartanMatrix_mul_cartanMatrix_eq_zero_iff_isOrthogonal (i j : b.support) :
    b.cartanMatrix i j * b.cartanMatrix j i = 0 ↔ P.IsOrthogonal (i : ι) (j : ι) := by
  rw [cartanMatrix_mul_cartanMatrix_eq_zero_iff]
  refine ⟨fun h ↦ ⟨b.cartanMatrix_apply_eq_zero_iff_pairing.mp h,
    b.cartanMatrix_apply_eq_zero_iff_pairing.mp (b.cartanMatrix_apply_eq_zero_iff_symm.mp h)⟩,
    fun h ↦ b.cartanMatrix_apply_eq_zero_iff_pairing.mpr h.1⟩

variable [Finite ι]

/-- *The Cartan product of two distinct simple roots lies in {lean}`({0, 1, 2, 3} : Set ℤ)`*, so
{name}`coxeterOrder` reads a genuine Coxeter order off it.

Mathlib confines the Coxeter weight of a finite crystallographic pairing to
{lean}`({0, 1, 2, 3, 4} : Set ℤ)`, and the value $`4` is attained only by linearly dependent pairs
of roots. Distinct simple roots are linearly independent, which removes it. -/
theorem cartanMatrix_mul_cartanMatrix_mem_of_ne {i j : b.support} (hij : i ≠ j) :
    b.cartanMatrix i j * b.cartanMatrix j i ∈ ({0, 1, 2, 3} : Set ℤ) := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hne : P.coxeterWeightIn ℤ (i : ι) (j : ι) ≠ 4 :=
    (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp (b.linearIndependent_pair_of_ne hij)
  have hmem := P.coxeterWeightIn_mem_set_of_isCrystallographic (i : ι) (j : ι)
  rw [cartanMatrix_mul_cartanMatrix_eq_coxeterWeightIn]
  simp only [mem_insert_iff, mem_singleton_iff] at hmem ⊢
  tauto

/-- The Cartan product of two distinct simple roots is $`1` exactly when both Cartan entries are
$`-1`, that is, exactly when the two simple roots are joined by a single edge. Off the diagonal the
entries are nonpositive, so the alternative factorisation $`1 \cdot 1` cannot occur. -/
lemma cartanMatrix_mul_cartanMatrix_eq_one_iff {i j : b.support} (hij : i ≠ j) :
    b.cartanMatrix i j * b.cartanMatrix j i = 1 ↔
      b.cartanMatrix i j = -1 ∧ b.cartanMatrix j i = -1 := by
  have hi := b.cartanMatrix_le_zero_of_ne i j hij
  rw [Int.mul_eq_one_iff_eq_one_or_neg_one]
  refine ⟨fun h ↦ ?_, Or.inr⟩
  rcases h with ⟨h, -⟩ | h
  · omega
  · exact h

end CartanProduct

/-! ## The Coxeter matrix of a base -/

section CoxeterMatrixOfBase

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] (b : P.Base)

/-- *The Coxeter matrix of a base.* Its entry at a pair of distinct simple roots records the order
of the product of the two corresponding simple reflections, read off their Cartan product by
$`0 \mapsto 2`, $`1 \mapsto 3`, $`2 \mapsto 4`, $`3 \mapsto 6`; its diagonal entries are $`1`
because a simple root has Cartan product $`4` with itself.

That the entries really are those orders is the classical rank-two computation, and follows in
general from the Coxeter presentation of the Weyl group, which is not built here; the entry $`2` is
checked directly in
{forward}`RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_two_of_coxeterMatrixOfBase_eq_two`.

The body is not exposed: {forward}`TauCeti.coxeterMatrixOfBase_apply` is the entry API. -/
noncomputable def coxeterMatrixOfBase : CoxeterMatrix b.support :=
  open Classical in coxeterMatrixOfGeneralizedCartanMatrix b.cartanMatrix

/-- The entry of the Coxeter matrix of a base at a pair of simple roots is {name}`coxeterOrder`
applied to the product of the two Cartan entries. -/
@[simp]
lemma coxeterMatrixOfBase_apply (i j : b.support) :
    coxeterMatrixOfBase P b i j = coxeterOrder (b.cartanMatrix i j * b.cartanMatrix j i) := by
  classical
  exact coxeterMatrixOfGeneralizedCartanMatrix_apply_eq_coxeterOrder _ i j
    (b.cartanMatrix_apply_same i) fun hij ↦
      (mem_zero_one_two_three_iff.mp (cartanMatrix_mul_cartanMatrix_mem_of_ne P b hij)).2

/-- Off the diagonal the Coxeter matrix of a base takes only the four dihedral values. -/
lemma coxeterMatrixOfBase_mem_of_ne {i j : b.support} (hij : i ≠ j) :
    coxeterMatrixOfBase P b i j ∈ ({2, 3, 4, 6} : Set ℕ) := by
  rw [coxeterMatrixOfBase_apply]
  exact coxeterOrder_mem (cartanMatrix_mul_cartanMatrix_mem_of_ne P b hij)

/-- No entry of the Coxeter matrix of a base is infinite: no pair of simple roots of a finite
crystallographic root pairing generates an infinite dihedral group. -/
lemma coxeterMatrixOfBase_ne_zero (i j : b.support) : coxeterMatrixOfBase P b i j ≠ 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have := coxeterMatrixOfBase_mem_of_ne P b hij
    simp only [mem_insert_iff, mem_singleton_iff] at this
    omega

/-- Every entry of the Coxeter matrix of a base is at most $`6`, the order attained by the $`G_2`
configuration. -/
lemma coxeterMatrixOfBase_le_six (i j : b.support) : coxeterMatrixOfBase P b i j ≤ 6 :=
  (coxeterMatrixOfBase_apply P b i j).trans_le (coxeterOrder_le_six _)

/-- *Two simple roots carry the Coxeter entry $`2` exactly when they are orthogonal.* On the
diagonal both sides fail: the entry there is $`1`, and no root is orthogonal to itself. -/
theorem coxeterMatrixOfBase_eq_two_iff (i j : b.support) :
    coxeterMatrixOfBase P b i j = 2 ↔ P.IsOrthogonal (i : ι) (j : ι) := by
  rw [coxeterMatrixOfBase_apply, coxeterOrder_eq_two_iff,
    cartanMatrix_mul_cartanMatrix_eq_zero_iff_isOrthogonal]

/-- *The Cartan matrix of a base is simply laced exactly when the Coxeter matrix of that base has
all entries at most $`3`*, that is, exactly when no two simple roots are joined by a multiple
edge. -/
theorem isSimplyLaced_iff_forall_coxeterMatrixOfBase_le_three :
    b.cartanMatrix.IsSimplyLaced ↔ ∀ i j, coxeterMatrixOfBase P b i j ≤ 3 := by
  constructor
  · intro h i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [coxeterMatrixOfBase_apply,
        coxeterOrder_le_three_iff (cartanMatrix_mul_cartanMatrix_mem_of_ne P b hij)]
      rcases h hij with h₁ | h₁ <;> rcases h hij.symm with h₂ | h₂ <;> rw [h₁, h₂] <;> norm_num
  · intro h i j hij
    rcases (coxeterOrder_le_three_iff (cartanMatrix_mul_cartanMatrix_mem_of_ne P b hij)).mp
      (by simpa using h i j) with h₀ | h₁
    · exact Or.inl ((cartanMatrix_mul_cartanMatrix_eq_zero_iff P b i j).mp h₀)
    · exact Or.inr ((cartanMatrix_mul_cartanMatrix_eq_one_iff P b hij).mp h₁).1

end CoxeterMatrixOfBase

/-! ## The Coxeter entries of the three rank-two Cartan types -/

section CartanType

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] (b : P.Base)

/-- A base of type $`A_2` has Coxeter entry $`3`: the two simple reflections have a product of
order $`3`. -/
theorem coxeterMatrixOfBase_eq_three_of_hasCartanType_A_two (h : HasCartanType P b (.A 2))
    {i j : b.support} (hij : i ≠ j) : coxeterMatrixOfBase P b i j = 3 := by
  obtain ⟨e, he⟩ : ∃ e : b.support ≃ Fin 2, ∀ i j,
      b.cartanMatrix i j = (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) (e i) (e j) := by
    obtain ⟨e, he⟩ := (hasCartanType_iff b (.A 2)).mp h
    exact ⟨e, fun i j ↦ by rw [he i j, DynkinType.cartanMatrix_A_two_eq]; rfl⟩
  have hval : b.cartanMatrix i j * b.cartanMatrix j i = 1 :=
    (Matrix.mul_apply_mul_apply_eq_of_equiv_fin_two e he hij).trans (by decide)
  rw [coxeterMatrixOfBase_apply, hval, coxeterOrder_one]

/-- A base of type $`B_2` has Coxeter entry $`4`. -/
theorem coxeterMatrixOfBase_eq_four_of_hasCartanType_B_two (h : HasCartanType P b (.B 2))
    {i j : b.support} (hij : i ≠ j) : coxeterMatrixOfBase P b i j = 4 := by
  obtain ⟨e, he⟩ : ∃ e : b.support ≃ Fin 2, ∀ i j,
      b.cartanMatrix i j = (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) (e i) (e j) := by
    obtain ⟨e, he⟩ := (hasCartanType_iff b (.B 2)).mp h
    exact ⟨e, fun i j ↦ by rw [he i j, DynkinType.cartanMatrix_B_two_eq]; rfl⟩
  have hval : b.cartanMatrix i j * b.cartanMatrix j i = 2 :=
    (Matrix.mul_apply_mul_apply_eq_of_equiv_fin_two e he hij).trans (by decide)
  rw [coxeterMatrixOfBase_apply, hval, coxeterOrder_two]

/-- A base of type $`G_2` has Coxeter entry $`6`: the two simple reflections have a product of
order $`6`, the rotation by a sixth of a turn of the $`G_2` hexagon. -/
theorem coxeterMatrixOfBase_eq_six_of_hasCartanType_G2 (h : HasCartanType P b .G2)
    {i j : b.support} (hij : i ≠ j) : coxeterMatrixOfBase P b i j = 6 := by
  obtain ⟨e, he⟩ : ∃ e : b.support ≃ Fin 2, ∀ i j,
      b.cartanMatrix i j = (!![2, -1; -3, 2] : Matrix (Fin 2) (Fin 2) ℤ) (e i) (e j) := by
    obtain ⟨e, he⟩ := (hasCartanType_iff b .G2).mp h
    exact ⟨e, fun i j ↦ by rw [he i j, DynkinType.cartanMatrix_G2_eq]; rfl⟩
  have hval : b.cartanMatrix i j * b.cartanMatrix j i = 3 :=
    (Matrix.mul_apply_mul_apply_eq_of_equiv_fin_two e he hij).trans (by decide)
  rw [coxeterMatrixOfBase_apply, hval, coxeterOrder_three]

end CartanType

/-! ## The orthogonal case: commuting simple reflections -/

section

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]

/-- *Where the Coxeter matrix of a base has the entry $`2`, the product of the two simple
reflections does have order $`2`.* This is the one entry of {name}`coxeterMatrixOfBase` that can be
checked before the Coxeter presentation of the Weyl group is available. -/
theorem _root_.RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_two_of_coxeterMatrixOfBase_eq_two
    (b : P.Base) {i j : b.support} (h : coxeterMatrixOfBase P b i j = 2) :
    orderOf (_root_.RootPairing.weylGroup.ofIdx P (i : ι) *
      _root_.RootPairing.weylGroup.ofIdx P (j : ι)) = 2 := by
  have hij : i ≠ j := by rintro rfl; simp at h
  have hij' : (i : ι) ≠ (j : ι) := fun h ↦ hij (Subtype.ext h)
  have hcomm := RootPairing.weylGroup.commute_ofIdx_of_isOrthogonal P
    ((coxeterMatrixOfBase_eq_two_iff P b i j).mp h)
  refine orderOf_eq_prime ?_ ?_
  · rw [hcomm.mul_pow, sq, sq, RootPairing.weylGroup.ofIdx_mul_self,
      RootPairing.weylGroup.ofIdx_mul_self, mul_one]
  · rw [Ne, mul_eq_one_iff_eq_inv,
      inv_eq_of_mul_eq_one_right (RootPairing.weylGroup.ofIdx_mul_self P (j : ι))]
    exact RootPairing.weylGroup.ofIdx_ne_ofIdx_of_ne P b i.property j.property hij'

end

end TauCeti
