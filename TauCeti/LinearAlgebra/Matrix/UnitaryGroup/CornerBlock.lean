/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import TauCeti.LinearAlgebra.Matrix.CornerBlockSucc
import scripts.DocRoles

set_option doc.verso true

/-!
# The block-diagonal embedding $`U(1) \times U(m) \to U(m + 1)` over a star semiring

A unitary scalar $`c` and a unitary matrix $`B` of size $`m` over a star semiring $`\alpha` give the
block-diagonal unitary matrix $`\operatorname{diag}(c, B)` of size $`m + 1`, with $`c` in the corner
indexed by $`0`. This embeds
$`\operatorname{unitary}(\alpha) \times \operatorname{unitary}(\operatorname{Matrix}(\operatorname{Fin}(m), \operatorname{Fin}(m), \alpha))`
in
$`\operatorname{unitary}(\operatorname{Matrix}(\operatorname{Fin}(m + 1), \operatorname{Fin}(m + 1), \alpha))`
as a group.

No commutativity is assumed, so the construction applies to the quaternions, where it embeds
$`\operatorname{Sp}(1) \times \operatorname{Sp}(m)` in the compact symplectic group
$`\operatorname{Sp}(m + 1)`. Over a division ring its image consists of the unitary matrices whose
column $`0` vanishes below the corner ({forward}`Matrix.mem_range_unitaryProdBlockSucc_iff`): the
stabilizer of the right line spanned by $`e_0`. The entries of row $`0` to the right of the corner
then vanish too, because the inverse of a unitary matrix is its conjugate transpose and the corner,
a nonzero element of a division ring, is invertible on both sides.

Setting $`c = 1` embeds
$`\operatorname{unitary}(\operatorname{Matrix}(\operatorname{Fin}(m), \operatorname{Fin}(m), \alpha))`
in
$`\operatorname{unitary}(\operatorname{Matrix}(\operatorname{Fin}(m + 1), \operatorname{Fin}(m + 1), \alpha))`
by $`B \mapsto \operatorname{diag}(1, B)` ({forward}`Matrix.unitaryOneBlockSucc`). Here the corner
is already $`1`, so no division-ring hypothesis is needed to clear row $`0`: over any star semiring,
the image of {forward}`Matrix.unitaryOneBlockSucc` is the stabilizer of the first standard basis
vector $`e_0` ({forward}`Matrix.mem_range_unitaryOneBlockSucc_iff`).

The block-diagonal matrix {name}`Matrix.cornerBlockSucc` $`c` $`B`, written
$`\operatorname{diag}(c, B)`, itself, with its blockwise product and star lemmas, is in
{module}`TauCeti.LinearAlgebra.Matrix.CornerBlockSucc`.

## Main definitions

* {forward}`Matrix.unitaryProdBlockSucc`: the embedding $`(c, B) \mapsto \operatorname{diag}(c, B)`.
* {forward}`Matrix.unitaryOneBlockSucc`: the embedding $`B \mapsto \operatorname{diag}(1, B)`.

## Main results

* {forward}`Matrix.cornerBlockSucc_mem_unitary_iff`: $`\operatorname{diag}(c, B)` is unitary exactly
  when $`c` and $`B` are.
* {forward}`Matrix.coe_unitaryProdBlockSucc`, {forward}`Matrix.coe_unitaryOneBlockSucc`: the
  embeddings send $`(c, B)` and $`B` to $`\operatorname{cornerBlockSucc}(c, B)` and
  {forward_lean (ns := Matrix)}`cornerBlockSucc 1 B`.
* {forward}`Matrix.unitaryProdBlockSucc_injective`, {forward}`Matrix.unitaryOneBlockSucc_injective`:
  both embeddings are injective.
* {forward}`Matrix.mem_range_unitaryOneBlockSucc_iff`,
  {forward}`Matrix.mem_range_unitaryOneBlockSucc_iff_apply`: over any star semiring, the image of
  {forward}`Matrix.unitaryOneBlockSucc` is the subgroup fixing $`e_0`.
* {forward}`Matrix.mem_range_unitaryProdBlockSucc_iff`: over a division ring, the image of
  {forward}`Matrix.unitaryProdBlockSucc` is the subgroup of unitary matrices whose column $`0`
  vanishes below the corner.

## References

* The construction adapts the block-diagonal embedding $`U(1) \times U(m) \to U(m + 1)` over
  commutative star rings of https://github.com/TauCetiProject/TauCeti/pull/33580 to noncommutative
  star semirings.
-/

public section

open scoped Matrix

namespace Matrix

variable {α : Type*} {m : ℕ}

section Semiring

variable [Semiring α] [StarRing α]

/-- The block-diagonal matrix $`\operatorname{diag}(c, B)` is unitary exactly when {lean}`c` and
{lean}`B` are. -/
@[simp]
theorem cornerBlockSucc_mem_unitary_iff {c : α} {B : Matrix (Fin m) (Fin m) α} :
    cornerBlockSucc c B ∈ unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) α) ↔
      c ∈ unitary α ∧ B ∈ unitary (Matrix (Fin m) (Fin m) α) := by
  simp only [Unitary.mem_iff, star_cornerBlockSucc, cornerBlockSucc_mul_cornerBlockSucc,
    ← cornerBlockSucc_one, cornerBlockSucc_inj]
  tauto

variable (α m) in
/-- The *block-diagonal embedding* $`(c, B) \mapsto \operatorname{diag}(c, B)` of
{lean}`unitary α × unitary (Matrix (Fin m) (Fin m) α)` in
{lean}`unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) α)`: the unitary scalar $`c` occupies the corner
indexed by $`0`, and $`B` the indices {name}`Fin.succ`. -/
def unitaryProdBlockSucc :
    unitary α × unitary (Matrix (Fin m) (Fin m) α) →*
      unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) α) where
  toFun cB := ⟨cornerBlockSucc cB.1.val cB.2.val, cornerBlockSucc_mem_unitary_iff.2 ⟨cB.1.property,
      cB.2.property⟩⟩
  map_one' := Subtype.ext cornerBlockSucc_one
  map_mul' _ _ := Subtype.ext (cornerBlockSucc_mul_cornerBlockSucc _ _ _ _).symm

/-- The block-diagonal embedding sends $`(c, B)` to the matrix $`\operatorname{diag}(c, B)`. -/
theorem coe_unitaryProdBlockSucc (cB : unitary α × unitary (Matrix (Fin m) (Fin m) α)) :
    (unitaryProdBlockSucc α m cB : Matrix (Fin (m + 1)) (Fin (m + 1)) α) =
      cornerBlockSucc (cB.1 : α) cB.2.val :=
  (rfl)

@[simp]
theorem unitaryProdBlockSucc_apply_zero_zero (cB : unitary α × unitary (Matrix (Fin m) (Fin m) α)) :
    (unitaryProdBlockSucc α m cB).val 0 0 = cB.1 :=
  cornerBlockSucc_zero_zero _ _

@[simp]
theorem unitaryProdBlockSucc_apply_zero_succ (cB : unitary α × unitary (Matrix (Fin m) (Fin m) α))
    (j : Fin m) : (unitaryProdBlockSucc α m cB).val 0 j.succ = 0 :=
  cornerBlockSucc_zero_succ _ _ j

@[simp]
theorem unitaryProdBlockSucc_apply_succ_zero (cB : unitary α × unitary (Matrix (Fin m) (Fin m) α))
    (i : Fin m) : (unitaryProdBlockSucc α m cB).val i.succ 0 = 0 :=
  cornerBlockSucc_succ_zero _ _ i

@[simp]
theorem unitaryProdBlockSucc_apply_succ_succ (cB : unitary α × unitary (Matrix (Fin m) (Fin m) α))
    (i j : Fin m) : (unitaryProdBlockSucc α m cB).val i.succ j.succ = cB.2.val i j :=
  cornerBlockSucc_succ_succ _ _ i j

/-- The block-diagonal embedding of {lean}`unitary α × unitary (Matrix (Fin m) (Fin m) α)` is
injective. -/
theorem unitaryProdBlockSucc_injective : Function.Injective (unitaryProdBlockSucc α m) := by
  rintro ⟨c, B⟩ ⟨c', B'⟩ h
  have h' := congrArg Subtype.val h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Matrix.ext fun i j ↦ ?_))
  · simpa using congrFun (congrFun h' 0) 0
  · simpa using congrFun (congrFun h' i.succ) j.succ

variable (α m) in
/-- The *block-diagonal embedding* $`B \mapsto \operatorname{diag}(1, B)` of
{lean}`unitary (Matrix (Fin m) (Fin m) α)` in
{lean}`unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) α)`: the identity scalar occupies the corner
indexed by $`0`, and $`B` the indices {name}`Fin.succ`. -/
def unitaryOneBlockSucc :
    unitary (Matrix (Fin m) (Fin m) α) →* unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) α) :=
  (unitaryProdBlockSucc α m).comp
    (MonoidHom.inr (unitary α) (unitary (Matrix (Fin m) (Fin m) α)))

/-- {name}`Matrix.unitaryOneBlockSucc` is {name}`Matrix.unitaryProdBlockSucc` with corner $`1`. -/
theorem unitaryOneBlockSucc_eq_unitaryProdBlockSucc (B : unitary (Matrix (Fin m) (Fin m) α)) :
    unitaryOneBlockSucc α m B = unitaryProdBlockSucc α m (1, B) :=
  (rfl)

/-- The block-diagonal embedding {name}`Matrix.unitaryOneBlockSucc` sends {lean}`B` to
$`\operatorname{diag}(1, B)`. -/
theorem coe_unitaryOneBlockSucc (B : unitary (Matrix (Fin m) (Fin m) α)) :
    (unitaryOneBlockSucc α m B : Matrix (Fin (m + 1)) (Fin (m + 1)) α) = cornerBlockSucc 1 B.val :=
  (rfl)

@[simp]
theorem unitaryOneBlockSucc_apply_zero_zero (B : unitary (Matrix (Fin m) (Fin m) α)) :
    (unitaryOneBlockSucc α m B).val 0 0 = 1 :=
  cornerBlockSucc_zero_zero 1 B.val

@[simp]
theorem unitaryOneBlockSucc_apply_zero_succ (B : unitary (Matrix (Fin m) (Fin m) α)) (j : Fin m) :
    (unitaryOneBlockSucc α m B).val 0 j.succ = 0 :=
  cornerBlockSucc_zero_succ 1 B.val j

@[simp]
theorem unitaryOneBlockSucc_apply_succ_zero (B : unitary (Matrix (Fin m) (Fin m) α)) (i : Fin m) :
    (unitaryOneBlockSucc α m B).val i.succ 0 = 0 :=
  cornerBlockSucc_succ_zero 1 B.val i

@[simp]
theorem unitaryOneBlockSucc_apply_succ_succ (B : unitary (Matrix (Fin m) (Fin m) α))
    (i j : Fin m) : (unitaryOneBlockSucc α m B).val i.succ j.succ = B.val i j :=
  cornerBlockSucc_succ_succ 1 B.val i j

/-- Column $`0` of the block-diagonal unitary matrix $`\operatorname{diag}(1, B)` is $`e_0`. -/
@[simp]
theorem col_unitaryOneBlockSucc_zero (B : unitary (Matrix (Fin m) (Fin m) α)) :
    (unitaryOneBlockSucc α m B).val.col 0 = Pi.single 0 1 := by
  ext p
  refine Fin.cases ?_ (fun i ↦ ?_) p <;> simp [Fin.succ_ne_zero]

/-- The block-diagonal embedding $`B \mapsto \operatorname{diag}(1, B)` is injective. -/
theorem unitaryOneBlockSucc_injective : Function.Injective (unitaryOneBlockSucc α m) :=
  (unitaryProdBlockSucc_injective (α := α) (m := m)).comp fun _ _ h ↦ (Prod.mk.inj h).2

/-- *The block-diagonal unitary matrices $`\operatorname{diag}(1, B)` are those whose column $`0` is
$`e_0`*: over any star semiring, a unitary matrix of size $`m + 1` lies in the image of
{lean}`unitary (Matrix (Fin m) (Fin m) α)` exactly when its $`(0, 0)` entry is $`1` and its entries
below the corner in column $`0` vanish. -/
theorem mem_range_unitaryOneBlockSucc_iff_apply
    {A : unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) α)} :
    A ∈ (unitaryOneBlockSucc α m).range ↔ A.val 0 0 = 1 ∧ ∀ i : Fin m, A.val i.succ 0 = 0 := by
  refine ⟨?_, fun ⟨h00, hcol⟩ ↦ ?_⟩
  · rintro ⟨B, rfl⟩
    exact ⟨unitaryOneBlockSucc_apply_zero_zero B, unitaryOneBlockSucc_apply_succ_zero B⟩
  -- Because `A 0 0 = 1` and `star A * A = 1`, row `0` vanishes off the corner as well.
  have hrow (j : Fin m) : A.val 0 j.succ = 0 := by
    have h := congrFun (congrFun A.property.1 0) j.succ
    simpa [Matrix.mul_apply, star_eq_conjTranspose, Matrix.one_apply, Fin.sum_univ_succ, h00, hcol,
      (Fin.succ_ne_zero j).symm] using h
  let B : Matrix (Fin m) (Fin m) α := fun i j ↦ A.val i.succ j.succ
  have hAB : A.val = cornerBlockSucc 1 B :=
    ext_fin_succ (h00.trans (cornerBlockSucc_zero_zero 1 B).symm) (by simpa using hrow)
      (by simpa using hcol) fun i j ↦ (cornerBlockSucc_succ_succ 1 B i j).symm
  have hB : B ∈ unitary (Matrix (Fin m) (Fin m) α) :=
    (cornerBlockSucc_mem_unitary_iff.1 (hAB ▸ A.property)).2
  exact ⟨⟨B, hB⟩, Subtype.ext hAB.symm⟩

/-- *The block-diagonal unitary matrices $`\operatorname{diag}(1, B)` are the stabilizer of $`e_0`*:
over any star semiring, a unitary matrix of size $`m + 1` lies in the image of
{lean}`unitary (Matrix (Fin m) (Fin m) α)` exactly when it fixes $`e_0`. -/
theorem mem_range_unitaryOneBlockSucc_iff
    {A : unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) α)} :
    A ∈ (unitaryOneBlockSucc α m).range ↔ A.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [mem_range_unitaryOneBlockSucc_iff_apply, funext_iff, Fin.forall_fin_succ]
  simp [Fin.succ_ne_zero]

end Semiring

section DivisionRing

variable [DivisionRing α] [StarRing α]

/-- *The block-diagonal unitary matrices $`\operatorname{diag}(c, B)` are those whose first column
is a multiple of $`e_0`*: over a division ring, a unitary matrix of size $`m + 1` lies in the image
of {lean}`unitary α × unitary (Matrix (Fin m) (Fin m) α)` exactly when its entries below the corner
in the column $`0` vanish. -/
theorem mem_range_unitaryProdBlockSucc_iff {A : unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) α)} :
    A ∈ (unitaryProdBlockSucc α m).range ↔ ∀ i : Fin m, A.val i.succ 0 = 0 := by
  refine ⟨?_, fun hA ↦ ?_⟩
  · rintro ⟨cB, rfl⟩ i
    exact unitaryProdBlockSucc_apply_succ_zero cB i
  have hentry (p q : Fin (m + 1)) :
      ∑ k, star (A.val k p) * A.val k q = if p = q then 1 else 0 := by
    simpa [Matrix.mul_apply, star_eq_conjTranspose, Matrix.one_apply] using
      congrFun (congrFun A.property.1 p) q
  -- The corner is a unitary scalar: its left inverse is two-sided in a division ring.
  have hc : star (A.val 0 0) * A.val 0 0 = 1 := by simpa [Fin.sum_univ_succ, hA] using hentry 0 0
  have hc' : A.val 0 0 * star (A.val 0 0) = 1 := by
    have h0 : A.val 0 0 ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hc
      exact zero_ne_one hc
    rw [eq_inv_of_mul_eq_one_left hc, mul_inv_cancel₀ h0]
  -- The row `0` vanishes off the corner.
  have hrow (j : Fin m) : A.val 0 j.succ = 0 := by
    have h := hentry 0 j.succ
    simp only [Fin.sum_univ_succ, hA, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
      (Fin.succ_ne_zero j).symm, ite_false] at h
    calc A.val 0 j.succ = A.val 0 0 * star (A.val 0 0) * A.val 0 j.succ := by rw [hc', one_mul]
      _ = 0 := by rw [mul_assoc, h, mul_zero]
  let B : Matrix (Fin m) (Fin m) α := fun i j ↦ A.val i.succ j.succ
  have hAB : A.val = cornerBlockSucc (A.val 0 0) B :=
    ext_fin_succ (cornerBlockSucc_zero_zero _ _).symm (by simpa using hrow) (by simpa using hA)
      fun i j ↦ (cornerBlockSucc_succ_succ _ B i j).symm
  have hB : B ∈ unitary (Matrix (Fin m) (Fin m) α) :=
    (cornerBlockSucc_mem_unitary_iff.1 (hAB ▸ A.property)).2
  exact ⟨(⟨A.val 0 0, hc, hc'⟩, ⟨B, hB⟩), Subtype.ext hAB.symm⟩

end DivisionRing

end Matrix
