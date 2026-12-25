/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import TauCeti.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import scripts.DocRoles

set_option doc.verso true

/-!
# Dynkin types

The Cartan-Killing classification says that an irreducible reduced crystallographic finite root
system is described by one of a short list of combinatorial types. This file introduces those types
as a plain enumeration {forward}`TauCeti.DynkinType`, equips it with a rank, a validity predicate
carving out the rank ranges in which the types are pairwise distinct and irreducible, and attaches
to each type its standard integer Cartan matrix, taken from Mathlib's {name}`CartanMatrix.A`,
{name}`CartanMatrix.B`, {name}`CartanMatrix.C`, {name}`CartanMatrix.D`, … family and numbered by
Bourbaki's node labels, with node $`i` at index $`i - 1`, except in type
{forward (full := TauCeti.DynkinType.D)}`D`, which follows the numbering of Mathlib's
{name}`CartanMatrix.D`: the reverse of Bourbaki's, with node $`i` at index $`n - i`, so that the
fork nodes are $`0` and $`1` and the branch node is $`2`. The predicate
{forward}`TauCeti.HasCartanType` then says that the Cartan matrix of a base agrees with the standard
matrix of a given type under a single simultaneous relabelling of rows and columns.

The enumeration is deliberately plain: the rank ranges $`A n (1 \le n)`, $`B n (2 \le n)`,
$`C n (3 \le n)`, $`D n (4 \le n)` are carried by {forward}`TauCeti.DynkinType.Valid` rather than
baked into the constructors. Those bounds remove two different kinds of redundancy. The rank-zero
types {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`A 0`,
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 0`,
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 0`,
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`D 0` have empty Cartan matrices, and
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`D 2` has the reducible matrix of
$`A_1 \times A_1`, so none of these names an irreducible root system at all. The other excluded
types are low-rank coincidences: {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 1`,
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 1` and
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`D 1` are
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`A 1`,
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 2` is
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 2`, and
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`D 3` is
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`A 3`, so each of them does name an
irreducible root system, but one the list already carries under a valid name. What the bounds secure
is therefore uniqueness of the type, not the existence of a root system realizing it. Note in
particular that {forward (full := TauCeti.DynkinType.Valid)}`Valid` is _not_ preserved by exchanging
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B n` and
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C n`:
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 2` is valid while
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 2` is not, precisely because they name the
same root system.

The matching in {forward}`TauCeti.HasCartanType` is oriented, using one relabelling $`e` on both
indices rather than allowing the matrix to be transposed. This is what keeps $`B_n` and $`C_n` apart
from rank $`3` on, where they are different root systems whose standard Cartan matrices are
transposes of one another ({name}`CartanMatrix.B_transpose`) and an unoriented match would identify
them. At rank at most $`2` the orientation carries no information about _these_ matrices:
relabelling by the swap of two indices transposes the off-diagonal entries but exchanges the
diagonal ones as well, and every diagonal entry of a standard Cartan matrix is $`2`, so here
transposition is itself a simultaneous relabelling. Hence
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 2` and
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 2` match exactly the same bases, in
keeping with their naming the same root system; {forward (full := TauCeti.DynkinType.Valid)}`Valid`
keeps only {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 2` of those two names.

## Main definitions

* {forward}`TauCeti.DynkinType`: the enumeration
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`A n`,
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B n`,
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C n`,
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`D n`,
  {forward (full := TauCeti.DynkinType.E6)}`E6`, {forward (full := TauCeti.DynkinType.E7)}`E7`,
  {forward (full := TauCeti.DynkinType.E8)}`E8`, {forward (full := TauCeti.DynkinType.F4)}`F4`,
  {forward (full := TauCeti.DynkinType.G2)}`G2`.
* {forward}`TauCeti.DynkinType.rank`: the number of simple roots of a type.
* {forward}`TauCeti.DynkinType.Valid`: the rank ranges on which the types are the classification
  list.
* {forward}`TauCeti.DynkinType.IsSimplyLaced`: the types
  {forward (full := TauCeti.DynkinType.A)}`A`, {forward (full := TauCeti.DynkinType.D)}`D`, $`E`
  with only single edges.
* {forward}`TauCeti.DynkinType.cartanMatrix`: the standard integer Cartan matrix of a type.
* {forward}`TauCeti.HasCartanType`: a base whose Cartan matrix reindexes to a standard one.

## Main results

* {forward}`TauCeti.DynkinType.cartanMatrix_apply_same` and
  {forward}`TauCeti.DynkinType.cartanMatrix_apply_le_zero_of_ne`: the standard matrices have
  diagonal $`2` and nonpositive off-diagonal entries.
* {forward}`TauCeti.DynkinType.cartanMatrix_apply_eq_zero_iff_symm`: their zero pattern is
  symmetric, so each is a generalized Cartan matrix.
* {forward}`TauCeti.DynkinType.cartanMatrix_C_two_apply_eq_cartanMatrix_B_two`: the matrices of
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 2` and
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 2` are exchanged by the swap of the two
  Bourbaki nodes.
* {forward}`TauCeti.DynkinType.isSimplyLaced_cartanMatrix_iff`: the standard Cartan matrix of a type
  is simply laced exactly when the type is or has rank at most one; rank at most one also holds of
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`A 0`,
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`A 1`,
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`D 0` and
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`D 1`, but the types the second alternative
  _adds_ to the first are precisely the degenerate
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 0`,
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 1`,
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 0` and
  {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 1`, whose matrices have no off-diagonal
  entries to constrain.
* {forward}`TauCeti.DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid`: among valid types the
  simply-laced Cartan matrices are therefore exactly those of types
  {forward (full := TauCeti.DynkinType.A)}`A`, {forward (full := TauCeti.DynkinType.D)}`D` and $`E`.
* {forward}`TauCeti.HasCartanType.isSimplyLaced_iff` and
  {forward}`TauCeti.HasCartanType.isSimplyLaced_iff_of_valid`: both statements transferred to a base
  of Cartan type $`t`.
* {forward}`TauCeti.hasCartanType_map_iff` and {forward}`TauCeti.HasCartanType.map`: equivalences of
  root pairings preserve and reflect {forward}`TauCeti.HasCartanType` over any commutative ring
  (transporting Mathlib's chosen integer lifts {name}`RootPairing.pairingIn` with values in
  {lean}`ℤ`, which uniquely determine the integral Cartan matrix when $`\mathbb{Z} \to R` is
  injective).
* {forward}`TauCeti.HasCartanType.exists_supportEquiv_cartanMatrix_eq`: two bases of the same Cartan
  type are related by a relabelling of their supports that matches their Cartan matrices.

## References

See Bourbaki, _Lie Groups and Lie Algebras, Chapters 4-6_, plates I-IX, and Humphreys, *Introduction
to Lie Algebras and Representation Theory*, Chapter 11, for the standard Cartan matrices.
-/

public section

namespace TauCeti

open Matrix

/-- The Dynkin types: the four classical families $`A_n`, $`B_n`, $`C_n`, $`D_n`, whose constructors
accept every natural number, together with the five exceptional types. The rank ranges on which
these are the types occurring in the Cartan-Killing classification are carried by
{forward}`TauCeti.DynkinType.Valid`, not by the constructors. -/
inductive DynkinType where
  /-- Type $`A_n`, the type of $`sl_{n+1}`. -/
  | A (n : ℕ)
  /-- Type $`B_n`, the type of $`so_{2n+1}`. -/
  | B (n : ℕ)
  /-- Type $`C_n`, the type of $`sp_{2n}`. -/
  | C (n : ℕ)
  /-- Type $`D_n`, the type of $`so_{2n}`. -/
  | D (n : ℕ)
  /-- The exceptional type $`E_6`. -/
  | E6
  /-- The exceptional type $`E_7`. -/
  | E7
  /-- The exceptional type $`E_8`. -/
  | E8
  /-- The exceptional type $`F_4`. -/
  | F4
  /-- The exceptional type $`G_2`. -/
  | G2
  deriving DecidableEq

namespace DynkinType

/-- The rank of a Dynkin type: the number of simple roots, equivalently the size of its Cartan
matrix. This is exposed because it appears in the _type_ of
{forward}`TauCeti.DynkinType.cartanMatrix`, so even the statement
{forward_lean}`(A n).cartanMatrix = CartanMatrix.A n` needs {forward_lean}`Fin (A n).rank` to reduce
to {forward_lean}`Fin n`. -/
@[expose] def rank : DynkinType → ℕ
  | .A n | .B n | .C n | .D n => n
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8
  | .F4 => 4
  | .G2 => 2

@[simp] lemma rank_A (n : ℕ) : (A n).rank = n := rfl
@[simp] lemma rank_B (n : ℕ) : (B n).rank = n := rfl
@[simp] lemma rank_C (n : ℕ) : (C n).rank = n := rfl
@[simp] lemma rank_D (n : ℕ) : (D n).rank = n := rfl
@[simp] lemma rank_E6 : E6.rank = 6 := rfl
@[simp] lemma rank_E7 : E7.rank = 7 := rfl
@[simp] lemma rank_E8 : E8.rank = 8 := rfl
@[simp] lemma rank_F4 : F4.rank = 4 := rfl
@[simp] lemma rank_G2 : G2.rank = 2 := rfl

/-- The rank ranges on which the Dynkin types are pairwise distinct and irreducible. Outside them
the standard Cartan matrices are degenerate or coincide: {lean}`B 1` = {lean}`C 1` = {lean}`A 1`,
{lean}`C 2` is {lean}`B 2` transposed, {lean}`D 2` is $`A 1 \times A 1` and {lean}`D 3` is
{lean}`A 3` relabelled.
-/
def Valid : DynkinType → Prop
  | .A n => 1 ≤ n
  | .B n => 2 ≤ n
  | .C n => 3 ≤ n
  | .D n => 4 ≤ n
  | .E6 | .E7 | .E8 | .F4 | .G2 => True

instance : DecidablePred Valid := fun t ↦
  match t with
  | .A n => inferInstanceAs (Decidable (1 ≤ n))
  | .B n => inferInstanceAs (Decidable (2 ≤ n))
  | .C n => inferInstanceAs (Decidable (3 ≤ n))
  | .D n => inferInstanceAs (Decidable (4 ≤ n))
  | .E6 | .E7 | .E8 | .F4 | .G2 => inferInstanceAs (Decidable True)

@[simp] lemma valid_A {n : ℕ} : (A n).Valid ↔ 1 ≤ n := Iff.rfl
@[simp] lemma valid_B {n : ℕ} : (B n).Valid ↔ 2 ≤ n := Iff.rfl
@[simp] lemma valid_C {n : ℕ} : (C n).Valid ↔ 3 ≤ n := Iff.rfl
@[simp] lemma valid_D {n : ℕ} : (D n).Valid ↔ 4 ≤ n := Iff.rfl
@[simp] lemma valid_E6 : E6.Valid := trivial
@[simp] lemma valid_E7 : E7.Valid := trivial
@[simp] lemma valid_E8 : E8.Valid := trivial
@[simp] lemma valid_F4 : F4.Valid := trivial
@[simp] lemma valid_G2 : G2.Valid := trivial

/-- A valid Dynkin type has at least one simple root. -/
lemma rank_pos {t : DynkinType} (ht : t.Valid) : 0 < t.rank := by
  cases t <;> simp_all <;> omega

/-- The simply-laced Dynkin types are those all of whose edges are single, namely {name}`A`,
{name}`D` and the exceptional $`E` types; equivalently
({forward}`isSimplyLaced_cartanMatrix_iff_of_valid`) those valid types whose standard Cartan matrix
has all off-diagonal entries $`0` or $`-1`. -/
def IsSimplyLaced : DynkinType → Prop
  | .A _ | .D _ | .E6 | .E7 | .E8 => True
  | .B _ | .C _ | .F4 | .G2 => False

instance : DecidablePred IsSimplyLaced := fun t ↦
  match t with
  | .A _ | .D _ | .E6 | .E7 | .E8 => inferInstanceAs (Decidable True)
  | .B _ | .C _ | .F4 | .G2 => inferInstanceAs (Decidable False)

@[simp] lemma isSimplyLaced_A (n : ℕ) : (A n).IsSimplyLaced := trivial
@[simp] lemma isSimplyLaced_D (n : ℕ) : (D n).IsSimplyLaced := trivial
@[simp] lemma isSimplyLaced_E6 : E6.IsSimplyLaced := trivial
@[simp] lemma isSimplyLaced_E7 : E7.IsSimplyLaced := trivial
@[simp] lemma isSimplyLaced_E8 : E8.IsSimplyLaced := trivial
@[simp] lemma not_isSimplyLaced_B (n : ℕ) : ¬ (B n).IsSimplyLaced := not_false
@[simp] lemma not_isSimplyLaced_C (n : ℕ) : ¬ (C n).IsSimplyLaced := not_false
@[simp] lemma not_isSimplyLaced_F4 : ¬ F4.IsSimplyLaced := not_false
@[simp] lemma not_isSimplyLaced_G2 : ¬ G2.IsSimplyLaced := not_false

/-- The standard integer Cartan matrix of a Dynkin type, indexed by {lean}`Fin t.rank` in the
Bourbaki node numbering, so that
$`\operatorname{cartanMatrix}(t, i, j) = \langle \alpha_i, \alpha_j^\vee \rangle` for Bourbaki node
$`i + 1` at index $`i`. The classical families and the exceptional matrices are Mathlib's
{name}`CartanMatrix.A`, {name}`CartanMatrix.B`, {name}`CartanMatrix.C`, {name}`CartanMatrix.D`,
{lean}`CartanMatrix.E 6`, {lean}`CartanMatrix.E 7`, {lean}`CartanMatrix.E 8` and
{name}`CartanMatrix.F₄`, whose conventions agree with Bourbaki's plates, except that Mathlib numbers
the nodes of {name}`CartanMatrix.D` in the reverse of Bourbaki's order, Bourbaki node $`i` of $`D_n`
being at index $`n - i`. Type {name}`D` keeps Mathlib's numbering.

Type $`G_2` is the one place where they do not. Mathlib's {name}`CartanMatrix.G₂` is documented as
the transpose of Bourbaki's plate IX matrix, so the Bourbaki numbering — node $`1` short, node $`2`
long, giving {lean}`!![2, -1; -3, 2]` — is {lean}`CartanMatrix.G₂ᵀ`. The transpose of a Cartan
matrix is again one, of the same diagram with the arrow reversed, and here it is the
Bourbaki-numbered representative that this enumeration pins. -/
def cartanMatrix : (t : DynkinType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | .A n => CartanMatrix.A n
  | .B n => CartanMatrix.B n
  | .C n => CartanMatrix.C n
  | .D n => CartanMatrix.D n
  | .E6 => CartanMatrix.E 6
  | .E7 => CartanMatrix.E 7
  | .E8 => CartanMatrix.E 8
  | .F4 => CartanMatrix.F₄
  | .G2 => CartanMatrix.G₂ᵀ

-- The parenthesized `(rfl)` proofs keep these out of the implicit `@[defeq]` set, which would
-- otherwise demand that `cartanMatrix` be `@[expose]`d; as `@[simp]` lemmas they are the intended
-- elimination API either way.
@[simp] lemma cartanMatrix_A (n : ℕ) : (A n).cartanMatrix = CartanMatrix.A n := (rfl)
@[simp] lemma cartanMatrix_B (n : ℕ) : (B n).cartanMatrix = CartanMatrix.B n := (rfl)
@[simp] lemma cartanMatrix_C (n : ℕ) : (C n).cartanMatrix = CartanMatrix.C n := (rfl)
@[simp] lemma cartanMatrix_D (n : ℕ) : (D n).cartanMatrix = CartanMatrix.D n := (rfl)
@[simp] lemma cartanMatrix_E6 : E6.cartanMatrix = CartanMatrix.E 6 := (rfl)
@[simp] lemma cartanMatrix_E7 : E7.cartanMatrix = CartanMatrix.E 7 := (rfl)
@[simp] lemma cartanMatrix_E8 : E8.cartanMatrix = CartanMatrix.E 8 := (rfl)
@[simp] lemma cartanMatrix_F4 : F4.cartanMatrix = CartanMatrix.F₄ := (rfl)
@[simp] lemma cartanMatrix_G2 : G2.cartanMatrix = CartanMatrix.G₂ᵀ := (rfl)

/-- *The two rank-two standard Cartan matrices differ only by the node numbering*: exchanging
Bourbaki nodes $`1` and $`2` carries the matrix of {lean}`B 2` to the matrix of {lean}`C 2`. This is
the low-rank coincidence that {name}`TauCeti.DynkinType.Valid` records by keeping only the name
{lean}`B 2` of the two. From rank three on there is no such relabelling, $`B_n` and $`C_n` being
different root systems whose matrices are transposes; at rank two transposition is itself a
relabelling because both diagonal entries are $`2`. -/
theorem cartanMatrix_C_two_apply_eq_cartanMatrix_B_two (i j : Fin 2) :
    (C 2).cartanMatrix i j =
      (B 2).cartanMatrix (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every diagonal entry of a standard Cartan matrix is $`2`. -/
@[simp] lemma cartanMatrix_apply_same (t : DynkinType) (i : Fin t.rank) :
    t.cartanMatrix i i = 2 := by
  cases t with
  | A n => rw [cartanMatrix_A]; exact congrFun (CartanMatrix.A_diag n) i
  | B n => simpa only [cartanMatrix_B] using CartanMatrix.B_diag n i
  | C n => simpa only [cartanMatrix_C] using CartanMatrix.C_diag n i
  | D n => simpa only [cartanMatrix_D] using CartanMatrix.D_diag n i
  | E6 => rw [cartanMatrix_E6]; exact CartanMatrix.E_diag 6 i
  | E7 => rw [cartanMatrix_E7]; exact CartanMatrix.E_diag 7 i
  | E8 => rw [cartanMatrix_E8]; exact CartanMatrix.E_diag 8 i
  | F4 => rw [cartanMatrix_F4]; exact CartanMatrix.F₄_diag i
  | G2 =>
    dsimp only [rank_G2] at i
    rw [cartanMatrix_G2, Matrix.transpose_apply]
    exact CartanMatrix.G₂_diag i

/-- Every off-diagonal entry of a standard Cartan matrix is nonpositive. -/
lemma cartanMatrix_apply_le_zero_of_ne (t : DynkinType) {i j : Fin t.rank} (h : i ≠ j) :
    t.cartanMatrix i j ≤ 0 := by
  cases t with
  | A n => simpa only [cartanMatrix_A] using CartanMatrix.A_apply_le_zero_of_ne n i j h
  | B n => simpa only [cartanMatrix_B] using CartanMatrix.B_off_diag_nonpos n i j h
  | C n => simpa only [cartanMatrix_C] using CartanMatrix.C_off_diag_nonpos n i j h
  | D n => simpa only [cartanMatrix_D] using CartanMatrix.D_off_diag_nonpos n i j h
  | E6 => rw [cartanMatrix_E6]; exact CartanMatrix.E_off_diag_nonpos 6 i j h
  | E7 => rw [cartanMatrix_E7]; exact CartanMatrix.E_off_diag_nonpos 7 i j h
  | E8 => rw [cartanMatrix_E8]; exact CartanMatrix.E_off_diag_nonpos 8 i j h
  | F4 => rw [cartanMatrix_F4]; exact CartanMatrix.F₄_off_diag_nonpos i j h
  | G2 =>
    dsimp only [rank_G2] at i j
    rw [cartanMatrix_G2, Matrix.transpose_apply]
    exact CartanMatrix.G₂_off_diag_nonpos j i h.symm

/-- The zero pattern of a standard Cartan matrix is symmetric: two simple roots are orthogonal in
one order exactly when they are in the other. With {name}`cartanMatrix_apply_same` and
{name}`cartanMatrix_apply_le_zero_of_ne` this says each standard matrix is a generalized Cartan
matrix. This is the {name}`DynkinType` analogue of
{name}`RootPairing.Base.cartanMatrix_apply_eq_zero_iff_symm`. -/
lemma cartanMatrix_apply_eq_zero_iff_symm (t : DynkinType) (i j : Fin t.rank) :
    t.cartanMatrix i j = 0 ↔ t.cartanMatrix j i = 0 := by
  have symm_case {k : ℕ} {X : Matrix (Fin k) (Fin k) ℤ} (hX : X.IsSymm) (i j : Fin k) :
      X i j = 0 ↔ X j i = 0 := by rw [hX.apply]
  cases t with
  | A n => simpa only [cartanMatrix_A] using symm_case (CartanMatrix.A_isSymm n) i j
  | D n => simpa only [cartanMatrix_D] using symm_case (CartanMatrix.D_isSymm n) i j
  | E6 => rw [cartanMatrix_E6]; exact symm_case (CartanMatrix.E_isSymm 6) i j
  | E7 => rw [cartanMatrix_E7]; exact symm_case (CartanMatrix.E_isSymm 7) i j
  | E8 => rw [cartanMatrix_E8]; exact symm_case (CartanMatrix.E_isSymm 8) i j
  | B n =>
    dsimp only [rank_B] at i j
    rw [cartanMatrix_B]
    exact CartanMatrix.B_apply_eq_zero_iff_symm i j
  | C n =>
    dsimp only [rank_C] at i j
    rw [cartanMatrix_C, ← CartanMatrix.B_transpose, Matrix.transpose_apply, Matrix.transpose_apply]
    exact CartanMatrix.B_apply_eq_zero_iff_symm j i
  | F4 => fin_cases i <;> fin_cases j <;> decide
  | G2 => fin_cases i <;> fin_cases j <;> decide

/-- *A standard Cartan matrix is simply laced exactly when its type is, or the type has rank at most
one.* The second alternative is not redundant. Rank at most one holds for {lean}`A 0`, {lean}`A 1`,
{lean}`D 0` and {lean}`D 1` as well, but those types are simply laced anyway, so the types it adds
to the first alternative are precisely {lean}`B 0`, {lean}`B 1`, {lean}`C 0` and {lean}`C 1`, whose
matrices have no off-diagonal entries at all and so are vacuously simply laced even though the types
are not. Excluding those four is all that {forward}`isSimplyLaced_cartanMatrix_iff_of_valid` needs.
-/
theorem isSimplyLaced_cartanMatrix_iff (t : DynkinType) :
    t.cartanMatrix.IsSimplyLaced ↔ t.IsSimplyLaced ∨ t.rank ≤ 1 := by
  cases t with
  | A n => simp [CartanMatrix.isSimplyLaced_A]
  | D n => simp [CartanMatrix.isSimplyLaced_D]
  | E6 => simp [CartanMatrix.isSimplyLaced_E]
  | E7 => simp [CartanMatrix.isSimplyLaced_E]
  | E8 => simp [CartanMatrix.isSimplyLaced_E]
  | F4 => simp [CartanMatrix.not_isSimplyLaced_F₄]
  | G2 => simp [CartanMatrix.not_isSimplyLaced_G₂]
  | B n => simp
  | C n => simp

/-- *Among valid Dynkin types the simply-laced Cartan matrices are exactly those of types {name}`A`,
{name}`D` and $`E`.* Validity is what rules out {lean}`B 1 = A 1`, whose matrix is simply laced. -/
theorem isSimplyLaced_cartanMatrix_iff_of_valid {t : DynkinType} (ht : t.Valid) :
    t.cartanMatrix.IsSimplyLaced ↔ t.IsSimplyLaced := by
  refine (isSimplyLaced_cartanMatrix_iff t).trans (or_iff_left_of_imp fun h ↦ ?_)
  cases t <;> simp_all <;> omega

/-- A standard Cartan matrix that is simply laced is symmetric: its off-diagonal entries are $`0` or
$`-1`, and by {name}`cartanMatrix_apply_eq_zero_iff_symm` which of the two an entry is depends only
on the unordered pair of indices. By {name}`isSimplyLaced_cartanMatrix_iff` the hypothesis holds for
every simply-laced type, and for the degenerate {lean}`B 0`, {lean}`B 1`, {lean}`C 0`, {lean}`C 1`
besides. -/
lemma cartanMatrix_isSymm_of_isSimplyLaced {t : DynkinType} (ht : t.cartanMatrix.IsSimplyLaced) :
    t.cartanMatrix.IsSymm :=
  ht.isSymm_of_eq_zero_imp fun i j ↦ (cartanMatrix_apply_eq_zero_iff_symm t i j).mp

/-- *The Cartan matrix of a simply-laced Dynkin type is symmetric.* -/
theorem IsSimplyLaced.isSymm_cartanMatrix {t : DynkinType} (ht : t.IsSimplyLaced) :
    t.cartanMatrix.IsSymm :=
  cartanMatrix_isSymm_of_isSimplyLaced ((isSimplyLaced_cartanMatrix_iff t).mpr (Or.inl ht))

/-- The entry opposite a double- or triple-bond Cartan entry is $`-1`. -/
theorem cartanMatrix_eq_neg_one_of_cartanMatrix_le_neg_two (t : DynkinType)
    (i j : Fin t.rank) (hji : t.cartanMatrix j i ≤ -2) : t.cartanMatrix i j = -1 := by
  have hne : j ≠ i := by
    rintro rfl
    simp at hji
  by_cases hsl : t.IsSimplyLaced
  · rcases ((isSimplyLaced_cartanMatrix_iff t).mpr (.inl hsl)) hne with h | h <;> omega
  · cases t with
    | B n =>
      rw [cartanMatrix_B] at hji ⊢
      exact CartanMatrix.B_apply_eq_neg_one_of_le_neg_two hji
    | C n =>
      dsimp only [rank_C] at i j
      rw [cartanMatrix_C, ← CartanMatrix.B_transpose, Matrix.transpose_apply] at hji ⊢
      exact CartanMatrix.B_apply_eq_neg_one_of_le_neg_two hji
    | F4 =>
      revert hji
      fin_cases i <;> fin_cases j <;> decide
    | G2 =>
      revert hji
      fin_cases i <;> fin_cases j <;> decide
    | _ => exact (hsl (by simp)).elim

/-- Outside type G₂, an off-diagonal Cartan entry is $`0`, $`-1` or $`-2`. -/
theorem cartanMatrix_mem_of_ne_G2_of_ne {t : DynkinType}
    (hs : t ≠ .G2) {k l : Fin t.rank} (hkl : k ≠ l) :
    t.cartanMatrix k l ∈ ({0, -1, -2} : Set ℤ) := by
  by_cases hsl : t.IsSimplyLaced
  · rcases ((isSimplyLaced_cartanMatrix_iff t).mpr (.inl hsl)) hkl with hk | hk <;>
      simp [hk]
  · cases t with
    | B n =>
      dsimp only [rank_B] at k l
      rw [cartanMatrix_B]
      exact CartanMatrix.B_apply_mem_of_ne hkl
    | C n =>
      dsimp only [rank_C] at k l
      rw [cartanMatrix_C, ← CartanMatrix.B_transpose, Matrix.transpose_apply]
      exact CartanMatrix.B_apply_mem_of_ne hkl.symm
    | F4 =>
      revert hkl
      fin_cases k <;> fin_cases l <;> decide
    | G2 => exact (hs rfl).elim
    | _ => exact (hsl (by simp)).elim

/-- Outside type G₂, the two Cartan entries at distinct nodes form an orthogonal pair,
a single bond, or one of the two orientations of a double bond. -/
theorem cartanMatrix_eq_zero_and_eq_zero_or_of_ne_G2_of_ne {t : DynkinType}
    (hs : t ≠ .G2) {i j : Fin t.rank} (h : i ≠ j) :
    (t.cartanMatrix i j = 0 ∧ t.cartanMatrix j i = 0) ∨
    (t.cartanMatrix i j = -1 ∧ t.cartanMatrix j i = -1) ∨
    (t.cartanMatrix i j = -1 ∧ t.cartanMatrix j i = -2) ∨
    (t.cartanMatrix i j = -2 ∧ t.cartanMatrix j i = -1) := by
  have hp := t.cartanMatrix_eq_neg_one_of_cartanMatrix_le_neg_two i j
  have hz := t.cartanMatrix_apply_eq_zero_iff_symm i j
  have hi := cartanMatrix_mem_of_ne_G2_of_ne hs h
  have hj := cartanMatrix_mem_of_ne_G2_of_ne hs (Ne.symm h)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> simp_all

end DynkinType

section RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- A base of a crystallographic root pairing *has Cartan type {lean}`t`* when its Cartan matrix
agrees with the standard Cartan matrix of {lean}`t` after a single simultaneous relabelling of rows
and columns. Matching without transposing is deliberate: from rank $`3` on, $`B_n` and $`C_n` are
different root systems with transposed Cartan matrices ({name}`CartanMatrix.B_transpose`), so an
unoriented match would identify them. It does not separate
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 2` from
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 2`, which are the same root system;
{name}`TauCeti.DynkinType.Valid` excludes
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 2`. -/
def HasCartanType (b : P.Base) (t : DynkinType) : Prop :=
  ∃ e : b.support ≃ Fin t.rank, ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j)

variable {P}

/-- Having Cartan type {lean}`t`, unfolded to the relabelling it asserts to exist. The body of
{name}`TauCeti.HasCartanType` is deliberately not exposed, so this is the interface through which
consumers in other modules build and destructure it. -/
lemma hasCartanType_iff (b : P.Base) (t : DynkinType) :
    HasCartanType P b t ↔
      ∃ e : b.support ≃ Fin t.rank, ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j) :=
  (Iff.rfl)

/-- *Two bases of the same Cartan type are related by a relabelling matching their Cartan matrices.*
Each of the two bases comes with a labelling of its support by the nodes of {lean}`t`, and composing
one with the inverse of the other identifies the supports; the two Cartan matrices then agree
because each agrees with the standard matrix of {lean}`t`.

This is the hypothesis of Mathlib's {name}`RootPairing.Base.equivOfCartanMatrixEq`, and is pure
bookkeeping about the labellings: it needs neither finiteness nor reducedness of the two root
pairings, nor a common coefficient ring, with the root-system content left to that theorem. -/
theorem HasCartanType.exists_supportEquiv_cartanMatrix_eq {ι₂ R₂ M₂ N₂ : Type*} [CommRing R₂]
    [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup N₂] [Module R₂ N₂]
    {P₂ : RootPairing ι₂ R₂ M₂ N₂} [P₂.IsCrystallographic]
    {b : P.Base} {b₂ : P₂.Base} {t : DynkinType}
    (h : HasCartanType P b t) (h₂ : HasCartanType P₂ b₂ t) :
    ∃ e : b.support ≃ b₂.support, ∀ i j, b₂.cartanMatrix (e i) (e j) = b.cartanMatrix i j := by
  obtain ⟨e, he⟩ := (hasCartanType_iff b t).mp h
  obtain ⟨e₂, he₂⟩ := (hasCartanType_iff b₂ t).mp h₂
  exact ⟨e.trans e₂.symm, fun i j ↦ by
    simp only [Equiv.trans_apply, he₂, he, Equiv.apply_symm_apply]⟩

/-- Having Cartan type {lean}`t`, expressed as a reindexing of matrices rather than entrywise. -/
lemma hasCartanType_iff_reindex (b : P.Base) (t : DynkinType) :
    HasCartanType P b t ↔
      ∃ e : b.support ≃ Fin t.rank, b.cartanMatrix.reindex e e = t.cartanMatrix := by
  refine exists_congr fun e ↦ ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · ext i j
    simpa using h (e.symm i) (e.symm j)
  · simpa using congrFun₂ h (e i) (e j)

/-- The rank of the Cartan type of a base is its number of simple roots. -/
lemma HasCartanType.card_support {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) :
    b.support.card = t.rank := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

/-- *An equivalence of root pairings preserves and reflects {name}`TauCeti.HasCartanType`.* No
characteristic-zero hypothesis is needed because {name}`TauCeti.HasCartanType` is defined using
Mathlib's chosen integer lifts ({name}`RootPairing.pairingIn` with values in {lean}`ℤ`), which
{lean}`e` reindexes via {name}`RootPairing.Base.map_equiv_cartanMatrixIn`. When
$`\mathbb{Z} \to R` is not injective, those chosen lifts need not recover the usual integral Cartan
matrix of a root system; in characteristic zero they do. -/
@[simp]
theorem hasCartanType_map_iff {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {P₂ : RootPairing ι₂ R M₂ N₂} [P₂.IsCrystallographic]
    {b : P.Base} {t : DynkinType} (e : P.Equiv P₂) :
    HasCartanType P₂ (b.map e) t ↔ HasCartanType P b t := by
  classical
  rw [hasCartanType_iff_reindex, hasCartanType_iff_reindex]
  dsimp only [RootPairing.Base.cartanMatrix]
  rw [b.map_equiv_cartanMatrixIn ℤ e]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨(b.supportMapEquiv e).trans f, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨(b.supportMapEquiv e).symm.trans f, ?_⟩⟩
  · rwa [← Equiv.trans_apply, Matrix.reindex_trans] at hf
  · rw [← Equiv.trans_apply, Matrix.reindex_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm,
      Equiv.refl_trans]
    exact hf

/-- *An equivalence of root pairings transports {name}`TauCeti.HasCartanType`.* Like
{name}`TauCeti.hasCartanType_map_iff`, this holds over any commutative ring for the predicate
defined via Mathlib's chosen integer lifts {name}`RootPairing.pairingIn` with values in {lean}`ℤ`,
which uniquely determine the integral Cartan matrix when $`\mathbb{Z} \to R` is injective. -/
theorem HasCartanType.map {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {P₂ : RootPairing ι₂ R M₂ N₂} [P₂.IsCrystallographic]
    {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) (e : P.Equiv P₂) :
    HasCartanType P₂ (b.map e) t :=
  (hasCartanType_map_iff e).mpr h

/-- *A base of Cartan type {lean}`t` is simply laced exactly when {lean}`t` is, or {lean}`t` has
rank at most one.* The second alternative adds only the degenerate types
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 0`,
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`B 1`,
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 0` and
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`C 1`: the remaining types of rank at most
one, namely {forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`A 0`,
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`A 1`,
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`D 0` and
{forward_lean (ns := TauCeti.DynkinType.IsSimplyLaced)}`D 1`, are simply laced already. -/
theorem HasCartanType.isSimplyLaced_iff {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) :
    b.cartanMatrix.IsSimplyLaced ↔ t.IsSimplyLaced ∨ t.rank ≤ 1 := by
  obtain ⟨e, he⟩ := (hasCartanType_iff_reindex b t).mp h
  rw [← DynkinType.isSimplyLaced_cartanMatrix_iff, ← he]
  simp

/-- *A base of valid Cartan type {lean}`t` is simply laced exactly when {lean}`t` is*, that is,
exactly when {lean}`t` is one of {name (full := TauCeti.DynkinType.A)}`A`,
{name (full := TauCeti.DynkinType.D)}`D`, $`E_6`, $`E_7`, $`E_8`. -/
theorem HasCartanType.isSimplyLaced_iff_of_valid {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) :
    b.cartanMatrix.IsSimplyLaced ↔ t.IsSimplyLaced := by
  obtain ⟨e, he⟩ := (hasCartanType_iff_reindex b t).mp h
  rw [← DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid ht, ← he]
  simp

end RootPairing

end TauCeti
