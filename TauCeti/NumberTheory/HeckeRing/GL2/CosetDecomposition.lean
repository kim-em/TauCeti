/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.CosetDecomposition
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`T_p` coset representatives at $`n = 2`

{module}`TauCeti.NumberTheory.HeckeRing.GLn.CosetDecomposition` indexes the upper-triangular coset
representatives by the bounded entry assignments
{forward_lean (ns := HeckeRing.GLn)}`UpperTriEntries n a`, a dependent function on the ordered index
pairs {forward_lean}`{ij : Fin n × Fin n // ij.1 < ij.2}`. At $`n = 2` there is exactly one such
pair, $`(0, 1)`, so an assignment carries a single coordinate and
{forward_lean (ns := HeckeRing.GLn)}`UpperTriEntries 2 a` is just
$`\operatorname{Fin}(a(1) / a(0))`.

This file records that identification, and its specialisation to {forward_lean}`a = ![1, p]`, where
the coordinate is an offset {forward_lean}`(b : Fin p)` and
{name (full := HeckeRing.GLn.upperTriGL)}`upperTriGL` runs over the classical
{forward_lean}`!![1, b; 0, p]`. It is the adapter between the general-$`n` decomposition and the
classical $`T_p` bookkeeping, which sums over $`b` directly: a sum over
{forward_lean (ns := HeckeRing.GLn)}`UpperTriEntries 2 ![1, p]` transfers along this equivalence
rather than being restated.

Alongside the upper-triangular family this file records the remaining representative,
{forward}`HeckeRing.GL2.scaleRep` $`p = \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}`, so that both
families and the two facts every slash argument needs of them — upper-triangularity and positive
determinant — sit together.

Nothing here involves a level or a congruence subgroup; the level-$`N` membership statements for
these representatives are in
{module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.UpperTriangularDelta0`.

## Main definitions

* {forward}`HeckeRing.GL2.uniqueIndexPair`: $`(0, 1)` is the only ordered index pair at $`n = 2`.
* {forward}`HeckeRing.GL2.upperTriEntriesEquiv`:
  {forward_lean (ns := HeckeRing.GLn)}`UpperTriEntries 2 a ≃ Fin (a 1 / a 0)`, for an arbitrary
  tuple $`a`.
* {forward}`HeckeRing.GL2.upperTriEntriesEquivFin`: its specialisation
  {forward_lean (ns := HeckeRing.GLn)}`UpperTriEntries 2 ![1, p] ≃ Fin p`.
* {forward}`HeckeRing.GL2.scaleRep`: the scaling representative {forward_lean}`!![p, 0; 0, 1]`, as
  {forward_lean (ns := HeckeRing.GLn)}`natDiagGL 2 ![p, 1]` — named for
  {name (scope := "TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale")}`TauCeti.scaleGL`, its
  image over $`\mathbb{R}`. "Diagonal" alone would not pin it down:
  {forward}`HeckeRing.GL2.upperTriRep` at $`p` and offset $`0` is {forward_lean}`!![1, 0; 0, p]`,
  diagonal with the entries the other way round.

## Main results

* {forward}`HeckeRing.GL2.upperTriEntriesEquiv_apply`,
  {forward (full := HeckeRing.GL2.upperTriEntriesEquiv_symm_apply_default)}`upperTriEntriesEquiv_symm_apply_default`:
  the equivalence reads off, and installs, the coordinate at the unique index pair.
* {forward}`HeckeRing.GL2.upperTriEntriesEquivFin_apply_val` and
  {forward (full := HeckeRing.GL2.upperTriEntriesEquivFin_symm_apply_default_val)}`upperTriEntriesEquivFin_symm_apply_default_val`:
  the same for {forward_lean}`a = ![1, p]`, as an identity of natural numbers — the two fibres
  {forward_lean}`Fin (![1, p] 1 / ![1, p] 0)` is {forward_lean}`Fin (p / 1)`, which {name}`finCongr`
  carries to {forward_lean}`Fin p` along $`p / 1 = p`.

* {forward}`HeckeRing.GL2.coe_upperTriRep`: the entrywise description of the representative:
  {forward_lean}`!![1, b; 0, p]`.
* {forward}`HeckeRing.GL2.upperTriRep_apply_one_zero`: the representatives are upper triangular —
  the hypothesis mathlib's
  {name (scope := "Mathlib.NumberTheory.ModularForms.BoundedAtCusp")}`UpperHalfPlane.IsBoundedAtImInfty.slash`
  asks for.
* {forward}`HeckeRing.GL2.upperTriRep_mul_upperTriRep`: the families at indices $`n` and $`m`
  multiply into the family at index $`n \cdot m`, along {name}`finProdFinEquiv`.
* {forward}`HeckeRing.GL2.det_upperTriRep_pos`: they have determinant $`p > 0`, which is what lets
  scalars pass through a slash by them without the $`\sigma` twist.

* {forward}`HeckeRing.GL2.scaleRep_def` and {forward}`HeckeRing.GL2.scaleRep_zero`: the defining
  equation and the junk branch, the route into the
  {name (full := HeckeRing.GLn.natDiagGL)}`natDiagGL` API.
* {forward}`HeckeRing.GL2.coe_scaleRep`: its entrywise description, for $`0 < p`.
* {forward}`HeckeRing.GL2.scaleRep_apply_one_zero` and
  {forward (full := HeckeRing.GL2.det_scaleRep_pos)}`det_scaleRep_pos`: it too is upper triangular
  and has positive determinant — both unconditionally in $`p`, since
  {name (full := HeckeRing.GLn.natDiagGL)}`natDiagGL`'s junk value is the identity.

## Provenance

No code is ported: the equivalence is a fact about this repository's own
{name (full := HeckeRing.GLn.UpperTriEntries)}`UpperTriEntries`. The "classical $`T_p` bookkeeping"
it adapts to is that of the AINTLIB LeanModularForms project (Chris Birkbeck, Apache-2.0), the file
HeckeT\_p.lean in its HeckeRIngs/GL2 directory at commit 2baa76f742bdb4fb8ee323fabba41203bd390e08,
whose the source's upper-triangular $`T_p` definition sums over {forward_lean}`b ∈ Finset.range p`
and whose the source's upper representative at offset $`b`,
$`\begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`, is
{name (full := HeckeRing.GLn.upperTriGL)}`upperTriGL` at $`n = 2`, {forward_lean}`a = ![1, p]`. This
file exists so that such a sum transfers onto the existing general-$`n` decomposition instead of
restating the index. {forward (full := HeckeRing.GL2.scaleRep)}`scaleRep` is the same file's lower
representative (line 52), the diagonal representative $`[[p, 0], [0, 1]]`, restated here as
{forward_lean (ns := HeckeRing.GLn)}`natDiagGL 2 ![p, 1]` rather than as a fresh matrix literal.

## References

* \[DS\] Diamond–Shurman, _A first course in modular forms_, Proposition 5.2.1 — the $`p + 1` left
  cosets of the double coset of $`\operatorname{diag}(1, p)` over $`\Gamma_0(N)`, the decomposition
  {forward (full := HeckeRing.GL2.scaleRep)}`scaleRep` completes.
-/

public section

namespace HeckeRing.GL2

open HeckeRing.GLn

variable (p : ℕ)

/-- At $`n = 2` there is exactly one ordered index pair, $`(0, 1)`, so {name}`UpperTriEntries` is a
function on a one-element type. -/
instance uniqueIndexPair : Unique {ij : Fin 2 × Fin 2 // ij.1 < ij.2} where
  default := ⟨(0, 1), by decide⟩
  uniq := by rintro ⟨ij, h⟩; apply Subtype.ext; revert h; revert ij; decide

@[simp]
lemma default_indexPair_val : (default : {ij : Fin 2 × Fin 2 // ij.1 < ij.2}).val = (0, 1) := rfl

/-- *An entry assignment at $`n = 2` is a single coordinate.* {lean}`UpperTriEntries 2 a` is a
dependent function on the ordered index pairs, and by {name}`uniqueIndexPair` there is only the pair
$`(0, 1)`; the fibre over it is {lean}`Fin (a 1 / a 0)`.

The fibre over {name}`default` reduces to the fibre over $`(0, 1)`, namely {lean}`Fin (a 1 / a 0)`,
because {name}`default` is the field of {name}`uniqueIndexPair`. The specialisation to
{forward_lean}`a = ![1, p]` is a separate matter: it leaves the bound $`p / 1`, and {name}`finCongr`
applied to a {tactic}`simp` proof transports along the _propositional_ equality $`p / 1 = p`. -/
def upperTriEntriesEquiv (a : Fin 2 → ℕ) : UpperTriEntries 2 a ≃ Fin (a 1 / a 0) :=
  Equiv.piUnique _

/-- The equivalence reads off the coordinate at the unique index pair. -/
@[simp]
lemma upperTriEntriesEquiv_apply {a : Fin 2 → ℕ} (B : UpperTriEntries 2 a) :
    upperTriEntriesEquiv a B = B default := (rfl)

/-- Its inverse installs a given coordinate at the unique index pair. -/
@[simp]
lemma upperTriEntriesEquiv_symm_apply_default {a : Fin 2 → ℕ} (b : Fin (a 1 / a 0)) :
    (upperTriEntriesEquiv a).symm b default = b := (rfl)

/-- *The classical index of the upper-triangular representatives.* For {forward_lean}`a = ![1, p]`
the entry assignments are just the offsets {forward_lean}`(b : Fin p)`, so {name}`upperTriGL` at
these entries runs over the familiar {forward_lean}`!![1, b; 0, p]`. -/
def upperTriEntriesEquivFin (p : ℕ) : UpperTriEntries 2 ![1, p] ≃ Fin p :=
  (upperTriEntriesEquiv _).trans (finCongr (by simp))

/-- At {forward_lean}`a = ![1, p]` the offset read off is the coordinate, as natural numbers: the
fibres {lean}`Fin (![1, p] 1 / ![1, p] 0)` is {lean}`Fin (p / 1)`, carried to {lean}`Fin p` by
{name}`finCongr`. -/
@[simp]
lemma upperTriEntriesEquivFin_apply_val {p : ℕ} (B : UpperTriEntries 2 ![1, p]) :
    (upperTriEntriesEquivFin p B : ℕ) = (B default : ℕ) := (rfl)

/-- At {forward_lean}`a = ![1, p]` the coordinate installed is the offset, as natural numbers. -/
@[simp]
lemma upperTriEntriesEquivFin_symm_apply_default_val {p : ℕ} (b : Fin p) :
    (((upperTriEntriesEquivFin p).symm b default : ℕ)) = (b : ℕ) := (rfl)

/-- The {lean}`b`-th upper-triangular representative {forward_lean}`!![1, b; 0, p]`, as an element
of this repository's general-$`n` family at {forward_lean}`a = ![1, p]`. -/
noncomputable def upperTriRep (b : Fin p) : GL (Fin 2) ℚ :=
  upperTriGL ((upperTriEntriesEquivFin p).symm b)

/-- The matrix of {lean}`upperTriRep p b` is {forward_lean}`!![1, b; 0, p]`. -/
@[simp] lemma coe_upperTriRep (b : Fin p) :
    (↑(upperTriRep p b) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![1, (b : ℚ); 0, (p : ℚ)] := by
  have ha : ∀ i : Fin 2, 0 < ![1, p] i := fun i ↦ by fin_cases i <;> simp [b.pos]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [upperTriRep, ha]
  · have hlt : (0 : Fin 2) < 1 := by decide
    have heq := upperTriGL_apply_lt ((upperTriEntriesEquivFin p).symm b) hlt
    have hdef : (⟨(0, 1), hlt⟩ : {ij : Fin 2 × Fin 2 // ij.1 < ij.2}) = default := Subtype.ext rfl
    rw [hdef, upperTriEntriesEquivFin_symm_apply_default_val b] at heq
    exact heq.trans (by simp)
  · simp [upperTriRep]
  · simp [upperTriRep, ha]

/-- The unique upper-triangular representative at index one is the identity matrix. -/
@[simp] lemma upperTriRep_one (b : Fin 1) : upperTriRep 1 b = 1 := by
  apply Units.ext
  rw [coe_upperTriRep]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- *The representatives are upper triangular* — the hypothesis mathlib's
{name (scope := "Mathlib.NumberTheory.ModularForms.BoundedAtCusp")}`UpperHalfPlane.IsBoundedAtImInfty.slash`
asks for. At $`n = 2` this is the $`(1, 0)` entry of {name}`upperTriGL_apply_eq_zero_of_lt`. -/
@[simp] lemma upperTriRep_apply_one_zero (b : Fin p) :
    (↑(upperTriRep p b) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
  upperTriGL_apply_eq_zero_of_lt _ (by decide)

/-- *The upper-triangular representatives compose.* The product of the representative at offset
{lean}`b'` of index {lean}`n` with the one at offset {lean}`b` of index {lean}`m` is again a
representative,

$`\begin{pmatrix} 1 & b' \\ 0 & n \end{pmatrix} \begin{pmatrix} 1 & b \\ 0 & m \end{pmatrix} = \begin{pmatrix} 1 & b + m \cdot b' \\ 0 & n \cdot m \end{pmatrix}`,

at index $`n \cdot m` and at the offset {lean}`finProdFinEquiv (b', b)`, which is exactly
$`b + m \cdot b'`.

Since {name}`finProdFinEquiv` is a bijection, the $`n \cdot m` representatives are enumerated once
each by the pairs, which is what makes the slash sums over these families multiply. -/
lemma upperTriRep_mul_upperTriRep {n m : ℕ} (b' : Fin n) (b : Fin m) :
    upperTriRep n b' * upperTriRep m b = upperTriRep (n * m) (finProdFinEquiv (b', b)) := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_upperTriRep, coe_upperTriRep, coe_upperTriRep, Matrix.mul_fin_two]
  have hval : ((finProdFinEquiv (b', b) : Fin (n * m)) : ℕ) = (b : ℕ) + m * (b' : ℕ) :=
    finProdFinEquiv_apply_val (b', b)
  rw [hval]
  congrm !![?_, ?_; ?_, ?_] <;> push_cast <;> ring1

/-- The representatives have positive determinant:
$`\det \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix} = p > 0`. -/
lemma det_upperTriRep_pos (b : Fin p) :
    0 < (↑(upperTriRep p b) : Matrix (Fin 2) (Fin 2) ℚ).det := by
  have hdiag : (0 : ℚ) < (↑(natDiagGL 2 ![1, p]) : Matrix (Fin 2) (Fin 2) ℚ).det :=
    natDiagGL_det_pos 2 ![1, p]
  have hunit := RingHom.map_det (Int.castRingHom ℚ)
    (unitriMat ((upperTriEntriesEquivFin p).symm b))
  rw [det_unitriMat] at hunit
  have hunit' : ((unitriMat ((upperTriEntriesEquivFin p).symm b)).map
      (Int.cast : ℤ → ℚ)).det = 1 := by simpa using hunit.symm
  rw [upperTriRep, upperTriGL_def, Units.val_mul, Matrix.det_mul]
  simpa [hunit'] using hdiag

/-- *The scaling representative* {lean}`!![p, 0; 0, 1]`, as {lean}`natDiagGL 2 ![p, 1]`. That
entrywise description needs $`0 < p`, which is why {forward}`coe_scaleRep` carries the hypothesis:
at $`p = 0` the positivity condition fails and {name}`natDiagGL` returns its junk value $`1`
({name}`natDiagGL_of_not_pos`).

For a *prime* $`p \nmid N`, over $`\Gamma_0(N)` and with trivial character, the double coset of
$`\operatorname{diag}(1, p)` has $`p + 1` left cosets: the {lean}`p` upper-triangular ones
{forward_lean}`upperTriRep p b` and this one. Both qualifiers are load-bearing. With nebentypus
$`\chi` the last term acquires a factor $`\chi(p)`, and over $`\Gamma_1(N)` the untwisted matrix is
not a coset representative at all — it is one only up to a $`\Gamma_0(N)` twist, which is exactly
what supplies the $`\chi(p)` in the recurrence.

The $`p + 1` count is specific to prime {lean}`p`; this definition is well formed for every
{lean}`p` and claims no coset decomposition in general.

Over $`\mathbb{R}` the same matrix is
{name (scope := "TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale")}`TauCeti.scaleGL` $`p`
({module -checked}`TauCeti.NumberTheory.ModularForms.Degeneracy`), where slashing by it is, up to
the scalar $`p^{k - 1}`, the level-raising operator $`V_p`. No declaration yet connects the two, so
{name (scope := "TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale")}`TauCeti.denom_scaleGL`
and
{name (scope := "TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale")}`TauCeti.coe_scaleGL_smul`
are _not_ reachable from this name; the bridge belongs with the first consumer that needs the
analytic facts.

It is diagonal, hence upper triangular, so it satisfies the same $`(1, 0) = 0` hypothesis that
mathlib's
{name (scope := "Mathlib.NumberTheory.ModularForms.BoundedAtCusp")}`UpperHalfPlane.IsBoundedAtImInfty.slash`
asks for, for every {lean}`p`. -/
noncomputable def scaleRep : GL (Fin 2) ℚ :=
  natDiagGL 2 ![p, 1]

/-- The defining equation. The body is not exported, so this is what routes {name}`scaleRep` into
the {name}`natDiagGL` API — {name}`natDiagGL_det`, and the $`\Delta_0(N)` membership
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Coset")}`HeckeRing.GL2.natDiagGL_mem_Delta0_of_coprime`
that the coprime branch needs. -/
lemma scaleRep_def : scaleRep p = natDiagGL 2 ![p, 1] := (rfl)

/-- The junk branch: at $`p = 0` the positivity condition fails and {name}`natDiagGL` returns $`1`.
-/
@[simp] lemma scaleRep_zero : scaleRep 0 = 1 := by
  have ha : ¬ ∀ i : Fin 2, 0 < ![0, 1] i := fun h ↦ absurd (h 0) (by simp)
  rw [scaleRep_def, natDiagGL_of_not_pos 2 ha]

/-- The matrix of {lean}`scaleRep p` is {lean}`!![p, 0; 0, 1]`, for $`0 < p`. -/
@[simp] lemma coe_scaleRep (hp : 0 < p) :
    (↑(scaleRep p) : Matrix (Fin 2) (Fin 2) ℚ) = !![(p : ℚ), 0; 0, 1] := by
  have ha : ∀ i : Fin 2, 0 < ![p, 1] i := fun i ↦ by fin_cases i <;> simp [hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleRep, natDiagGL_coe 2 ![p, 1] ha]

/-- *The remaining representative is upper triangular too*: its $`(1, 0)` entry vanishes, which is
the hypothesis
{name (scope := "Mathlib.NumberTheory.ModularForms.BoundedAtCusp")}`UpperHalfPlane.IsBoundedAtImInfty.slash`
asks for. For every {lean}`p`, $`p = 0` included. -/
@[simp] lemma scaleRep_apply_one_zero :
    (↑(scaleRep p) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by
  by_cases hp : 0 < p
  · simp [coe_scaleRep p hp]
  · have ha : ¬ ∀ i : Fin 2, 0 < ![p, 1] i := fun h ↦ hp (by simpa using h 0)
    simp [scaleRep, natDiagGL_of_not_pos 2 ha]

/-- $`\det(\operatorname{scaleRep}(p)) > 0`, for every {lean}`p` — including $`p = 0`, where
{lean}`scaleRep 0 = 1`. -/
lemma det_scaleRep_pos :
    0 < (↑(scaleRep p) : Matrix (Fin 2) (Fin 2) ℚ).det :=
  ((mem_posDetInt_iff 2).mp (natDiagGL_mem_posDetInt 2 ![p, 1])).2

end HeckeRing.GL2

end
