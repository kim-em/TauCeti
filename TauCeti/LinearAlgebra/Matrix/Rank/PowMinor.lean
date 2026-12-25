/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Minors of the matrix of the first powers of a matrix

For a square matrix $`y` with entries in a commutative ring $`R` and a natural number $`m`,
{forward}`Matrix.powRows` applied to $`y` and $`m` is the matrix with rows indexed by
{forward_lean}`Fin m` and columns indexed by $`N \times N` whose row $`j` lists the entries of
$`y^j`. For {forward_lean (ns := Matrix)}`a : Fin m → N × N`, {forward}`Matrix.powMinor` applied to
$`y`, $`m` and $`a` is its $`m \times m` minor in the columns $`a`. The vanishing of all these
minors is a polynomial condition on the entries of $`y`.

## Main results

* {forward}`Matrix.powMinor_map`: the minors commute with ring homomorphisms applied to the entries.
* {forward}`Matrix.eval_powMinor_mvPolynomialX`: {name}`Matrix.powMinor` applied to $`y`, $`m` and
  $`a` is the evaluation at the entries of $`y` of the minor of the generic matrix
  {name}`Matrix.mvPolynomialX`.
* {forward}`Matrix.aeval_powMinor_mvPolynomialX_mul`: evaluating the minor of
  {name}`Matrix.mvPolynomialX` times $`B` at the entries of $`A` gives the minor of $`A \cdot B`.
* {forward}`Matrix.linearIndependent_powRows_row_iff`: the rows of {forward}`Matrix.powRows` applied
  to $`y` and $`m` are linearly independent if and only if $`1, y, \ldots, y^{m - 1}` are.
* {forward}`Matrix.forall_powMinor_eq_zero_iff`: over an integral domain, all minors
  {name}`Matrix.powMinor` applied to $`y`, $`m` and $`a` vanish if and only if
  $`1, y, \ldots, y^{m - 1}` are linearly dependent.
* {forward}`Matrix.powMinor_eq_zero_of_aeval_eq_zero`: over an integral domain, a nonzero polynomial
  of degree less than $`m` with root $`y` makes every {name}`Matrix.powMinor` applied to $`y`, $`m`
  and $`a` vanish.
* {forward}`Matrix.charpoly_eq_of_aeval_eq_zero_of_powMinor_ne_zero`: over an integral domain, a
  monic polynomial of degree {name}`Fintype.card` of $`N` with root $`y` is the characteristic
  polynomial {name}`Matrix.charpoly` of $`y` as soon as one minor {forward}`Matrix.powMinor` applied
  to $`y`, {name}`Fintype.card` of $`N`, and $`a` is nonzero.
* {forward}`Matrix.not_injective_comp_of_forall_powMinor_diagonal_eq_zero`: over an integral domain,
  if all minors {name}`Matrix.powMinor` applied to {name}`Matrix.diagonal` of $`d`, $`m` and $`a`
  vanish, then $`d` takes fewer than $`m` distinct values.
* {forward}`Matrix.exists_eq_of_forall_powMinor_diagonal_eq_zero`: over an integral domain, if all
  minors {name}`Matrix.powMinor` applied to {name}`Matrix.diagonal` of $`d`, $`m + 1` and $`a`
  vanish and $`d` takes $`m` distinct values $`d(l(i))`, then every value of $`d` is one of them.

## Provenance

{forward}`Matrix.powMinor` and {forward}`Matrix.powMinor_map` are adapted from the source's
definition of these minors and its lemma on mapping the minors by ring homomorphisms in the file
KillingPolynomials under grh/src/Lib/GaloisRep of [grh-lean](https://github.com/lsernau/grh-lean)
({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic, PBC). The passage
between minors and linear dependence uses the source's lemma relating vanishing determinants to
linear dependence over a field there; here it uses
{name}`Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero` over an integral domain.

{forward}`Matrix.powMinor_eq_zero_of_aeval_eq_zero`,
{forward}`Matrix.charpoly_eq_of_aeval_eq_zero_of_powMinor_ne_zero` and
{forward}`Matrix.not_injective_comp_of_forall_powMinor_diagonal_eq_zero` are ported from the
community Riemann Hypothesis repository
({url}`https://github.com/leanprover-community/riemann-hypothesis` at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
[grh-lean](https://github.com/lsernau/grh-lean)), file
[src/Lib/GaloisRep/KillingPolynomials.lean][KillingPolynomials] (the source's lemma on minors
vanishing at a root of low degree, its lemma identifying the characteristic polynomial, the source's
lemma on vanishing diagonal minors). There they are stated for the image of a matrix under an
algebra map between fields, and the last one for diagonal matrices of Laurent monomials.
{forward}`Matrix.exists_eq_of_forall_powMinor_diagonal_eq_zero` is the form of the source's lemma on
vanishing diagonal minors for any diagonal matrix over a domain, and
{forward}`Matrix.aeval_powMinor_mvPolynomialX_mul` adapts the source's lemma on evaluating the
mapped generic matrix.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[KillingPolynomials]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/GaloisRep/KillingPolynomials.lean
-/

public section

namespace Matrix

variable {N R S : Type*} [Fintype N] [DecidableEq N]

section Semiring

variable [Semiring R] [Semiring S]

/-- The matrix with rows indexed by {lean}`Fin m` and columns indexed by $`N \times N` whose row
$`j` lists the entries of $`y^j`. Its $`m \times m` minors obtained by keeping every row and
selecting the columns $`a` are the minors {name}`Matrix.powMinor` applied to $`y`, $`m` and $`a`. -/
noncomputable def powRows (y : Matrix N N R) (m : ℕ) : Matrix (Fin m) (N × N) R :=
  of fun j p ↦ (y ^ (j : ℕ)) p.1 p.2

/-- The entry of {lean}`powRows y m` at $`(j, p)` is the entry of $`y^j` at {lean}`p`. -/
@[simp]
theorem powRows_apply (y : Matrix N N R) (m : ℕ) (j : Fin m) (p : N × N) :
    y.powRows m j p = (y ^ (j : ℕ)) p.1 p.2 := by
  rw [powRows, of_apply]

/-- The matrix {name}`powRows` commutes with a ring homomorphism applied to the entries. -/
theorem powRows_map (y : Matrix N N R) (f : R →+* S) (m : ℕ) :
    (y.map f).powRows m = (y.powRows m).map f := by
  ext j p
  simp [← y.map_pow f]

/-- The rows of {lean}`powRows y m` are linearly independent if and only if the matrices $`y^j` for
$`j < m` are. -/
theorem linearIndependent_powRows_row_iff (y : Matrix N N R) (m : ℕ) :
    LinearIndependent R (y.powRows m).row ↔ LinearIndependent R fun j : Fin m ↦ y ^ (j : ℕ) := by
  -- Row `j` of `powRows y m` is the image of `y ^ j` under the linear equivalence `e`.
  let e : Matrix N N R ≃ₗ[R] (N × N → R) :=
    (ofLinearEquiv R).symm ≪≫ₗ (LinearEquiv.curry R R N N).symm
  have h_row : (y.powRows m).row = e ∘ fun j : Fin m ↦ y ^ (j : ℕ) := by
    ext j p
    simp [e, LinearEquiv.coe_curry_symm, Function.uncurry_def, row_apply]
  rw [h_row]
  exact e.toLinearMap.linearIndependent_iff_of_injOn e.injective.injOn

end Semiring

variable [CommRing R] [CommRing S]

/-- The $`m \times m` minor of {lean}`powRows y m` in the columns {lean}`a`: its entry at $`(j, i)`
is the entry of $`y^j` at the position $`a(i)`. -/
noncomputable def powMinor (y : Matrix N N R) (m : ℕ) (a : Fin m → N × N) : R :=
  ((y.powRows m).submatrix id a).det

/-- The minor {lean}`powMinor y m a` is the determinant of the submatrix of {lean}`powRows y m` in
the columns {lean}`a`. -/
theorem powMinor_def (y : Matrix N N R) (m : ℕ) (a : Fin m → N × N) :
    y.powMinor m a = ((y.powRows m).submatrix id a).det := by
  rw [powMinor]

/-- The minors {name}`powMinor` commute with a ring homomorphism applied to the entries. -/
@[simp]
theorem powMinor_map (y : Matrix N N R) (f : R →+* S) (m : ℕ) (a : Fin m → N × N) :
    (y.map f).powMinor m a = f (y.powMinor m a) := by
  rw [powMinor_def, powMinor_def, powRows_map, submatrix_map, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- Evaluating at the entries of {lean}`y` the minor {name}`powMinor` of the generic matrix
{name}`Matrix.mvPolynomialX`, whose entry at $`p` is the variable {name}`MvPolynomial.X` $`p`, gives
{lean}`y.powMinor m a`. -/
theorem eval_powMinor_mvPolynomialX (y : Matrix N N R) (m : ℕ) (a : Fin m → N × N) :
    MvPolynomial.eval (fun p : N × N ↦ y p.1 p.2) ((mvPolynomialX N N R).powMinor m a) =
      y.powMinor m a := by
  rw [← powMinor_map]
  congr 1
  exact mvPolynomialX_map_eval₂ (RingHom.id R) y

/-- Evaluating at the entries of {lean}`A` the minor of {name}`Matrix.mvPolynomialX` times $`B`
gives the minor of $`A \cdot B`. -/
theorem aeval_powMinor_mvPolynomialX_mul [Algebra R S] (A : Matrix N N S) (B : Matrix N N R)
    (m : ℕ) (a : Fin m → N × N) :
    MvPolynomial.aeval (Function.uncurry A)
        ((mvPolynomialX N N R * B.map MvPolynomial.C).powMinor m a) =
      (A * B.map (algebraMap R S)).powMinor m a := by
  rw [← AlgHom.coe_toRingHom, ← powMinor_map, Matrix.map_mul, Matrix.map_map]
  congr 2
  · exact mvPolynomialX_map_eval₂ (algebraMap R S) A
  · ext; simp

/-- Over an integral domain, all minors {name}`Matrix.powMinor` applied to $`y`, $`m` and $`a`
vanish if and only if the matrices $`y^j` for $`j < m` are linearly dependent. -/
theorem forall_powMinor_eq_zero_iff [IsDomain R] {y : Matrix N N R} {m : ℕ} :
    (∀ a : Fin m → N × N, y.powMinor m a = 0) ↔
      ¬LinearIndependent R fun j : Fin m ↦ y ^ (j : ℕ) := by
  rw [← linearIndependent_powRows_row_iff, linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  push Not
  refine ⟨fun h e ↦ by rw [← powMinor_def]; exact h e, fun h a ↦ ?_⟩
  rw [powMinor_def]
  by_cases ha : Function.Injective a
  · exact h ⟨a, ha⟩
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
      simpa [Function.Injective] using ha
    exact det_zero_of_column_eq hne fun k ↦ by simp [hij]


/-- Over an integral domain, if a nonzero polynomial {lean}`p` of degree less than {lean}`m` has the
matrix {lean}`y` as a root, then every minor {lean}`powMinor y m a` vanishes. -/
theorem powMinor_eq_zero_of_aeval_eq_zero [IsDomain R] {y : Matrix N N R} {p : Polynomial R}
    {m : ℕ} (hp : p ≠ 0) (h_root : Polynomial.aeval y p = 0) (h_deg : p.natDegree < m)
    (a : Fin m → N × N) : y.powMinor m a = 0 := by
  have h_sum : ∑ i : Fin m, p.coeff i • y ^ (i : ℕ) = 0 := by
    have h_range := Polynomial.aeval_eq_sum_range' h_deg y
    rw [h_root] at h_range
    rw [h_range, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ p.coeff i • y ^ i) m]
  have h_coeff : p.coeff (⟨p.natDegree, h_deg⟩ : Fin m) ≠ 0 := by
    simpa using hp
  have := (Fintype.not_linearIndependent_iff (R := R) (v := fun j : Fin m ↦ y ^ (j : ℕ))).mpr
    ⟨fun i ↦ p.coeff i, h_sum, _, h_coeff⟩
  exact forall_powMinor_eq_zero_iff.mpr this a

/-- Over an integral domain, a monic polynomial {lean}`P` of degree {lean}`Fintype.card N` with the
matrix {lean}`y` as a root is the characteristic polynomial of {lean}`y`, provided some minor
{lean}`powMinor y (Fintype.card N) a` is nonzero. -/
theorem charpoly_eq_of_aeval_eq_zero_of_powMinor_ne_zero [IsDomain R] {y : Matrix N N R}
    {P : Polynomial R} (hP : P.IsMonicOfDegree (Fintype.card N))
    (h_root : Polynomial.aeval y P = 0) {a : Fin (Fintype.card N) → N × N}
    (h_minor : y.powMinor (Fintype.card N) a ≠ 0) : y.charpoly = P := by
  have h_char : y.charpoly.IsMonicOfDegree (Fintype.card N) :=
    ⟨y.charpoly_natDegree_eq_dim, y.charpoly_monic⟩
  rcases eq_or_ne (Fintype.card N) 0 with h_zero | h_ne
  · rw [h_zero, Polynomial.isMonicOfDegree_zero_iff] at h_char hP
    rw [h_char, hP]
  by_contra hne
  have h_sub_root : Polynomial.aeval y (y.charpoly - P) = 0 := by
    rw [map_sub, aeval_self_charpoly, h_root, sub_zero]
  exact h_minor (powMinor_eq_zero_of_aeval_eq_zero (sub_ne_zero.mpr hne) h_sub_root
    (h_char.natDegree_sub_lt h_ne hP) a)

/-- Over an integral domain, if every minor {name}`Matrix.powMinor` applied to
{name}`Matrix.diagonal` of $`d`, $`m` and $`a` vanishes, then {lean}`d` takes fewer than {lean}`m`
distinct values: no family {lean}`j : Fin m → N` has $`d \circ j` injective. -/
theorem not_injective_comp_of_forall_powMinor_diagonal_eq_zero [IsDomain R] {d : N → R} {m : ℕ}
    (h : ∀ a : Fin m → N × N, (diagonal d).powMinor m a = 0) (j : Fin m → N) :
    ¬Function.Injective (d ∘ j) := by
  rw [← det_vandermonde_ne_zero_iff, not_not, ← det_transpose, ← h fun i ↦ (j i, j i),
    powMinor_def]
  congr 1
  ext r i
  simp [diagonal_pow, vandermonde_apply]

/-- Over an integral domain, if every minor {name}`Matrix.powMinor` applied to
{name}`Matrix.diagonal` of $`d`, $`m + 1` and $`a` vanishes and the values $`d(l(i))`, $`i` in
{lean}`Fin m`, are distinct, then every value of {lean}`d` is one of them. -/
theorem exists_eq_of_forall_powMinor_diagonal_eq_zero [IsDomain R] {d : N → R} {m : ℕ}
    (h : ∀ a : Fin (m + 1) → N × N, (diagonal d).powMinor (m + 1) a = 0) {l : Fin m → N}
    (hl : Function.Injective (d ∘ l)) (j : N) : ∃ i, d (l i) = d j := by
  by_contra! hj
  refine not_injective_comp_of_forall_powMinor_diagonal_eq_zero h (Fin.cons j l) ?_
  rw [Fin.comp_cons, Fin.cons_injective_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ hj i hi, hl⟩

end Matrix
