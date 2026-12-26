/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Stability of the symmetric polynomials of a fixed degree

Setting the last of $`d + 1` variables to zero sends the Schur polynomial of a partition in $`d + 1`
variables to its Schur polynomial in $`d` variables ({forward}`TauCeti.aeval_snoc_zero_schurPoly`,
the partition-indexed form of {name}`TauCeti.aeval_snoc_zero_diagramSchurPoly`). Since symmetric
polynomials are quasisymmetric, and a quasisymmetric polynomial of total degree at most $`d` in
$`d + 1` variables is determined by its value at $`x_d = 0`
({name}`MvPolynomial.IsQuasisymmetric.eq_of_aeval_snoc_zero_eq`), this specialization is injective
on the symmetric polynomials of degree $`n` as long as $`n \le d`
({forward}`TauCeti.injOn_aeval_snoc_zero_symmetricHomogeneousSubmodule`).

## Main results

* {forward}`TauCeti.aeval_snoc_zero_schurPoly`: the Schur polynomials are stable under setting the
  last variable to zero.
* {forward}`TauCeti.injOn_aeval_snoc_zero_symmetricHomogeneousSubmodule`: for $`n \le d`, setting
  the last of $`d + 1` variables to zero is injective on the symmetric polynomials of degree $`n`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Sections 2 and 3: the restriction $`\Lambda^n_{d+1} \to \Lambda^n_d` is an isomorphism for
  $`d \ge n`.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R : Type*} {n : ℕ}

/-- The Schur polynomial of a partition in $`d + 1` variables becomes the Schur polynomial in
{lean}`d` variables once the last variable is set to zero.

Not a {tactic}`simp` lemma: {tactic}`simp` rewrites {name}`aeval` to {name}`bind₁` by
{name}`MvPolynomial.aeval_eq_bind₁`, so this left-hand side is not in {tactic}`simp`-normal form. -/
theorem aeval_snoc_zero_schurPoly [CommSemiring R] (d : ℕ) (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (schurPoly (Fin (d + 1)) R μ) =
      schurPoly (Fin d) R μ := by
  rw [schurPoly_eq_rename, schurPoly_eq_rename, rename_diagramSchurPoly, rename_diagramSchurPoly,
    aeval_snoc_zero_diagramSchurPoly]

/-- *Stability in degree {lean}`n`*: as long as $`n \le d`, setting the last of $`d + 1` variables
to zero loses no information about a symmetric polynomial of degree {lean}`n`. Symmetric polynomials
are quasisymmetric, and a quasisymmetric polynomial of total degree at most {lean}`d` is determined
by its value at $`x_d = 0`. For $`d < n` this fails: $`s_{(1,1)}` vanishes in one variable. -/
theorem injOn_aeval_snoc_zero_symmetricHomogeneousSubmodule [CommSemiring R] {d : ℕ}
    (hn : n ≤ d) :
    Set.InjOn (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0))
      (symmetricHomogeneousSubmodule (Fin (d + 1)) R n : Set (MvPolynomial (Fin (d + 1)) R)) :=
  fun _ hp _ hq =>
    (mem_symmetricHomogeneousSubmodule.mp hp).1.isQuasisymmetric.eq_of_aeval_snoc_zero_eq
      (mem_symmetricHomogeneousSubmodule.mp hq).1.isQuasisymmetric
      ((mem_symmetricHomogeneousSubmodule.mp hp).2.totalDegree_le.trans hn)
      ((mem_symmetricHomogeneousSubmodule.mp hq).2.totalDegree_le.trans hn)

end TauCeti
