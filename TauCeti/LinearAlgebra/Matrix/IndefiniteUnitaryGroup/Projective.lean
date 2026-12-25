/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut.Charpoly
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective indefinite unitary group $`PU(p, q)` and its conjugation representation

The *projective indefinite unitary group* $`PU(p, q)` is the quotient of the indefinite unitary
group $`U(p, q)` ({name}`TauCeti.Matrix.indefiniteUnitaryGroup`) by its centre. Over a field of
characteristic zero the centre is the group of unit scalars
({name}`TauCeti.Matrix.indefiniteUnitaryGroup.center_eq_range_scalarHom`), so $`PU(p, q)` is
$`U(p, q) / U(1)`. For {forward_lean}`p = Fin 1` and {forward_lean}`q = Fin n` over $`\mathbb{C}`
this is the group $`PU(1, n)` of holomorphic isometries of complex hyperbolic $`n`-space.

Conjugation $`X \mapsto g X g^{-1}` by a lift $`g \in U(p, q)` defines the *conjugation
representation* $`\operatorname{Ad}`, a monoid homomorphism from $`PU(p, q)` to
$`\operatorname{Aut}(M_{p \oplus q}(K))`, on the matrix algebra; it does not depend on the lift
since scalars act trivially, and it is injective: an element of $`U(p, q)` whose conjugation is
trivial is central in the general linear group, hence central in $`U(p, q)`
({name}`TauCeti.Matrix.indefiniteUnitaryGroup.center_eq_comap_center`). It is the representation
through which neat subgroups of $`PU(1, n)` are defined, by the eigenvalues of
$`\operatorname{Ad}(\gamma)`. Over an algebraically closed field such as $`\mathbb{C}`, these
eigenvalues, with multiplicity, are the ratios $`\lambda_i / \lambda_j` of the eigenvalues
$`\lambda_0, \ldots` of a lift of $`\gamma` to $`U(p, q)`. The topological statements about
$`\operatorname{Ad}` over $`\mathbb{R}` and $`\mathbb{C}` (it is a closed embedding) are in
{module -checked}`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Projective`.

## Main definitions

* {forward}`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup` of $`p`, $`q` and $`R`: the quotient
  $`PU(p, q)` of $`U(p, q)` by its centre.
* {forward}`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.innerAut`: the conjugation
  representation a monoid homomorphism from $`PU(p, q)` to the group of $`K`-algebra automorphisms
  of $`M_{p \oplus q}(K)`.

## Main results

* {forward}`TauCeti.Matrix.indefiniteUnitaryGroup.ker_innerAut_comp_subtype`: the kernel of
  conjugation restricted to $`U(p, q)` is the centre of $`U(p, q)`.
* {forward}`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.innerAut_injective`: the conjugation
  representation of $`PU(p, q)` is faithful.
* {forward}`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.charpoly_innerAut_mk`: when the
  characteristic polynomial of $`g` splits, that of $`\operatorname{Ad}` of the class of $`g` is
  $`\prod (X - \lambda / \mu)` over ordered pairs of eigenvalues of $`g`.

## References

* W. M. Goldman, _Complex Hyperbolic Geometry_, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
* G. Baldi and E. Ullmo, _Special subvarieties of non-arithmetic ball quotients and Hodge theory_,
  Ann. of Math. 197 (2023), Section 2, for $`PU(1, n)` as the quotient of $`U(1, n)` by the unit
  scalars.
-/

public section

open Matrix Polynomial

namespace TauCeti

namespace Matrix

variable (p q R : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [CommRing R]
  [StarRing R]

/-- The *projective indefinite unitary group* $`PU(p, q)`: the quotient of the indefinite unitary
group $`U(p, q)` by its centre, which over a field of characteristic zero is the group of unit
scalars ({name}`TauCeti.Matrix.indefiniteUnitaryGroup.center_eq_range_scalarHom`). For $`U(1, n)`
over $`\mathbb{C}` this is $`PU(1, n)`, the holomorphic isometry group of complex hyperbolic
$`n`-space. -/
abbrev ProjectiveIndefiniteUnitaryGroup :=
  indefiniteUnitaryGroup p q R ⧸ Subgroup.center (indefiniteUnitaryGroup p q R)

variable {p q} {K : Type*} [Field K] [StarRing K] [CharZero K]

/-- Over a field of characteristic zero, the kernel of conjugation $`X \mapsto g X g^{-1}`
restricted to $`U(p, q)` is the centre of $`U(p, q)`. -/
theorem indefiniteUnitaryGroup.ker_innerAut_comp_subtype :
    (GeneralLinearGroup.innerAut.comp (indefiniteUnitaryGroup p q K).subtype).ker =
      Subgroup.center (indefiniteUnitaryGroup p q K) := by
  rw [← MonoidHom.comap_ker, GeneralLinearGroup.ker_innerAut,
    indefiniteUnitaryGroup.center_eq_comap_center]

namespace ProjectiveIndefiniteUnitaryGroup

/-- The *conjugation representation* $`\operatorname{Ad}` of $`PU(p, q)` on the matrix algebra: the
class of $`g \in U(p, q)` acts by the algebra automorphism $`X \mapsto g X g^{-1}`
({name}`Matrix.GeneralLinearGroup.innerAut`), which does not depend on the lift $`g` because central
elements of $`U(p, q)` are scalars. It is injective ({forward}`innerAut_injective`). -/
noncomputable def innerAut :
    ProjectiveIndefiniteUnitaryGroup p q K →*
      (Matrix (p ⊕ q) (p ⊕ q) K ≃ₐ[K] Matrix (p ⊕ q) (p ⊕ q) K) :=
  QuotientGroup.lift _ (GeneralLinearGroup.innerAut.comp (indefiniteUnitaryGroup p q K).subtype)
    indefiniteUnitaryGroup.ker_innerAut_comp_subtype.ge

/-- The conjugation representation of $`PU(p, q)` on the class of $`g \in U(p, q)` is conjugation by
{lean}`g`. -/
@[simp]
theorem innerAut_mk (g : indefiniteUnitaryGroup p q K) :
    innerAut (g : ProjectiveIndefiniteUnitaryGroup p q K) =
      GeneralLinearGroup.innerAut (g : GL (p ⊕ q) K) := by
  simp [innerAut]

/-- *The conjugation representation of $`PU(p, q)` is faithful*: an element of $`U(p, q)` acting
trivially by conjugation on the matrix algebra is central in the general linear group, hence
central in $`U(p, q)`, hence trivial in $`PU(p, q)`. -/
theorem innerAut_injective : Function.Injective (innerAut (p := p) (q := q) (K := K)) :=
  (QuotientGroup.injective_lift_iff _ _ _).2
    indefiniteUnitaryGroup.ker_innerAut_comp_subtype.symm

/-- *The spectrum of the conjugation representation.* If the characteristic polynomial of
$`g \in U(p, q)` splits, for instance over an algebraically closed field, the characteristic
polynomial of $`\operatorname{Ad}` of the class of {lean}`g` is the product of the
$`X - C(\lambda / \mu)` over all ordered pairs of eigenvalues $`\lambda`, $`\mu` of {lean}`g`,
counted with multiplicity: the eigenvalues of $`\operatorname{Ad}([g])` are the $`(|p| + |q|)^2`
ratios of eigenvalues of a lift. -/
theorem charpoly_innerAut_mk (g : indefiniteUnitaryGroup p q K)
    (hg : ((g : GL (p ⊕ q) K) : Matrix (p ⊕ q) (p ⊕ q) K).charpoly.Splits) :
    (innerAut (g : ProjectiveIndefiniteUnitaryGroup p q K)).toLinearMap.charpoly =
      (((((g : GL (p ⊕ q) K) : Matrix (p ⊕ q) (p ⊕ q) K).charpoly.roots ×ˢ
        ((g : GL (p ⊕ q) K) : Matrix (p ⊕ q) (p ⊕ q) K).charpoly.roots).map
          fun x ↦ x.1 / x.2).map (X - C ·)).prod := by
  rw [innerAut_mk]
  exact GeneralLinearGroup.charpoly_innerAut_of_splits hg

end ProjectiveIndefiniteUnitaryGroup

end Matrix

end TauCeti
