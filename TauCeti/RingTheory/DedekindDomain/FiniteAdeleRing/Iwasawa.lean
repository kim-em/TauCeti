/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import scripts.DocRoles

set_option doc.verso true

/-!
# Triangular decomposition of matrices over the finite adeles

Let $`R` be a Dedekind domain with fraction field $`K`, $`\mathbb{A}_f` its finite adeles and
$`\hat{O} = \prod_v \mathcal{O}_v` the integral finite adeles. Although {forward_lean}`Ô` is far
from a valuation ring (it has many idempotents), it is a _valuation pair_ inside $`\mathbb{A}_f`
({name}`Subring.IsValuationPair`): any two finite adeles are {forward_lean}`Ô`-multiples of a single
one, obtained by choosing place by place the one of larger absolute value. Indeed {forward_lean}`Ô`
is the pullback, along the injection of $`\mathbb{A}_f` into the full product $`\prod_v K_v`, of the
product $`\prod_v \mathcal{O}_v` of the valuation subrings, which is a valuation pair
({name}`Subring.IsValuationPair.pi`, {name}`Subring.IsValuationPair.comap`,
{name}`IsDedekindDomain.FiniteAdeleRing.isValuationPair_integralAdeles`).

Row reduction over a valuation pair ({name}`Subring.IsValuationPair.exists_mul_blockTriangular`)
then gives the Iwasawa decomposition of matrices over $`\mathbb{A}_f` along any flag of coordinate
subspaces: for an integer grading $`\deg` of the index set, every square matrix $`Z` over
$`\mathbb{A}_f` becomes, after multiplication on the right by a matrix of
$`\operatorname{GL}_n(\hat{O})`, a matrix $`b` such that $`b` and $`b^{-1}` have degree $`\ge 0`,
that is, are block triangular for the blocks of equal degree
({name}`Matrix.raisesDegree_zero_iff_blockTriangular`). For $`Z` invertible, $`b = Z k` is a basis
of the {forward_lean}`Ô`-lattice $`Z \hat{O}^n` adapted to the flag of the grades.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.exists_raisesDegree_mul_integralGL`: for every square
  matrix $`Z` over $`\mathbb{A}_f` there is $`k \in \operatorname{GL}_n(\hat{O})` such that $`Z k`
  and $`(Z k)^{-1}` have degree $`\ge 0`.

## References

* J. Tits, _Reductive groups over local fields_, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33 (1979), §3.3.2, for the Iwasawa decomposition.
* N. Bourbaki, _Commutative Algebra_, Chapter VI (valuation rings and finitely generated ideals).

The statement {forward}`IsDedekindDomain.FiniteAdeleRing.exists_raisesDegree_mul_integralGL`
corresponds to the source's lemma on bases of graded lattices in the source's file on graded
lattices of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0), stated there for the grade
of a graded hermitian space. The proof here is independent: it goes through valuation pairs.
-/

public section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (K) in
/-- *Iwasawa decomposition over the finite adeles.* For an integer grading {lean}`deg` of a finite
index type {lean}`ι` and a square matrix {lean}`Z` over $`\mathbb{A}_f`, some
$`k \in \operatorname{GL}_\iota(\hat{O})` makes both $`b = Z k` and $`b^{-1}` of degree $`\ge 0`:
their entry in row $`r` and column $`s` vanishes whenever $`\deg r < \deg s`. -/
theorem exists_raisesDegree_mul_integralGL {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℤ)
    (Z : Matrix ι ι (FiniteAdeleRing R K)) :
    ∃ k : GL ι (integralAdeles R K),
      (Z * (integralGL K ι k).val).RaisesDegree deg 0 ∧
        (Z * (integralGL K ι k).val)⁻¹.RaisesDegree deg 0 := by
  obtain ⟨k, hk⟩ :=
    (isValuationPair_integralAdeles R K).exists_mul_blockTriangular (OrderDual.toDual ∘ deg) Z
  -- `k` lives in `GL ι` of the subring `(integralAdeles R K).toSubring`, whose underlying subtype
  -- is that of `integralAdeles R K`; `Subalgebra.toSubring_subtype` identifies the inclusions.
  rw [Subalgebra.toSubring_subtype] at hk
  have hb : (Z * (integralGL K ι k).val).RaisesDegree deg 0 := by
    rw [integralGL_def, raisesDegree_zero_iff_blockTriangular]
    exact hk
  exact ⟨k, hb, hb.inv⟩

end IsDedekindDomain.FiniteAdeleRing
