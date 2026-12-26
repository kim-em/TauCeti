/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: the classes and types occurring in the exported statements. `IsSimpleRing` is both a
-- hypothesis and a conclusion, `Module.End` is the object under study, `IsArtinianRing` and
-- `Module.Finite` are the hypotheses of the simplicity theorem, and `Module.finrank` and
-- `FiniteDimensional` carry the dimension count.
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Defs
-- Non-public: used only inside proofs. The matrix presentation of the endomorphism algebra of a
-- power, the dimension of a matrix algebra, the simplicity of the endomorphism ring of an isotypic
-- module, and the isotypic decomposition over a simple Artinian algebra are all internal to the
-- arguments below. The matrix algebras and opposites in the statement of
-- `IsSimpleRing.nonempty_algEquiv_matrix_mulOpposite_end` are already in scope through the public
-- imports above.
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.Semisimple.IsotypicEnd
import TauCeti.RingTheory.Semisimple.SimpleArtinian
import TauCeti.RingTheory.SimpleRing.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# The endomorphism algebra of a module over a simple Artinian algebra

Let $`K` be a field, let $`R` be a *simple* $`K`-algebra and let $`M` be an $`R`-module which is
finite-dimensional over $`K`. The algebra $`R` is not assumed finite-dimensional: when $`M \ne 0`,
$`R` acts faithfully on $`M` and so is finite-dimensional over $`K`
({name}`IsSimpleRing.finiteDimensional_of_nontrivial`), and when $`M = 0` the statements below hold
trivially. For $`M \ne 0`, all simple $`R`-modules are isomorphic, to a fixed minimal left ideal
$`S`, and $`M` is a direct sum of $`k` copies of $`S` ({name}`IsIsotypicOfType.of_isSimpleRing`), so

  $`\operatorname{End}_R M \simeq_{K\text{-alg}} \operatorname{Mat}_k(\operatorname{End}_R S)`,

a matrix algebra over the division algebra $`\operatorname{End}_R S` supplied by Schur's lemma. Two
consequences are recorded here: $`\operatorname{End}_R M` is again a simple ring when $`M \ne 0`,
and its dimension satisfies

  $`\operatorname{finrank}(K, \operatorname{End}_R M) \cdot \operatorname{finrank}(K, R) = (\operatorname{finrank}(K, M))^2`.

A third compares $`R` with $`\operatorname{End}_R M` itself:
$`M_a(R) \simeq_{K\text{-alg}} M_b((\operatorname{End}_R M)^{mop})` for
$`a = \operatorname{finrank}(K, M)` and $`b = \operatorname{finrank}(K, R)`, because $`M^b` and
$`R^a` are isomorphic $`R`-modules. So when $`M \ne 0` and both algebras are central over $`K`, $`R`
and $`(\operatorname{End}_R M)^{mop}` have the same Brauer class.

Only the dimension identity and the matrix comparison need the field: simplicity of
$`\operatorname{End}_R M` is stated with no $`K` in sight, for a nonzero module $`M` finite over a
simple Artinian ring $`R`.

The dimension identity is what makes $`\operatorname{End}_R M` computable without naming $`S`, $`k`
or the division algebra: writing $`\operatorname{finrank}(K, S) = s`,
$`\operatorname{finrank}(K, M) = k \cdot s` and $`\operatorname{finrank}(K, R) = m \cdot s`, the
matrix presentation gives $`\operatorname{finrank}(K, \operatorname{End}_R M) = k^2 \cdot d` and
$`\operatorname{finrank}(K, \operatorname{End}_R R) = m^2 \cdot d` for
$`d = \operatorname{finrank}(K, \operatorname{End}_R S)`. Since $`\operatorname{End}_R R` is $`R`
itself, the second identity reads $`m \cdot s = m^2 \cdot d` and pins $`s = m \cdot d`; substituting
turns the first into the displayed formula, in which $`S`, $`k`, $`m` and $`d` have all disappeared.

Applied to $`R = B \otimes_{K} A^{mop}` acting on a simple algebra $`A` containing a central simple
subalgebra $`B`, whose endomorphism algebra is the centralizer of $`B`, this is the engine of the
centralizer theorem in {module -checked}`TauCeti.Algebra.CentralSimple.Centralizer.Basic`.

## Main results

* {forward}`IsSimpleRing.finrank_end_mul_finrank_eq_sq`: the dimension identity
  $`\operatorname{finrank}(K, \operatorname{End}_R M) \cdot \operatorname{finrank}(K, R) = (\operatorname{finrank}(K, M))^2`.
* {forward}`IsSimpleRing.moduleEnd`: $`\operatorname{End}_R M` is a simple ring, for $`M` a nonzero
  module finite over a simple Artinian ring $`R`.
* {forward}`IsSimpleRing.nonempty_algEquiv_matrix_mulOpposite_end`: the matrix comparison
  $`M_a(R) \simeq_{K\text{-alg}} M_b((\operatorname{End}_R M)^{mop})`.

## Implementation notes

The simple module $`S` that both $`M` and the regular module $`R` are compared against is taken to
be a minimal left ideal of $`R`, exactly as in
{module}`TauCeti.RingTheory.Semisimple.SimpleArtinian`: taking it inside $`R` is what lets the same
$`S` serve both, which is what makes the two matrix presentations comparable and lets
$`d = \operatorname{finrank}(K, \operatorname{End}_R S)` cancel.

Simplicity of $`R` is not weakened to semisimplicity. Over a semisimple ring with several blocks
$`\operatorname{End}_R M` is a _product_ of matrix algebras, hence simple only when $`M` is
isotypic, and the dimension identity fails: for $`R = K \times K` and $`M = K \times 0`,
$`\operatorname{End}_R M` is $`K`, so the left-hand side is $`1 \cdot 2 = 2` while
$`(\operatorname{finrank}(K, M))^2 = 1`.

## References

See R. S. Pierce, _Associative Algebras_, GTM 88, Chapter 12, and T. Y. Lam, *A First Course in
Noncommutative Rings*, GTM 131, Chapter 1.
-/

public section

open Module

namespace IsSimpleRing

section Simplicity

variable {R : Type*} [Ring R] [IsSimpleRing R] [IsArtinianRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- *The endomorphism ring of a nonzero finite module over a simple Artinian ring is simple.* It is
the matrix ring $`\operatorname{Mat}_k(\operatorname{End}_R S)` over the division ring of Schur's
lemma, with $`k \ne 0` because $`M \ne 0`.

No base field is involved: {lean}`M` is a power $`S^k` of a minimal left ideal $`S` of {lean}`R`
because {lean}`R` is simple Artinian and {lean}`M` is finite over {lean}`R`. That is the only use
made of simplicity of {lean}`R`, so this is the specialization of
{name}`IsIsotypic.isSimpleRing_moduleEnd` along {name}`IsSimpleRing.isIsotypic`. -/
theorem moduleEnd [Nontrivial M] : IsSimpleRing (Module.End R M) :=
  (isIsotypic R M).isSimpleRing_moduleEnd

end Simplicity

variable (K : Type*) [Field K] {R : Type*} [Ring R] [IsSimpleRing R] [Algebra K R]

section Aux

variable [FiniteDimensional K R] (S : Submodule R R) [IsSimpleModule R S]
variable (M : Type*) [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
  [FiniteDimensional K M]

/-- The matrix presentation of $`\operatorname{End}_R M` over the division algebra
$`\operatorname{End}_R S`, together with the matching dimension count for {lean}`M` itself. Both are
read off one and the same isomorphism $`M \simeq_{R\text{-lin}} S^k`, which is why the multiplicity
$`k` is shared between them. -/
private theorem exists_algEquiv_matrix_end :
    ∃ k : ℕ, finrank K M = k * finrank K S ∧
      Nonempty (Module.End R M ≃ₐ[K] Matrix (Fin k) (Fin k) (Module.End R S)) := by
  have : IsArtinianRing R := IsArtinianRing.of_finite K R
  have : Module.Finite R M := Module.Finite.of_restrictScalars_finite K R M
  obtain ⟨k, ⟨e⟩⟩ := (IsIsotypicOfType.of_isSimpleRing R (↥S) M).linearEquiv_fun
  refine ⟨k, ?_, ⟨(e.conjAlgEquiv K).trans (endVecAlgEquivMatrixEnd (Fin k) K R (↥S))⟩⟩
  simp [(e.restrictScalars K).finrank_eq, Module.finrank_pi_fintype]

end Aux

variable {M : Type*} [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
  [FiniteDimensional K M]

/-- *The dimension of the endomorphism algebra of a module over a simple Artinian algebra.* For a
simple {lean}`K`-algebra {lean}`R` and an {lean}`R`-module {lean}`M` finite-dimensional over
{lean}`K`,

  $`\operatorname{finrank}(K, \operatorname{End}_R M) \cdot \operatorname{finrank}(K, R) = (\operatorname{finrank}(K, M))^2`.

When $`M \ne 0`, both sides are $`k^2 \cdot m^2 \cdot d^2` in the notation of the module docstring:
{lean}`M` is $`S^k` and {lean}`R` is $`S^m` for a minimal left ideal $`S` with
$`\operatorname{finrank}(K, S) = m \cdot d`, where
$`d = \operatorname{finrank}(K, \operatorname{End}_R S)`. When $`M = 0`, both
$`\operatorname{End}_R M` and {lean}`M` are zero, so both sides are $`0`.

For $`M \ne 0` the identity determines $`\operatorname{finrank}(K, \operatorname{End}_R M)`
outright, since then {lean}`R` is finite-dimensional and {lean}`finrank K R ≠ 0`; it is stated as a
product rather than a quotient to stay inside $`\mathbb{N}`. -/
theorem finrank_end_mul_finrank_eq_sq :
    finrank K (Module.End R M) * finrank K R = finrank K M ^ 2 := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · rw [Module.finrank_zero_of_subsingleton (M := M),
      Module.finrank_zero_of_subsingleton (M := Module.End R M)]
    simp
  have := finiteDimensional_of_nontrivial K (R := R) (M := M)
  have : IsArtinianRing R := IsArtinianRing.of_finite K R
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule R R)
  rw [← isSimpleModule_iff_isAtom] at hS
  obtain ⟨k, hk, ⟨eM⟩⟩ := exists_algEquiv_matrix_end K S M
  obtain ⟨m, hm, ⟨eR⟩⟩ := exists_algEquiv_matrix_end K S R
  set s := finrank K S
  set d := finrank K (Module.End R ↥S)
  -- The matrix presentations turn both endomorphism dimensions into `(size)² * d`.
  have hEM : finrank K (Module.End R M) = k ^ 2 * d := by
    rw [(eM.toLinearEquiv).finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hER : finrank K (Module.End R R) = m ^ 2 * d := by
    rw [(eR.toLinearEquiv).finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  -- `End_R R` is `R` itself, so the second presentation is a relation between `m`, `s` and `d`.
  have : SMulCommClass R K R := SMulCommClass.symm K R R
  have hself : finrank K (Module.End R R) = finrank K R :=
    (LinearMap.ringLmapEquivSelf R K R).finrank_eq
  have hmpos : 0 < m := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, zero_mul] at hm
    exact (Module.finrank_pos (R := K) (M := R)).ne' hm
  have hsmd : s = m * d := by
    have h := hself.symm.trans hER
    rw [hm, sq, mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left hmpos h
  rw [hEM, hm, hk, hsmd]
  ring

/-- *Matrices over a simple algebra are matrices over the opposite of an endomorphism algebra.* For
a simple {lean}`K`-algebra {lean}`R` and an {lean}`R`-module {lean}`M` finite-dimensional over
{lean}`K`,

  $`M_a(R) \simeq_{K\text{-alg}} M_b((\operatorname{End}_R M)^{mop})` with
  $`a = \operatorname{finrank}(K, M)`, $`b = \operatorname{finrank}(K, R)`.

Both sides are the opposites of the endomorphism algebras of $`R^a` and $`M^b`, which are isomorphic
{lean}`R`-modules because both have {lean}`K`-dimension $`a \cdot b`. When {lean}`M` is nonzero both
sizes are nonzero, so if {lean}`R` and $`(\operatorname{End}_R M)^{mop}` are central over {lean}`K`
they have the same Brauer class. -/
theorem nonempty_algEquiv_matrix_mulOpposite_end :
    Nonempty (Matrix (Fin (finrank K M)) (Fin (finrank K M)) R ≃ₐ[K]
      Matrix (Fin (finrank K R)) (Fin (finrank K R)) (Module.End R M)ᵐᵒᵖ) := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · rw [Module.finrank_zero_of_subsingleton (M := M)]
    have : Subsingleton (Matrix (Fin 0) (Fin 0) R) := inferInstance
    have : Subsingleton (Module.End R M) := inferInstance
    have : Subsingleton (Module.End R M)ᵐᵒᵖ := inferInstance
    have : Subsingleton (Matrix (Fin (finrank K R)) (Fin (finrank K R)) (Module.End R M)ᵐᵒᵖ) :=
      inferInstance
    exact ⟨default⟩
  have := finiteDimensional_of_nontrivial K (R := R) (M := M)
  have hdim : finrank K (Fin (finrank K R) → M) = finrank K (Fin (finrank K M) → R) := by
    simp [Module.finrank_pi_fintype, mul_comm]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq (R := R) K hdim
  exact ⟨(matrixAlgEquivEndVecMulOpposite K).trans <|
    (AlgEquiv.op (e.symm.conjAlgEquiv K)).trans <|
      (AlgEquiv.op (endVecAlgEquivMatrixEnd _ K R M)).trans AlgEquiv.mopMatrix.symm⟩

end IsSimpleRing
