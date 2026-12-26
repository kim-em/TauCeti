/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Lie.Ado.CharacteristicZero
public import TauCeti.RepresentationTheory.Lie.Ado.PositiveCharacteristic
public import TauCeti.RepresentationTheory.Lie.FiniteTarget
public import TauCeti.RepresentationTheory.Lie.MatrixTarget
import scripts.DocRoles

set_option doc.verso true

/-!
# The Ado–Iwasawa theorem over an arbitrary field

Every finite-dimensional Lie algebra over a field has a faithful finite-dimensional representation,
and by Hochschild's strengthening one can be chosen in which every
{name (full := LieAlgebra.ad)}`ad`-nilpotent element acts nilpotently. The two characteristics are
proved separately: characteristic zero by growing a representation along a chain of subalgebras and
then applying Hochschild's nilpotence argument
({name}`TauCeti.exists_faithful_preserving_ad_nilpotence_charZero`), prime characteristic by left
multiplication on a finite-dimensional quotient of the universal enveloping algebra
({name}`TauCeti.exists_faithful_preserving_ad_nilpotence_charP`). This file joins them.

The join is a dispatch on $`\operatorname{ringChar}(K)`, which for a field is either $`0` or a
prime: in the first case {name}`CharZero` $`K` holds, in the second {name}`CharP` $`K`
({name}`ringChar` $`K`) with a prime characteristic. The dispatch is instance plumbing only, and it
is kept out of the two constructions it combines. Both inputs already have the strengthened form, so
the join is made on that form and the weaker statements are read off from it.

Elements of the nilradical are {name (full := LieAlgebra.ad)}`ad`-nilpotent
({name}`TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical`), so the representation lets the
nilradical act nilpotently. For a nilpotent $`L` the nilradical is all of $`L`
({name}`TauCeti.LieAlgebra.nilradical_eq_top_of_isNilpotent`), so the representation is then by
nilpotent endomorphisms throughout.

Transporting the representation along a basis turns it into an injective Lie homomorphism into a
matrix algebra, so a finite-dimensional Lie algebra over a field is isomorphic to a Lie subalgebra
of {forward_lean}`Matrix (Fin n) (Fin n) K`. The two formulations are equivalent for any Lie algebra
at all ({name}`TauCeti.faithfulRepresentation_iff_exists_injective_lieHom_matrix`): a basis converts
endomorphisms into matrices, and a matrix algebra acts on the coordinate space. Specialized to
$`K = \mathbb{R}`, the matrix form is the embedding $`L \hookrightarrow \mathfrak{gl}_n(\mathbb{R})`
that integration of a real Lie algebra to a Lie group consumes.

Read through {name}`TauCeti.faithfulRepresentation_iff_finiteEnvelopingTarget`, the theorem says
that the canonical copy of $`L` in $`U(L)` is separated by a finite-dimensional associative target
of $`U(L)`. That is residual finite dimensionality in degree one, and only in degree one: nothing
here claims that every element of $`U(L)` survives in some finite-dimensional quotient.

## Main results

* {forward}`TauCeti.exists_faithful_preserving_ad_nilpotence`: *Hochschild's strengthening of the
  Ado–Iwasawa theorem*, over an arbitrary field: a faithful finite-dimensional representation in
  which every {name (full := LieAlgebra.ad)}`ad`-nilpotent element acts nilpotently.
* {forward}`TauCeti.exists_faithful_nilrepresentation`: over an arbitrary field, a faithful
  finite-dimensional representation in which every element of the nilradical acts nilpotently.
* {forward}`TauCeti.adoIwasawa`: *the Ado–Iwasawa theorem*, over an arbitrary field.
* {forward}`TauCeti.exists_faithful_nilrepresentation_of_isNilpotent`: a nilpotent Lie algebra has a
  faithful finite-dimensional representation by nilpotent endomorphisms.
* {forward}`TauCeti.exists_injective_lieHom_matrix`: the matrix form of the theorem.
* {forward}`TauCeti.exists_lieSubalgebra_matrix_nonempty_equiv`: every finite-dimensional Lie
  algebra over a field is isomorphic to a Lie subalgebra of a matrix algebra.
* {forward}`TauCeti.exists_finiteEnvelopingTarget`: the canonical copy of $`L` in $`U(L)` is
  separated by a finite-dimensional associative target.

## References

* K. Iwasawa, _On the representation of Lie algebras_, Japanese Journal of Mathematics *19*
  (1948), 405--426.
* G. Hochschild, _An Addition to Ado's Theorem_, Proceedings of the American Mathematical Society
  *17* (1966), 531--533.
* N. Jacobson, _Lie Algebras_, Interscience (1962), Chapter VI.
-/

public section

namespace TauCeti

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]
variable [FiniteDimensional K L]

/-- *Hochschild's strengthening of the Ado–Iwasawa theorem.* A finite-dimensional Lie algebra over
an arbitrary field has a faithful finite-dimensional representation that preserves nilpotence of the
adjoint action: every {name (full := LieAlgebra.ad)}`ad`-nilpotent element acts nilpotently. -/
theorem exists_faithful_preserving_ad_nilpotence :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V),
      Function.Injective ρ ∧ ∀ x : L, IsNilpotent (LieAlgebra.ad K L x) → IsNilpotent (ρ x) := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | hzero
  · have : Fact (ringChar K).Prime := ⟨hprime⟩
    exact exists_faithful_preserving_ad_nilpotence_charP K L (ringChar K)
  · rw [CharP.ringChar_zero_iff_CharZero] at hzero
    exact exists_faithful_preserving_ad_nilpotence_charZero K L

/-- *The Ado–Iwasawa theorem with nilpotence on the nilradical.* A finite-dimensional Lie
algebra over an arbitrary field has a faithful finite-dimensional representation in which every
element of the nilradical acts nilpotently. -/
theorem exists_faithful_nilrepresentation :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V),
      Function.Injective ρ ∧ ∀ x ∈ LieAlgebra.nilradical K L, IsNilpotent (ρ x) := by
  obtain ⟨V, _, _, _, ρ, hinj, hnil⟩ := exists_faithful_preserving_ad_nilpotence K L
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hinj,
    fun x hx ↦ hnil x (LieAlgebra.isNilpotent_ad_of_mem_nilradical hx)⟩

/-- *The Ado–Iwasawa theorem.* Every finite-dimensional Lie algebra over a field admits a
faithful finite-dimensional representation. -/
theorem adoIwasawa :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V), Function.Injective ρ := by
  obtain ⟨V, _, _, _, ρ, hρ, -⟩ := exists_faithful_preserving_ad_nilpotence K L
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ⟩

/-- *A finite-dimensional nilpotent Lie algebra over a field has a faithful finite-dimensional
representation by nilpotent endomorphisms.* The nilradical of a nilpotent Lie algebra is the whole
algebra, so the nilpotence supplied by {name}`TauCeti.exists_faithful_nilrepresentation` covers
every element. -/
theorem exists_faithful_nilrepresentation_of_isNilpotent [LieRing.IsNilpotent L] :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V),
      Function.Injective ρ ∧ ∀ x : L, IsNilpotent (ρ x) := by
  obtain ⟨V, _, _, _, ρ, hinj, hnil⟩ := exists_faithful_nilrepresentation K L
  exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hinj, fun x ↦ hnil x (by simp)⟩

/-- *The matrix form of the Ado–Iwasawa theorem.* Every finite-dimensional Lie algebra over a field
embeds in $`\mathfrak{gl}_n` = {forward_lean}`Matrix (Fin n) (Fin n) K` for some $`n`. Over
$`\mathbb{R}` this is the embedding consumed by the integration of a real Lie algebra to a Lie
group. -/
theorem exists_injective_lieHom_matrix :
    ∃ (n : ℕ) (f : L →ₗ⁅K⁆ Matrix (Fin n) (Fin n) K), Function.Injective f := by
  obtain ⟨V, _, _, _, ρ, hρ⟩ := adoIwasawa K L
  exact (faithfulRepresentation_iff_exists_injective_lieHom_matrix K L).1
    ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, ρ, hρ⟩

/-- *Every finite-dimensional Lie algebra over a field is a matrix Lie algebra*: it is isomorphic to
a Lie subalgebra of {forward_lean}`Matrix (Fin n) (Fin n) K` for some $`n`, namely to the range of
the embedding of {name}`TauCeti.exists_injective_lieHom_matrix`. -/
theorem exists_lieSubalgebra_matrix_nonempty_equiv :
    ∃ (n : ℕ) (H : LieSubalgebra K (Matrix (Fin n) (Fin n) K)), Nonempty (L ≃ₗ⁅K⁆ H) := by
  obtain ⟨n, f, hf⟩ := exists_injective_lieHom_matrix K L
  exact ⟨n, f.range, ⟨f.equivRangeOfInjective hf⟩⟩

end General

variable (K L : Type u) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- *Residual finite dimensionality in degree one.* The universal enveloping algebra of a
finite-dimensional Lie algebra over a field has a finite-dimensional associative target separating
the canonical copy of the Lie algebra. This is {name}`TauCeti.adoIwasawa` read through the
finite-target equivalence {name}`TauCeti.faithfulRepresentation_iff_finiteEnvelopingTarget`, and it
is a statement about degree one only: nothing here says that $`U(L)` is residually finite
dimensional. -/
theorem exists_finiteEnvelopingTarget :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra K A) (_ : FiniteDimensional K A)
      (q : UniversalEnvelopingAlgebra K L →ₐ[K] A),
      Function.Injective fun x : L ↦ q (UniversalEnvelopingAlgebra.ι K x) :=
  (faithfulRepresentation_iff_finiteEnvelopingTarget K L).1 (adoIwasawa K L)

end TauCeti
