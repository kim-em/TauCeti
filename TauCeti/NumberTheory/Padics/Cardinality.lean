/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.FieldEmbedding
public import TauCeti.Topology.Bases
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Topology.Algebra.Module.Cardinality
import scripts.DocRoles

set_option doc.verso true

/-!
# The cardinality of $`\mathbb{Q}_p` and complex embeddings of $`p`-adic coefficient fields

The field $`\mathbb{Q}_p` has the cardinality $`\mathfrak{c}` of the continuum: it is a complete
nontrivially normed field, so it has at least $`\mathfrak{c}` elements, and the rational numbers are
dense in it, so it is second countable and has at most $`\mathfrak{c}` elements. An algebraic
extension of $`\mathbb{Q}_p`, such as an algebraic closure of $`\mathbb{Q}_p`, then has cardinality
$`\mathfrak{c}` as well.

Consequently an algebraically closed algebraic extension $`E` of $`\mathbb{Q}_p` is abstractly
isomorphic to $`\mathbb{C}`, and every complex embedding of a countable subfield $`K \subseteq E`,
such as a number field, extends to a field isomorphism $`E \simeq_{+*} \mathbb{C}`. Such
isomorphisms are neither canonical nor continuous; they are the isomorphisms $`\iota` from an
algebraic closure of $`\mathbb{Q}_\ell` to $`\mathbb{C}` through which complex absolute values of
$`\mathcal{l}`-adic Frobenius eigenvalues are read.

## Main results

* {forward}`TauCeti.Padic.cardinalMk_eq_continuum`: $`\#\mathbb{Q}_p = \mathfrak{c}`.
* {forward}`TauCeti.Padic.cardinalMk_eq_continuum_of_isAlgebraic`: an algebraic extension of
  $`\mathbb{Q}_p` has cardinality $`\mathfrak{c}`.
* {forward}`TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap`: a complex embedding of a
  countable field, such as a number field, contained in an algebraically closed algebraic extension
  $`E` of $`\mathbb{Q}_p` extends to an isomorphism $`E \simeq_{+*} \mathbb{C}`.
* {forward}`TauCeti.Padic.nonempty_ringEquiv_complex`: such a field $`E` is isomorphic to
  $`\mathbb{C}`.

## References

* Pierre Deligne, _La conjecture de Weil. II_, Publications Mathématiques de l'IHÉS 52 (1980),
  Remarque (1.2.11).
-/

public section

universe u

open Cardinal

namespace TauCeti.Padic

variable (p : ℕ) [Fact p.Prime]

/-- The field $`\mathbb{Q}_p` of {lean}`p`-adic numbers has the cardinality of the continuum. -/
@[simp]
theorem cardinalMk_eq_continuum : #ℚ_[p] = 𝔠 := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p])
  -- `ℚ` is dense, so `ℚ_[p]` is separable, hence second countable.
  have := TopologicalSpace.SeparableSpace.of_denseRange _ (Padic.denseRange_ratCast p)
  exact TauCeti.mk_le_continuum_of_secondCountableTopology ℚ_[p]

/-- An algebraic extension of $`\mathbb{Q}_p`, for instance an algebraic closure of $`\mathbb{Q}_p`,
has the cardinality of the continuum. -/
theorem cardinalMk_eq_continuum_of_isAlgebraic (E : Type u) [CommRing E] [IsDomain E]
    [Algebra ℚ_[p] E] [Algebra.IsAlgebraic ℚ_[p] E] : #E = 𝔠 := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_module ℚ_[p] E)
  have h := Algebra.IsAlgebraic.lift_cardinalMk_le_max ℚ_[p] E
  rwa [cardinalMk_eq_continuum, lift_continuum, max_eq_left aleph0_le_continuum,
    lift_le_continuum] at h

/-- Let {lean}`E` be an algebraically closed algebraic extension of $`\mathbb{Q}_p`, for instance an
algebraic closure of $`\mathbb{Q}_p`. Every field embedding {lean}`σ : K →+* ℂ` of a countable field
$`K \subseteq E`, for instance a number field (countable by
{name (scope := "Mathlib.LinearAlgebra.Countable")}`Countable.of_moduleFinite`), extends to a field
isomorphism {lean}`E ≃+* ℂ`. -/
theorem exists_ringEquiv_complex_apply_algebraMap (E : Type u) [Field E] [IsAlgClosed E]
    [Algebra ℚ_[p] E] [Algebra.IsAlgebraic ℚ_[p] E] {K : Type*} [Field K] [Countable K]
    [Algebra K E] (σ : K →+* ℂ) : ∃ ι : E ≃+* ℂ, ∀ x, ι (algebraMap K E x) = σ x := by
  let := σ.toAlgebra
  obtain ⟨φ⟩ := Complex.nonempty_algEquiv (k := K) (cardinalMk_eq_continuum_of_isAlgebraic p E)
  exact ⟨φ.toRingEquiv, φ.commutes⟩

/-- An algebraically closed algebraic extension of $`\mathbb{Q}_p`, for instance an algebraic
closure of $`\mathbb{Q}_p`, is isomorphic to $`\mathbb{C}`. -/
theorem nonempty_ringEquiv_complex (E : Type u) [Field E] [IsAlgClosed E] [Algebra ℚ_[p] E]
    [Algebra.IsAlgebraic ℚ_[p] E] : Nonempty (E ≃+* ℂ) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  obtain ⟨ι, -⟩ := exists_ringEquiv_complex_apply_algebraMap p E (Rat.castHom ℂ)
  exact ⟨ι⟩

end TauCeti.Padic
