/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Logic.Function.BijectiveUpTo
import scripts.DocRoles

set_option doc.verso true

/-!
# Abstract dévissage from short exact presentations

Let $`f : (N : \mathcal{A}) \to (n : \mathbb{N}) \to A N n \to B N n` be a graded family of maps
indexed by objects of a category $`\mathcal{A}` with zero morphisms (for instance, a morphism of
contravariant cohomological δ-functors on an abelian category). Using {name}`TauCeti.BijectiveUpTo`
applied to $`f(N)` and $`r` for the first $`r` alternating injectivity/surjectivity conditions on
$`f(N)`, we prove:

* {forward}`CategoryTheory.Abelian.bijective_of_exists_shortExact`: if $`f` satisfies the four-lemma
  step on short exact sequences and every object is a quotient of an object where $`f` is bijective
  in all degrees, then $`f` is bijective in all degrees everywhere.

## Provenance

Adapted from the source's dévissage lemma for representable sigma objects
(the source file src/Lib/Cohomology/LerayHirsch.lean) in the project
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
an arbitrary category $`\mathcal{A}` with zero morphisms.
-/

public section

open CategoryTheory Limits TauCeti

universe v u u₁ u₂

namespace CategoryTheory.Abelian

/-- *Abstract dévissage.* In any category {lean}`𝒜` with zero morphisms, if a graded family of maps
{lean}`f N n : A N n → B N n` satisfies the four-lemma step on short exact sequences and every
object {lean}`N` is a quotient of an object $`P` where $`f(P, n)` is bijective for all {lean}`n`,
then {lean}`f N n` is bijective for all {lean}`N` and {lean}`n`. -/
theorem bijective_of_exists_shortExact {𝒜 : Type u} [Category.{v} 𝒜] [HasZeroMorphisms 𝒜]
    {A : 𝒜 → ℕ → Type u₁} {B : 𝒜 → ℕ → Type u₂} {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex 𝒜}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hcov : ∀ N : 𝒜, ∃ (S : ShortComplex 𝒜), S.ShortExact ∧ S.X₃ = N ∧
      ∀ n, Function.Bijective (f S.X₂ n))
    (N : 𝒜) (n : ℕ) : Function.Bijective (f N n) := by
  refine (forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_) n
  induction r generalizing N with
  | zero => exact bijectiveUpTo_zero (f N)
  | succ r ih =>
    obtain ⟨S, hS, rfl, hP⟩ := hcov N
    exact hstep hS (forall_bijective_iff_forall_bijectiveUpTo.mp hP (r + 1)) (ih S.X₁)

end CategoryTheory.Abelian
