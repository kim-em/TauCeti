/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Devissage
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.FlatPresentation

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Dévissage from corepresentable functors on $`C \to \mathrm{AddCommGrpCat}`

We specialize {name}`CategoryTheory.Abelian.bijective_of_exists_shortExact` to functor categories
$`C \to \mathrm{AddCommGrpCat}`:

* {forward}`CategoryTheory.Abelian.bijective_of_free_coproduct_uliftCoyoneda`: if a graded family of
  maps satisfies the four-lemma step on short exact sequences and is bijective in all degrees at
  $`\mathbb{Z}[\coprod_i h_{c_i}]` for every family $`(c_i)` of objects of $`C`, then it is
  bijective in all degrees at every functor $`M`.
* {forward}`CategoryTheory.Abelian.bijective_of_coproduct_free_uliftCoyoneda`: the equivalent form
  with bijectivity assumed on coproducts $`\coprod_i \mathbb{Z}[h_{c_i}]` of free corepresentable
  functors.

## Provenance

Adapted from the source's dévissage lemma allBijective\_of\_allBijective\_sigma\_reprBy
([src/Lib/Cohomology/LerayHirsch.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Cohomology/LerayHirsch.lean))
and the source's acyclic-cover lemma exists\_acyclic\_cover
([src/Lib/General/Algebra/LongExactSequences.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/General/Algebra/LongExactSequences.lean))
in [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to Mathlib's {name (full := CategoryTheory.uliftCoyoneda)}`uliftCoyoneda` and
{name}`AddCommGrpCat.free`.
-/

public section

open CategoryTheory Limits TauCeti

universe w v u u₁ u₂

namespace CategoryTheory.Abelian

/-- *Dévissage from free functors on disjoint unions of corepresentables.* If a graded family of
maps {lean}`f` on {lean}`C ⥤ AddCommGrpCat` satisfies the four-lemma step on short exact sequences
and is bijective in all degrees at $`\mathbb{Z}[\coprod_i h_{c_i}]` for every family $`(c_i)` of
objects of {lean}`C`, then it is bijective in all degrees at every functor {lean}`M`. -/
theorem bijective_of_free_coproduct_uliftCoyoneda {C : Type u} [Category.{v} C]
    {A : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₁}
    {B : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₂}
    {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{max u v w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hsum : ∀ (ι : Type (max u v w)) (c : ι → C) (n : ℕ),
      Function.Bijective (f ((∐ fun i : ι ↦ uliftCoyoneda.{max u w}.obj (Opposite.op (c i))) ⋙
        AddCommGrpCat.free) n))
    (M : C ⥤ AddCommGrpCat.{max u v w}) (n : ℕ) : Function.Bijective (f M n) :=
  bijective_of_exists_shortExact hstep (fun N ↦ by
    obtain ⟨ι, c, S, hS, hX₃, hX₂⟩ := exists_free_coproduct_uliftCoyoneda_shortExact N
    exact ⟨S, hS, hX₃, hX₂ ▸ hsum ι c⟩) M n

/-- *Dévissage from coproducts of free corepresentable functors.* If a graded family of maps
{lean}`f` on {lean}`C ⥤ AddCommGrpCat` satisfies the four-lemma step on short exact sequences and is
bijective in all degrees at every coproduct $`\coprod_i \mathbb{Z}[h_{c_i}]` of free corepresentable
functors, then it is bijective in all degrees at every functor {lean}`M`. -/
theorem bijective_of_coproduct_free_uliftCoyoneda {C : Type u} [Category.{v} C]
    {A : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₁}
    {B : (C ⥤ AddCommGrpCat.{max u v w}) → ℕ → Type u₂}
    {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{max u v w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hsum : ∀ (ι : Type (max u v w)) (c : ι → C) (n : ℕ),
      Function.Bijective (f (∐ fun i : ι ↦
        uliftCoyoneda.{max u w}.obj (Opposite.op (c i)) ⋙ AddCommGrpCat.free) n))
    (M : C ⥤ AddCommGrpCat.{max u v w}) (n : ℕ) : Function.Bijective (f M n) :=
  bijective_of_exists_shortExact hstep (fun N ↦ by
    obtain ⟨ι, c, p, hp⟩ := exists_epi_coproduct_free_uliftCoyoneda N
    exact ⟨ShortComplex.kernelSequence p, TauCeti.kernelSequence_shortExact p, rfl, hsum ι c⟩) M n

end CategoryTheory.Abelian
