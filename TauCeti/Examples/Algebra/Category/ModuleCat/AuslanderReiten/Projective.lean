/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Formula
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.StableEquivalence
import TauCeti.CategoryTheory.Exact.YonedaExt.Vanishing

set_option doc.verso true

/-!
# Tests: the Auslander–Reiten formulas at a projective module

Let $`A` be an algebra over a commutative ring $`R`, $`E` an injective $`R`-module and
$`D = \operatorname{Hom}_R(-, E)`. For a finitely generated projective module $`X`, both sides of
the Auslander–Reiten formula $`(A/\mathcal{I})(N, \tau X) \cong D\operatorname{Ext}^1(X, N)`
({name}`ModuleCat.auslanderReitenFormula`) vanish, for every module $`N` and every finite projective
presentation of $`X` computing $`\tau X`. $`\operatorname{Ext}^1(X, N)` vanishes since $`X` is
projective. The stable $`\operatorname{Hom}` side vanishes by the formula; for the presentation
$`0 \to X \to X` it vanishes directly, since then $`\tau X = D \operatorname{Tr} X = 0`.

Now let $`A` be an Artin algebra over $`R`, and let $`E` also satisfy
$`\operatorname{Hom}_R(R / \mathfrak{m}, E)` of length one at every maximal ideal $`\mathfrak{m}`,
so that $`\tau^-` is defined. For a projective module $`X` and a finitely generated module $`N`,
both sides of the second formula
$`\operatorname{Ext}^1(X, N) \cong D(\operatorname{Mod} A / \mathcal{P})(\tau^- N, X)`
({name (scope := "TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.DualFormula")}`TauCeti.ext1EquivDualStableHom`)
vanish: $`\operatorname{Ext}^1(X, N)` as before, and the stable $`\operatorname{Hom}` side directly,
since $`X` is zero modulo projectives.
-/

namespace TauCeti

open CategoryTheory ModuleCat

universe u v w

section First

variable (R : Type u) {A : Type v} (E : Type w) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup E] [Module R E]
  (X N : ModuleCat.{max v w} A) [Module.Finite A X] [Module.Projective A X]

/-- `Ext¹(X, N)` vanishes for a projective module `X`. -/
example : Subsingleton ((ExactStructure.abelian _).Ext1 X N) :=
  ExactStructure.subsingleton_abelian_ext1_of_projective X N

/-- Hence, by the Auslander–Reiten formula, `Hom(N, τX)` modulo injectives vanishes, whatever
finite projective presentation of `X` computes `τX`. -/
example [Module.Injective R E] [Small.{w} R] (P : FiniteProjectivePresentation X) :
    Subsingleton ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj N ⟶
      (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
        (matlisDualTranspose R E P)) :=
  have := ExactStructure.subsingleton_abelian_ext1_of_projective X N
  (auslanderReitenFormula R E P N).toEquiv.subsingleton

/-- For the presentation `0 → X → X` the stable `Hom` side vanishes directly: `τX` is zero. -/
example :
    Subsingleton ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj N ⟶
      (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
        (matlisDualTranspose R E X.finiteProjectivePresentationOfProjective)) :=
  ⟨((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.map_isZero
    (ModuleCat.isZero_of_subsingleton _)).eq_of_tgt⟩

end First

section Second

variable {R : Type v} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {E : Type v}
  [AddCommGroup E] [Module R E] [Module.Injective R E] [IsArtinianRing R] [Module.Finite R A]
  (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)
  (X : ModuleCat.{max u v} A) [Module.Projective A X]
  (N : FinitelyGeneratedInjectiveStableModule.{u, max u v} A)

/-- In the second formula, `Ext¹(X, N)` vanishes for a projective module `X`. -/
example : Subsingleton ((ExactStructure.abelian _).Ext1 X N.obj.as) :=
  ExactStructure.subsingleton_abelian_ext1_of_projective X _

/-- In the second formula, `Hom(τ⁻ N, X)` modulo projectives vanishes for a projective module
`X`, since `X` is zero modulo projectives. -/
example :
    Subsingleton ((((stableTranslateEquivalence R A E hE).inverse.obj N).obj ⟶
      (ExactStructure.abelian _).projectiveStableFunctor.obj X)) :=
  ⟨(((ExactStructure.abelian _).isZero_projectiveStableFunctor_obj_iff X).2
    ((ExactStructure.abelian_isProjective_iff X).2 inferInstance)).eq_of_tgt⟩

end Second

end TauCeti
