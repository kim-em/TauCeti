/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Weak

import TauCeti.CategoryTheory.Abelian.SerreClass.Noetherian
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Cyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Auslander's theorem: global and weak global dimension under Noetherian hypotheses

Let $`C` be an essentially small preadditive category whose representable modules
$`\operatorname{Hom}(-, X)` are Noetherian objects of {name}`TauCeti.ModCat` $`C`; for the
one-object category of the opposite of a ring $`A`, this says that $`A` is left Noetherian. Then the
global dimension of {name}`TauCeti.ModCat` $`C` equals the weak global dimension of $`C`
({forward}`TauCeti.ModCat.globalDimension_eq_weakGlobalDimension`).

The global dimension is the supremum of the projective dimensions of the cyclic modules
$`\operatorname{Hom}(-, X) / I` ({name}`TauCeti.ModCat.globalDimension_eq_iSup_cyclic`). These are
quotients of Noetherian modules, hence finitely generated, and a finitely generated module has a
projective resolution by finite free modules, so its projective and flat dimensions agree
({name}`TauCeti.ModCat.flatDimension_eq_projectiveDimension_of_isFinitelyGeneratedFunctor`). Flat
dimensions are bounded by the weak global dimension, and the reverse inequality always holds
({name}`TauCeti.ModCat.weakGlobalDimension_le_globalDimension`).

Since the weak global dimension does not distinguish $`C` from $`C^{\mathrm{op}}`, two consequences
follow:

* if every finitely presented right module has projective dimension at most $`n`, then the global
  dimension of {name}`TauCeti.ModCat` $`C` is at most $`n`
  ({forward}`TauCeti.ModCat.globalDimension_le_of_forall_isFinitelyPresentedFunctor`);
* if the representable modules over both $`C` and $`C^{\mathrm{op}}` are Noetherian, the global
  dimensions of left and right modules agree ({forward}`TauCeti.ModCat.globalDimension_op`).

## References

* M. Auslander, _On the dimension of modules and algebras (III). Global dimension_, Nagoya Math.
  J. 9 (1955), 67–77, §2, Theorem 4 and Corollary 5, p. 70, for left and right Noetherian rings.
* T. Y. Lam, _Lectures on modules and rings_, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D, Theorem (5.59) and Corollary (5.60), p. 184.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.ModCat

variable (C : Type u) [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]
  [∀ X : C, IsNoetherianObject ((yoneda C).obj X)]

/-- *Auslander's theorem.* If every representable module $`\operatorname{Hom}(-, X)` is Noetherian,
then the global dimension of the category of left modules equals the weak global dimension. -/
theorem globalDimension_eq_weakGlobalDimension :
    Abelian.globalDimension (ModCat.{v} C) = weakGlobalDimension C := by
  refine le_antisymm ?_ (weakGlobalDimension_le_globalDimension C)
  rw [globalDimension_eq_iSup_cyclic]
  refine iSup₂_le fun X I ↦ ?_
  -- A cyclic module is a quotient of the Noetherian module `Hom(-, X)`, so finitely generated.
  have := isNoetherianObject_of_epi (cokernel.π I.arrow)
  rw [← flatDimension_eq_projectiveDimension_of_isFinitelyGeneratedFunctor _
    (isFinitelyGeneratedFunctor_of_isNoetherianObject _)]
  exact flatDimension_le_weakGlobalDimension _

/-- If every representable module $`\operatorname{Hom}(-, X)` is Noetherian and every finitely
presented right module has projective dimension at most {lean}`n`, then the global dimension of the
category of left modules is at most {lean}`n`. -/
theorem globalDimension_le_of_forall_isFinitelyPresentedFunctor (n : ℕ)
    (h : ∀ G : ModCat.{v} Cᵒᵖ, IsFinitelyPresentedFunctor G.obj → HasProjectiveDimensionLE G n) :
    Abelian.globalDimension (ModCat.{v} C) ≤ n :=
  (globalDimension_eq_weakGlobalDimension C).trans_le
    (weakGlobalDimension_le_of_finitelyPresented_hasProjectiveDimensionLE C n h)

/-- If the representable modules over both {lean}`C` and $`C^{\mathrm{op}}` are Noetherian, then the
categories of left and right modules have the same global dimension. -/
theorem globalDimension_op [∀ X : Cᵒᵖ, IsNoetherianObject ((yoneda Cᵒᵖ).obj X)] :
    Abelian.globalDimension (ModCat.{v} Cᵒᵖ) = Abelian.globalDimension (ModCat.{v} C) := by
  rw [globalDimension_eq_weakGlobalDimension, globalDimension_eq_weakGlobalDimension,
    weakGlobalDimension_op]

end TauCeti.ModCat
