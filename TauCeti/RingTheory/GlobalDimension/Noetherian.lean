/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GlobalDimension.Weak

import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Noetherian
import scripts.DocRoles

set_option doc.verso true

/-!
# Auslander's theorem: the global dimension of a left Noetherian ring

Over a left Noetherian ring $`A`, the left global dimension {name}`TauCeti.globalDimension` of $`A`
equals the weak global dimension {name}`TauCeti.weakGlobalDimension` of $`A`
({forward}`TauCeti.globalDimension_eq_weakGlobalDimension`). The global dimension is computed on the
finitely generated modules, and a finitely generated module over a left Noetherian ring has a
resolution by finitely generated free modules, so its projective and flat dimensions agree.

## Main results

* {forward}`TauCeti.globalDimension_eq_weakGlobalDimension`: *Auslander's theorem*, over a left
  Noetherian ring the global dimension equals the weak global dimension.
* {forward}`TauCeti.weakGlobalDimension_eq_one_of_isDedekindDomain`: a Dedekind domain that is not a
  field, for instance $`\mathbb{Z}`, has weak global dimension one.

## Implementation notes

Following the category-first convention of this part of the library, the ring theorem is not proved
directly. Left $`A`-modules in a universe $`v` in which $`A` is small are the modules over the small
model in $`v` of the one-object category $`\operatorname{SingleObj}(A^{\mathrm{mop}})`
({name}`TauCeti.moduleCatEquivModCatSmallModel`), whose representable modules are Noetherian objects
when $`A` is left Noetherian. Both dimensions are invariants of that category
({name}`CategoryTheory.Equivalence.globalDimension_eq`,
{name}`TauCeti.weakGlobalDimension_eq_smallModel`), so the theorem is Auslander's theorem for
modules over a preadditive category, {name}`TauCeti.ModCat.globalDimension_eq_weakGlobalDimension`.

## References

* M. Auslander, _On the dimension of modules and algebras (III). Global dimension_, Nagoya Math.
  J. 9 (1955), 67–77, §2, Theorem 4, p. 70.
* T. Y. Lam, _Lectures on modules and rings_, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D, Theorem (5.59), p. 184 (stated there for right Noetherian rings and right modules).
-/

public section

universe v u

open CategoryTheory

namespace TauCeti

/-- *Auslander's theorem.* Over a left Noetherian ring, the (left) global dimension equals the
weak global dimension. Auslander, _On the dimension of modules and algebras III_, Theorem 4. -/
theorem globalDimension_eq_weakGlobalDimension (A : Type u) [Ring A] [Small.{v} A]
    [IsNoetherianRing A] : globalDimension.{v} A = weakGlobalDimension.{v} A := by
  rw [weakGlobalDimension_eq_smallModel, ← ModCat.globalDimension_eq_weakGlobalDimension]
  exact (moduleCatEquivModCatSmallModel.{v} A).globalDimension_eq

/-- *A Dedekind domain that is not a field has weak global dimension one*, for instance
$`\mathbb{Z}`. -/
theorem weakGlobalDimension_eq_one_of_isDedekindDomain {R : Type u} [CommRing R]
    [IsDedekindDomain R] [Small.{v} R] (hR : ¬ IsField R) : weakGlobalDimension.{v} R = 1 := by
  rw [← globalDimension_eq_weakGlobalDimension, globalDimension_eq_one_of_isDedekindDomain hR]

end TauCeti
