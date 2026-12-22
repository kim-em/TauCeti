/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Homology.HomotopyCategory.KInjective

set_option doc.verso true

/-!
# $`\operatorname{Hom}` out of a flat module preserves K-injective complexes

Let $`X` be a flat module over a commutative ring $`A`. The functor $`\operatorname{Hom}_A(X, -)`,
applied termwise to cochain complexes, sends K-injective complexes to K-injective complexes: its
left adjoint $`X \otimes_A -` is exact, so it preserves acyclic complexes
({name}`CochainComplex.isKInjective_map_of_adjunction`). For a K-injective complex $`J`, the complex
$`\operatorname{Hom}_A(X, J)` computes $`\operatorname{RHom}_A(X, J)` for any $`X`; when $`X` is
flat it is again K-injective, so maps into it in the derived category are homotopy classes of chain
maps.
-/

public section

open CategoryTheory

universe u

namespace CochainComplex

variable {A : Type u} [CommRing A]

/-- For a flat {lean}`A`-module {lean}`X`, the functor $`\operatorname{Hom}_A(X, -)`, applied
termwise, preserves K-injective complexes. -/
instance isKInjective_ihom_mapHomologicalComplex_obj (X : ModuleCat.{u} A) [Module.Flat A X]
    (J : CochainComplex (ModuleCat.{u} A) ℤ) [J.IsKInjective] :
    IsKInjective (((ihom X).mapHomologicalComplex _).obj J) :=
  isKInjective_map_of_adjunction (ihom.adjunction X) J

end CochainComplex
