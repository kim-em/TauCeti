/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Frobenius.Basic
public import TauCeti.Algebra.HopfAlgebra.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# All modules over a finite-dimensional Hopf algebra form a Frobenius category ({name}`ModuleCat`)

Let $`H` be a finite-dimensional Hopf algebra over a field $`k`. By the Larson–Sweedler theorem
({name}`TauCeti.exists_isFrobeniusFunctional_of_hopfAlgebra`), $`H` admits a Frobenius functional.
Specializing {name}`ModuleCat.projective_iff_injective_of_isFrobeniusFunctional` and
{name}`ModuleCat.abelian_isFrobenius` therefore shows that in $`\operatorname{ModuleCat}_{w}(H)`
(for any universe $`w` in which $`H` is small), an arbitrary left $`H`-module is projective if and
only if it is injective, and the canonical abelian exact structure on {name}`ModuleCat` of
$`H`-modules in universe $`w` is Frobenius.

## Main declarations

* {forward}`ModuleCat.projective_iff_injective_of_hopfAlgebra`: over a finite-dimensional Hopf
  algebra, an object of $`\operatorname{ModuleCat}_{w}(H)` (not necessarily finitely generated) is
  projective if and only if it is injective.
* {forward}`ModuleCat.abelian_isFrobenius_of_hopfAlgebra`: the canonical exact structure on
  {name}`ModuleCat` of $`H`-modules in universe $`w` is Frobenius.

## References

* M. Khovanov, _Hopfological algebra and categorification at a root of unity: the first steps_,
  J. Knot Theory Ramifications 25 (2016), Proposition 1.
* R. G. Larson and M. E. Sweedler, _An associative orthogonal bilinear form for Hopf algebras_,
  Amer. J. Math. 91 (1969), 75–94.
* D. Happel, _Triangulated Categories in the Representation Theory of Finite Dimensional Algebras_,
  Chapter I, Section 2.
-/

public section

open CategoryTheory

namespace ModuleCat

open TauCeti

universe w

variable (k : Type*) [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Small.{w} H]

include k in
/-- Over a finite-dimensional Hopf algebra, an object of {lean}`ModuleCat.{w} H` (not necessarily
finitely generated) is projective if and only if it is injective. -/
theorem projective_iff_injective_of_hopfAlgebra (X : ModuleCat.{w} H) :
    Projective X ↔ Injective X := by
  obtain ⟨_, hφ⟩ := exists_isFrobeniusFunctional_of_hopfAlgebra k H
  exact projective_iff_injective_of_isFrobeniusFunctional hφ X

include k in
/-- Over a finite-dimensional Hopf algebra, the canonical exact structure on {lean}`ModuleCat.{w} H`
is Frobenius. -/
theorem abelian_isFrobenius_of_hopfAlgebra :
    (ExactStructure.abelian (ModuleCat.{w} H)).IsFrobenius := by
  obtain ⟨_, hφ⟩ := exists_isFrobeniusFunctional_of_hopfAlgebra k H
  exact abelian_isFrobenius hφ

end ModuleCat
