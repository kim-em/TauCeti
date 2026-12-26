/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The group functor of formal coordinate changes

The formal coordinates $`\varphi = a_1 X + a_2 X^2 + \cdots`, $`a_1` a unit, over a commutative ring
$`R` form the group {name}`TauCeti.FormalCoordinate` $`R` under composition, and base change of
coefficients along a ring homomorphism $`f : R \to S` is a group homomorphism
{name}`TauCeti.FormalCoordinate.map` $`f`. This file packages them as the group functor
$`\operatorname{Aut}(O) : R \mapsto` {name}`TauCeti.FormalCoordinate` $`R` on commutative rings,
nonreduced ones included: the automorphisms of the formal disc preserving its origin. Its
restriction to the commutative algebras over a commutative ring $`k`, along the forgetful functor
{name}`CategoryTheory.forget₂` from
{name (scope := "Mathlib.Algebra.Category.CommAlgCat.Basic")}`CommAlgCat`
$`k` to {name}`CommRingCat`, acts on the loop groups $`LG(R)` and $`L^+G(R)` of an affine group
by coordinate changes, and the corresponding semidirect products are functors of $`R` along it.

## Main definitions

* {forward}`TauCeti.FormalCoordinate.groupFunctor`: the group functor $`\operatorname{Aut}(O)` on
  {name}`CommRingCat`.

## References

* E. Frenkel, _Langlands correspondence for loop groups_, Cambridge University Press (2007),
  §§3.5.3–3.5.4.
-/

public section

open CategoryTheory

universe w

namespace TauCeti.FormalCoordinate

/-- The group functor $`\operatorname{Aut}(O) : R \mapsto` {name}`TauCeti.FormalCoordinate` $`R` of
formal coordinate changes on commutative rings, acting on morphisms by base change of the
coefficients. -/
noncomputable abbrev groupFunctor : CommRingCat.{w} ⥤ GrpCat.{w} where
  obj R := GrpCat.of (FormalCoordinate R)
  map f := GrpCat.ofHom (map f.hom)
  map_id R := GrpCat.ext fun φ ↦ by simp
  map_comp f g := GrpCat.ext fun φ ↦ by
    rw [CommRingCat.hom_comp]
    exact map_comp _ _ φ

/-- The group $`\operatorname{Aut}(O)(R)` is the group of formal coordinates over {lean}`R`. -/
lemma groupFunctor_obj (R : CommRingCat.{w}) :
    groupFunctor.obj R = GrpCat.of (FormalCoordinate R) :=
  (rfl)

/-- A morphism $`f : R \longrightarrow S` acts on $`\operatorname{Aut}(O)` by applying {lean}`f` to
the coefficients. -/
lemma groupFunctor_map_apply {R S : CommRingCat.{w}} (f : R ⟶ S) (φ : FormalCoordinate R) :
    groupFunctor.map f φ = map f.hom φ :=
  (rfl)

end TauCeti.FormalCoordinate
