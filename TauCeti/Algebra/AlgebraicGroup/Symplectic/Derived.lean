/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Derived.Perfect
public import TauCeti.Algebra.AlgebraicGroup.Derived.Character
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Perfect
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import scripts.DocRoles

set_option doc.verso true

/-!
# Symplectic groups are scheme-theoretically perfect

Over every field, the scheme-theoretic derived subgroup of $`\operatorname{Sp}_{2m}` is the whole
group. Consequently every homomorphism from $`\operatorname{Sp}_{2m}` to a commutative affine group
is trivial, and every character is one. These statements include all characteristics and ranks, in
particular characteristic two.

Perfectness of the matrix group over an algebraic closure, together with reduced finite-type point
separation, proves the equality of defining Hopf ideals. It is essential to pass to the algebraic
closure: $`\operatorname{Sp}_2(\mathbb{F}_2)`, $`\operatorname{Sp}_2(\mathbb{F}_3)` and
$`\operatorname{Sp}_4(\mathbb{F}_2)` are not perfect as abstract groups. No assertion of perfectness
of rational-point groups over the original field is made here.

## Main results

* {forward}`TauCeti.Symplectic.derivedDefiningIdeal_eq_bot`: the derived subgroup of
  $`\operatorname{Sp}_{2m}` is $`\operatorname{Sp}_{2m}`.
* {forward}`TauCeti.Symplectic.hom_eq_unit_comp_counit`: every homomorphism from
  $`\operatorname{Sp}_{2m}` to a commutative affine group is trivial.
* {forward}`TauCeti.Symplectic.groupLike_eq_one`: $`\operatorname{Sp}_{2m}` has no nontrivial
  characters.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §§6d and 21.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, Chapter 10.

The proof follows the special-linear argument
{name (scope := "TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived")}`TauCeti.SpecialLinear.derivedDefiningIdeal_eq_bot`,
using {name}`TauCeti.GLSymplecticFin.commutator_eq_top` in place of perfectness of the special
linear group.
-/

public section

open CategoryTheory

namespace TauCeti.Symplectic

universe u

variable (k : Type u) [Field k] (m : ℕ)

/-- *The scheme-theoretic derived subgroup of $`\operatorname{Sp}_{2m}` is $`\operatorname{Sp}_{2m}`
over every field.* The zero Hopf ideal defines the whole group, so this retains the full subgroup
scheme structure, including its points with values in nonreduced algebras. -/
@[simp]
theorem derivedDefiningIdeal_eq_bot :
    CommHopfAlgCat.derivedDefiningIdeal (R := k) (coordinateHopfAlgebra k m) = ⊥ := by
  classical
  let K := AlgebraicClosure k
  let _ : IsReduced (coordinateHopfAlgebra k m) := isReduced_of_smooth k _
  have hSp : commutator (GLSymplecticFin m K) = ⊤ := GLSymplecticFin.commutator_eq_top_of_infinite
  let e := pointsMulEquiv k m (A := K)
  apply _root_.CommHopfAlgCat.derivedDefiningIdeal_eq_bot_of_commutator_eq_top (K := K)
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  rw [map_commutator_of_surjective e.surjective, hSp,
    Subgroup.map_top_of_surjective e.toMonoidHom e.surjective]

/-- Every homomorphism from $`\operatorname{Sp}_{2m}` to a commutative affine group is trivial, in
every characteristic. The target need not be of finite type. -/
theorem hom_eq_unit_comp_counit {C : _root_.CommHopfAlgCat.{u} k}
    [Coalgebra.IsCocomm k C] (f : C ⟶ coordinateHopfAlgebra k m) :
    f = _root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom k (coordinateHopfAlgebra k m)).comp
        (Bialgebra.counitBialgHom k C)) := by
  exact (_root_.CommHopfAlgCat.derivedDefiningIdeal_eq_bot_iff_forall_hom_eq_unit_comp_counit
    (coordinateHopfAlgebra k m)).mp (derivedDefiningIdeal_eq_bot k m) C f

/-- The symplectic group has no nontrivial algebraic characters over any field. -/
theorem groupLike_eq_one (x : GroupLike k (coordinateHopfAlgebra k m)) : x = 1 := by
  apply GroupLike.ext
  have hx := x.sub_one_mem_derivedDefiningIdeal
  rw [derivedDefiningIdeal_eq_bot, HopfIdeal.mem_bot, sub_eq_zero] at hx
  exact hx

end TauCeti.Symplectic
