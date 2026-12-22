/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The antipode of a group algebra

The group algebra $`k[G]` of a group is a Hopf algebra whose antipode $`S` is the linear extension
of inversion, $`S(g) = g^{-1}` ({name}`MonoidAlgebra.antipode_single`); it reverses products and
squares to the identity. This file records how $`S` interacts with the operations that move elements
between group algebras: it commutes with mapping the coefficients along a ring homomorphism
$`k \to K` and with transporting along an isomorphism of groups, and it fixes the character sum
$`\sum_{h \in H} \chi(h) h` of a character that takes the same value on $`h` and $`h^{-1}`.

Through $`v \cdot g = g^{-1} v`, a representation becomes a right module over $`k[G]`, and an
element $`x` acts on the right as $`S(x)` acts on the left. This is how the antipode enters tensor
products over a group algebra; the norm element and the signed sum of a subgroup of a permutation
group, the two factors of a Young symmetrizer, are both fixed by $`S`.

## Main results

* {forward}`MonoidAlgebra.antipode_antipode` and {forward}`MonoidAlgebra.antipode_bijective`: the
  antipode is involutive, hence bijective.
* {forward}`MonoidAlgebra.antipode_mapRingHom`, {forward}`MonoidAlgebra.antipode_mapAlgHom` and
  {forward}`MonoidAlgebra.antipode_domCongr`: the antipode commutes with mapping the coefficients
  and with transport along a group isomorphism.
* {forward}`TauCeti.antipode_subgroupCharSum`: the antipode fixes $`\sum_{h \in H} \chi(h) h` when
  $`\chi(h^{-1}) = \chi(h)` on $`H`.
-/

public section

namespace MonoidAlgebra

/-- The antipode inverts the group index and applies the coefficient antipode. -/
@[simp]
theorem coeff_antipode {R A G : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
    [Group G] (x : MonoidAlgebra A G) (g : G) :
    (HopfAlgebra.antipode R x).coeff g = HopfAlgebra.antipode R (x.coeff g⁻¹) := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single h r =>
    by_cases hh : h = g⁻¹ <;> simp [inv_eq_iff_eq_inv, hh]

/-- The antipode of a group algebra is involutive: $`S(S(x)) = x`. This is the cocommutative case
{name}`TauCeti.HopfAlgebra.antipode_antipode_of_isCocomm`, which is the simp lemma. -/
theorem antipode_antipode {k G : Type*} [CommSemiring k] [Group G] (x : MonoidAlgebra k G) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x :=
  TauCeti.HopfAlgebra.antipode_antipode_of_isCocomm x

/-- The antipode of a group algebra is bijective, being involutive. -/
theorem antipode_bijective {k G : Type*} [CommSemiring k] [Group G] :
    Function.Bijective (HopfAlgebra.antipode k : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) :=
  Function.Involutive.bijective antipode_antipode

/-- The antipode commutes with mapping the coefficients of a group algebra along a ring
homomorphism. -/
@[simp]
theorem antipode_mapRingHom {k K G : Type*} [CommSemiring k] [CommSemiring K] [Group G]
    (f : k →+* K) (x : MonoidAlgebra k G) :
    HopfAlgebra.antipode K (mapRingHom G f x) = mapRingHom G f (HopfAlgebra.antipode k x) := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g r => simp

/-- The antipode commutes with mapping the coefficients of a group algebra along an algebra
homomorphism. -/
@[simp]
theorem antipode_mapAlgHom {R A B G : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] [Group G] (f : A →ₐ[R] B) (x : MonoidAlgebra A G) :
    HopfAlgebra.antipode B (mapAlgHom G f x) = mapAlgHom G f (HopfAlgebra.antipode A x) :=
  antipode_mapRingHom f.toRingHom x

/-- The antipode commutes with transport along an isomorphism of groups. -/
@[simp]
theorem antipode_domCongr {R S A G H : Type*} [CommSemiring R] [CommSemiring S] [Semiring A]
    [HopfAlgebra R A] [Algebra S A] [Group G] [Group H] (e : G ≃* H) (x : MonoidAlgebra A G) :
    HopfAlgebra.antipode R (domCongr S A e x) = domCongr S A e (HopfAlgebra.antipode R x) := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g r => simp

end MonoidAlgebra

namespace TauCeti

/-- *The antipode fixes a character sum* $`\sum_{h \in H} \chi(h) h` when the character takes the
same value on each element of {lean}`H` and on its inverse, as the trivial character and the sign
character of a permutation group do. -/
theorem antipode_subgroupCharSum {k G : Type*} [CommSemiring k] [Group G] (χ : G →* k)
    (H : Subgroup G) [Fintype H] (hχ : ∀ h ∈ H, χ h⁻¹ = χ h) :
    HopfAlgebra.antipode k (subgroupCharSum χ H) = subgroupCharSum χ H := by
  rw [subgroupCharSum_def, map_sum]
  refine Fintype.sum_equiv (Equiv.inv H) _ _ fun h => ?_
  simp [MonoidAlgebra.of_apply, hχ h h.property]

end TauCeti
