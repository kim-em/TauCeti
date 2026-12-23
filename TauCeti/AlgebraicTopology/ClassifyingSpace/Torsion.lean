/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Schreier
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.SerreClass.Torsion
public import TauCeti.RepresentationTheory.Homological.GroupHomology.LocallyFinite
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of the classifying space of a locally finite group is torsion

Let $`G` be a finite group. The singular homology of Milnor's classifying space
$`\operatorname{classifyingSpace}(G)` with coefficients in a commutative ring $`k` is killed by the
order of $`G` in every positive degree: $`\#G \cdot x = 0` for $`x \in H_{n+1}(BG; k)`
({forward}`TauCeti.natCard_nsmul_classifyingSpace_singularHomology_eq_zero`). It vanishes when
$`\#G` is a unit of $`k`
({forward}`TauCeti.subsingleton_classifyingSpace_singularHomology_of_isUnit_natCard`), for instance
with rational coefficients, or with coefficients in $`\mathbb{F}_2` when $`G` has odd order.

More generally, let $`G` be locally finite, every finitely generated subgroup being finite
({name}`TauCeti.Group.IsLocallyFinite`). Then $`H_{n+1}(BG; k)` is a torsion group
({forward}`TauCeti.isAddTorsion_classifyingSpace_singularHomology`), and it vanishes when the order
of every element of $`G` is a unit of $`k`
({forward}`TauCeti.subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_orderOf`).

These are transported from group homology, through the identification $`H_n(BG; k) \cong H_n(G, k)`
({name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`), where the order of a finite
group kills positive-degree homology because corestriction after transfer to the trivial subgroup is
multiplication by $`\#G` ({name}`groupHomology.natCard_nsmul_eq_zero`), and where every class of a
locally finite group comes from a finite subgroup
({name}`groupHomology.exists_finite_subgroup_map_eq`).

For an abelian group $`A`, the classifying space $`B(\operatorname{Multiplicative}(A))` is an
Eilenberg--MacLane space $`K(A, 1)`. Serre's axiom on the homology of $`K(A, 1)` for a class $`C` of
abelian groups asks that $`A \in C` imply $`H_{n+1}(K(A, 1)) \in C`.

* For the class {name}`AddCommGrpCat.isTorsion` of torsion groups it holds for every $`A`
  ({forward}`TauCeti.isTorsion_classifyingSpace_singularHomology`): a torsion abelian group is
  locally finite.
* For the class {forward_lean}`AddCommGrpCat.isKilledBySomePower d` it holds for finite $`A`
  ({forward}`TauCeti.isKilledBySomePower_classifyingSpace_singularHomology_of_finite`): the order of
  $`A` then divides a power of $`d`. Over a hereditary ring such as $`\mathbb{Z}` it holds for every
  $`A`, since the exponent of $`A` kills the positive-degree homology of $`K(A, 1)`; this is proved
  in {module -checked}`TauCeti.AlgebraicTopology.ClassifyingSpace.Exponent`.

If the order of every element of $`A` is a unit of $`k`, then the positive-degree $`k`-homology of
$`K(A, 1)` vanishes
({forward}`TauCeti.subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_addOrderOf`), as
does the positive-degree group homology of $`A` with trivial coefficients $`k`
({forward}`TauCeti.subsingleton_groupHomology_of_forall_isUnit_addOrderOf`); for instance the
positive-degree mod-two homology of $`K(A, 1)` vanishes for every abelian group $`A` all of whose
elements have odd order.

## Main results

* {forward}`TauCeti.natCard_nsmul_classifyingSpace_singularHomology_eq_zero`: $`\#G` kills
  $`H_{n+1}(BG; k)`.
* {forward}`TauCeti.subsingleton_classifyingSpace_singularHomology_of_isUnit_natCard`:
  $`H_{n+1}(BG; k) = 0` when $`\#G` is a unit of $`k`.
* {forward}`TauCeti.isAddTorsion_classifyingSpace_singularHomology`: $`H_{n+1}(BG; k)` is a torsion
  group for locally finite $`G`.
* {forward}`TauCeti.subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_orderOf`:
  $`H_{n+1}(BG; k) = 0` for locally finite $`G` when the order of every element is a unit of $`k`.
* {forward}`TauCeti.isTorsion_classifyingSpace_singularHomology`: if $`A` is a torsion abelian
  group, so is $`H_{n+1}(K(A, 1); k)`.
* {forward}`TauCeti.isKilledBySomePower_classifyingSpace_singularHomology_of_finite`: if a finite
  abelian group $`A` is annihilated by some power of $`d`, so is $`H_{n+1}(K(A, 1); k)`.
* {forward}`TauCeti.subsingleton_groupHomology_of_forall_isUnit_addOrderOf`: $`H_{n+1}(A, k) = 0`
  when the order of every element of the abelian group $`A` is a unit of $`k`.
* {forward}`TauCeti.subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_addOrderOf`:
  $`H_{n+1}(K(A, 1); k) = 0` when the order of every element of $`A` is a unit of $`k`.

## References

* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Chapter III, Section 10.
* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258--294.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe u

variable (k : Type u) [CommRing k]

section LocallyFinite

variable {G : Type u} [Group G] [Group.IsLocallyFinite G]

/-- *The positive-degree homology of the classifying space of a locally finite group is
torsion.* In particular this holds for finite groups and for torsion abelian groups. -/
theorem isAddTorsion_classifyingSpace_singularHomology (n : ℕ) :
    IsAddTorsion (((singularChains k).obj (TopCat.of (classifyingSpace G))).homology (n + 1)) :=
  let e := (classifyingSpaceSingularHomologyIsoGroupHomology k G (n + 1)).toLinearEquiv.symm
  IsAddTorsion.of_surjective (f := e.toLinearMap.toAddMonoidHom) e.surjective
    (groupHomology.isAddTorsion_groupHomology_succ (Rep.trivial k G k) n)

/-- *The positive-degree homology of the classifying space of a locally finite group vanishes
when the orders of its elements are invertible*: $`H_{n+1}(BG; k) = 0` when the order of every
element of {lean}`G` is a unit of {lean}`k`. -/
theorem subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_orderOf
    (h : ∀ g : G, IsUnit (orderOf g : k)) (n : ℕ) :
    Subsingleton (((singularChains k).obj (TopCat.of (classifyingSpace G))).homology (n + 1)) :=
  have := groupHomology.subsingleton_of_forall_isUnit_orderOf (Rep.trivial k G k) h n
  (classifyingSpaceSingularHomologyIsoGroupHomology k G (n + 1)).toLinearEquiv.toEquiv.subsingleton

end LocallyFinite

section Finite

variable {G : Type u} [Group G] [Finite G]

/-- *The order of a finite group kills the positive-degree homology of its classifying space*:
$`\#G \cdot x = 0` for every $`x \in H_{n+1}(BG; k)`. -/
theorem natCard_nsmul_classifyingSpace_singularHomology_eq_zero {n : ℕ}
    (x : ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology (n + 1)) :
    Nat.card G • x = 0 := by
  apply (classifyingSpaceSingularHomologyIsoGroupHomology k G (n + 1)).toLinearEquiv.injective
  rw [map_nsmul, groupHomology.natCard_nsmul_eq_zero, map_zero]

/-- *The positive-degree homology of the classifying space of a finite group vanishes when the
order of the group is a unit of the coefficients*: $`H_{n+1}(BG; k) = 0` when $`\#G` is invertible
in {lean}`k`. -/
theorem subsingleton_classifyingSpace_singularHomology_of_isUnit_natCard
    (h : IsUnit (Nat.card G : k)) (n : ℕ) :
    Subsingleton (((singularChains k).obj (TopCat.of (classifyingSpace G))).homology (n + 1)) :=
  subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_orderOf k
    (isUnit_natCard_iff_forall_isUnit_orderOf.1 h) n

end Finite

/-- *Serre's $`K(A, 1)` axiom for the torsion groups.* If {lean}`A` is a torsion abelian group, then
so is the positive-degree homology of the Eilenberg--MacLane space
$`K(A, 1) = B(\operatorname{Multiplicative}(A))`, with coefficients in any commutative ring. -/
theorem isTorsion_classifyingSpace_singularHomology {A : AddCommGrpCat.{u}}
    (hA : AddCommGrpCat.isTorsion A) (n : ℕ) :
    AddCommGrpCat.isTorsion (AddCommGrpCat.of
      (((singularChains k).obj (TopCat.of (classifyingSpace (Multiplicative A)))).homology
        (n + 1))) :=
  have := Group.isLocallyFinite_multiplicative_iff.2 ((AddCommGrpCat.prop_isTorsion_iff A).1 hA)
  (AddCommGrpCat.prop_isTorsion_iff _).2 (isAddTorsion_classifyingSpace_singularHomology k n)

/-- *An abelian group whose element orders are invertible in {lean}`k` is {lean}`k`-acyclic.* If the
order of every element of an abelian group {lean}`A` is a unit of {lean}`k`, then the
positive-degree group homology of {lean}`A` with trivial coefficients {lean}`k` vanishes. Over a
nonzero ring the hypothesis forces {lean}`A` to be a torsion group. -/
theorem subsingleton_groupHomology_of_forall_isUnit_addOrderOf
    {A : Type u} [AddCommGroup A] (h : ∀ a : A, IsUnit (addOrderOf a : k)) (n : ℕ) :
    Subsingleton (groupHomology (Rep.trivial k (Multiplicative A) k) (n + 1)) := by
  cases subsingleton_or_nontrivial k
  · exact Module.subsingleton k _
  -- over a nonzero ring the orders are nonzero, so `A` is torsion, hence locally finite
  have := Group.isLocallyFinite_multiplicative_iff.2 fun a ↦
    not_not.1 <| addOrderOf_eq_zero_iff.not.1 fun h0 ↦ (h a).ne_zero (by rw [h0, Nat.cast_zero])
  exact groupHomology.subsingleton_of_forall_isUnit_orderOf _
    (fun g ↦ orderOf_ofAdd_eq_addOrderOf g.toAdd ▸ h g.toAdd) n

/-- *$`K(A, 1)` is {lean}`k`-acyclic when the orders of the elements of {lean}`A` are invertible in
{lean}`k`.* If the order of every element of an abelian group {lean}`A` is a unit of {lean}`k`, then
the positive-degree {lean}`k`-homology of the Eilenberg--MacLane space
$`K(A, 1) = B(\operatorname{Multiplicative}(A))` vanishes: $`H_{n+1}(K(A, 1); k) = 0`. Over a
nonzero ring the hypothesis forces {lean}`A` to be a torsion group. -/
theorem subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_addOrderOf
    {A : Type u} [AddCommGroup A] (h : ∀ a : A, IsUnit (addOrderOf a : k)) (n : ℕ) :
    Subsingleton (((singularChains k).obj
      (TopCat.of (classifyingSpace (Multiplicative A)))).homology (n + 1)) :=
  have := subsingleton_groupHomology_of_forall_isUnit_addOrderOf k h n
  (classifyingSpaceSingularHomologyIsoGroupHomology k _ (n + 1)).toLinearEquiv.toEquiv.subsingleton

/-- *Serre's $`K(A, 1)` axiom for the groups annihilated by a power of {lean}`d`, for finite
{lean}`A`.* If a finite abelian group {lean}`A` is annihilated by some power of {lean}`d`, then so
is the positive-degree homology of the Eilenberg--MacLane space
$`K(A, 1) = B(\operatorname{Multiplicative}(A))`, with coefficients in any commutative ring. -/
theorem isKilledBySomePower_classifyingSpace_singularHomology_of_finite {d : ℕ}
    {A : AddCommGrpCat.{u}} [Finite A] (hA : AddCommGrpCat.isKilledBySomePower d A) (n : ℕ) :
    AddCommGrpCat.isKilledBySomePower d (AddCommGrpCat.of
      (((singularChains k).obj (TopCat.of (classifyingSpace (Multiplicative A)))).homology
        (n + 1))) := by
  obtain ⟨m, hm⟩ := (AddCommGrpCat.prop_isKilledBySomePower_iff d A).1 hA
  -- The order of `A` divides `(d ^ m) ^ r`, where `r` is the rank of `A`.
  obtain ⟨c, hc⟩ : Nat.card A ∣ d ^ (m * AddGroup.rank A) := by
    rw [pow_mul]
    exact card_dvd_exponent_nsmul_rank' A fun a ↦ by
      simpa [← natCast_zsmul] using hm a
  refine (AddCommGrpCat.prop_isKilledBySomePower_iff d _).2 ⟨m * AddGroup.rank A, fun x ↦ ?_⟩
  have hx := natCard_nsmul_classifyingSpace_singularHomology_eq_zero k x
  rw [Nat.card_congr Multiplicative.toAdd] at hx
  rw [← Nat.cast_pow, natCast_zsmul, hc, mul_nsmul, hx, nsmul_zero]

end TauCeti
