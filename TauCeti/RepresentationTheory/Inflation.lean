/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.RepresentationTheory.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# Inflation along a surjection and invariants under its kernel

Let $`\pi`, a group homomorphism from $`G` to $`Q`, be a surjective group homomorphism with kernel
$`U`. Restriction along $`\pi`, Mathlib's {name}`Rep.resFunctor` applied to π, is _inflation_: it
views a representation of $`Q` as a representation of $`G` on which $`U` acts trivially. In the
other direction, the $`U`-invariants $`A^U` of a representation $`A` of $`G` carry an action of
$`G / U \simeq_{*} Q`.

This file shows that taking $`U`-invariants is adjoint to inflation on both sides:

* inflation is always left adjoint to $`U`-invariants, since a $`G`-equivariant map out of an
  inflated representation lands in the $`U`-invariants;
* if $`U` is finite of invertible order, inflation is also right adjoint to $`U`-invariants: a
  $`G`-equivariant map into an inflated representation is determined by its restriction to the
  $`U`-invariants, through the averaging projection $`A \to A^U`.

Consequently taking $`U`-invariants preserves all limits, and it preserves all colimits when $`U` is
finite of invertible order; in that case it is an exact functor.

These are the inflation/invariants adjunctions underlying Harish-Chandra induction and restriction
for finite groups with a split parabolic $`P = L \ltimes U`, where $`\pi`, a group homomorphism from
$`P` to $`L`, is the projection onto the Levi factor.

## Main definitions

* {forward}`Rep.kerInvariants` π hπ A: the representation of $`Q` on the $`\ker \pi`-invariants of
  $`A`.
* {forward}`Rep.kerInvariantsFunctor` k π hπ: the functor $`A \mapsto A^{\ker \pi}` from
  $`\operatorname{Rep}(k, G)` to $`\operatorname{Rep}(k, Q)`.
* {forward}`Rep.resKerInvariantsAdjunction` k π hπ: inflation along $`\pi` is left adjoint to
  {forward}`Rep.kerInvariantsFunctor`.
* {forward}`Rep.kerAverage` π hπ A: the averaging projection $`A \to A^{\ker \pi}`, for $`\ker \pi`
  finite of invertible order.
* {forward}`Rep.kerInvariantsResAdjunction` k π hπ: when $`\ker \pi` is finite of invertible order,
  inflation along $`\pi` is right adjoint to {forward}`Rep.kerInvariantsFunctor`.

## Main statements

* {forward}`Rep.kerInvariantsFunctor_additive`, {forward}`Rep.kerInvariantsFunctor_preservesLimits`:
  taking $`\ker \pi`-invariants is additive and preserves limits.
* {forward}`Rep.kerInvariantsFunctor_preservesColimits`: when $`\ker \pi` is finite of invertible
  order, taking $`\ker \pi`-invariants preserves colimits, so it is exact.

## References

* O. Dudas and J. Michel, _Lectures on finite reductive groups and their representations_
  (2015), §7.
-/

public section

open CategoryTheory

universe w u v v'

namespace Rep

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {Q : Type v'} [Group Q]
  (π : G →* Q) (hπ : Function.Surjective π)

/-- The representation of {lean}`Q` on the $`\ker \pi`-invariants of a representation {lean}`A` of
{lean}`G`, for a surjective homomorphism {lean}`π : G →* Q`; an element $`\pi g` acts as $`g` does.
-/
noncomputable abbrev kerInvariants (A : Rep.{w} k G) : Rep.{w} k Q :=
  Rep.of ((A.ρ.quotientToInvariants π.ker).comp
    (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toMonoidHom)

/-- The element {lean}`π g` acts on $`A^{\ker \pi}` as {lean}`g` acts on {lean}`A`.

This is not a {tactic}`simp` lemma: {tactic}`simp` proves it by unfolding {name}`Rep.kerInvariants`.
-/
theorem coe_kerInvariants_ρ_apply (A : Rep.{w} k G) (g : G)
    (v : Representation.invariants (A.ρ.comp π.ker.subtype)) :
    ((kerInvariants π hπ A).ρ (π g) v : A) = A.ρ g v := by
  simp

variable (k) in
/-- Taking invariants under the kernel of a surjective homomorphism {lean}`π : G →* Q`, as a functor
from representations of {lean}`G` to representations of {lean}`Q`. It is Mathlib's
{name}`Rep.quotientToInvariantsFunctor` for $`\ker \pi`, transported along {lean}`G ⧸ π.ker ≃* Q`.

The body is exposed so that the object at A of {forward}`Rep.kerInvariantsFunctor` k π hπ unfolds to
the submodule {forward}`Rep.kerInvariants` π hπ A of $`A`, whose elements consumers manipulate
directly. -/
@[expose]
noncomputable def kerInvariantsFunctor : Rep.{w} k G ⥤ Rep.{w} k Q where
  obj A := kerInvariants π hπ A
  map f := (resFunctor (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toMonoidHom).map
    ((quotientToInvariantsFunctor k π.ker).map f)

@[simp]
theorem kerInvariantsFunctor_obj (A : Rep.{w} k G) :
    (kerInvariantsFunctor k π hπ).obj A = kerInvariants π hπ A :=
  (rfl)

@[simp]
theorem coe_kerInvariantsFunctor_map_hom_apply {A B : Rep.{w} k G} (f : A ⟶ B)
    (v : Representation.invariants (A.ρ.comp π.ker.subtype)) :
    Subtype.val (((kerInvariantsFunctor k π hπ).map f).hom v) = f.hom v :=
  (rfl)

/-- Taking invariants under the kernel of a surjective homomorphism is an additive functor. -/
instance kerInvariantsFunctor_additive : (kerInvariantsFunctor.{w} k π hπ).Additive where

/-! ### Inflation is left adjoint to kernel invariants -/

/-- A {lean}`G`-equivariant map out of the inflation of a representation {lean}`M` of {lean}`Q`
lands in the $`\ker \pi`-invariants, and conversely; this is the hom-set bijection of
{forward}`Rep.resKerInvariantsAdjunction`. -/
noncomputable def resKerInvariantsHomEquiv (M : Rep.{w} k Q) (A : Rep.{w} k G) :
    (res π M ⟶ A) ≃ₗ[k] (M ⟶ kerInvariants π hπ A) where
  toFun f := Rep.ofHom ⟨f.hom.toLinearMap.codRestrict _ fun m u => by
      simpa [π.mem_ker.1 u.property] using (hom_comm_apply f (u : G) m).symm, fun q => by
    obtain ⟨g, rfl⟩ := hπ q
    ext m
    refine Eq.trans ?_ (coe_kerInvariants_ρ_apply π hπ A g _).symm
    exact hom_comm_apply f g m⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Rep.ofHom ⟨(Submodule.subtype _) ∘ₗ f.hom.toLinearMap, fun g => by
    ext m
    simpa using congrArg Subtype.val (hom_comm_apply f (π g) m)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_resKerInvariantsHomEquiv_apply_hom_apply {M : Rep.{w} k Q} {A : Rep.{w} k G}
    (f : res π M ⟶ A) (m : M) :
    ((resKerInvariantsHomEquiv π hπ M A f).hom m : A) = f.hom m :=
  (rfl)

@[simp]
theorem resKerInvariantsHomEquiv_symm_apply_hom_apply {M : Rep.{w} k Q} {A : Rep.{w} k G}
    (f : M ⟶ kerInvariants π hπ A) (m : M) :
    ((resKerInvariantsHomEquiv π hπ M A).symm f).hom m = f.hom m :=
  (rfl)

variable (k) in
/-- *Inflation is left adjoint to invariants.* For a surjective homomorphism {lean}`π : G →* Q`,
restriction along {lean}`π` is left adjoint to taking $`\ker \pi`-invariants. -/
noncomputable def resKerInvariantsAdjunction :
    resFunctor.{w} π ⊣ kerInvariantsFunctor k π hπ :=
  Adjunction.mkOfHomEquiv
    { homEquiv M A := (resKerInvariantsHomEquiv π hπ M A).toEquiv
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

@[simp]
theorem resKerInvariantsAdjunction_homEquiv (M : Rep.{w} k Q) (A : Rep.{w} k G) :
    (resKerInvariantsAdjunction k π hπ).homEquiv M A =
      (resKerInvariantsHomEquiv π hπ M A).toEquiv :=
  (rfl)

/-- The elementwise form of {name}`Rep.resKerInvariantsAdjunction_homEquiv`. It is not a
{tactic}`simp` lemma, since {tactic}`simp` rewrites its left-hand side by that lemma. -/
theorem coe_resKerInvariantsAdjunction_homEquiv_apply_hom_apply {M : Rep.{w} k Q} {A : Rep.{w} k G}
    (f : res π M ⟶ A) (m : M) :
    Subtype.val (((resKerInvariantsAdjunction k π hπ).homEquiv M A f).hom m) = f.hom m :=
  (rfl)

/-- The unit of {name}`Rep.resKerInvariantsAdjunction` views $`m : M` as a $`\ker \pi`-invariant
vector of the inflation of {lean}`M`. It is not a {tactic}`simp` lemma, since {tactic}`simp`
rewrites the functor objects in the type of its left-hand side. -/
theorem coe_resKerInvariantsAdjunction_unit_app_hom_apply (M : Rep.{w} k Q) (m : M) :
    Subtype.val (((resKerInvariantsAdjunction k π hπ).unit.app M).hom m) = m :=
  (rfl)

/-- The counit of {name}`Rep.resKerInvariantsAdjunction` is the inclusion $`A^{\ker \pi} \to A`. It
is not a {tactic}`simp` lemma, since {tactic}`simp` rewrites the functor objects in the type of its
left-hand side. -/
theorem resKerInvariantsAdjunction_counit_app_hom_apply (A : Rep.{w} k G)
    (v : Representation.invariants (A.ρ.comp π.ker.subtype)) :
    ((resKerInvariantsAdjunction k π hπ).counit.app A).hom v = (v : A) :=
  (rfl)

/-- Taking invariants under the kernel of a surjective homomorphism preserves limits. -/
instance kerInvariantsFunctor_preservesLimits :
    Limits.PreservesLimits (kerInvariantsFunctor.{w} k π hπ) :=
  (resKerInvariantsAdjunction k π hπ).rightAdjoint_preservesLimits

/-! ### Inflation is right adjoint to kernel invariants -/

section Finite

variable [Fintype π.ker] [Invertible (Fintype.card π.ker : k)]

/-- The averaging projection $`A \to A^{\ker \pi}`,
$`a \mapsto \frac{1}{\#(\ker \pi)} \cdot \sum_{u \in \ker \pi} u \cdot a`, as a morphism of
representations of {lean}`G` from {lean}`A` to the inflation of $`A^{\ker \pi}`. -/
noncomputable def kerAverage (A : Rep.{w} k G) : A ⟶ res π (kerInvariants π hπ A) :=
  Rep.ofHom ⟨(Representation.averageMap (A.ρ.comp π.ker.subtype)).codRestrict _
      (Representation.averageMap_invariant (A.ρ.comp π.ker.subtype)), fun g => by
    ext a
    refine Eq.trans ?_ (coe_kerInvariants_ρ_apply π hπ A g _).symm
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.codRestrict_apply]
    rw [Representation.averageMap_apply, Representation.averageMap_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAut.conjNormal (H := π.ker) g⁻¹).toEquiv _ _ fun u => ?_
    simp [← mul_apply_eq_comp, ← map_mul, mul_assoc]⟩

@[simp]
theorem coe_kerAverage_hom_apply (A : Rep.{w} k G) (a : A) :
    ((kerAverage π hπ A).hom a : A) = Representation.averageMap (A.ρ.comp π.ker.subtype) a :=
  (rfl)

/-- The averaging projection fixes the $`\ker \pi`-invariants. -/
@[simp]
theorem kerAverage_hom_apply_coe (A : Rep.{w} k G)
    (v : Representation.invariants (A.ρ.comp π.ker.subtype)) :
    (kerAverage π hπ A).hom (v : A) = v :=
  Subtype.ext (Representation.averageMap_id _ _ v.property)

/-- A {lean}`G`-equivariant map into the inflation of a representation {lean}`M` of {lean}`Q` is
determined by its restriction to the $`\ker \pi`-invariants, through the averaging projection; this
is the hom-set bijection of {forward}`Rep.kerInvariantsResAdjunction`. -/
noncomputable def kerInvariantsResHomEquiv (A : Rep.{w} k G) (M : Rep.{w} k Q) :
    (kerInvariants π hπ A ⟶ M) ≃ₗ[k] (A ⟶ res π M) where
  toFun f := kerAverage π hπ A ≫ (resFunctor π).map f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Rep.ofHom ⟨f.hom.toLinearMap ∘ₗ Submodule.subtype _, fun q => by
    obtain ⟨g, rfl⟩ := hπ q
    ext v
    simpa using hom_comm_apply f g v⟩
  left_inv f := by
    ext v
    exact congrArg f.hom (kerAverage_hom_apply_coe π hπ A v)
  right_inv f := by
    ext a
    have h (u : π.ker) : f.hom (A.ρ u a) = f.hom a := by
      simp [hom_comm_apply f (u : G) a, π.mem_ker.1 u.property]
    refine (congrArg f.hom (coe_kerAverage_hom_apply π hπ A a)).trans ?_
    rw [Representation.averageMap_apply]
    simp [h, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]

@[simp]
theorem kerInvariantsResHomEquiv_apply {A : Rep.{w} k G} {M : Rep.{w} k Q}
    (f : kerInvariants π hπ A ⟶ M) :
    kerInvariantsResHomEquiv π hπ A M f = kerAverage π hπ A ≫ (resFunctor π).map f :=
  (rfl)

@[simp]
theorem kerInvariantsResHomEquiv_symm_apply_hom_apply {A : Rep.{w} k G} {M : Rep.{w} k Q}
    (f : A ⟶ res π M) (v : Representation.invariants (A.ρ.comp π.ker.subtype)) :
    ((kerInvariantsResHomEquiv π hπ A M).symm f).hom v = f.hom v :=
  (rfl)

variable (k) in
/-- *Inflation is right adjoint to invariants under a kernel of invertible order.* For a surjective
homomorphism {lean}`π : G →* Q` whose kernel is finite of order invertible in {lean}`k`, taking
$`\ker \pi`-invariants is left adjoint to restriction along {lean}`π`. -/
noncomputable def kerInvariantsResAdjunction :
    kerInvariantsFunctor k π hπ ⊣ resFunctor.{w} π :=
  Adjunction.mkOfHomEquiv
    { homEquiv A M := (kerInvariantsResHomEquiv π hπ A M).toEquiv
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

@[simp]
theorem kerInvariantsResAdjunction_homEquiv (A : Rep.{w} k G) (M : Rep.{w} k Q) :
    (kerInvariantsResAdjunction k π hπ).homEquiv A M =
      (kerInvariantsResHomEquiv π hπ A M).toEquiv :=
  (rfl)

/-- The elementwise form of the inverse of {name}`Rep.kerInvariantsResAdjunction_homEquiv`. It is
not a {tactic}`simp` lemma, since {tactic}`simp` rewrites its left-hand side by that lemma. -/
theorem kerInvariantsResAdjunction_homEquiv_symm_apply_hom_apply {A : Rep.{w} k G}
    {M : Rep.{w} k Q} (f : A ⟶ res π M) (v : Representation.invariants (A.ρ.comp π.ker.subtype)) :
    (((kerInvariantsResAdjunction k π hπ).homEquiv A M).symm f).hom v = f.hom v :=
  (rfl)

/-- The unit of {name}`Rep.kerInvariantsResAdjunction` is the averaging projection
{name}`Rep.kerAverage`. -/
@[simp]
theorem kerInvariantsResAdjunction_unit_app (A : Rep.{w} k G) :
    (kerInvariantsResAdjunction k π hπ).unit.app A = kerAverage π hπ A :=
  (rfl)

/-- The counit of {name}`Rep.kerInvariantsResAdjunction` is the inclusion of the
$`\ker \pi`-invariants of an inflated representation {lean}`M`, which are all of {lean}`M`. It is
not a {tactic}`simp` lemma, since {tactic}`simp` rewrites the functor objects in the type of its
left-hand side. -/
theorem kerInvariantsResAdjunction_counit_app_hom_apply (M : Rep.{w} k Q)
    (v : Representation.invariants ((res π M).ρ.comp π.ker.subtype)) :
    ((kerInvariantsResAdjunction k π hπ).counit.app M).hom v = (v : M) :=
  (rfl)

/-- *Invariants under a kernel of invertible order are exact.* For a surjective homomorphism
{lean}`π : G →* Q` whose kernel is finite of order invertible in {lean}`k`, taking
$`\ker \pi`-invariants preserves colimits; together with
{name}`Rep.kerInvariantsFunctor_preservesLimits` this makes it an exact functor. -/
instance kerInvariantsFunctor_preservesColimits :
    Limits.PreservesColimits (kerInvariantsFunctor.{w} k π hπ) :=
  (kerInvariantsResAdjunction k π hπ).leftAdjoint_preservesColimits

end Finite

end Rep
