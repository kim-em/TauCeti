/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Preadditive.Radical.Functor
-- Finiteness of the irreducible-morphism space between each pair of objects.
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Noetherian.Defs
-- Non-public: Mathlib's quotient operations occur only inside the declarations below, the API
-- here standing in for them, and the dimension bound only inside proofs.
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.CategoryTheory.Linear.FullyFaithful
import scripts.DocRoles

set_option doc.verso true

/-!
# The space of irreducible morphisms of a linear category

Between two objects $`X` and $`Y` of a $`k`-linear category with binary biproducts and local
endomorphism rings, the morphisms lying in the radical but not in its square are exactly the
irreducible ones
({name}`TauCeti.isIrreducibleMorphism_iff_mem_jacobsonRadical_and_notMem_jacobsonRadicalSq`). Under
those hypotheses the quotient $`\operatorname{rad}(X, Y) / \operatorname{rad}^2(X, Y)` is therefore
the $`k`-module whose nonzero classes are the irreducible morphisms $`X \longrightarrow Y`, and it
is the space the arrows $`X \to Y` of the Auslander-Reiten quiver are read off from. This file
builds that quotient, {forward}`TauCeti.irreducibleMorphismSpace` applied to $`k`, $`X` and $`Y`, on
top of the two submodules supplied by {module}`TauCeti.CategoryTheory.Preadditive.Radical.Basic`.

The three things the Auslander-Reiten quiver needs of it are here. First, the *detection* statement:
a class is nonzero exactly when the morphism representing it is irreducible, so the space is
nontrivial exactly when an irreducible morphism $`X \longrightarrow Y` exists — that is what makes
"there is an arrow $`X \to Y`" mean "there is an irreducible morphism $`X \longrightarrow Y`".
Second, *isomorphism invariance*: conjugating by isomorphisms $`X \cong X'` and $`Y \cong Y'`
induces a $`k`-linear equivalence $`\operatorname{Irr}(X, Y) \simeq_{k} \operatorname{Irr}(X', Y')`,
functorially, which is what lets the arrows be indexed by _isomorphism classes_ of indecomposables.
Third, *finiteness*: over a Noetherian ring the space is finitely generated whenever the ambient
morphism space is, and over a division ring its dimension is bounded by that of the ambient space.
This controls the irreducible-morphism space between each fixed pair of objects.

The detection statement is the only one that constrains the objects: it needs the two endomorphism
rings to be local (the indecomposables of a Krull-Schmidt category) and the category to have binary
biproducts, exactly as its input in {module}`TauCeti.CategoryTheory.Preadditive.Radical.Basic` does.
The construction of the quotient and its linear structure need none of that, so they are stated for
an arbitrary $`k`-linear category over a ring $`k`.

What is built not here but in {module -checked}`TauCeti.CategoryTheory.Preadditive.Radical.Bimodule`
is the bimodule structure of $`\operatorname{Irr}(X, Y)` over the residue division rings
$`\operatorname{End} X / \operatorname{rad}(\operatorname{End} X)` and
$`\operatorname{End} Y / \operatorname{rad}(\operatorname{End} Y)`, together with the positivity of
the rank over each of them. It is a rank over _those_ rings, not the $`k`-dimension computed below,
that the textbook convention counts the arrows $`X \to Y` of a _valued_ Auslander-Reiten quiver by;
the counts do agree whenever both residue division rings are $`k` itself, as happens for instance
over an algebraically closed $`k` when the two endomorphism algebras are finite-dimensional over it,
but that is only a sufficient condition — they also agree, vacuously, whenever
$`\operatorname{Irr}(X, Y)` vanishes. So no statement below claims to compute an arrow multiplicity:
what is proved is the $`k`-dimension, its bound by
$`\operatorname{finrank}(k, X \longrightarrow Y)`, and its positivity exactly when an irreducible
morphism exists.

## Main definitions

* {forward}`TauCeti.irreducibleMorphismSpace` applied to $`k`, $`X` and $`Y`: the space
  $`\operatorname{rad}(X, Y) / \operatorname{rad}^2(X, Y)` of irreducible morphisms, a $`k`-module.
* {forward}`TauCeti.irreducibleMorphismMk`: the class of a radical morphism, as a $`k`-linear map.
* {forward}`TauCeti.irreducibleMorphismLift`: the universal property, a $`k`-linear map out of the
  space from one on radical morphisms that kills the square of the radical, unique with its values
  by {forward}`TauCeti.irreducibleMorphismSpace_linearMap_ext`.
* {forward}`TauCeti.irreducibleMorphismSpaceCongr`: the $`k`-linear equivalence induced by a pair of
  isomorphisms of the source and the target.
* {forward}`CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv`: the $`k`-linear equivalence
  induced by an additive, $`k`-linear equivalence of categories.

## Main results

* {forward}`TauCeti.irreducibleMorphismMk_eq_zero_iff`: a class vanishes exactly when its
  representative lies in the square of the radical, and
  {forward}`TauCeti.irreducibleMorphismMk_eq_iff` the corresponding criterion for two classes to
  agree.
* {forward}`TauCeti.irreducibleMorphismSpace_linearMap_ext`: the uniqueness half of the universal
  property — a $`k`-linear map out of the space is determined by its values on classes of radical
  morphisms.
* {forward}`TauCeti.irreducibleMorphismMk_ne_zero_iff`: *the detection statement* — between objects
  with local endomorphism rings a class is nonzero exactly when its representative is an irreducible
  morphism.
* {forward}`TauCeti.nontrivial_irreducibleMorphismSpace_iff` and
  {forward}`TauCeti.subsingleton_irreducibleMorphismSpace_iff`: the space is nontrivial exactly when
  an irreducible morphism exists, and vanishes exactly when none does.
* {forward}`TauCeti.irreducibleMorphismSpaceCongr_refl`,
  {forward}`TauCeti.irreducibleMorphismSpaceCongr_trans` and
  {forward}`TauCeti.irreducibleMorphismSpaceCongr_symm`: the invariance is functorial in the two
  isomorphisms.
* {forward}`CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv_mk`,
  {forward}`CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv_refl` and
  {forward}`CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv_trans`: transport along an
  equivalence of categories is computed on representatives, is trivial for the identity equivalence,
  and is compatible with composition of equivalences.
* {forward}`TauCeti.exists_isIrreducibleMorphism_irreducibleMorphismMk_eq`: every nonzero class is
  represented by an irreducible morphism.
* {forward}`TauCeti.finrank_irreducibleMorphismSpace_le`: over a division ring the space is no
  larger than the morphism space it is carved out of, and
  {forward}`TauCeti.finrank_irreducibleMorphismSpace_pos_iff` that its dimension is positive exactly
  when an irreducible morphism $`X \longrightarrow Y` exists.

## Implementation notes

The quotient is formed inside the _submodule_ $`\operatorname{rad}(X, Y)`, so its elements are
classes of elements of the subtype of $`X \longrightarrow Y` cut out by
{name}`TauCeti.jacobsonRadicalSubmodule`; every statement below is therefore phrased with the
underlying morphism $`(f : X \longrightarrow Y)` of such an element, so that a caller never has to
see the subtype's own submodule, which is private. The alternative, quotienting the whole morphism
space by $`\operatorname{rad}^2`, is a different module — it has the non-radical morphisms in it as
well — and is not what an arrow of the Auslander-Reiten quiver counts.

{forward}`TauCeti.irreducibleMorphismSpace` is a plain definition rather than an abbreviation, with
its additive and $`k`-module structures transported by {name}`inferInstanceAs`, so that the quotient
is not unfolded by {tactic}`simp` in goals that mention it. Its body is not exposed, and the
submodule it divides by is private, so that no caller depends on the subtype-quotient
representation: the API below stands in for Mathlib's quotient operations, with
{forward}`TauCeti.irreducibleMorphismMk` for {name}`Submodule.Quotient.mk`,
{forward}`TauCeti.irreducibleMorphismMk_surjective` for quotient induction,
{forward}`TauCeti.irreducibleMorphismLift` for {name}`Submodule.liftQ` and
{forward}`TauCeti.irreducibleMorphismSpace_linearMap_ext` for {name}`Submodule.linearMap_qext`.

Conjugation by a pair of isomorphisms needs no quotient theory, so the equivalence of radicals it
induces, {name}`TauCeti.jacobsonRadicalSubmoduleCongr`, lives with the radical itself in
{module}`TauCeti.CategoryTheory.Preadditive.Radical.Basic`; the induced equivalence of quotients
built here is Mathlib's {name}`Submodule.Quotient.equiv` applied to it. Transport along a linear
equivalence of categories is built in the same way from
{name}`CategoryTheory.Functor.homLinearEquiv`, and the two constructions share one private helper,
which takes a linear equivalence of morphism spaces carrying the radical onto the radical and its
square onto its square. For an equivalence of categories the second condition is
{name}`CategoryTheory.Equivalence.jacobsonRadicalIdeal_pow_comap` at power two.

## References

* M. Auslander, I. Reiten, S. Smalø, _Representation Theory of Artin Algebras_, CUP (1995), V.7 and
  VII.1, where $`\operatorname{rad} / \operatorname{rad}^2` is introduced as the space the arrows of
  the Auslander-Reiten quiver are counted by.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, LMS Student Texts 65, CUP (2006), IV.1 and VII.1.
-/

public section

namespace TauCeti

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-! ### The quotient $`\operatorname{rad} / \operatorname{rad}^2` -/

section Defs

variable (k : Type*) [Ring k] [Linear k C] (X Y : C)

/-- *The square of the radical, as a submodule of the radical.* {name}`TauCeti.jacobsonRadicalSq` is
a subgroup of the whole morphism space $`X \longrightarrow Y`; this is its preimage in the submodule
{name}`TauCeti.jacobsonRadicalSubmodule`, which is what the quotient
$`\operatorname{rad}(X, Y) / \operatorname{rad}^2(X, Y)` divides by. The two describe the same
morphisms, by {forward}`TauCeti.mem_jacobsonRadicalSqSubmoduleIn`. It is private: the constructor,
eliminator and equality API below is stated in terms of the underlying morphism, so no consumer
needs the subtype-quotient representation. -/
private def jacobsonRadicalSqSubmoduleIn : Submodule k (jacobsonRadicalSubmodule k X Y) :=
  (jacobsonRadicalSqSubmodule k X Y).submoduleOf (jacobsonRadicalSubmodule k X Y)

/-- *The space of irreducible morphisms* $`X \longrightarrow Y`, the quotient
$`\operatorname{rad}(X, Y) / \operatorname{rad}^2(X, Y)`.

In a category with binary biproducts, between objects with local endomorphism rings, its nonzero
classes are exactly the irreducible morphisms
({forward}`TauCeti.irreducibleMorphismMk_ne_zero_iff`); it is the space the arrows $`X \to Y` of the
Auslander-Reiten quiver are read off from. -/
def irreducibleMorphismSpace : Type v :=
  jacobsonRadicalSubmodule k X Y ⧸ jacobsonRadicalSqSubmoduleIn k X Y

-- Instances are exposed, so they may not name the private `jacobsonRadicalSqSubmoduleIn`; they
-- transport the quotient's structures along its definition spelled out.
instance : AddCommGroup (irreducibleMorphismSpace k X Y) :=
  inferInstanceAs (AddCommGroup (jacobsonRadicalSubmodule k X Y ⧸
    (jacobsonRadicalSqSubmodule k X Y).submoduleOf (jacobsonRadicalSubmodule k X Y)))

instance : Module k (irreducibleMorphismSpace k X Y) :=
  inferInstanceAs (Module k (jacobsonRadicalSubmodule k X Y ⧸
    (jacobsonRadicalSqSubmodule k X Y).submoduleOf (jacobsonRadicalSubmodule k X Y)))

/-- *The class of a radical morphism* in the space of irreducible morphisms, as a {lean}`k`-linear
map. -/
def irreducibleMorphismMk :
    jacobsonRadicalSubmodule k X Y →ₗ[k] irreducibleMorphismSpace k X Y :=
  (jacobsonRadicalSqSubmoduleIn k X Y).mkQ

variable {k X Y}

/-- Membership in {name}`jacobsonRadicalSqSubmoduleIn` is membership of the underlying morphism in
the square of the radical. -/
@[simp]
private theorem mem_jacobsonRadicalSqSubmoduleIn {f : jacobsonRadicalSubmodule k X Y} :
    f ∈ jacobsonRadicalSqSubmoduleIn k X Y ↔ (f : X ⟶ Y) ∈ jacobsonRadicalSq X Y :=
  mem_jacobsonRadicalSqSubmodule

/-- Every element of the space of irreducible morphisms is the class of a radical morphism. This is
the induction principle for the space:
{tactic}`obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective x` replaces an element by the class of
a radical morphism. -/
theorem irreducibleMorphismMk_surjective :
    Function.Surjective (irreducibleMorphismMk k X Y) :=
  Submodule.mkQ_surjective _

/-- *A class vanishes exactly when its representative lies in the square of the radical.* -/
@[simp]
theorem irreducibleMorphismMk_eq_zero_iff {f : jacobsonRadicalSubmodule k X Y} :
    irreducibleMorphismMk k X Y f = 0 ↔ (f : X ⟶ Y) ∈ jacobsonRadicalSq X Y :=
  (Submodule.Quotient.mk_eq_zero (jacobsonRadicalSqSubmoduleIn k X Y)).trans
    mem_jacobsonRadicalSqSubmoduleIn

/-- *Two radical morphisms have the same class exactly when they differ by an element of the
square of the radical.* -/
@[simp]
theorem irreducibleMorphismMk_eq_iff {f g : jacobsonRadicalSubmodule k X Y} :
    irreducibleMorphismMk k X Y f = irreducibleMorphismMk k X Y g ↔
      (f : X ⟶ Y) - (g : X ⟶ Y) ∈ jacobsonRadicalSq X Y := by
  rw [← sub_eq_zero, ← map_sub, irreducibleMorphismMk_eq_zero_iff, Submodule.coe_sub]

/-- *The universal property of the space of irreducible morphisms*: a {lean}`k`-linear map on
radical morphisms that vanishes on the square of the radical descends to the quotient. Together with
{forward}`TauCeti.irreducibleMorphismLift_irreducibleMorphismMk` and
{name}`TauCeti.irreducibleMorphismMk_surjective` this is how a map out of
{name}`TauCeti.irreducibleMorphismSpace` is built and computed with. -/
def irreducibleMorphismLift {M : Type*} [AddCommGroup M] [Module k M]
    (g : jacobsonRadicalSubmodule k X Y →ₗ[k] M)
    (hg : ∀ f : jacobsonRadicalSubmodule k X Y, (f : X ⟶ Y) ∈ jacobsonRadicalSq X Y → g f = 0) :
    irreducibleMorphismSpace k X Y →ₗ[k] M :=
  (jacobsonRadicalSqSubmoduleIn k X Y).liftQ g fun f hf =>
    hg f (mem_jacobsonRadicalSqSubmoduleIn.1 hf)

/-- The map descending a {lean}`k`-linear map along {name}`TauCeti.irreducibleMorphismMk` is the map
itself. -/
@[simp]
theorem irreducibleMorphismLift_irreducibleMorphismMk {M : Type*} [AddCommGroup M] [Module k M]
    (g : jacobsonRadicalSubmodule k X Y →ₗ[k] M)
    (hg : ∀ f : jacobsonRadicalSubmodule k X Y, (f : X ⟶ Y) ∈ jacobsonRadicalSq X Y → g f = 0)
    (f : jacobsonRadicalSubmodule k X Y) :
    irreducibleMorphismLift g hg (irreducibleMorphismMk k X Y f) = g f :=
  LinearMap.congr_fun ((jacobsonRadicalSqSubmoduleIn k X Y).liftQ_mkQ g
    fun x hx => hg x (mem_jacobsonRadicalSqSubmoduleIn.1 hx)) f

/-- *A {lean}`k`-linear map out of the space of irreducible morphisms is determined by its values on
classes of radical morphisms.*  This is the uniqueness half of the universal property, so that
{name}`TauCeti.irreducibleMorphismLift` is the _only_ map with the values
{name}`TauCeti.irreducibleMorphismLift_irreducibleMorphismMk` gives it. -/
@[ext high]
theorem irreducibleMorphismSpace_linearMap_ext {M : Type*} [AddCommGroup M] [Module k M]
    ⦃g₁ g₂ : irreducibleMorphismSpace k X Y →ₗ[k] M⦄
    (h : ∀ f : jacobsonRadicalSubmodule k X Y,
      g₁ (irreducibleMorphismMk k X Y f) = g₂ (irreducibleMorphismMk k X Y f)) :
    g₁ = g₂ :=
  LinearMap.ext fun x => by
    obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective x
    exact h f

end Defs

/-! ### Detection of irreducible morphisms -/

section Local

variable {k : Type*} [Ring k] [Linear k C] [Limits.HasBinaryBiproducts C]
variable {X Y : C} [IsLocalRing (End X)] [IsLocalRing (End Y)]

/-- *The nonzero classes are the irreducible morphisms.* In a category with binary biproducts,
between objects with local endomorphism rings, a radical morphism is irreducible exactly when it is
not a composite of two radical morphisms
({name}`TauCeti.isIrreducibleMorphism_iff_mem_jacobsonRadical_and_notMem_jacobsonRadicalSq`), which
is exactly the nonvanishing of its class. This is the sense in which
{name}`TauCeti.irreducibleMorphismSpace` is the space of irreducible morphisms. -/
theorem irreducibleMorphismMk_ne_zero_iff {f : jacobsonRadicalSubmodule k X Y} :
    irreducibleMorphismMk k X Y f ≠ 0 ↔ IsIrreducibleMorphism (f : X ⟶ Y) := by
  rw [ne_eq, irreducibleMorphismMk_eq_zero_iff,
    isIrreducibleMorphism_iff_mem_jacobsonRadical_and_notMem_jacobsonRadicalSq]
  exact (and_iff_right (mem_jacobsonRadicalSubmodule.1 f.property)).symm

/-- *The space of irreducible morphisms is nontrivial exactly when an irreducible morphism
exists*, in a category with binary biproducts and between objects with local endomorphism rings.
This is what makes "there is an arrow $`X \to Y` in the Auslander-Reiten quiver" and "there
is an irreducible morphism $`X \longrightarrow Y`" the same statement. -/
theorem nontrivial_irreducibleMorphismSpace_iff :
    Nontrivial (irreducibleMorphismSpace k X Y) ↔ ∃ f : X ⟶ Y, IsIrreducibleMorphism f := by
  constructor
  · intro _
    obtain ⟨x, hx⟩ := exists_ne (0 : irreducibleMorphismSpace k X Y)
    obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective x
    exact ⟨(f : X ⟶ Y), irreducibleMorphismMk_ne_zero_iff.1 hx⟩
  · rintro ⟨f, hf⟩
    refine nontrivial_of_ne (irreducibleMorphismMk k X Y
      ⟨f, mem_jacobsonRadicalSubmodule.2 hf.mem_jacobsonRadical⟩) 0 ?_
    exact irreducibleMorphismMk_ne_zero_iff.2 hf

/-- *Every nonzero class is represented by an irreducible morphism*, in a category with binary
biproducts and between objects with local endomorphism rings. Together with
{name}`TauCeti.irreducibleMorphismMk_surjective` this says that the irreducible morphisms
$`X \longrightarrow Y` exhaust the nonzero elements of
{lean}`TauCeti.irreducibleMorphismSpace k X Y`. -/
theorem exists_isIrreducibleMorphism_irreducibleMorphismMk_eq
    {x : irreducibleMorphismSpace k X Y} (hx : x ≠ 0) :
    ∃ f : jacobsonRadicalSubmodule k X Y,
      IsIrreducibleMorphism (f : X ⟶ Y) ∧ irreducibleMorphismMk k X Y f = x := by
  obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective x
  exact ⟨f, irreducibleMorphismMk_ne_zero_iff.1 hx, rfl⟩

/-- *The space of irreducible morphisms vanishes exactly when there is no irreducible morphism*,
under the same hypotheses of binary biproducts and local endomorphism rings: the contrapositive
form of {name}`TauCeti.nontrivial_irreducibleMorphismSpace_iff`. -/
theorem subsingleton_irreducibleMorphismSpace_iff :
    Subsingleton (irreducibleMorphismSpace k X Y) ↔ ∀ f : X ⟶ Y, ¬ IsIrreducibleMorphism f := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_irreducibleMorphismSpace_iff]
  exact not_exists

end Local

/-! ### Transport along an equivalence of morphism spaces -/

section Transport

variable {D : Type*} [Category* D] [Preadditive D] (k : Type*) [Ring k] [Linear k C] [Linear k D]
  {X Y : C} {X' Y' : D}

/-- A {lean}`k`-linear equivalence of morphism spaces that carries the radical onto the radical and
its square onto its square induces a {lean}`k`-linear equivalence of the spaces of irreducible
morphisms. Both invariance statements below, under isomorphisms of the two objects and under linear
equivalences of categories, are instances of this construction. -/
private noncomputable def irreducibleMorphismSpaceEquivOfHomEquiv
    (l : (X ⟶ Y) ≃ₗ[k] (X' ⟶ Y'))
    (hl : (jacobsonRadicalSubmodule k X Y).map l.toLinearMap = jacobsonRadicalSubmodule k X' Y')
    (hl₂ : (jacobsonRadicalSqSubmodule k X Y).map l.toLinearMap =
      jacobsonRadicalSqSubmodule k X' Y') :
    irreducibleMorphismSpace k X Y ≃ₗ[k] irreducibleMorphismSpace k X' Y' :=
  Submodule.Quotient.equiv _ _ (l.ofSubmodules _ _ hl) <| by
    ext g
    have h := congrArg (fun P : Submodule k (X' ⟶ Y') => (g : X' ⟶ Y') ∈ P) hl₂
    simpa only [Submodule.mem_map_equiv, mem_jacobsonRadicalSqSubmoduleIn,
      mem_jacobsonRadicalSqSubmodule, LinearEquiv.ofSubmodules_symm_apply] using Iff.of_eq h

/-- The induced equivalence sends the class of a radical morphism to the class of its image. -/
private theorem irreducibleMorphismSpaceEquivOfHomEquiv_mk
    (l : (X ⟶ Y) ≃ₗ[k] (X' ⟶ Y'))
    (hl : (jacobsonRadicalSubmodule k X Y).map l.toLinearMap = jacobsonRadicalSubmodule k X' Y')
    (hl₂ : (jacobsonRadicalSqSubmodule k X Y).map l.toLinearMap =
      jacobsonRadicalSqSubmodule k X' Y')
    (f : jacobsonRadicalSubmodule k X Y) :
    irreducibleMorphismSpaceEquivOfHomEquiv k l hl hl₂ (irreducibleMorphismMk k X Y f) =
      irreducibleMorphismMk k X' Y' (l.ofSubmodules _ _ hl f) :=
  (Submodule.Quotient.equiv_apply _ _ (l.ofSubmodules _ _ hl) _ _).trans
    (Submodule.mapQ_apply _ _ _ f)

end Transport

/-! ### Invariance of the quotient under isomorphism -/

section Congr

variable (k : Type*) [Ring k] [Linear k C] {X X' Y Y' : C}

/-- *The space of irreducible morphisms depends only on the isomorphism classes of its two objects*:
a pair of isomorphisms $`X \cong X'` and $`Y \cong Y'` induces a {lean}`k`-linear equivalence
$`\operatorname{Irr}(X, Y) \simeq_{k} \operatorname{Irr}(X', Y')`. This is what lets the arrows of
the Auslander-Reiten quiver be indexed by isomorphism classes of indecomposables rather than by
objects. -/
noncomputable def irreducibleMorphismSpaceCongr (e : X ≅ X') (e' : Y ≅ Y') :
    irreducibleMorphismSpace k X Y ≃ₗ[k] irreducibleMorphismSpace k X' Y' :=
  irreducibleMorphismSpaceEquivOfHomEquiv k (Linear.homCongr k e e')
    (jacobsonRadicalSubmodule_map_homCongr k e e') (jacobsonRadicalSqSubmodule_map_homCongr k e e')

/-- *Conjugation of the quotient is computed on representatives*: the image of the class of a
radical morphism {lean}`f` is the class of its conjugate
{lean}`TauCeti.jacobsonRadicalSubmoduleCongr k e e' f`. -/
@[simp]
theorem irreducibleMorphismSpaceCongr_mk (e : X ≅ X') (e' : Y ≅ Y')
    (f : jacobsonRadicalSubmodule k X Y) :
    irreducibleMorphismSpaceCongr k e e' (irreducibleMorphismMk k X Y f) =
      irreducibleMorphismMk k X' Y' (jacobsonRadicalSubmoduleCongr k e e' f) :=
  (irreducibleMorphismSpaceEquivOfHomEquiv_mk k _ _ _ f).trans
    (congrArg _ (Subtype.ext ((LinearEquiv.ofSubmodules_apply _ _ f).trans
      (coe_jacobsonRadicalSubmoduleCongr_apply k e e' f).symm)))

/-- Conjugating by the identity isomorphisms does nothing. -/
@[simp]
theorem irreducibleMorphismSpaceCongr_refl (X Y : C) :
    irreducibleMorphismSpaceCongr k (Iso.refl X) (Iso.refl Y) =
      LinearEquiv.refl k (irreducibleMorphismSpace k X Y) := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective x
  rw [irreducibleMorphismSpaceCongr_mk, LinearEquiv.refl_apply]
  exact congrArg _ (Subtype.ext (by simp))

/-- Conjugating by a composite of isomorphisms is conjugating twice. -/
@[simp]
theorem irreducibleMorphismSpaceCongr_trans {X'' Y'' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (d : X' ≅ X'') (d' : Y' ≅ Y'') :
    (irreducibleMorphismSpaceCongr k e e').trans (irreducibleMorphismSpaceCongr k d d') =
      irreducibleMorphismSpaceCongr k (e ≪≫ d) (e' ≪≫ d') := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective x
  rw [LinearEquiv.trans_apply, irreducibleMorphismSpaceCongr_mk,
    irreducibleMorphismSpaceCongr_mk, irreducibleMorphismSpaceCongr_mk]
  exact congrArg _ (Subtype.ext (by simp))

/-- The inverse of conjugating by a pair of isomorphisms is conjugating by the inverse pair. -/
@[simp]
theorem irreducibleMorphismSpaceCongr_symm (e : X ≅ X') (e' : Y ≅ Y') :
    (irreducibleMorphismSpaceCongr k e e').symm =
      irreducibleMorphismSpaceCongr k e.symm e'.symm := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective x
  apply (irreducibleMorphismSpaceCongr k e e').injective
  rw [LinearEquiv.apply_symm_apply, irreducibleMorphismSpaceCongr_mk,
    irreducibleMorphismSpaceCongr_mk]
  exact congrArg _ (Subtype.ext (by simp))

end Congr

/-! ### Invariance under linear equivalences -/

section Equivalence

variable {D : Type*} [Category* D] [Preadditive D]
variable (e : C ≌ D) (k : Type*) [Ring k] [Linear k C] [Linear k D]
  [e.functor.Additive] [e.functor.Linear k]

/-- The morphism map of a linear equivalence carries the radical onto the radical. -/
private theorem jacobsonRadicalSubmodule_map_homLinearEquiv (X Y : C) :
    (jacobsonRadicalSubmodule k X Y).map (e.functor.homLinearEquiv k X Y).toLinearMap =
      jacobsonRadicalSubmodule k (e.functor.obj X) (e.functor.obj Y) := by
  ext f
  rw [Submodule.mem_map_equiv, mem_jacobsonRadicalSubmodule, mem_jacobsonRadicalSubmodule,
    ← e.functor.map_mem_jacobsonRadical_iff]
  simp only [Functor.homLinearEquiv_symm_apply, Functor.map_preimage]

/-- The morphism map of a linear equivalence carries the square of the radical onto the square of
the radical, by {name}`CategoryTheory.Equivalence.jacobsonRadicalIdeal_pow_comap` at power two. -/
private theorem jacobsonRadicalSqSubmodule_map_homLinearEquiv (X Y : C) :
    (jacobsonRadicalSqSubmodule k X Y).map (e.functor.homLinearEquiv k X Y).toLinearMap =
      jacobsonRadicalSqSubmodule k (e.functor.obj X) (e.functor.obj Y) := by
  ext f
  rw [Submodule.mem_map_equiv, mem_jacobsonRadicalSqSubmodule, mem_jacobsonRadicalSqSubmodule,
    ← jacobsonRadicalIdeal_sq_hom, ← jacobsonRadicalIdeal_sq_hom,
    ← e.jacobsonRadicalIdeal_pow_comap 2, MorphismIdeal.mem_comap_hom]
  simp only [Functor.homLinearEquiv_symm_apply, Functor.map_preimage]

/-- An additive, {lean}`k`-linear equivalence of categories induces a linear equivalence on spaces
of irreducible morphisms. Its action is induced by mapping the radical morphisms that represent the
classes.

The functor preserves and reflects radical morphisms
({name}`CategoryTheory.Functor.map_mem_jacobsonRadical_iff`). The induced map on classes is
well-defined and injective because an equivalence carries each power of the radical ideal to the
corresponding power: this is {name}`CategoryTheory.Equivalence.jacobsonRadicalIdeal_pow_comap`, used
here at power two. -/
noncomputable def _root_.CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv
    (X Y : C) :
    irreducibleMorphismSpace k X Y ≃ₗ[k]
      irreducibleMorphismSpace k (e.functor.obj X) (e.functor.obj Y) :=
  irreducibleMorphismSpaceEquivOfHomEquiv k (e.functor.homLinearEquiv k X Y)
    (jacobsonRadicalSubmodule_map_homLinearEquiv e k X Y)
    (jacobsonRadicalSqSubmodule_map_homLinearEquiv e k X Y)

/-- On a radical morphism class the induced equivalence is given by the functor's morphism map. -/
@[simp]
theorem _root_.CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv_mk
    {X Y : C} (f : jacobsonRadicalSubmodule k X Y) :
    e.irreducibleMorphismSpaceEquiv k X Y (irreducibleMorphismMk k X Y f) =
      irreducibleMorphismMk k (e.functor.obj X) (e.functor.obj Y)
        ⟨e.functor.map f, mem_jacobsonRadicalSubmodule.mpr
          ((e.functor.map_mem_jacobsonRadical_iff (f : X ⟶ Y)).mpr
            (mem_jacobsonRadicalSubmodule.mp f.property))⟩ :=
  (irreducibleMorphismSpaceEquivOfHomEquiv_mk k _ _ _ f).trans <|
    congrArg _ <| Subtype.ext ((LinearEquiv.ofSubmodules_apply _ _ f).trans
      (e.functor.homLinearEquiv_apply k (f : X ⟶ Y)))

/-- Transport along the identity equivalence does nothing. -/
@[simp]
theorem _root_.CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv_refl
    (X Y : C) :
    (CategoryTheory.Equivalence.refl : C ≌ C).irreducibleMorphismSpaceEquiv k X Y =
      LinearEquiv.refl k (irreducibleMorphismSpace k X Y) := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective x
  rw [Equivalence.irreducibleMorphismSpaceEquiv_mk, LinearEquiv.refl_apply]
  exact congrArg (irreducibleMorphismMk k X Y) (Subtype.ext (Functor.id_map (f : X ⟶ Y)))

/-- Transport along two equivalences in succession is transport along their composite. -/
@[simp]
theorem _root_.CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv_trans
    {E : Type*} [Category* E] [Preadditive E] [Linear k E] (e' : D ≌ E)
    [e'.functor.Additive] [e'.functor.Linear k] (X Y : C) :
    (e.irreducibleMorphismSpaceEquiv k X Y).trans
        (e'.irreducibleMorphismSpaceEquiv k (e.functor.obj X) (e.functor.obj Y)) =
      (e.trans e').irreducibleMorphismSpaceEquiv k X Y := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨f, rfl⟩ := irreducibleMorphismMk_surjective x
  rw [LinearEquiv.trans_apply, Equivalence.irreducibleMorphismSpaceEquiv_mk,
    Equivalence.irreducibleMorphismSpaceEquiv_mk, Equivalence.irreducibleMorphismSpaceEquiv_mk]
  exact congrArg (irreducibleMorphismMk k _ _)
    (Subtype.ext (Functor.comp_map e.functor e'.functor (f : X ⟶ Y)).symm)

end Equivalence

/-! ### Finiteness -/

section Finite

variable (k : Type*) [Ring k] [Linear k C] (X Y : C)

/-- Over a Noetherian base ring, the space of irreducible morphisms is finitely generated as soon as
$`X \longrightarrow Y` is, being a quotient of a submodule of it. This covers finite-dimensional
morphism spaces over a field as well as finitely generated ones over a commutative Artinian ring,
the setting of Artin algebras. -/
instance [IsNoetherianRing k] [Module.Finite k (X ⟶ Y)] :
    Module.Finite k (irreducibleMorphismSpace k X Y) :=
  inferInstanceAs (Module.Finite k (jacobsonRadicalSubmodule k X Y ⧸
    (jacobsonRadicalSqSubmodule k X Y).submoduleOf (jacobsonRadicalSubmodule k X Y)))

end Finite

/-! ### Dimension over a division ring -/

section Finrank

variable (k : Type*) [DivisionRing k] [Linear k C] (X Y : C)

/-- *The space of irreducible morphisms is no larger than the morphism space it is carved out of.*
This bounds the dimension of the irreducible-morphism space between the fixed objects {lean}`X` and
{lean}`Y`. Finite-dimensionality of $`X \longrightarrow Y` is a genuine hypothesis and not merely a
convenience: without it the right-hand side is $`0` by the convention for {name}`Module.finrank`,
while the quotient can perfectly well be finite-dimensional and nonzero. -/
theorem finrank_irreducibleMorphismSpace_le [FiniteDimensional k (X ⟶ Y)] :
    Module.finrank k (irreducibleMorphismSpace k X Y) ≤ Module.finrank k (X ⟶ Y) :=
  (Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)

/-- *The dimension of the space of irreducible morphisms is positive exactly when there is an
irreducible morphism $`X \longrightarrow Y`*, in a category with binary biproducts and between
objects with local endomorphism rings: the dimension count of
{name}`TauCeti.nontrivial_irreducibleMorphismSpace_iff`. Only the quotient itself has to be
finite-dimensional here, which the finiteness instance above supplies whenever
$`X \longrightarrow Y` is. -/
theorem finrank_irreducibleMorphismSpace_pos_iff
    [FiniteDimensional k (irreducibleMorphismSpace k X Y)]
    [Limits.HasBinaryBiproducts C] [IsLocalRing (End X)] [IsLocalRing (End Y)] :
    0 < Module.finrank k (irreducibleMorphismSpace k X Y) ↔
      ∃ f : X ⟶ Y, IsIrreducibleMorphism f := by
  rw [Module.finrank_pos_iff_of_free, nontrivial_irreducibleMorphismSpace_iff]

end Finrank

end TauCeti
