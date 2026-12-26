/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Schur
public import TauCeti.RepresentationTheory.Quiver.Representation.Injective.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.Simple
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing a vertex simple with its projective and its injective

For a vertex $`i` of a quiver $`Q` there are three representations attached to $`i`: the vertex
simple $`S_i`, the projective $`P_i` and the injective $`I_i`. This file builds the two comparison
morphisms that tie them together, $`P_i \twoheadrightarrow S_i` and $`S_i \hookrightarrow I_i`, and
proves that the first is an epimorphism, the second a monomorphism, and that each is unique up to a
scalar.

Both morphisms come from universal properties already available: $`P_i` represents evaluation at
$`i` ({name}`TauCeti.indecProjRepHomEquiv`) and $`I_i` represents the dual of evaluation at $`i`
({name}`TauCeti.indecInjRepHomEquiv`), so a morphism $`P_i \longrightarrow S_i` is an element of the
line $`(S_i)_i` and a morphism $`S_i \longrightarrow I_i` is a linear functional on it. The two
canonical choices are the generator of that line and the functional dual to it, and both are read
off the identification {name}`TauCeti.simpleRepSelfEquiv` of $`(S_i)_i` with the base field.

## Main definitions

* {forward}`TauCeti.indecProjRepToSimpleRep`: the morphism $`P_i \longrightarrow S_i`, sending the
  trivial path to the generator and killing every path of positive length.
* {forward}`TauCeti.simpleRepToIndecInjRep`: the morphism $`S_i \longrightarrow I_i`, reading off
  the coefficient of an element of $`(S_i)_i` on the trivial path.

## Main results

* {forward}`TauCeti.epi_indecProjRepToSimpleRep`: $`P_i \twoheadrightarrow S_i` is an epimorphism,
  and {forward}`TauCeti.mono_simpleRepToIndecInjRep`: $`S_i \hookrightarrow I_i` is a monomorphism.
* {forward}`TauCeti.indecProjRepToSimpleRep_app_self_apply`: at the vertex $`i`,
  $`P_i \twoheadrightarrow S_i` reads off the coefficient of the trivial path.
* {forward}`TauCeti.exists_eq_smul_indecProjRepToSimpleRep` and
  {forward}`TauCeti.exists_eq_smul_simpleRepToIndecInjRep`: every morphism
  $`P_i \longrightarrow S_i`, respectively $`S_i \longrightarrow I_i`, is a scalar multiple of the
  canonical one, so each comparison morphism is unique up to a scalar.

## Implementation notes

Only the two comparison morphisms and their formal properties are proved here. That
$`P_i \twoheadrightarrow S_i` is a _projective cover_ in the technical sense (a superfluous kernel)
and $`S_i \hookrightarrow I_i` an *injective envelope* (an essential extension) is neither true nor
claimed in this generality: for the quiver with one vertex and one loop the path algebra is $`k[X]`,
the kernel of $`P_i \twoheadrightarrow S_i` is the ideal $`(X)`, and $`(X) + (X - 1) = k[X]` with
$`(X - 1)` proper, so that kernel is not superfluous. Ruling that loop out repairs both halves. The
downstream module
{module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.Projective.Cover` proves
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.Projective.Cover")}`TauCeti.epi_of_epi_comp_indecProjRepToSimpleRep`,
that $`P_i \twoheadrightarrow S_i` is an essential epimorphism, and
{module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.Injective.Envelope` proves that
$`S_i \hookrightarrow I_i` is an essential monomorphism, under the same local hypothesis
{lean}`∀ {Q : Type} [Quiver Q] (i : Q) (p : Quiver.Path i i), p = Quiver.Path.nil`. What is recorded
here instead is {forward}`TauCeti.indecProjRepToSimpleRep_app_basis_eq_zero_of_length_ne_zero`: the
morphism kills the basis vector of every path of positive length, hence, by linearity, their whole
span. The technical vocabulary is available as
{name (scope := "TauCeti.Algebra.Module.ProjectiveCover.Basic")}`TauCeti.IsProjectiveCover` on
modules, {name (scope := "TauCeti.CategoryTheory.Projective.Cover")}`TauCeti.IsEssentialEpi` and
{name (scope := "TauCeti.CategoryTheory.Injective.Envelope")}`TauCeti.IsEssentialMono`
categorically; the two downstream modules apply the categorical notions directly to these comparison
morphisms.

The field lives in the universe $`\max(v, w)` of the vertices and the arrows here, where the three
files building $`S_i`, $`P_i` and $`I_i` let its universe be independent. The reason is that the
vertex spaces of $`P_i` and $`I_i` are built on
{lean}`∀ {Q : Type} [Quiver Q] (i j : Q), Sort _ = Sort _ ∨ Nonempty (Quiver.Path i j)`, so for $`k`
in universe $`u` they live in $`\max(u, v, w)`, whereas $`S_i` is built on the field itself and
lives in $`u`. The three objects therefore lie in a common category {name}`TauCeti.QuiverRep` of
$`k` and $`Q` exactly when $`v, w \le u`, which Lean has no way to hypothesize; $`u = \max(v, w)` is
the least such $`u`, and stating it that way leaves the vertex and the arrow universes independent
of each other, so these declarations apply to a quiver whose vertices and arrows are in different
universes as readily as to one where all three universes agree. What they do not cover is a field in
a universe strictly larger than the vertices and the arrows; reaching that would mean rebuilding
$`S_i` on a {name}`ULift` of the field, re-indexing every existing statement about it. $`S_i`,
$`P_i` and $`I_i` themselves are constructed with no relation between the universes, and only the
statements _comparing_ them are restricted here.

A vertex $`i : Q` is used below as an object of the free category
{forward_lean}`CategoryTheory.Paths Q`, which is $`Q` itself only by unfolding a semireducible
definition; the object-part-of-{name}`CategoryTheory.Paths.of` (for $`Q`) annotations record that
identification, exactly as in the files this one builds on.

## References

See Assem--Simson--Skowroński, _Elements of the Representation Theory of Associative Algebras I_,
Ch. III.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v w

variable (k : Type (max v w)) {Q : Type v} [Field k] [Quiver.{w} Q]

/-! ### The surjection from a vertex projective onto its vertex simple -/

/-- *The canonical surjection $`P_i \twoheadrightarrow S_i`*: under the universal property of $`P_i`
it is the generator of the line $`(S_i)_i`. It sends the basis vector of the trivial path to that
generator and kills the basis vector of every path of positive length. -/
noncomputable def indecProjRepToSimpleRep (i : Q) : indecProjRep k Q i ⟶ simpleRep k Q i :=
  indecProjRepHom i (simpleRep k Q i) (simpleRepGenerator k i)

/-- The surjection $`P_i \twoheadrightarrow S_i` carries the basis vector of a path $`p : i \to j`
to the action of {lean}`p` on the generator. -/
@[simp]
theorem indecProjRepToSimpleRep_app_basis {i j : Q} (p : Quiver.Path i j) :
    (indecProjRepToSimpleRep k i).app j (indecProjRepBasis k i j p)
      = (simpleRep k Q i).map p (simpleRepGenerator k i) :=
  indecProjRepHom_app_basis i (simpleRep k Q i) (simpleRepGenerator k i) j p

/-- The surjection $`P_i \twoheadrightarrow S_i` sends the basis vector of the trivial path to the
generator of $`(S_i)_i`. -/
theorem indecProjRepToSimpleRep_app_nil (i : Q) :
    (indecProjRepToSimpleRep k i).app ((Paths.of Q).obj i)
        (indecProjRepBasis k i i Quiver.Path.nil) = simpleRepGenerator k i :=
  indecProjRepHom_app_nil i (simpleRep k Q i) (simpleRepGenerator k i)

-- Not `@[simp]`: `simp` reduces the left-hand side through `indecProjRepHomEquiv_apply` and
-- `indecProjRepToSimpleRep_app_basis`, so tagging the theorem is a simp-normal-form violation
-- (`simpNF`). It stays named because it is the universal-property reading of the surjection.
/-- The surjection $`P_i \twoheadrightarrow S_i` is the morphism that the universal property of
$`P_i` attaches to the generator of the line $`(S_i)_i`. -/
theorem indecProjRepHomEquiv_indecProjRepToSimpleRep (i : Q) :
    indecProjRepHomEquiv i (simpleRep k Q i) (indecProjRepToSimpleRep k i)
      = simpleRepGenerator k i := by
  rw [indecProjRepHomEquiv_apply, indecProjRepToSimpleRep_app_nil]

-- Not `@[simp]` either, for the same reason: its left-hand side is the left-hand side of the
-- `@[simp]` lemma `indecProjRepToSimpleRep_app_basis` above, so `simp` rewrites it before this
-- lemma could fire and `simpNF` reports "Left-hand side simplifies ... using
-- simp only [*, TauCeti.indecProjRepToSimpleRep_app_basis]". The `simp` form of this statement is
-- `simpleRep_map_eq_zero_of_length_ne_zero`, which the proof below is exactly the composite with.
/-- *The surjection $`P_i \twoheadrightarrow S_i` kills every path of positive length*: the basis
vector of such a path goes to zero, and so, by linearity, does everything in the span of those basis
vectors. -/
theorem indecProjRepToSimpleRep_app_basis_eq_zero_of_length_ne_zero {i j : Q} (p : Quiver.Path i j)
    (hp : p.length ≠ 0) :
    (indecProjRepToSimpleRep k i).app j (indecProjRepBasis k i j p) = 0 := by
  rw [indecProjRepToSimpleRep_app_basis, simpleRep_map_eq_zero_of_length_ne_zero i p hp]
  rfl

/-- *At the vertex {lean}`i`, the surjection $`P_i \twoheadrightarrow S_i` reads off the coefficient
of the trivial path*: an element of $`(P_i)_i` goes to that coefficient times the generator of
$`(S_i)_i`. Every other path $`i \to i` is a cycle of positive length and is killed. -/
@[simp]
theorem indecProjRepToSimpleRep_app_self_apply (i : Q)
    (x : (indecProjRep k Q i).obj ((Paths.of Q).obj i)) :
    (indecProjRepToSimpleRep k i).app i x
      = (indecProjRepBasis k i i).repr x Quiver.Path.nil • simpleRepGenerator k i := by
  have key : ((indecProjRepToSimpleRep k i).app ((Paths.of Q).obj i)).hom
      = LinearMap.smulRight (FunLike.evalLinearMap k (Quiver.Path i i →₀ k) Quiver.Path.nil ∘ₗ
          (indecProjRepBasis k i i).repr.toLinearMap) (simpleRepGenerator k i) := by
    refine (indecProjRepBasis k i i).ext fun p ↦ ?_
    by_cases hp : p.length = 0
    · obtain rfl := Quiver.Path.eq_nil_of_length_zero p hp
      refine (indecProjRepToSimpleRep_app_nil k i).trans ?_
      simp
    · have hne : p ≠ Quiver.Path.nil := fun h ↦ hp (h ▸ rfl)
      refine (indecProjRepToSimpleRep_app_basis_eq_zero_of_length_ne_zero k p hp).trans ?_
      simp [hne]
  exact LinearMap.congr_fun key x

-- Kept although the epimorphism instance below no longer goes through it: `Epi` in a functor
-- category is not by definition componentwise, so this is the element-level statement, and it is
-- what a computation at a single vertex needs.
/-- Every component of $`P_i \longrightarrow S_i` is surjective: at {lean}`i` because the generator
spans, and away from {lean}`i` because the target vanishes. -/
theorem indecProjRepToSimpleRep_app_surjective (i j : Q) :
    Function.Surjective ((indecProjRepToSimpleRep k i).app ((Paths.of Q).obj j)) := by
  rcases eq_or_ne j i with rfl | hj
  · intro y
    obtain ⟨c, rfl⟩ := exists_eq_smul_simpleRepGenerator k y
    refine ⟨c • indecProjRepBasis k j j Quiver.Path.nil, ?_⟩
    -- Stated as a `have`: the component is a `ModuleCat` morphism read through
    -- `ConcreteCategory.hom`, which `rw [map_smul]` cannot see past.
    have hsmul : (indecProjRepToSimpleRep k j).app ((Paths.of Q).obj j)
          (c • indecProjRepBasis k j j Quiver.Path.nil)
        = c • (indecProjRepToSimpleRep k j).app ((Paths.of Q).obj j)
          (indecProjRepBasis k j j Quiver.Path.nil) :=
      map_smul _ c _
    rw [hsmul, indecProjRepToSimpleRep_app_nil]
  · have : Subsingleton ((simpleRep k Q i).obj ((Paths.of Q).obj j)) :=
      ModuleCat.subsingleton_of_isZero (isZero_simpleRep_obj (Q := Q) hj)
    exact fun y ↦ ⟨0, Subsingleton.elim _ _⟩

/-- The surjection $`P_i \twoheadrightarrow S_i` is nonzero. -/
theorem indecProjRepToSimpleRep_ne_zero (i : Q) : indecProjRepToSimpleRep k i ≠ 0 := by
  intro h
  refine simpleRepGenerator_ne_zero k i ?_
  rw [← indecProjRepHomEquiv_indecProjRepToSimpleRep k i, h, map_zero]

/-- *$`P_i \twoheadrightarrow S_i` is an epimorphism.* It is nonzero, and a nonzero morphism into a
simple object is an epimorphism; $`S_i` is simple by {name}`TauCeti.simpleRep_simple`. -/
instance epi_indecProjRepToSimpleRep (i : Q) : Epi (indecProjRepToSimpleRep k i) :=
  CategoryTheory.epi_of_ne_zero_to_simple (indecProjRepToSimpleRep_ne_zero k i)

/-- *The surjection $`P_i \twoheadrightarrow S_i` is unique up to a scalar*:
$`\operatorname{Hom}(P_i, S_i)` is the line spanned by {name}`TauCeti.indecProjRepToSimpleRep`. -/
theorem exists_eq_smul_indecProjRepToSimpleRep {i : Q} (f : indecProjRep k Q i ⟶ simpleRep k Q i) :
    ∃ c : k, f = c • indecProjRepToSimpleRep k i := by
  obtain ⟨c, hc⟩ := exists_eq_smul_simpleRepGenerator k (indecProjRepHomEquiv i (simpleRep k Q i) f)
  refine ⟨c, (indecProjRepHomEquiv i (simpleRep k Q i)).injective ?_⟩
  rw [map_smul, indecProjRepHomEquiv_indecProjRepToSimpleRep, hc]

/-! ### The embedding of a vertex simple into its vertex injective -/

/-- *The canonical embedding $`S_i \hookrightarrow I_i`*: under the universal property of $`I_i` it
is the linear functional identifying the line $`(S_i)_i` with the base field. -/
noncomputable def simpleRepToIndecInjRep (i : Q) : simpleRep k Q i ⟶ indecInjRep k Q i :=
  indecInjRepHom i (simpleRep k Q i) (simpleRepSelfEquiv k i).toLinearMap

/-- The embedding $`S_i \hookrightarrow I_i` sends {lean}`x` at the vertex {lean}`j` to the function
whose value on a path $`q : j \to i` is the coefficient of the action of {lean}`q` on {lean}`x`. -/
@[simp]
theorem simpleRepToIndecInjRep_app_apply {i j : Q}
    (x : (simpleRep k Q i).obj ((Paths.of Q).obj j)) (q : Quiver.Path j i) :
    (simpleRepToIndecInjRep k i).app j x q
      = simpleRepSelfEquiv k i ((simpleRep k Q i).map q x) :=
  indecInjRepHom_app_apply i (simpleRep k Q i) (simpleRepSelfEquiv k i).toLinearMap j x q

/-- The embedding $`S_i \hookrightarrow I_i` is the morphism that the universal property of $`I_i`
attaches to the functional identifying the line $`(S_i)_i` with the base field. -/
@[simp]
theorem indecInjRepHomEquiv_simpleRepToIndecInjRep (i : Q) :
    indecInjRepHomEquiv i (simpleRep k Q i) (simpleRepToIndecInjRep k i)
      = (simpleRepSelfEquiv k i).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  rw [indecInjRepHomEquiv_apply]
  exact (simpleRepToIndecInjRep_app_apply k x Quiver.Path.nil).trans
    (congrArg _ (QuiverRep.map_nil_apply (simpleRep k Q i) i x))

-- Kept for the same reason as `TauCeti.indecProjRepToSimpleRep_app_surjective`: it is the
-- element-level statement, which the monomorphism instance below does not by itself supply.
/-- Every component of $`S_i \longrightarrow I_i` is injective: at {lean}`i` because the coefficient
on the trivial path recovers the element, and away from {lean}`i` because the source vanishes. -/
theorem simpleRepToIndecInjRep_app_injective (i j : Q) :
    Function.Injective ((simpleRepToIndecInjRep k i).app ((Paths.of Q).obj j)) := by
  rcases eq_or_ne j i with rfl | hj
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    have hnil : (simpleRepToIndecInjRep k j).app ((Paths.of Q).obj j) x Quiver.Path.nil = 0 := by
      rw [hx]
      rfl
    have hval : simpleRepSelfEquiv k j x = 0 :=
      (congrArg (simpleRepSelfEquiv k j)
          (QuiverRep.map_nil_apply (simpleRep k Q j) j x)).symm.trans
        ((simpleRepToIndecInjRep_app_apply k x Quiver.Path.nil).symm.trans hnil)
    exact (simpleRepSelfEquiv k j).map_eq_zero_iff.mp hval
  · have : Subsingleton ((simpleRep k Q i).obj ((Paths.of Q).obj j)) :=
      ModuleCat.subsingleton_of_isZero (isZero_simpleRep_obj (Q := Q) hj)
    exact fun x y _ ↦ Subsingleton.elim x y

/-- The embedding $`S_i \hookrightarrow I_i` is nonzero. -/
theorem simpleRepToIndecInjRep_ne_zero (i : Q) : simpleRepToIndecInjRep k i ≠ 0 := by
  intro h
  have hzero : (simpleRepSelfEquiv k i).toLinearMap = 0 := by
    rw [← indecInjRepHomEquiv_simpleRepToIndecInjRep k i, h, map_zero]
  have h1 := congrArg (fun φ : Module.Dual k _ ↦ φ (simpleRepGenerator k i)) hzero
  simp only [LinearEquiv.coe_toLinearMap, simpleRepSelfEquiv_apply_generator,
      LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- *$`S_i \hookrightarrow I_i` is a monomorphism.* It is nonzero, and a nonzero morphism out of a
simple object is a monomorphism; $`S_i` is simple by {name}`TauCeti.simpleRep_simple`. -/
instance mono_simpleRepToIndecInjRep (i : Q) : Mono (simpleRepToIndecInjRep k i) :=
  CategoryTheory.mono_of_ne_zero_from_simple (simpleRepToIndecInjRep_ne_zero k i)

/-- *The embedding $`S_i \hookrightarrow I_i` is unique up to a scalar*:
$`\operatorname{Hom}(S_i, I_i)` is the line spanned by {name}`TauCeti.simpleRepToIndecInjRep`. -/
theorem exists_eq_smul_simpleRepToIndecInjRep {i : Q} (f : simpleRep k Q i ⟶ indecInjRep k Q i) :
    ∃ c : k, f = c • simpleRepToIndecInjRep k i := by
  refine ⟨indecInjRepHomEquiv i (simpleRep k Q i) f (simpleRepGenerator k i),
    (indecInjRepHomEquiv i (simpleRep k Q i)).injective ?_⟩
  rw [map_smul, indecInjRepHomEquiv_simpleRepToIndecInjRep]
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := exists_eq_smul_simpleRepGenerator k x
  simp only [Paths.of_obj, map_smul, smul_eq_mul, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    mul_eq_mul_left_iff]
  exact Or.inl (by erw [simpleRepSelfEquiv_apply_generator, mul_one])

end TauCeti
