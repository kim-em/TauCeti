/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.KZero.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection $`K_0`-group of a C⋆-inductive limit is the direct limit

Let $`(A(i), f(i, j))` be a directed system of C⋆-algebras, possibly without unit and with
connecting maps that need not be injective, and $`L = \operatorname{CStarInductiveLimit}(A, f)` its
C⋆-inductive limit. The projection $`K_0`-groups {name}`TauCeti.ProjectionKZero` of $`A(i)` form a
directed system of abelian groups along the induced maps
({forward}`TauCeti.CStarInductiveLimit.projectionKZeroSystem`), and the maps induced by the
canonical maps $`of i : A i \to L` assemble to an isomorphism

{forward}`TauCeti.CStarInductiveLimit.projectionKZeroDirectLimitEquiv`, an additive isomorphism
$`\operatorname{AddCommGroup.DirectLimit}(i \mapsto K_0(A(i))) \simeq_{+} K_0(L)`,

sending the class of $`y : K_0(A i)` to the image of $`y` under
{name}`TauCeti.CStarInductiveLimit.of` at $`i`. Surjectivity and injectivity are the element-wise
continuity statements ({name}`TauCeti.CStarInductiveLimit.exists_projectionKZero_map_of_eq`,
{name}`TauCeti.CStarInductiveLimit.exists_projectionKZero_map_f_eq_zero_of_map_of_eq_zero`).

Here $`K_0(A)` denotes the projection $`K_0`-group {name}`TauCeti.ProjectionKZero` of $`A`, the
Grothendieck group of the projection monoid $`V(A)`. For a directed system of unital C⋆-algebras
along unital maps it is the operator $`K_0`-group, so this is then the continuity of operator
$`K_0`; for nonunital algebras it differs from operator $`K_0` in general.

## Main declarations

* {forward}`TauCeti.CStarInductiveLimit.projectionKZeroSystem`: the directed system of
  $`K_0`-groups.
* {forward}`TauCeti.CStarInductiveLimit.projectionKZeroDirectLimitEquiv`:
  $`\lim K_0(A(i)) \simeq_{+} K_0(L)`.

## References

* B. Blackadar, _K-Theory for Operator Algebras_, 2nd ed., Cambridge University Press (1998),
  5.2.4.
-/

public section

noncomputable section

namespace TauCeti

namespace CStarInductiveLimit

open NonUnitalStarRingHom (ofClass)

variable {ι : Type*} [Preorder ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)]

variable (A f) in
/-- The directed system of projection $`K_0`-groups of a directed system of C⋆-algebras, along the
maps induced by the connecting maps. -/
def projectionKZeroSystem (i j : ι) (h : i ≤ j) :
    ProjectionKZero (A i) →+ ProjectionKZero (A j) :=
  ProjectionKZero.map (ofClass (f i j h))

theorem projectionKZeroSystem_apply {i j : ι} (h : i ≤ j) (y : ProjectionKZero (A i)) :
    projectionKZeroSystem A f i j h y = ProjectionKZero.map (ofClass (f i j h)) y :=
  (rfl)

variable [DirectedSystem A (f · · ·)]

/-- The projection $`K_0`-groups of a directed system of C⋆-algebras form a directed system. -/
instance directedSystem_projectionKZeroSystem :
    DirectedSystem (fun i ↦ ProjectionKZero (A i)) (projectionKZeroSystem A f · · ·) where
  map_self i y := by
    rw [projectionKZeroSystem_apply, ofClass_f_self, ProjectionKZero.map_id, AddMonoidHom.id_apply]
  map_map {i j k} hij hjk y := by
    rw [projectionKZeroSystem_apply, projectionKZeroSystem_apply, projectionKZeroSystem_apply,
      projectionKZero_map_f_map_f]

variable [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]

variable (A f) in
/-- The homomorphism $`\lim K_0(A i) \to K_0(L)` induced by the canonical maps $`of i : A i \to L`.
-/
def projectionKZeroDirectLimitHom :
    AddCommGroup.DirectLimit (fun i ↦ ProjectionKZero (A i)) (projectionKZeroSystem A f) →+
      ProjectionKZero (CStarInductiveLimit A f) :=
  AddCommGroup.DirectLimit.lift _ _ _ (fun i ↦ ProjectionKZero.map (ofClass (of A f i)))
    fun _ _ hij y ↦ projectionKZero_map_of_map_f hij y

@[simp]
theorem projectionKZeroDirectLimitHom_of (i : ι) (y : ProjectionKZero (A i)) :
    projectionKZeroDirectLimitHom A f (AddCommGroup.DirectLimit.of _ _ i y) =
      ProjectionKZero.map (ofClass (of A f i)) y :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

/-- Every class of $`K_0(L)` comes from a stage. -/
theorem projectionKZeroDirectLimitHom_surjective :
    Function.Surjective (projectionKZeroDirectLimitHom A f) := fun x ↦ by
  obtain ⟨i, y, rfl⟩ := exists_projectionKZero_map_of_eq x
  exact ⟨_, projectionKZeroDirectLimitHom_of i y⟩

/-- A class of a stage that vanishes in $`K_0(L)` vanishes at a later stage. -/
theorem projectionKZeroDirectLimitHom_injective :
    Function.Injective (projectionKZeroDirectLimitHom A f) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih i y =>
    rw [projectionKZeroDirectLimitHom_of] at hz
    obtain ⟨j, hij, hj⟩ := exists_projectionKZero_map_f_eq_zero_of_map_of_eq_zero hz
    rw [← AddCommGroup.DirectLimit.of_f (G := fun i ↦ ProjectionKZero (A i)) hij,
      projectionKZeroSystem_apply, hj, map_zero]

variable (A f) in
/-- *Continuity of the projection $`K_0`-group.* For a directed system of C⋆-algebras with
C⋆-inductive limit $`L`, the maps induced by the canonical maps $`of i : A i \to L` give an
isomorphism $`\lim K_0(A(i)) \simeq_{+} K_0(L)` from the direct limit of the projection
$`K_0`-groups. For unital stages along unital maps this is the continuity of operator $`K_0`. -/
def projectionKZeroDirectLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ ProjectionKZero (A i)) (projectionKZeroSystem A f) ≃+
      ProjectionKZero (CStarInductiveLimit A f) :=
  AddEquiv.ofBijective (projectionKZeroDirectLimitHom A f)
    ⟨projectionKZeroDirectLimitHom_injective, projectionKZeroDirectLimitHom_surjective⟩

@[simp]
theorem projectionKZeroDirectLimitEquiv_of (i : ι) (y : ProjectionKZero (A i)) :
    projectionKZeroDirectLimitEquiv A f (AddCommGroup.DirectLimit.of _ _ i y) =
      ProjectionKZero.map (ofClass (of A f i)) y :=
  projectionKZeroDirectLimitHom_of i y

/-- The inverse isomorphism sends the image of $`y : K_0(A i)` to the class of {lean}`y`. -/
@[simp]
theorem projectionKZeroDirectLimitEquiv_symm_map_of (i : ι) (y : ProjectionKZero (A i)) :
    (projectionKZeroDirectLimitEquiv A f).symm (ProjectionKZero.map (ofClass (of A f i)) y) =
      AddCommGroup.DirectLimit.of _ _ i y :=
  (projectionKZeroDirectLimitEquiv A f).symm_apply_eq.2
    (projectionKZeroDirectLimitEquiv_of i y).symm

end CStarInductiveLimit

end TauCeti
