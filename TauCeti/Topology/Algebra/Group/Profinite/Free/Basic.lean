/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# The free profinite group on a type

The *free profinite group* on a type $`X` is the profinite completion of the discrete free group on
$`X`. The construction is the free profinite group functor
{forward (full := TauCeti.freeProfiniteGroup.functor)}`freeProfiniteGroup.functor` from
{forward_lean}`Type u` to {name}`ProfiniteGrp`, the free group functor followed by profinite
completion, and its universal property is the adjunction
{forward_lean (ns := TauCeti.freeProfiniteGroup)}`(freeProfiniteGroup.adj : functor ⊣ CategoryTheory.forget ProfiniteGrp)`,
composed from Mathlib's free-forgetful adjunction for groups and the profinite completion
adjunction.

The hom-set equivalence of the adjunction is also read for an unbundled profinite target as the
equivalence {forward (full := TauCeti.freeProfiniteGroup.lift)}`freeProfiniteGroup.lift`, so that it
applies without first packaging the target as an object of {name}`ProfiniteGrp`; the target must
nevertheless live in the same universe as $`X`, because the completion of a group in
{forward_lean}`Type u` is again in {forward_lean}`Type u`. Uniqueness is separated into
{forward (full := TauCeti.freeProfiniteGroup.hom_ext)}`freeProfiniteGroup.hom_ext`, whose target
need only be a Hausdorff topological space carrying a group structure, with no
{name}`IsTopologicalGroup` instance required: two continuous homomorphisms that agree on the
generators agree on the dense subgroup the generators generate.

## Main definitions

* {forward_lean (ns := TauCeti.freeProfiniteGroup)}`freeProfiniteGroup X`: the free profinite group
  on $`X`, as an object of {name}`ProfiniteGrp`.
* {forward (full := TauCeti.freeProfiniteGroup.of)}`freeProfiniteGroup.of`: the canonical map from
  $`X` to the free profinite group.
* {forward (full := TauCeti.freeProfiniteGroup.fromFreeGroup)}`freeProfiniteGroup.fromFreeGroup`:
  the canonical homomorphism from the discrete free group.
* {forward (full := TauCeti.freeProfiniteGroup.functor)}`freeProfiniteGroup.functor`: the free
  profinite group functor from {forward_lean}`Type u` to {name}`ProfiniteGrp`.
* {forward (full := TauCeti.freeProfiniteGroup.adj)}`freeProfiniteGroup.adj`: the free profinite
  group functor is left adjoint to the forgetful functor.
* {forward (full := TauCeti.freeProfiniteGroup.lift)}`freeProfiniteGroup.lift`: the hom-set
  equivalence of {forward (full := TauCeti.freeProfiniteGroup.adj)}`adj` for an unbundled profinite
  target, extending a map on generators to a continuous homomorphism.
* {forward (full := TauCeti.freeProfiniteGroup.map)}`freeProfiniteGroup.map`:
  {forward_lean (ns := TauCeti.freeProfiniteGroup)}`functor.map` for a map of generating types, as
  an unbundled continuous homomorphism.

## Main results

* {forward (full := TauCeti.freeProfiniteGroup.dense_closure_range_of)}`freeProfiniteGroup.dense_closure_range_of`:
  the generators generate topologically.
* {forward (full := TauCeti.freeProfiniteGroup.hom_ext)}`freeProfiniteGroup.hom_ext`: continuous
  homomorphisms agreeing on the generators are equal.
* {forward (full := TauCeti.freeProfiniteGroup.map_surjective)}`freeProfiniteGroup.map_surjective`:
  a surjection of generating types induces a surjection.
* {forward (full := TauCeti.freeProfiniteGroup.existsUnique_continuousMulEquiv)}`freeProfiniteGroup.existsUnique_continuousMulEquiv`:
  the free profinite group is unique up to a unique topological isomorphism matching the generators.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Chapter 3.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v

/-- The *free profinite group* on a type {lean}`X`: the profinite completion of the discrete free
group on {lean}`X`. What pins this construction down is its universal property, the adjunction
{forward}`freeProfiniteGroup.adj`. -/
noncomputable abbrev freeProfiniteGroup (X : Type u) : ProfiniteGrp.{u} :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup X))

namespace freeProfiniteGroup

variable {X Y Z : Type u}

/-- The canonical homomorphism from the discrete free group on {lean}`X` to the free profinite group
on {lean}`X`. It is Mathlib's unit {name}`ProfiniteGrp.ProfiniteCompletion.eta` at
{lean}`FreeGroup X`, read as a plain monoid homomorphism rather than as a morphism of
{name}`GrpCat`. -/
noncomputable def fromFreeGroup (X : Type u) : FreeGroup X →* freeProfiniteGroup X :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (FreeGroup X))).hom

/-- The canonical map from the generating type into the free profinite group. -/
noncomputable def of (x : X) : freeProfiniteGroup X :=
  fromFreeGroup X (FreeGroup.of x)

/-- {name}`fromFreeGroup` carries the free-group generator at {lean}`x` to the generator
{lean}`of x`. -/
@[simp]
theorem fromFreeGroup_of (x : X) : fromFreeGroup X (FreeGroup.of x) = of x :=
  (rfl)

/-- The underlying function of {name}`fromFreeGroup` is the unit map into the profinite completion.
-/
theorem coe_fromFreeGroup (X : Type u) :
    ⇑(fromFreeGroup X) = ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (FreeGroup X)) :=
  (rfl)

/-- The image of the discrete free group is the subgroup generated by the generators. -/
theorem range_fromFreeGroup (X : Type u) :
    (fromFreeGroup X).range = Subgroup.closure (Set.range (of : X → freeProfiniteGroup X)) := by
  conv_lhs => rw [← FreeGroup.lift.apply_symm_apply (fromFreeGroup X)]
  exact FreeGroup.range_lift_eq_closure

/-- The generators generate the free profinite group topologically. -/
theorem dense_closure_range_of (X : Type u) :
    Dense ((Subgroup.closure (Set.range (of : X → freeProfiniteGroup X)) :
      Subgroup (freeProfiniteGroup X)) : Set (freeProfiniteGroup X)) := by
  rw [← range_fromFreeGroup, MonoidHom.coe_range, coe_fromFreeGroup]
  exact ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of (FreeGroup X))

section HomExt

variable {Q : Type v} [Group Q] [TopologicalSpace Q] [T2Space Q]

/-- Two continuous homomorphisms out of the free profinite group that agree on the generators
are equal. The target need only be a Hausdorff topological space carrying a group structure; no
{lean}`IsTopologicalGroup Q` instance is required. -/
@[ext]
theorem hom_ext {φ ψ : freeProfiniteGroup X →ₜ* Q} (h : ∀ x : X, φ (of x) = ψ (of x)) :
    φ = ψ := by
  refine ProfiniteCompletion.continuousMonoidHom_ext (FreeGroup X) fun w => ?_
  have hcomp : φ.toMonoidHom.comp (fromFreeGroup X) = ψ.toMonoidHom.comp (fromFreeGroup X) :=
    FreeGroup.ext_hom _ _ (by simpa using h)
  simpa [coe_fromFreeGroup] using DFunLike.congr_fun hcomp w

end HomExt

/-- The *free profinite group functor*: the free group functor followed by profinite
completion. Its value at $`X` is {forward_lean}`freeProfiniteGroup X`. -/
@[expose] noncomputable def functor : Type u ⥤ ProfiniteGrp.{u} :=
  GrpCat.free ⋙ ProfiniteGrp.profiniteCompletion

/-- The free profinite group functor sends {lean}`X` to {lean}`freeProfiniteGroup X`. -/
@[simp]
theorem functor_obj (X : Type u) : functor.obj X = freeProfiniteGroup X :=
  rfl

/-- *The universal property of the free profinite group.* The free profinite group functor is
left adjoint to the forgetful functor: it is the free-forgetful adjunction for groups composed
with the profinite completion adjunction. -/
@[expose] noncomputable def adj : functor.{u} ⊣ forget ProfiniteGrp.{u} :=
  GrpCat.adj.comp ProfiniteGrp.ProfiniteCompletion.adjunction

/-- The unit of the adjunction is the inclusion of the generators. -/
theorem adj_unit_app_apply (X : Type u) (x : X) : adj.unit.app X x = of x :=
  (rfl)

section Lift

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P]

/-- The hom-set equivalence of {name}`adj` for an unbundled profinite group {lean}`P`: a map
$`X \to P` on the generators extends to a unique continuous homomorphism
{lean}`freeProfiniteGroup X →ₜ* P`, and the inverse restricts a continuous homomorphism to the
generators. -/
noncomputable def lift : (X → P) ≃ (freeProfiniteGroup X →ₜ* P) :=
  TypeCat.homEquiv.symm.trans <|
    (adj.homEquiv X (ProfiniteGrp.of P)).symm.trans (ConcreteCategory.homEquiv (C := ProfiniteGrp))

/-- {lean}`lift f` is the underlying continuous homomorphism of the inverse hom-set equivalence of
{name}`adj` applied to {lean}`f`. -/
theorem lift_apply (f : X → P) :
    lift f = ((adj.homEquiv X (ProfiniteGrp.of P)).symm (TypeCat.ofHom f)).hom :=
  (rfl)

/-- The inverse of {name}`lift` restricts a continuous homomorphism to the generators. -/
@[simp]
theorem lift_symm_apply (φ : freeProfiniteGroup X →ₜ* P) : lift.symm φ = ⇑φ ∘ of :=
  (rfl)

/-- The lift of {lean}`f` agrees with {lean}`f` on each canonical generator. -/
@[simp]
theorem lift_of (f : X → P) (x : X) : lift f (of x) = f x := by
  have h := lift.symm_apply_apply f
  rw [lift_symm_apply] at h
  exact congrFun h x

/-- The lift is natural in the target. -/
@[simp]
theorem comp_lift {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [TotallyDisconnectedSpace Q] (g : P →ₜ* Q) (f : X → P) :
    g.comp (lift f) = lift (⇑g ∘ f) :=
  hom_ext fun x => by simp

/-- A map whose range generates the target topologically lifts to a surjection. -/
theorem lift_surjective {f : X → P}
    (hf : Dense ((Subgroup.closure (Set.range f) : Subgroup P) : Set P)) :
    Function.Surjective (lift f) := by
  have hle : Subgroup.closure (Set.range f) ≤ (lift f).toMonoidHom.range :=
    Subgroup.closure_le _ |>.2 (by rintro _ ⟨x, rfl⟩; exact ⟨of x, lift_of f x⟩)
  have hdense : Dense (Set.range (lift f)) := hf.mono hle
  rw [← Set.range_eq_univ, ← (map_continuous (lift f)).isClosedMap.isClosed_range.closure_eq,
    hdense.closure_eq]

end Lift

section Map

/-- The continuous homomorphism induced by a map of generating types: the free profinite group
functor applied to {lean}`u`, read as an unbundled continuous homomorphism. -/
noncomputable def map (u : X → Y) : freeProfiniteGroup X →ₜ* freeProfiniteGroup Y :=
  (functor.map (TypeCat.ofHom u)).hom

/-- {lean}`map u` is the free profinite group functor applied to {lean}`u`, as an unbundled
continuous homomorphism. -/
theorem map_def (u : X → Y) : map u = (functor.map (TypeCat.ofHom u)).hom :=
  (rfl)

/-- {lean}`map u` carries the generator at {lean}`x` to the generator at {lean}`u x`. -/
@[simp]
theorem map_of (u : X → Y) (x : X) : map u (of x) = of (u x) := by
  have h := congrArg (fun h : X ⟶ _ => h x) (adj.unit.naturality (TypeCat.ofHom u))
  rw [map_def, ← adj_unit_app_apply, ← adj_unit_app_apply]
  exact h.symm

/-- {name}`map` sends the identity to the identity: {name}`Functor.map_id` for {name}`functor`. -/
@[simp]
theorem map_id : map (id : X → X) = ContinuousMonoidHom.id (freeProfiniteGroup X) := by
  rw [map_def]
  exact congrArg ProfiniteGrp.Hom.hom (functor.map_id X)

/-- {name}`map` is functorial in the generating type: {name}`Functor.map_comp` for {name}`functor`.
-/
@[simp]
theorem map_comp (u : X → Y) (v : Y → Z) : map (v ∘ u) = (map v).comp (map u) := by
  rw [map_def, map_def, map_def]
  exact congrArg ProfiniteGrp.Hom.hom (functor.map_comp (TypeCat.ofHom u) (TypeCat.ofHom v))

/-- {lean}`map u` is the lift of the generators composed with {lean}`u`. -/
theorem map_eq_lift (u : X → Y) : map u = lift (of ∘ u) :=
  hom_ext fun x => by simp

/-- A surjection of generating types induces a surjection of free profinite groups. -/
theorem map_surjective {u : X → Y} (hu : Function.Surjective u) :
    Function.Surjective (map u) := by
  rw [map_eq_lift]
  refine lift_surjective ?_
  rw [hu.range_comp (of : Y → freeProfiniteGroup Y)]
  exact dense_closure_range_of Y

end Map

/-- The free profinite group on an empty type is trivial. -/
instance [IsEmpty X] : Subsingleton (freeProfiniteGroup X) :=
  (ProfiniteCompletion.etaFn_bijective_of_finite (G := FreeGroup X)).2.subsingleton

section Uniqueness

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- *The free profinite group is unique up to a unique isomorphism.* A profinite group {lean}`G`
with a map $`\iota : X \to G` through which every map from {lean}`X` to a profinite group factors
uniquely is topologically isomorphic to {lean}`freeProfiniteGroup X` by a unique isomorphism
matching the two families of generators. -/
theorem existsUnique_continuousMulEquiv (ι : X → G)
    (h : ∀ (P : Type u) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
      [TotallyDisconnectedSpace P] (f : X → P), ∃! φ : G →ₜ* P, ∀ x : X, φ (ι x) = f x) :
    ∃! e : freeProfiniteGroup X ≃ₜ* G, ∀ x : X, e (of x) = ι x := by
  obtain ⟨ψ, hψ, -⟩ := h (freeProfiniteGroup X) of
  have hleft : ψ.comp (lift ι) = ContinuousMonoidHom.id (freeProfiniteGroup X) :=
    hom_ext fun x => by simp [hψ x]
  have hright : (lift ι).comp ψ = ContinuousMonoidHom.id G :=
    (h G ι).unique (fun x => by simp [hψ x]) (fun _ => rfl)
  refine ⟨{ toFun := lift ι, invFun := ψ
            left_inv := fun a => congrArg (fun φ : freeProfiniteGroup X →ₜ* _ => φ a) hleft
            right_inv := fun g => congrArg (fun φ : G →ₜ* G => φ g) hright
            map_mul' := map_mul (lift ι)
            continuous_toFun := map_continuous (lift ι)
            continuous_invFun := map_continuous ψ }, lift_of ι, fun e he => ?_⟩
  have hcoe : e.toContinuousMonoidHom = lift ι := hom_ext fun x => by simp [he x]
  exact ContinuousMulEquiv.ext fun a => congrArg (fun φ : freeProfiniteGroup X →ₜ* G => φ a) hcoe

end Uniqueness

end freeProfiniteGroup

end TauCeti
