/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import TauCeti.RingTheory.Idempotents.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# A module over a path algebra is a representation of the quiver

A left module $`M` over the path algebra $`kQ` of a finite quiver carries one $`k`-subspace for each
vertex, $`M_v = e_v M`, and one $`k`-linear map for each path, the action of that path. This file
builds that data and proves the three facts that make it a representation of $`Q`:

* the vertex subspaces are an internal direct sum, $`M = \bigoplus_v e_v M`
  ({forward}`TauCeti.isInternal_vertexComponent`);
* a path from $`a` to $`b` carries $`M_a` into $`M_b` and annihilates every other vertex subspace
  ({forward}`TauCeti.ofPath_smul_mem_vertexComponent`,
  {forward}`TauCeti.ofPath_smul_eq_zero_of_ne_of_mem_vertexComponent`);
* the resulting maps are functorial in the path ({forward}`TauCeti.pathMap_nil`,
  {forward}`TauCeti.pathMap_comp`) and in the module ({forward}`TauCeti.vertexComponentMap_id`,
  {forward}`TauCeti.vertexComponentMap_comp`), the two being compatible
  ({forward}`TauCeti.vertexComponentMap_comp_pathMap`).

This is the direction "module ↦ representation" of the equivalence between representations of $`Q`
and left $`kQ`-modules; the vertex idempotents are what makes it work, and the finiteness of the
vertex set is load-bearing, being what makes $`\sum_v e_v = 1` a finite sum and $`kQ` unital.

The orientation is fixed by the _later factor first_ product of {name}`TauCeti.pathAlgebra`: with
it, $`e_b \cdot p = p` and $`p \cdot e_a = p` for a path $`p` from $`a` to $`b`, so left
multiplication by $`p` sends the component at the *source* to the component at the *target*, and the
representations obtained here are the covariant ones. Reversing the product would transpose every
statement below.

## Implementation notes

Only the underlying data and its functoriality are built here: no object of
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.Basic")}`TauCeti.QuiverRep` for
$`k` and $`Q` (functors from $`\operatorname{Paths}(Q)` to $`\operatorname{ModuleCat}(k)`, in
{module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.Basic`) and no functor into it
is assembled, and
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector")}`TauCeti.dimVector`
is not used. Two things keep that out of this file. First,
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.Basic")}`TauCeti.QuiverRep` is
stated over a {forward_lean}`Ring k` while everything below needs only a
{forward_lean}`CommSemiring k`, so assembling the functor here would either restrict the results or
duplicate them. Second, that assembly is the equivalence
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.AsModule")}`TauCeti.quiverRepEquivalence`
itself, built in {module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.OfModule` and
{module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.AsModule`, of which this file
is the object-and-morphism half.

## Main definitions

* {forward}`TauCeti.vertexComponent` applied to $`k`, $`M` and $`v`: the $`k`-subspace $`e_v M` of a
  $`kQ`-module $`M`.
* {forward}`TauCeti.pathMap` applied to $`k`, $`M` and $`p`: the $`k`-linear map $`M_a \to M_b`
  given by the action of a path $`p` from $`a` to $`b`.
* {forward}`TauCeti.vertexComponentMap` applied to $`k`, $`f` and $`v`: the restriction of a
  $`kQ`-linear map $`f` to the components at $`v`.
* {forward}`TauCeti.vertexProjection` applied to $`k`, $`M` and $`v`: the projection
  $`x \mapsto e_v \cdot x` of $`M` onto its component at $`v`, the decomposition
  $`M = \bigoplus_v e_v M` read one vertex at a time.

## Main results

* {forward}`TauCeti.sum_coe_vertexProjection`: the vertex projections of $`x` sum back to $`x`, the
  vertex idempotents summing to $`1`.
* {forward}`TauCeti.isInternal_vertexComponent`: $`M = \bigoplus_v e_v M`, with
  {forward}`TauCeti.coe_ofBijective_coeLinearMap_symm_apply_vertexComponent` reading off the
  component of $`x` at $`v` as $`e_v \cdot x`.
* {forward}`TauCeti.finrank_eq_sum_finrank_vertexComponent`: for a $`kQ`-module finite-dimensional
  over a field $`k`, the dimension of $`M` is the sum of the dimensions of the vertex subspaces —
  the total dimension read off the dimension vector.
* {forward}`TauCeti.pathMap_nil` and {forward}`TauCeti.pathMap_comp`: the path maps are functorial,
  the trivial path acting as the identity and a concatenation as the composite.
* {forward}`TauCeti.vertexComponentMap_comp_pathMap`: the path maps are natural in the module.

## References

The equivalence between representations of $`Q` and left $`kQ`-modules is classical; see
Assem--Simson--Skowroński, _Elements of the Representation Theory of Associative Algebras I_,
Ch. III, or Schiffler, _Quiver Representations_, Ch. 5.
-/

public section

namespace TauCeti

open PathAlgebra

open scoped DirectSum Pointwise

section Component

variable (k : Type w) {Q : Type u} [CommSemiring k] [Quiver.{v} Q] [Finite Q]
variable (M : Type*) [AddCommMonoid M] [Module k M] [Module (pathAlgebra k Q) M]
  [IsScalarTower k (pathAlgebra k Q) M]

/-- The *vertex component* $`e_v M` of a module over the path algebra: the {lean}`k`-subspace on
which the vertex idempotent at {lean}`v` acts as the identity. It is the value at {lean}`v` of the
representation of {lean}`Q` attached to {lean}`M`. -/
noncomputable def vertexComponent (v : Q) : Submodule k M :=
  vertexIdempotent k v • (⊤ : Submodule k M)

/-- *The defining equation of the vertex component*: it is the piece $`e_v \cdot \top` (with $`\top`
the top $`k`-submodule of $`M`) cut out by the vertex idempotent. This is the bridge to the general
theory: through it both Mathlib's pointwise API and the general lemmas about such a piece —
{name}`IsIdempotentElem.mem_smul_top_iff_smul_eq_self`, {name}`TauCeti.isInternal_smul_top`, … —
apply to {name}`TauCeti.vertexComponent`, without its body being exposed.

Not {attr}`@[simp]`: rewriting with it would unfold the abstraction everywhere and take
{forward}`TauCeti.mem_vertexComponent_iff_smul_eq_self` and the results below out of simp normal
form. -/
theorem vertexComponent_def (v : Q) :
    vertexComponent k M v = vertexIdempotent k v • (⊤ : Submodule k M) := (rfl)

variable {k M}

/-- Membership in $`e_v M` is the fixed-point condition for the vertex idempotent. -/
@[simp]
theorem mem_vertexComponent_iff_smul_eq_self {v : Q} {x : M} :
    x ∈ vertexComponent k M v ↔ (vertexIdempotent k v : pathAlgebra k Q) • x = x := by
  rw [vertexComponent_def]
  exact IsIdempotentElem.mem_smul_top_iff_smul_eq_self (vertexIdempotent_mul_self v)

/-- The vertex idempotent fixes its own component. -/
@[simp]
theorem vertexIdempotent_smul_eq_self_of_mem_vertexComponent {v : Q} {x : M}
    (hx : x ∈ vertexComponent k M v) : (vertexIdempotent k v : pathAlgebra k Q) • x = x :=
  mem_vertexComponent_iff_smul_eq_self.1 hx

/-- *A path lands in the component of its target.* Together with
{forward}`TauCeti.ofPath_smul_eq_zero_of_ne_of_mem_vertexComponent` this says that a path from
{lean}`a` to {lean}`b` acts as a map from the component at its _source_ to the component at its
_target_, which is the orientation the _later factor first_ product of the path algebra was chosen
to produce. -/
theorem ofPath_smul_mem_vertexComponent {a b : Q} (p : _root_.Quiver.Path a b) (x : M) :
    (ofPath ⟨a, b, p⟩ : pathAlgebra k Q) • x ∈ vertexComponent k M b := by
  rw [vertexComponent_def]
  exact smul_mem_smul_top_of_mul_eq_self (vertexIdempotent_mul_ofPath p) x

/-- *A path annihilates every vertex component but that of its source.* -/
theorem ofPath_smul_eq_zero_of_ne_of_mem_vertexComponent {a b c : Q} (p : _root_.Quiver.Path a b)
    (h : c ≠ a) {x : M} (hx : x ∈ vertexComponent k M c) :
    (ofPath ⟨a, b, p⟩ : pathAlgebra k Q) • x = 0 :=
  smul_eq_zero_of_mul_eq_zero_of_mem_smul_top (ofPath_mul_vertexIdempotent_of_ne _ h)
    (by rwa [vertexComponent_def] at hx)

variable (k M)

/-- The {lean}`k`-linear map $`e_a M \to e_b M` given by the action of a path from {lean}`a` to
{lean}`b`. These are the structure maps of the representation of {lean}`Q` attached to {lean}`M`. -/
noncomputable def pathMap {a b : Q} (p : _root_.Quiver.Path a b) :
    vertexComponent k M a →ₗ[k] vertexComponent k M b where
  toFun x := ⟨(ofPath ⟨a, b, p⟩ : pathAlgebra k Q) • (x : M),
    ofPath_smul_mem_vertexComponent p (x : M)⟩
  map_add' x y := Subtype.ext (smul_add _ (x : M) (y : M))
  map_smul' r x := Subtype.ext (smul_comm (ofPath ⟨a, b, p⟩ : pathAlgebra k Q) r (x : M))

@[simp]
theorem coe_pathMap_apply {a b : Q} (p : _root_.Quiver.Path a b)
    (x : vertexComponent k M a) :
    (pathMap k M p x : M) = (ofPath ⟨a, b, p⟩ : pathAlgebra k Q) • (x : M) :=
  (rfl)

/-- *The trivial path acts as the identity.* -/
@[simp]
theorem pathMap_nil (a : Q) :
    pathMap k M (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) = LinearMap.id := by
  ext x
  rw [coe_pathMap_apply, ← vertexIdempotent_eq_ofPath,
    vertexIdempotent_smul_eq_self_of_mem_vertexComponent x.property]
  simp

/-- *Concatenation of paths is composition of the maps they act by.* Together with
{name}`TauCeti.pathMap_nil` this says that the assignment $`v \mapsto e_v M` is functorial in the
path. -/
@[simp]
theorem pathMap_comp {a b c : Q} (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path b c) :
    pathMap k M (p.comp q) = (pathMap k M q).comp (pathMap k M p) := by
  ext x
  simp only [coe_pathMap_apply, LinearMap.coe_comp, Function.comp_apply]
  rw [smul_smul, ofPath_mul_ofPath_of_comp q p]

/-- The composition law in the form paths are destructured: extending {lean}`p` by an arrow
{lean}`f` composes the map of {lean}`p` with that of {lean}`f`. -/
@[simp]
theorem pathMap_cons {a b c : Q} (p : _root_.Quiver.Path a b) (f : b ⟶ c) :
    pathMap k M (p.cons f) = (pathMap k M f.toPath).comp (pathMap k M p) := by
  rw [← _root_.Quiver.Path.comp_toPath_eq_cons, pathMap_comp]

end Component

section Projection

variable (k : Type w) {Q : Type u} [CommSemiring k] [Quiver.{v} Q] [Finite Q]
variable (M : Type*) [AddCommMonoid M] [Module k M] [Module (pathAlgebra k Q) M]
  [IsScalarTower k (pathAlgebra k Q) M]

/-- *The projection of a module onto a vertex component*, $`x \mapsto e_v \cdot x`. It reads the
decomposition $`M = \bigoplus_v e_v M` ({forward}`TauCeti.isInternal_vertexComponent`) one vertex at
a time; the facts about it that matter are that its values sum to the identity
({forward}`TauCeti.sum_coe_vertexProjection`) and that it is the identity on the component at
{lean}`v` and zero on the component at any other vertex. -/
noncomputable def vertexProjection (v : Q) : M →ₗ[k] vertexComponent k M v where
  toFun x := ⟨(vertexIdempotent k v : pathAlgebra k Q) • x, by
    rw [vertexIdempotent_eq_ofPath]
    exact ofPath_smul_mem_vertexComponent _root_.Quiver.Path.nil x⟩
  map_add' x y := Subtype.ext (smul_add _ x y)
  map_smul' r x := Subtype.ext (smul_comm (vertexIdempotent k v : pathAlgebra k Q) r x)

@[simp]
theorem coe_vertexProjection_apply (v : Q) (x : M) :
    (vertexProjection k M v x : M) = (vertexIdempotent k v : pathAlgebra k Q) • x :=
  (rfl)

variable {k M}

/-- *The vertex projections sum to the identity*, because the vertex idempotents sum to $`1`. -/
theorem sum_coe_vertexProjection [Fintype Q] (x : M) :
    ∑ v : Q, (vertexProjection k M v x : M) = x := by
  simp only [coe_vertexProjection_apply, ← Finset.sum_smul, ← one_def, one_smul]

/-- The projection at {lean}`v` fixes the component at {lean}`v`. -/
theorem coe_vertexProjection_apply_of_mem {v : Q} {x : M} (hx : x ∈ vertexComponent k M v) :
    (vertexProjection k M v x : M) = x := by
  rw [coe_vertexProjection_apply, vertexIdempotent_smul_eq_self_of_mem_vertexComponent hx]

/-- The projection at {lean}`u` kills the component at any other vertex. -/
theorem coe_vertexProjection_apply_eq_zero_of_ne {u v : Q} (h : u ≠ v) {x : M}
    (hx : x ∈ vertexComponent k M v) : (vertexProjection k M u x : M) = 0 := by
  rw [coe_vertexProjection_apply, ← vertexIdempotent_smul_eq_self_of_mem_vertexComponent hx,
    smul_smul, vertexIdempotent_mul_vertexIdempotent_of_ne h, zero_smul]

end Projection

section Naturality

variable (k : Type w) {Q : Type u} [CommSemiring k] [Quiver.{v} Q] [Finite Q]
variable {M N P : Type*} [AddCommMonoid M] [Module k M] [Module (pathAlgebra k Q) M]
  [IsScalarTower k (pathAlgebra k Q) M] [AddCommMonoid N] [Module k N]
  [Module (pathAlgebra k Q) N] [IsScalarTower k (pathAlgebra k Q) N] [AddCommMonoid P]
  [Module k P] [Module (pathAlgebra k Q) P] [IsScalarTower k (pathAlgebra k Q) P]

/-- A $`kQ`-linear map restricts to a {lean}`k`-linear map between the components at each vertex: it
commutes with the action of $`e_v`, so it preserves the fixed points of $`e_v`. This is
{name}`TauCeti.smulTopMap` at the vertex idempotent. -/
noncomputable def vertexComponentMap (f : M →ₗ[pathAlgebra k Q] N) (v : Q) :
    vertexComponent k M v →ₗ[k] vertexComponent k N v :=
  smulTopMap k (vertexIdempotent k v) f

@[simp]
theorem coe_vertexComponentMap_apply (f : M →ₗ[pathAlgebra k Q] N) (v : Q)
    (x : vertexComponent k M v) : (vertexComponentMap k f v x : N) = f (x : M) :=
  coe_smulTopMap_apply _ f x

/-- *The restriction to the components is functorial*: the identity restricts to the identity.
This is {name}`TauCeti.smulTopMap_id` at the vertex idempotent. -/
@[simp]
theorem vertexComponentMap_id (v : Q) :
    vertexComponentMap k (LinearMap.id : M →ₗ[pathAlgebra k Q] M) v = LinearMap.id :=
  smulTopMap_id _

/-- *The restriction to the components is functorial*: a composite restricts to the composite of
the restrictions. This is {name}`TauCeti.smulTopMap_comp` at the vertex idempotent. -/
@[simp]
theorem vertexComponentMap_comp (g : N →ₗ[pathAlgebra k Q] P) (f : M →ₗ[pathAlgebra k Q] N)
    (v : Q) :
    vertexComponentMap k (g.comp f) v
      = (vertexComponentMap k g v).comp (vertexComponentMap k f v) :=
  smulTopMap_comp _ g f

/-- *The path maps are natural in the module*: restricting a $`kQ`-linear map to the vertex
components commutes with the action of every path. This is the morphism half of the passage from
$`kQ`-modules to representations of {lean}`Q`. -/
@[simp]
theorem vertexComponentMap_comp_pathMap (f : M →ₗ[pathAlgebra k Q] N) {a b : Q}
    (p : _root_.Quiver.Path a b) :
    (vertexComponentMap k f b).comp (pathMap k M p)
      = (pathMap k N p).comp (vertexComponentMap k f a) := by
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, coe_vertexComponentMap_apply,
    coe_pathMap_apply]
  exact map_smul f _ (x : M)

end Naturality

section Internal

variable (k : Type w) {Q : Type u} [CommSemiring k] [Quiver.{v} Q] [Finite Q] [DecidableEq Q]
variable (M : Type*) [AddCommMonoid M] [Module k M] [Module (pathAlgebra k Q) M]
  [IsScalarTower k (pathAlgebra k Q) M]

/-- *A module over the path algebra is the direct sum of its vertex components*,
$`M = \bigoplus_v e_v M`. The component of $`x` at $`v` is $`e_v \cdot x`, and the decomposition is
the one the identity $`\sum_v e_v = 1` provides. -/
theorem isInternal_vertexComponent :
    DirectSum.IsInternal fun v : Q => vertexComponent k M v := by
  let := Fintype.ofFinite Q
  simp only [vertexComponent_def]
  exact isInternal_smul_top (completeOrthogonalIdempotents_vertexIdempotent k Q)

/-- *The component of {lean}`x` at {lean}`v` is $`e_v \cdot x`*: the inverse of the decomposition,
read off one vertex at a time. -/
@[simp]
theorem coe_ofBijective_coeLinearMap_symm_apply_vertexComponent (x : M) (v : Q) :
    (((LinearEquiv.ofBijective (DirectSum.coeLinearMap fun w : Q => vertexComponent k M w)
        (isInternal_vertexComponent k M)).symm x v : vertexComponent k M v) : M)
      = (vertexIdempotent k v : pathAlgebra k Q) • x := by
  let := Fintype.ofFinite Q
  exact coe_ofBijective_coeLinearMap_symm_apply_smul_top
    (completeOrthogonalIdempotents_vertexIdempotent k Q) x v

end Internal

section Finrank

variable (k : Type w) {Q : Type u} [Field k] [Quiver.{v} Q] [Fintype Q]
variable (M : Type*) [AddCommGroup M] [Module k M] [Module (pathAlgebra k Q) M]
  [IsScalarTower k (pathAlgebra k Q) M] [Module.Finite k M]

/-- *The dimension of a finite-dimensional $`kQ`-module is the sum of the dimensions of its vertex
components*: the total dimension is read off the dimension vector $`v \mapsto \dim(e_v M)`. -/
theorem finrank_eq_sum_finrank_vertexComponent :
    Module.finrank k M = ∑ v : Q, Module.finrank k (vertexComponent k M v : Submodule k M) := by
  rw [finrank_eq_sum_finrank_smul_top (completeOrthogonalIdempotents_vertexIdempotent k Q)]
  exact Finset.sum_congr rfl fun v _ => by rw [vertexComponent_def]

end Finrank

end TauCeti
