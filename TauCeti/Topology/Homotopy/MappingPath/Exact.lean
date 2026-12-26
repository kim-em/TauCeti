/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.Homotopy.MappingPath.Fiber
public import TauCeti.Topology.Homotopy.MappingPath.Functoriality
public import TauCeti.Topology.Homotopy.MappingPath.PathFibration
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact homotopy sequence of a map

Let $`f : X \longrightarrow Y` be a continuous map and $`x` a point of $`X`. The *homotopy fibre* of
$`f` over $`f(x)` is the mapping-path fibre ({name}`TauCeti.MappingPathFiber` of $`f` at
$`f(x)`), of the pairs $`(z, \gamma)` of a point $`z` of $`X` and a path $`\gamma` in $`Y` from
$`f(z)` to $`f(x)`. Its source projection
{forward_lean}`TopCat.Hom.homotopyFiberProj f x`, $`(z, \gamma) \mapsto z`, is a Hurewicz fibration,
with base point the point $`x` with the constant path
({forward_lean}`TopCat.Hom.homotopyFiberBasepoint f x`). This file shows that the homotopy sequence

$`\cdots \to \pi_{n+1}(Y) \to \pi_n(\operatorname{Fib} f) \to \pi_n(X) \to \pi_n(Y) \to \cdots`

of this projection followed by $`f` is exact at the groups of $`X`, and that the composite
$`\pi_{n+1}(X) \to \pi_{n+1}(Y) \to \pi_n(\operatorname{Fib} f)` controls the kernel of the
projection:

* a class of $`X` comes from the homotopy fibre exactly when $`f` kills it
  ({forward}`TopCat.Hom.mem_range_homotopyGroupMap_homotopyFiberProj_iff`);
* if $`f` is surjective on $`\pi_{n+1}`, the projection has trivial kernel on $`\pi_n`
  ({forward}`TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const`).

The proof compares the projection with the fixed-end path fibration of $`Y`, the source projection
of {name}`TauCeti.MappingPathFiber` of {name}`ContinuousMap.id` on $`Y` at $`f(x)`. The map
$`(z, \gamma) \mapsto (f z, \gamma)` is a map of fibrations over $`f`, and it identifies the two
fibres over $`x` and over $`f(x)`, both being the space of loops at $`f(x)`. The total space
of the path fibration is contractible, so its boundary map is surjective with trivial kernel
({name}`TauCeti.TopCat.fibrationBoundary_eq_const_iff_of_subsingleton`,
{name}`TauCeti.TopCat.surjective_fibrationBoundary_of_subsingleton`), and naturality of the boundary
map ({name}`TauCeti.TopCat.fibrationBoundary_map`) shows that the boundary map of the homotopy fibre
is the composite of $`f` with that bijection.

Homotopy groups are indexed as in {module}`TauCeti.Topology.Homotopy.SerreFibration.Exact`:
$`\pi_{n+1}` is modelled on the cube $`I^{\operatorname{Option}(N)}` and $`\pi_n` on $`I^N`, for a
finite index type $`N` with $`n` elements, which may be empty.

## Main declarations

* {forward}`TopCat.Hom.homotopyFiberProj`: the projection of the homotopy fibre of $`f` to $`X`, a
  Hurewicz fibration ({forward}`TopCat.Hom.isHurewiczFibration_homotopyFiberProj`).
* {forward}`TopCat.Hom.homotopyFiberFiberHomeomorph`: the fibre of that projection over $`x` is the
  loop space of $`Y` at $`f(x)`.
* {forward}`TopCat.Hom.mem_range_homotopyGroupMap_homotopyFiberProj_iff`: exactness at the homotopy
  groups of $`X`.
* {forward}`TopCat.Hom.eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const`: the projection has
  trivial kernel on $`\pi_n` when $`f` is surjective on $`\pi_{n+1}`.

## References

* A. Hatcher, _Algebraic Topology_, Section 4.3, the long exact sequence of homotopy fibres.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter IV.8.
-/

public section

open CategoryTheory Set unitInterval TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy

universe w u

namespace TopCat.Hom

variable {N : Type*} [Finite N]

/-! ### The homotopy fibre of a map -/

variable {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) (x : X)

/-- The projection $`(z, \gamma) \mapsto z` of the homotopy fibre
{lean}`MappingPathFiber f.hom (f x)` of {lean}`f` over {lean}`f x`, of the points $`z` of {lean}`X`
with a path from $`f(z)` to {lean}`f x`, to {lean}`X`. -/
def homotopyFiberProj : _root_.TopCat.of (MappingPathFiber f.hom (f x)) ⟶ X :=
  _root_.TopCat.ofHom (MappingPathFiber.proj f.hom (f x))

@[simp]
theorem homotopyFiberProj_apply (z : MappingPathFiber f.hom (f x)) :
    homotopyFiberProj f x z = z.val.1 :=
  MappingPathFiber.proj_apply _ _ z

/-- The projection of the homotopy fibre is a Hurewicz fibration. -/
theorem isHurewiczFibration_homotopyFiberProj :
    IsHurewiczFibration.{w} (homotopyFiberProj f x) :=
  MappingPathFiber.isHurewiczFibration_proj f.hom (f x)

/-- The projection of the homotopy fibre is a Serre fibration. -/
theorem serreFibrations_homotopyFiberProj : serreFibrations (homotopyFiberProj f x) :=
  (isHurewiczFibration_homotopyFiberProj.{0, u} f x).mem_serreFibrations

/-- The base point of the homotopy fibre, in the fibre of its projection over {lean}`x`: the point
{lean}`x` with the constant path at {lean}`f x`. -/
def homotopyFiberBasepoint : (homotopyFiberProj f x).fiber x :=
  ⟨⟨(x, ContinuousMap.const I (f x)), rfl, rfl⟩, homotopyFiberProj_apply f x _⟩

@[simp]
theorem homotopyFiberBasepoint_val :
    (homotopyFiberBasepoint f x).val.val = (x, ContinuousMap.const I (f x)) :=
  (rfl)

/-- The fibre over {lean}`x` of the projection of the homotopy fibre of {lean}`f` is the loop space
of {lean}`Y` at {lean}`f x`. -/
def homotopyFiberFiberHomeomorph : (homotopyFiberProj f x).fiber x ≃ₜ Ω Y (f x) :=
  MappingPathFiber.projFiberHomeomorphPath f.hom (f x) x

@[simp]
theorem homotopyFiberFiberHomeomorph_apply (p : (homotopyFiberProj f x).fiber x) (t : I) :
    homotopyFiberFiberHomeomorph f x p t = p.val.val.2 t :=
  MappingPathFiber.projFiberHomeomorphPath_apply _ _ x p t

/-- The fixed-end path fibration of {lean}`Y` over {lean}`f x`, the source projection of
{lean}`MappingPathFiber (ContinuousMap.id Y) (f x)`. -/
private abbrev pathProj : _root_.TopCat.of (MappingPathFiber (ContinuousMap.id Y) (f x)) ⟶ Y :=
  _root_.TopCat.ofHom (MappingPathFiber.proj (ContinuousMap.id Y) (f x))

private theorem serreFibrations_pathProj : serreFibrations (pathProj f x) :=
  (MappingPathFiber.isHurewiczFibration_proj.{0} (ContinuousMap.id Y) (f x)).mem_serreFibrations

/-- The map $`(z, \gamma) \mapsto (f z, \gamma)` from the homotopy fibre of {lean}`f` to the paths
ending at {lean}`f x`. -/
private abbrev toPath :
    _root_.TopCat.of (MappingPathFiber f.hom (f x)) ⟶
      _root_.TopCat.of (MappingPathFiber (ContinuousMap.id Y) (f x)) :=
  _root_.TopCat.ofHom (MappingPathFiber.map f.hom (ContinuousMap.id Y) rfl rfl)

/-- The homotopy fibre maps to the path fibration over {lean}`f`. -/
private theorem commSq : CommSq (toPath f x) (homotopyFiberProj f x) (pathProj f x) f :=
  ⟨ConcreteCategory.hom_ext _ _ <| ContinuousMap.congr_fun <|
    MappingPathFiber.proj_comp_map f.hom (ContinuousMap.id Y) rfl rfl⟩

omit [Finite N] in
/-- The map of fibrations is a homeomorphism of the fibres over {lean}`x` and over {lean}`f x`, both
the space of loops at {lean}`f x`; so it is bijective on homotopy groups. -/
private theorem bijective_map_fiberMap {e : (homotopyFiberProj f x).fiber x} :
    Function.Bijective (HomotopyGroup.map (N := N) ((commSq f x).fiberMap x).hom
      (rfl : ((commSq f x).fiberMap x) e = _)) := by
  -- Both fibres are the loop space at `f x`, and the map of fibres keeps the loop.
  let φ : (homotopyFiberProj f x).fiber x ≃ₜ (pathProj f x).fiber (f x) :=
    (homotopyFiberFiberHomeomorph f x).trans
      (MappingPathFiber.projFiberHomeomorphPath (ContinuousMap.id Y) (f x) (f x)).symm
  have hφ : ((commSq f x).fiberMap x).hom = ⟨φ, φ.continuous⟩ := by
    refine ContinuousMap.ext fun q ↦ Subtype.ext (Subtype.ext ?_)
    have hφq : (φ q).val.val = (f x, (homotopyFiberFiberHomeomorph f x q).toContinuousMap) :=
      MappingPathFiber.projFiberHomeomorphPath_symm_val_val _ _ _ _
    refine ((congrArg Subtype.val (CommSq.fiberMap_apply_coe (commSq f x) x q)).trans
      (MappingPathFiber.map_val _ _ _ _ _)).trans (hφq ▸ Prod.ext ?_ ?_)
    · exact congrArg f ((homotopyFiberProj_apply f x q.val).symm.trans q.property)
    · exact ContinuousMap.ext fun t ↦ (homotopyFiberFiberHomeomorph_apply f x q t).symm
  have h := (HomotopyGroup.homeomorphEquivOfEq (N := N) φ (DFunLike.congr_fun hφ e).symm).bijective
  rw [funext (HomotopyGroup.homeomorphEquivOfEq_apply φ _)] at h
  convert h

/-- The boundary map of the homotopy fibre of {lean}`f` is {lean}`f` followed by the boundary map of
the path fibration of {lean}`Y`, up to the identification of their fibres. -/
private theorem fibrationBoundary_toPath (a : HomotopyGroup (Option N) X x) :
    fibrationBoundary (serreFibrations_pathProj f x)
        ((commSq f x).fiberMap x (homotopyFiberBasepoint f x)) (HomotopyGroup.map f.hom rfl a) =
      HomotopyGroup.map ((commSq f x).fiberMap x).hom rfl
        (fibrationBoundary (serreFibrations_homotopyFiberProj f x) (homotopyFiberBasepoint f x)
          a) :=
  fibrationBoundary_map (commSq f x) _ _ a

/-- *Exactness of the homotopy sequence of a map at the source.* A class of $`\pi_{n+1}(X, x)`
comes from the homotopy fibre of {lean}`f` exactly when {lean}`f` sends it to the trivial class. -/
theorem mem_range_homotopyGroupMap_homotopyFiberProj_iff {a : HomotopyGroup (Option N) X x} :
    a ∈ range (HomotopyGroup.map (homotopyFiberProj f x).hom
      (Set.mem_singleton_iff.1 (homotopyFiberBasepoint f x).property)) ↔
      HomotopyGroup.map f.hom rfl a = ⟦GenLoop.const⟧ := by
  have hP := serreFibrations_pathProj f x
  rw [mem_range_homotopyGroupMap_iff_fibrationBoundary_eq (serreFibrations_homotopyFiberProj f x),
    ← (fibrationBoundary_eq_const_iff_of_subsingleton hP
      (e := (commSq f x).fiberMap x (homotopyFiberBasepoint f x))),
    fibrationBoundary_toPath, ← GenLoop.map_const ((commSq f x).fiberMap x).hom rfl,
    ← HomotopyGroup.map_mk _ rfl]
  exact (bijective_map_fiberMap (N := N) f x).injective.eq_iff.symm

/-- *The kernel of the projection of the homotopy fibre.* If {lean}`f` is surjective on
$`\pi_{n+1}`, then a class of $`\pi_n` of the homotopy fibre of {lean}`f` which projects to the
trivial class of {lean}`X` is trivial. -/
theorem eq_const_of_homotopyGroupMap_homotopyFiberProj_eq_const
    (hf : Function.Surjective (HomotopyGroup.map (N := Option N) f.hom (rfl : f x = f x)))
    {c : HomotopyGroup N (_root_.TopCat.of (MappingPathFiber f.hom (f x)))
      (homotopyFiberBasepoint f x).val}
    (hc : HomotopyGroup.map (homotopyFiberProj f x).hom
      (Set.mem_singleton_iff.1 (homotopyFiberBasepoint f x).property) c = ⟦GenLoop.const⟧) :
    c = ⟦GenLoop.const⟧ := by
  have hq := serreFibrations_homotopyFiberProj f x
  have hP := serreFibrations_pathProj f x
  -- The class `c` comes from the fibre, and every class of the fibre is a boundary.
  obtain ⟨d, rfl⟩ := (mem_range_homotopyGroupMap_fiberι_iff hq).2 hc
  obtain ⟨a', ha'⟩ := surjective_fibrationBoundary_of_subsingleton hP
    (e := (commSq f x).fiberMap x (homotopyFiberBasepoint f x))
    (HomotopyGroup.map ((commSq f x).fiberMap x).hom rfl d)
  obtain ⟨a, rfl⟩ := hf a'
  rw [fibrationBoundary_toPath] at ha'
  have hd := (bijective_map_fiberMap (N := N) f x).injective ha'
  exact (mem_range_fibrationBoundary_iff hq).1 ⟨a, hd⟩

end TopCat.Hom
