/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Cube.Basic
public import TauCeti.Topology.Homotopy.GenLoop.Covering
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# A covering map induces isomorphisms on higher homotopy groups

Let $`p : E \to X` be a covering map and let $`e : E`. This file shows that postcomposition with
$`p` identifies the homotopy groups of $`E` at $`e` with those of $`X` at $`p(e)`, in every
dimension $`\ge 2`.

Both halves are consequences of Mathlib's covering-space lifting toolkit.

* *Injectivity* holds already in dimension $`\ge 1`. Two generalized loops in $`E` whose
  postcompositions with $`p` are homotopic relative to the cube boundary are themselves
  homotopic relative to the cube boundary: this is Mathlib's
  {name}`IsCoveringMap.homotopicRel_iff_comp`, whose hypothesis "the two maps agree at a point of
  the relative set" is supplied by the corner $`0` of the cube, where both generalized loops
  take the value $`e`.
* *Surjectivity* needs dimension $`\ge 2`. There postcomposition with $`p` is a homeomorphism
  {name}`IsCoveringMap.genLoopHomeomorph`,
  $`\Omega^N(E, e) \simeq_{t} \Omega^N(X, p(e))`, of spaces of generalized loops, whose inverse
  lifts each generalized loop in $`X` to one in $`E` based at $`e`.

The conclusion is packaged as a multiplicative equivalence $`\pi_n(E, e) \simeq_{*} \pi_n(X, p(e))`
for $`n \ge 2`, in the general indexed form and in the {forward_lean}`Fin (n + 2)` form.

## Main declarations

* {forward}`GenLoop.map_homotopic_iff`: postcomposition with a covering map reflects (and
  preserves) homotopy of generalized loops.
* {forward}`GenLoop.map_surjective`: in dimension $`\ge 2`, every generalized loop in the base
  lifts to a generalized loop in the total space based at a prescribed point of the fibre.
* {forward}`HomotopyGroup.map_injective`, {forward}`HomotopyGroup.map_surjective`,
  {forward}`HomotopyGroup.map_bijective`: the induced map on homotopy classes.
* {forward}`IsCoveringMap.homotopyGroupMulEquiv`: the isomorphism
  $`\operatorname{HomotopyGroup}(N, E, e) \simeq_{*} \operatorname{HomotopyGroup}(N, X, p(e))` for
  {forward_lean}`[Nontrivial N]`.
* {forward}`IsCoveringMap.homotopyGroupPiMulEquiv`: its $`\pi_{n + 2}` form.
* {forward}`IsCoveringMap.bijective_homotopyGroupMap_comp`: a weak homotopy equivalence followed by
  a covering map is bijective on homotopy groups in dimensions $`\ge 2`.

## References

The lifting machinery consumed here and in {module}`TauCeti.Topology.Homotopy.GenLoop.Covering`
({name}`IsCoveringMap.liftHomotopy`, {name}`IsCoveringMap.homotopicRel_iff_comp`) is Junyan Xu's
covering-space API in {module}`Mathlib.Topology.Homotopy.Lifting` and
{module}`Mathlib.Topology.Covering.Basic`. Compare Proposition 4.1 of \[hatcher02\].
-/

public section

open scoped unitInterval Topology Topology.Homotopy

variable {N X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X} {e : E}

namespace GenLoop

/-- Postcomposition with a covering map {lean}`p` neither creates nor destroys homotopies between
generalized loops in the total space: two generalized loops based at {lean}`e` are homotopic
relative to the cube boundary if and only if their postcompositions with {lean}`p` are.

The reverse implication is {name}`GenLoop.map_homotopic` and needs no hypothesis on {lean}`p`;
the forward implication lifts the homotopy, using that both generalized loops take the value
{lean}`e` at the corner $`0` of the cube. -/
@[simp]
theorem map_homotopic_iff [Nonempty N] (hp : IsCoveringMap p) {F G : Ω^ N E e} :
    _root_.GenLoop.Homotopic (map ⟨p, hp.continuous⟩ rfl F) (map ⟨p, hp.continuous⟩ rfl G) ↔
      _root_.GenLoop.Homotopic F G := by
  unfold _root_.GenLoop.Homotopic
  rw [_root_.GenLoop.coe_map, _root_.GenLoop.coe_map]
  exact (hp.homotopicRel_iff_comp (f₀ := (F : C(I^N, E))) (f₁ := (G : C(I^N, E)))
    ⟨0, TauCeti.zero_mem_cubeBoundary,
      (_root_.GenLoop.boundary F 0 TauCeti.zero_mem_cubeBoundary).trans
        (_root_.GenLoop.boundary G 0 TauCeti.zero_mem_cubeBoundary).symm⟩).symm

/-- Every generalized loop in the base of a covering map lifts, in dimensions $`\ge 2`, to a
generalized loop in the total space based at any prescribed point {lean}`e` of the fibre.

The index type is assumed nontrivial (equivalently: the dimension is at least $`2`); the lift is
the inverse of the homeomorphism {name}`IsCoveringMap.genLoopHomeomorph`. In dimension $`1` the
statement is false: a loop in the base lifts to a _path_ in the total space, whose endpoint need
not return to {lean}`e`. -/
theorem map_surjective [Nontrivial N] (hp : IsCoveringMap p) (f : Ω^ N X (p e)) :
    ∃ F : Ω^ N E e, map ⟨p, hp.continuous⟩ rfl F = f :=
  ⟨(hp.genLoopHomeomorph e).symm f, _root_.GenLoop.ext _ _ fun y =>
    (_root_.GenLoop.map_apply _ _ _ y).trans (hp.apply_genLoopHomeomorph_symm_apply e f y)⟩

end GenLoop

namespace HomotopyGroup

/-- A covering map is injective on homotopy groups in every positive dimension. -/
theorem map_injective [Nonempty N] (hp : IsCoveringMap p) :
    Function.Injective (map (N := N) (⟨p, hp.continuous⟩ : C(E, X)) (rfl : p e = p e)) := by
  intro a b
  refine Quotient.inductionOn₂ a b fun F G h => ?_
  exact Quotient.sound ((GenLoop.map_homotopic_iff hp).1 (Quotient.exact h))

/-- A covering map is surjective on homotopy groups in dimensions $`\ge 2`. -/
theorem map_surjective [Nontrivial N] (hp : IsCoveringMap p) :
    Function.Surjective (map (N := N) (⟨p, hp.continuous⟩ : C(E, X)) (rfl : p e = p e)) := by
  refine Quotient.ind fun f => ?_
  obtain ⟨F, hF⟩ := GenLoop.map_surjective hp f
  exact ⟨⟦F⟧, by rw [map_mk, hF]⟩

/-- A covering map is bijective on homotopy groups in dimensions $`\ge 2`, read at any basepoint of
the base equal to the image of the basepoint of the total space. -/
theorem map_bijective [Nontrivial N] (hp : IsCoveringMap p) {x : X} (hx : p e = x) :
    Function.Bijective (map (N := N) (⟨p, hp.continuous⟩ : C(E, X)) hx) := by
  subst hx
  exact ⟨map_injective hp, map_surjective hp⟩

end HomotopyGroup

namespace TauCeti

/-- *A covering map induces an isomorphism on homotopy groups in dimensions $`\ge 2`.*

Postcomposition with {lean}`p` is a group isomorphism $`\pi_N(E, e) \simeq_{*} \pi_N(X, p(e))`
whenever the index type {lean}`N` has at least two elements. No connectivity hypothesis on {lean}`E`
or {lean}`X` is needed: both halves are statements about lifting cubes. -/
noncomputable def _root_.IsCoveringMap.homotopyGroupMulEquiv [DecidableEq N] [Nontrivial N]
    (hp : _root_.IsCoveringMap p) (e : E) :
    HomotopyGroup N E e ≃* HomotopyGroup N X (p e) := by
  classical
  exact MulEquiv.ofBijective (HomotopyGroup.mapHom (⟨p, hp.continuous⟩ : C(E, X)) rfl)
    ⟨HomotopyGroup.map_injective hp, HomotopyGroup.map_surjective hp⟩

@[simp]
theorem _root_.IsCoveringMap.homotopyGroupMulEquiv_apply [DecidableEq N] [Nontrivial N]
    (hp : _root_.IsCoveringMap p) (e : E) (a : HomotopyGroup N E e) :
    IsCoveringMap.homotopyGroupMulEquiv hp e a =
      HomotopyGroup.map (⟨p, hp.continuous⟩ : C(E, X)) rfl a :=
  (rfl)

/-- The $`\pi_{n + 2}` form of {name}`IsCoveringMap.homotopyGroupMulEquiv`: a covering map
$`p : E \to X` induces $`\pi_{n + 2}(E, e) \simeq_{*} \pi_{n + 2}(X, p(e))` for every
$`n : \mathbb{N}`. -/
noncomputable def _root_.IsCoveringMap.homotopyGroupPiMulEquiv (hp : _root_.IsCoveringMap p)
    (e : E) (n : ℕ) : π_ (n + 2) E e ≃* π_ (n + 2) X (p e) :=
  IsCoveringMap.homotopyGroupMulEquiv hp e

@[simp]
theorem _root_.IsCoveringMap.homotopyGroupPiMulEquiv_apply (hp : _root_.IsCoveringMap p) (e : E)
    (n : ℕ) (a : π_ (n + 2) E e) :
    IsCoveringMap.homotopyGroupPiMulEquiv hp e n a =
      HomotopyGroup.map (⟨p, hp.continuous⟩ : C(E, X)) rfl a :=
  (rfl)

/-- *A weak homotopy equivalence followed by a covering map is bijective on homotopy groups in
dimensions $`\ge 2`.* If {lean}`f y = p (s y)` for every {lean}`y`, where {lean}`s` is a weak
homotopy equivalence and {lean}`p` a covering map, then {lean}`f` induces a bijection
$`\pi_N(Y, y) \to \pi_N(X, f y)` whenever {lean}`N` has at least two elements. -/
theorem _root_.IsCoveringMap.bijective_homotopyGroupMap_comp [Finite N] [Nontrivial N]
    {Y : Type*} [TopologicalSpace Y] (hp : _root_.IsCoveringMap p) {s : C(Y, E)}
    (hs : s.IsWeakHomotopyEquivalence) {f : C(Y, X)} (hf : ∀ y, f y = p (s y)) (y : Y) :
    Function.Bijective (HomotopyGroup.map (N := N) f (rfl : f y = f y)) := by
  have h := (HomotopyGroup.map_bijective (N := N) hp (rfl : p (s y) = p (s y))).comp
    (hs.map_bijective N y)
  rw [HomotopyGroup.map_comp_map] at h
  exact (HomotopyGroup.bijective_map_congr (ContinuousMap.ext fun y' ↦ (hf y').symm) _ _).1 h

end TauCeti
