/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.GenLoop.Homeomorph
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher homotopy groups are homeomorphism invariants

The functoriality API in {module}`TauCeti.Topology.Homotopy.HomotopyGroup.Map` records the map
{name}`HomotopyGroup.map` on homotopy classes induced by a based continuous map (a monoid
homomorphism {name}`HomotopyGroup.mapHom` in positive dimensions), but it stops short of packaging a
homeomorphism as an _isomorphism_ of homotopy groups. This file supplies that: a homeomorphism
$`e : X \simeq_{t} Y` induces an equivalence $`\pi_N(X, x) \simeq \pi_N(Y, e x)` in every dimension,
and a group isomorphism $`\pi_N(X, x) \simeq_{*} \pi_N(Y, e(x))` in positive dimensions, and more
generally the versions sending $`x` to any $`y` with $`e(x) = y`.

The forward and inverse application lemmas characterize these equivalences as
{name}`HomotopyGroup.map` for $`e` and {name}`Homeomorph.symm` of $`e`, respectively.

Transporting a homotopy-group computation across a homeomorphism is the dimension-$`N` analogue of
{name (scope := "TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic")}`FundamentalGroup.homeomorphMulEquiv`.

## Main declarations

* {forward}`HomotopyGroup.homeomorphEquivOfEq`: $`\pi_N(X, x) \simeq \pi_N(Y, y)` from
  $`e : X \simeq_{t} Y` with $`e(x) = y`.
* {forward}`HomotopyGroup.homeomorphEquiv`: $`\pi_N(X, x) \simeq \pi_N(Y, e x)`.
* {forward}`HomotopyGroup.homeomorphMulEquivOfEq`: the positive-dimensional group isomorphism
  $`\pi_N(X, x) \simeq_{*} \pi_N(Y, y)`.
* {forward}`HomotopyGroup.homeomorphMulEquiv`: $`\pi_N(X, x) \simeq_{*} \pi_N(Y, e(x))`.
* {forward}`HomotopyGroup.map_eq_comp_of_isEmbedding`: the map induced by an embedding factors
  through the homeomorphism of its source with its range.
-/

public section

open scoped unitInterval Topology Topology.Homotopy

namespace HomotopyGroup

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X} {y : Y}

/-- A homeomorphism {lean}`e : X ≃ₜ Y` carrying {lean}`x` to {lean}`y` induces an equivalence of
homotopy groups $`\pi_N(X, x) \simeq \pi_N(Y, y)`. The forward map is {name}`HomotopyGroup.map` of
{lean}`e`; the inverse is {name}`HomotopyGroup.map` of {lean}`e.symm`. This holds in every dimension
{lean}`N`. -/
@[expose] noncomputable def homeomorphEquivOfEq (e : X ≃ₜ Y) (h : e x = y) :
    HomotopyGroup N X x ≃ HomotopyGroup N Y y where
  toFun := map ⟨e, e.continuous⟩ h
  invFun := map ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr h.symm)
  left_inv a :=
    map_map_of_comp_eq_id ⟨e.symm, e.symm.continuous⟩ ⟨e, e.continuous⟩ h
      (e.symm_apply_eq.mpr h.symm)
      (ContinuousMap.ext fun t => e.symm_apply_apply t) a
  right_inv b :=
    map_map_of_comp_eq_id ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩
      (e.symm_apply_eq.mpr h.symm) h
      (ContinuousMap.ext fun t => e.apply_symm_apply t) b

@[simp]
theorem homeomorphEquivOfEq_apply (e : X ≃ₜ Y) (h : e x = y) (a : HomotopyGroup N X x) :
    homeomorphEquivOfEq e h a = map ⟨e, e.continuous⟩ h a :=
  rfl

@[simp]
theorem homeomorphEquivOfEq_symm_apply (e : X ≃ₜ Y) (h : e x = y) (b : HomotopyGroup N Y y) :
    (homeomorphEquivOfEq e h).symm b =
      map ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr h.symm) b :=
  rfl

/-- The equivalence induced by a homeomorphism sends the class of the constant generalized loop
to the class of the constant generalized loop. This also covers dimension zero. -/
@[simp]
theorem homeomorphEquivOfEq_mk_const (e : X ≃ₜ Y) (h : e x = y) :
    homeomorphEquivOfEq e h (⟦(_root_.GenLoop.const : Ω^ N X x)⟧ : HomotopyGroup N X x) =
      (⟦(_root_.GenLoop.const : Ω^ N Y y)⟧ : HomotopyGroup N Y y) :=
  congrArg _ (GenLoop.map_const _ _)

/-- A homeomorphism {lean}`e : X ≃ₜ Y` induces an equivalence of homotopy groups
$`\pi_N(X, x) \simeq \pi_N(Y, e x)`, in every dimension {lean}`N`. -/
@[expose] noncomputable def homeomorphEquiv (e : X ≃ₜ Y) (x : X) :
    HomotopyGroup N X x ≃ HomotopyGroup N Y (e x) :=
  homeomorphEquivOfEq e rfl

@[simp]
theorem homeomorphEquiv_apply (e : X ≃ₜ Y) (x : X) (a : HomotopyGroup N X x) :
    homeomorphEquiv e x a = map ⟨e, e.continuous⟩ rfl a :=
  rfl

@[simp]
theorem homeomorphEquiv_symm_apply (e : X ≃ₜ Y) (x : X) (b : HomotopyGroup N Y (e x)) :
    (homeomorphEquiv e x).symm b =
      map ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x) b :=
  rfl

/-- A homeomorphism {lean}`e : X ≃ₜ Y` carrying {lean}`x` to {lean}`y` induces an isomorphism of
homotopy groups $`\pi_N(X, x) \simeq_{*} \pi_N(Y, y)` in positive dimensions. -/
@[expose] noncomputable def homeomorphMulEquivOfEq [DecidableEq N] [Nonempty N]
    (e : X ≃ₜ Y) (h : e x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y :=
  { homeomorphEquivOfEq e h with
    map_mul' := map_mul ⟨e, e.continuous⟩ h }

@[simp]
theorem homeomorphMulEquivOfEq_apply [DecidableEq N] [Nonempty N] (e : X ≃ₜ Y) (h : e x = y)
    (a : HomotopyGroup N X x) :
    homeomorphMulEquivOfEq e h a = map ⟨e, e.continuous⟩ h a :=
  rfl

@[simp]
theorem homeomorphMulEquivOfEq_symm_apply [DecidableEq N] [Nonempty N] (e : X ≃ₜ Y) (h : e x = y)
    (b : HomotopyGroup N Y y) : (homeomorphMulEquivOfEq e h).symm b =
      map ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr h.symm) b :=
  rfl

/-- A homeomorphism {lean}`e : X ≃ₜ Y` induces an isomorphism of homotopy groups
$`\pi_N(X, x) \simeq_{*} \pi_N(Y, e(x))` in positive dimensions. -/
@[expose] noncomputable def homeomorphMulEquiv [DecidableEq N] [Nonempty N] (e : X ≃ₜ Y) (x : X) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y (e x) :=
  homeomorphMulEquivOfEq e rfl

@[simp]
theorem homeomorphMulEquiv_apply [DecidableEq N] [Nonempty N] (e : X ≃ₜ Y) (x : X)
    (a : HomotopyGroup N X x) :
    homeomorphMulEquiv e x a = map ⟨e, e.continuous⟩ rfl a :=
  rfl

@[simp]
theorem homeomorphMulEquiv_symm_apply [DecidableEq N] [Nonempty N] (e : X ≃ₜ Y) (x : X)
    (b : HomotopyGroup N Y (e x)) : (homeomorphMulEquiv e x).symm b =
      map ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x) b :=
  rfl

/-- The map induced on homotopy groups by an embedding $`f : X \to Y` is the map induced by the
inclusion of its range into {lean}`Y`, read through the homeomorphism of {lean}`X` with the range of
{lean}`f`. The inclusion is stated as that of {lean}`Set.range f` into {lean}`(Set.univ : Set Y)`,
followed by {lean}`Homeomorph.Set.univ Y`, the form in which homotopy groups of subspaces of a space
are compared. -/
theorem map_eq_comp_of_isEmbedding {f : C(X, Y)} (hf : Topology.IsEmbedding f) (x : X) :
    map (N := N) (x := x) f rfl =
      homeomorphEquivOfEq (Homeomorph.Set.univ Y) rfl ∘
        map (N := N) (x := hf.toHomeomorph x)
          (ContinuousMap.inclusion (Set.subset_univ (Set.range f))) rfl ∘
        homeomorphEquiv hf.toHomeomorph x := by
  funext p
  simp only [Function.comp_apply, homeomorphEquivOfEq_apply, homeomorphEquiv_apply,
    map_comp_apply]
  exact map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ _

end HomotopyGroup
