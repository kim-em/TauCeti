/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.LocalAtTarget
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting maps over a base to preimages

For continuous maps $`p : E \to B` and $`q : E' \to B`, a map $`f : E \to E'` over $`B`
($`q \circ f = p`) carries the preimage $`p^{-1}(S)` of a subset $`S` of $`B` into $`q^{-1}(S)`.
This file records the restriction {forward}`TauCeti.restrictPreimageMap` of $`f`, a continuous
map $`p^{-1}(S) \to q^{-1}(S)`, and its functoriality, and the restriction
{forward}`TauCeti.restrictPreimageHomotopy` of a homotopy through maps over $`B`. Restricting a
closed embedding over $`B` to the parts over $`S` gives a closed embedding
({forward}`Topology.IsClosedEmbedding.restrictPreimageMap`).
-/

public section

universe u u' u'' v

namespace TauCeti

variable {E : Type u} {E' : Type u'} {E'' : Type u''} {B : Type v} [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace E''] [TopologicalSpace B]

/-- A map {lean}`f` over {lean}`B` restricts to a map between the preimages of a subset {lean}`S` of
{lean}`B`. -/
def restrictPreimageMap {p : C(E, B)} {q : C(E', B)} (S : Set B) {f : C(E, E')}
    (hf : q.comp f = p) : C(p ⁻¹' S, q ⁻¹' S) :=
  ⟨fun e : p ⁻¹' S ↦ ⟨f e.val, by
    rw [Set.mem_preimage, ← ContinuousMap.comp_apply, hf]
    exact e.property⟩, by fun_prop⟩

@[simp]
theorem coe_restrictPreimageMap {p : C(E, B)} {q : C(E', B)} (S : Set B) {f : C(E, E')}
    (hf : q.comp f = p) (e : p ⁻¹' S) : (restrictPreimageMap S hf e : E') = f e :=
  (rfl)

@[simp]
theorem restrictPreimageMap_comp {p : C(E, B)} {q : C(E', B)} {r : C(E'', B)} (S : Set B)
    {f : C(E, E')} {g : C(E', E'')} (hf : q.comp f = p) (hg : r.comp g = q) :
    (restrictPreimageMap S hg).comp (restrictPreimageMap S hf) =
      restrictPreimageMap (f := g.comp f) S (by rw [← ContinuousMap.comp_assoc, hg, hf]) :=
  (rfl)

@[simp]
theorem restrictPreimageMap_id {p : C(E, B)} (S : Set B) :
    restrictPreimageMap (f := .id E) S (ContinuousMap.comp_id p) = .id _ :=
  (rfl)

/-- A homotopy between maps {lean}`f` and {lean}`g` over {lean}`B`, through maps over {lean}`B`,
restricts to a homotopy between the restrictions of {lean}`f` and {lean}`g` to the preimages of a
subset {lean}`S` of {lean}`B`. -/
def restrictPreimageHomotopy {p : C(E, B)} {q : C(E', B)} (S : Set B) {f g : C(E, E')}
    (H : f.Homotopy g) (hH : ∀ t e, q (H (t, e)) = p e) (hf : q.comp f = p)
    (hg : q.comp g = p) : (restrictPreimageMap S hf).Homotopy (restrictPreimageMap S hg) where
  toFun x := ⟨H (x.1, x.2.val), by
    rw [Set.mem_preimage, hH]
    exact x.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left e := Subtype.ext ((H.apply_zero e).trans (coe_restrictPreimageMap S hf e).symm)
  map_one_left e := Subtype.ext ((H.apply_one e).trans (coe_restrictPreimageMap S hg e).symm)

@[simp]
theorem coe_restrictPreimageHomotopy_apply {p : C(E, B)} {q : C(E', B)} (S : Set B)
    {f g : C(E, E')} (H : f.Homotopy g) (hH : ∀ t e, q (H (t, e)) = p e) (hf : q.comp f = p)
    (hg : q.comp g = p) (x : unitInterval × p ⁻¹' S) :
    (restrictPreimageHomotopy S H hH hf hg x : E') = H (x.1, x.2.val) :=
  (rfl)

end TauCeti

/-- The restriction of a closed embedding {lean}`f` over {lean}`B` to the preimages of a subset
{lean}`S` of {lean}`B` ({name}`TauCeti.restrictPreimageMap`) is a closed embedding. -/
theorem Topology.IsClosedEmbedding.restrictPreimageMap {E : Type u} {E' : Type u'} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B] {f : C(E, E')}
    (hf : IsClosedEmbedding f) {p : C(E, B)} {q : C(E', B)} (S : Set B) (hqf : q.comp f = p) :
    IsClosedEmbedding (TauCeti.restrictPreimageMap S hqf) := by
  -- With `p = q ∘ f`, the restriction is Mathlib's `(q⁻¹(S)).restrictPreimage f`, since
  -- `(q ∘ f)⁻¹(S)` is `f⁻¹(q⁻¹(S))` by definition.
  subst hqf
  exact Set.restrictPreimage_isClosedEmbedding (q ⁻¹' S) hf
