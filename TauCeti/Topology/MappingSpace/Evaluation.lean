/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Basic
public import TauCeti.Topology.MappingSpace.Based
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation of mapping spaces

Evaluation at a point is a continuous map from the compact-open mapping space. The continuous
family of constant maps is a section of evaluation, and the fibre over a point is the based
mapping space. This gives the split sequence

$`\operatorname{Map}_*(B, X) \to \operatorname{Map}(B, X) \to X`

used for mapping spaces out of spheres. No compactness or separation hypothesis is needed on
either space. That the constant maps embed $`X` in $`\operatorname{Map}(B, X)` for nonempty $`B` is
{name (scope := "TauCeti.Topology.CompactOpen")}`ContinuousMap.isEmbedding_const`.

## Main declarations

* {forward}`TauCeti.mappingSpaceEval`: evaluation $`\operatorname{Map}(B, X) \to X` at a chosen
  point of $`B`.
* {forward}`TauCeti.mappingSpaceEval_comp_const'`: constant maps form a continuous section.
* {forward}`TauCeti.isQuotientMap_mappingSpaceEval`: evaluation is a quotient map.
* {forward}`Path.evalHomotopy`: for maps with jointly continuous evaluation, evaluations at the two
  ends of a path are homotopic.
* {forward}`TauCeti.mappingSpaceEval_comp_subtypeVal`: evaluation is constant on the based mapping
  space, the fibre over $`x`; its universal lift is {name}`TauCeti.BasedMap.lift`.
* {forward}`TauCeti.basedMapHomeomorphPreimage`: the based mapping space is homeomorphic to the
  fibre of evaluation over $`x`, as a subspace of the mapping space.

## References

* G. W. Whitehead, _Elements of Homotopy Theory_, Chapter I.
-/

public section

open Topology

namespace TauCeti

universe u v w

variable {B : Type u} {X : Type v} [TopologicalSpace B] [TopologicalSpace X]

/-- Evaluation at {lean}`b` as a continuous map from the compact-open mapping space. -/
def mappingSpaceEval (b : B) : C(C(B, X), X) :=
  ⟨fun f ↦ f b, continuous_eval_const b⟩

/-- Evaluation at {lean}`b` applies a map to {lean}`b`. -/
@[simp]
theorem mappingSpaceEval_apply (b : B) (f : C(B, X)) :
    mappingSpaceEval b f = f b :=
  (rfl)

/-- Evaluation at any point is a left inverse of the constant maps. -/
theorem leftInverse_mappingSpaceEval_const (b : B) :
    Function.LeftInverse (mappingSpaceEval (X := X) b) (ContinuousMap.const B) := fun _ ↦ by
  simp

/-- The continuous family of constant maps is a section of evaluation at every point. -/
@[simp]
theorem mappingSpaceEval_comp_const' (b : B) :
    (mappingSpaceEval (X := X) b).comp ContinuousMap.const' = ContinuousMap.id X :=
  ContinuousMap.ext (leftInverse_mappingSpaceEval_const b)

/-- The constant maps send $`X \setminus \{x\}` into the complement of the fibre of evaluation over
{lean}`x`: the only constant map with value {lean}`x` at {lean}`b` is the constant map at {lean}`x`.
-/
theorem const'_preimage_mappingSpaceEval_preimage_subset (b : B) (x : X) :
    (ContinuousMap.const' : C(X, C(B, X))) ⁻¹' (mappingSpaceEval b ⁻¹' {x}) ⊆ {x} :=
  fun _ h ↦ by simpa using h

/-- Evaluation at a point is a quotient map. Its continuous section by constant maps detects
openness in the target. -/
theorem isQuotientMap_mappingSpaceEval (b : B) :
    IsQuotientMap (mappingSpaceEval (X := X) b) :=
  .of_inverse ContinuousMap.continuous_const' (mappingSpaceEval b).continuous
    (leftInverse_mappingSpaceEval_const b)

/-- Evaluation at {lean}`b` is constant with value {lean}`x` on the based mapping space, the
subspace of maps sending {lean}`b` to {lean}`x`. -/
@[simp]
theorem mappingSpaceEval_comp_subtypeVal (b : B) (x : X) :
    (mappingSpaceEval b).comp (ContinuousMap.subtypeVal {f : C(B, X) | f b = x}) =
      ContinuousMap.const _ x := by
  ext f
  simp only [ContinuousMap.comp_apply, mappingSpaceEval_apply, ContinuousMap.subtypeVal_apply,
    ContinuousMap.const_apply]
  exact f.property

/-- The based mapping space $`\operatorname{Map}_*(B, X)` is the fibre of evaluation at {lean}`b`
over {lean}`x`: the two subspaces of $`C(B, X)` have the same points. -/
def basedMapHomeomorphPreimage (b : B) (x : X) :
    BasedMap B X b x ≃ₜ (mappingSpaceEval b ⁻¹' {x} : Set C(B, X)) where
  toFun f := ⟨f.val, f.property⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The homeomorphism {name}`TauCeti.basedMapHomeomorphPreimage` keeps the underlying map. -/
@[simp]
theorem coe_basedMapHomeomorphPreimage_apply (b : B) (x : X) (f : BasedMap B X b x) :
    (basedMapHomeomorphPreimage b x f : C(B, X)) = f.val :=
  (rfl)

/-- The inverse of {name}`TauCeti.basedMapHomeomorphPreimage` keeps the underlying map. -/
@[simp]
theorem coe_basedMapHomeomorphPreimage_symm_apply (b : B) (x : X)
    (f : (mappingSpaceEval b ⁻¹' {x} : Set C(B, X))) :
    ((basedMapHomeomorphPreimage b x).symm f).val = f :=
  (rfl)

end TauCeti

namespace Path

variable {B : Type*} {X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {F : Type*} [TopologicalSpace F] [FunLike F B X] [ContinuousEval F B X]

/-- *Evaluations at the ends of a path are homotopic*, through evaluation along the path, on any
type {lean}`F` of maps $`B \to X` with jointly continuous evaluation $`F \times B \to X`: any
continuous maps $`e_0 e_1 : F \to X` evaluating at {lean}`b₀` and at {lean}`b₁` are homotopic. For
$`F = C(B, X)` evaluation is jointly continuous when $`(B, X)` is a locally compact pair, for
instance when {lean}`B` is locally compact, and the maps {lean}`e₀`, {lean}`e₁` can be
{name}`TauCeti.mappingSpaceEval`. -/
def evalHomotopy {b₀ b₁ : B} (γ : Path b₀ b₁) {e₀ e₁ : C(F, X)} (h₀ : ∀ f, e₀ f = f b₀)
    (h₁ : ∀ f, e₁ f = f b₁) : e₀.Homotopy e₁ where
  toFun q := q.2 (γ q.1)
  continuous_toFun := by fun_prop
  map_zero_left f := by simp [h₀]
  map_one_left f := by simp [h₁]

/-- At time {lean}`t`, the homotopy {lean}`γ.evalHomotopy h₀ h₁` evaluates at {lean}`γ t`. -/
@[simp]
theorem evalHomotopy_apply {b₀ b₁ : B} (γ : Path b₀ b₁) {e₀ e₁ : C(F, X)}
    (h₀ : ∀ f, e₀ f = f b₀) (h₁ : ∀ f, e₁ f = f b₁) (t : unitInterval) (f : F) :
    γ.evalHomotopy h₀ h₁ (t, f) = f (γ t) :=
  (rfl)

end Path
