/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# Images of paths

Mathlib's {name}`Path.map'` transports a path along a map that is only continuous on the range of
the path, and records the coercion of the image path only for its continuous special case
{name}`Path.map` ({name}`Path.map_coe`). This file supplies the corresponding statement for
{name}`Path.map'`, and the extension of an image path to the real line ({forward}`Path.extend_map`).

It also records that a map carries the concatenation of two composable paths onto the concatenation
of two composable paths exactly when it carries each path onto the corresponding one
({forward}`Path.comp_trans_eq_trans_iff`); unlike {name}`Path.map_trans`, the map need not be
continuous. Likewise it carries a reversed path onto a reversed path exactly when it carries the
path onto the other one ({forward}`Path.comp_symm_eq_symm_iff`). Continuous multiplicative maps
preserve pointwise path products, with endpoint transports, both for arbitrary paths and for loops
at $`1`.

Finally, concatenation, reversal and constant paths commute with taking pointwise images under any
map $`f`, between paths whose end points need not be the images of each other's
({forward}`Path.trans_apply_of_apply`, {forward}`Path.symm_apply_of_apply`,
{forward}`Path.refl_apply_of_apply`). Unlike {name}`Path.map_trans` and {name}`Path.map_symm`, these
compare paths pointwise rather than as mapped paths.

## Main declarations

* {forward}`Path.map'_coe` -- the image path {name}`Path.map'` applied to γ and h is the composite
  $`f \circ \gamma`.
* {forward}`Path.comp_trans_eq_trans_iff` --
  $`f \circ \operatorname{trans}(\Gamma, \Gamma') = \operatorname{trans}(\gamma, \gamma')` if and
  only if $`f \circ \Gamma = \gamma` and $`f \circ \Gamma' = \gamma'`.
* {forward}`Path.comp_symm_eq_symm_iff` --
  $`f \circ \operatorname{symm}(\Gamma) = \operatorname{symm}(\gamma)` if and only if
  $`f \circ \Gamma = \gamma`.
* {forward}`Path.map_mul` -- mapping a pointwise product gives the pointwise product of the image
  paths.
* {forward}`Path.cast_map_cast_mul` -- the based-loop form for a map preserving the unit.
* {forward}`Path.trans_apply_of_apply`, {forward}`Path.symm_apply_of_apply`,
  {forward}`Path.refl_apply_of_apply` -- concatenation, reversal and constant paths of pointwise
  images are pointwise images.
-/

public section

namespace Path

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

/-- The image of a path along a map continuous on its range is the composite path. -/
@[simp, grind =]
theorem map'_coe (γ : Path x y) {f : X → Y} (h : ContinuousOn f (Set.range γ)) :
    ⇑(γ.map' h) = f ∘ γ :=
  rfl

/-- Extending the image of a path along a continuous map {lean}`f` to the real line is the composite
of {lean}`f` with the extension of the path. -/
@[simp]
theorem extend_map (γ : Path x y) {f : X → Y} (h : Continuous f) (t : ℝ) :
    (γ.map h).extend t = f (γ.extend t) :=
  (rfl)

/-- A map {lean}`f` carries the concatenation {lean}`Γ.trans Γ'` onto {lean}`γ.trans γ'` if and only
if it carries {lean}`Γ` onto {lean}`γ` and {lean}`Γ'` onto {lean}`γ'`. -/
theorem comp_trans_eq_trans_iff {z : X} {a b c : Y} {f : X → Y} {Γ : Path x y} {Γ' : Path y z}
    {γ : Path a b} {γ' : Path b c} :
    f ∘ Γ.trans Γ' = γ.trans γ' ↔ f ∘ Γ = γ ∧ f ∘ Γ' = γ' := by
  refine ⟨fun h ↦ ?_, fun ⟨h, h'⟩ ↦ ?_⟩
  · -- `Path.extend` is the composite with `Set.projIcc`, so `h` evaluates along it.
    have he (s : ℝ) : f ((Γ.trans Γ').extend s) = (γ.trans γ').extend s :=
      congrFun h (Set.projIcc 0 1 zero_le_one s)
    refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩
    · have ht : (t : ℝ) / 2 ≤ 1 / 2 := by linarith [unitInterval.le_one t]
      have hs : 2 * ((t : ℝ) / 2) = t := by ring
      simpa only [Function.comp_apply, extend_trans_of_le_half _ _ ht, hs, extend_extends'] using
        he (t / 2)
    · have ht : 1 / 2 ≤ ((t : ℝ) + 1) / 2 := by linarith [unitInterval.nonneg t]
      have hs : 2 * (((t : ℝ) + 1) / 2) - 1 = t := by ring
      simpa only [Function.comp_apply, extend_trans_of_half_le _ _ ht, hs, extend_extends'] using
        he ((t + 1) / 2)
  · funext t
    simp only [Function.comp_apply, trans_apply, apply_dite f, ← h, ← h']

/-- A map {lean}`f` carries the reverse {lean}`Γ.symm` onto {lean}`γ.symm` if and only if it carries
{lean}`Γ` onto {lean}`γ`. -/
theorem comp_symm_eq_symm_iff {a b : Y} {f : X → Y} {Γ : Path x y} {γ : Path a b} :
    f ∘ Γ.symm = γ.symm ↔ f ∘ Γ = γ :=
  ⟨fun h ↦ funext fun t ↦ by simpa using congrFun h (unitInterval.symm t),
    fun h ↦ funext fun t ↦ congrFun h (unitInterval.symm t)⟩

/-- A continuous multiplicative map preserves pointwise path products, after transporting the
endpoints along the multiplicativity equalities. -/
@[to_additive /-- A continuous additive map preserves pointwise path sums, after transporting the
endpoints along the additivity equalities. -/]
protected theorem map_mul [Mul X] [ContinuousMul X] [Mul Y] [ContinuousMul Y]
    {a₁ b₁ a₂ b₂ : X} (γ : Path a₁ b₁) (δ : Path a₂ b₂) {f : X → Y}
    (hf : Continuous f) (hmul : ∀ a b, f (a * b) = f a * f b) :
    (γ.mul δ).map hf = ((γ.map hf).mul (δ.map hf)).cast (hmul a₁ a₂) (hmul b₁ b₂) := by
  ext t
  simp [hmul]

/-- A unit-preserving continuous multiplicative map preserves pointwise products of loops based
at the unit, including the transports back to the unit. -/
@[to_additive /-- A zero-preserving continuous additive map preserves pointwise sums of loops
based at zero, including the transports back to zero. -/]
theorem cast_map_cast_mul [MulOneClass X] [ContinuousMul X] [MulOneClass Y] [ContinuousMul Y]
    (γ δ : Path (1 : X) 1) {f : X → Y} (hf : Continuous f) (h₁ : f 1 = 1)
    (hmul : ∀ a b, f (a * b) = f a * f b) :
    (((γ.mul δ).cast (mul_one 1).symm (mul_one 1).symm).map hf).cast h₁.symm h₁.symm =
      (((γ.map hf).cast h₁.symm h₁.symm).mul ((δ.map hf).cast h₁.symm h₁.symm)).cast
        (mul_one 1).symm (mul_one 1).symm := by
  ext t
  simp [hmul]

section Apply

variable {Z : Type*} [TopologicalSpace Z] (f : Z → X)

/-- If two paths are pointwise the images under {lean}`f` of two paths, their concatenation is
pointwise the image of the concatenation. -/
theorem trans_apply_of_apply {a b c : X} {a' b' c' : Z} {γ : Path a b} {γ' : Path b c}
    {δ : Path a' b'} {δ' : Path b' c'} (h : ∀ t, γ t = f (δ t)) (h' : ∀ t, γ' t = f (δ' t))
    (t : unitInterval) : (γ.trans γ') t = f ((δ.trans δ') t) := by
  rw [trans_apply, trans_apply]
  split_ifs
  exacts [h _, h' _]

/-- If a path is pointwise the image under {lean}`f` of a path, its reverse is pointwise the image
of the reverse. -/
theorem symm_apply_of_apply {a b : X} {a' b' : Z} {γ : Path a b} {δ : Path a' b'}
    (h : ∀ t, γ t = f (δ t)) (t : unitInterval) : γ.symm t = f (δ.symm t) := by
  rw [symm_apply, symm_apply]
  exact h _

/-- A constant path at the image under {lean}`f` of a point is pointwise the image of the constant
path at that point. -/
theorem refl_apply_of_apply {a : X} {a' : Z} (h : a = f a') (t : unitInterval) :
    refl a t = f (refl a' t) := by
  rw [refl_apply, refl_apply]
  exact h

end Apply

end Path

end
