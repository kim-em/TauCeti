/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import scripts.DocRoles

set_option doc.verso true

/-!
# Domain restriction of positive continuous linear maps

This file supplements {module}`Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive` with
domain restriction to additive $`R`-subobjects $`s` ({name}`Submodule`,
{name (scope := "Mathlib.Algebra.Star.Subalgebra")}`StarSubalgebra`,
{name (scope := "Mathlib.Algebra.Star.NonUnitalSubalgebra")}`NonUnitalStarSubalgebra`).

## Main definitions and results

* {forward}`PositiveContinuousLinearMap.domRestrict`: restrict the domain of a positive
  continuous linear map $`f : E_1 \to E_2` to an additive $`R`-subobject $`s`
  ({forward}`PositiveContinuousLinearMap.domRestrict_apply`).
* {forward}`PositiveContinuousLinearMap.comp_ofClass_eq_domRestrict`: composing $`f` with a bundled
  inclusion $`i : s \to E_1` ($`i(x) = x`) agrees with
  {forward}`PositiveContinuousLinearMap.domRestrict` applied to $`f` and $`s`.
-/

public section

namespace PositiveContinuousLinearMap

variable {R E₁ E₂ M : Type*} [Semiring R]
  [AddCommMonoid E₁] [PartialOrder E₁] [Module R E₁] [TopologicalSpace E₁]
  [AddCommMonoid E₂] [PartialOrder E₂] [Module R E₂] [TopologicalSpace E₂]
  [SetLike M E₁] [AddSubmonoidClass M E₁] [SMulMemClass M R E₁]

/-- Restrict the domain of a positive continuous linear map {lean}`f : E₁ →P[R] E₂` to an additive
{lean}`R`-subobject {lean}`s` (for instance a {name}`Submodule`,
{name (scope := "Mathlib.Algebra.Star.Subalgebra")}`StarSubalgebra`, or
{name (scope := "Mathlib.Algebra.Star.NonUnitalSubalgebra")}`NonUnitalStarSubalgebra`). -/
def domRestrict (f : E₁ →P[R] E₂) (s : M) : s →P[R] E₂ where
  toFun x := f x
  map_add' x y := map_add f (x : E₁) (y : E₁)
  map_smul' c x := by
    simp only [RingHom.id_apply, SetLike.val_smul, map_smul]
  cont := (map_continuous f).comp continuous_subtypeVal
  monotone' _ _ h := f.mono h

/-- {lean}`f.domRestrict s` evaluates on $`x : s` as {lean}`f x`. -/
@[simp]
theorem domRestrict_apply (f : E₁ →P[R] E₂) (s : M) (x : s) : f.domRestrict s x = f x :=
  (rfl)

/-- Composing {lean}`f` with a positive continuous linear inclusion $`i : s \to E_1` ($`i(x) = x`)
produces {lean}`f.domRestrict s`. -/
theorem comp_ofClass_eq_domRestrict {s : M} {F : Type*} [FunLike F s E₁]
    [ContinuousLinearMapClass F R s E₁] [OrderHomClass F s E₁] (f : E₁ →P[R] E₂) (i : F)
    (hi : ∀ x : s, i x = x) : f.comp (.ofClass i) = f.domRestrict s := by
  ext x
  simp [hi]

end PositiveContinuousLinearMap
