/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Tests of pullbacks along the identity and along composites

The fibres of the pullback $`\operatorname{id}\cdot V` of a vector bundle $`V \to Y` along the
identity are those of $`V`, and for smooth maps $`f : X \to Y` and $`g : Y \to Z` the fibres of the
iterated pullback $`f\cdot(g\cdot V')` are those of the pullback $`(g \circ f)\cdot V'` along the
composite. These identifications are smooth maps of total spaces, the diffeomorphisms
{name}`Bundle.Pullback.idDiffeomorph` and {name}`Bundle.Pullback.compDiffeomorph`, so they identify
the tests, the compactly supported smooth sections, as continuous linear equivalences of the test
spaces which keep supports: each direction is the action {name}`TauCeti.BundleTest.mapCLM` of
identity fibre maps between fibres which are equal by definition.

## Main declarations

* {forward}`TauCeti.BundleTest.Pullback.idTestCLE`: the tests of $`V` as tests of
  $`\operatorname{id}\cdot V`.
* {forward}`TauCeti.BundleTest.Pullback.compTestCLE`: the tests of $`(g \circ f)\cdot V'` as tests
  of $`f\cdot(g\cdot V')`.
* {forward}`TauCeti.BundleTest.Pullback.support_idTestCLE`,
  {forward}`TauCeti.BundleTest.Pullback.support_compTestCLE`: both identifications keep supports.
-/

public noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.BundleTest.Pullback

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable [LocallyCompactSpace E] [IsManifold I ∞ X] [LocallyCompactSpace E'] [IsManifold J ∞ Y]
  [ContMDiffVectorBundle ∞ F V J]

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [LocallyCompactSpace E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold K ∞ Z]
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)] [∀ z, TopologicalSpace (V' z)]
  [TopologicalSpace (TotalSpace F V')] [FiberBundle F V'] [VectorBundle ℝ F V']
  [ContMDiffVectorBundle ∞ F V' K]

/-- The *tests of {lean}`V` as tests of its pullback $`\operatorname{id}\cdot V` along the
identity*: the fibre $`(\operatorname{id}\cdot V)(y)` is $`V(y)`, and a test $`s` of {lean}`V` is
the test $`y \mapsto s y` of $`\operatorname{id}\cdot V`. Both directions are the action
{name}`TauCeti.BundleTest.mapCLM` of the identity fibre maps, smooth by
{name}`Bundle.Pullback.idDiffeomorph`. -/
def idTestCLE :
    BundleTest J F V ≃L[ℝ]
      BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) :=
  .ofContinuousLinearMap
    (mapCLM (W := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
      (fun _ ↦ LinearMap.id)
      ((Bundle.Pullback.idDiffeomorph (m := ∞) (n := ∞) (I := J) (F := F) V).symm.contMDiff.congr
        fun p ↦ (Bundle.Pullback.idDiffeomorph_symm_apply (m := ∞) (n := ∞) (E := V) p).symm))
    (mapCLM (V := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) (W := V)
      (fun _ ↦ LinearMap.id)
      ((Bundle.Pullback.idDiffeomorph (m := ∞) (n := ∞) (I := J) (F := F) V).contMDiff.congr
        fun p ↦ (Bundle.Pullback.idDiffeomorph_apply (m := ∞) (n := ∞) (E := V) p).symm))
    -- Both composites send a test to the test with the same values, by `mapCLM_apply` twice.
    (ContinuousLinearMap.ext fun s ↦ ext fun y ↦
      (mapCLM_apply _ _ _ y).trans (mapCLM_apply _ _ s y))
    (ContinuousLinearMap.ext fun s ↦ ext fun y ↦
      (mapCLM_apply _ _ _ y).trans (mapCLM_apply _ _ s y))

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass id *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
/-- The test {lean}`idTestCLE s` of $`\operatorname{id}\cdot V` has the values of the test {lean}`s`
of {lean}`V`. -/
theorem idTestCLE_apply (s : BundleTest J F V) (y : Y) : idTestCLE s y = s y := by
  rw [idTestCLE, ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  -- `LinearMap.id (s y)` is `s y` by definition.
  exact mapCLM_apply _ _ s y

-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLE_apply`.
/-- The test {lean}`idTestCLE.symm s` of {lean}`V` has the values of the test {lean}`s` of
$`\operatorname{id}\cdot V`. -/
theorem idTestCLE_symm_apply
    (s : BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V))
    (y : Y) : idTestCLE.symm s y = s y := by
  rw [idTestCLE, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  -- `LinearMap.id (s y)` is `s y` by definition.
  exact mapCLM_apply _ _ s y

-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLE_apply`.
/-- The identification {name}`idTestCLE` keeps supports: {lean}`idTestCLE s` vanishes exactly where
{lean}`s` does. -/
theorem support_idTestCLE (s : BundleTest J F V) : {y | idTestCLE s y ≠ 0} = {y | s y ≠ 0} := by
  rw [idTestCLE, ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  exact support_mapCLM _ _ (fun _ ↦ Function.injective_id) s

/-- The *tests of $`(g \circ f)\cdot V'` as tests of the iterated pullback $`f\cdot(g\cdot V')`*,
for smooth maps $`f : X \to Y` and $`g : Y \to Z`: both fibres over $`x` are $`V'(g(f(x)))`, and a
test $`s` of $`(g \circ f)\cdot V'` is the test $`x \mapsto s x` of $`f\cdot(g\cdot V')`. Both
directions are the action {name}`TauCeti.BundleTest.mapCLM` of the identity fibre maps, smooth by
{name}`Bundle.Pullback.compDiffeomorph`. -/
def compTestCLE (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') ≃L[ℝ]
      BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) :=
  .ofContinuousLinearMap
    (mapCLM (V := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
      (W := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
      (fun _ ↦ LinearMap.id)
      (by
        -- `compDiffeomorph` is stated for the pullbacks along the coercions of `g`, `f` and
        -- `g ∘ f`, equal by definition to those along `ContinuousMap.ofClass`; `exact` checks this
        -- against the expected type.
        exact (Bundle.Pullback.compDiffeomorph (n := ∞) (F := F) V' g f).contMDiff.congr
          fun p ↦ (Bundle.Pullback.compDiffeomorph_apply (n := ∞) g f p).symm))
    (mapCLM (V := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
      (W := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
      (fun _ ↦ LinearMap.id)
      (by
        -- As above, for the inverse diffeomorphism.
        exact (Bundle.Pullback.compDiffeomorph (n := ∞) (F := F) V' g f).symm.contMDiff.congr
          fun p ↦ (Bundle.Pullback.compDiffeomorph_symm_apply (n := ∞) g f p).symm))
    -- Both composites send a test to the test with the same values, by `mapCLM_apply` twice.
    (ContinuousLinearMap.ext fun s ↦ ext fun x ↦
      (mapCLM_apply _ _ _ x).trans (mapCLM_apply _ _ s x))
    (ContinuousLinearMap.ext fun s ↦ ext fun x ↦
      (mapCLM_apply _ _ _ x).trans (mapCLM_apply _ _ s x))

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLE_apply`.
/-- The test {lean}`compTestCLE g f s` of $`f\cdot(g\cdot V')` has the values of the test {lean}`s`
of $`(g \circ f)\cdot V'`. -/
theorem compTestCLE_apply (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')) (x : X) :
    compTestCLE g f s x = s x := by
  rw [compTestCLE, ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  -- `LinearMap.id (s x)` is `s x` by definition.
  exact mapCLM_apply _ _ s x

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLE_apply`.
/-- The test {lean}`(compTestCLE g f).symm s` of $`(g \circ f)\cdot V'` has the values of the test
{lean}`s` of $`f\cdot(g\cdot V')`. -/
theorem compTestCLE_symm_apply (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')))
    (x : X) : (compTestCLE g f).symm s x = s x := by
  rw [compTestCLE, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  -- `LinearMap.id (s x)` is `s x` by definition.
  exact mapCLM_apply _ _ s x

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLE_apply`.
/-- The identification {name}`TauCeti.BundleTest.Pullback.compTestCLE` of $`g` and $`f` keeps
supports: {lean}`compTestCLE g f s` vanishes exactly where {lean}`s` does. -/
theorem support_compTestCLE (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')) :
    {x | compTestCLE g f s x ≠ 0} = {x | s x ≠ 0} := by
  rw [compTestCLE, ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  exact support_mapCLM _ _ (fun _ ↦ Function.injective_id) s

end TauCeti.BundleTest.Pullback
