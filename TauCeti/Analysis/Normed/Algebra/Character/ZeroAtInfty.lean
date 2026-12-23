/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Normed.Algebra.Character.Unitization

import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import TauCeti.Analysis.Normed.Algebra.Character.Pullback
import TauCeti.Topology.ContinuousMap.Ideals
import scripts.DocRoles

set_option doc.verso true

/-!
# Character space of $`C_0(Y, \mathbb{k})`

For a compact Hausdorff space $`X` and {forward_lean}`RCLike 𝕜`, Mathlib's
{name}`WeakDual.CharacterSpace.homeoEval` identifies $`X` with
$`\operatorname{characterSpace}(\Bbbk, C(X, \Bbbk))` by point evaluation.

This file extends point-evaluation duality to weakly locally compact Hausdorff spaces $`Y` by
combining {name}`WeakDual.CharacterSpace.homeoEval` on {forward_lean}`OnePoint Y`, Mathlib's
unitization equivalence {name}`ZeroAtInftyContinuousMap.unitizationAlgEquiv`, the
$`\Bbbk`-algebra isomorphism
$`\operatorname{Unitization}(\Bbbk, C_0(Y, \Bbbk)) \simeq_{\mathrm{a}[\Bbbk]}
C(\operatorname{OnePoint} Y, \Bbbk)`, and
the unitization character-space homeomorphisms from
{module}`TauCeti.Analysis.Normed.Algebra.Character.Unitization`:

* {forward}`WeakDual.CharacterSpace.unitizationZeroAtInftyHomeoEval`: point evaluation identifies
  {forward_lean}`OnePoint Y` with
  $`\operatorname{characterSpace}(\Bbbk, \operatorname{Unitization}(\Bbbk, C_0(Y, \Bbbk)))`, sending
  $`\infty` to {name}`Unitization.augmentation` at $`𝕜` and $`C_0(Y, \Bbbk)`, and $`(y : Y)` to
  $`u \mapsto \operatorname{fst}(u) + \operatorname{snd}(u)(y)`;
* {forward}`WeakDual.CharacterSpace.zeroAtInftyHomeoEval`: restricting to finite points gives the
  nonunital evaluation homeomorphism
  $`Y \simeq_{t} \operatorname{characterSpace}(\Bbbk, C_0(Y, \Bbbk))`, $`y \mapsto (f \mapsto f y)`;
* {forward}`WeakDual.CharacterSpace.onePointCongr_zeroAtInftyHomeoEval_trans_onePointHomeomorphUnitization`:
  extending {forward}`WeakDual.CharacterSpace.zeroAtInftyHomeoEval` at $`Y` and $`𝕜` to
  {forward_lean}`OnePoint Y` and composing with
  $`\operatorname{onePointHomeomorphUnitization}(\Bbbk, C_0(Y, \Bbbk))` recovers
  {forward}`WeakDual.CharacterSpace.unitizationZeroAtInftyHomeoEval` at $`Y` and $`𝕜`.

## References

* J. B. Conway, _A Course in Functional Analysis_, §VIII.2.
* G. J. Murphy, _C⋆-Algebras and Operator Theory_, §2.1.
-/

public section

open OnePoint WeakDual
open scoped ZeroAtInfty

namespace WeakDual.CharacterSpace

section ZeroAtInftyEval

variable (Y 𝕜 : Type*) [TopologicalSpace Y] [WeaklyLocallyCompactSpace Y] [T2Space Y] [RCLike 𝕜]

/-- Point evaluation identifies {lean}`OnePoint Y` with the character space of
{lean}`Unitization 𝕜 C₀(Y, 𝕜)`, sending $`\infty` to {lean}`Unitization.augmentation 𝕜 C₀(Y, 𝕜)` and
$`(y : Y)` to $`u \mapsto \operatorname{fst}(u) + \operatorname{snd}(u)(y)`. -/
noncomputable def unitizationZeroAtInftyHomeoEval :
    OnePoint Y ≃ₜ characterSpace 𝕜 (Unitization 𝕜 C₀(Y, 𝕜)) :=
  (homeoEval (OnePoint Y) 𝕜).trans
    (AlgEquiv.characterSpaceHomeomorph (A := Unitization 𝕜 C₀(Y, 𝕜)) (B := C(OnePoint Y, 𝕜))
      (ZeroAtInftyContinuousMap.unitizationAlgEquiv Y 𝕜 𝕜))

/-- {lean}`unitizationZeroAtInftyHomeoEval Y 𝕜` sends $`\infty` to
{lean}`Unitization.augmentation 𝕜 C₀(Y, 𝕜)`. -/
@[simp]
theorem unitizationZeroAtInftyHomeoEval_apply_infty :
    unitizationZeroAtInftyHomeoEval Y 𝕜 ∞ = Unitization.augmentation 𝕜 C₀(Y, 𝕜) := by
  ext u
  simp [unitizationZeroAtInftyHomeoEval]

/-- {lean}`(unitizationZeroAtInftyHomeoEval Y 𝕜).symm` sends
{lean}`Unitization.augmentation 𝕜 C₀(Y, 𝕜)` to $`\infty`.
-/
@[simp]
theorem unitizationZeroAtInftyHomeoEval_symm_apply_augmentation :
    (unitizationZeroAtInftyHomeoEval Y 𝕜).symm (Unitization.augmentation 𝕜 C₀(Y, 𝕜)) = ∞ := by
  rw [Homeomorph.symm_apply_eq]
  exact (unitizationZeroAtInftyHomeoEval_apply_infty Y 𝕜).symm

/-- {lean}`unitizationZeroAtInftyHomeoEval Y 𝕜` evaluates {lean}`u` at a finite point $`y : Y` as
{lean}`u.fst + u.snd y`. -/
@[simp]
theorem unitizationZeroAtInftyHomeoEval_apply_coe (y : Y) (u : Unitization 𝕜 C₀(Y, 𝕜)) :
    unitizationZeroAtInftyHomeoEval Y 𝕜 y u = u.fst + u.snd y := by
  simp [unitizationZeroAtInftyHomeoEval]

/-- Natural homeomorphism between a weakly locally compact Hausdorff space {lean}`Y` and
{lean}`characterSpace 𝕜 C₀(Y, 𝕜)` given by point evaluation $`y \mapsto (f \mapsto f y)`. This is
the nonunital counterpart of {name}`WeakDual.CharacterSpace.homeoEval`. -/
noncomputable def zeroAtInftyHomeoEval :
    Y ≃ₜ characterSpace 𝕜 C₀(Y, 𝕜) :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans <|
    ((unitizationZeroAtInftyHomeoEval Y 𝕜).subtype fun p ↦ by
      rw [← OnePoint.compl_infty, Set.mem_compl_singleton_iff,
        ← unitizationZeroAtInftyHomeoEval_apply_infty Y 𝕜]
      exact (unitizationZeroAtInftyHomeoEval Y 𝕜).injective.ne_iff.symm).trans
      (unitizationComplAugmentationHomeomorph 𝕜 C₀(Y, 𝕜)).symm

/-- {lean}`zeroAtInftyHomeoEval Y 𝕜 y` evaluates $`f : C_0(Y, \mathbb{k})` at {lean}`y`. -/
@[simp]
theorem zeroAtInftyHomeoEval_apply (y : Y) (f : C₀(Y, 𝕜)) :
    zeroAtInftyHomeoEval Y 𝕜 y f = f y := by
  simp [zeroAtInftyHomeoEval]

/-- On finite points $`y : Y`, {lean}`unitizationZeroAtInftyHomeoEval Y 𝕜 y` is the unital extension
of {lean}`zeroAtInftyHomeoEval Y 𝕜 y`. -/
theorem unitizationZeroAtInftyHomeoEval_coe_eq_unitizationExtend (y : Y) :
    unitizationZeroAtInftyHomeoEval Y 𝕜 y =
      (unitizationExtend (zeroAtInftyHomeoEval Y 𝕜 y)).val := by
  ext u
  simp

/-- On a punctured character {lean}`φ` of {lean}`Unitization 𝕜 C₀(Y, 𝕜)`,
{lean}`(unitizationZeroAtInftyHomeoEval Y 𝕜).symm φ.1` equals
{lean}`(zeroAtInftyHomeoEval Y 𝕜).symm (unitizationRestrict φ)`. -/
@[simp]
theorem unitizationZeroAtInftyHomeoEval_symm_apply_coe
    (φ : {φ : characterSpace 𝕜 (Unitization 𝕜 C₀(Y, 𝕜)) //
      φ ≠ Unitization.augmentation 𝕜 C₀(Y, 𝕜)}) :
    (unitizationZeroAtInftyHomeoEval Y 𝕜).symm φ.val =
      ((zeroAtInftyHomeoEval Y 𝕜).symm (unitizationRestrict φ) : OnePoint Y) := by
  rw [Homeomorph.symm_apply_eq, unitizationZeroAtInftyHomeoEval_coe_eq_unitizationExtend,
    Homeomorph.apply_symm_apply, unitizationExtend_unitizationRestrict]

/-- Extending {lean}`zeroAtInftyHomeoEval Y 𝕜` to {lean}`OnePoint Y` and composing with
{lean}`onePointHomeomorphUnitization 𝕜 C₀(Y, 𝕜)` recovers
{lean}`unitizationZeroAtInftyHomeoEval Y 𝕜`. -/
theorem onePointCongr_zeroAtInftyHomeoEval_trans_onePointHomeomorphUnitization :
    (zeroAtInftyHomeoEval Y 𝕜).onePointCongr.trans
        (onePointHomeomorphUnitization 𝕜 C₀(Y, 𝕜)) =
      unitizationZeroAtInftyHomeoEval Y 𝕜 := by
  ext p u
  induction p using OnePoint.rec with
  | infty => simp
  | coe y => simp

end ZeroAtInftyEval

end WeakDual.CharacterSpace
