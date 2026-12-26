/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting the self-homeomorphism group along a homeomorphism

A homeomorphism $`e : M \simeq_{t} N` conjugates self-homeomorphisms of $`M` into
self-homeomorphisms of $`N` by $`\varphi \mapsto e \circ \varphi \circ e^{-1}`. Because this
preserves composition, it is a group isomorphism $`(M \simeq_{t} M) \simeq_{*} (N \simeq_{t} N)`
between the self-homeomorphism groups. This file records that isomorphism,
{forward}`Homeomorph.homeoCongr`, its pointwise action, and its functoriality: it is the identity on
{name}`Homeomorph.refl` and respects {name}`Homeomorph.trans` and {name}`Homeomorph.symm`. Being a
{name}`MulEquiv`, it sends inverses to inverses by the generic {name}`map_inv`.

This is the topological analogue of {name}`Equiv.permCongr` ({module}`Mathlib.Logic.Equiv.Defs`),
the conjugation isomorphism of permutation groups, and is the target of the forgetful naturality of
the diffeomorphism-level
{name (scope := "TauCeti.Geometry.Diffeomorphism.Congr")}`Diffeomorph.diffCongr` in
{module -checked}`TauCeti.Geometry.Diffeomorphism.Congr`.

The unit, products, inverses and conjugates of self-homeomorphisms are also expressed through
composition of the underlying continuous maps, extending Mathlib's
{name}`Homeomorph.toContinuousMap_trans` to the
group structure.

## Main definitions

* {forward}`Homeomorph.homeoCongr` $`e`: the group isomorphism
  $`(M \simeq_{t} M) \simeq_{*} (N \simeq_{t} N)` conjugating self-homeomorphisms by a homeomorphism
  $`e : M \simeq_{t} N`.

## Main results

* {forward}`Homeomorph.homeoCongr_apply_apply`: the pointwise action
  $`\operatorname{homeoCongr}(e)(\varphi)(x) = e(\varphi(e^{-1}(x)))`.
* {forward}`Homeomorph.homeoCongr_refl`, {forward}`Homeomorph.homeoCongr_trans`, and
  {forward}`Homeomorph.homeoCongr_symm`: the functoriality of
  {forward (full := Homeomorph.homeoCongr)}`homeoCongr` on the groupoid of homeomorphisms.
* {forward}`Homeomorph.ofClass_one`, {forward}`Homeomorph.ofClass_mul`,
  {forward}`Homeomorph.ofClass_inv`, and {forward}`Homeomorph.ofClass_homeoCongr`: the continuous
  maps underlying $`1`, $`f \cdot g`, $`f^{-1}` and $`\operatorname{homeoCongr}(e)(f)`.
-/

public section

variable {M : Type*} [TopologicalSpace M]
  {N : Type*} [TopologicalSpace N]
  {P : Type*} [TopologicalSpace P]

namespace Homeomorph

/-- Conjugation by a homeomorphism {lean}`e : M ≃ₜ N` as a group isomorphism between the
self-homeomorphism groups: $`\operatorname{homeoCongr}(e)(\varphi) = e \circ \varphi \circ e^{-1}`.
This is the homeomorphism analogue of
{name (scope := "Mathlib.Algebra.Group.End")}`Equiv.permCongrHom` and the target of the forgetful
naturality of {name (scope := "TauCeti.Geometry.Diffeomorphism.Congr")}`Diffeomorph.diffCongr`. -/
def homeoCongr (e : M ≃ₜ N) : (M ≃ₜ M) ≃* (N ≃ₜ N) where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp

/-- The conjugating isomorphism acts pointwise by {lean}`homeoCongr e φ x = e (φ (e.symm x))`. -/
@[simp, grind =]
theorem homeoCongr_apply_apply (e : M ≃ₜ N) (φ : M ≃ₜ M) (x : N) :
    homeoCongr e φ x = e (φ (e.symm x)) := (rfl)

/-- Conjugating by the identity homeomorphism is the identity isomorphism. -/
@[simp]
theorem homeoCongr_refl : homeoCongr (Homeomorph.refl M) = MulEquiv.refl (M ≃ₜ M) := by
  ext
  simp

/-- Conjugation is functorial: conjugating by a composite homeomorphism is the composite of the
conjugating isomorphisms. -/
@[simp]
theorem homeoCongr_trans (e : M ≃ₜ N) (e' : N ≃ₜ P) :
    homeoCongr (e.trans e') = (homeoCongr e).trans (homeoCongr e') := by
  ext
  simp

/-- The isomorphism conjugating by {lean}`e.symm` is the inverse of the one conjugating by
{lean}`e`. -/
@[simp, grind =]
theorem homeoCongr_symm (e : M ≃ₜ N) : (homeoCongr e).symm = homeoCongr e.symm := by
  ext
  rfl

/-- The continuous map underlying the unit self-homeomorphism is the identity. -/
@[simp]
theorem ofClass_one : (1 : M ≃ₜ M).toContinuousMap = ContinuousMap.id M :=
  (rfl)

/-- The continuous map underlying a product of self-homeomorphisms is the composite. -/
@[simp]
theorem ofClass_mul (f g : M ≃ₜ M) :
    (f * g : M ≃ₜ M).toContinuousMap = f.toContinuousMap.comp g.toContinuousMap :=
  (rfl)

/-- The continuous map underlying the inverse of a self-homeomorphism is its inverse map. -/
@[simp]
theorem ofClass_inv (f : M ≃ₜ M) : (f⁻¹ : M ≃ₜ M).toContinuousMap = f.symm.toContinuousMap :=
  (rfl)

/-- The continuous map underlying a conjugate is $`e \circ \varphi \circ e^{-1}`. -/
@[simp]
theorem ofClass_homeoCongr (e : M ≃ₜ N) (φ : M ≃ₜ M) :
    (homeoCongr e φ).toContinuousMap =
      e.toContinuousMap.comp (φ.toContinuousMap.comp e.symm.toContinuousMap) :=
  (rfl)

end Homeomorph
