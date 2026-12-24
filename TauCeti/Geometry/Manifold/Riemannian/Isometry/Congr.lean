/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting the isometry group along a Riemannian isometry

A smooth Riemannian isometry $`e`, a {name}`TauCeti.RiemannianIsometry` from $`M` to $`N` with
models $`I` and $`J` conjugates smooth Riemannian self-isometries of $`M` into smooth Riemannian
self-isometries of $`N` by $`\Phi \mapsto e \circ \Phi \circ e^{-1}`. Because conjugation preserves
composition, it is a group isomorphism
$`\operatorname{Isom}(I, M) \simeq_{*} \operatorname{Isom}(J, N)` between the isometry groups built
in {module}`TauCeti.Geometry.Manifold.Riemannian.Isometry.Group`. When two models of the same
geometry are identified by a Riemannian isometry, such as the upper half-plane and the
two-dimensional upper half-space,
{forward (full := TauCeti.RiemannianIsometry.isomCongr)}`isomCongr` transports any action by
Riemannian isometries of one model to the other.

This file records {forward}`TauCeti.RiemannianIsometry.isomCongr`, its pointwise formula, its
functoriality on the groupoid of Riemannian isometries
({forward (full := TauCeti.RiemannianIsometry.isomCongr_refl)}`isomCongr_refl`,
{forward (full := TauCeti.RiemannianIsometry.isomCongr_trans)}`isomCongr_trans`,
{forward (full := TauCeti.RiemannianIsometry.isomCongr_symm)}`isomCongr_symm`), and its naturality
against the forgetful homomorphism {name (full := TauCeti.RiemannianIsometry.toDiff)}`toDiff` into
the self-diffeomorphism group through {name}`Diffeomorph.diffCongr`.

## Main definitions

* {forward}`TauCeti.RiemannianIsometry.isomCongr` $`e`: the group isomorphism
  $`\operatorname{Isom}(I, M) \simeq_{*} \operatorname{Isom}(J, N)` conjugating by $`e`, a
  {name}`TauCeti.RiemannianIsometry` from $`M` to $`N` with models $`I` and $`J`.

## Main results

* {forward}`TauCeti.RiemannianIsometry.isomCongr_apply_apply`: the pointwise action
  $`\operatorname{isomCongr}(e)(\Phi)(y) = e(\Phi(e^{-1}(y)))`.
* {forward}`TauCeti.RiemannianIsometry.isomCongr_refl`,
  {forward}`TauCeti.RiemannianIsometry.isomCongr_trans`, and
  {forward}`TauCeti.RiemannianIsometry.isomCongr_symm`: functoriality of
  {forward (full := TauCeti.RiemannianIsometry.isomCongr)}`isomCongr`.
* {forward}`TauCeti.RiemannianIsometry.toDiff_comp_isomCongr` and
  {forward}`TauCeti.RiemannianIsometry.toDiffeomorph_isomCongr`: naturality against
  {name (full := TauCeti.RiemannianIsometry.toDiff)}`toDiff` and {name}`Diffeomorph.diffCongr`.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 2.
* {module}`TauCeti.Geometry.Diffeomorphism.Congr` ({name}`Diffeomorph.diffCongr`) and
  {module}`Mathlib.Logic.Equiv.Defs` ({name}`Equiv.permCongr`), whose conjugation pattern this file
  follows.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.RiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)]

/-- Conjugation by a smooth Riemannian isometry {lean}`e : RiemannianIsometry I J M N` as a group
isomorphism between the isometry groups:
$`\operatorname{isomCongr}(e)(\Phi) = e \circ \Phi \circ e^{-1}`. -/
def isomCongr (e : RiemannianIsometry I J M N) : Isom I M ≃* Isom J N where
  toFun Φ := (e.symm.trans Φ).trans e
  invFun Ψ := (e.trans Ψ).trans e.symm
  left_inv Φ := by
    ext x
    simp
  right_inv Ψ := by
    ext y
    simp
  map_mul' Φ Ψ := by
    ext y
    simp

/-- The underlying Riemannian isometry of {lean}`e.isomCongr Φ` is {lean}`(e.symm.trans Φ).trans e`.
-/
theorem isomCongr_apply (e : RiemannianIsometry I J M N) (Φ : Isom I M) :
    e.isomCongr Φ = (e.symm.trans Φ).trans e := (rfl)

/-- The conjugating isomorphism acts pointwise by {lean}`e.isomCongr Φ y = e (Φ (e.symm y))`. -/
@[simp, grind =]
theorem isomCongr_apply_apply (e : RiemannianIsometry I J M N) (Φ : Isom I M) (y : N) :
    e.isomCongr Φ y = e (Φ (e.symm y)) := by
  simp [isomCongr_apply]

/-- Conjugating by the identity Riemannian isometry is the identity group isomorphism. -/
@[simp]
theorem isomCongr_refl :
    (RiemannianIsometry.refl I M).isomCongr = MulEquiv.refl (Isom I M) := by
  ext Φ x
  simp

/-- Conjugation is functorial: conjugating by a composite Riemannian isometry is the composite of
the conjugating isomorphisms. -/
@[simp]
theorem isomCongr_trans (e : RiemannianIsometry I J M N) (e' : RiemannianIsometry J K N P) :
    (e.trans e').isomCongr = e.isomCongr.trans e'.isomCongr := by
  ext Φ z
  simp

/-- The isomorphism conjugating by {lean}`e.symm` is the inverse of the one conjugating by
{lean}`e`. -/
@[simp, grind =]
theorem isomCongr_symm (e : RiemannianIsometry I J M N) :
    e.isomCongr.symm = e.symm.isomCongr := by
  ext Ψ x
  simp [isomCongr]

/-- Naturality of {name}`isomCongr` against the forgetful homomorphism {name}`toDiff` to
self-diffeomorphisms, intertwining {name}`isomCongr` with {name}`Diffeomorph.diffCongr`. -/
theorem toDiff_comp_isomCongr (e : RiemannianIsometry I J M N) :
    toDiff.comp e.isomCongr.toMonoidHom =
      (Diffeomorph.diffCongr e.toDiffeomorph).toMonoidHom.comp toDiff := by
  ext Φ y
  simp [coe_symm]

/-- Forgetting the metric condition sends {lean}`e.isomCongr Φ` to
{name (full := Diffeomorph.diffCongr)}`diffCongr` of the underlying self-diffeomorphism. -/
@[simp]
theorem toDiffeomorph_isomCongr (e : RiemannianIsometry I J M N) (Φ : Isom I M) :
    (e.isomCongr Φ).toDiffeomorph = e.toDiffeomorph.diffCongr Φ.toDiffeomorph := by
  simpa using DFunLike.congr_fun (toDiff_comp_isomCongr e) Φ

end TauCeti.RiemannianIsometry

end
