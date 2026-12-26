/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.TietzeExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Retractions from a cut-open presentation

This file formalizes the Tietze-extension and quotient-descent part of the construction of a
retraction of a surface onto its boundary circle. The surface is cut open along a proper arc; the
resulting space $`Y` carries a quotient map $`q : Y \to X` gluing the two banks of the cut, and its
boundary {forward (full := TauCeti.CutOpenData.B)}`B` contains both banks and the cut-open original
boundary.

{forward}`TauCeti.CutOpenData` $`X`, $`Y`, $`Z` collects the data of such a cut-open presentation
with coordinate space $`Z`: a distinguished subset
{forward (full := TauCeti.CutOpenData.boundary)}`boundary` of $`X` (the intended original boundary),
maps {forward (full := TauCeti.CutOpenData.theta)}`theta` $`: C(B, Z)` and
{forward (full := TauCeti.CutOpenData.gamma)}`gamma` $`: C(Z, \operatorname{boundary})` recording
the cut-open boundary coordinate and its parametrization of the boundary, and the conditions that
{forward (full := TauCeti.CutOpenData.q)}`q` is a quotient map, is injective off
{forward (full := TauCeti.CutOpenData.B)}`B`, no fibre meets both
{forward (full := TauCeti.CutOpenData.B)}`B` and its complement, every point of
{forward (full := TauCeti.CutOpenData.boundary)}`boundary` is hit by the boundary part of
{forward (full := TauCeti.CutOpenData.B)}`B`, the boundary parametrization agrees with
{forward (full := TauCeti.CutOpenData.q)}`q` over
{forward (full := TauCeti.CutOpenData.boundary)}`boundary`, and it is constant on fibres of
{forward (full := TauCeti.CutOpenData.q)}`q` inside {forward (full := TauCeti.CutOpenData.B)}`B`.

If $`Y` is normal and $`Z` is a Tietze extension space, Tietze extension of
{forward (full := TauCeti.CutOpenData.theta)}`theta` along the closed set
{forward (full := TauCeti.CutOpenData.B)}`B` and descent along the quotient
{forward (full := TauCeti.CutOpenData.q)}`q` produce a continuous retraction of $`X` onto
{forward (full := TauCeti.CutOpenData.boundary)}`boundary`.

The target {forward (full := TauCeti.CutOpenData.boundary)}`boundary` is an arbitrary distinguished
subset; closedness is not assumed by the interface or the theorem and is supplied only in the
intended Hausdorff-surface application.

## Main results

* {forward}`TauCeti.CutOpenData.exists_retraction`: for a normal cut space $`Y` and a Tietze
  extension space $`Z`, a cut-open presentation gives a continuous retraction of $`X` onto
  {forward (full := TauCeti.CutOpenData.boundary)}`boundary`, fixing
  {forward (full := TauCeti.CutOpenData.boundary)}`boundary` pointwise.

## References

* C. Anghel and R. Stan, _Uniformization of Riemann surfaces revisited_,
  arXiv:2008.12189v2, §6 (Theorem 12). Their exhaustion proof cuts the surface along a proper
  ray and uses a Tietze extension on the cut-open surface to construct a retraction onto a
  compact core; this file formalizes the Tietze-extension and quotient-descent part of that
  argument.
-/

public section

noncomputable section

open Set Topology

universe u v w

namespace TauCeti

/-- A cut-open presentation of a space {lean}`X` along a distinguished subset
{forward (full := TauCeti.CutOpenData.boundary)}`boundary`, with cut space {lean}`Y` and coordinate
space {lean}`Z`.

{lean}`Y` is intended to be the result of cutting {lean}`X` along a proper arc, $`q : Y \to X` the
quotient map gluing the two banks of the cut, {forward (full := TauCeti.CutOpenData.B)}`B` the
boundary of {lean}`Y` (the two banks together with the cut-open original boundary), and
{forward (full := TauCeti.CutOpenData.boundary)}`boundary` the original boundary. The map
{forward (full := TauCeti.CutOpenData.theta)}`theta` $`: B \to Z` records the cut-open boundary
coordinate, and {forward (full := TauCeti.CutOpenData.gamma)}`gamma`
$`: Z \to \operatorname{boundary}` parametrizes the boundary. The coordinate space is arbitrary
here; the theorem only needs it to be a Tietze extension space.

The conditions on {forward (full := TauCeti.CutOpenData.B)}`B` say that no fibre of
{forward (full := TauCeti.CutOpenData.q)}`q` meets both {forward (full := TauCeti.CutOpenData.B)}`B`
and its complement, and that {forward (full := TauCeti.CutOpenData.q)}`q` is injective off
{forward (full := TauCeti.CutOpenData.B)}`B`. Thus every fibre with at least two points is contained
in {forward (full := TauCeti.CutOpenData.B)}`B` and is identified by the boundary map. The
compatibility conditions say that the boundary map agrees with
{forward (full := TauCeti.CutOpenData.q)}`q` over
{forward (full := TauCeti.CutOpenData.boundary)}`boundary` and that it is constant on fibres of
{forward (full := TauCeti.CutOpenData.q)}`q` inside {forward (full := TauCeti.CutOpenData.B)}`B`.

This is the interface consumed by {forward}`TauCeti.CutOpenData.exists_retraction`; constructing the
cut space and the quotient map from a proper embedded arc is a separate topological task. -/
structure CutOpenData (X : Type u) (Y : Type v) (Z : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] where
  /-- The gluing map from the cut space back to the original space. -/
  q : C(Y, X)
  /-- The gluing map is a quotient map. -/
  isQuotientMap_q : IsQuotientMap (q : Y → X)
  /-- The boundary of the cut space. -/
  B : Set Y
  /-- The boundary of the cut space is closed. -/
  isClosed_B : IsClosed B
  /-- The original boundary, the target of the retraction. -/
  boundary : Set X
  /-- Every point in $`q '' B` has all of its preimages in
  {name (full := TauCeti.CutOpenData.B)}`B`. -/
  preimage_image_B_subset : (q : Y → X) ⁻¹' ((q : Y → X) '' B) ⊆ B
  /-- The gluing map is injective away from the boundary of the cut space. -/
  injOn_compl_B : Set.InjOn (q : Y → X) Bᶜ
  /-- A parametrization of the original boundary by the coordinate space. -/
  gamma : C(Z, boundary)
  /-- The cut-open boundary coordinate. -/
  theta : C(B, Z)
  /-- Every point of the original boundary is hit by the boundary part of the cut space. -/
  image_boundary : (q : Y → X) '' (B ∩ (q : Y → X) ⁻¹' boundary) = boundary
  /-- Over the original boundary, the boundary parameter agrees with the gluing map. -/
  compatible_boundary : ∀ b : B, (q : Y → X) b ∈ boundary →
    (gamma (theta b) : X) = (q : Y → X) b
  /-- The parametrized boundary map is constant on the fibres of the gluing map inside
  {name (full := TauCeti.CutOpenData.B)}`B`. -/
  factorsThrough_q :
    Function.FactorsThrough (fun b : B => gamma (theta b)) (fun b : B => (q : Y → X) b)

namespace CutOpenData

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Evaluating the extended boundary map on a point of the boundary of the cut space. -/
private theorem gamma_comp_apply_of_mem (P : CutOpenData X Y Z) (μ : C(Y, Z))
    (hμ : ∀ b : P.B, μ b = P.theta b) {y : Y} (hy : y ∈ P.B) :
    (P.gamma.comp μ) y = P.gamma (P.theta ⟨y, hy⟩) := by
  simp only [ContinuousMap.comp_apply]
  exact congrArg P.gamma (hμ ⟨y, hy⟩)

/-- Evaluating the extended boundary map over the original boundary. -/
private theorem gamma_comp_apply_of_mem_boundary (P : CutOpenData X Y Z) (μ : C(Y, Z))
    (hμ : ∀ b : P.B, μ b = P.theta b) {y : Y} (hy : y ∈ P.B)
    (hy' : (P.q : Y → X) y ∈ P.boundary) :
    (P.gamma.comp μ) y = (⟨(P.q : Y → X) y, hy'⟩ : P.boundary) := by
  apply Subtype.ext
  rw [gamma_comp_apply_of_mem P μ hμ hy]
  exact P.compatible_boundary ⟨y, hy⟩ hy'

/-- The extended boundary map, followed by the boundary parametrization, is constant on the
fibres of the gluing map. -/
private theorem factorsThrough_extension (P : CutOpenData X Y Z)
    (μ : C(Y, Z)) (hμ : ∀ b : P.B, μ b = P.theta b) :
    Function.FactorsThrough (P.gamma.comp μ) (P.q : Y → X) := by
  intro y₁ y₂ hq
  by_cases hB₁ : y₁ ∈ P.B
  · have hB₂ : y₂ ∈ P.B := by
      by_contra hB₂
      exact hB₂ (P.preimage_image_B_subset ⟨y₁, hB₁, hq⟩)
    rw [gamma_comp_apply_of_mem P μ hμ hB₁, gamma_comp_apply_of_mem P μ hμ hB₂]
    exact P.factorsThrough_q (by simpa using hq)
  · have hB₂ : y₂ ∉ P.B := by
      intro hB₂
      have : (P.q : Y → X) y₁ ∈ (P.q : Y → X) '' P.B := by
        rw [hq]
        exact ⟨y₂, hB₂, rfl⟩
      exact hB₁ (P.preimage_image_B_subset this)
    have hEq : y₁ = y₂ := P.injOn_compl_B (by simpa using hB₁) (by simpa using hB₂) hq
    rw [hEq]

/-- *A cut-open presentation with a normal cut space and a Tietze extension coordinate space
retracts onto the original boundary.* Tietze extension of the boundary coordinate along the
closed boundary of the cut space, composed with the boundary parametrization, is constant on the
fibres of the gluing quotient and therefore descends to a continuous retraction of the original
space onto its boundary, fixing the boundary pointwise. -/
theorem exists_retraction (P : CutOpenData X Y Z) [NormalSpace Y] [TietzeExtension.{v, w} Z] :
    ∃ r : C(X, P.boundary), ∀ x : P.boundary, r x = x := by
  obtain ⟨μ, hμ⟩ := P.theta.exists_restrict_eq P.isClosed_B
  rw [DFunLike.ext_iff] at hμ
  have hμ' : ∀ b : P.B, μ b = P.theta b := fun b => by simpa using hμ b
  let R : C(Y, P.boundary) := P.gamma.comp μ
  have hfac : Function.FactorsThrough R (P.q : Y → X) :=
    P.factorsThrough_extension μ hμ'
  let r : C(X, P.boundary) := P.isQuotientMap_q.lift R hfac
  have hrq : r.comp P.q = R := P.isQuotientMap_q.lift_comp R hfac
  refine ⟨r, fun x => ?_⟩
  have hx : (x : X) ∈ (P.q : Y → X) '' (P.B ∩ (P.q : Y → X) ⁻¹' P.boundary) := by
    rw [P.image_boundary]
    exact x.property
  obtain ⟨b, hb, hqb⟩ := hx
  have hval : r (P.q b) = R b := DFunLike.congr_fun hrq b
  have hRb : R b = (⟨(P.q : Y → X) b, hb.2⟩ : P.boundary) :=
    gamma_comp_apply_of_mem_boundary P μ hμ' hb.1 hb.2
  rw [← hqb]
  calc r (P.q b) = R b := hval
    _ = (⟨(P.q : Y → X) b, hb.2⟩ : P.boundary) := hRb
    _ = x := Subtype.ext hqb

end CutOpenData

end TauCeti

end

end
