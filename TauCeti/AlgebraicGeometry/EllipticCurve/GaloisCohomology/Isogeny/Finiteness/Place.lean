/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Archimedean
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of local isogeny cohomology at every place of a number field

Let $`K` be a number field and $`v` a place of $`K`, finite or infinite, with completion $`K_v`. For
an isogeny $`\psi` of elliptic curves over $`K_v`, the group $`H^1(K_v, E_1[\psi])` is finite: at a
finite place since $`K_v` is a finite extension of $`\mathbb{Q}_p`
({name}`TauCeti.Isogeny.finite_H1_kerCoeff_adicCompletion`), and at an infinite place by the
archimedean Euler characteristic ({name}`TauCeti.Isogeny.finite_H1_kerCoeff_completion`). This file
combines the two cases into one instance over
{name (full := TauCeti.GlobalNumberFields.Place)}`GlobalNumberFields.Place` $`K`, the form used for
the local Tate pairings at all places of $`K`. Their pointwise quotient topologies are discrete,
since the finite kernel coefficients make the coboundaries closed.

## Main results

* {forward}`TauCeti.Isogeny.finite_H1_kerCoeff_placeCompletion`: $`H^1(K_v, E_1[\psi])` is finite at
  every place $`v`.
-/

public section

namespace TauCeti.Isogeny

open TauCeti.ContCohomology Hom

/-- *Finiteness of local cohomology at every place*: at a place {lean}`v` of {lean}`K`, finite or
infinite, $`H^1` of the kernel of an isogeny over the completion $`K_v` is finite. -/
instance finite_H1_kerCoeff_placeCompletion {K : Type} [Field K] [NumberField K]
    (v : GlobalNumberFields.Place K)
    {E₁ E₂ : WeierstrassCurve v.Completion} [E₁.IsElliptic] [E₂.IsElliptic]
    (ψ : Isogeny E₁.toAffine E₂.toAffine) :
    Finite (H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny ψ).KerCoeff) := by
  cases v with
  | inl v => exact finite_H1_kerCoeff_adicCompletion v ψ
  | inr w => exact finite_H1_kerCoeff_completion ψ

/-- Local isogeny cohomology at every place carries the discrete pointwise quotient topology. -/
instance discreteTopology_H1_kerCoeff_placeCompletion {K : Type} [Field K] [NumberField K]
    (v : GlobalNumberFields.Place K)
    {E₁ E₂ : WeierstrassCurve v.Completion} [E₁.IsElliptic] [E₂.IsElliptic]
    (ψ : Isogeny E₁.toAffine E₂.toAffine) :
    DiscreteTopology (H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny ψ).KerCoeff) := by
  have := ψ.finite_kerCoeff_ofIsogeny
  -- Supplying separation explicitly avoids a search through the quotient defining `H1`.
  have : T1Space (H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny ψ).KerCoeff) :=
    t1Space_H1 _ _
  exact Finite.instDiscreteTopology

end TauCeti.Isogeny
