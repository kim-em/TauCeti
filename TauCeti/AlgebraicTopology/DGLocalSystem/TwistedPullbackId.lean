/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Invertible
public import TauCeti.Algebra.Homology.DG.Twisted.RestrictedCoefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted complexes with coefficients pulled back along the identity

Let $`m` be a twisting cocycle over the chain algebra $`C_*(\Omega_{y_0} Y)` of the Moore loops. Its
image $`\operatorname{map}_{C_*(\Omega\,\mathrm{id})}(m)` under the morphism of chain algebras
induced by the identity of $`Y` is $`m` itself ({name}`TauCeti.loopChainMap_id`,
{name}`TauCeti.TwistingCocycle.map_id`), but only propositionally, so the two are compared by the
Kronecker continuation cocycle between equal cocycles ({name}`TauCeti.ContinuationCocycle.ofEq`).
For a DG local system $`\mathcal{F}` on $`(Y, y_0)`, its continuation map, followed by the
identification of the twisted complex of $`\operatorname{map}_{C_*(\Omega\,\mathrm{id})}(m)` with
coefficients in $`\mathcal{F}` and that of $`m` with coefficients in $`\mathrm{id}^* \mathcal{F}`
({name}`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso`), is the morphism of
twisted complexes induced by the identification $`\mathcal{F} \cong \mathrm{id}^* \mathcal{F}` of
{name}`TauCeti.DGLocalSystem.pullbackId`.

## Main results

In the namespace {name}`TauCeti.ContinuationCocycle`:

* {forward (full := TauCeti.ContinuationCocycle.continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv)}`continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv`:
  the continuation map from $`m` to $`\operatorname{map}_{C_*(\Omega\,\mathrm{id})}(m)`, read on
  $`\mathrm{id}^* \mathcal{F}`, is induced by $`\mathcal{F} \cong \mathrm{id}^* \mathcal{F}`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContinuationCocycle

variable {Y : Type*} [TopologicalSpace Y] {y₀ : Y} {R : Type*} [CommRing R]
  {P : Type*} [Fintype P] [DecidableEq P] {ind : P → ℤ}

/-- *The continuation map along $`C_*(\Omega\,\mathrm{id})` is induced by
$`\mathcal{F} \cong \mathrm{id}^* \mathcal{F}`.* For a twisting cocycle {lean}`m` over the loop
chains and a DG local system {lean}`𝓕` on $`(Y, y_0)`, the continuation map of the Kronecker
continuation cocycle from {lean}`m` to its image under $`C_*(\Omega\,\mathrm{id})`, followed by the
identification of the twisted complexes of $`\operatorname{map}_{C_*(\Omega\,\mathrm{id})}(m)` with
coefficients in {lean}`𝓕` and of {lean}`m` with coefficients in $`\mathrm{id}^* \mathcal{F}`, is the
morphism of twisted complexes of {lean}`m` induced by the identification
$`\mathcal{F} \cong \mathrm{id}^* \mathcal{F}` of {name}`TauCeti.DGLocalSystem.pullbackId`. -/
theorem continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (m : TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P ind)
    (hm : m = m.map (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    (ofEq (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero hm).continuationHom
        𝓕.isDGRightModule ≫
      (m.twistedCochainComplexRestrictScalarsObjIso
        (loopChainMap R (.id Y) (ContinuousMap.id_apply y₀)) 𝓕).inv =
    m.twistedCochainComplexMap 𝓕.isDGRightModule _ ((DGLocalSystem.pullbackId R).inv.app 𝓕) := by
  refine TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f,
    continuationHom_f_apply, ofEq_ν, continuationMap_kronecker, LinearMap.id_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]
  funext x
  rw [Function.comp_apply, LinearEquiv.symm_apply_eq,
    DGLocalSystem.restrictScalarsEquiv_pullbackId_inv_app_apply]

end ContinuationCocycle

end TauCeti
