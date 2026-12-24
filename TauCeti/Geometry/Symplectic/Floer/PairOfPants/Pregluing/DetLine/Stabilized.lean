/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
public import TauCeti.Analysis.Sobolev.JetOperator.DetLine
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.DetLine
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing a cylinder into an end of the pair of pants: determinant lines for any stabilizers

Let $`u` be a Floer pair of pants on $`S = \mathbb{C} \setminus \{0, 1\}` whose end $`q` converges
exponentially to a one-periodic orbit $`x`, and let $`v` be a cylinder breaking off that end at
$`x`: a Floer cylinder of the end datum of $`q`, or more generally a solution of the Floer equation
of a Hamiltonian $`H_{(s, t)}` depending on both coordinates of the cylinder, such as a continuation
cylinder. Orientations of moduli spaces are orientations of the determinant lines of their
linearized operators, and the orientation of the glued solutions near the broken configuration
$`(u, v)` must be the product of the orientations of the pieces. This file constructs the product
isomorphism $`\det D_u \otimes \det D_v \simeq \det D_{w_R}` through finite-dimensional stabilizers,
so for pieces that are not regular, in the namespace {name}`TauCeti.SymplecticForm`. Here
$`D_v : W^{1,2}(\mathbb{R} \times S^1, V) \to L^2` is the linearized operator of $`v`, and $`D_u`
and $`D_{w_R}` are operators on $`W^{1,2}_0(S, V)` (for the cylindrical weight) of coefficient
fields on the pair of pants. The construction only uses the band chart $`\Phi` of the end and the
transfer $`\operatorname{Tr}` of sections of the cylinder to the surface, so it is stated for any
domain $`U \subseteq \mathbb{R} \times \mathbb{R}`, weight $`\rho`, band chart $`\Phi` and transfer
$`\operatorname{Tr}`: the end $`q` of the pair of pants ({name}`TauCeti.Floer.positiveEndBandChart`,
{name}`TauCeti.Floer.farEndTransfer`) and the input end of the capped surface
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder")}`TauCeti.Floer.cappedBandChart`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder")}`TauCeti.Floer.cappedFarEndTransfer`)
are instances.

* *Pieces that are not regular*
  ({forward}`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`). For finite-dimensional
  stabilizers $`\iota_1` of $`D_u` and $`\iota_2` of the rotated $`D_v`, making the stabilized
  operators onto, and a right inverse $`Q` of $`D_{w_R}` stabilized by the glued stabilizer with a
  bijective gluing map, the gluing isomorphism at the end of a band chart $`\Phi` along a transfer
  $`\operatorname{Tr}` ({name}`TauCeti.ConformalBandChart.endGluingDetLineEquiv`), such as
  $`\operatorname{positiveEndBandChart}(q)` and $`\operatorname{farEndTransfer}(q)` at the end $`q`,
  after $`\det D_v \simeq \det N` on the second factor is an isomorphism
  $`\det D_u \otimes \det D_v \simeq \det D_{w_R}`. Read in the end chart, the operator $`N` of the
  cylinder piece is $`D_v` followed by multiplication by the rotation $`a' + b' J_t(v)` of the end
  chart, an invertible field of maps; its determinant line is identified with that of $`D_v` by
  {name}`TauCeti.detLineJetOperatorCompEquiv`, the transport of determinant lines along the
  commuting square of the identity and this multiplication.

The case of the zero stabilizers on {name}`Unit` for regular pieces, along a map $`w` glued from
$`u` and $`v` such as the pre-glued pair of pants $`w_R = \operatorname{preglueEnd}(q, x, u, v, R)`,
is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine")}`TauCeti.SymplecticForm.preglueEndDetLineEquiv`,
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine`. That for long
necks the gluing map is bijective and the isomorphism does not depend on the choices is in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine.Independence`.

## Main definitions

* {forward}`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`: the gluing isomorphism
  $`\det D \otimes \det D_v \simeq \det D'` of a cylinder glued into an end, for any stabilizers.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal TensorProduct

namespace TauCeti

namespace SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

section Stabilizer

open StripSobolev

attribute [local instance] finiteDimensional_ker_coprod

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {Φ : ConformalBandChart U}
  {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ}

/-- *The determinant-line isomorphism of gluing a Floer cylinder into an end, for any stabilizers.*
Let $`D` and $`D'` be the operators on $`W^{1,2}_0(U)` of coefficient fields {lean}`M` and
{lean}`M'` on a domain {lean}`U` with a band chart {lean}`Φ` at an end, such as the end {lean}`q` of
the pair of pants, and let {lean}`v` solve the Floer equation of a Hamiltonian $`H_{(s, t)}` on the
cylinder, such as a Floer cylinder of the end datum of {lean}`q` or a continuation cylinder, with
linearized operator $`D_v` and its reading $`N = G \circ D_v` in the end chart. Let $`D` and $`N`,
stabilized by finite-dimensional stabilizers {lean}`ι₁` and {lean}`ι₂`, be onto, and let the gluing
map along a right inverse {lean}`Q` of $`D'` stabilized by the glued stabilizer be bijective, for
the pregluing along the transfer {lean}`Tr`. The gluing isomorphism at the end of {lean}`Φ`
({name}`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) after $`\det D_v \simeq \det N`
({name}`TauCeti.detLineJetOperatorCompEquiv`) on the second factor is the isomorphism
$`\det D \otimes \det D_v \simeq \det D'`. It applies to pieces that are not regular; its case of
the zero stabilizers on {name}`Unit`, for onto $`D_u` and $`D_v`, is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine")}`TauCeti.SymplecticForm.preglueEndDetLineEquiv`.
-/
noncomputable def floerCylinderEndGluingDetLineEquiv (ω : SymplecticForm V) (q : Puncture)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict U) →L[ℝ]
      ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U)
      M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
        (Φ.endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective (Φ.endGluingKerMap Tr M
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ)) :
    (((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL :
          ConformalSobolev.H1 V U ρ →L[ℝ]
            Lp V 2 (volume.restrict U)) :
        ConformalSobolev.H1 V U ρ →ₗ[ℝ]
          Lp V 2 (volume.restrict U)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
        CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure).detLine ≃ₗ[ℝ]
      (((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL :
          ConformalSobolev.H1 V U ρ →L[ℝ]
            Lp V 2 (volume.restrict U)) :
        ConformalSobolev.H1 V U ρ →ₗ[ℝ]
          Lp V 2 (volume.restrict U)).detLine :=
  have hRot := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  (TensorProduct.congr (LinearEquiv.refl ℝ _)
    ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
      (floerSobolevOperator_def ω 2 _ _ _ v))).trans
      (detLineJetOperatorCompEquiv hRot.1 hRot.2.1 hRot.2.2
        (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
        (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ)
        (CylinderSobolev.H1 V).subtypeL))).trans
    (Φ.endGluingDetLineEquiv hQ h₁ h₂ h)

/-- {name}`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv` is the gluing isomorphism at
the end after the isomorphism $`\det D_v \simeq \det N`
({name}`TauCeti.detLineJetOperatorCompEquiv`) on the second factor. -/
theorem floerCylinderEndGluingDetLineEquiv_apply (ω : SymplecticForm V) (q : Puncture)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict U) →L[ℝ]
      ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U)
      M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
        (Φ.endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective (Φ.endGluingKerMap Tr M
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ)) (t) :
    ω.floerCylinderEndGluingDetLineEquiv q hHv hJq hv hvB hQ h₁ h₂ h t =
      Φ.endGluingDetLineEquiv hQ h₁ h₂ h
        (TensorProduct.congr (LinearEquiv.refl ℝ _)
        ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
          (floerSobolevOperator_def ω 2 _ _ _ v))).trans
          (detLineJetOperatorCompEquiv
            (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB).1
            (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB).2.1
            (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB).2.2
            (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
            (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ)
            (CylinderSobolev.H1 V).subtypeL)) t) :=
  (rfl)

end Stabilizer

end SymplecticForm

end TauCeti
