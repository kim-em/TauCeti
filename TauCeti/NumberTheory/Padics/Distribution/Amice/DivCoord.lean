/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Mul.Coord
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Topology
public import TauCeti.NumberTheory.Padics.Distribution.Residue
public import TauCeti.NumberTheory.Padics.Measure.InverseWeight
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Primitive
import scripts.DocRoles

set_option doc.verso true

/-!
# Dividing locally analytic distributions by the coordinate

Multiplication by the coordinate on locally analytic distributions on $`\mathbb{Z}_p`,
{name}`TauCeti.LocallyAnalyticDistribution.mulCoord`, $`(x \mu)(f) = \mu(x f)`, acts on Amice
transforms as the Mahler derivation $`\partial = (1 + T) \frac{d}{dT}`. This file shows that
division by $`x` is possible on all distributions, but only up to a multiple of $`\delta_0`, and is
canonical on the distributions supported on $`\mathbb{Z}_p^x`.

On all of $`\mathbb{Z}_p`: $`x \nu = \mu` exactly when $`A_{\nu}` is a primitive of
$`(1 + T)^{-1} A_{\mu}`
({forward (full := TauCeti.LocallyAnalyticDistribution.mulCoord_eq_iff)}`mulCoord_eq_iff`). Over a
complete ultrametric normed $`\mathbb{Q}_p`-algebra $`K` which is a field, the primitive of a series
on the open unit disc stays on the open unit disc ({name}`PowerSeries.OnOpenDisc.primitive`), so by
Amice's theorem every distribution is $`x \nu` for some distribution $`\nu`
({forward (full := TauCeti.LocallyAnalyticDistribution.mulCoord_surjective)}`mulCoord_surjective`).
In characteristic zero, the kernel of multiplication by $`x` is the line $`K \delta_0`
({forward (full := TauCeti.LocallyAnalyticDistribution.ker_mulCoord)}`ker_mulCoord`): a series
killed by $`\partial` is constant, and the constant series are the Amice transforms of the multiples
of $`\delta_0`. Thus $`x^{-1} \mu` is defined only up to $`K \delta_0`.

On $`\mathbb{Z}_p^x`: multiplication by $`x` commutes with the restrictions to residue classes
({name (full := TauCeti.LocallyAnalyticDistribution.mulCoord_restrictResidue)}`mulCoord_restrictResidue`),
and $`\delta_0` lies in $`p\mathbb{Z}_p`. Hence restricting any quotient $`\nu` of $`\mu` by $`x` to
$`\mathbb{Z}_p^x`, that is, taking $`\nu - \operatorname{Res}_{p\mathbb{Z}_p}(\nu)`, gives a
distribution $`\operatorname{divCoord}(\mu)` supported on $`\mathbb{Z}_p^x` which does not depend on
the choice of $`\nu`, with

$`x \cdot \operatorname{divCoord}(\mu) = \operatorname{divCoord}(x \mu) = \mu - \operatorname{Res}_{p\mathbb{Z}_p}(\mu)`,

the restriction of $`\mu` to $`\mathbb{Z}_p^x`
({forward (full := TauCeti.LocallyAnalyticDistribution.mulCoord_divCoord)}`mulCoord_divCoord`,
{forward (full := TauCeti.LocallyAnalyticDistribution.divCoord_mulCoord)}`divCoord_mulCoord`). So a
distribution supported on $`\mathbb{Z}_p^x` is $`x \nu` for exactly one distribution $`\nu`
supported on $`\mathbb{Z}_p^x`
({forward (full := TauCeti.LocallyAnalyticDistribution.existsUnique_restrictResidue_eq_zero_mulCoord_eq)}`existsUnique_restrictResidue_eq_zero_mulCoord_eq`),
no global function $`x^{-1}` on $`\mathbb{Z}_p` being used. The operator
{forward (full := TauCeti.LocallyAnalyticDistribution.divCoord)}`divCoord` is built from the Amice
transform, multiplication by $`(1 + T)^{-1} = \sum (-1)^n T^n`, the primitive and the restriction,
all continuous, so it is continuous for the projective-limit topology
({forward (full := TauCeti.LocallyAnalyticDistribution.continuous_divCoord)}`continuous_divCoord`):
multiplication by $`x` is continuously invertible on the distributions supported on
$`\mathbb{Z}_p^x`
({forward (full := TauCeti.LocallyAnalyticDistribution.mulCoordUnitsEquiv)}`mulCoordUnitsEquiv`). On
the distribution of a measure,
{forward (full := TauCeti.LocallyAnalyticDistribution.divCoord)}`divCoord` is the division
{name}`AbstractMeasure.inverseWeight` of measures
({forward (full := TauCeti.LocallyAnalyticDistribution.divCoord_ofMeasure)}`divCoord_ofMeasure`).

## Main definitions

* {forward}`TauCeti.LocallyAnalyticDistribution.divCoord`: division by the coordinate on
  $`\mathbb{Z}_p^x`.
* {forward}`TauCeti.LocallyAnalyticDistribution.mulCoordUnitsEquiv`: multiplication by the
  coordinate as a topological isomorphism of the distributions supported on $`\mathbb{Z}_p^x`, with
  inverse {forward (full := TauCeti.LocallyAnalyticDistribution.divCoord)}`divCoord`.

## Main results

* {forward}`TauCeti.LocallyAnalyticDistribution.mulCoord_eq_iff`: $`x \nu = \mu` exactly when
  $`A_{\nu}` is a primitive of $`(1 + T)^{-1} A_{\mu}`.
* {forward}`TauCeti.LocallyAnalyticDistribution.mulCoord_surjective`: every distribution is
  divisible by $`x`.
* {forward}`TauCeti.LocallyAnalyticDistribution.ker_mulCoord`: the kernel of multiplication by $`x`
  is $`K \delta_0`.
* {forward}`TauCeti.LocallyAnalyticDistribution.mulCoord_divCoord`,
  {forward}`TauCeti.LocallyAnalyticDistribution.divCoord_mulCoord`,
  {forward}`TauCeti.LocallyAnalyticDistribution.restrictResidue_divCoord`:
  {forward (full := TauCeti.LocallyAnalyticDistribution.divCoord)}`divCoord` inverts $`x` on
  $`\mathbb{Z}_p^x`, and takes values supported on $`\mathbb{Z}_p^x`.
* {forward}`TauCeti.LocallyAnalyticDistribution.existsUnique_restrictResidue_eq_zero_mulCoord_eq`:
  unique division of a distribution supported on $`\mathbb{Z}_p^x` by $`x` among the distributions
  supported on $`\mathbb{Z}_p^x`.
* {forward}`TauCeti.LocallyAnalyticDistribution.continuous_divCoord`:
  {forward (full := TauCeti.LocallyAnalyticDistribution.divCoord)}`divCoord` is continuous.
* {forward}`TauCeti.LocallyAnalyticDistribution.divCoord_ofMeasure`: compatibility with the division
  of measures.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §II.4.2,
  Proposition II.4.1.
* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, equation (4-3).
-/

public section

open ZeroAtInftyContinuousMap

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace LocallyAnalyticDistribution

open _root_.PowerSeries

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- *Division by $`x` and primitives.* $`x \nu = \mu` exactly when the Amice transform of {lean}`ν`
is a primitive of $`(1 + T)^{-1} A_{\mu}`. -/
theorem mulCoord_eq_iff {μ ν : LocallyAnalyticDistribution p K} :
    mulCoord ν = μ ↔ d⁄dX (amiceTransform ν) = (1 + X)⁻¹ * amiceTransform μ := by
  have h₀ : constantCoeff (1 + X : K⟦X⟧) ≠ 0 := by simp
  rw [← amiceTransform_injective.eq_iff, amiceTransform_mulCoord, mahlerDerivation_apply]
  constructor
  · rintro hμ
    rw [← hμ, ← mul_assoc, PowerSeries.inv_mul_cancel _ h₀, one_mul]
  · rintro hν
    rw [hν, ← mul_assoc, PowerSeries.mul_inv_cancel _ h₀, one_mul]

/-- In characteristic zero, the kernel of multiplication by the coordinate is the line spanned by
$`\delta_0`: an Amice transform killed by $`\partial = (1 + T) \frac{d}{dT}` is constant. -/
theorem ker_mulCoord [CharZero K] :
    LinearMap.ker (mulCoord (p := p) (K := K)) = K ∙ dirac 0 := by
  ext μ
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hμ
    have hD : d⁄dX (amiceTransform μ) = 0 := by
      simpa using (mulCoord_eq_iff (μ := 0) (ν := μ)).mp hμ
    refine ⟨constantCoeff (amiceTransform μ), amiceTransform_injective ?_⟩
    rw [map_smul, dirac_zero, amiceTransform_one, smul_eq_C_mul, mul_one]
    exact derivative.ext (by simp [hD]) (by simp)
  · rintro ⟨c, rfl⟩
    refine amiceTransform_injective ?_
    simp

variable [NormedAlgebra ℚ_[p] K]

/-- A quotient of $`\mu` by the coordinate on all of $`\mathbb{Z}_p`: the distribution whose Amice
transform is the primitive, with constant coefficient zero, of $`(1 + T)^{-1} A_{\mu}`. -/
private noncomputable def divCoordAux :
    LocallyAnalyticDistribution p K →ₗ[K] LocallyAnalyticDistribution p K :=
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  amiceTransformEquiv.symm.toLinearMap ∘ₗ TauCeti.PowerSeries.OnOpenDisc.primitive ∘ₗ
    LinearMap.mulLeft K ↑(TauCeti.PowerSeries.OnOpenDisc.invOneAddX (R := K)) ∘ₗ
      amiceTransformEquiv.toLinearMap

private theorem mulCoord_divCoordAux (μ : LocallyAnalyticDistribution p K) :
    mulCoord (divCoordAux μ) = μ := by
  refine amiceTransform_injective ?_
  rw [amiceTransform_mulCoord, mahlerDerivation_apply, ← coe_amiceTransformEquiv]
  simp only [divCoordAux, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.apply_symm_apply, TauCeti.PowerSeries.OnOpenDisc.coe_primitive,
    LinearMap.mulLeft_apply, Subring.coe_mul, TauCeti.PowerSeries.OnOpenDisc.coe_invOneAddX,
    PowerSeries.derivative_primitive, coe_amiceTransformEquiv]
  rw [← mul_assoc, mul_comm (1 + X), mk_neg_one_pow_mul_one_add_eq_one, one_mul]

/-- Every locally analytic distribution is divisible by the coordinate: $`\mu = x \nu` for some
$`\nu`. By {name}`ker_mulCoord`, $`\nu` is unique up to a multiple of $`\delta_0`. -/
theorem mulCoord_surjective : Function.Surjective (mulCoord (p := p) (K := K)) :=
  fun μ ↦ ⟨divCoordAux μ, mulCoord_divCoordAux μ⟩

/-- A distribution supported on $`\mathbb{Z}_p^x` and killed by $`x` vanishes. -/
private theorem eq_zero_of_restrictResidue_eq_zero_of_mulCoord_eq_zero
    {ν : LocallyAnalyticDistribution p K} (hν : restrictResidue 1 0 ν = 0) (hx : mulCoord ν = 0) :
    ν = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (ker_mulCoord (p := p) (K := K) ▸ LinearMap.mem_ker.mpr hx)
  rwa [map_smul, restrictResidue_dirac, ite_eq_left (by simp)] at hν

/-- *Division by the coordinate on $`\mathbb{Z}_p^x`.* The restriction to $`\mathbb{Z}_p^x` of any
quotient of $`\mu` by $`x`; it is the unique distribution supported on $`\mathbb{Z}_p^x` whose
product with $`x` is the restriction of $`\mu` to $`\mathbb{Z}_p^x`. -/
noncomputable def divCoord :
    LocallyAnalyticDistribution p K →ₗ[K] LocallyAnalyticDistribution p K :=
  (LinearMap.id - restrictResidue 1 0) ∘ₗ divCoordAux

/-- {lean}`divCoord μ` is supported on $`\mathbb{Z}_p^x`. -/
@[simp]
theorem restrictResidue_divCoord (μ : LocallyAnalyticDistribution p K) :
    restrictResidue 1 0 (divCoord μ) = 0 := by
  simp [divCoord]

/-- $`x \cdot \operatorname{divCoord}(\mu)` is the restriction of {lean}`μ` to $`\mathbb{Z}_p^x`. -/
@[simp]
theorem mulCoord_divCoord (μ : LocallyAnalyticDistribution p K) :
    mulCoord (divCoord μ) = μ - restrictResidue 1 0 μ := by
  simp [divCoord, mulCoord_restrictResidue, mulCoord_divCoordAux]

/-- $`\operatorname{divCoord}(x \mu)` is the restriction of {lean}`μ` to $`\mathbb{Z}_p^x`. -/
@[simp]
theorem divCoord_mulCoord (μ : LocallyAnalyticDistribution p K) :
    divCoord (mulCoord μ) = μ - restrictResidue 1 0 μ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_restrictResidue_eq_zero_of_mulCoord_eq_zero (by simp) ?_
  simp [mulCoord_divCoord, mulCoord_restrictResidue]

/-- {name}`divCoord` vanishes on the distributions supported on $`p\mathbb{Z}_p`. -/
@[simp]
theorem divCoord_restrictResidue (μ : LocallyAnalyticDistribution p K) :
    divCoord (restrictResidue 1 0 μ) = 0 :=
  eq_zero_of_restrictResidue_eq_zero_of_mulCoord_eq_zero (by simp) (by simp [mulCoord_divCoord])

/-- *Unique division by $`x` on $`\mathbb{Z}_p^x`.* A distribution supported on $`\mathbb{Z}_p^x` is
$`x \nu` for exactly one distribution $`\nu` supported on $`\mathbb{Z}_p^x`, namely
{lean}`divCoord μ`. -/
theorem existsUnique_restrictResidue_eq_zero_mulCoord_eq (μ : LocallyAnalyticDistribution p K)
    (hμ : restrictResidue 1 0 μ = 0) :
    ∃! ν : LocallyAnalyticDistribution p K, restrictResidue 1 0 ν = 0 ∧ mulCoord ν = μ := by
  refine ⟨divCoord μ, ⟨restrictResidue_divCoord μ, by rw [mulCoord_divCoord, hμ, sub_zero]⟩,
    fun ν ⟨hν, hνμ⟩ ↦ ?_⟩
  rw [← hνμ, divCoord_mulCoord, hν, sub_zero]

/-- *Division by the coordinate on $`\mathbb{Z}_p^x` is continuous* for the projective-limit
topology. -/
@[fun_prop]
theorem continuous_divCoord : Continuous (divCoord (p := p) (K := K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have haux : Continuous (divCoordAux (p := p) (K := K)) :=
    continuous_amiceTransformEquiv_symm.comp <|
      TauCeti.PowerSeries.OnOpenDisc.continuous_primitive.comp <|
        (continuous_const.mul continuous_id).comp continuous_amiceTransformEquiv
  exact (continuous_id.sub (continuous_restrictResidue 1 0)).comp haux

/-- *Multiplication by the coordinate is a topological isomorphism* of the distributions supported
on $`\mathbb{Z}_p^x`, the kernel of the restriction to $`p\mathbb{Z}_p`, with inverse
{name}`divCoord`. -/
noncomputable def mulCoordUnitsEquiv :
    LinearMap.ker (restrictResidue (p := p) (K := K) 1 0) ≃L[K]
      LinearMap.ker (restrictResidue (p := p) (K := K) 1 0) where
  toLinearMap := mulCoord.restrict fun μ hμ ↦ LinearMap.mem_ker.mpr <| by
    rw [← mulCoord_restrictResidue, LinearMap.mem_ker.mp hμ, map_zero]
  invFun μ := ⟨divCoord μ, LinearMap.mem_ker.mpr (restrictResidue_divCoord _)⟩
  -- The fields are stated with the raw projections `toFun` and `invFun`; `change` restates them
  -- through `mulCoord` and `divCoord`, where `divCoord_mulCoord` and `mulCoord_divCoord` apply.
  left_inv μ := Subtype.ext <| by
    change divCoord (mulCoord (μ : LocallyAnalyticDistribution p K)) = μ
    rw [divCoord_mulCoord, LinearMap.mem_ker.mp μ.property, sub_zero]
  right_inv μ := Subtype.ext <| by
    change mulCoord (divCoord (μ : LocallyAnalyticDistribution p K)) = μ
    rw [mulCoord_divCoord, LinearMap.mem_ker.mp μ.property, sub_zero]
  continuous_toFun := (continuous_mulCoord.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_divCoord.comp continuous_subtypeVal).subtype_mk _

/-- {name}`mulCoordUnitsEquiv` multiplies by the coordinate. -/
@[simp]
theorem coe_mulCoordUnitsEquiv_apply (μ : LinearMap.ker (restrictResidue (p := p) (K := K) 1 0)) :
    (mulCoordUnitsEquiv (p := p) (K := K) μ : LocallyAnalyticDistribution p K) = mulCoord μ := (rfl)

/-- The inverse of {name}`mulCoordUnitsEquiv` is {name}`divCoord`. -/
@[simp]
theorem coe_mulCoordUnitsEquiv_symm_apply
    (μ : LinearMap.ker (restrictResidue (p := p) (K := K) 1 0)) :
    (mulCoordUnitsEquiv (p := p) (K := K)).symm μ =
      divCoord (μ : LocallyAnalyticDistribution p K) :=
  (rfl)

/-- On the distribution of a measure, {name}`divCoord` is the division of measures by the coordinate
on $`\mathbb{Z}_p^x`, {name}`AbstractMeasure.inverseWeight`. -/
@[simp]
theorem divCoord_ofMeasure (μ : AbstractMeasure ℤ_[p] K K) :
    divCoord (ofMeasure μ) = ofMeasure (AbstractMeasure.inverseWeight μ) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_restrictResidue_eq_zero_of_mulCoord_eq_zero ?_ ?_
  · simp [AbstractMeasure.restrictResidue_one_zero]
  · simp [AbstractMeasure.restrictResidue_one_zero, AbstractMeasure.unitRestriction_eq_sub]

end LocallyAnalyticDistribution

end TauCeti
