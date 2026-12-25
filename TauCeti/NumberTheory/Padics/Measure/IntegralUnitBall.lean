/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Basic
public import TauCeti.NumberTheory.Padics.Measure.MahlerDuality
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.NumberTheory.Padics.Measure.Dirac
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral measures on $`\mathbb{Z}_p` and the dual unit ball

A $`\mathbb{Q}_p`-valued measure $`\nu` on $`\mathbb{Z}_p` is integral when it is the extension of
coefficients of a $`\mathbb{Z}_p`-valued measure $`\mu`, that is, when $`\nu (f) = \mu (f)` for
every $`\mathbb{Z}_p`-valued test function $`f`. This file identifies the integral measures with the
closed unit ball for the operator norm, and describes that ball on the side of the Amice transform:

* extension of coefficients along a continuous $`\mathbb{Z}_p`-algebra map $`j` applies $`j` to the
  coefficients of the Amice transform
  ({forward}`AbstractMeasure.amiceTransform_extendCoefficients`). When the source ring $`O` is
  Hausdorff and finitely generated as a $`\mathbb{Z}_p`-module, every $`\mathbb{Z}_p`-algebra map
  $`j`, an algebra homomorphism from $`O` to $`K` over $`\mathbb{Z}_p`, is automatically continuous,
  so no separate continuity hypothesis is needed
  ({forward}`AbstractMeasure.amiceTransform_extendCoefficients_of_finite`,
  {forward}`AbstractMeasure.amiceTransform_extendCoefficients_algebraMap`). For
  $`\mathbb{Z}_p \subseteq \mathbb{Q}_p` this is the compatibility of Mathlib's integral Amice
  equivalence {name}`AbstractMeasure.amiceTransformEquiv` with extension to $`\mathbb{Q}_p`
  ({forward}`AbstractMeasure.amiceTransform_extendCoefficients_coe_ringHom`);
* a $`\mathbb{Q}_p`-valued measure has operator norm at most $`1` exactly when it is the unique
  extension of a $`\mathbb{Z}_p`-valued measure
  ({forward}`AbstractMeasure.existsUnique_integral_iff_norm_le_one`), and exactly when its Amice
  transform has coefficients in $`\mathbb{Z}_p`
  ({forward}`AbstractMeasure.norm_toCLMEquiv_le_one_iff_exists_amiceTransform_eq_map`).

The first characterisation is the case $`j : \mathbb{Z}_p \to \mathbb{Q}_p` of
{name}`AbstractMeasure.existsUnique_apply_comp_eq_iff_norm_le_one`: a measure of norm at most $`1`
sends $`\mathbb{Z}_p`-valued test functions, of norm at most $`1`, into $`\mathbb{Z}_p`. The second
combines it with Mahler duality, which computes the operator norm as the supremum of the norms of
the moments.

## References

* J. Rodrigues Jacinto and C. Williams,
  [_An introduction to p-adic L-functions_](https://doi.org/10.2140/ent.2025.4.101),
  Essential Number Theory *4* (2025), no. 1, 101–216, §3, Remark 3.28.
* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.3 and §II.2.
-/

public section

open scoped AbstractMeasure PowerSeries

variable {p : ℕ} [Fact p.Prime]

namespace AbstractMeasure

/-- Extension of coefficients along a continuous $`\mathbb{Z}_p`-algebra map {lean}`j` into the
closed unit ball applies {lean}`j` to the coefficients of the Amice transform. -/
@[simp]
theorem amiceTransform_extendCoefficients {O K : Type*} [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Algebra ℤ_[p] K] [ContinuousSMul ℤ_[p] K]
    (j : O →ₐ[ℤ_[p]] K) (hjc : Continuous j) (hj : ∀ a, ‖j a‖ ≤ 1) (μ : D(ℤ_[p], O)) :
    (extendCoefficients (j : O →+* K) hj μ).amiceTransform =
      PowerSeries.map (j : O →+* K) μ.amiceTransform := by
  ext n
  simp only [coeff_amiceTransform, PowerSeries.coeff_map]
  rw [← extendCoefficients_apply_comp (j : O →+* K) μ hj hjc]
  congr 1
  ext x
  simp

/-- For a finite Hausdorff topological $`\mathbb{Z}_p`-algebra {lean}`O` with continuous
$`\mathbb{Z}_p`-action and a $`\mathbb{Z}_p`-algebra homomorphism {lean}`j : O →ₐ[ℤ_[p]] K` into the
closed unit ball of a complete ultrametric $`\mathbb{Z}_p`-field {lean}`K` with
{lean}`[ContinuousSMul ℤ_[p] K]`, extending $`\nu \in D(\mathbb{Z}_p, O)` along {lean}`j` maps its
Amice transform by {lean}`PowerSeries.map (j : O →+* K)`; no separate {lean}`Continuous j`
hypothesis is needed because $`\mathbb{Z}_p`-linearity and {lean}`[ContinuousSMul ℤ_[p] K]` make
{lean}`j` automatically continuous. -/
@[simp]
theorem amiceTransform_extendCoefficients_of_finite {O K : Type*}
    [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Finite ℤ_[p] O]
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Algebra ℤ_[p] K] [ContinuousSMul ℤ_[p] K]
    (j : O →ₐ[ℤ_[p]] K) (hj : ∀ a, ‖j a‖ ≤ 1) (ν : D(ℤ_[p], O)) :
    (extendCoefficients (j : O →+* K) hj ν).amiceTransform =
      PowerSeries.map (j : O →+* K) ν.amiceTransform :=
  amiceTransform_extendCoefficients j j.toLinearMap.continuous_of_finite_of_compactSpace hj ν

/-- For a finite Hausdorff topological $`\mathbb{Z}_p`-algebra {lean}`O` with continuous
$`\mathbb{Z}_p`-action in a scalar tower $`\mathbb{Z}_p \to O \to K` over a complete ultrametric
$`\mathbb{Z}_p`-field {lean}`K` with {lean}`[ContinuousSMul ℤ_[p] K]`, extending
$`\nu \in D(\mathbb{Z}_p, O)` along {lean}`algebraMap O K` into the closed unit ball maps its Amice
transform by {lean}`PowerSeries.map (algebraMap O K)`. -/
@[simp]
theorem amiceTransform_extendCoefficients_algebraMap {O K : Type*}
    [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Finite ℤ_[p] O]
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Algebra ℤ_[p] K] [ContinuousSMul ℤ_[p] K] [Algebra O K] [IsScalarTower ℤ_[p] O K]
    (hj : ∀ a, ‖algebraMap O K a‖ ≤ 1) (ν : D(ℤ_[p], O)) :
    (extendCoefficients (algebraMap O K) hj ν).amiceTransform =
      PowerSeries.map (algebraMap O K) ν.amiceTransform :=
  amiceTransform_extendCoefficients_of_finite (IsScalarTower.toAlgHom ℤ_[p] O K) hj ν

/-- Extension of coefficients from $`\mathbb{Z}_p` to $`\mathbb{Q}_p` applies the inclusion to the
coefficients of the Amice transform. -/
@[simp]
theorem amiceTransform_extendCoefficients_coe_ringHom (μ : D(ℤ_[p], ℤ_[p])) :
    (extendCoefficients PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one μ).amiceTransform =
      PowerSeries.map PadicInt.Coe.ringHom μ.amiceTransform := by
  have hjc : Continuous (Algebra.ofId ℤ_[p] ℚ_[p]) := by
    rw [← RingHom.coe_coe, Algebra.toRingHom_ofId, PadicInt.algebraMap_eq_coe_ringHom]
    exact PadicInt.isEmbedding_coe_ringHom.continuous
  simpa only [Algebra.toRingHom_ofId, PadicInt.algebraMap_eq_coe_ringHom] using
    amiceTransform_extendCoefficients (Algebra.ofId ℤ_[p] ℚ_[p]) hjc
      (by simpa using PadicInt.norm_le_one) μ

/-- *The integral dual unit ball.* A $`\mathbb{Q}_p`-valued measure on $`\mathbb{Z}_p` has operator
norm at most $`1` exactly when there is a unique $`\mathbb{Z}_p`-valued measure $`\mu` with
$`\nu (f) = \mu (f)` for every $`\mathbb{Z}_p`-valued test function $`f`. -/
theorem existsUnique_integral_iff_norm_le_one (ν : D(ℤ_[p], ℚ_[p])) :
    (∃! μ : D(ℤ_[p], ℤ_[p]), ∀ f : C(ℤ_[p], ℤ_[p]),
      ν ((⟨fun x : ℤ_[p] ↦ (x : ℚ_[p]), continuous_subtypeVal⟩ : C(ℤ_[p], ℚ_[p])).comp f) =
        (μ f : ℚ_[p])) ↔ ‖toCLMEquiv ν‖ ≤ 1 :=
  -- The test map `fun x ↦ (x : ℚ_[p])` in the statement is `PadicInt.Coe.ringHom` by definition.
  existsUnique_apply_comp_eq_iff_norm_le_one PadicInt.norm_coe_ringHom_le_one
    PadicInt.isEmbedding_coe_ringHom TauCeti.range_padicInt_coe_ringHom.superset ν

/-- A $`\mathbb{Q}_p`-valued measure on $`\mathbb{Z}_p` has operator norm at most $`1` exactly when
its Amice transform has coefficients in $`\mathbb{Z}_p`. -/
theorem norm_toCLMEquiv_le_one_iff_exists_amiceTransform_eq_map (ν : D(ℤ_[p], ℚ_[p])) :
    ‖toCLMEquiv ν‖ ≤ 1 ↔
      ∃ F : ℤ_[p]⟦X⟧, ν.amiceTransform = PowerSeries.map PadicInt.Coe.ringHom F := by
  refine ⟨fun hν ↦ ?_, fun ⟨F, hF⟩ ↦ ?_⟩
  · obtain ⟨μ, rfl⟩ := (mem_range_extendCoefficients_iff PadicInt.norm_coe_ringHom_le_one
      PadicInt.isEmbedding_coe_ringHom TauCeti.range_padicInt_coe_ringHom.superset).mpr hν
    exact ⟨μ.amiceTransform, amiceTransform_extendCoefficients_coe_ringHom μ⟩
  · rw [norm_toCLMEquiv_le_iff_forall_norm_coeff_le, hF]
    intro n
    simpa using (F.coeff n).norm_le_one

/-! The checks of the integral dual unit ball: the zero measure and the Dirac measures are integral,
while $`p^{-1} \delta_0` is not. -/

example : ‖toCLMEquiv (0 : D(ℤ_[p], ℚ_[p]))‖ ≤ 1 := by
  simp

example (x : ℤ_[p]) : ‖toCLMEquiv (dirac ℚ_[p] x)‖ ≤ 1 :=
  (TauCeti.AbstractMeasure.norm_dirac x).le

example : ¬ ∃! μ : D(ℤ_[p], ℤ_[p]), ∀ f : C(ℤ_[p], ℤ_[p]),
    ((p : ℚ_[p])⁻¹ • dirac ℚ_[p] (0 : ℤ_[p]))
        ((⟨fun x : ℤ_[p] ↦ (x : ℚ_[p]), continuous_subtypeVal⟩ : C(ℤ_[p], ℚ_[p])).comp f) =
      (μ f : ℚ_[p]) := by
  rw [existsUnique_integral_iff_norm_le_one]
  simp only [map_smul, norm_smul, TauCeti.AbstractMeasure.norm_dirac, norm_inv, Padic.norm_p,
    mul_one, inv_inv, not_le]
  exact_mod_cast (Fact.out : p.Prime).one_lt

end AbstractMeasure
