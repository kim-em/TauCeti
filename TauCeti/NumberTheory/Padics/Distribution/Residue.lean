/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Convolution
public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic.Residue
public import TauCeti.NumberTheory.Padics.Distribution.Mul.Coord
public import TauCeti.NumberTheory.Padics.Measure.Residue
public import TauCeti.NumberTheory.Padics.Distribution.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting locally analytic distributions to residue classes

For $`n : \mathbb{N}` and $`a \in \operatorname{ZMod}(p^n)`, the indicator of the residue class
$`a + p^n\mathbb{Z}_p` is locally analytic, so a locally analytic distribution $`\mu` on
$`\mathbb{Z}_p` restricts to it: $`(\operatorname{Res}_a \mu)(f) = \mu(1_{a + p^n\mathbb{Z}_p} f)`.
This restriction {forward}`TauCeti.LocallyAnalyticDistribution.restrictResidue` is the transpose of
the restriction {name}`TauCeti.LocallyAnalytic.restrictResidue` of locally analytic functions.

As for measures, the restrictions at a fixed depth are orthogonal idempotents adding up to the
identity. Restriction bounds the stage seminorm of level $`h` by the stage seminorm of level
$`\max(h, n)`, so it does not increase the stage seminorms of level at least $`n`. Restriction
extends the restriction of measures {name}`AbstractMeasure.restrictResidue`
({forward (full := TauCeti.LocallyAnalyticDistribution.restrictResidue_ofMeasure)}`restrictResidue_ofMeasure`)
and keeps exactly the point masses in the class
({forward (full := TauCeti.LocallyAnalyticDistribution.restrictResidue_dirac)}`restrictResidue_dirac`).
Multiplication by the coordinate acts disc by disc, so it commutes with restriction
({forward (full := TauCeti.LocallyAnalyticDistribution.mulCoord_restrictResidue)}`mulCoord_restrictResidue`);
the corresponding statements on stages and functions are in
{module}`TauCeti.NumberTheory.Padics.Distribution.Mul.Coord`.

## Main definitions

* {forward}`TauCeti.LocallyAnalyticDistribution.restrictResidue` applied to $`n` and $`a`:
  restriction of distributions, $`(\operatorname{Res}_a \mu)(f) = \mu(1_{a + p^n\mathbb{Z}_p} f)`.

## Main results

* {forward}`TauCeti.LocallyAnalyticDistribution.stage_restrictResidue_of_le`: on a stage of level
  $`h \ge n`, restriction is the coordinate projection.
* {forward}`TauCeti.LocallyAnalyticDistribution.stageSeminorm_restrictResidue_le`: restriction
  bounds the stage seminorm of level $`h` by that of level $`\max(h, n)`.
* {forward}`TauCeti.LocallyAnalyticDistribution.continuous_restrictResidue`: restriction is
  continuous.
* {forward}`TauCeti.LocallyAnalyticDistribution.restrictResidue_comp`,
  {forward}`TauCeti.LocallyAnalyticDistribution.sum_restrictResidue`: the restrictions at depth $`n`
  are orthogonal idempotents with sum the identity.
* {forward}`TauCeti.LocallyAnalyticDistribution.restrictResidue_dirac`,
  {forward}`TauCeti.LocallyAnalyticDistribution.restrictResidue_ofMeasure`: compatibility with point
  masses and with the restriction of measures.
* {forward}`TauCeti.LocallyAnalyticDistribution.mulCoord_restrictResidue`: multiplication by $`x`
  commutes with restriction to residue classes.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §II.4.
-/

public section

open ZeroAtInftyContinuousMap

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
  (n : ℕ) (a : ZMod (p ^ n))

/-- Restriction of a locally analytic distribution to the residue class $`a + p^n\mathbb{Z}_p`:
$`(\operatorname{Res}_a \mu)(f) = \mu(1_{a + p^n\mathbb{Z}_p} f)`. -/
noncomputable def restrictResidue :
    LocallyAnalyticDistribution p K →ₗ[K] LocallyAnalyticDistribution p K :=
  dualMap (LocallyAnalytic.restrictResidue K n a) (fun _ ↦ AnalyticStage.restrictResidue K n a)
    (LocallyAnalytic.restrictResidue_ofStage K n a)

/-- The restriction $`\operatorname{Res}_a \mu` takes the value $`\mu(1_{a + p^n\mathbb{Z}_p} f)` on
{lean}`f`. -/
@[simp]
theorem coe_restrictResidue_apply (μ : LocallyAnalyticDistribution p K)
    (f : LocallyAnalytic p K K) :
    (restrictResidue n a μ : Module.Dual K (LocallyAnalytic p K K)) f =
      (μ : Module.Dual K (LocallyAnalytic p K K)) (LocallyAnalytic.restrictResidue K n a f) :=
  coe_dualMap_apply μ f

/-- The restriction of $`\operatorname{Res}_a \mu` to the stage of level {lean}`h` is the
restriction of {lean}`μ` to the stage of level {lean}`max h n` composed with the restriction of
coefficient vectors. -/
@[simp]
theorem stage_restrictResidue (h : ℕ) (μ : LocallyAnalyticDistribution p K) :
    stage h (restrictResidue n a μ) = stage (max h n) μ ∘L AnalyticStage.restrictResidue K n a :=
  stage_dualMap h μ

/-- On a stage of level $`h \ge n`, the restriction of $`\operatorname{Res}_a \mu` is the
restriction of {lean}`μ` composed with the projection onto the discs of the classes in
$`a + p^n\mathbb{Z}_p`. -/
theorem stage_restrictResidue_of_le {h : ℕ} (hnh : n ≤ h) (μ : LocallyAnalyticDistribution p K) :
    stage h (restrictResidue n a μ) =
      stage h μ ∘L
        indicatorCLM K (Prod.fst ⁻¹' {b : ZMod (p ^ h) | (ZMod.cast b : ZMod (p ^ n)) = a}) := by
  ext c
  simp [AnalyticStage.restrictResidue_of_le K n a hnh]

/-- Restriction to a residue class is continuous for the projective-limit topology. -/
@[fun_prop]
theorem continuous_restrictResidue : Continuous (restrictResidue (p := p) (K := K) n a) :=
  continuous_dualMap

/-- Restriction to a residue class modulo $`p^n` bounds the stage seminorm of level {lean}`h` by the
stage seminorm of level {lean}`max h n`. -/
theorem stageSeminorm_restrictResidue_le (h : ℕ) (μ : LocallyAnalyticDistribution p K) :
    stageSeminorm h (restrictResidue n a μ) ≤ stageSeminorm (max h n) μ :=
  (stageSeminorm_dualMap_le h μ).trans
    (mul_le_of_le_one_left (apply_nonneg _ _) (opNorm_restrictResidue_le_one n a))

/-- The restrictions to the residue classes modulo $`p^n` are orthogonal idempotents. -/
theorem restrictResidue_comp (b : ZMod (p ^ n)) (μ : LocallyAnalyticDistribution p K) :
    restrictResidue n a (restrictResidue n b μ) =
      if a = b then restrictResidue n a μ else 0 := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  by_cases hab : a = b
  · subst hab
    simp
  · simp [LocallyAnalytic.restrictResidue_comp, hab, Ne.symm hab]

/-- Restricting twice to the same residue class is restricting once. -/
@[simp]
theorem restrictResidue_idem (μ : LocallyAnalyticDistribution p K) :
    restrictResidue n a (restrictResidue n a μ) = restrictResidue n a μ := by
  simp [restrictResidue_comp]

/-- A distribution is the sum of its restrictions to the residue classes modulo $`p^n`. -/
@[simp]
theorem sum_restrictResidue (μ : LocallyAnalyticDistribution p K) :
    ∑ a : ZMod (p ^ n), restrictResidue n a μ = μ := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  rw [Submodule.coe_sum, LinearMap.sum_apply]
  simp only [coe_restrictResidue_apply, ← map_sum, LocallyAnalytic.sum_restrictResidue]

/-- Modulo $`p^0 = 1` there is a single residue class, so restriction is the identity. -/
@[simp]
theorem restrictResidue_zero_depth (a : ZMod (p ^ 0)) (μ : LocallyAnalyticDistribution p K) :
    restrictResidue 0 a μ = μ :=
  Subtype.ext <| LinearMap.ext fun f ↦ by simp

/-- On the distribution of a measure, restriction to a residue class is the restriction of the
measure. -/
@[simp]
theorem restrictResidue_ofMeasure (μ : AbstractMeasure ℤ_[p] K K) :
    restrictResidue n a (ofMeasure μ) = ofMeasure (AbstractMeasure.restrictResidue n a μ) := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  rw [coe_restrictResidue_apply, coe_ofMeasure_apply, coe_ofMeasure_apply,
    AbstractMeasure.restrictResidue_apply]
  congr 1
  ext x
  simp [ContinuousMap.fiberIndicator_apply]

/-- Restriction to a residue class keeps exactly the point masses in the class. -/
@[simp]
theorem restrictResidue_dirac (x : ℤ_[p]) :
    restrictResidue n a (dirac (K := K) x) = if PadicInt.toZModPow n x = a then dirac x else 0 := by
  rw [← ofMeasure_dirac, restrictResidue_ofMeasure, AbstractMeasure.restrictResidue_dirac]
  split_ifs <;> simp

/-- Multiplication by the coordinate commutes with restriction to a residue class. -/
theorem mulCoord_restrictResidue (μ : LocallyAnalyticDistribution p K) :
    mulCoord (restrictResidue n a μ) = restrictResidue n a (mulCoord μ) :=
  Subtype.ext <| LinearMap.ext fun f ↦ by
    simp [LocallyAnalytic.mulCoord_restrictResidue]

end LocallyAnalyticDistribution

end TauCeti
