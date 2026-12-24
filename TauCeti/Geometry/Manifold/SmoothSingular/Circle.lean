/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The period of the angular form on the standard loop of the circle

The standard loop $`t \mapsto \exp(2\pi i t)` of the circle, read as a smooth singular $`1`-simplex
({forward}`TauCeti.circleLoopSimplex`), is an integral smooth singular $`1`-cycle: its two faces are
the same vertex. Its class
{forward}`TauCeti.circleLoopClass` $`\in H_1^{\mathrm{sm}}(S^1; \mathbb{Z})` pairs with the de Rham
class of the angular form $`d\theta` to $`2\pi`
({forward}`TauCeti.deRhamCohomology.smoothHomologyPeriod_mk_circleAngularClosedForm_circleLoopClass`),
so the pairing {name}`TauCeti.deRhamCohomology.smoothHomologyPeriod` of de Rham cohomology with
integral smooth singular homology is not trivial. By compatibility of periods
({name}`TauCeti.closedFormHomologyPeriod_homologyMap_ι`),
{forward_lean (ns := TauCeti.deRhamCohomology)}`TauCeti.closedFormHomologyPeriod circleAngularClosedForm`
on continuous homology evaluates to $`2\pi` on the image of {forward}`TauCeti.circleLoopClass` under
{lean}`SSet.homologyMap (TauCeti.smoothSingularSubcomplex (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))) Circle).ι (ModuleCat.of ℤ ℤ) 1`,
so the inclusion of smooth singular chains into continuous singular chains induces a nonzero map
on $`H_1(S^1; \mathbb{Z})`
({forward}`TauCeti.homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero`).

## Main definitions

* {forward}`TauCeti.circleLoopSimplex`, {forward}`TauCeti.circleLoopClass`: the standard loop of the
  circle as a smooth singular $`1`-simplex and its class in $`H_1^{\mathrm{sm}}(S^1; \mathbb{Z})`.

## Main results

* {forward}`TauCeti.d_ιChainComplex_circleLoopSimplex`: the standard loop is a cycle.
* {forward}`TauCeti.deRhamCohomology.smoothHomologyPeriod_mk_circleAngularClosedForm_circleLoopClass`:
  the period of $`d\theta` on the standard loop of the circle is $`2\pi`.
* {forward}`TauCeti.homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero`: the inclusion of
  smooth singular chains into continuous singular chains is nonzero on $`H_1(S^1; \mathbb{Z})`.
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti

/-- The standard loop $`t \mapsto \exp(2\pi i t)` of the circle, as a smooth singular $`1`-simplex.
-/
def circleLoopSimplex : SmoothSimplex (𝓡 1) Circle 1 :=
  SmoothSimplex.ofCurve contMDiff_circleExp_two_pi_mul

/-- The standard loop of the circle is the smooth $`1`-simplex of the curve
$`t \mapsto \exp(2\pi i t)`. -/
theorem circleLoopSimplex_eq_ofCurve :
    circleLoopSimplex = SmoothSimplex.ofCurve contMDiff_circleExp_two_pi_mul :=
  (rfl)

/-- Read on $`\Delta^1`, the standard loop of the circle evaluates $`t \mapsto \exp(2\pi i t)` at
the unique coordinate. -/
@[simp]
theorem toContinuousMap_circleLoopSimplex_apply (x : fullSimplex 1) :
    circleLoopSimplex.toContinuousMap x = Circle.exp (2 * Real.pi * x.val 0) :=
  SmoothSimplex.toContinuousMap_ofCurve_apply _ x

/-- The standard loop of the circle is an integral smooth singular $`1`-cycle: its two faces are
the same vertex $`1`. -/
theorem d_ιChainComplex_circleLoopSimplex :
    (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex (ModuleCat.of ℤ ℤ)).d 1 0).hom
      (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).ιChainComplex
        (R := ModuleCat.of ℤ ℤ) circleLoopSimplex).hom 1) = 0 := by
  rw [← ConcreteCategory.comp_apply, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_two, circleLoopSimplex_eq_ofCurve]

/-- The homology class in $`H_1^{\mathrm{sm}}(S^1; \mathbb{Z})` of the standard loop
$`t \mapsto \exp(2\pi i t)`. -/
def circleLoopClass :
    ((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homology 1 :=
  (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ 1).hom
    (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex
      (ModuleCat.of ℤ ℤ)).moduleCatCyclesMk _ 0 (ChainComplex.next_nat_succ 0)
        d_ιChainComplex_circleLoopSimplex)

/-- The class of the standard loop of the circle is the homology class of the cycle
{name}`circleLoopSimplex`. -/
theorem circleLoopClass_eq_homologyπ :
    circleLoopClass =
      (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex
        (ModuleCat.of ℤ ℤ)).homologyπ 1).hom
        (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex
          (ModuleCat.of ℤ ℤ)).moduleCatCyclesMk _ 0 (ChainComplex.next_nat_succ 0)
            d_ιChainComplex_circleLoopSimplex) :=
  (rfl)

/-- *The period of $`d\theta` on the standard loop of the circle is $`2\pi`.* In particular the
pairing of de Rham cohomology with integral smooth singular homology is nonzero on the circle. -/
theorem deRhamCohomology.smoothHomologyPeriod_mk_circleAngularClosedForm_circleLoopClass :
    deRhamCohomology.smoothHomologyPeriod (deRhamCohomology.mk (𝓡 1) 1 circleAngularClosedForm)
      circleLoopClass = 2 * Real.pi := by
  rw [circleLoopClass_eq_homologyπ, deRhamCohomology.smoothHomologyPeriod_mk,
    LinearMap.toAddMonoidHom_coe, smoothHomologyPeriodHom_homologyπ
      (circleAngularClosedForm.val.isSmoothForm.of_le (by simp))
      ((mem_closedForms _ _).mp circleAngularClosedForm.property),
    HomologicalComplex.iCycles_moduleCatCyclesMk, integrationCochain_ιChainComplex]
  simpa [circleLoopSimplex_eq_ofCurve, SmoothSimplex.integral_ofCurve] using
    pathIntegral_circleAngularForm_circleExp_two_pi_mul

/-- On {name}`Circle`, the inclusion of smooth singular chains into continuous singular chains is
nonzero on $`H_1(\operatorname{Circle}; \mathbb{Z})`: by compatibility with the smooth period
({name}`closedFormHomologyPeriod_homologyMap_ι`),
{lean}`closedFormHomologyPeriod circleAngularClosedForm` evaluates to $`2\pi \ne 0` on the image of
{name}`circleLoopClass` under
{lean}`SSet.homologyMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ) 1`. -/
theorem homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero :
    SSet.homologyMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ) 1 ≠ 0 := by
  intro hzero
  have hper :
      closedFormHomologyPeriod circleAngularClosedForm
          ((SSet.homologyMap (smoothSingularSubcomplex (𝓡 1) Circle).ι
            (ModuleCat.of ℤ ℤ) 1).hom circleLoopClass) = 0 := by
    rw [hzero, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact map_zero (closedFormHomologyPeriod circleAngularClosedForm)
  rw [closedFormHomologyPeriod_homologyMap_ι, ← LinearMap.toAddMonoidHom_coe,
    ← deRhamCohomology.smoothHomologyPeriod_mk,
    deRhamCohomology.smoothHomologyPeriod_mk_circleAngularClosedForm_circleLoopClass] at hper
  linarith [Real.pi_pos]

end TauCeti
