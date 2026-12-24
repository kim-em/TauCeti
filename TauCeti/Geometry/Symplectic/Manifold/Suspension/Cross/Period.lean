/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Homology
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Manifold.SmoothSingular.Torus
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Basic
import TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass
import scripts.DocRoles

set_option doc.verso true

/-!
# Periods of the suspension forms on the cross summand

Let $`\varphi` be a diffeomorphism of a Hausdorff $`\sigma`-compact smooth manifold $`M`, modelled
on a finite-dimensional space, preserving a closed two-form $`\sigma`. Let $`Y_{\varphi}` be its
smooth mapping torus and let $`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry
$`\Omega = ds \land dt + \omega_v`, where $`\omega_v` is the fiber form $`\sigma_v` pulled back
along the projection $`X_{\varphi} \to Y_{\varphi}`
({name}`TauCeti.SmoothMappingTorus.suspensionForm`).

The second integral singular homology of $`X_{\varphi}` contains the cross summand
$`[S^1_s] \times H_1(Y_{\varphi}; \mathbb{Z})`, the cross products of the class of the circle with
the first homology classes of the mapping torus. Classes of this summand include the classes of the
orbit tori $`(\mathbb{R} / \mathbb{Z}) \times \gamma` over closed orbits $`\gamma` of the suspension
flow ({name}`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass`).

When $`\sigma` is closed, $`\Omega`, $`ds \land dt` and $`\omega_v` are bundled as closed forms
({forward}`TauCeti.SmoothMappingTorus.suspensionClosedForm`,
{forward}`TauCeti.SmoothMappingTorus.wedgeTimeForm` and
{forward}`TauCeti.SmoothMappingTorus.verticalForm`), and $`\Omega = ds \land dt + \omega_v` holds
among closed forms ({forward}`TauCeti.SmoothMappingTorus.suspensionClosedForm_eq_add`).

This file proves that $`\omega_v` has zero period on the cross summand: for every class $`\alpha` of
positive degree of the circle and every class $`a` of $`Y_{\varphi}` of complementary degree, the
period of the closed form $`\omega_v` on $`\alpha \times a` vanishes
({forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero)}`SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero`).
Since $`\omega_v` is pulled back from $`Y_{\varphi}`, its period on $`\alpha \times a` is the period
of $`\sigma_v` on the image of $`\alpha \times a` under the projection
$`X_{\varphi} \to Y_{\varphi}`, which is zero because $`\alpha` has positive degree
({name}`TauCeti.closedFormHomologyPeriod_mpullback_snd_singularHomologyCrossBilinear_eq_zero`).
Consequently, on the cross summand the period of $`\Omega` is the period of $`ds \land dt`
({forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear)}`SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear`).

On the cross product $`[S^1_s] \times c` of the circuit class of the circle with a class
$`c \in H_1(Y_{\varphi}; \mathbb{Z})`, this period is the time period $`N(c) = \int_c dt`
({forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass)}`closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass`).
Indeed $`ds \land dt` is pulled back from the torus $`(\mathbb{R} / \mathbb{Z})^2` along
$`id \times p`, for the projection $`p : Y_{\varphi} \to \mathbb{R} / \mathbb{Z}`, the map
$`id \times p` carries $`[S^1_s] \times c` to $`[S^1_s] \times p_* c`, and $`p_* c` is $`N(c)` times
the circuit class ({name}`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_firstHomologyAddEquiv`),
while $`ds \land dt` integrates to $`1` over the torus.

On the class $`[S^1_s] \times [\gamma]` of the orbit torus over the closed orbit $`\gamma` of a
periodic point of period $`d`, the period of $`\Omega` is $`d`
({forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass)}`SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass`),
and the period of $`\omega_v` is $`0`. This is the specialization of the period formula above to
$`c = [\gamma]`, whose time period is $`d`
({name}`TauCeti.SmoothMappingTorus.timePeriodHom_closedOrbitHomologyClass`). Since traversing a
closed orbit $`k` times gives the class of the periodic point of period $`k d`, the $`k`-fold orbit
torus has $`\Omega`-period $`k d`.

These are the homological input for compact pseudoholomorphic curves in $`X_{\varphi}` whose class
lies in the cross summand: once the vertical area $`\int_C u^* \omega_v` of such a curve
$`u : C \to X_{\varphi}` is identified with the period of $`\omega_v` on its class, it vanishes, and
the classification of curves of zero vertical area as orbit tori applies
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.Leaf")}`TauCeti.SmoothMappingTorus.range_eq_range_orbitTorus_of_integralTopForm_eq_zero`).

No compactness of $`M` and no nondegeneracy of $`\sigma` is needed.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.wedgeTimeForm` applied to φ: the closed form $`ds \land dt`
  on $`X_{\varphi}`.
* {name}`TauCeti.SmoothMappingTorus.verticalForm` applied to hσc: the closed form $`\omega_v` on
  $`X_{\varphi}`.
* {name}`TauCeti.SmoothMappingTorus.suspensionClosedForm` applied to hσc: the closed form $`\Omega`
  on $`X_{\varphi}`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.suspensionClosedForm_eq_add`:
  $`\Omega = ds \land dt + \omega_v` as closed forms.
* {forward}`TauCeti.SmoothMappingTorus.wedgeTimeForm_eq_mpullback_prodMap`: $`ds \land dt` is pulled
  back from the torus $`(\mathbb{R} / \mathbb{Z})^2` along $`id \times p`.
* {forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero)}`SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero`:
  $`\omega_v` has zero period on every cross product with a positive-degree class of the circle.
* {forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear)}`SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear`:
  on such cross products the periods of $`\Omega` and of $`ds \land dt` agree.
* {forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass)}`closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass`,
  {forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear_fundamentalClass)}`closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear_fundamentalClass`:
  on $`[S^1_s] \times c` the periods of $`ds \land dt` and of $`\Omega` are the time period of $`c`.
* {forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass)}`SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass`:
  the class of the orbit torus over a closed orbit of period $`d` has $`\Omega`-period $`d`.
* {forward (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_orbitTorusHomologyClass_eq_zero)}`SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_orbitTorusHomologyClass_eq_zero`:
  it has $`\omega_v`-period $`0`.

## References

* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2.
* Eleny-Nicoleta Ionel and Thomas H. Parker, _Gromov invariants and symplectic maps_,
  Mathematische Annalen 314 (1999), 127–158.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

variable (φ) in
/-- The form $`ds \land dt` on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, the wedge of the
time forms of the circle and of the mapping torus pulled back to the product, as a closed form. -/
def wedgeTimeForm :
    closedForms (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) 2 :=
  ⟨SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
      (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)),
    SmoothForm.wedge_mpullback_fst_snd_mem_closedForms (AddCircle.isClosed_timeForm 1)
      (isClosed_timeForm φ)⟩

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
/-- The closed form $`ds \land dt` is the wedge of the pulled back time forms. -/
@[simp]
theorem coe_wedgeTimeForm :
    (wedgeTimeForm φ).val = SmoothForm.wedge
      (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
      (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) :=
  (rfl)

variable (hσ) in
/-- The vertical form $`\omega_v` on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` of a closed
{lean}`φ`-invariant two-form {lean}`σ`: the fiber form $`\sigma_v` pulled back along the projection
to the mapping torus, as a closed form. -/
def verticalForm (hσc : σ.IsClosed) :
    closedForms (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) 2 :=
  closedForms.mpullback Prod.snd contMDiff_snd 2
    ⟨fiberForm φ σ hσ,
      (mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 (isClosed_fiberForm_iff.2 hσc))⟩

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
/-- The vertical form is the fiber form pulled back along the projection to the mapping torus. -/
@[simp]
theorem coe_verticalForm (hσc : σ.IsClosed) :
    (verticalForm hσ hσc).val = SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ) :=
  closedForms.coe_mpullback _ _ _ _

variable (hσ) in
/-- The suspension form $`\Omega = ds \land dt + \omega_v` on
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` of a closed {lean}`φ`-invariant two-form {lean}`σ`,
as a closed form. -/
def suspensionClosedForm (hσc : σ.IsClosed) :
    closedForms (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) 2 :=
  ⟨suspensionForm φ σ hσ,
    (mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 (isClosed_suspensionForm_iff.2 hσc))⟩

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
/-- The closed form $`\Omega` is the suspension form. -/
@[simp]
theorem coe_suspensionClosedForm (hσc : σ.IsClosed) :
    (suspensionClosedForm hσ hσc).val = suspensionForm φ σ hσ :=
  (rfl)

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
/-- The closed form $`\Omega` splits as $`ds \land dt + \omega_v`. -/
theorem suspensionClosedForm_eq_add (hσc : σ.IsClosed) :
    suspensionClosedForm hσ hσc = wedgeTimeForm φ + verticalForm hσ hσc :=
  Subtype.ext (by rw [Submodule.coe_add, coe_verticalForm, coe_suspensionClosedForm,
    coe_wedgeTimeForm, suspensionForm_def])

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
variable (φ) in
/-- The form $`ds \land dt` on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` is the area form
$`ds \land dt` of the torus $`(\mathbb{R} / \mathbb{Z})^2` pulled back along $`id \times p`, for the
projection $`p : Y_{\varphi} \to \mathbb{R} / \mathbb{Z}`. -/
theorem wedgeTimeForm_eq_mpullback_prodMap :
    wedgeTimeForm φ = closedForms.mpullback (Prod.map id (proj φ))
      (contMDiff_id.prodMap (contMDiff_proj φ)) 2 (AddCircle.wedgeTimeForm 1 1) := by
  have h := SmoothForm.mpullback_prodMap_wedge_mpullback_fst_snd
    (contMDiff_id (I := 𝓘(ℝ)) (M := UnitAddCircle)) (contMDiff_proj φ)
    (AddCircle.timeForm 1) (AddCircle.timeForm 1)
  rw [SmoothForm.mpullback_id, LinearMap.id_apply, ← timeForm_def] at h
  exact Subtype.ext (by
    rw [coe_wedgeTimeForm, closedForms.coe_mpullback, AddCircle.coe_wedgeTimeForm]; exact h.symm)

/-- *The vertical form has zero period on the cross summand.* For a class {lean}`α` of positive
degree of the circle $`\mathbb{R} / \mathbb{Z}`, such as its fundamental class, and any class
{lean}`a` of the mapping torus of complementary degree, the period of $`\omega_v` on the cross
product $`\alpha \times a` vanishes. -/
@[simp]
theorem closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero
    (hσc : σ.IsClosed)
    {p q : ℕ} (h : p + q = 2) (hp : p ≠ 0)
    (α : ((singularChains ℤ).obj (TopCat.of UnitAddCircle)).homology p)
    (a : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology q) :
    closedFormHomologyPeriod (verticalForm hσ hσc)
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) p q 2 h α a) = 0 :=
  closedFormHomologyPeriod_mpullback_snd_singularHomologyCrossBilinear_eq_zero h hp _ α a

/-- *On the cross summand, the periods of $`\Omega` are those of $`ds \land dt`.* For a class
{lean}`α` of positive degree of the circle and a class {lean}`a` of the mapping torus of
complementary degree, the periods of $`\Omega = ds \land dt + \omega_v` and of $`ds \land dt` on the
cross product $`\alpha \times a` agree. -/
theorem closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear
    (hσc : σ.IsClosed) {p q : ℕ} (h : p + q = 2) (hp : p ≠ 0)
    (α : ((singularChains ℤ).obj (TopCat.of UnitAddCircle)).homology p)
    (a : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology q) :
    closedFormHomologyPeriod (suspensionClosedForm hσ hσc)
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
          (TopCat.of (SmoothMappingTorus φ)) p q 2 h α a) =
      closedFormHomologyPeriod (wedgeTimeForm φ)
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
          (TopCat.of (SmoothMappingTorus φ)) p q 2 h α a) := by
  rw [suspensionClosedForm_eq_add, closedFormHomologyPeriod_add, AddMonoidHom.add_apply,
    closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero hσc h hp, add_zero]

/-- *The period of $`ds \land dt` on $`[\mathbb{R} / \mathbb{Z}] \times c` is the time period of
{lean}`c`.* For a class $`c \in H_1(Y_{\varphi}; \mathbb{Z})`, the period of $`ds \land dt` on the
cross product $`[\mathbb{R} / \mathbb{Z}] \times c` of the circuit class of the circle with
{lean}`c` is the time period $`N(c) = \int_c dt`. -/
@[simp]
theorem closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    closedFormHomologyPeriod (wedgeTimeForm φ)
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
          (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1) c) =
      timePeriodHom φ c := by
  have hmap : (⟨Prod.map id (proj φ), continuous_id.prodMap (contMDiff_proj φ).continuous⟩ :
      C(UnitAddCircle × SmoothMappingTorus φ, UnitAddCircle × UnitAddCircle)) =
      (ContinuousMap.id UnitAddCircle).prodMap ⟨proj φ, (contMDiff_proj φ).continuous⟩ := rfl
  -- The projection `p` sends `c` to `N(c)` times the circuit class.
  have hc : ContinuousMap.singularHomologyMap ℤ 1 ⟨proj φ, (contMDiff_proj φ).continuous⟩ c =
      intTimePeriodHom φ c • AddCircle.fundamentalClass 1 := by
    rw [intTimePeriodHom_eq_firstHomologyAddEquiv]
    exact AddCircle.eq_firstHomologyAddEquiv_zsmul_fundamentalClass 1 _
  -- The torus form `ds ∧ dt` has period `k` on `[ℝ / ℤ] × k • [ℝ / ℤ]`.
  have hk (k : ℤ) : closedFormHomologyPeriod (AddCircle.wedgeTimeForm 1 1)
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle) (TopCat.of UnitAddCircle)
        1 1 2 rfl (AddCircle.fundamentalClass 1) (k • AddCircle.fundamentalClass 1)) = k := by
    rw [map_zsmul, ← addCircleProdFundamentalClass_def, map_zsmul,
      AddCircle.closedFormHomologyPeriod_wedgeTimeForm_addCircleProdFundamentalClass]
    simp
  rw [wedgeTimeForm_eq_mpullback_prodMap, closedFormHomologyPeriod_mpullback, hmap,
    TopCat.singularHomologyCrossBilinear_naturality_right, hc, hk, intCast_intTimePeriodHom]

/-- *The period of $`\Omega` on $`[\mathbb{R} / \mathbb{Z}] \times c` is the time period of
{lean}`c`.* For a class $`c \in H_1(Y_{\varphi}; \mathbb{Z})`, the period of
$`\Omega = ds \land dt + \omega_v` on the cross product $`[\mathbb{R} / \mathbb{Z}] \times c` is the
time period $`N(c) = \int_c dt`. -/
@[simp]
theorem closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear_fundamentalClass
    (hσc : σ.IsClosed)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    closedFormHomologyPeriod (suspensionClosedForm hσ hσc)
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
          (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1) c) =
      timePeriodHom φ c := by
  rw [closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear hσc rfl
      one_ne_zero,
    closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass]

section OrbitTorus

variable {d : ℕ} {x : M} (hx : Function.IsPeriodicPt φ d x)

/-- *The vertical form has zero period on the class of an orbit torus.* -/
@[simp]
theorem closedFormHomologyPeriod_verticalForm_orbitTorusHomologyClass_eq_zero (hσc : σ.IsClosed) :
    closedFormHomologyPeriod (verticalForm hσ hσc) (orbitTorusHomologyClass hx) = 0 := by
  rw [orbitTorusHomologyClass_def]
  exact closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero hσc rfl
    one_ne_zero _ _

/-- *The period of $`\Omega` on the class of an orbit torus is the period of the orbit.* For a
periodic point {lean}`x` of {lean}`φ` of period {lean}`d`, the period of
$`\Omega = ds \land dt + \omega_v` on the class $`[S^1_s] \times [\gamma]` of the orbit torus over
the closed orbit $`\gamma` of {lean}`x` is {lean}`d`. -/
@[simp]
theorem closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass
    (hσc : σ.IsClosed) :
    closedFormHomologyPeriod (suspensionClosedForm hσ hσc) (orbitTorusHomologyClass hx) = d := by
  rw [orbitTorusHomologyClass_def,
    closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear_fundamentalClass,
    timePeriodHom_closedOrbitHomologyClass]

end OrbitTorus

end TauCeti.SmoothMappingTorus
