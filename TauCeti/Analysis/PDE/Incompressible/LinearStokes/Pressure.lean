/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
public import TauCeti.Analysis.PDE.Incompressible.PressureOperator
import TauCeti.Analysis.PDE.Incompressible.Density
import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Divergence
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Sobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import scripts.DocRoles

set_option doc.verso true

/-!
# The pressure of the linear Stokes system

Let $`E` be a finite-dimensional real inner product space with Lebesgue measure. The weak
formulation {name}`TauCeti.IsLinearStokesSolution` of the linear Stokes system

$`\partial_t u - \nu \Delta u + \nabla p = f + \operatorname{div}(F)`, $`\operatorname{div}(u) = 0`

on $`(a, b) \times E` is tested only against solenoidal fields, which do not see the pressure.
Tested against all test vector fields $`\varphi`, the system reads

$`\frac{d}{dt} \int \langle u, \varphi \rangle = \int \langle f, \varphi \rangle - \int \langle F, \nabla \varphi \rangle - \nu \int \langle \nabla u, \nabla \varphi \rangle + \int \operatorname{div}(\varphi) \cdot p`

weakly in time ({forward}`TauCeti.IsLinearStokesSolutionWithPressure`), where matrices are paired by
the Hilbert–Schmidt inner product. This file shows that every weak solution solves it with the
pressure

$`p = -\Pi F + q`, $`\nabla q = f - \mathbb{P} f`,

where $`\Pi` is the pressure operator {name}`TauCeti.pressureOperator` on $`L^2`,
$`\Pi F = \sum_{j k} R_j R_k F_{j k}`, and $`f - \mathbb{P} f` is the gradient part of the force in
the Helmholtz–Weyl decomposition. With $`\mathbb{P} f` in place of $`f`, the pressure is $`-\Pi F`.
The correction $`q` is chosen separately at each time (it is fixed only up to a constant $`c(t)`),
and no space-time measurable choice of $`q` is constructed here.

The proof tests the weak formulation against $`v = \mathbb{P} \varphi`, which lies in
$`H^1_{\sigma}(E)`. The columns of $`\nabla u` are solenoidal, so
$`\int \langle \nabla u, \nabla \mathbb{P} \varphi \rangle = \int \langle \nabla u, \nabla \varphi \rangle`,
and $`\langle f, \mathbb{P} \varphi \rangle = \langle \mathbb{P} f, \varphi \rangle`. For the force
$`\operatorname{div}(F)`, the identity
$`\mathbb{P} \operatorname{div}(F) = \operatorname{div}(F) + \nabla(\Pi F)` in distributions
({name}`TauCeti.sum_integral_inner_lineDerivOp_lerayProjectionLp`) gives
$`-\int \langle F, \nabla \mathbb{P} \varphi \rangle = -\int \langle F, \nabla \varphi \rangle + \int \operatorname{div}(\varphi) \cdot (-\Pi F)`:
the gradient part $`(1 - \mathbb{P}) \operatorname{div}(F)` of the matrix force is
$`-\nabla(\Pi F)`.

## Main declarations

* {forward}`TauCeti.SolenoidalW1p.divergenceL_apply_eq_of_compLpL_eq`: the functional of
  $`\operatorname{div}(G)` on the Leray projection $`\mathbb{P} \varphi` of a test field is
  $`-\int \langle G, \nabla \varphi \rangle - \int \operatorname{div}(\varphi) \cdot \Pi G`.
* {forward}`TauCeti.IsLinearStokesSolutionWithPressure`: the linear Stokes system with a pressure,
  tested against all test vector fields.
* {forward}`TauCeti.IsLinearStokesSolution.isLinearStokesSolutionWithPressure`: a weak solution
  solves the system with $`\mathbb{P} f` and the pressure $`-\Pi F`.
* {forward}`TauCeti.IsLinearStokesSolution.isLinearStokesSolutionWithPressure_add` and
  {forward}`TauCeti.IsLinearStokesSolution.exists_isLinearStokesSolutionWithPressure_add`: a weak
  solution solves the system with $`f` and the pressure $`-\Pi F + q`,
  $`\nabla q = f - \mathbb{P} f`.
* {forward}`TauCeti.isLinearStokesSolution_iff_isLinearStokesSolutionWithPressure`: for forces
  locally integrable in time, the formulation with $`\mathbb{P} f` and the pressure $`-\Pi F` is
  equivalent to the weak formulation, since the solenoidal test fields are dense in
  $`H^1_{\sigma}(E)`.

## Attribution

This file adapts to the linear Stokes system the pressure formulation of weak Navier–Stokes
solutions in {module -checked}`TauCeti.Analysis.PDE.Incompressible.Convective.Pressure` (Tau Ceti PR
#53447). The structure {forward}`TauCeti.IsLinearStokesSolutionWithPressure` follows
{name (scope := "TauCeti.Analysis.PDE.Incompressible.Convective.Pressure")}`TauCeti.IsNavierStokesSolutionWithPressure`.
The proof by testing against the Leray projection $`\mathbb{P} \varphi`, the gradient correction
$`q` with $`\nabla q = f - \mathbb{P} f`, its timewise choice from the Helmholtz–Weyl decomposition,
and the converse through the density of solenoidal test fields follow
{name (scope := "TauCeti.Analysis.PDE.Incompressible.Convective.Pressure")}`TauCeti.IsNavierStokesWeakSolution.isNavierStokesSolutionWithPressure`,
{name (scope := "TauCeti.Analysis.PDE.Incompressible.Convective.Pressure")}`TauCeti.IsNavierStokesWeakSolution.isNavierStokesSolutionWithPressure_add`,
{name (scope := "TauCeti.Analysis.PDE.Incompressible.Convective.Pressure")}`TauCeti.IsNavierStokesWeakSolution.exists_isNavierStokesSolutionWithPressure_add`
and
{name (scope := "TauCeti.Analysis.PDE.Incompressible.Convective.Pressure")}`TauCeti.isNavierStokesWeakSolution_iff_isNavierStokesSolutionWithPressure`
there.

## References

* T. Tao, _254A, Notes 1: Local well-posedness of the Navier–Stokes equations_, 2018, the pressure
  of the Stokes system through the Leray projection.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, §1.3.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TopologicalSpace ContinuousLinearMap
open scoped Distributions ENNReal LineDeriv RealInnerProductSpace

namespace TauCeti

open SolenoidalW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

/-- *$`\operatorname{div}(G)` against the Leray projection of a test field.* Let
$`v \in H^1_{\sigma}(E)` be the Leray projection of a test field {lean}`φ`, in the sense that its
weak derivative is, column by column, the Leray projection of $`D\varphi`. Then for a matrix field
$`G \in L^2`, the functional of $`\operatorname{div}(G)` on $`H^1_{\sigma}(E)` sends {lean}`v` to
$`-\int \langle G, \nabla \varphi \rangle - \int \operatorname{div}(\varphi) \cdot \Pi G`, where
matrices are paired by the Hilbert–Schmidt inner product: this is
$`\mathbb{P} \operatorname{div}(G) = \operatorname{div}(G) + \nabla(\Pi G)`, tested against
{lean}`φ`. -/
theorem SolenoidalW1p.divergenceL_apply_eq_of_compLpL_eq (φ : 𝓓((⊤ : Opens E), E))
    {v : SolenoidalW1p E 2 (volume : Measure E)}
    (hv : ∀ w, (apply ℝ E w).compLpL 2 volume (weakFDerivL E 2 volume v) =
      lerayProjection volume ((apply ℝ E w).compLpL 2 volume
        (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))))
    (G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
    divergenceL volume G v =
      -(∫ x, (G x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x)) -
        ∫ x, TestFunction.divergenceCLM φ x *
          pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top G x := by
  set b := stdOrthonormalBasis ℝ E
  have key := sum_integral_inner_lineDerivOp_lerayProjectionLp ENNReal.one_lt_two
    ENNReal.ofNat_ne_top b G φ
  rw [lerayProjectionLp_two] at key
  -- `∫ ⟪G, ∇v⟫ = ∑ₖ ⟪G eₖ, ℙ ∂ₖφ⟫ = ∑ₖ ⟪∂ₖφ, ℙ(G eₖ)⟫`.
  have h₁ : ∫ x, (G x).hilbertSchmidtInner (weakFDerivL E 2 volume v x) =
      ∑ k, ∫ x, ⟪(∂_{b k} φ) x, lerayProjection volume ((apply ℝ E (b k)).compLp G) x⟫ := by
    rw [Lp.integral_hilbertSchmidtInner_eq_sum_inner _ _ b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hv, real_inner_comm, inner_lerayProjection_left_eq_right,
      TestFunction.compLpL_ambientToLp_fderivCLM, TestFunction.inner_ambientToLp_left,
      compLpL_apply]
  -- `∫ ⟪G, ∇φ⟫ = ∑ₖ ⟪∂ₖφ, G eₖ⟫`.
  have h₂ : ∑ k, ∫ x, ⟪(∂_{b k} φ) x, G x (b k)⟫ =
      ∫ x, (G x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) := by
    have h := Lp.integral_hilbertSchmidtInner_eq_sum_inner G
      (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)) b
    simp only [TestFunction.compLpL_ambientToLp_fderivCLM, TestFunction.inner_ambientToLp] at h
    have hGk (k) : ∫ x, ⟪(∂_{b k} φ) x, G x (b k)⟫ =
        ∫ x, ⟪(apply ℝ E (b k)).compLpL 2 volume G x, (∂_{b k} φ) x⟫ :=
      integral_congr_ae (((apply ℝ E (b k)).coeFn_compLpL (p := 2) G).mono fun x hx ↦ by
        simp only [hx, apply_apply, real_inner_comm])
    rw [Finset.sum_congr rfl fun k _ ↦ hGk k, ← h]
    refine integral_congr_ae ?_
    filter_upwards [TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := (volume : Measure E))
      (k := ⊤) le_top φ] with x hx
    rw [hx]
  rw [divergenceL_apply_apply, h₁, key, h₂]
  ring

/-- *The linear Stokes system with a pressure*,
$`\partial_t u - \nu \Delta u + \nabla p = f + \operatorname{div}(F)` on $`(a, b) \times E`, tested
against time-independent fields: for every test vector field $`\varphi`, solenoidal or not, the
function $`t \mapsto \int \langle u(t), \varphi \rangle` has the weak derivative

$`\int \langle f, \varphi \rangle - \int \langle F, \nabla \varphi \rangle - \nu \int \langle \nabla u, \nabla \varphi \rangle + \int \operatorname{div}(\varphi) \cdot p`

on $`(a, b)`, where matrices are paired by the Hilbert–Schmidt inner product. That is, the system
holds in distributions on $`(a, b) \times E` when tested against the products $`\psi(t) \varphi(x)`
of a scalar test function $`\psi` on $`(a, b)` and a test vector field $`\varphi`. The pressure
$`p(t)` is locally integrable on {lean}`E` for almost every $`t \in (a, b)`, so that the pressure
term is a genuine integral; no space-time measurability of {lean}`p` is required. Unlike the weak
formulation {name}`TauCeti.IsLinearStokesSolution`, which is tested only against solenoidal fields,
this one sees the pressure. -/
structure IsLinearStokesSolutionWithPressure (ν : ℝ) (f : ℝ → Lp E 2 (volume : Measure E))
    (F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)) (p : ℝ → E → ℝ) (a b : ℝ)
    (u : ℝ → SolenoidalW1p E 2 (volume : Measure E)) : Prop where
  /-- The system, tested against a test vector field {lean}`φ`. -/
  hasWeakLineDerivOn (φ : 𝓓((⊤ : Opens E), E)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x, φ x⟫)
      (fun t ↦ (∫ x, ⟪f t x, φ x⟫) -
        (∫ x, (F t x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x)) -
        ν * (∫ x, (weakFDerivL E 2 volume (u t) x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x)) +
        ∫ x, TestFunction.divergenceCLM φ x * p t x) 1
  /-- The pressure is locally integrable in space for almost every time in $`(a, b)`. -/
  ae_locallyIntegrable : ∀ᵐ t ∂(volume.restrict (Ioo a b)), LocallyIntegrable (p t) volume

namespace IsLinearStokesSolution

/-- *Weak solutions solve the linear Stokes system with the pressure $`-\Pi F`.* A weak solution
{lean}`u` of the linear Stokes system on $`(a, b)` with the forces {lean}`f` and
$`\operatorname{div}(F)` solves
$`\partial_t u - \nu \Delta u + \nabla(-\Pi F) = \mathbb{P} f + \operatorname{div}(F)` against every
test vector field, solenoidal or not, where $`\Pi` is the pressure operator on $`L^2`. The gradient
part $`f - \mathbb{P} f` of the force is a further gradient term of the pressure
({forward}`TauCeti.IsLinearStokesSolution.isLinearStokesSolutionWithPressure_add`). -/
theorem isLinearStokesSolutionWithPressure (h : IsLinearStokesSolution ν f F a b u) :
    IsLinearStokesSolutionWithPressure ν (fun t ↦ lerayProjection volume (f t)) F
      (fun t x ↦ -pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top (F t) x) a b u := by
  refine ⟨fun φ ↦ ?_, .of_forall fun t ↦ ((Lp.memLp _).locallyIntegrable one_le_two).neg⟩
  -- Test the weak formulation against `v = ℙφ`.
  set v := lerayProjectionL volume (WeakDerivStep.mkTop (TestFunction.ambientToLp ℝ 2 volume φ)
    (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
    (TestFunction.hasWeakFDerivOn_ambientToLp le_top φ))
  have hv : (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =
      lerayProjection volume (TestFunction.ambientToLp ℝ 2 volume φ) := by
    rw [coe_toLpL_apply, topBaseL_subtypeₗᵢ_lerayProjectionL, WeakDerivStep.topBaseL_mkTop]
  have hvD (w : E) : (apply ℝ E w).compLpL 2 volume (weakFDerivL E 2 volume v) =
      lerayProjection volume ((apply ℝ E w).compLpL 2 volume
        (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))) := by
    rw [apply_compLpL_weakFDerivL_lerayProjectionL, WeakDerivStep.topWeakFDerivL_mkTop]
  have hgrad (w : SolenoidalW1p E 2 (volume : Measure E)) : gradientForm volume w v =
      ∫ x, (weakFDerivL E 2 volume w x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) := by
    rw [gradientForm_eq_integral_of_compLpL_eq w v hvD]
    refine integral_congr_ae ?_
    filter_upwards [TestFunction.coeFn_ambientToLp_fderivCLM (p := 2)
      (ν := (volume : Measure E)) (k := ⊤) le_top φ] with x hx
    rw [hx]
  have hpair (g : Lp E 2 (volume : Measure E)) :
      ⟪g, (toLpL E 2 volume v : Lp E 2 (volume : Measure E))⟫ =
        ∫ x, ⟪lerayProjection volume g x, φ x⟫ := by
    rw [hv, ← inner_lerayProjection_left_eq_right, TestFunction.inner_ambientToLp]
  refine ((h.hasWeakLineDerivOn v).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
    (.of_forall fun t ↦ ?_)
  · dsimp only
    rw [hpair, lerayProjection_eq_self_iff.2 (toLpL E 2 volume (u t)).property]
  · simp only [hpair, hgrad, divergenceL_apply_eq_of_compLpL_eq φ hvD, mul_neg, integral_neg]
    ring

/-- *Weak solutions solve the linear Stokes system with the pressure $`p = -\Pi F + q`*, where
$`\nabla q = f - \mathbb{P} f`. Let {lean}`u` be a weak solution of the linear Stokes system on
$`(a, b)` with the forces {lean}`f` and $`\operatorname{div}(F)`, and let $`q(t)` have the weak
gradient $`f t - \mathbb{P}(f t)` for $`t \in (a, b)`, as the Helmholtz–Weyl decomposition provides.
Then {lean}`u` solves $`\partial_t u - \nu \Delta u + \nabla p = f + \operatorname{div}(F)` against
every test vector field. Here $`(1 - \mathbb{P}) \operatorname{div}(F) = -\nabla(\Pi F)`, so
$`-\Pi F` is the pressure of the matrix force. -/
theorem isLinearStokesSolutionWithPressure_add (h : IsLinearStokesSolution ν f F a b u)
    {q : ℝ → E → ℝ} (hq : ∀ t ∈ Ioo a b, HasWeakFDerivOn volume ⊤ (q t)
      fun x ↦ innerSL ℝ ((f t - lerayProjection volume (f t)) x)) :
    IsLinearStokesSolutionWithPressure ν f F
      (fun t x ↦ -pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top (F t) x + q t x)
      a b u := by
  have hqi (t) (ht : t ∈ Ioo a b) : LocallyIntegrable (q t) volume := by
    simpa only [Opens.coe_top, locallyIntegrableOn_univ] using (hq t ht).locallyIntegrableOn
  refine ⟨fun φ ↦ (h.isLinearStokesSolutionWithPressure.hasWeakLineDerivOn φ).congr_ae_deriv ?_,
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      ((Lp.memLp _).locallyIntegrable one_le_two).neg.add (hqi t ht)⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  -- The gradient `∇q = f - ℙf` turns `∫ div φ · q` into `-∫ ⟪f - ℙf, φ⟫`.
  have hq' := (hq t ht).integral_divergenceCLM_smul_eq_neg_integral φ
  simp only [innerSL_apply_apply, smul_eq_mul] at hq'
  have hsub : ∫ x, ⟪(f t - lerayProjection volume (f t)) x, φ x⟫ =
      (∫ x, ⟪f t x, φ x⟫) - ∫ x, ⟪lerayProjection volume (f t) x, φ x⟫ := by
    rw [← TestFunction.inner_ambientToLp, ← TestFunction.inner_ambientToLp,
      ← TestFunction.inner_ambientToLp, inner_sub_left]
  have hP : Integrable fun x ↦ TestFunction.divergenceCLM φ x *
      -pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top (F t) x :=
    TestFunction.integrable_smul_of_memLp _ (Lp.memLp _).neg
  have hQ : Integrable fun x ↦ TestFunction.divergenceCLM φ x * q t x :=
    (TestFunction.divergenceCLM φ).integrable_smul (hq t ht).locallyIntegrableOn
  simp only [mul_add, integral_add hP hQ, hq', hsub]
  ring

/-- *The pressure of a weak solution exists, time by time.* A weak solution {lean}`u` of the linear
Stokes system on $`(a, b)` with the forces {lean}`f` and $`\operatorname{div}(F)` solves
$`\partial_t u - \nu \Delta u + \nabla p = f + \operatorname{div}(F)` against every test vector
field, with the pressure $`p = -\Pi F + q` for some $`q` with $`\nabla q = f - \mathbb{P} f` at
every time. Each $`q(t)` is chosen separately, and is fixed only up to an additive constant, so this
gives no space-time measurability or local integrability of $`q` on $`(a, b) \times E`; a jointly
measurable choice is not constructed here. -/
theorem exists_isLinearStokesSolutionWithPressure_add (h : IsLinearStokesSolution ν f F a b u) :
    ∃ q : ℝ → E → ℝ, (∀ t, HasWeakFDerivOn volume ⊤ (q t)
      fun x ↦ innerSL ℝ ((f t - lerayProjection volume (f t)) x)) ∧
      IsLinearStokesSolutionWithPressure ν f F
        (fun t x ↦ -pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top (F t) x + q t x)
        a b u := by
  choose q hq using fun t ↦ (lerayProjection_eq_iff_exists_hasWeakFDerivOn
    (lerayProjection_apply_mem (μ := (volume : Measure E)) (f t))).1 rfl
  exact ⟨q, hq, h.isLinearStokesSolutionWithPressure_add fun t _ ↦ hq t⟩

end IsLinearStokesSolution

/-- Against an element {lean}`v` of $`H^1_{\sigma}(E)` given by a solenoidal test field {lean}`φ`,
the right side of the system with the pressure $`-\Pi F` is the value at {lean}`v` of the time
derivative $`\operatorname{div}(F) - \nu A u + \mathbb{P} f` of the Gelfand triple: the pressure
term vanishes, since $`\operatorname{div}(\varphi) = 0`. -/
private theorem deriv_eq_apply (g : Lp E 2 (volume : Measure E))
    (G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) (w : SolenoidalW1p E 2 (volume : Measure E))
    {v : SolenoidalW1p E 2 (volume : Measure E)} {φ : 𝓓((⊤ : Opens E), E)}
    (hφ : φ ∈ TestFunction.solenoidalSubmodule ⊤) (hv : v.IsTestField φ) :
    (∫ x, ⟪lerayProjection volume g x, φ x⟫) -
        (∫ x, (G x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x)) -
        ν * (∫ x, (weakFDerivL E 2 volume w x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x)) +
        ∫ x, TestFunction.divergenceCLM φ x *
          -pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top G x =
      (divergenceL volume G - (ν • gradientForm volume) w +
        (toLpL E 2 volume).gelfandDual (solenoidalProjection volume g)) v := by
  have hD := TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := (volume : Measure E))
    (k := ⊤) le_top φ
  rw [← hv.weakFDerivL_eq] at hD
  have h₁ : divergenceL volume G v = -∫ x, (G x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) := by
    rw [divergenceL_apply_apply]
    exact congrArg Neg.neg (integral_congr_ae (hD.mono fun x hx ↦ by simp only [hx]))
  have h₂ : ∫ x, ⟪lerayProjection volume g x, φ x⟫ = ⟪g, (toLpL E 2 volume v : Lp E 2 volume)⟫ := by
    rw [← TestFunction.inner_ambientToLp, inner_lerayProjection_left_eq_right,
      lerayProjection_eq_self_iff.2 (ambientToLp_mem_solenoidalLp_iff.2 hφ), hv.toLpL_eq]
  simp only [TestFunction.mem_solenoidalSubmodule_iff.1 hφ, FunLike.coe_zero, Pi.zero_apply,
    zero_mul, integral_zero, add_zero, add_apply, sub_apply, smul_apply, smul_eq_mul,
    gelfandDual_toLpL_solenoidalProjection_apply, h₁, h₂,
    gradientForm_eq_integral hv.weakFDerivL_eq]
  ring

/-- *The formulation with pressure is equivalent to the weak formulation.* For forces {lean}`f` and
{lean}`F` that are locally integrable on $`(a, b)` as maps into $`L^2` (for instance
$`f \in L^1(a, b; L^2)` and $`F \in L^2(a, b; L^2)`), a family {lean}`u` in $`H^1_{\sigma}(E)` is a
weak solution of the linear Stokes system on $`(a, b)` exactly when it lies in
$`L^2(a, b; H^1_{\sigma}(E))` and solves
$`\partial_t u - \nu \Delta u + \nabla(-\Pi F) = \mathbb{P} f + \operatorname{div}(F)` against every
test vector field, solenoidal or not. Against solenoidal test fields the pressure term vanishes and
$`\mathbb{P} f` pairs like {lean}`f`, and these fields are dense in $`H^1_{\sigma}(E)`. -/
theorem isLinearStokesSolution_iff_isLinearStokesSolutionWithPressure
    (hf : LocallyIntegrableOn f (Ioo a b)) (hF : LocallyIntegrableOn F (Ioo a b)) :
    IsLinearStokesSolution ν f F a b u ↔ MemLp u 2 (volume.restrict (Ioo a b)) ∧
      IsLinearStokesSolutionWithPressure ν (fun t ↦ lerayProjection volume (f t)) F
        (fun t x ↦ -pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top (F t) x) a b u := by
  refine ⟨fun h ↦ ⟨h.memLp, h.isLinearStokesSolutionWithPressure⟩, fun ⟨hu, h⟩ ↦ ⟨hu, fun v ↦ ?_⟩⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  -- The time derivative in the dual of `H¹_σ(E)`, tested against the elements of `H¹_σ(E)` given
  -- by solenoidal test fields, which are dense.
  let S := {v : SolenoidalW1p E 2 (volume : Measure E) |
    ∃ φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E), v.IsTestField φ}
  have hD : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLpL E 2 volume).gelfandDual (toLpL E 2 volume (u t)))
      (fun t ↦ divergenceL volume (F t) - (ν • gradientForm volume) (u t) +
        (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f t))) 1 := by
    refine hasWeakLineDerivOn_of_forall_clm_comp ?_ ?_
      (fun v : S ↦ apply ℝ ℝ (v : SolenoidalW1p E 2 (volume : Measure E))) (fun y z hyz ↦ ?_) ?_
    · exact IntegrableOn.locallyIntegrableOn
        ((((toLpL E 2 volume).gelfandDual.comp (toLpL E 2 volume)).comp_memLp' hu).integrable
          one_le_two)
    · have h₁ := (divergenceL volume).locallyIntegrableOn_comp hF
      have h₂ := IntegrableOn.locallyIntegrableOn
        (((ν • gradientForm volume).comp_memLp' hu).integrable one_le_two)
      have h₃ := (toLpL E 2 volume).gelfandDual.locallyIntegrableOn_comp
        ((solenoidalProjection volume).locallyIntegrableOn_comp hf)
      exact (h₁.sub h₂).add h₃
    · exact DFunLike.coe_injective <| Continuous.ext_on
        (SolenoidalW1p.dense_setOf_exists_mem_solenoidalSubmodule ENNReal.one_lt_two
          ENNReal.ofNat_ne_top)
        y.continuous z.continuous fun v hv ↦ hyz ⟨v, hv⟩
    · rintro ⟨v, φ, hφ, hv⟩
      refine ((h.hasWeakLineDerivOn φ).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
        (.of_forall fun t ↦ deriv_eq_apply (f t) (F t) (u t) hφ hv)
      rw [apply_apply, gelfandDual_apply, Submodule.coe_inner, hv.toLpL_eq,
        TestFunction.inner_ambientToLp]
  refine ((hD.clm_comp (apply ℝ ℝ v)).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
    (.of_forall fun t ↦ ?_)
  · simp only [apply_apply, gelfandDual_apply, Submodule.coe_inner]
  · simp only [apply_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply]
    ring

end TauCeti
