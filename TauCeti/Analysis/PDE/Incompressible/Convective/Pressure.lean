/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.PressureOperator
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.SpaceTime
public import TauCeti.Data.ENNReal.Holder
import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Sobolev
import TauCeti.Analysis.PDE.Incompressible.LinearStokes.Pressure
import TauCeti.MeasureTheory.Function.Lp.Curry
import scripts.DocRoles

set_option doc.verso true

/-!
# The pressure of the convective term in the energy class

Let $`E` be a real inner product space of dimension $`d \ge 2`. The pressure of an incompressible
flow with velocity $`u` and no force solves $`-\Delta p = \partial_j \partial_k (u_j u_k)`, and the
pressure operator {name}`TauCeti.pressureOperator` gives its solution
$`p = \Pi(u \otimes u) = \sum_{jk} R_j R_k (u_j u_k)`. This file shows that for $`u` in the energy
class $`L^{\infty}(0, T; L^2) \cap L^2(0, T; H^1)` of the Navier–Stokes equations, this pressure
lies in $`L^r` of space-time for

$`r = 1 + 2 / d`,

that is in $`L^2((0, T) \times E)` for $`d = 2` and in $`L^{5/3}((0, T) \times E)` for $`d = 3`.
These are the pressure exponents in the distributional form
$`\partial_t u + \operatorname{div}(u \otimes u) + \nabla p = \nu \Delta u + f` of the equations.

For $`u \in H^1(E; E)` the pressure is {forward}`TauCeti.WeakDerivStep.convectivePressure`. Since
$`d \ge 2`, the field lies in $`L^{2r}` with $`2r = 2 + 4 / d`
({name}`TauCeti.WeakDerivStep.toLpTwoAddFourDivL`), so $`u \otimes u \in L^r` by Hölder's
inequality, and $`\Pi` is bounded on $`L^r` because $`1 < r < \infty`. The pressure is characterized
by its Poisson equation among functions in any Lebesgue space $`L^s`, $`1 \le s < \infty`
({forward}`TauCeti.WeakDerivStep.ae_eq_convectivePressure_iff`). It satisfies

$`\|\Pi(u \otimes u)\|_r \le \|\Pi\| \|u\|_{2r}^2 \le \|\Pi\| C(d)^2 \|u\|_2^{4 / (d + 2)} \|\nabla u\|_2^{2d / (d + 2)}`,

where $`\|\Pi\|` is the norm of the pressure operator on $`L^r` and $`C(d)` =
{name}`TauCeti.energyClassConst` $`d`. For a family $`u(t)`, the $`r`-th power of the pressure is
controlled by $`\|u(t)\|_2^{4 / d}` times $`\|\nabla u(t)\|_2^2`, so in time it is bounded by the
energy norms:

$`\|\Pi(u \otimes u)\|_{L^r(L^r)} \le \|\Pi\| \|u\|_{L^{2r}(L^{2r})}^2 \le \|\Pi\| \left(C(d) \|u\|_{L^{\infty}(L^2)}^{2 / (d + 2)} \|\nabla u\|_{L^2(L^2)}^{d / (d + 2)}\right)^2`.

## The equations with pressure

The weak formulation {name}`TauCeti.IsNavierStokesWeakSolution` is tested only against solenoidal
fields, which do not see the pressure. Tested against all test vector fields $`\varphi`, the
equations $`\partial_t u + \operatorname{div}(u \otimes u) + \nabla p = \nu \Delta u + f` read

$`\frac{d}{dt} \int \langle u, \varphi \rangle = \int \langle f, \varphi \rangle - \nu \int \langle \nabla u, \nabla \varphi \rangle + \int \langle u, (u \cdot \nabla) \varphi \rangle + \int \operatorname{div} \varphi \cdot p`

weakly in time ({forward}`TauCeti.IsNavierStokesSolutionWithPressure`). In dimension
$`d \in \{2, 3, 4\}`, every weak solution with a force $`f \in L^1(a, b; L^2)` solves them with the
pressure $`p = \Pi(u \otimes u) + q`, where $`\nabla q = f - \mathbb{P}f` is the gradient part of
the force, and with $`p = \Pi(u \otimes u)` once $`f` is replaced by $`\mathbb{P}f`. The pressure
$`\Pi(u \otimes u)` lies in $`L^{1 + 2/d}((a, b) \times E)`, but the correction $`q` is chosen
separately at each time (it is fixed only up to a constant $`c(t)`), and no space-time measurable
choice of $`q` is constructed here. Conversely, a family in the energy class that attains its
initial value weakly and solves the equations with $`\mathbb{P}f` and $`\Pi(u \otimes u)` is a weak
solution, so the two formulations are equivalent.

The proof tests the time derivative of $`u` in the dual of $`H^1_{\sigma}(E)` against
$`v = \mathbb{P}\varphi`, which lies in $`H^1_{\sigma}(E)`. The columns of $`\nabla u` are
solenoidal, so
$`\int \langle \nabla u, \nabla \mathbb{P}\varphi \rangle = \int \langle \nabla u, \nabla \varphi \rangle`.
For the convective term, $`\mathbb{P} \operatorname{div} F = \operatorname{div} F + \nabla(\Pi F)`
in distributions
({name (scope := "TauCeti.Analysis.PDE.Incompressible.LerayProjection.Divergence")}`TauCeti.sum_integral_inner_lineDerivOp_lerayProjectionLp`),
applied to $`F = u \otimes u \in L^2` (since $`u \in L^4`), produces the pressure term
$`\int \operatorname{div} \varphi \cdot \Pi(u \otimes u)`.

## Main declarations

* {forward}`TauCeti.WeakDerivStep.convectivePressure`: the pressure
  $`\Pi(u \otimes u) \in L^{1 + 2/d}` of $`u \in H^1(E; E)`, $`d \ge 2`.
* {forward}`TauCeti.WeakDerivStep.integral_laplacian_mul_convectivePressure`,
  {forward}`TauCeti.WeakDerivStep.ae_eq_convectivePressure_iff`: the Poisson equation
  $`-\Delta p = \partial_j \partial_k (u_j u_k)`, which characterizes the pressure.
* {forward}`TauCeti.WeakDerivStep.convectivePressure_ae_eq_pressureOperator`: the pressure computed
  in any other $`L^p`, $`1 < p < \infty`, containing $`u \otimes u`.
* {forward}`TauCeti.WeakDerivStep.norm_convectivePressure_le`,
  {forward}`TauCeti.WeakDerivStep.norm_convectivePressure_le_mul_rpow`: the bounds by
  $`\|u\|_{2 + 4/d}^2` and by the norms of $`u` and $`\nabla u` in $`L^2`.
* {forward}`TauCeti.WeakDerivStep.eLpNorm_convectivePressure_comp_le`,
  {forward}`TauCeti.WeakDerivStep.memLp_convectivePressure_comp`: the energy class controls the
  pressure in $`L^{1 + 2/d}(L^{1 + 2/d})`.
* {forward}`TauCeti.IsNavierStokesWeakSolution.memLp_convectivePressure`,
  {forward}`TauCeti.IsNavierStokesWeakSolution.exists_memLp_prod_ae_ae_eq_convectivePressure`: the
  pressure $`\Pi(u \otimes u)` of a weak solution on $`(a, b)` lies in
  $`L^{1 + 2/d}((a, b) \times E)`.
* {forward}`TauCeti.IsNavierStokesSolutionWithPressure`: the Navier–Stokes equations with a
  pressure, tested against all test vector fields.
* {forward}`TauCeti.IsNavierStokesWeakSolution.isNavierStokesSolutionWithPressure_add` and
  {forward}`TauCeti.IsNavierStokesWeakSolution.exists_isNavierStokesSolutionWithPressure_add`: a
  weak solution solves the equations with the pressure $`\Pi(u \otimes u) + q`,
  $`\nabla q = f - \mathbb{P}f`.
* {forward}`TauCeti.IsNavierStokesWeakSolution.isNavierStokesSolutionWithPressure` and
  {forward}`TauCeti.isNavierStokesWeakSolution_iff_isNavierStokesSolutionWithPressure`: with
  $`\mathbb{P}f` in place of $`f`, the pressure is $`\Pi(u \otimes u)`, and this formulation is
  equivalent to the weak one.

## References

* T. Tao, _254A, Notes 2: Weak solutions of the Navier–Stokes equations_, 2018.
* G. P. Galdi, _An introduction to the Navier–Stokes initial-boundary value problem_, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, 1–70.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal Gradient RealInnerProductSpace

namespace TauCeti

namespace WeakDerivStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *The pressure of the convective term*, $`\Pi(u \otimes u) = \sum_{jk} R_j R_k (u_j u_k)` for
$`u \in H^1(E; E)` in dimension $`d \ge 2`. The tensor $`u \otimes u` lies in $`L^{1 + 2/d}` because
$`u \in L^{2 + 4/d}`, and $`\Pi` is the pressure operator on $`L^{1 + 2/d}`. -/
def convectivePressure (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    Lp ℝ (1 + 2 / finrank ℝ E) (volume : Measure E) :=
  pressureOperator (ENNReal.one_lt_one_add_two_div_natCast _)
    (ENNReal.one_add_two_div_natCast_ne_top (by omega))
    ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holder (1 + 2 / finrank ℝ E)
      (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u))

variable (hd : 2 ≤ finrank ℝ E)
  (u : WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))

/-- The tensor $`u \otimes u` paired with the Hessian of a test function is
$`\langle u, D(\nabla \varphi) u \rangle`. -/
private theorem integral_trace_holder_rankOne (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L
        (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holder (1 + 2 / finrank ℝ E)
          (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u) x : E →L[ℝ] E) =
      ∫ x, ⟪prev _ u x, fderiv ℝ (∇ (φ : E → ℝ)) x (prev _ u x)⟫ := by
  refine integral_congr_ae ?_
  filter_upwards [(rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder (r := 1 + 2 / finrank ℝ E)
    (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u), coeFn_toLpTwoAddFourDivL hd u]
    with x h₁ h₂
  rw [h₁, h₂, comp_rankOne, trace_rankOne]

/-- *The Poisson equation for the pressure*, $`-\Delta p = \partial_j \partial_k (u_j u_k)` in
distributions: $`\int \Delta \varphi \, p = -\int \langle u, D(\nabla \varphi) u \rangle` for every
test function {lean}`φ`. -/
theorem integral_laplacian_mul_convectivePressure (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * convectivePressure hd u x =
      -∫ x, ⟪prev _ u x, fderiv ℝ (∇ (φ : E → ℝ)) x (prev _ u x)⟫ := by
  rw [convectivePressure, integral_laplacian_mul_pressureOperator,
    integral_trace_holder_rankOne]

/-- *The pressure is characterized by its Poisson equation.* The pressure $`\Pi(u \otimes u)` is the
only function in a Lebesgue space $`L^s`, $`1 \le s < \infty`, that solves
$`-\Delta p = \partial_j \partial_k (u_j u_k)` in distributions.
-/
theorem ae_eq_convectivePressure_iff {q : E → ℝ} {s : ℝ≥0∞} (hs₁ : 1 ≤ s) (hs : s ≠ ∞)
    (hq : MemLp q s volume) :
    q =ᵐ[volume] convectivePressure hd u ↔ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, Δ (φ : E → ℝ) x * q x =
        -∫ x, ⟪prev _ u x, fderiv ℝ (∇ (φ : E → ℝ)) x (prev _ u x)⟫ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [convectivePressure, ae_eq_pressureOperator_iff _ _ _ hs₁ hs hq]
  simp only [integral_trace_holder_rankOne]

/-- *The pressure in other Lebesgue spaces.* If the tensor $`u \otimes u` is represented by
$`F \in L^p`, $`1 < p < \infty`, then $`\Pi(u \otimes u)` is the pressure operator on $`L^p` applied
to {lean}`F`. -/
theorem convectivePressure_ae_eq_pressureOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p)
    (hp : p ≠ ∞) {F : Lp (E →L[ℝ] E) p (volume : Measure E)}
    (hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (prev _ u x) (prev _ u x)) :
    convectivePressure hd u =ᵐ[volume] pressureOperator hp₁ hp F := by
  refine pressureOperator_ae_eq _ _ _ _ ?_
  filter_upwards [(rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder (r := 1 + 2 / finrank ℝ E)
    (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u), coeFn_toLpTwoAddFourDivL hd u, hF]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- *Hölder's inequality for the pressure*: $`\|\Pi(u \otimes u)\|_r \le \|\Pi\| \|u\|_{2r}^2` for
$`r = 1 + 2/d`, where $`\|\Pi\|` is the norm of the pressure operator on $`L^r`, which depends only
on {lean}`E`. -/
theorem norm_convectivePressure_le :
    ‖convectivePressure hd u‖ ≤
      ‖pressureOperator (E := E) (ENNReal.one_lt_one_add_two_div_natCast (finrank ℝ E))
        (ENNReal.one_add_two_div_natCast_ne_top (by omega))‖ * ‖toLpTwoAddFourDivL hd u‖ ^ 2 := by
  rw [convectivePressure, sq]
  exact norm_pressureOperator_le_of_ae_eq_rankOne _ _ _ _
    ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder _ _)

/-- *The pressure in terms of the energy norms*:
$`\|\Pi(u \otimes u)\|_r \le \|\Pi\| \left(C(d) \|u\|_2^{2 / (d + 2)} \|\nabla u\|_2^{d / (d + 2)}\right)^2`
for $`r = 1 + 2/d`, with $`C(d)` = {name}`TauCeti.energyClassConst` $`d`. -/
theorem norm_convectivePressure_le_mul_rpow :
    ‖convectivePressure hd u‖ ≤
      ‖pressureOperator (E := E) (ENNReal.one_lt_one_add_two_div_natCast (finrank ℝ E))
        (ENNReal.one_add_two_div_natCast_ne_top (by omega))‖ *
        (energyClassConst (finrank ℝ E) * ‖prev _ u‖ ^ (2 / (finrank ℝ E + 2) : ℝ) *
          ‖weakFDeriv _ u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ)) ^ 2 := by
  refine (norm_convectivePressure_le hd u).trans ?_
  gcongr
  exact norm_toLpTwoAddFourDivL_apply_le hd u

/-- The pressure depends continuously on $`u \in H^1(E; E)`. -/
theorem continuous_convectivePressure :
    Continuous (convectivePressure (E := E) hd) := by
  have h : convectivePressure (E := E) hd = fun u ↦ pressureOperator
      (ENNReal.one_lt_one_add_two_div_natCast _) (ENNReal.one_add_two_div_natCast_ne_top (by omega))
      ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL volume (2 + 4 / finrank ℝ E)
        (2 + 4 / finrank ℝ E) (1 + 2 / finrank ℝ E)
        (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u)) := by
    ext1 u
    rw [convectivePressure, ContinuousLinearMap.holderL_apply_apply]
  rw [h]
  exact (ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous₂ _).comp
    ((toLpTwoAddFourDivL hd).continuous.prodMk (toLpTwoAddFourDivL hd).continuous))

/-! ### The energy class -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {u : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- *The energy class controls the pressure in space-time.* An almost everywhere strongly measurable
family $`u(t)` in $`H^1(E; E)`, indexed by a measure space, satisfies
$`\|\Pi(u \otimes u)\|_{L^r(L^r)} \le \|\Pi\| \left(C(d) \|u\|_{L^{\infty}(L^2)}^{2 / (d + 2)} \|\nabla u\|_{L^2(L^2)}^{d / (d + 2)}\right)^2`
for $`r = 1 + 2/d`, where $`\|\Pi\|` is the norm of the pressure operator on $`L^r` and $`C(d)` =
{name}`TauCeti.energyClassConst` $`d`. -/
theorem eLpNorm_convectivePressure_comp_le (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun t ↦ convectivePressure hd (u t)) (1 + 2 / finrank ℝ E) μ ≤
      ENNReal.ofReal ‖pressureOperator (E := E)
        (ENNReal.one_lt_one_add_two_div_natCast (finrank ℝ E))
        (ENNReal.one_add_two_div_natCast_ne_top (by omega))‖ *
        (energyClassConst (finrank ℝ E) *
          eLpNorm (fun t ↦ prev _ (u t)) ∞ μ ^ (2 / (finrank ℝ E + 2) : ℝ) *
          eLpNorm (fun t ↦ weakFDeriv _ (u t)) 2 μ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ)) ^
          2 := by
  set P := pressureOperator (E := E) (ENNReal.one_lt_one_add_two_div_natCast (finrank ℝ E))
    (ENNReal.one_add_two_div_natCast_ne_top (by omega))
  have hι : AEStronglyMeasurable (fun t ↦ toLpTwoAddFourDivL hd (u t)) μ :=
    (toLpTwoAddFourDivL hd).continuous.comp_aestronglyMeasurable hu
  have hexp : (1 + 2 / finrank ℝ E : ℝ≥0∞) * ENNReal.ofReal 2 = 2 + 4 / finrank ℝ E := by
    rw [ENNReal.ofReal_ofNat, add_mul, one_mul, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    norm_num
  calc eLpNorm (fun t ↦ convectivePressure hd (u t)) (1 + 2 / finrank ℝ E) μ
      ≤ eLpNorm (fun t ↦ ‖P‖ * ‖toLpTwoAddFourDivL hd (u t)‖ ^ (2 : ℝ)) (1 + 2 / finrank ℝ E) μ :=
        eLpNorm_mono_ae_real ((continuous_convectivePressure hd).comp_aestronglyMeasurable hu)
          (.of_forall fun t ↦ by rw [Real.rpow_two]; exact norm_convectivePressure_le hd (u t))
    _ = ENNReal.ofReal ‖P‖ *
          eLpNorm (fun t ↦ toLpTwoAddFourDivL hd (u t)) (2 + 4 / finrank ℝ E) μ ^ 2 := by
        have hfun : (fun t ↦ ‖P‖ * ‖toLpTwoAddFourDivL hd (u t)‖ ^ (2 : ℝ)) =
            ‖P‖ • fun t ↦ ‖toLpTwoAddFourDivL hd (u t)‖ ^ (2 : ℝ) := rfl
        rw [hfun, eLpNorm_const_smul, eLpNorm_norm_rpow _ hι two_pos, hexp, ENNReal.rpow_two]
        congr 1
        exact Real.eNorm_eq_ofReal P.opNorm_nonneg
    _ ≤ _ := by
        gcongr
        exact eLpNorm_toLpTwoAddFourDivL_comp_le hd hu

/-- *The pressure of the energy class lies in $`L^{1 + 2/d}(L^{1 + 2/d})`*: for an almost everywhere
strongly measurable family $`u(t)` in $`H^1(E; E)` with $`u \in L^{\infty}(L^2)` and
$`\nabla u \in L^2(L^2)`, the pressure $`t \mapsto \Pi(u(t) \otimes u(t))` lies in
$`L^{1 + 2/d}(L^{1 + 2/d})`. -/
theorem memLp_convectivePressure_comp (hu : AEStronglyMeasurable u μ)
    (hu2 : MemLp (fun t ↦ prev _ (u t)) ∞ μ) (hU : MemLp (fun t ↦ weakFDeriv _ (u t)) 2 μ) :
    MemLp (fun t ↦ convectivePressure hd (u t)) (1 + 2 / finrank ℝ E) μ := by
  refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le le_self_add).ne').2
    ((eLpNorm_convectivePressure_comp_le hd hu).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) ?_))))
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hu2.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hU.eLpNorm_ne_top

end WeakDerivStep

/-! ### Weak solutions -/

section WeakSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

namespace IsNavierStokesWeakSolution

/-- *The pressure of a weak solution* of the Navier–Stokes equations on $`(a, b)`, in dimension
$`d \ge 2`: $`t \mapsto \Pi(u(t) \otimes u(t))` lies in $`L^{1 + 2/d}(a, b; L^{1 + 2/d}(E))`, so in
$`L^2(a, b; L^2(E))` for $`d = 2` and in $`L^{5/3}(a, b; L^{5/3}(E))` for $`d = 3`. -/
theorem memLp_convectivePressure (hd : 2 ≤ finrank ℝ E)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) :
    MemLp (fun t ↦ WeakDerivStep.convectivePressure hd (SolenoidalW1p.subtypeₗᵢ E 2 volume (u t)))
      (1 + 2 / finrank ℝ E) (volume.restrict (Ioo a b)) := by
  have hu : AEStronglyMeasurable (fun t ↦ SolenoidalW1p.subtypeₗᵢ E 2 volume (u t))
      (volume.restrict (Ioo a b)) :=
    (SolenoidalW1p.subtypeₗᵢ E 2 volume).continuous.comp_aestronglyMeasurable
      h.memLp.aestronglyMeasurable
  refine WeakDerivStep.memLp_convectivePressure_comp hd hu ?_ ?_
  · refine h.memLp_top.of_le (by simpa only [WeakDerivStep.prevL_apply] using
      (WeakDerivStep.prevL _).continuous.comp_aestronglyMeasurable hu) (.of_forall fun t ↦ ?_)
    rw [SolenoidalW1p.coe_toLpL_apply, WeakDerivStep.norm_topBaseL,
      ContinuousLinearMap.id_apply]
  · refine h.memLp.of_le (by simpa only [WeakDerivStep.weakFDerivL_apply] using
      (WeakDerivStep.weakFDerivL _).continuous.comp_aestronglyMeasurable hu)
      (.of_forall fun t ↦ ?_)
    rw [← (SolenoidalW1p.subtypeₗᵢ E 2 volume).norm_map (u t)]
    exact WeakDerivStep.norm_weakFDeriv_le _ _

/-- *The pressure of a weak solution as a function of space-time.* In dimension $`d \ge 2`, the
pressure $`\Pi(u(t) \otimes u(t))` of a weak solution of the Navier–Stokes equations on $`(a, b)` is
represented by a function $`p \in L^{1 + 2/d}((a, b) \times E)`: in $`L^2((a, b) \times E)` for
$`d = 2` and in $`L^{5/3}((a, b) \times E)` for $`d = 3`. -/
theorem exists_memLp_prod_ae_ae_eq_convectivePressure (hd : 2 ≤ finrank ℝ E)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) :
    ∃ p : ℝ × E → ℝ, MemLp p (1 + 2 / finrank ℝ E) ((volume.restrict (Ioo a b)).prod volume) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), (fun x ↦ p (t, x)) =ᵐ[volume]
        WeakDerivStep.convectivePressure hd (SolenoidalW1p.subtypeₗᵢ E 2 volume (u t)) := by
  obtain ⟨p, hp, hpu, -⟩ := (h.memLp_convectivePressure hd).exists_memLp_prod_ae_ae_eq
    (ENNReal.one_add_two_div_natCast_ne_top (by omega)) (.of_forall fun _ ↦ .rfl)
  exact ⟨p, hp, hpu⟩

end IsNavierStokesWeakSolution

/-! ### The equations with pressure -/

section Pressure

open ContinuousLinearMap SolenoidalW1p
open scoped LineDeriv

/-- *$`\mathbb{P} \operatorname{div} (g \otimes g)` tested against a test field.* Let
$`v \in H^1_{\sigma}(E)` be the Leray projection of a test field {lean}`φ`, in the sense that its
weak derivative is, column by column, the Leray projection of $`D\varphi`, and let $`F \in L^2` be
the class of $`g \otimes g`. Then
$`\int \langle (g \cdot \nabla) v, g \rangle = \int \langle g, (g \cdot \nabla) \varphi \rangle + \int \operatorname{div} \varphi \cdot \Pi F`:
this is $`\mathbb{P} \operatorname{div} F = \operatorname{div} F + \nabla(\Pi F)`, the case
$`G = g \otimes g` of {name}`TauCeti.SolenoidalW1p.divergenceL_apply_eq_of_compLpL_eq`. -/
private theorem integral_inner_weakFDerivL_apply_eq (φ : 𝓓((⊤ : Opens E), E))
    {v : SolenoidalW1p E 2 (volume : Measure E)}
    (hv : ∀ w, (apply ℝ E w).compLpL 2 volume (weakFDerivL E 2 volume v) =
      lerayProjection volume ((apply ℝ E w).compLpL 2 volume
        (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))))
    {g : Lp E 2 (volume : Measure E)} {F : Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    (hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (g x) (g x)) :
    ∫ x, ⟪weakFDerivL E 2 volume v x (g x), g x⟫ =
      (∫ x, ⟪g x, fderiv ℝ (φ : E → E) x (g x)⟫) +
        ∫ x, TestFunction.divergenceCLM φ x *
          pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top F x := by
  -- Pairing a matrix field `A` with `F = g ⊗ g` contracts `A` against `g` on both sides.
  have hpair (A : E → E →L[ℝ] E) :
      ∫ x, (F x).hilbertSchmidtInner (A x) = ∫ x, ⟪g x, A x (g x)⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx, hilbertSchmidtInner_rankOne_left]
  have h := divergenceL_apply_eq_of_compLpL_eq φ hv F
  rw [divergenceL_apply_apply, hpair (weakFDerivL E 2 volume v),
    hpair fun x ↦ fderiv ℝ (φ : E → E) x] at h
  have hcomm : ∫ x, ⟪weakFDerivL E 2 volume v x (g x), g x⟫ =
      ∫ x, ⟪g x, weakFDerivL E 2 volume v x (g x)⟫ :=
    integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
  rw [hcomm]
  linarith

/-- *The convective term against the Leray projection of a test field.* Let $`v \in H^1_{\sigma}(E)`
be the Leray projection of a test field {lean}`φ`, in the sense that its weak derivative is, column
by column, the Leray projection of $`D\varphi`. Then
$`B(u, u) v = -\int \langle u, (u \cdot \nabla) \varphi \rangle - \int \operatorname{div} \varphi \cdot \Pi(u \otimes u)`:
the pressure $`\Pi(u \otimes u)` accounts for the gradient part of {lean}`φ`, which $`\mathbb{P}`
removes. -/
private theorem convectiveFormL_apply_eq_of_compLpL_eq (hd : finrank ℝ E ∈ Icc 2 4)
    (u v : SolenoidalW1p E 2 (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), E))
    (hv : ∀ w, (apply ℝ E w).compLpL 2 volume (weakFDerivL E 2 volume v) =
      lerayProjection volume ((apply ℝ E w).compLpL 2 volume
        (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)))) :
    convectiveFormL hd u u v = -(∫ x, ⟪(toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x,
        fderiv ℝ (φ : E → E) x ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x)⟫) -
      ∫ x, TestFunction.divergenceCLM φ x *
        WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume u) x := by
  set U := subtypeₗᵢ E 2 volume u
  set ū : Lp E 2 (volume : Measure E) := (toLpL E 2 volume u : Lp E 2 (volume : Measure E))
  -- The tensor `F = u ⊗ u` lies in `L²`, since `u ∈ L⁴`.
  set F : Lp (E →L[ℝ] E) 2 (volume : Measure E) :=
    (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holder 2 (WeakDerivStep.toLpFourL hd U)
      (WeakDerivStep.toLpFourL hd U)
  have hū : ⇑ū = ⇑(WeakDerivStep.prev _ U) := by
    simp only [ū, U, coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
  have hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (ū x) (ū x) := by
    filter_upwards [(rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder (r := 2)
      (WeakDerivStep.toLpFourL hd U) (WeakDerivStep.toLpFourL hd U),
      WeakDerivStep.coeFn_toLpFourL hd U] with x h₁ h₂
    rw [h₁, h₂, hū]
  have hP : ∫ x, TestFunction.divergenceCLM φ x *
      pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top F x =
      ∫ x, TestFunction.divergenceCLM φ x * WeakDerivStep.convectivePressure hd.1 U x := by
    refine integral_congr_ae ?_
    filter_upwards [WeakDerivStep.convectivePressure_ae_eq_pressureOperator hd.1 U
      ENNReal.one_lt_two ENNReal.ofNat_ne_top (hF.trans (by rw [hū]))] with x hx
    rw [hx]
  rw [convectiveFormL_apply_apply_eq_neg, convectiveFormL_apply_apply_apply,
    integral_inner_weakFDerivL_apply_eq φ hv hF, hP]
  ring

/-- *The Navier–Stokes equations with a pressure*,
$`\partial_t u + \operatorname{div}(u \otimes u) + \nabla p = \nu \Delta u + f` on
$`(a, b) \times E`, tested against time-independent fields: for every test vector field $`\varphi`,
solenoidal or not, the function $`t \mapsto \int \langle u(t), \varphi \rangle` has the weak
derivative

$`\int \langle f, \varphi \rangle - \nu \int \langle \nabla u, \nabla \varphi \rangle + \int \langle u, (u \cdot \nabla) \varphi \rangle + \int \operatorname{div} \varphi \cdot p`

on $`(a, b)`. Matrices are paired by the Hilbert–Schmidt inner product, and
$`\int \langle u, (u \cdot \nabla) \varphi \rangle = \int \langle u \otimes u, \nabla \varphi \rangle`
is the convective term in divergence form. That is, the equation holds in distributions on
$`(a, b) \times E` when tested against the products $`\psi(t) \varphi(x)` of a scalar test function
$`\psi` on $`(a, b)` and a test vector field $`\varphi`. The predicate itself places no space-time
integrability condition on {lean}`p`. Unlike the weak formulation
{name}`TauCeti.IsNavierStokesWeakSolution`, which is tested only against solenoidal fields, this one
sees the pressure. -/
structure IsNavierStokesSolutionWithPressure (ν : ℝ) (f : ℝ → Lp E 2 (volume : Measure E))
    (p : ℝ → E → ℝ) (a b : ℝ) (u : ℝ → SolenoidalW1p E 2 (volume : Measure E)) : Prop where
  /-- The equation, tested against a test vector field {lean}`φ`. -/
  hasWeakLineDerivOn (φ : 𝓓((⊤ : Opens E), E)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x, φ x⟫)
      (fun t ↦ (∫ x, ⟪f t x, φ x⟫) -
        ν * (∫ x, (weakFDerivL E 2 volume (u t) x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x)) +
        (∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x,
          fderiv ℝ (φ : E → E) x ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)⟫) +
        ∫ x, TestFunction.divergenceCLM φ x * p t x) 1

namespace IsNavierStokesWeakSolution

/-- *Weak solutions solve the Navier–Stokes equations with the pressure $`\Pi(u \otimes u)`.* In
dimension $`d \in \{2, 3, 4\}`, a weak solution {lean}`u` on $`(a, b)` with force
$`f \in L^1(a, b; L^2)` solves
$`\partial_t u + \operatorname{div}(u \otimes u) + \nabla \Pi(u \otimes u) = \nu \Delta u + \mathbb{P}f`
against every test vector field, solenoidal or not, where $`\Pi(u \otimes u)` is
{name}`TauCeti.WeakDerivStep.convectivePressure`. The gradient part $`f - \mathbb{P}f` of the force
is a further gradient term of the pressure
({forward}`TauCeti.IsNavierStokesWeakSolution.isNavierStokesSolutionWithPressure_add`). -/
theorem isNavierStokesSolutionWithPressure (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) :
    IsNavierStokesSolutionWithPressure ν (fun t ↦ lerayProjection volume (f t))
      (fun t ↦ WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t))) a b u := by
  refine ⟨fun φ ↦ ?_⟩
  -- Test the equation in the dual of `H¹_σ(E)` against `v = ℙφ`.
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
  refine (((h.hasWeakLineDerivOn_gelfandDual hd hf).clm_comp (apply ℝ ℝ v)).congr_ae
    (.of_forall fun t ↦ ?_)).congr_ae_deriv (.of_forall fun t ↦ ?_)
  · simp only [apply_apply, gelfandDual_apply, Submodule.coe_inner]
    rw [hpair, lerayProjection_eq_self_iff.2 (toLpL E 2 volume (u t)).property]
  · simp only [apply_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply, hpair, hgrad,
      convectiveFormL_apply_eq_of_compLpL_eq hd (u t) v φ hvD]
    ring

/-- *Weak solutions solve the Navier–Stokes equations with the pressure
$`p = \Pi(u \otimes u) + q`*, where $`\nabla q = f - \mathbb{P}f`. In dimension
$`d \in \{2, 3, 4\}`, let {lean}`u` be a weak solution on $`(a, b)` with force
$`f \in L^1(a, b; L^2)`, and let $`q(t)` have the weak gradient $`f t - \mathbb{P}(f t)` for
$`t \in (a, b)`, as the Helmholtz–Weyl decomposition provides. Then {lean}`u` solves
$`\partial_t u + \operatorname{div}(u \otimes u) + \nabla p = \nu \Delta u + f` against every test
vector field. -/
theorem isNavierStokesSolutionWithPressure_add (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    {q : ℝ → E → ℝ} (hq : ∀ t ∈ Ioo a b, HasWeakFDerivOn volume ⊤ (q t)
      fun x ↦ innerSL ℝ ((f t - lerayProjection volume (f t)) x)) :
    IsNavierStokesSolutionWithPressure ν f
      (fun t x ↦ WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t)) x + q t x)
      a b u := by
  refine ⟨fun φ ↦ ((h.isNavierStokesSolutionWithPressure hd hf).hasWeakLineDerivOn φ).congr_ae_deriv
    ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  -- The gradient `∇q = f - ℙf` turns `∫ div φ · q` into `-∫ ⟪f - ℙf, φ⟫`.
  have hq' := (hq t ht).integral_divergenceCLM_smul_eq_neg_integral φ
  simp only [innerSL_apply_apply, smul_eq_mul] at hq'
  have hsub : ∫ x, ⟪(f t - lerayProjection volume (f t)) x, φ x⟫ =
      (∫ x, ⟪f t x, φ x⟫) - ∫ x, ⟪lerayProjection volume (f t) x, φ x⟫ := by
    rw [← TestFunction.inner_ambientToLp, ← TestFunction.inner_ambientToLp,
      ← TestFunction.inner_ambientToLp, inner_sub_left]
  have hP : Integrable fun x ↦ TestFunction.divergenceCLM φ x *
      WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t)) x :=
    TestFunction.integrable_smul_of_memLp _ (Lp.memLp _)
  have hQ : Integrable fun x ↦ TestFunction.divergenceCLM φ x * q t x :=
    (TestFunction.divergenceCLM φ).integrable_smul (hq t ht).locallyIntegrableOn
  simp only [mul_add, integral_add hP hQ, hq', hsub]
  ring

/-- *The pressure of a weak solution exists, time by time.* In dimension $`d \in \{2, 3, 4\}`, a
weak solution {lean}`u` on $`(a, b)` with force $`f \in L^1(a, b; L^2)` solves
$`\partial_t u + \operatorname{div}(u \otimes u) + \nabla p = \nu \Delta u + f` against every test
vector field, with the pressure $`p = \Pi(u \otimes u) + q` for some $`q` with
$`\nabla q = f - \mathbb{P}f` at every time. Each $`q(t)` is chosen separately, and is fixed only up
to an additive constant, so this gives no space-time measurability or local integrability of $`q` on
$`(a, b) \times E`; a jointly measurable choice is not constructed here. -/
theorem exists_isNavierStokesSolutionWithPressure_add (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) :
    ∃ q : ℝ → E → ℝ, (∀ t, HasWeakFDerivOn volume ⊤ (q t)
      fun x ↦ innerSL ℝ ((f t - lerayProjection volume (f t)) x)) ∧
      IsNavierStokesSolutionWithPressure ν f
        (fun t x ↦ WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t)) x + q t x)
        a b u := by
  choose q hq using fun t ↦ (lerayProjection_eq_iff_exists_hasWeakFDerivOn
    (lerayProjection_apply_mem (μ := (volume : Measure E)) (f t))).1 rfl
  exact ⟨q, hq, h.isNavierStokesSolutionWithPressure_add hd hf fun t _ ↦ hq t⟩

end IsNavierStokesWeakSolution

open Filter Topology in
/-- *The formulation with pressure is equivalent to the definition of weak solutions.* In dimension
$`d \in \{2, 3, 4\}` and for a force $`f \in L^1(a, b; L^2)`, a family {lean}`u` in
$`H^1_{\sigma}(E)` is a weak solution of the Navier–Stokes equations on $`(a, b)` exactly when it
lies in the energy class, attains {lean}`u₀` weakly, and solves
$`\partial_t u + \operatorname{div}(u \otimes u) + \nabla \Pi(u \otimes u) = \nu \Delta u + \mathbb{P}f`
against every test vector field, solenoidal or not. Against solenoidal test fields the pressure term
vanishes and $`\mathbb{P}f` pairs like {lean}`f`. -/
theorem isNavierStokesWeakSolution_iff_isNavierStokesSolutionWithPressure
    (hd : finrank ℝ E ∈ Icc 2 4) (hf : IntegrableOn f (Ioo a b)) :
    IsNavierStokesWeakSolution ν f u₀ a b u ↔
      MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞
        (volume.restrict (Ioo a b)) ∧
      IsNavierStokesSolutionWithPressure ν (fun t ↦ lerayProjection volume (f t))
        (fun t ↦ WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t))) a b u ∧
      ∀ φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E),
        Tendsto (fun t ↦ ∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x, φ x⟫)
          (𝓝[>] a ⊓ ae volume) (𝓝 (∫ x, ⟪(u₀ : Lp E 2 (volume : Measure E)) x, φ x⟫)) := by
  refine ⟨fun h ↦ ⟨h.memLp, h.memLp_top, h.isNavierStokesSolutionWithPressure hd hf, h.tendsto⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, fun φ hφ ↦ ?_, h₄⟩⟩
  refine (h₃.hasWeakLineDerivOn φ).congr_ae_deriv (.of_forall fun t ↦ ?_)
  -- A solenoidal `φ` has no divergence, and it is its own Leray projection.
  have hPf : ∫ x, ⟪lerayProjection volume (f t) x, φ x⟫ = ∫ x, ⟪f t x, φ x⟫ := by
    rw [← TestFunction.inner_ambientToLp, inner_lerayProjection_left_eq_right,
      lerayProjection_eq_self_iff.2 (ambientToLp_mem_solenoidalLp_iff.2 hφ),
      TestFunction.inner_ambientToLp]
  simp only [TestFunction.mem_solenoidalSubmodule_iff.1 hφ, FunLike.coe_zero, Pi.zero_apply,
    zero_mul, integral_zero, add_zero, hPf]

end Pressure

end WeakSolution

end TauCeti
