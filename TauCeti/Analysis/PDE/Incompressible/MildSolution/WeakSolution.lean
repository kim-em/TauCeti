/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Data.ENNReal.Holder
import TauCeti.Analysis.PDE.Incompressible.MildSolution.LinearStokes
import TauCeti.Analysis.PDE.Incompressible.MildSolution.ProdiSerrin
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak solutions of the Navier–Stokes equations in the plane are mild solutions

Let $`E` be a real inner product space of dimension two with Lebesgue measure and let $`\nu > 0`.
This file proves that a weak solution $`u` of the Navier–Stokes equations on $`(0, T) \times E` with
no force and initial value $`u_0 \in L^2_{\sigma}(E)` ({name}`TauCeti.IsNavierStokesWeakSolution`)
is a mild solution:

$`u(t) = e^{\nu t\Delta} u_0 - \int_0^t e^{\nu(t-s)\Delta} \mathbb{P} \operatorname{div} (u \otimes u)(s) \, ds`

for almost every $`t \in (0, T)`, with the Duhamel integral taken in $`L^4(E; E)`
({name}`TauCeti.IsNavierStokesMildSolutionAE`). By Ladyzhenskaya's inequality the solution lies in
$`L^4(0, T; L^4)` ({name}`TauCeti.IsNavierStokesWeakSolution.memLp_four_of_finrank_eq_two`), which
in the plane is the Prodi–Serrin class $`2/4 + 2/4 = 1`, so it is the only mild solution there with
the datum $`u_0`. Together with the continuity of planar weak solutions in $`L^2`
({name}`TauCeti.IsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_finrank_eq_two`), this
identifies the weak solution with the mild solution in $`C([0, T]; L^2) \cap L^4((0, T) \times E)`.

The $`L^4`-valued path of the theorems is any $`U` with $`U(t) = u(t)` almost everywhere for almost
every $`t`. The embedding {name}`TauCeti.WeakDerivStep.toLpFourL` of $`H^1(E; E)` into $`L^4`
provides one.

## Main results

* {forward}`TauCeti.IsNavierStokesWeakSolution.isNavierStokesMildSolutionAE_of_finrank_eq_two`: in
  the plane a weak solution with no force is a mild solution at almost every time.
* {forward}`TauCeti.IsNavierStokesWeakSolution.ae_eq_of_isNavierStokesMildSolutionAE_of_finrank_eq_two`:
  it is the only mild solution in $`L^4(0, T; L^4)` with its initial datum.

## The argument

Since $`\operatorname{div}(u) = 0`, the convective term $`B(u, u) = \mathbb{P} (u \cdot \nabla) u`
is the functional $`v \mapsto -\int \langle u \otimes u, \nabla v \rangle` on $`H^1_{\sigma}(E)`,
which is $`\operatorname{div}(u \otimes u)`
({name}`TauCeti.SolenoidalW1p.convectiveFormL_apply_apply_eq_divergenceL`). So the Gelfand-triple
equation $`\partial_t u = \nu\Delta u - B(u, u)` of a weak solution says that $`u` solves the linear
Stokes system with the matrix force $`F = -(u \otimes u)`
({name}`TauCeti.IsNavierStokesWeakSolution.isLinearStokesSolution`). In the plane
$`F \in L^2(0, T; L^2)` by Ladyzhenskaya's inequality, so Duhamel's formula for the linear Stokes
system with a divergence force
({name}`TauCeti.IsLinearStokesSolution.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL`)
gives the integral equation in $`L^2` at every time at which its Duhamel integral converges in
$`L^2`. The operator $`e^{\tau\Delta} \mathbb{P} \operatorname{div}` has norm of order
$`\tau^{-1/2}` from $`L^2` to $`L^2` and $`\tau^{-3/4}` from $`L^2` to $`L^4`. Both are bounded by a
multiple of $`\tau^{-3/4}` for $`\tau < T`, so both Duhamel integrals converge at almost every time
({name}`TauCeti.ae_intervalIntegrable_oseenConvolutionL_tensorLpL_four`) and agree there
({name}`TauCeti.oseenDuhamel_ae_eq`).

## References

* G. P. Galdi, _An introduction to the Navier–Stokes initial-boundary value problem_, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, 1–70, Theorem 4.1
  (uniqueness and regularity of planar weak solutions).
* P. G. Lemarié-Rieusset, _The Navier–Stokes Problem in the 21st Century_, 2nd ed., CRC Press,
  2023, Chapter 12 (weak solutions and the integral equation).
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787, §2.1
  (the Oseen kernel and Duhamel's formula).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace IsNavierStokesWeakSolution

variable {ν a b T : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} {U : ℝ → Lp E 4 (volume : Measure E)}

/-- *Weak solutions in the plane are mild solutions.* In dimension two, let $`\nu > 0` and let
{lean}`u` be a weak solution of the Navier–Stokes equations on $`(0, T)` with no force and initial
value $`u_0 \in L^2_{\sigma}(E)`. Every $`L^4` path {lean}`U` that agrees with {lean}`u` almost
everywhere in space at almost every time, such as its image under
{name}`TauCeti.WeakDerivStep.toLpFourL`, solves the integral equation
$`U(t) = e^{\nu t\Delta} u_0 - \int_0^t e^{\nu(t-s)\Delta} \mathbb{P} \operatorname{div} (U \otimes U)(s) \, ds`
at almost every $`t \in (0, T)`, with the integral in $`L^4`. -/
theorem isNavierStokesMildSolutionAE_of_finrank_eq_two (hd : finrank ℝ E = 2) (hν : 0 < ν)
    (h : IsNavierStokesWeakSolution ν 0 u₀ 0 T u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) :
    IsNavierStokesMildSolutionAE 2 ENNReal.ofNat_ne_top ν T (u₀ : Lp E 2 (volume : Measure E))
      U := by
  have hd' : finrank ℝ E ∈ Icc 2 4 := by rw [hd]; norm_num
  have hU₄ := h.memLp_four_of_finrank_eq_two hd huU
  lift ν to ℝ≥0 using hν.le
  have hν₀ : ν ≠ 0 := by exact_mod_cast hν.ne'
  have hL := h.isLinearStokesSolution hd' integrableOn_zero huU
  have hF : MemLp (fun t ↦ -tensorLpL 2 (U t) (U t)) 2 (volume.restrict (Ioo 0 T)) :=
    (-tensorLpL (E := E) 2).memLp_of_bilin 2 hU₄ hU₄
  obtain ⟨w, hw, hwu, hw₀⟩ := h.exists_continuousOn_ae_eq_of_finrank_eq_two hd integrableOn_zero
  rw [isNavierStokesMildSolutionAE_iff]
  filter_upwards [huU, hwu, ae_restrict_mem measurableSet_Ioo,
    ae_intervalIntegrable_oseenConvolutionL_tensorLpL_four hν le_rfl ENNReal.ofNat_ne_top
      (e := 1 / 4) (by norm_num) (by rw [hd, ENNReal.toReal_ofNat]; ring) hU₄ hU₄,
    ae_intervalIntegrable_oseenConvolutionL_tensorLpL_four hν (ENNReal.HolderTriple.le 4 4 2)
      ENNReal.ofNat_ne_top le_rfl (by rw [hd, ENNReal.toReal_ofNat]; norm_num) hU₄ hU₄]
    with t hUt hwt ht h₂ h₄
  -- Duhamel's formula for the linear Stokes system, with its Oseen integral in `L²`.
  have hO : IntegrableOn (fun s ↦ oseenConvolutionL le_rfl ((ν : ℝ) * (t - s))
      (-tensorLpL 2 (U s) (U s))) (Ioc 0 t) := by
    simpa only [map_neg, Pi.neg_def] using
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).1 h₂).neg
  have key := hL.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL hν₀ integrableOn_zero hF
    hw hwu (Ioo_subset_Icc_self ht) hO
  simp only [Pi.zero_apply, map_zero, integral_zero, add_zero, sub_zero, hw₀, map_neg,
    integral_neg, ← sub_eq_add_neg,
    coe_realOperator_stokesSemigroup_apply] at key
  rw [← intervalIntegral.integral_of_le ht.1.le, ← oseenDuhamel_def] at key
  rw [← hwt] at key
  rw [key] at hUt
  -- The Oseen integrals in `L²` and in `L⁴` agree.
  refine hUt.symm.trans ((Lp.coeFn_sub _ _).trans ?_)
  filter_upwards [oseenDuhamel_ae_eq (le_rfl : (2 : ℝ≥0∞) ≤ 2) (ENNReal.HolderTriple.le 4 4 2)
    ht.1.le h₂ h₄] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, hx]

/-- *Uniqueness of mild solutions in the plane.* In dimension two, let $`\nu > 0` and let {lean}`u`
be a weak solution of the Navier–Stokes equations on $`(0, T)` with no force and initial value
$`u_0 \in L^2_{\sigma}(E)`, and {lean}`U` an $`L^4` path that agrees with {lean}`u` almost
everywhere in space at almost every time. Every mild solution $`V \in L^4(0, T; L^4)` at almost
every time with the datum {lean}`u₀` agrees with {lean}`U` at almost every time. -/
theorem ae_eq_of_isNavierStokesMildSolutionAE_of_finrank_eq_two (hd : finrank ℝ E = 2)
    (hν : 0 < ν) (h : IsNavierStokesWeakSolution ν 0 u₀ 0 T u)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t)
    {V : ℝ → Lp E 4 (volume : Measure E)}
    (hV : IsNavierStokesMildSolutionAE 2 ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) V)
    (hV₄ : MemLp V 4 (volume.restrict (Ioo 0 T))) :
    V =ᵐ[volume.restrict (Ioo 0 T)] U :=
  hV.ae_eq (h.isNavierStokesMildSolutionAE_of_finrank_eq_two hd hν huU) (q := 4) (by norm_num)
    (by rw [hd]; norm_num) hν (by simpa using hV₄)
    (by simpa using h.memLp_four_of_finrank_eq_two hd huU)

end IsNavierStokesWeakSolution

end TauCeti
