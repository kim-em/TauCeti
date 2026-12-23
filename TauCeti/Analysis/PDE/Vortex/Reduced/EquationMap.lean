/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Existence
public import TauCeti.Analysis.PDE.Vortex.Reduced.Regularity
public import TauCeti.Analysis.Sobolev.BesselPotential.Exp
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.Analysis.Polynomial.AtInfinity
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.Polynomial.NormSq
import TauCeti.Analysis.PDE.Vortex.Reduced.Functional
import TauCeti.Analysis.PDE.Vortex.Reduced.Sobolev
import TauCeti.Analysis.Polynomial.Sobolev
import TauCeti.Analysis.Sobolev.BesselPotential.Laplacian.Basic
import TauCeti.Topology.ContinuousMap.Bounded.Normed
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced vortex equation as a smooth map between Sobolev spaces

Let $`P` be a complex polynomial of degree $`m \ge 1`, and put

$`h = \|P\|^2 / (1 + \|P\|^2)`,    $`g = 2 \|P'\|^2 / (1 + \|P\|^2)^2`,    $`k = (h - 1) / 8 + g`.

Taubes's plane vortex with zero divisor $`P` is reconstructed from the solution $`w` of the reduced
equation

$`\Delta w = (h \exp(2w) - 1) / 8 + g = h (\exp(2w) - 1) / 8 + k`

({name}`TauCeti.Vortex.reducedSource`). This file sets the equation on the Bessel-potential scale:
for $`s > 1`, so that $`H^s(\mathbb{C})` is an algebra, the map

$`N(w) = -\Delta w + h (\exp(2w) - 1) / 8 + k`,    $`N : H^{s+2}(\mathbb{C}) \to H^s(\mathbb{C})`

({forward}`TauCeti.Vortex.reducedEquationMap`) is well defined and smooth. The coefficient $`h` does
not decay at infinity, but $`1 - h = (1 + \|P\|^2)^{-1}` and $`k` lie in every $`H^s(\mathbb{C})`
({name}`Polynomial.inv_one_add_norm_eval_sq_mem_realSobolevFunctions`,
{name}`TauCeti.Vortex.backgroundSource_mem_realSobolevFunctions`), and
$`h(\exp(2w) - 1) = (\exp(2w) - 1) - (1 - h)(\exp(2w) - 1)` is built from the smooth exponential
{name}`BesselPotentialSpace.expSubOne` and the product {name}`BesselPotentialSpace.mulCLM` of
$`H^s(\mathbb{C})`.

The map is $`C^{\infty}`, indeed $`C^{\infty}` over $`\mathbb{C}`
({forward}`TauCeti.Vortex.contDiff_reducedEquationMap`), and its derivative at $`w` is the
Schrödinger operator

$`DN(w) v = -\Delta v + h \exp(2w) v / 4`

({forward}`TauCeti.Vortex.hasFDerivAt_reducedEquationMap`,
{forward}`TauCeti.Vortex.fderiv_reducedEquationMap`, {forward}`TauCeti.Vortex.reducedEquationDeriv`,
{forward}`TauCeti.Vortex.coeFn_inclusionLp_reducedEquationDeriv`). The $`L^2` function of $`N(w)` is
$`-\Delta w + h (\exp(2w) - 1) / 8 + k`
({forward}`TauCeti.Vortex.coeFn_inclusionLp_reducedEquationMap`), the residual of the reduced
equation, so a zero of $`N` is an almost-everywhere, possibly complex-valued, solution. Conversely,
the element of $`H^{s+2}(\mathbb{C})` of a classical real square-integrable solution is a zero of
$`N` ({forward}`TauCeti.Vortex.reducedEquationMap_eq_zero_of_laplacian_eq`), and Taubes's solution
gives one ({forward}`TauCeti.Vortex.exists_reducedEquationMap_eq_zero`).

This file does not invert $`DN(w)`. The implicit-function-theorem argument making the solution of
the reduced equation depend smoothly on the divisor
({name (scope := "TauCeti.Analysis.PDE.Vortex.Reduced.SmoothDependence")}`TauCeti.Vortex.contDiff_sobolevReducedSolution`,
in {module -checked}`TauCeti.Analysis.PDE.Vortex.Reduced.SmoothDependence`) inverts instead the
linearization of the map $`\Phi : \mathbb{C}^m \times H^2(\mathbb{C}) \to L^2(\mathbb{C})` of the
second part of the file.

## Smooth dependence on the divisor

For a monic polynomial $`P_c = X^m + c_{m-1} X^{m-1} + \cdots + c_0` of degree $`m \ge 1`, with
coefficients $`c \in \mathbb{C}^m` ({name}`TauCeti.Polynomial.monicOfCoeff` applied to $`c`), the
coefficients $`c` are the symmetric coordinates of the divisor in
$`\operatorname{Sym}^m \mathbb{C}`, so collisions of zeros are included. The second part of the file
realizes the reduced equation for $`P_c` as a map

$`\Phi : \mathbb{C}^m \times H^2(\mathbb{C}) \to L^2(\mathbb{C})`,
$`\Phi(c, u) = \Delta u - h_c (\exp(2u) - 1) / 8 - k_c`

({forward}`TauCeti.Vortex.reducedEquationMapOfCoeff`), on the complexified Sobolev space
$`H^2(\mathbb{C})`, and proves that it is smooth jointly in the coefficients and the correction
({forward}`TauCeti.Vortex.contDiff_reducedEquationMapOfCoeff`), with partial derivative in $`u`

$`D_u \Phi(c, u) v = \Delta v - h_c \exp(2u) v / 4`

({forward}`TauCeti.Vortex.hasFDerivAt_reducedEquationMapOfCoeff`,
{forward}`TauCeti.Vortex.coeFn_reducedLinearizationOfCoeff`). At a real $`C^2` correction $`u = w`,
$`\Phi(c, w) = 0` exactly when $`w` solves the reduced equation classically
({forward}`TauCeti.Vortex.reducedEquationMapOfCoeff_eq_zero_iff`). The reduced solution $`w_c` of
$`P_c` ({name}`TauCeti.Vortex.reducedSolution`) lies in $`H^2(\mathbb{C})`, as $`u_c` =
{forward_lean (ns := TauCeti.Vortex)}`TauCeti.Vortex.sobolevReducedSolution c`, and is such a zero
({forward}`TauCeti.Vortex.reducedEquationMapOfCoeff_sobolevReducedSolution`).

The coefficients enter only through the defect $`\varphi_c = 1 - h_c = (1 + \|P_c\|^2)^{-1}`
({forward}`TauCeti.Vortex.backgroundDefect`), as a bounded continuous multiplier and as an element
of $`L^2`, and through $`k_c \in L^2`. Smoothness of $`c \mapsto \varphi_c` and $`c \mapsto k_c` is
proved without estimating any derivative in $`c` pointwise. Fix $`c_0` and write
$`\varphi_0 = \varphi_{c_0}`. Expanding $`P_c` in its coefficients,

$`\rho_c = (1 + \|P_c\|^2) \varphi_0 = \varphi_0 + \sum_{i, j \le m} \operatorname{conj}(a_i(c)) a_j(c) \operatorname{conj}(z)^i z^j \varphi_0`,

where $`a_i(c)` are the coefficients of $`P_c`, is a polynomial in $`c` and
$`\operatorname{conj}(c)` with values in the Banach algebra of bounded continuous functions, since
$`\|z\|^{i + j} \le C (1 + \|P_0\|^2)` for $`i, j \le m`. It equals $`1` at $`c_0`, so it is
invertible near $`c_0`, and there

$`\varphi_c = \varphi_0 \rho_c^{-1}`,
$`2 \|P_c'\|^2 \varphi_c^2 = 2 \sigma_c \rho_c^{-2} \varphi_0`, $`\sigma_c = \|P_c'\|^2 \varphi_0`,

with $`\sigma_c` another polynomial in $`c`. Inversion is smooth in a complete normed algebra and
multiplication of $`L^2` by bounded continuous functions is a bounded bilinear map
({name}`BoundedContinuousFunction.mulLpL`), so $`c \mapsto \varphi_c` is smooth into the bounded
continuous functions and $`c \mapsto \varphi_c, k_c` are smooth into $`L^2`
({forward}`TauCeti.Vortex.contDiff_backgroundDefect_monicOfCoeff`,
{forward}`TauCeti.Vortex.contDiff_backgroundDefectLp`,
{forward}`TauCeti.Vortex.contDiff_backgroundSourceLp`).

## Main definitions

* {forward}`TauCeti.Vortex.sobolevBackgroundDefect`: the coefficient $`1 - h = (1 + \|P\|^2)^{-1}`
  in $`H^s(\mathbb{C})`.
* {forward}`TauCeti.Vortex.sobolevBackgroundSource`: the source $`k` in $`H^s(\mathbb{C})`.
* {forward}`TauCeti.Vortex.reducedEquationMap`: the map
  $`N : H^{s+2}(\mathbb{C}) \to H^s(\mathbb{C})`.
* {forward}`TauCeti.Vortex.reducedEquationDeriv`: its derivative $`-\Delta + h \exp (2w) / 4` at
  $`w`.
* {forward_lean}`TauCeti.Vortex.backgroundDefect P`: the bounded continuous function
  $`(1 + \|P\|^2)^{-1}`.
* {forward}`TauCeti.Vortex.backgroundDefectLp` at $`c` (with hypothesis hm),
  {forward}`TauCeti.Vortex.backgroundSourceLp` at $`c` (with hypothesis hm): $`\varphi_c` and $`k_c`
  as elements of $`L^2(\mathbb{C})`.
* {forward}`TauCeti.Vortex.reducedEquationMapOfCoeff` at $`c` and $`u` (with hypothesis hm): the map
  $`\Phi(c, u)`.
* {forward_lean}`TauCeti.Vortex.reducedLinearizationOfCoeff c u`: its partial derivative in $`u`.
* {forward_lean}`TauCeti.Vortex.sobolevReducedSolution c`: the reduced solution $`w_c` of $`P_c` as
  an element of $`H^2(\mathbb{C})`.

## Main results

* {forward}`TauCeti.Vortex.hasFDerivAt_reducedEquationMap`,
  {forward}`TauCeti.Vortex.fderiv_reducedEquationMap`: the derivative of $`N`.
* {forward}`TauCeti.Vortex.contDiff_reducedEquationMap`: $`N` is $`C^{\infty}`.
* {forward}`TauCeti.Vortex.coeFn_inclusionLp_reducedEquationMap`: the $`L^2` function of $`N(w)`.
* {forward}`TauCeti.Vortex.reducedEquationMap_eq_zero_of_laplacian_eq`,
  {forward}`TauCeti.Vortex.exists_reducedEquationMap_eq_zero`: solutions of the reduced equation are
  zeros of $`N`.
* {forward}`TauCeti.Vortex.contDiff_of_coeFn_eq_backgroundDefect_pow_mul`: a family of $`L^2`
  functions $`\varphi_c^n a`, with $`a` fixed, is smooth in $`c`.
* {forward}`TauCeti.Vortex.contDiff_reducedEquationMapOfCoeff`: $`\Phi` is smooth on
  $`\mathbb{C}^m \times H^2(\mathbb{C})`.
* {forward}`TauCeti.Vortex.hasFDerivAt_reducedEquationMapOfCoeff`,
  {forward}`TauCeti.Vortex.coeFn_reducedLinearizationOfCoeff`: its partial derivative in $`u` is
  $`v \mapsto \Delta v - h_c \exp(2u) v / 4`.
* {forward}`TauCeti.Vortex.reducedEquationMapOfCoeff_eq_zero_iff`: at a real $`C^2` correction,
  $`\Phi(c, u) = 0` is the classical reduced equation.
* {forward}`TauCeti.Vortex.reducedEquationMapOfCoeff_sobolevReducedSolution`: $`\Phi(c, u_c) = 0`.

## References

* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg-Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III, Section 4.
-/

public section

noncomputable section

open BesselPotentialSpace TemperedDistribution MeasureTheory Filter
open scoped BesselPotentialSpace Laplacian ContDiff

namespace TauCeti.Vortex

variable {P : Polynomial ℂ} {s : ℝ}

/-- The coefficient $`1 - h = (1 + \|P\|^2)^{-1}` of the reduced vortex equation, with
$`h` = {lean}`TauCeti.Vortex.backgroundWeight (P.eval ·)`, as an element of $`H^s(\mathbb{C})`. -/
def sobolevBackgroundDefect (hm : 0 < P.natDegree) (hs : 0 ≤ s) : H^{s}(ℂ) :=
  ofRealSobolevFunction hs (Polynomial.inv_one_add_norm_eval_sq_mem_realSobolevFunctions hm s)

/-- The $`L^2` function of {lean}`sobolevBackgroundDefect hm hs` is $`(1 + \|P\|^2)^{-1}`. -/
theorem coeFn_inclusionLp_sobolevBackgroundDefect (hm : 0 < P.natDegree) (hs : 0 ≤ s) :
    ⇑(inclusionLp hs (sobolevBackgroundDefect hm hs)) =ᵐ[(volume : Measure ℂ)]
      fun z ↦ (((1 + ‖P.eval z‖ ^ 2)⁻¹ : ℝ) : ℂ) :=
  coeFn_inclusionLp_ofRealSobolevFunction hs _

/-- The source $`k = (h - 1) / 8 + g` of the reduced vortex equation,
{lean}`TauCeti.Vortex.backgroundSource (P.eval ·)`, as an element of $`H^s(\mathbb{C})`. -/
def sobolevBackgroundSource (hm : 0 < P.natDegree) (hs : 0 ≤ s) : H^{s}(ℂ) :=
  ofRealSobolevFunction hs (backgroundSource_mem_realSobolevFunctions hm s)

/-- The $`L^2` function of {lean}`sobolevBackgroundSource hm hs` is
{lean}`TauCeti.Vortex.backgroundSource (P.eval ·)`. -/
theorem coeFn_inclusionLp_sobolevBackgroundSource (hm : 0 < P.natDegree) (hs : 0 ≤ s) :
    ⇑(inclusionLp hs (sobolevBackgroundSource hm hs)) =ᵐ[(volume : Measure ℂ)]
      fun z ↦ (backgroundSource (P.eval ·) z : ℂ) :=
  coeFn_inclusionLp_ofRealSobolevFunction hs _

/-- Multiplication by $`h = 1 - (1 + \|P\|^2)^{-1}` on $`H^s(\mathbb{C})`: the $`L^2` function of
$`x - (1 + \|P\|^2)^{-1} x` is $`h x`. -/
private theorem coeFn_inclusionLp_sub_mulCLM_sobolevBackgroundDefect (hm : 0 < P.natDegree)
    (hs : 1 < s) (x : H^{s}(ℂ)) :
    ⇑(inclusionLp (by linarith)
        (x - mulCLM (finrank_real_complex_lt_two_mul hs)
          (sobolevBackgroundDefect hm (by linarith)) x))
      =ᵐ[(volume : Measure ℂ)]
      fun z ↦ (backgroundWeight (P.eval ·) z : ℂ) * inclusionLp (by linarith) x z := by
  have h0 : (0 : ℝ) ≤ s := by linarith
  have hφx := coeFn_toLp_inclusion_mulCLM (finrank_real_complex_lt_two_mul hs) h0
    (sobolevBackgroundDefect hm h0) x
  simp only [toLp_inclusion] at hφx
  filter_upwards [coeFn_inclusionLp_sub_ae_eq h0 EventuallyEq.rfl hφx,
    coeFn_inclusionLp_sobolevBackgroundDefect hm h0] with z h₁ h₂
  rw [h₁, h₂]
  have hN : (1 + (‖P.eval z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity :
      (1 + ‖P.eval z‖ ^ 2 : ℝ) ≠ 0)
  simp only [backgroundWeight_def]
  push_cast
  field_simp
  ring

/-- *The reduced vortex equation on the Sobolev scale.* For a polynomial {lean}`P` of positive
degree and $`s > 1`, the map $`N : H^{s+2}(\mathbb{C}) \to H^s(\mathbb{C})`,

$`N(w) = -\Delta w + h (\exp(2w) - 1) / 8 + k`,

with $`h = \|P\|^2 / (1 + \|P\|^2)` and $`k = (h - 1) / 8 + 2 \|P'\|^2 / (1 + \|P\|^2)^2`. The
$`L^2` function of $`N(w)` is the residual of the reduced equation
$`\Delta w = (h \exp(2w) - 1) / 8 + 2 \|P'\|^2 / (1 + \|P\|^2)^2`
({forward}`TauCeti.Vortex.coeFn_inclusionLp_reducedEquationMap`), so a zero of $`N` is an
almost-everywhere, possibly complex-valued, solution, and the element of $`H^{s+2}(\mathbb{C})` of a
classical real square-integrable solution is a zero
({forward}`TauCeti.Vortex.reducedEquationMap_eq_zero_of_laplacian_eq`). Here $`h(\exp(2w) - 1)` is
computed as $`(1 - (1 - h)) (\exp(2w) - 1)`, since $`1 - h`, unlike $`h`, lies in
$`H^s(\mathbb{C})`.
-/
def reducedEquationMap (hm : 0 < P.natDegree) (hs : 1 < s) (w : H^{s + 2}(ℂ)) : H^{s}(ℂ) :=
  -laplacianCLM s w + (8⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H^{s}(ℂ) -
      mulCLM (finrank_real_complex_lt_two_mul hs) (sobolevBackgroundDefect hm (by linarith)))
    (expSubOne (finrank_real_complex_lt_two_mul hs) ((2 : ℂ) • inclusion (by linarith) w)) +
    sobolevBackgroundSource hm (by linarith)

/-- The defining formula of {name}`TauCeti.Vortex.reducedEquationMap`:
$`N(w) = -\Delta w + (1 - (1 - h)) (\exp(2w) - 1) / 8 + k`. -/
theorem reducedEquationMap_def (hm : 0 < P.natDegree) (hs : 1 < s) (w : H^{s + 2}(ℂ)) :
    reducedEquationMap hm hs w = -laplacianCLM s w + (8⁻¹ : ℂ) •
      (ContinuousLinearMap.id ℂ H^{s}(ℂ) - mulCLM (finrank_real_complex_lt_two_mul hs)
        (sobolevBackgroundDefect hm (by linarith)))
      (expSubOne (finrank_real_complex_lt_two_mul hs) ((2 : ℂ) • inclusion (by linarith) w)) +
    sobolevBackgroundSource hm (by linarith) :=
  (rfl)

/-- *The linearized reduced vortex equation.* The derivative of
{name}`TauCeti.Vortex.reducedEquationMap` at {lean}`w`, the operator
$`v \mapsto -\Delta v + h \exp(2w) v / 4`
({forward}`TauCeti.Vortex.coeFn_inclusionLp_reducedEquationDeriv`), computed as
$`-\Delta v + (1 - (1 - h)) (1 + (\exp(2w) - 1)) v / 4`. -/
def reducedEquationDeriv (hm : 0 < P.natDegree) (hs : 1 < s) (w : H^{s + 2}(ℂ)) :
    H^{s + 2}(ℂ) →L[ℂ] H^{s}(ℂ) :=
  -laplacianCLM s + (4⁻¹ : ℂ) • ((ContinuousLinearMap.id ℂ H^{s}(ℂ) -
      mulCLM (finrank_real_complex_lt_two_mul hs) (sobolevBackgroundDefect hm (by linarith))) ∘L
    (ContinuousLinearMap.id ℂ H^{s}(ℂ) + mulCLM (finrank_real_complex_lt_two_mul hs)
      (expSubOne (finrank_real_complex_lt_two_mul hs) ((2 : ℂ) • inclusion (by linarith) w))) ∘L
    inclusion (by linarith))

/-- The operator {name}`TauCeti.Vortex.reducedEquationDeriv` applied to {lean}`v`:
$`DN(w) v = -\Delta v + (1 - (1 - h)) (v + (\exp(2w) - 1) v) / 4`. -/
theorem reducedEquationDeriv_apply (hm : 0 < P.natDegree) (hs : 1 < s) (w v : H^{s + 2}(ℂ)) :
    reducedEquationDeriv hm hs w v = -laplacianCLM s v + (4⁻¹ : ℂ) •
      (ContinuousLinearMap.id ℂ H^{s}(ℂ) - mulCLM (finrank_real_complex_lt_two_mul hs)
        (sobolevBackgroundDefect hm (by linarith)))
      (inclusion (by linarith) v + mulCLM (finrank_real_complex_lt_two_mul hs)
        (expSubOne (finrank_real_complex_lt_two_mul hs) ((2 : ℂ) • inclusion (by linarith) w))
        (inclusion (by linarith) v)) :=
  (rfl)

/-- *The derivative of the reduced vortex equation*: at {lean}`w`, the derivative of
{name}`TauCeti.Vortex.reducedEquationMap` is {name}`TauCeti.Vortex.reducedEquationDeriv`,
$`v \mapsto -\Delta v + h \exp(2w) v / 4`. -/
theorem hasFDerivAt_reducedEquationMap (hm : 0 < P.natDegree) (hs : 1 < s) (w : H^{s + 2}(ℂ)) :
    HasFDerivAt (reducedEquationMap hm hs) (reducedEquationDeriv hm hs w) w := by
  have hs' := finrank_real_complex_lt_two_mul hs
  set ι : H^{s + 2}(ℂ) →L[ℂ] H^{s}(ℂ) := inclusion (by linarith)
  set A : H^{s}(ℂ) →L[ℂ] H^{s}(ℂ) := ContinuousLinearMap.id ℂ H^{s}(ℂ) -
    mulCLM hs' (sobolevBackgroundDefect hm (by linarith))
  have h₁ : HasFDerivAt ((2 : ℂ) • ⇑ι) ((2 : ℂ) • ι) w := ι.hasFDerivAt.const_smul _
  have h₂ := (A.hasFDerivAt.comp w ((hasFDerivAt_expSubOne hs' _).comp w h₁)).const_smul (8⁻¹ : ℂ)
  have h₃ := ((laplacianCLM s).hasFDerivAt.neg.add h₂).add_const
    (sobolevBackgroundSource hm (by linarith : (0 : ℝ) ≤ s))
  refine h₃.congr_fderiv ?_
  ext v
  simp only [reducedEquationDeriv_apply, _root_.add_apply, _root_.neg_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul, A, ι]
  norm_num

/-- The derivative of {name}`TauCeti.Vortex.reducedEquationMap` at {lean}`w` is
{name}`TauCeti.Vortex.reducedEquationDeriv`. -/
theorem fderiv_reducedEquationMap (hm : 0 < P.natDegree) (hs : 1 < s) (w : H^{s + 2}(ℂ)) :
    fderiv ℂ (reducedEquationMap hm hs) w = reducedEquationDeriv hm hs w :=
  (hasFDerivAt_reducedEquationMap hm hs w).fderiv

/-- *The reduced vortex equation is a smooth map* $`H^{s+2}(\mathbb{C}) \to H^s(\mathbb{C})`,
$`s > 1`: it is $`C^{\infty}` over $`\mathbb{C}`. -/
theorem contDiff_reducedEquationMap (hm : 0 < P.natDegree) (hs : 1 < s) :
    ContDiff ℂ ∞ (reducedEquationMap hm hs) := by
  have hs' := finrank_real_complex_lt_two_mul hs
  exact ((laplacianCLM s).contDiff.neg.add
    (((ContinuousLinearMap.id ℂ H^{s}(ℂ) - mulCLM hs' (sobolevBackgroundDefect hm
      (by linarith))).contDiff.comp ((contDiff_expSubOne hs').comp
        ((inclusion (by linarith)).contDiff.const_smul (2 : ℂ)))).const_smul _)).add
    contDiff_const

/-- The $`L^2` function of $`\exp (2w) - 1` in $`H^s(\mathbb{C})`, for $`w \in H^{s+2}(\mathbb{C})`.
-/
private theorem coeFn_inclusionLp_expSubOne_two_smul (hs : 1 < s) (w : H^{s + 2}(ℂ)) :
    ⇑(inclusionLp (by linarith)
        (expSubOne (finrank_real_complex_lt_two_mul hs) ((2 : ℂ) • inclusion (by linarith) w)))
      =ᵐ[(volume : Measure ℂ)] fun z ↦ Complex.exp (2 * inclusionLp (by linarith) w z) - 1 := by
  have h0 : (0 : ℝ) ≤ s := by linarith
  have hι : s ≤ s + 2 := by linarith
  have he := coeFn_toLp_inclusion_expSubOne (finrank_real_complex_lt_two_mul hs) h0
    ((2 : ℂ) • inclusion hι w)
  simp only [toLp_inclusion] at he
  filter_upwards [he, coeFn_inclusionLp_smul_ae_eq h0 (2 : ℂ) (u := inclusion hι w)
    EventuallyEq.rfl] with z h₁ h₂
  rw [h₁, h₂, smul_eq_mul, inclusionLp_inclusion]

/-- The $`L^2` function of {name}`TauCeti.Vortex.reducedEquationMap`: for
$`w \in H^{s+2}(\mathbb{C})`, with $`L^2` function $`w(z)`, the $`L^2` function of $`N(w)` is
$`-\Delta w + h (\exp(2w) - 1) / 8 + k`, where $`h` =
{lean}`TauCeti.Vortex.backgroundWeight (P.eval ·)` and $`k` =
{lean}`TauCeti.Vortex.backgroundSource (P.eval ·)`. For a real {lean}`w` this is $`-\Delta w` plus
{name}`TauCeti.Vortex.reducedSource` applied to $`P` and $`w`. -/
theorem coeFn_inclusionLp_reducedEquationMap (hm : 0 < P.natDegree) (hs : 1 < s)
    (w : H^{s + 2}(ℂ)) :
    ⇑(inclusionLp (by linarith) (reducedEquationMap hm hs w)) =ᵐ[(volume : Measure ℂ)] fun z ↦
      -inclusionLp (by linarith) (laplacianCLM s w) z +
        (backgroundWeight (P.eval ·) z : ℂ) *
          (Complex.exp (2 * inclusionLp (by linarith) w z) - 1) / 8 +
        (backgroundSource (P.eval ·) z : ℂ) := by
  have hs' := finrank_real_complex_lt_two_mul hs
  have h0 : (0 : ℝ) ≤ s := by linarith
  have he := coeFn_inclusionLp_expSubOne_two_smul hs w
  set e := expSubOne hs' ((2 : ℂ) • inclusion (by linarith) w)
  have hN := coeFn_inclusionLp_add_ae_eq h0 (coeFn_inclusionLp_add_ae_eq h0
    (coeFn_inclusionLp_neg_ae_eq h0 (u := laplacianCLM s w) EventuallyEq.rfl)
    (coeFn_inclusionLp_smul_ae_eq h0 8⁻¹
      (coeFn_inclusionLp_sub_mulCLM_sobolevBackgroundDefect hm hs e)))
    (coeFn_inclusionLp_sobolevBackgroundSource hm h0)
  filter_upwards [hN, he] with z h₁ h₂
  rw [reducedEquationMap_def]
  simp only [_root_.sub_apply, ContinuousLinearMap.id_apply]
  rw [h₁, h₂, smul_eq_mul]
  ring

/-- The $`L^2` function of {name}`TauCeti.Vortex.reducedEquationDeriv`: for
$`w, v \in H^{s+2}(\mathbb{C})`, with $`L^2` functions $`w(z)` and $`v(z)`, the derivative
$`DN(w) v` has $`L^2` function $`-\Delta v + h \exp(2w) v / 4`, where $`h` =
{lean}`TauCeti.Vortex.backgroundWeight (P.eval ·)`. -/
theorem coeFn_inclusionLp_reducedEquationDeriv (hm : 0 < P.natDegree) (hs : 1 < s)
    (w v : H^{s + 2}(ℂ)) :
    ⇑(inclusionLp (by linarith) (reducedEquationDeriv hm hs w v)) =ᵐ[(volume : Measure ℂ)]
      fun z ↦ -inclusionLp (by linarith) (laplacianCLM s v) z +
        (backgroundWeight (P.eval ·) z : ℂ) * Complex.exp (2 * inclusionLp (by linarith) w z) *
          inclusionLp (by linarith) v z / 4 := by
  have hs' := finrank_real_complex_lt_two_mul hs
  have h0 : (0 : ℝ) ≤ s := by linarith
  have he := coeFn_inclusionLp_expSubOne_two_smul hs w
  set ι : H^{s + 2}(ℂ) →L[ℂ] H^{s}(ℂ) := inclusion (by linarith)
  set e := expSubOne hs' ((2 : ℂ) • ι w)
  set X := ι v + mulCLM hs' e (ι v)
  -- The `L²` function of `X = (1 + (exp (2w) - 1)) v` is `exp (2w) v`.
  have hX : ⇑(inclusionLp h0 X) =ᵐ[(volume : Measure ℂ)]
      fun z ↦ Complex.exp (2 * inclusionLp (by linarith) w z) * inclusionLp (by linarith) v z := by
    have heι := coeFn_toLp_inclusion_mulCLM hs' h0 e (ι v)
    simp only [toLp_inclusion] at heι
    filter_upwards [coeFn_inclusionLp_add_ae_eq h0 EventuallyEq.rfl heι, he] with z h₁ h₂
    rw [h₁, h₂, inclusionLp_inclusion]
    ring
  have hD : reducedEquationDeriv hm hs w v =
      -laplacianCLM s v + (4⁻¹ : ℂ) • (X - mulCLM hs' (sobolevBackgroundDefect hm h0) X) := by
    simp only [reducedEquationDeriv_apply, _root_.sub_apply, ContinuousLinearMap.id_apply, X,
      e, ι]
  rw [hD]
  filter_upwards [coeFn_inclusionLp_add_ae_eq h0
      (coeFn_inclusionLp_neg_ae_eq h0 (u := laplacianCLM s v) EventuallyEq.rfl)
      (coeFn_inclusionLp_smul_ae_eq h0 4⁻¹
        (coeFn_inclusionLp_sub_mulCLM_sobolevBackgroundDefect hm hs X)), hX] with z h₁ h₂
  rw [h₁, h₂, smul_eq_mul]
  ring

/-- *Solutions of the reduced equation are zeros of {name}`TauCeti.Vortex.reducedEquationMap`.* Let
{lean}`w` be a real $`C^2` solution of the reduced equation
$`\Delta w = \operatorname{reducedSource}(P, w)` whose class {lean}`W` lies in
$`H^{s+2}(\mathbb{C})`. Then $`N(W) = 0`. -/
theorem reducedEquationMap_eq_zero_of_laplacian_eq (hm : 0 < P.natDegree) (hs : 1 < s)
    {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w) (hΔ : ∀ z, Δ w z = reducedSource P w z)
    {W : H^{s + 2}(ℂ)}
    (hW : ⇑(inclusionLp (by linarith) W) =ᵐ[(volume : Measure ℂ)] fun z ↦ (w z : ℂ)) :
    reducedEquationMap hm hs W = 0 := by
  have h0 : (0 : ℝ) ≤ s := by linarith
  have hN := coeFn_inclusionLp_reducedEquationMap hm hs W
  have hL := coeFn_inclusionLp_laplacianCLM_ae_eq h0 hw hW
  refine inclusionLp_injective h0 (Lp.ext ?_)
  rw [map_zero]
  filter_upwards [hN, hL, hW, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, Pi.zero_apply, hΔ z, reducedSource_def]
  push_cast
  ring

/-- *The reduced vortex equation has a zero in every $`H^{s+2}(\mathbb{C})`.* Taubes's smooth
solution $`w` of the reduced equation
({name}`TauCeti.Vortex.exists_contDiff_memLp_laplacian_eq_reduced`) has its class $`W` in
$`H^{s+2}(\mathbb{C})`, and $`N(W) = 0`. -/
theorem exists_reducedEquationMap_eq_zero (hm : 0 < P.natDegree) (hs : 1 < s) :
    ∃ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧ (∀ z, Δ w z = reducedSource P w z) ∧ ∃ W : H^{s + 2}(ℂ),
      ⇑(inclusionLp (by linarith) W) =ᵐ[(volume : Measure ℂ)] (fun z ↦ (w z : ℂ)) ∧
        reducedEquationMap hm hs W = 0 := by
  obtain ⟨w, hw, hw2, -, heq⟩ := exists_contDiff_memLp_laplacian_eq_reduced hm
  have hΔ (z : ℂ) : Δ w z = reducedSource P w z := by
    rw [heq z, reducedSource_def, backgroundSource_def]
    ring
  have hmem := mem_realSobolevFunctions_of_laplacian_eq_reduced hm (hw.of_le (by simp)) hw2 heq
    (s + 2)
  have hW := coeFn_inclusionLp_ofRealSobolevFunction (by linarith) hmem
  exact ⟨w, hw, hΔ, _, hW,
    reducedEquationMap_eq_zero_of_laplacian_eq hm hs (hw.of_le (by simp)) hΔ hW⟩

/-! ## Smooth dependence on the divisor -/

section OfCoeff

open Complex _root_.MeasureTheory Module Filter BesselPotentialSpace BoundedContinuousFunction
  TauCeti.Polynomial
open _root_.Polynomial (X eval_eq_sum_range')
open scoped BesselPotentialSpace ContDiff Topology ComplexConjugate ENNReal Laplacian

/-! ### The defect of the background weight -/

/-- The defect $`1 - h = (1 + \|P\|^2)^{-1}` of the background weight $`h = \|P\|^2 / (1 + \|P\|^2)`
({name}`TauCeti.Vortex.backgroundWeight`), as a bounded continuous complex function. -/
def backgroundDefect (P : _root_.Polynomial ℂ) : ℂ →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun z ↦ (((1 + ‖P.eval z‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_const.add (P.continuous.norm.pow 2)).inv₀
      fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖P.eval z‖ ^ 2).ne')) 1 fun z ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (P.eval z)])

/-- The values of the defect $`(1 + \|P\|^2)^{-1}`. -/
@[simp]
theorem backgroundDefect_apply (P : _root_.Polynomial ℂ) (z : ℂ) :
    backgroundDefect P z = (((1 + ‖P.eval z‖ ^ 2)⁻¹ : ℝ) : ℂ) :=
  (rfl)

/-- $`1 + \|P(z)\|^2 \ne 0`, as a complex number. -/
private theorem one_add_norm_sq_ne_zero (P : _root_.Polynomial ℂ) (z : ℂ) :
    (1 + (‖P.eval z‖ : ℂ) ^ 2) ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖P.eval z‖ ^ 2).ne'

/-- The source $`k = (h - 1) / 8 + 2 \|P'\|^2 / (1 + \|P\|^2)^2` in terms of the defect
$`\varphi = 1 - h`: $`k = -\varphi / 8 + 2 \|P'\|^2 \varphi^2`. -/
theorem backgroundSource_eq_backgroundDefect (P : _root_.Polynomial ℂ) (z : ℂ) :
    (backgroundSource (P.eval ·) z : ℂ) = -8⁻¹ * backgroundDefect P z +
      2 * ((‖P.derivative.eval z‖ ^ 2 : ℝ) : ℂ) * backgroundDefect P z ^ 2 := by
  rw [backgroundSource_def, backgroundWeight_eq_one_sub_inv, _root_.Polynomial.deriv,
    backgroundDefect_apply]
  have := one_add_norm_sq_ne_zero P z
  push_cast
  field_simp
  ring

/-! ### Expansion in the coefficients -/

section Expansion

variable (P₀ : _root_.Polynomial ℂ)

/-- For $`i, j \le \deg P_0`, the function $`\operatorname{conj}(z)^i z^j / (1 + \|P_0(z)\|^2)` is
bounded. -/
private theorem exists_norm_monomialWeight_le (hP₀ : P₀ ≠ 0) {i j : ℕ} (hi : i ≤ P₀.natDegree)
    (hj : j ≤ P₀.natDegree) :
    ∃ C, ∀ z : ℂ, ‖conj z ^ i * z ^ j * backgroundDefect P₀ z‖ ≤ C := by
  have hdeg {k : ℕ} (hk : k ≤ P₀.natDegree) :
      ((X : _root_.Polynomial ℂ) ^ k).degree ≤ P₀.degree := by
    rw [_root_.Polynomial.degree_X_pow, _root_.Polynomial.degree_eq_natDegree hP₀]
    exact_mod_cast hk
  obtain ⟨Ci, hCi0, hCi⟩ := _root_.Polynomial.exists_norm_eval_le_mul_one_add_norm_eval (hdeg hi)
  obtain ⟨Cj, hCj0, hCj⟩ := _root_.Polynomial.exists_norm_eval_le_mul_one_add_norm_eval (hdeg hj)
  refine ⟨2 * (Ci * Cj), fun z ↦ ?_⟩
  have hpos : 0 < 1 + ‖P₀.eval z‖ ^ 2 := by positivity
  simp only [backgroundDefect_apply, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  set a := ‖P₀.eval z‖
  have hzi : ‖z‖ ^ i ≤ Ci * (1 + a) := by simpa using hCi z
  have hzj : ‖z‖ ^ j ≤ Cj * (1 + a) := by simpa using hCj z
  calc ‖z‖ ^ i * ‖z‖ ^ j ≤ Ci * (1 + a) * (Cj * (1 + a)) :=
        mul_le_mul hzi hzj (by positivity) (by positivity)
    _ = Ci * Cj * (1 + a) ^ 2 := by ring
    _ ≤ Ci * Cj * (2 * (1 + a ^ 2)) := by
        gcongr; nlinarith [sq_nonneg (a - 1)]
    _ = 2 * (Ci * Cj) * (1 + a ^ 2) := by ring

/-- The bounded continuous function $`\operatorname{conj}(z)^i z^j / (1 + \|P_0(z)\|^2)` for
$`i, j \le n \le \deg P_0`. -/
private def monomialWeight (hP₀ : P₀ ≠ 0) {n : ℕ} (hn : n ≤ P₀.natDegree) (i j : Fin (n + 1)) :
    ℂ →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun z ↦ conj z ^ (i : ℕ) * z ^ (j : ℕ) * backgroundDefect P₀ z)
    (by fun_prop) _ (exists_norm_monomialWeight_le P₀ hP₀ (i.is_le.trans hn)
      (j.is_le.trans hn)).choose_spec

/-- The bounded continuous function $`\|Q\|^2 / (1 + \|P_0\|^2)` of a polynomial $`Q` with
coefficients {lean}`a`, as the quadratic form
$`\sum \operatorname{conj}(a(i)) a(j) \operatorname{conj}(z)^i z^j / (1 + \|P_0(z)\|^2)` in
{lean}`a`.
-/
private def normSqWeight (hP₀ : P₀ ≠ 0) {n : ℕ} (hn : n ≤ P₀.natDegree) (a : Fin (n + 1) → ℂ) :
    ℂ →ᵇ ℂ :=
  ∑ i, ∑ j, (conj (a i) * a j) • monomialWeight P₀ hP₀ hn i j

private theorem normSqWeight_apply (hP₀ : P₀ ≠ 0) {n : ℕ} (hn : n ≤ P₀.natDegree)
    {Q : _root_.Polynomial ℂ} (hQ : Q.natDegree < n + 1) (z : ℂ) :
    normSqWeight P₀ hP₀ hn (fun i ↦ Q.coeff i) z =
      ((‖Q.eval z‖ ^ 2 : ℝ) : ℂ) * backgroundDefect P₀ z := by
  rw [← RCLike.ofReal_eq_complex_ofReal, _root_.Polynomial.ofReal_norm_eval_sq_eq_sum hQ,
    Finset.sum_mul, normSqWeight]
  simp only [_root_.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul, monomialWeight, coe_ofNormedAddCommGroup]
  ring

/-- The quadratic form {name}`normSqWeight` depends smoothly on coefficients that depend smoothly on
a parameter. -/
private theorem contDiff_normSqWeight (hP₀ : P₀ ≠ 0) {n : ℕ} (hn : n ≤ P₀.natDegree)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : Y → Fin (n + 1) → ℂ}
    (ha : ∀ i, ContDiff ℝ ∞ fun y ↦ a y i) :
    ContDiff ℝ ∞ fun y ↦ normSqWeight P₀ hP₀ hn (a y) := by
  unfold normSqWeight
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact (((Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp (ha i)).mul
    (ha j)).smul contDiff_const

end Expansion

/-! ### Degree bounds for $`P_c` and $`P_c'` -/

section Coefficients

variable {m : ℕ}

private theorem natDegree_monicOfCoeff_lt (c : Fin m → ℂ) : (monicOfCoeff c).natDegree < m + 1 := by
  rw [natDegree_monicOfCoeff]
  exact Nat.lt_succ_self m

private theorem natDegree_derivative_monicOfCoeff_lt (c : Fin m → ℂ) :
    (monicOfCoeff c).derivative.natDegree < m + 1 :=
  (_root_.Polynomial.natDegree_derivative_le _).trans_lt
    ((Nat.sub_le _ _).trans_lt (natDegree_monicOfCoeff_lt c))

end Coefficients

/-! ### The defect and the source as functions of the coefficients -/

section Family

variable {m : ℕ}

/-- $`(1 + \|P_c\|^2)^{-1}` is square integrable when $`m \ge 1`. -/
theorem memLp_backgroundDefect_monicOfCoeff (hm : 0 < m) (c : Fin m → ℂ) :
    MemLp (backgroundDefect (monicOfCoeff c)) 2 volume := by
  have h := (_root_.Polynomial.memLp_inv_one_add_norm_eval_sq
    (P := monicOfCoeff c) (by rwa [natDegree_monicOfCoeff])).ofReal (K := ℂ)
  exact h.ae_eq (.of_forall fun z ↦ by simp)

/-- The source $`k_c` of the reduced equation, as a complex function, is square integrable when
$`m \ge 1`. -/
theorem memLp_backgroundSource_monicOfCoeff (hm : 0 < m) (c : Fin m → ℂ) :
    MemLp (fun z ↦ (backgroundSource ((monicOfCoeff c).eval ·) z : ℂ)) 2 volume := by
  have h := (memLp_two_mul_norm_derivative_eval_sq_div_sub_inv_div_eight
    (P := monicOfCoeff c) (by rwa [natDegree_monicOfCoeff])).ofReal (K := ℂ)
  refine h.ae_eq (.of_forall fun z ↦ ?_)
  beta_reduce
  congr 1
  rw [backgroundSource_def, backgroundWeight_eq_one_sub_inv, _root_.Polynomial.deriv]
  ring

/-- The defect $`\varphi_c = (1 + \|P_c\|^2)^{-1}` as an element of $`L^2(\mathbb{C})`, for
$`m \ge 1`. -/
def backgroundDefectLp (hm : 0 < m) (c : Fin m → ℂ) : Lp ℂ 2 (volume : Measure ℂ) :=
  (memLp_backgroundDefect_monicOfCoeff hm c).toLp _

/-- The source $`k_c = (h_c - 1) / 8 + 2 \|P_c'\|^2 / (1 + \|P_c\|^2)^2` of the reduced equation
({name}`TauCeti.Vortex.backgroundSource`) as an element of $`L^2(\mathbb{C})`, for $`m \ge 1`. -/
def backgroundSourceLp (hm : 0 < m) (c : Fin m → ℂ) : Lp ℂ 2 (volume : Measure ℂ) :=
  (memLp_backgroundSource_monicOfCoeff hm c).toLp _

/-- The $`L^2` function of {lean}`backgroundDefectLp hm c` is $`(1 + \|P_c\|^2)^{-1}`. -/
theorem coeFn_backgroundDefectLp (hm : 0 < m) (c : Fin m → ℂ) :
    backgroundDefectLp hm c =ᵐ[volume] backgroundDefect (monicOfCoeff c) :=
  MemLp.coeFn_toLp _

/-- The $`L^2` function of {lean}`backgroundSourceLp hm c` is the source $`k_c`. -/
theorem coeFn_backgroundSourceLp (hm : 0 < m) (c : Fin m → ℂ) :
    backgroundSourceLp hm c =ᵐ[volume]
      fun z ↦ (backgroundSource ((monicOfCoeff c).eval ·) z : ℂ) :=
  MemLp.coeFn_toLp _

end Family

/-! ### Smoothness of the defect and the source in the coefficients -/

section Smooth

variable {m : ℕ}

/-- The local representation of the coefficient dependence near {lean}`c₀`: with
$`\rho_c = (1 + \|P_c\|^2) \varphi_0` and $`\sigma_c = \|P_c'\|^2 \varphi_0`, where
$`\varphi_0 = \varphi_{c_0}`, both polynomial in $`c` and $`\operatorname{conj}(c)`. Since
$`\rho_{c_0} = 1`, $`\rho_c` is invertible near {lean}`c₀`, with smooth inverse, and there
$`\varphi_c = \varphi_0 \rho_c^{-1}`. -/
private theorem exists_local_repr (c₀ : Fin m → ℂ) :
    ∃ ρ σ : (Fin m → ℂ) → ℂ →ᵇ ℂ, ContDiff ℝ ∞ σ ∧
      ContDiffAt ℝ ∞ (fun c ↦ Ring.inverse (ρ c)) c₀ ∧
      (∀ᶠ c in 𝓝 c₀, backgroundDefect (monicOfCoeff c) =
        backgroundDefect (monicOfCoeff c₀) * Ring.inverse (ρ c)) ∧
      ∀ c z, σ c z = ((‖(monicOfCoeff c).derivative.eval z‖ ^ 2 : ℝ) : ℂ) *
        backgroundDefect (monicOfCoeff c₀) z := by
  set P₀ := monicOfCoeff c₀ with hP₀c
  have hP₀ : P₀ ≠ 0 := (monic_monicOfCoeff c₀).ne_zero
  have hn : m ≤ P₀.natDegree := (natDegree_monicOfCoeff c₀).ge
  set ρ : (Fin m → ℂ) → ℂ →ᵇ ℂ :=
    fun c ↦ backgroundDefect P₀ + normSqWeight P₀ hP₀ hn fun i ↦ (monicOfCoeff c).coeff i
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.add (contDiff_normSqWeight P₀ hP₀ hn
    fun i ↦ (contDiff_coeff_monicOfCoeff i).restrict_scalars ℝ)
  have hρz (c : Fin m → ℂ) (z : ℂ) :
      ρ c z = ((1 + ‖(monicOfCoeff c).eval z‖ ^ 2 : ℝ) : ℂ) * backgroundDefect P₀ z := by
    rw [add_apply, normSqWeight_apply P₀ hP₀ hn (natDegree_monicOfCoeff_lt c),
      Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]
  have hρ₀ : ρ c₀ = 1 := by
    ext z
    rw [hρz, ← hP₀c, backgroundDefect_apply, one_apply]
    have := one_add_norm_sq_ne_zero P₀ z
    push_cast
    field_simp
  -- `ρ` is `1` at `c₀`, so it is a unit near `c₀` and its inverse is smooth there.
  have hinv : ContDiffAt ℝ ∞ (fun c ↦ Ring.inverse (ρ c)) c₀ := by
    have := contDiffAt_ringInverse ℝ (n := ∞) (1 : (ℂ →ᵇ ℂ)ˣ)
    rw [Units.val_one, ← hρ₀] at this
    exact this.comp c₀ hρ.contDiffAt
  have hunit : ∀ᶠ c in 𝓝 c₀, IsUnit (ρ c) := hρ.continuous.continuousAt.preimage_mem_nhds
    (Units.isOpen.mem_nhds ((hρ₀ ▸ isUnit_one : IsUnit (ρ c₀))))
  -- Near `c₀`, `φ_c = φ₀ ρ_c⁻¹`.
  have hdef : ∀ᶠ c in 𝓝 c₀, backgroundDefect (monicOfCoeff c) =
      backgroundDefect P₀ * Ring.inverse (ρ c) := by
    filter_upwards [hunit] with c hc
    ext z
    rw [mul_apply, ringInverse_apply hc, Ring.inverse_eq_inv, hρz, backgroundDefect_apply,
      backgroundDefect_apply]
    have := one_add_norm_sq_ne_zero (monicOfCoeff c) z
    have := one_add_norm_sq_ne_zero P₀ z
    push_cast
    field_simp
  refine ⟨ρ, fun c ↦ normSqWeight P₀ hP₀ hn fun i ↦ (monicOfCoeff c).derivative.coeff i,
    contDiff_normSqWeight P₀ hP₀ hn
      fun i ↦ (contDiff_coeff_derivative_monicOfCoeff i).restrict_scalars ℝ,
    hinv, hdef, fun c z ↦ ?_⟩
  exact normSqWeight_apply P₀ hP₀ hn (natDegree_derivative_monicOfCoeff_lt c) z

/-- *The defect depends smoothly on the coefficients*, as a bounded continuous function. -/
theorem contDiff_backgroundDefect_monicOfCoeff :
    ContDiff ℝ ∞ fun c : Fin m → ℂ ↦ backgroundDefect (monicOfCoeff c) := by
  refine contDiff_iff_contDiffAt.2 fun c₀ ↦ ?_
  obtain ⟨ρ, -, -, hinv, hdef, -⟩ := exists_local_repr c₀
  exact (contDiffAt_const.mul hinv).congr_of_eventuallyEq hdef

/-- *Powers of the defect times a fixed function depend smoothly on the coefficients in
$`L^2(\mathbb{C})`.* If the $`L^2` function of $`f(c)` is $`\varphi_c^n a` for a fixed function
{lean}`a`, then $`c \mapsto f c` is smooth. Near $`c_0`,
$`\varphi_c^n a = \psi_c^n \varphi_{c_0}^n a` with $`\psi_c = \rho_c^{-1}` bounded continuous and
smooth at $`c_0`. -/
theorem contDiff_of_coeFn_eq_backgroundDefect_pow_mul
    {f : (Fin m → ℂ) → Lp ℂ 2 (volume : Measure ℂ)} (n : ℕ) (a : ℂ → ℂ)
    (hf : ∀ c, f c =ᵐ[volume] fun z ↦ backgroundDefect (monicOfCoeff c) z ^ n * a z) :
    ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun c₀ ↦ ?_
  obtain ⟨ρ, -, -, hinv, hdef, -⟩ := exists_local_repr c₀
  refine (((((mulLpL (𝕜 := ℂ) (E := ℂ) volume 2).flip (f c₀)).restrictScalars ℝ).contDiff
    |>.contDiffAt).comp c₀ (hinv.pow n)).congr_of_eventuallyEq ?_
  filter_upwards [hdef] with c hc
  refine Lp.ext ?_
  filter_upwards [hf c, coeFn_mulLpL volume 2 (Ring.inverse (ρ c) ^ n) (f c₀), hf c₀]
    with z h₁ h₂ h₃
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.flip_apply]
  rw [h₁, h₂, h₃, hc, mul_apply, pow_apply, smul_eq_mul, mul_pow]
  ring

/-- *The defect depends smoothly on the coefficients*, as an element of $`L^2(\mathbb{C})`. -/
theorem contDiff_backgroundDefectLp (hm : 0 < m) :
    ContDiff ℝ ∞ (backgroundDefectLp (m := m) hm) :=
  contDiff_of_coeFn_eq_backgroundDefect_pow_mul 1 1 fun c ↦
    (coeFn_backgroundDefectLp hm c).trans (.of_forall fun z ↦ by simp)

/-- *The source depends smoothly on the coefficients*, as an element of $`L^2(\mathbb{C})`. -/
theorem contDiff_backgroundSourceLp (hm : 0 < m) :
    ContDiff ℝ ∞ (backgroundSourceLp (m := m) hm) := by
  refine contDiff_iff_contDiffAt.2 fun c₀ ↦ ?_
  obtain ⟨ρ, σ, hσ, hinv, hdef, hσz⟩ := exists_local_repr c₀
  have hmul : ContDiffAt ℝ ∞
      (fun c ↦ mulLpL volume 2 (σ c * Ring.inverse (ρ c) ^ 2)
        (backgroundDefectLp hm c₀)) c₀ :=
    ((((mulLpL (𝕜 := ℂ) (E := ℂ) volume 2).flip
      (backgroundDefectLp hm c₀)).restrictScalars ℝ).contDiff.contDiffAt).comp c₀
      (hσ.contDiffAt.mul (hinv.pow 2))
  refine (((contDiff_backgroundDefectLp hm).contDiffAt.const_smul (-(8⁻¹ : ℂ))).add
    (hmul.const_smul (2 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [hdef] with c hc
  refine Lp.ext ?_
  filter_upwards [coeFn_backgroundSourceLp hm c, Lp.coeFn_add ((-(8⁻¹ : ℂ)) •
      backgroundDefectLp hm c) ((2 : ℂ) • mulLpL volume 2
        (σ c * Ring.inverse (ρ c) ^ 2)
        (backgroundDefectLp hm c₀)),
    Lp.coeFn_smul (-(8⁻¹ : ℂ)) (backgroundDefectLp hm c),
    Lp.coeFn_smul (2 : ℂ) (mulLpL volume 2 (σ c * Ring.inverse (ρ c) ^ 2)
      (backgroundDefectLp hm c₀)),
    coeFn_backgroundDefectLp hm c,
    coeFn_mulLpL volume 2 (σ c * Ring.inverse (ρ c) ^ 2) (backgroundDefectLp hm c₀),
    coeFn_backgroundDefectLp hm c₀] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₅, h₆, h₇,
    backgroundSource_eq_backgroundDefect, hc, mul_apply, mul_apply, pow_apply, hσz]
  simp only [smul_eq_mul]
  ring

end Smooth

/-! ### The reduced equation map -/

section EquationMap

variable {m : ℕ}

/-- $`\dim \mathbb{C} = 2 < 2 \cdot 2`: $`H^2(\mathbb{C})` is an algebra. -/
private theorem finrank_lt : (finrank ℝ ℂ : ℝ) < 2 * 2 :=
  finrank_real_complex_lt_two_mul one_lt_two

/-- The nonlinearity $`\exp (2u) - 1` as an element of $`H^2(\mathbb{C})`. -/
private def expTwo (u : H^{2}(ℂ)) : H^{2}(ℂ) :=
  expSubOne finrank_lt ((2 : ℂ) • u)

private theorem contDiff_expTwo : ContDiff ℂ ∞ expTwo :=
  (contDiff_expSubOne finrank_lt).comp (contDiff_id.const_smul (2 : ℂ))

/-- If the $`L^2` function of $`u \in H^2(\mathbb{C})` is a real $`C^2` function {lean}`w`, then the
$`L^2` function of its Laplacian in $`H^0(\mathbb{C})` is $`\Delta w`. -/
private theorem coeFn_inclusionLp_laplacianCLM_inclusion {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w)
    {u : H^{2}(ℂ)} (hu : ⇑(inclusionLp zero_le_two u) =ᵐ[volume] fun z ↦ (w z : ℂ)) :
    ⇑(inclusionLp le_rfl (laplacianCLM 0 (inclusion (by norm_num) u))) =ᵐ[volume]
      fun z ↦ (Δ w z : ℂ) :=
  coeFn_inclusionLp_laplacianCLM_ae_eq le_rfl hw (by rwa [inclusionLp_inclusion])

/-- The $`L^2` function of {lean}`expTwo u` is almost everywhere $`\exp (2u) - 1`. -/
private theorem coeFn_inclusionLp_expTwo (u : H^{2}(ℂ)) :
    ⇑(inclusionLp zero_le_two (expTwo u)) =ᵐ[volume]
      fun z ↦ Complex.exp (2 * inclusionLp zero_le_two u z) - 1 := by
  have he := coeFn_toLp_inclusion_expSubOne finrank_lt zero_le_two ((2 : ℂ) • u)
  simp only [toLp_inclusion] at he
  filter_upwards [he, coeFn_inclusionLp_smul_ae_eq zero_le_two (2 : ℂ) (u := u) .rfl] with z h₁ h₂
  rw [expTwo, h₁, h₂, smul_eq_mul]

/-- Multiplication of $`L^2(\mathbb{C})` by the background weight $`h_c = 1 - \varphi_c`. -/
private def backgroundWeightMulL (c : Fin m → ℂ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  ContinuousLinearMap.id ℂ _ - mulLpL volume 2 (backgroundDefect (monicOfCoeff c))

private theorem backgroundWeightMulL_apply (c : Fin m → ℂ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    backgroundWeightMulL c f = f - mulLpL volume 2 (backgroundDefect (monicOfCoeff c)) f :=
  rfl

/-- {lean}`backgroundWeightMulL c f` is almost everywhere $`h_c f`. -/
private theorem coeFn_backgroundWeightMulL (c : Fin m → ℂ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    backgroundWeightMulL c f =ᵐ[volume]
      fun z ↦ (backgroundWeight ((monicOfCoeff c).eval ·) z : ℂ) * f z := by
  filter_upwards [Lp.coeFn_sub f (mulLpL volume 2 (backgroundDefect (monicOfCoeff c)) f),
    coeFn_mulLpL volume 2 (backgroundDefect (monicOfCoeff c)) f] with z h₁ h₂
  rw [backgroundWeightMulL_apply, h₁, Pi.sub_apply, h₂, backgroundDefect_apply,
    backgroundWeight_eq_one_sub_inv, smul_eq_mul]
  push_cast
  ring

/-- *The reduced vortex equation map.* For $`m \ge 1`, coefficients $`c \in \mathbb{C}^m` and
$`u \in H^2(\mathbb{C})`, the defect
$`\Phi(c, u) = \Delta u - h_c (\exp(2u) - 1) / 8 - k_c \in L^2(\mathbb{C})` of the reduced equation
for the zero divisor of $`P_c` = {lean}`TauCeti.Polynomial.monicOfCoeff c`
({forward}`TauCeti.Vortex.coeFn_reducedEquationMapOfCoeff`). Here $`h_c (\exp (2u) - 1)` is written
as $`(\exp (2u) - 1) - \varphi_c (\exp (2u) - 1)` with the bounded defect $`\varphi_c = 1 - h_c`. -/
def reducedEquationMapOfCoeff (hm : 0 < m) (c : Fin m → ℂ) (u : H^{2}(ℂ)) :
    Lp ℂ 2 (volume : Measure ℂ) :=
  inclusionLp le_rfl (laplacianCLM 0 (inclusion (by norm_num) u)) -
    (8⁻¹ : ℂ) • backgroundWeightMulL c (inclusionLp zero_le_two (expTwo u)) -
    backgroundSourceLp hm c

/-- *The values of the reduced equation map.* $`\Phi(c, u)` is almost everywhere
$`\Delta u - h_c (\exp(2u) - 1) / 8 - k_c`, where $`\Delta u` is the Laplacian of
$`u \in H^2(\mathbb{C})`, and $`h_c (\exp (2u) - 1) / 8 + k_c` is
{name}`TauCeti.Vortex.reducedSource` when {lean}`u` is real. -/
theorem coeFn_reducedEquationMapOfCoeff (hm : 0 < m) (c : Fin m → ℂ) (u : H^{2}(ℂ)) :
    reducedEquationMapOfCoeff hm c u =ᵐ[volume] fun z ↦
      inclusionLp le_rfl (laplacianCLM 0 (inclusion (by norm_num) u)) z -
        (backgroundWeight ((monicOfCoeff c).eval ·) z : ℂ) *
          (Complex.exp (2 * inclusionLp zero_le_two u z) - 1) / 8 -
        (backgroundSource ((monicOfCoeff c).eval ·) z : ℂ) := by
  set H := backgroundWeightMulL c (inclusionLp zero_le_two (expTwo u))
  filter_upwards [Lp.coeFn_sub (inclusionLp le_rfl (laplacianCLM 0 (inclusion (by norm_num) u)) -
      (8⁻¹ : ℂ) • H) (backgroundSourceLp hm c),
    Lp.coeFn_sub (inclusionLp le_rfl (laplacianCLM 0 (inclusion (by norm_num) u))) ((8⁻¹ : ℂ) • H),
    Lp.coeFn_smul (8⁻¹ : ℂ) H, coeFn_backgroundWeightMulL c (inclusionLp zero_le_two (expTwo u)),
    coeFn_inclusionLp_expTwo u, coeFn_backgroundSourceLp hm c]
    with z h₁ h₂ h₃ h₄ h₅ h₆
  simp only [reducedEquationMapOfCoeff]
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, Pi.smul_apply, h₄, h₅, h₆, smul_eq_mul]
  ring

/-- *The reduced vortex equation map is smooth* jointly in the coefficients $`c \in \mathbb{C}^m`
and the correction $`u \in H^2(\mathbb{C})`. -/
theorem contDiff_reducedEquationMapOfCoeff (hm : 0 < m) :
    ContDiff ℝ ∞ fun p : (Fin m → ℂ) × H^{2}(ℂ) ↦ reducedEquationMapOfCoeff hm p.1 p.2 := by
  have hE : ContDiff ℝ ∞ fun p : (Fin m → ℂ) × H^{2}(ℂ) ↦ inclusionLp zero_le_two (expTwo p.2) :=
    (((inclusionLp zero_le_two).contDiff.comp contDiff_expTwo).restrict_scalars ℝ).comp
      contDiff_snd
  have hΔ : ContDiff ℝ ∞ fun p : (Fin m → ℂ) × H^{2}(ℂ) ↦
      inclusionLp le_rfl (laplacianCLM 0 (inclusion (by norm_num) p.2)) :=
    ((((inclusionLp le_rfl).comp ((laplacianCLM 0).comp (inclusion (by norm_num)))).restrictScalars
      ℝ).contDiff).comp contDiff_snd
  have hmul : ContDiff ℝ ∞ fun p : (Fin m → ℂ) × H^{2}(ℂ) ↦
      mulLpL volume 2 (backgroundDefect (monicOfCoeff p.1))
        (inclusionLp zero_le_two (expTwo p.2)) :=
    ((mulLpL (𝕜 := ℂ) (E := ℂ) volume 2).isBoundedBilinearMap.contDiff.restrict_scalars ℝ).comp
      ((contDiff_backgroundDefect_monicOfCoeff.comp contDiff_fst).prodMk hE)
  simp only [reducedEquationMapOfCoeff, backgroundWeightMulL_apply]
  exact (hΔ.sub ((hE.sub hmul).const_smul (8⁻¹ : ℂ))).sub
    ((contDiff_backgroundSourceLp hm).comp contDiff_fst)

/-- The partial derivative $`D_u \Phi(c, u)` of the reduced equation map in {lean}`u`:
$`v \mapsto \Delta v - h_c \exp(2u) v / 4`
({forward}`TauCeti.Vortex.coeFn_reducedLinearizationOfCoeff`). -/
def reducedLinearizationOfCoeff (c : Fin m → ℂ) (u : H^{2}(ℂ)) :
    H^{2}(ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (inclusionLp le_rfl).comp ((laplacianCLM 0).comp (inclusion (by norm_num))) -
    (4⁻¹ : ℂ) • ((backgroundWeightMulL c).comp (inclusionLp zero_le_two)).comp
      (ContinuousLinearMap.id ℂ _ + mulCLM finrank_lt (expTwo u))

/-- *The partial derivative of the reduced equation map in the correction.* -/
theorem hasFDerivAt_reducedEquationMapOfCoeff (hm : 0 < m) (c : Fin m → ℂ) (u : H^{2}(ℂ)) :
    HasFDerivAt (reducedEquationMapOfCoeff hm c) (reducedLinearizationOfCoeff c u) u := by
  have hexp : HasFDerivAt expTwo
      ((2 : ℂ) • (ContinuousLinearMap.id ℂ _ + mulCLM finrank_lt (expTwo u))) u := by
    refine ((hasFDerivAt_expSubOne finrank_lt ((2 : ℂ) • u)).comp u
      ((hasFDerivAt_id u).const_smul (2 : ℂ))).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, expTwo]
  set A : H^{2}(ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
    (backgroundWeightMulL c).comp (inclusionLp zero_le_two)
  have hA : HasFDerivAt (fun u ↦ A (expTwo u)) (A.comp ((2 : ℂ) •
      (ContinuousLinearMap.id ℂ _ + mulCLM finrank_lt (expTwo u)))) u :=
    A.hasFDerivAt.comp u hexp
  have h := ((((inclusionLp le_rfl).comp ((laplacianCLM 0).comp
    (inclusion (by norm_num)))).hasFDerivAt (x := u)).sub
    (hA.const_smul (8⁻¹ : ℂ))).sub_const (backgroundSourceLp hm c)
  refine h.congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
  · ext v
    simp only [reducedLinearizationOfCoeff, A, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_smul, smul_smul]
    norm_num
  · simp [reducedEquationMapOfCoeff, A]

/-- *The values of the partial derivative.* $`D_u \Phi(c, u) v` is almost everywhere
$`\Delta v - h_c \exp(2u) v / 4`. -/
theorem coeFn_reducedLinearizationOfCoeff (c : Fin m → ℂ) (u v : H^{2}(ℂ)) :
    reducedLinearizationOfCoeff c u v =ᵐ[volume] fun z ↦
      inclusionLp le_rfl (laplacianCLM 0 (inclusion (by norm_num) v)) z -
        (backgroundWeight ((monicOfCoeff c).eval ·) z : ℂ) *
          Complex.exp (2 * inclusionLp zero_le_two u z) * inclusionLp zero_le_two v z / 4 := by
  set W := v + mulCLM finrank_lt (expTwo u) v
  have hW : ⇑(inclusionLp zero_le_two W) =ᵐ[volume] fun z ↦
      Complex.exp (2 * inclusionLp zero_le_two u z) * inclusionLp zero_le_two v z := by
    filter_upwards [coeFn_inclusionLp_add_ae_eq zero_le_two (u := v)
        (v := mulCLM finrank_lt (expTwo u) v) .rfl .rfl,
      coeFn_inclusionLp_mulCLM finrank_lt zero_le_two (expTwo u) v, coeFn_inclusionLp_expTwo u]
      with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    ring
  set H := backgroundWeightMulL c (inclusionLp zero_le_two W)
  have hval : reducedLinearizationOfCoeff c u v =
      inclusionLp le_rfl (laplacianCLM 0 (inclusion (by norm_num) v)) - (4⁻¹ : ℂ) • H := by
    simp only [reducedLinearizationOfCoeff, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.id_apply, H, W]
  rw [hval]
  filter_upwards [Lp.coeFn_sub (inclusionLp le_rfl (laplacianCLM 0 (inclusion (by norm_num) v)))
      ((4⁻¹ : ℂ) • H), Lp.coeFn_smul (4⁻¹ : ℂ) H,
    coeFn_backgroundWeightMulL c (inclusionLp zero_le_two W), hW]
    with z h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul]
  ring

/-- *Zeros of the reduced equation map are the classical solutions.* Let the $`L^2` function of
$`u \in H^2(\mathbb{C})` be a real $`C^2` function {lean}`w`. Then $`\Phi(c, u) = 0` exactly when
{lean}`w` solves the reduced equation $`\Delta w = h_c (\exp(2w) - 1) / 8 + k_c`
({name}`TauCeti.Vortex.reducedSource`) everywhere. -/
theorem reducedEquationMapOfCoeff_eq_zero_iff (hm : 0 < m) (c : Fin m → ℂ) {u : H^{2}(ℂ)}
    {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w)
    (hu : ⇑(inclusionLp zero_le_two u) =ᵐ[volume] fun z ↦ (w z : ℂ)) :
    reducedEquationMapOfCoeff hm c u = 0 ↔ ∀ z, Δ w z = reducedSource (monicOfCoeff c) w z := by
  set g : ℂ → ℂ := fun z ↦ ((Δ w z - reducedSource (monicOfCoeff c) w z : ℝ) : ℂ)
  have hae : reducedEquationMapOfCoeff hm c u =ᵐ[volume] g := by
    filter_upwards [coeFn_reducedEquationMapOfCoeff hm c u,
      coeFn_inclusionLp_laplacianCLM_inclusion hw hu, hu] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp only [g, reducedSource_def]
    push_cast
    ring
  have hcont : Continuous g := by
    have hΔ : Continuous (Δ w) := hw.continuous_laplacian
    have hP : Continuous ((monicOfCoeff c).eval ·) := (monicOfCoeff c).continuous
    refine Complex.continuous_ofReal.comp (hΔ.sub ?_)
    rw [funext (reducedSource_def (monicOfCoeff c) w)]
    exact ((continuous_backgroundWeight hP).mul
      (((continuous_const.mul hw.continuous).rexp).sub continuous_const)).div_const _ |>.add
        (continuous_backgroundSource (monicOfCoeff c).differentiable)
  have hzero : (0 : Lp ℂ 2 (volume : Measure ℂ)) =ᵐ[volume] (0 : ℂ → ℂ) := Lp.coeFn_zero _ _ _
  constructor
  · intro h0 z
    have hg : g = 0 := (hcont.ae_eq_iff_eq volume continuous_const).1
      (hae.symm.trans (h0 ▸ hzero))
    have := congrFun hg z
    simp only [g, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    linarith
  · intro h
    refine Lp.ext (hae.trans (Filter.EventuallyEq.trans (.of_forall fun z ↦ ?_) hzero.symm))
    simp [g, h z]

end EquationMap

/-! ### The reduced solution in $`H^2(\mathbb{C})` -/

section ReducedSolution

/-- The reduced solution of a polynomial lies in every Sobolev space $`H^s(\mathbb{C})`. -/
theorem reducedSolution_mem_realSobolevFunctions (P : _root_.Polynomial ℂ) (s : ℝ) :
    reducedSolution P ∈ realSobolevFunctions ℂ s 2 := by
  rcases Nat.eq_zero_or_pos P.natDegree with hm | hm
  · rw [reducedSolution_eq_zero_of_natDegree_eq_zero hm]
    exact zero_mem _
  · exact mem_realSobolevFunctions_of_laplacian_eq_reduced hm
      ((contDiff_reducedSolution P).of_le (by simp)) (memLp_reducedSolution P)
      (laplacian_reducedSolution hm) s

variable {m : ℕ}

/-- *The reduced solution in $`H^2(\mathbb{C})`.* For coefficients $`c \in \mathbb{C}^m`, the
element of the complex Sobolev space $`H^2(\mathbb{C})` whose $`L^2` function is the reduced
solution $`w_c` of the monic polynomial $`P_c` = {lean}`TauCeti.Polynomial.monicOfCoeff c`
({forward}`TauCeti.Vortex.coeFn_inclusionLp_sobolevReducedSolution`). -/
def sobolevReducedSolution (c : Fin m → ℂ) : H^{2}(ℂ) :=
  ofRealSobolevFunction zero_le_two (reducedSolution_mem_realSobolevFunctions (monicOfCoeff c) 2)

/-- The $`L^2` function of {lean}`sobolevReducedSolution c` is the reduced solution of $`P_c`. -/
theorem coeFn_inclusionLp_sobolevReducedSolution (c : Fin m → ℂ) :
    ⇑(inclusionLp zero_le_two (sobolevReducedSolution c)) =ᵐ[volume]
      fun z ↦ (reducedSolution (monicOfCoeff c) z : ℂ) :=
  coeFn_inclusionLp_ofRealSobolevFunction _ _

/-- An element of $`H^2(\mathbb{C})` whose $`L^2` function is the reduced solution of $`P_c` is
{lean}`sobolevReducedSolution c`. -/
theorem eq_sobolevReducedSolution_of_ae {c : Fin m → ℂ} {u : H^{2}(ℂ)}
    (hu : ⇑(inclusionLp zero_le_two u) =ᵐ[volume]
      fun z ↦ (reducedSolution (monicOfCoeff c) z : ℂ)) :
    u = sobolevReducedSolution c :=
  eq_ofRealSobolevFunction_of_ae _ _ hu

/-- *The reduced solution is a zero of the reduced equation map*: $`\Phi(c, u_c) = 0`. -/
theorem reducedEquationMapOfCoeff_sobolevReducedSolution (hm : 0 < m) (c : Fin m → ℂ) :
    reducedEquationMapOfCoeff hm c (sobolevReducedSolution c) = 0 := by
  have hP : 0 < (monicOfCoeff c).natDegree := by rwa [natDegree_monicOfCoeff]
  refine (reducedEquationMapOfCoeff_eq_zero_iff hm c ((contDiff_reducedSolution _).of_le (by simp))
    (coeFn_inclusionLp_sobolevReducedSolution c)).2 fun z ↦ ?_
  rw [laplacian_reducedSolution hP z, reducedSource_def, backgroundSource_def]
  ring

end ReducedSolution

end OfCoeff

end TauCeti.Vortex
