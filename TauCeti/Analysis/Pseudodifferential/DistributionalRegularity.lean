/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.EllipticRegularity
public import TauCeti.Analysis.Holder.Distribution
public import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.LineDeriv
import TauCeti.Analysis.Pseudodifferential.InteriorRegularity
import TauCeti.Analysis.Pseudodifferential.Microlocal
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic regularity of differential operators on distributions

Let $`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}` be a linear differential operator on an open
set $`\Omega \subseteq \mathbb{R}^n`, with smooth real coefficients $`g(i)`, complex constants
$`c(i)` and iterated directional derivatives $`\partial^{m(i)}` of orders $`k i \le M`, acting on
complex distributions $`T : \mathcal{D}'(\Omega, \mathbb{C})`. It is *elliptic at $`x`* if its
principal symbol of order $`M` with the coefficients frozen at $`x`,
{name}`TauCeti.constCoeffPrincipalSymbol` applied to $`t`, $`i \mapsto c(i) \cdot g(i)(x)`, $`m` and
$`M`, vanishes at no $`\xi \ne 0`. This file proves *interior elliptic regularity* on the $`L^p`
Bessel-potential scale, for $`1 < p < \infty`:

$`P T \in H^{s,p}` near $`x` and $`P` elliptic at $`x` ⟹ $`T \in H^{s + M,p}` near $`x`

({forward}`Distribution.IsLocallyMemSobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`), for an
arbitrary distribution $`T` and every real $`s`. For $`p = 2` this is the statement on the Sobolev
scale $`H^s`
({forward}`Distribution.IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`). Together
with the mapping property of differential operators
({name}`Distribution.IsLocallySobolevAt.sum_smul_smulLeftCLM_iteratedLineDerivOp`), an operator
elliptic at every point of $`\Omega` shifts the $`H^s` singular support exactly by its order:
$`\operatorname{singsupp}_s(P T) = \operatorname{singsupp}_{s + M}(T)`
({forward}`Distribution.sobolevSingularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero`),
for instance $`\operatorname{singsupp}_s(\Delta T) = \operatorname{singsupp}_{s + 2}(T)` for the
Laplacian ({forward}`Distribution.sobolevSingularSupport_laplacianCLM`).

Elliptic regularity also holds *microlocally*. Let $`\xi` be noncharacteristic for $`P` at $`x`: the
principal symbol with the coefficients frozen at $`x`, {name}`TauCeti.principalSymbol`, does not
vanish at $`\xi`. If $`P T` is microlocally $`H^s` at $`(x, \xi)`, then $`T` is microlocally
$`H^{s + M}` there
({forward}`Distribution.IsMicrolocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`). In
terms of the $`H^s` wave front sets,

$`\operatorname{WF}_{s + M}(T) \subseteq \operatorname{WF}_s(P T) \cup \operatorname{Char}(P)`

({forward (full := Distribution.sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union)}`sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union`
in the namespace {name}`Distribution`), where $`\operatorname{Char}(P)` is the characteristic set
{name}`TauCeti.characteristicSet`. Together with the mapping property
$`\operatorname{WF}_s(P T) \subseteq \operatorname{WF}_{s + M}(T)`, an operator elliptic at every
point of $`\Omega` shifts the $`H^s` wave front set exactly by its order. These are the
variable-coefficient forms of the statements for constant coefficients, such as
{name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.EllipticRegularity")}`Distribution.sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_iteratedLineDerivOp_union`,
and the $`H^s` refinements of the statements for the wave front set, such as
{name (full := Distribution.waveFrontSet_subset_waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union)}`waveFrontSet_subset_waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union`,
all in the namespace {name}`Distribution`.

## The argument

The statement is reduced to interior elliptic regularity on the Bessel-potential spaces $`H^{r,p}`
({name (full := TauCeti.Symbol.IsEllipticAbove.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace)}`IsEllipticAbove.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace`
in the namespace {name}`TauCeti.Symbol`), which rests on the parametrix of the pseudodifferential
calculus.

* *Finite order.* For a cutoff $`\chi` equal to one near $`x`, the tempered distribution $`\chi T`
  lies in some $`H^{r,p}` ({name}`Distribution.exists_memSobolev_cutoffTempered_of_one_lt`).
* *Localizing $`P`.* For a cutoff $`\psi` supported where $`\chi = 1`, the operator with
  coefficients $`c i g i \psi` sends $`\chi T` to $`\psi P T`: where $`\psi \ne 0` the derivatives
  of $`\chi T` are those of $`T`
  ({name}`Distribution.sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered`). Its classical symbol
  has compact spatial support
  ({forward}`TauCeti.exists_cutoff_ofDifferentialSymbol_coefficient_eq`), and on $`H^{r,p}` its
  quantization is the differential operator itself
  ({name (full := TauCeti.ClassicalSymbol.toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul_id)}`toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul_id`
  in the namespace {name}`TauCeti.ClassicalSymbol`).
* *Freezing the coefficients.* Ellipticity is an open condition
  ({name}`TauCeti.eventually_forall_constCoeffPrincipalSymbol_ne_zero`), so $`P` is elliptic on a
  ball around $`x`. Composing the coefficients with a smooth map $`\rho` that is the identity near
  $`x`, maps into that ball and is constant outside it gives a differential symbol elliptic above a
  radius independent of the position
  ({name}`TauCeti.ClassicalSymbol.IsElliptic.exists_isEllipticAbove`), whose coefficients agree with
  those of $`P` near $`x` ({forward}`TauCeti.exists_cutoffs_isEllipticAbove_ofDifferentialSymbol`).

The regularity theorem on $`H^{r,p}` then gives $`\varphi(\chi T) = \varphi T \in H^{s + M,p}` for
every cutoff $`\varphi` supported where $`\psi = 1`.

For the microlocal statement at $`(x, \xi)` no freezing is needed. If $`\psi = 1` near $`x`, the
principal symbol of the cut-off operator at $`(x, \xi)` is that of $`P`, so it is elliptic in a
conic neighbourhood of $`(x, \xi)` at large frequencies
({name}`TauCeti.ClassicalSymbol.exists_isEllipticOn_of_isInvertible_coefficient_principal`).
Microlocal elliptic regularity on $`H^r` for symbols with compact spatial support
({name (full := TauCeti.Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev)}`HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev`
in the namespace {name}`TauCeti.Symbol`) then passes from $`\psi P T` to $`\chi T`, which agree with
$`P T` and $`T` near $`x`.

The same cutoffs give *interior elliptic regularity on the Besov scale* $`B^s_{p,q}`, for
$`1 < p \le \infty` and $`1 \le q \le \infty`
({forward}`Distribution.IsLocallyMemBesovAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`), from
interior regularity on Besov spaces
({name}`TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`); here $`\chi T` lies in
some $`B^r_{p,q}` ({name}`Distribution.exists_memBesov_cutoffTempered`), and the cut-off operator
acts on it as on an element of some $`H^r`. For $`p = q = \infty` this is the Hölder–Zygmund scale,
and through {name}`Distribution.isLocallyMemBesovAt_iff_isLocallyCkHolderAt` it gives the *local
Schauder theorem*: for $`0 < \alpha < 1`,

$`P T \in C^{j,\alpha}` near $`x` and $`P` elliptic at $`x` ⟹ $`T \in C^{j + M,\alpha}` near $`x`

({forward}`Distribution.IsLocallyCkHolderAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`).

For differential operators on $`C^{\infty}(\mathbb{R}^n)` in Grothendieck's sense
({name}`TauCeti.differentialOperators`) acting by transposition, and square systems of such
operators, see
{module -checked}`TauCeti.Analysis.Pseudodifferential.DistributionalRegularity.DifferentialOperator`.

## Main results

* {forward}`TauCeti.differentialSymbol_filter_smul_id`,
  {forward}`TauCeti.ClassicalSymbol.isElliptic_ofDifferentialSymbol_smul_id_iff`: for scalar
  coefficients, the top-order differential symbol is $`i^M` times the principal symbol
  {name}`TauCeti.constCoeffPrincipalSymbol` of the operator with frozen coefficients, so the
  classical symbol is elliptic exactly when that principal symbol vanishes at no $`\xi \ne 0` at
  every position.
* {forward}`TauCeti.exists_cutoff_ofDifferentialSymbol_coefficient_eq`,
  {forward}`TauCeti.exists_cutoffs_isEllipticAbove_ofDifferentialSymbol`: cutting off differential
  symbols and freezing locally elliptic differential symbols away from a point.
* {forward}`Distribution.IsLocallyMemSobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`,
  {forward}`Distribution.IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`: interior
  elliptic regularity on $`H^{s,p}` and on $`H^s`, and
  {forward}`Distribution.isLocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff`, its
  combination with the mapping property.
* {forward}`Distribution.IsMicrolocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`,
  {forward}`Distribution.isMicrolocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff`:
  microlocal elliptic regularity on $`H^s`, and its combination with the mapping property.
* {forward (full := Distribution.sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union)}`sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union`
  and
  {forward (full := Distribution.sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero)}`sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero`,
  in the namespace {name}`Distribution`:
  $`\operatorname{WF}_{s + M}(T) \subseteq \operatorname{WF}_s(P T) \cup \operatorname{Char}(P)`,
  and $`\operatorname{WF}_s(P T) = \operatorname{WF}_{s + M}(T)` for elliptic $`P`.
* {forward}`Distribution.IsLocallyMemBesovAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`,
  {forward}`Distribution.IsLocallyCkHolderAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`: interior
  elliptic regularity on $`B^s_{p,q}` and the local Schauder theorem on $`C^{j,\alpha}`,
  $`0 < \alpha < 1`.
* {forward}`Distribution.sobolevSingularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero`,
  {forward}`Distribution.sobolevSingularSupport_laplacianCLM`: elliptic operators shift the $`H^s`
  singular support by their order.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund and Hölder spaces) and (4.6)–(4.11), and Lecture II,
  (3.1)–(3.8) (the $`H^{s,p}` version).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace TestFunction
open scoped BesselPotentialSpace ContDiff Distributions ENNReal LineDeriv NNReal SchwartzMap
  Topology

namespace TauCeti

variable {n : ℕ} {ι : Type*} {t : Finset ι} {k : ι → ℕ} {m : ∀ i, Fin (k i) → CoordinateSpace n}

/-- The top-order part of the differential symbol with scalar coefficients $`\beta i y` is $`i^M`
times the principal symbol of the operator with coefficients frozen at {lean}`y`. -/
theorem differentialSymbol_filter_smul_id (M : ℕ) (β : ι → CoordinateSpace n → ℂ)
    (y ξ : CoordinateSpace n) :
    differentialSymbol {i ∈ t | k i = M} m (fun i z ↦ β i z • ContinuousLinearMap.id ℂ ℂ)
        (y, ξ) =
      (Complex.I ^ M * constCoeffPrincipalSymbol t (fun i ↦ β i y) m M ξ) •
        ContinuousLinearMap.id ℂ ℂ := by
  refine ContinuousLinearMap.ext_ring ?_
  simp only [differentialSymbol_eq_sum_pow_mul, constCoeffPrincipalSymbol_def, sum_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← (Finset.mem_filter.1 hi).2]
  simp only [real_inner_comm]
  ring

/-- *Ellipticity of a scalar differential operator.* The classical symbol of a differential
operator with scalar coefficients $`\beta i` is elliptic exactly when, at every position $`y`, the
principal symbol of the operator with coefficients frozen at $`y` vanishes at no $`\xi \ne 0`. -/
theorem ClassicalSymbol.isElliptic_ofDifferentialSymbol_smul_id_iff (M : ℕ)
    {β : ι → CoordinateSpace n → ℂ}
    (hβ : ∀ i ∈ t, ContDiff ℝ ∞ fun y ↦ β i y • ContinuousLinearMap.id ℂ ℂ)
    (hk : ∀ i ∈ t, k i ≤ M) :
    (ofDifferentialSymbol M t m (fun i y ↦ β i y • ContinuousLinearMap.id ℂ ℂ) hβ hk).IsElliptic ↔
      ∀ y ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ β i y) m M ξ ≠ 0 := by
  rw [isElliptic_ofDifferentialSymbol_iff]
  refine forall_congr' fun y ↦ forall_congr' fun ξ ↦ forall_congr' fun _ ↦ ?_
  rw [differentialSymbol_filter_smul_id]
  refine ⟨fun ⟨e, he⟩ h0 ↦ ?_, fun h ↦ ?_⟩
  · -- A multiple `0 • id` of the identity is not an isomorphism of `ℂ`.
    have he1 := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) he
    simp [h0] at he1
  · exact ContinuousLinearMap.isInvertible_smul_id_iff.2
      (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) h)

open Metric in
/-- *Freezing the coefficients away from a point.* If the top-order part of the differential symbol
with smooth coefficients $`B(i)`, maps from $`\mathbb{R}^n` to the continuous $`\mathbb{C}`-linear
maps from $`V` to $`W` is invertible at every point $`y` of the ball $`B(x, \varepsilon)` and every
$`\xi \ne 0`, then for $`0 < r < \varepsilon` some differential symbol with smooth coefficients,
equal to the $`B(i)` on the closed ball {lean}`closedBall x r` and constant outside
$`B(x, \varepsilon)`, is elliptic above some radius. -/
private theorem exists_isEllipticAbove_ofDifferentialSymbol {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {B : ι → CoordinateSpace n → V →L[ℂ] W} (hB : ∀ i ∈ t, ContDiff ℝ ∞ (B i)) {M : ℕ}
    (hk : ∀ i ∈ t, k i ≤ M) {x : CoordinateSpace n} {r ε : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hσ : ∀ y ∈ ball x ε, ∀ ξ, ξ ≠ 0 →
      (differentialSymbol {i ∈ t | k i = M} m B (y, ξ)).IsInvertible) :
    ∃ (b : ι → CoordinateSpace n → V →L[ℂ] W) (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i)) (R : ℝ),
      (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.IsEllipticAbove R ∧
        ∀ y ∈ closedBall x r, ∀ i, b i y = B i y := by
  -- `ρ` is the identity on `closedBall x r`, maps into `B(x, ε)` and is constant outside it.
  obtain ⟨ρ, hρ, hρε, hρid, hρout⟩ := exists_contDiff_cutoff_self x hr hrε
  have hb (i : ι) (hi : i ∈ t) : ContDiff ℝ ∞ fun y ↦ B i (ρ y) := (hB i hi).comp hρ
  set a := ClassicalSymbol.ofDifferentialSymbol M t m _ hb hk
  have ha : a.IsElliptic := by
    rw [ClassicalSymbol.isElliptic_ofDifferentialSymbol_iff]
    exact fun y ξ hξ ↦ by simpa only [differentialSymbol_def] using hσ _ (hρε y) ξ hξ
  have hρx (y : CoordinateSpace n) (hy : y ∉ closedBall x ε) : ρ y = ρ x := by
    rw [hρout y fun h ↦ hy (ball_subset_closedBall h),
      hρid x (mem_closedBall_self hr.le)]
  obtain ⟨R, hR⟩ := ha.exists_isEllipticAbove (isCompact_closedBall x ε) fun y hy ↦
    ⟨x, mem_closedBall_self (hr.trans hrε).le, fun ξ ↦ by
      simp only [a, ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol,
        differentialSymbol_def, hρx y hy]⟩
  exact ⟨_, hb, R, hR, fun y hy i ↦ by rw [hρid y hy]⟩

/-- Ellipticity of $`\sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}` at {lean}`x` is an open
condition, stated with the differential symbol of its scalar coefficients $`(c i g i) \cdot id`. -/
private theorem eventually_isInvertible_differentialSymbol_smul_id {c : ι → ℂ}
    {g : ι → CoordinateSpace n → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ}
    {x : CoordinateSpace n}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ ξ, ξ ≠ 0 → (differentialSymbol {i ∈ t | k i = M} m
      (fun i z ↦ (c i * g i z) • ContinuousLinearMap.id ℂ ℂ) (y, ξ)).IsInvertible := by
  filter_upwards [eventually_forall_constCoeffPrincipalSymbol_ne_zero (c := fun y i ↦ c i * g i y)
    (fun i _ ↦ (continuous_const.mul
      (Complex.continuous_ofReal.comp (hg i).continuous)).continuousAt) hσ] with y hy ξ hξ
  rw [differentialSymbol_filter_smul_id]
  exact ContinuousLinearMap.isInvertible_smul_id_iff.2
    (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (hy ξ hξ))

variable {Ω : Opens (CoordinateSpace n)} {c : ι → ℂ} {g : ι → CoordinateSpace n → ℝ}

/-- The differential symbol with coefficients $`c(i)\, g(i)\, A(i)`, cut off by {lean}`ψ`: the
scalar factors $`c(i)\,(g(i)\, \psi)` of its coefficients are smooth and compactly supported, and so
it has compact spatial support. -/
private theorem exists_hasCompactSpatialSupport_cutoff {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) (A : ι → V →L[ℂ] W) (ψ : 𝓓(Ω, ℂ)) :
    ∃ hβ : ∀ i ∈ t, ContDiff ℝ ∞ fun y ↦ c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ y,
      (∀ i ∈ t, HasCompactSupport fun y ↦ c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ y) ∧
      (ClassicalSymbol.ofDifferentialSymbol M t m
        (fun i y ↦ (c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ y) • A i)
        (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).toSymbol.HasCompactSpatialSupport := by
  have hβc (i : ι) (_ : i ∈ t) :
      HasCompactSupport fun y ↦ c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ y :=
    (TestFunction.smulLeftCLM _ _ _ (g i) ψ).hasCompactSupport.mul_left
  exact ⟨fun i _ ↦ contDiff_const.mul (TestFunction.smulLeftCLM _ _ _ (g i) ψ).contDiff, hβc,
    ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol M t m _ _ hk
      fun i hi ↦ (hβc i hi).smul_right⟩

/-- The differential symbol with coefficients $`c(i)\, g(i)\, A(i)`, cut off by {lean}`ψ`: the
scalar factors $`c(i)\,(g(i)\, \psi)` of its coefficients are smooth and compactly supported, and
along any filter {lean}`l` on which $`\psi = 1` and the coefficients of {lean}`b` are
$`(c(i) \cdot g(i)) \cdot A(i)` for $`i \in t`, its symbol agrees with that of {lean}`b`. -/
theorem exists_cutoff_ofDifferentialSymbol_coefficient_eq {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (hg : ∀ i, ContDiff ℝ ∞ (g i))
    {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) (A : ι → V →L[ℂ] W) (ψ : 𝓓(Ω, ℂ))
    {l : Filter (CoordinateSpace n)} {b : ι → CoordinateSpace n → V →L[ℂ] W}
    (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i))
    (hbψ : ∀ᶠ y in l, ψ y = 1 ∧ ∀ i ∈ t, b i y = (c i * g i y) • A i) :
    ∃ hβ : ∀ i ∈ t, ContDiff ℝ ∞ fun y ↦ c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ y,
      (∀ i ∈ t, HasCompactSupport fun y ↦ c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ y) ∧
      (ClassicalSymbol.ofDifferentialSymbol M t m
        (fun i y ↦ (c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ y) • A i)
        (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).toSymbol.HasCompactSpatialSupport ∧
      ∀ᶠ y in l, ∀ ξ,
        (ClassicalSymbol.ofDifferentialSymbol M t m
          (fun i y ↦ (c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ y) • A i)
          (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).toSymbol.coefficient (y, ξ) =
        (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.coefficient (y, ξ) := by
  obtain ⟨hβ, hβc, hc⟩ := exists_hasCompactSpatialSupport_cutoff (c := c) (g := g) (m := m) hk A ψ
  refine ⟨hβ, hβc, hc, ?_⟩
  filter_upwards [hbψ] with y ⟨hψy, hby⟩ ξ
  simp only [ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol, differentialSymbol_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [hby i hi, TestFunction.smulLeftCLM_apply_apply (hg i), hψy, Complex.real_smul, mul_one]

open Metric in
/-- The cutoffs of the regularity argument at a point $`x \in \Omega` near which the top-order part
of the differential symbol with smooth coefficients $`B(i)`, maps from $`\mathbb{R}^n` to the
continuous $`\mathbb{C}`-linear maps from $`V` to $`W` is invertible at every $`\xi \ne 0`, inside a
neighbourhood {lean}`U` of {lean}`x`: test functions $`\chi` and $`\psi` on {lean}`Ω` with $`\psi`
supported in {lean}`U` and $`\chi = 1` on its support, a differential symbol elliptic above some
radius, and a neighbourhood $`O \subseteq \Omega` of {lean}`x` such that every test function
$`\varphi` supported in $`O` has $`\chi = 1` on its support, while $`\psi = 1` and the coefficients
of the symbol are the $`B(i)` near its support. -/
theorem exists_cutoffs_isEllipticAbove_ofDifferentialSymbol {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {B : ι → CoordinateSpace n → V →L[ℂ] W} (hB : ∀ i ∈ t, ContDiff ℝ ∞ (B i)) {M : ℕ}
    (hk : ∀ i ∈ t, k i ≤ M) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (hell : ∀ᶠ y in 𝓝 x, ∀ ξ, ξ ≠ 0 →
      (differentialSymbol {i ∈ t | k i = M} m B (y, ξ)).IsInvertible)
    {U : Set (CoordinateSpace n)} (hU : U ∈ 𝓝 x) :
    ∃ O ∈ 𝓝 x, O ⊆ Ω ∧ ∃ (χ ψ : 𝓓(Ω, ℂ)) (b : ι → CoordinateSpace n → V →L[ℂ] W)
      (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i)) (R : ℝ),
      (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.IsEllipticAbove R ∧
      tsupport ψ ⊆ U ∧ (∀ y ∈ tsupport ψ, χ y = 1) ∧
      ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ O → (∀ y ∈ tsupport φ, χ y = 1) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ ∀ i, b i y = B i y := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 <|
    inter_mem (inter_mem hU (Ω.isOpen.mem_nhds hx)) hell
  have hεΩ : ball x ε ⊆ Ω := hεU.trans (inter_subset_left.trans inter_subset_right)
  -- Nested cutoffs: `ψ = 1` near `closedBall x (ε/4)` with support in `B(x, ε/2)`, and `χ = 1`
  -- near `closedBall x (ε/2)`. The conclusion holds for every `φ` supported in `B(x, ε/4)`.
  obtain ⟨ψ, hψ1, hψs⟩ := TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
    (isCompact_closedBall x (ε / 4))
    (isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (by linarith : ε / 4 < ε / 2)))
    ((closedBall_subset_ball (by linarith : ε / 4 < ε)).trans hεΩ)
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
    (isCompact_closedBall x (ε / 2)) Filter.univ_mem
    ((closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hεΩ)
  obtain ⟨b, hb, R, hR, hbx⟩ := exists_isEllipticAbove_ofDifferentialSymbol hB hk
    (by positivity : 0 < ε / 4) (by linarith) fun y hy ↦ (hεU hy).2
  refine ⟨ball x (ε / 4), ball_mem_nhds x (by positivity),
    (ball_subset_ball (by linarith)).trans hεΩ, χ, ψ, b, hb, R, hR,
    hψs.trans ((ball_subset_ball (by linarith)).trans
      (hεU.trans (inter_subset_left.trans inter_subset_left))),
    fun y hy ↦ hχ1.self_of_nhdsSet y (ball_subset_closedBall (hψs hy)), fun φ hφs ↦
      ⟨fun y hy ↦ hχ1.self_of_nhdsSet y (ball_subset_closedBall
        (ball_subset_ball (by linarith) (hφs hy))), ?_⟩⟩
  -- Near the support of `φ`, `ψ = 1` and the frozen coefficients are the `B i`.
  filter_upwards [nhdsSet_mono (hφs.trans ball_subset_closedBall) hψ1,
    (isOpen_ball.mem_nhdsSet.2 hφs)] with y hy hyb
  exact ⟨hy, hbx y (ball_subset_closedBall hyb)⟩

end TauCeti

namespace Distribution

open TauCeti Metric

variable {n : ℕ} {Ω : Opens (CoordinateSpace n)} {ι : Type*} {t : Finset ι} {c : ι → ℂ}
  {g : ι → CoordinateSpace n → ℝ} {k : ι → ℕ} {m : ∀ i, Fin (k i) → CoordinateSpace n}

/-- The analytic core of elliptic regularity: given cutoffs $`\chi = 1` on the supports of {lean}`ψ`
and {lean}`φ`, and a symbol elliptic above some radius whose coefficients are those of $`P` where
$`\psi = 1` near the support of {lean}`φ`, $`\psi P T \in H^{s,p}` implies
$`\varphi T \in H^{s + M,p}`, for $`1 < p < \infty`. -/
private theorem memSobolev_cutoffTempered_of_isEllipticAbove {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ}
    (hk : ∀ i ∈ t, k i ≤ M) (T : 𝓓'(Ω, ℂ)) {χ ψ φ : 𝓓(Ω, ℂ)}
    (hχψ : ∀ y ∈ tsupport ψ, χ y = 1) (hχφ : ∀ y ∈ tsupport φ, χ y = 1)
    {b : ι → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i)) {R : ℝ}
    (hR : (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.IsEllipticAbove R)
    (hbψ : ∀ᶠ y in 𝓝ˢ (tsupport φ),
      ψ y = 1 ∧ ∀ i, b i y = (c i * g i y) • ContinuousLinearMap.id ℂ ℂ) {s : ℝ}
    (hPψ : TemperedDistribution.MemSobolev s p
      ((∑ i ∈ t, c i • smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).cutoffTempered ψ)) :
    TemperedDistribution.MemSobolev (s + M) p (T.cutoffTempered φ) := by
  -- `u = χ T` has finite order on the `Lᵖ` scale.
  obtain ⟨r, hr⟩ := T.exists_memSobolev_cutoffTempered_of_one_lt hp hp_top χ
  -- The operator with coefficients cut off by `ψ`, acting on `u`.
  obtain ⟨hβ, hβc, hc, hcoef⟩ := exists_cutoff_ofDifferentialSymbol_coefficient_eq hg hk _ ψ hb <|
    hbψ.mono fun _ h ↦ ⟨h.1, fun i _ ↦ h.2 i⟩
  have hu :=
    ClassicalSymbol.toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul_id M t m
      hk hβ hβc _ hp hp_top hr.toBesselPotentialSpace
  rw [hr.toBesselPotentialSpace_toDistr, sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered hg T
    hχψ] at hu
  set φS : 𝓢(CoordinateSpace n, ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hφS : (φS : CoordinateSpace n → ℂ) = φ :=
    funext (φ.hasCompactSupport.toSchwartzMap_toFun φ.contDiff)
  have hreg := hR.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace
    (hφS ▸ φ.hasCompactSupport) hc (by rwa [hφS]) hp hp_top (s := s) hr.toBesselPotentialSpace
    (by rw [hu]; exact hPψ)
  rwa [hφS, hr.toBesselPotentialSpace_toDistr, smulLeftCLM_cutoffTempered T hχφ] at hreg

/-- *Interior elliptic regularity for differential operators on $`H^{s,p}`.* Let $`1 < p < \infty`,
let $`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}` have smooth real coefficients $`g(i)`,
complex constants $`c(i)` and orders $`k i \le M`, and let $`P` be elliptic at {lean}`x`: its
principal symbol of order {lean}`M` with the coefficients frozen at {lean}`x` vanishes at no
$`\xi \ne 0`. If $`P T` is $`H^{s,p}` near {lean}`x`, then {lean}`T` is $`H^{s + M,p}` near
{lean}`x`. -/
theorem IsLocallyMemSobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ}
    (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)} {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).IsLocallyMemSobolevAt s
      p x) :
    T.IsLocallyMemSobolevAt (s + M) p x := by
  obtain ⟨U, hU, hUΩ, hPU⟩ := isLocallyMemSobolevAt_iff.1 hPT
  obtain ⟨V, hV, hVΩ, χ, ψ, b, hb, R, hR, hψU, hχψ, hφ⟩ :=
    exists_cutoffs_isEllipticAbove_ofDifferentialSymbol
      (fun i _ ↦ (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hg i))).smul contDiff_const)
      hk (hUΩ (mem_of_mem_nhds hU)) (eventually_isInvertible_differentialSymbol_smul_id hg hσ) hU
  exact isLocallyMemSobolevAt_iff.2 ⟨V, hV, hVΩ, fun φ hφs ↦
    memSobolev_cutoffTempered_of_isEllipticAbove hp hp_top hg hk T hχψ (hφ φ hφs).1 hb hR
      (hφ φ hφs).2 (hPU ψ hψU)⟩

/-- *Interior elliptic regularity for differential operators.* Let
$`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}` have smooth real coefficients $`g(i)`, complex
constants $`c(i)` and orders $`k i \le M`, and let $`P` be elliptic at {lean}`x`: its principal
symbol of order {lean}`M` with the coefficients frozen at {lean}`x` vanishes at no $`\xi \ne 0`. If
$`P T` is $`H^s` near {lean}`x`, then {lean}`T` is $`H^{s + M}` near {lean}`x`. -/
theorem IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).IsLocallySobolevAt s
      x) :
    T.IsLocallySobolevAt (s + M) x :=
  isLocallyMemSobolevAt_two_iff.1 <|
    IsLocallyMemSobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
      ENNReal.one_lt_two ENNReal.ofNat_ne_top hg hk hσ (isLocallyMemSobolevAt_two_iff.2 hPT)

/-- *Elliptic operators shift local Sobolev regularity by exactly their order.* If
$`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}`, with smooth real coefficients $`g(i)` and
orders $`k i \le M`, is elliptic at {lean}`x`, then $`P T` is $`H^s` near {lean}`x` exactly when
{lean}`T` is $`H^{s + M}` near {lean}`x`. -/
theorem isLocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0) :
    (∑ i ∈ t, c i • Distribution.smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).IsLocallySobolevAt s x ↔
      T.IsLocallySobolevAt (s + M) x :=
  ⟨.of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk hσ, fun h ↦ by
    simpa using h.sum_smul_smulLeftCLM_iteratedLineDerivOp t c hg m hk⟩

/-- *Elliptic differential operators shift the $`H^s` singular support by their order.* If
$`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}`, with smooth real coefficients $`g(i)` and
orders $`k i \le M`, is elliptic at every point of {lean}`Ω`, then {lean}`T` is $`H^{s + M}` exactly
where $`P T` is $`H^s`.
-/
theorem sobolevSingularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero
    (s : ℝ) (t : Finset ι) (c : ι → ℂ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (m : ∀ i, Fin (k i) → CoordinateSpace n) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M)
    (hσ : ∀ x ∈ Ω, ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (T : 𝓓'(Ω, ℂ)) :
    (∑ i ∈ t, c i • smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).sobolevSingularSupport s =
      T.sobolevSingularSupport (s + M) := by
  ext x
  simp only [mem_sobolevSingularSupport_iff, and_congr_right_iff]
  exact fun hx ↦ not_congr (isLocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff hg hk
    (hσ x hx))

/-- *Elliptic regularity for the Laplacian.* {lean}`T` is $`H^{s + 2}` exactly where $`\Delta T` is
$`H^s`. -/
@[simp]
theorem sobolevSingularSupport_laplacianCLM (s : ℝ) (T : 𝓓'(Ω, ℂ)) :
    (laplacianCLM ℝ (CoordinateSpace n) 𝓓'(Ω, ℂ) T).sobolevSingularSupport s =
      T.sobolevSingularSupport (s + 2) := by
  set b := stdOrthonormalBasis ℝ (CoordinateSpace n)
  have h := sobolevSingularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero s
    Finset.univ (fun _ ↦ 1) (g := fun _ _ ↦ 1) (fun _ ↦ contDiff_const) (k := fun _ ↦ 2)
    (fun i ↦ ![b i, b i]) (M := 2) (fun _ _ ↦ le_rfl) (fun _ _ ξ hξ ↦ ?_) T
  · simpa [laplacianCLM_eq_sum_iteratedLineDerivOp b] using h
  simp only [ofReal_one, one_mul]
  rw [constCoeffPrincipalSymbol_laplacian]
  exact_mod_cast (pow_pos (norm_pos_iff.2 hξ) 2).ne'

/-! ### Microlocal Sobolev regularity -/

/-- *Microlocal Sobolev elliptic regularity for differential operators.* Let
$`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}` have smooth real coefficients $`g(i)`, complex
constants $`c(i)` and orders $`k i \le M`, and let {lean}`ξ` be noncharacteristic for $`P` at
{lean}`x`: the principal symbol with the coefficients frozen at {lean}`x`,
{lean}`principalSymbol t (fun i y ↦ c i * g i y) m M x`, does not vanish at {lean}`ξ`. If $`P T` is
microlocally $`H^s` at $`(x, \xi)`, then {lean}`T` is microlocally $`H^{s + M}` there. -/
theorem IsMicrolocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x ξ : CoordinateSpace n} {s : ℝ}
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).IsMicrolocallySobolevAt
      s x ξ)
    (hξ : principalSymbol t (fun i y ↦ c i * g i y) m M x ξ ≠ 0) :
    T.IsMicrolocallySobolevAt (s + M) x ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · -- At `ξ = 0` this is local regularity: the principal symbol at `0` is `0 ^ M` times its value
    -- at any `η`, so it vanishes nowhere.
    refine (IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk (fun η _ ↦ ?_)
      (isMicrolocallySobolevAt_zero_covector_iff.1 hPT)).isMicrolocallySobolevAt 0
    have h0 := principalSymbol_smul t (fun i y ↦ c i * g i y) m M x 0 η
    rw [zero_smul] at h0
    have hη := right_ne_zero_of_mul (h0 ▸ hξ)
    rwa [principalSymbol_def] at hη
  -- Both cutoffs equal one on `V`, and the outer one covers the full support of `ψ`.
  obtain ⟨ψ, V, hV, hxV, hψV, -⟩ := TestFunction.exists_eqOn_one_tsupport_subset
    (n := ⊤) (𝕜 := ℂ) Filter.univ_mem hPT.mem
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
    ψ.hasCompactSupport.isCompact Filter.univ_mem ψ.tsupport_subset
  have hψx (y : CoordinateSpace n) (hy : y ∈ V) : ψ y = 1 := hψV hy
  have hχx (y : CoordinateSpace n) (hy : y ∈ V) : χ y = 1 :=
    hχ1.self_of_nhdsSet y (subset_tsupport _ (by simp [hψx y hy]))
  -- `χ T` is some `u ∈ H^r`, and the operator with coefficients cut off by `ψ` sends it to `ψ P T`.
  obtain ⟨r, hr⟩ := T.exists_memSobolev_cutoffTempered χ
  obtain ⟨hβ, hβc, hc⟩ :=
    exists_hasCompactSpatialSupport_cutoff (c := c) (g := g) (m := m) hk (fun _ ↦ .id ℂ ℂ) ψ
  have hu := ClassicalSymbol.toDistr_quantizeSobolev_ofDifferentialSymbol M t m hk
    (fun i hi ↦ (hβc i hi).hasTemperateGrowth (hβ i hi)) hc r hr.toBesselPotentialSpace
  rw [hr.toBesselPotentialSpace_toDistr, sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered hg T
    hχ1.self_of_nhdsSet] at hu
  -- Since `ψ x = 1`, the cut-off symbol has the principal symbol of `P` at `(x, ξ)`.
  have hprin : ((ClassicalSymbol.ofDifferentialSymbol M t m
      (fun i y ↦ (c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ y) • ContinuousLinearMap.id ℂ ℂ)
      (fun i hi ↦ (hβ i hi).smul contDiff_const) hk).principal.coefficient
        (x, ξ)).IsInvertible := by
    rw [ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ0,
      differentialSymbol_filter_smul_id]
    exact ContinuousLinearMap.isInvertible_smul_id_iff.2 (mul_ne_zero (pow_ne_zero _ I_ne_zero)
      (by simpa [principalSymbol_def, hg, hψx x hxV] using hξ))
  obtain ⟨U, hU, Γ, hΓ, hξΓ, hcone, R, hell⟩ :=
    ClassicalSymbol.exists_isEllipticOn_of_isInvertible_coefficient_principal hξ0 hprin
  -- `ψ P T` agrees with `P T` near `x`, and `χ T` with `T`.
  have hD := hc.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev hU hΓ hcone hξΓ hell
    (by rw [hu]; exact (isMicrolocallySobolevAt_iff_of_isVanishingOn_sub hV hxV
      (isVanishingOn_sub_toDistribution_cutoffTempered _ hψx)).1 hPT)
  rw [hr.toBesselPotentialSpace_toDistr] at hD
  exact (isMicrolocallySobolevAt_iff_of_isVanishingOn_sub hV hxV
    (isVanishingOn_sub_toDistribution_cutoffTempered T hχx)).2 hD

/-- At a noncharacteristic covector $`(x, \xi)` of
$`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}`, with smooth real coefficients $`g(i)` and
orders $`k i \le M`, $`P T` is microlocally $`H^s` exactly when {lean}`T` is microlocally
$`H^{s + M}`. -/
theorem isMicrolocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x ξ : CoordinateSpace n} {s : ℝ}
    (hξ : principalSymbol t (fun i y ↦ c i * g i y) m M x ξ ≠ 0) :
    (∑ i ∈ t, c i • smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).IsMicrolocallySobolevAt s x ξ ↔
      T.IsMicrolocallySobolevAt (s + M) x ξ :=
  ⟨fun h ↦ h.of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk hξ, fun h ↦ by
    simpa using h.sum_smul_smulLeftCLM_iteratedLineDerivOp t c hg m hk⟩

/-- *Microlocal Sobolev elliptic regularity for differential operators*:
$`\operatorname{WF}_{s + M}(T) \subseteq \operatorname{WF}_s(P T) \cup \operatorname{Char}(P)` for
$`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}` with smooth real coefficients $`g(i)` and orders
$`k i \le M`, where $`\operatorname{Char}(P)` =
{lean}`characteristicSet t (fun i y ↦ c i * g i y) m M` is the set of $`(x, \xi)` with $`\xi \ne 0`
at which the principal symbol with the coefficients frozen at $`x` vanishes. -/
theorem
    sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union
    (s : ℝ) (t : Finset ι) (c : ι → ℂ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (m : ∀ i, Fin (k i) → CoordinateSpace n) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) (T : 𝓓'(Ω, ℂ)) :
    T.sobolevWaveFrontSet (s + M) ⊆
      (∑ i ∈ t, c i • smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).sobolevWaveFrontSet s ∪
        characteristicSet t (fun i y ↦ c i * g i y) m M := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hx, hξ, hT⟩ := mem_sobolevWaveFrontSet_iff.1 hp
  by_contra h
  rw [mem_union, not_or, mem_sobolevWaveFrontSet_iff, mem_characteristicSet_iff] at h
  exact hT (IsMicrolocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp hg hk
    (by simpa [hx, hξ] using h.1) fun h0 ↦ h.2 ⟨hξ, h0⟩)

/-- *Elliptic differential operators shift the $`H^s` wave front set by their order.* If the
principal symbol of $`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}` of order {lean}`M`, with
smooth real coefficients $`g(i)` frozen at any point of {lean}`Ω`, vanishes at no $`\xi \ne 0`, then
$`\operatorname{WF}_s(P T) = \operatorname{WF}_{s + M}(T)`. -/
theorem sobolevWaveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero (s : ℝ)
    (t : Finset ι) (c : ι → ℂ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (m : ∀ i, Fin (k i) → CoordinateSpace n) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M)
    (hσ : ∀ x ∈ Ω, ∀ ξ, ξ ≠ 0 → principalSymbol t (fun i y ↦ c i * g i y) m M x ξ ≠ 0)
    (T : 𝓓'(Ω, ℂ)) :
    (∑ i ∈ t, c i • smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).sobolevWaveFrontSet s =
      T.sobolevWaveFrontSet (s + M) := by
  ext ⟨x, ξ⟩
  simp only [mem_sobolevWaveFrontSet_iff, and_congr_right_iff]
  exact fun hx hξ ↦ not_congr
    (isMicrolocallySobolevAt_sum_smul_smulLeftCLM_iteratedLineDerivOp_iff hg hk (hσ x hx ξ hξ))

/-! ### Besov and Hölder regularity -/

/-- The analytic core of elliptic regularity on Besov spaces: given cutoffs $`\chi = 1` on the
supports of {lean}`ψ` and {lean}`φ`, and a symbol elliptic above some radius whose coefficients are
those of $`P` where $`\psi = 1` near the support of {lean}`φ`, $`\psi P T \in B^s_{p,q}` implies
$`\varphi T \in B^{s + M}_{p,q}`, for $`1 < p \le \infty`. -/
private theorem memBesov_cutoffTempered_of_isEllipticAbove
    {ρ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) (T : 𝓓'(Ω, ℂ))
    {χ ψ φ : 𝓓(Ω, ℂ)}
    (hχψ : ∀ y ∈ tsupport ψ, χ y = 1) (hχφ : ∀ y ∈ tsupport φ, χ y = 1)
    {b : ι → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ i ∈ t, ContDiff ℝ ∞ (b i)) {R : ℝ}
    (hR : (ClassicalSymbol.ofDifferentialSymbol M t m b hb hk).toSymbol.IsEllipticAbove R)
    (hbψ : ∀ᶠ y in 𝓝ˢ (tsupport φ),
      ψ y = 1 ∧ ∀ i, b i y = (c i * g i y) • ContinuousLinearMap.id ℂ ℂ) {s : ℝ}
    (hPψ :
      ((∑ i ∈ t, c i • smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).cutoffTempered ψ).MemBesov ρ s p q) :
    (T.cutoffTempered φ).MemBesov ρ (s + M) p q := by
  -- `u = χ T` has finite order on the Besov scale and on the Sobolev scale `H^r`.
  obtain ⟨r, hr⟩ := exists_memBesov_cutoffTempered ρ hp
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne' T χ
  obtain ⟨r₂, hr₂⟩ := T.exists_memSobolev_cutoffTempered χ
  -- The operator with coefficients cut off by `ψ`, acting on `u`, is `ψ P T`.
  obtain ⟨hβ, hβc, hc, hcoef⟩ := exists_cutoff_ofDifferentialSymbol_coefficient_eq hg hk _ ψ hb <|
    hbψ.mono fun _ h ↦ ⟨h.1, fun i _ ↦ h.2 i⟩
  have hu := ClassicalSymbol.toDistr_quantizeSobolev_ofDifferentialSymbol M t m hk
    (fun i hi ↦ (hβc i hi).hasTemperateGrowth (hβ i hi)) hc r₂ hr₂.toBesselPotentialSpace
  rw [Symbol.toDistr_quantizeSobolev, hr₂.toBesselPotentialSpace_toDistr,
    sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered hg T hχψ] at hu
  set φS : 𝓢(CoordinateSpace n, ℂ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hφS : (φS : CoordinateSpace n → ℂ) = φ :=
    funext (φ.hasCompactSupport.toSchwartzMap_toFun φ.contDiff)
  obtain ⟨_, hab, -⟩ := hR.exists_isAsymptoticSum_sharpTerm
  have hreg := Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeTempered hab
    (hφS ▸ φ.hasCompactSupport) hc (by rwa [hφS]) hr (by rw [hu]; exact hPψ)
  rwa [hφS, smulLeftCLM_cutoffTempered T hχφ] at hreg

/-- *Interior elliptic regularity for differential operators on Besov spaces.* Let
$`1 < p \le \infty` and $`1 \le q \le \infty`, let
$`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}` have smooth real coefficients $`g(i)`, complex
constants $`c(i)` and orders $`k i \le M`, and let $`P` be elliptic at {lean}`x`: its principal
symbol of order {lean}`M` with the coefficients frozen at {lean}`x` vanishes at no $`\xi \ne 0`. If
$`P T` is $`B^s_{p,q}` near {lean}`x`, then {lean}`T` is $`B^{s + M}_{p,q}` near {lean}`x`. For
$`p = q = \infty` this is regularity on the Hölder–Zygmund scale $`\mathcal{C}^s`. -/
theorem IsLocallyMemBesovAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    {ρ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x : CoordinateSpace n} {s : ℝ}
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).IsLocallyMemBesovAt ρ s
      p q x) :
    T.IsLocallyMemBesovAt ρ (s + M) p q x := by
  obtain ⟨U, hU, hUΩ, hPU⟩ := isLocallyMemBesovAt_iff.1 hPT
  obtain ⟨V, hV, hVΩ, χ, ψ, b, hb, R, hR, hψU, hχψ, hφ⟩ :=
    exists_cutoffs_isEllipticAbove_ofDifferentialSymbol
      (fun i _ ↦ (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hg i))).smul contDiff_const)
      hk (hUΩ (mem_of_mem_nhds hU)) (eventually_isInvertible_differentialSymbol_smul_id hg hσ) hU
  exact isLocallyMemBesovAt_iff.2 ⟨V, hV, hVΩ, fun φ hφs ↦
    memBesov_cutoffTempered_of_isEllipticAbove hp hg hk T hχψ (hφ φ hφs).1 hb hR (hφ φ hφs).2
      (hPU ψ hψU)⟩

/-- *Local Schauder regularity for differential operators.* Let $`0 < \alpha < 1`, let
$`P = \sum_{i \in t} c(i)\, g(i)\, \partial^{m(i)}` have smooth real coefficients $`g(i)`, complex
constants $`c(i)` and orders $`k i \le M`, and let $`P` be elliptic at {lean}`x`: its principal
symbol of order {lean}`M` with the coefficients frozen at {lean}`x` vanishes at no $`\xi \ne 0`. If
$`P T` is a $`C^{j,\alpha}` function near {lean}`x`, then {lean}`T` is a $`C^{j + M,\alpha}`
function near {lean}`x`. -/
theorem IsLocallyCkHolderAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {M : ℕ} (hk : ∀ i ∈ t, k i ≤ M) {T : 𝓓'(Ω, ℂ)}
    {x : CoordinateSpace n} {j : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : ∀ ξ, ξ ≠ 0 → constCoeffPrincipalSymbol t (fun i ↦ c i * g i x) m M ξ ≠ 0)
    (hPT : (∑ i ∈ t, c i • Distribution.smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).IsLocallyCkHolderAt j α
      x) :
    T.IsLocallyCkHolderAt (j + M) α x := by
  have hreg := (hPT.isLocallyMemBesovAt default).of_sum_smul_smulLeftCLM_iteratedLineDerivOp
    ENNReal.one_lt_top hg hk hσ
  rw [add_right_comm, ← Nat.cast_add] at hreg
  exact hreg.isLocallyCkHolderAt hα0 hα1

end Distribution
