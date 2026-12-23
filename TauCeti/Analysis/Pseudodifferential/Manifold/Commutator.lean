/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.Algebra.Module.LinearMap.Basic
import TauCeti.Analysis.Pseudodifferential.Composition.Compression
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutators of pseudodifferential operators on a manifold

Let $`P` be a classical pseudodifferential operator of order $`m` on a manifold $`M` modelled on
$`\mathbb{R}^n` ({name}`TauCeti.classicalPseudodifferentialOperators`) and $`f` a real smooth
function on $`M`. The commutator $`[f, P] = f P - P f` has order $`m - 1`
({name}`TauCeti.lie_mulLeft_mem_classicalPseudodifferentialOperators`), because the principal
symbols of $`f P` and $`P f` agree. This file computes its principal symbol of order $`m - 1`, the
Poisson bracket formula (Hörmander III, Theorem 18.1.8; Taylor, Lecture I, (2.5)–(2.7)): at a
nonzero covector $`\xi \in T^*_x M`,

$`\sigma_{m-1}([f, P])(x, \xi) = i \frac{d}{dt} \sigma_m(P)(x, \xi + t\, df_x)|_{t = 0}`

({forward}`TauCeti.classicalPrincipalSymbol_lie_mulLeft_ofReal`), the derivative of
$`\sigma_m(P)(x, \cdot)` in the direction of the covector $`df_x`. In coordinates this is
$`i \sum_k \partial_k f \, \partial_{\xi_k} \sigma_m(P)`. Iterating, the $`k`-fold commutator
$`[\cdots[P, f], \ldots, f]` ({name}`TauCeti.smulCommutator`) has order $`m - k`
({forward}`TauCeti.smulCommutator_pow_mem_classicalPseudodifferentialOperators`) and principal
symbol $`(-i)^k d^k/dt^k \sigma_m(P)(x, \xi + t df_x)|_{t = 0}`
({forward}`TauCeti.classicalPrincipalSymbol_smulCommutator_pow_ofReal`).

More generally, if $`P` and $`Q` are classical pseudodifferential operators of orders $`m'` and
$`m`, the commutator $`[P, Q]` has order $`m' + m - 1`
({name}`TauCeti.lie_mem_classicalPseudodifferentialOperators`), and its principal symbol is $`-i`
times the Poisson bracket of the principal symbols $`p = \sigma_{m'}(P)` and $`q = \sigma_m(Q)`. In
a chart $`e`, where the principal symbols are functions of a position $`y` and a frequency $`\eta`
({name}`TauCeti.chartClassicalPrincipalSymbol`), this reads

$`\sigma_{m'+m-1}([P, Q])(y, \eta) = -i \sum_k (\partial_{\eta_k} p \, \partial_{y_k} q - \partial_{y_k} p \, \partial_{\eta_k} q)`

at nonzero frequencies ({forward}`TauCeti.chartClassicalPrincipalSymbol_lie`). The proof reads
$`[P, Q]` in the chart as $`\varphi \operatorname{Op}(a \# b - b \# a) \varphi` up to an operator of
order $`-\infty`, for the chart symbols $`a`, $`b` of $`P`, $`Q` and a cutoff $`\varphi` equal to
$`1` near $`y`: the part of $`[P, Q]` that leaves the chart is removed by pseudolocality. The
Euclidean Poisson bracket formula
({name}`TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator_of_scalar`) then applies to $`a`
and $`b`, whose principal symbols near $`y` are those of $`P` and $`Q` read in the chart.

It then treats *square partitions of unity*, smooth functions $`g_i` with $`\sum_i g_i^2 = 1`. The
operator $`\sum_i g_i P g_i` is $`P` up to order $`m - 2`, not only $`m - 1`
({forward}`TauCeti.sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators`),
since

$`\sum_i g_i P g_i - P = -\frac{1}{2} \sum_i [g_i, [g_i, P]]`.

For real $`g_i` the first-order terms
$`i \sum_i g_i \, \partial_\xi \sigma_m(P) (dg_i) = \frac{i}{2} \partial_\xi \sigma_m(P) (d \sum_i g_i^2)`
cancel, as the formula above shows. Take cutoffs $`\rho_i` in charts $`e_i` whose squares add up to
$`1`, and let $`a_i` be the symbol of the chart compression of $`P` by $`\rho_i` and $`\rho_i`, that
is, the chart symbol of $`\rho_i P \rho_i`. The symmetric patched quantization
$`\sum_i \operatorname{Op}_{e_i}(a_i)`, localized by cutoffs $`\varphi_i` and $`\psi_i` equal to
$`1` on the support of $`\rho_i`, is $`\sum_i \rho_i P \rho_i`, and therefore $`P` up to order
$`m - 2` ({forward}`TauCeti.sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators`). It
differs by an operator of order $`m - 2` from the ordinary patched quantization over a partition of
unity, which is $`P` up to order $`-\infty` (the theorem
{forward (full := TauCeti.sum_chartQuantization_sub_sum_chartQuantization_mem_classicalPseudodifferentialOperators)}`sum_chartQuantization_sub_sum_chartQuantization_mem_classicalPseudodifferentialOperators`).
In general the difference does not have lower order: on $`\mathbb{R}`, with $`D = -i \partial`,
square partitions give $`\sum_i \chi_i D^2 \chi_i = D^2 + \sum_i (\chi_i')^2`. This is the manifold
form of the Euclidean comparison
{name}`TauCeti.Symbol.exists_coefficient_eq_sum_compress_sub_sum_compress`.

## The argument

In the preferred chart $`e` at $`x`, take a cutoff $`\varphi` equal to $`1` near $`e(x)` and a
cutoff $`\chi` equal to $`1` on the support of $`\varphi`, and let $`c` be the symbol of the chart
compression of $`P` by $`\chi` and $`\chi`. With $`h = \varphi \cdot (f \circ e^{-1})`, the chart
compression of $`[f, P]` by $`\varphi` and $`\varphi` is
$`u \mapsto h \operatorname{Op}(c) (\varphi u) - \varphi \operatorname{Op}(c) (h u)`, the
quantization of the difference $`h (c \# \varphi) - \varphi (c \# h)` of two compressions
({name}`TauCeti.Symbol.compress`). Their expansions to second order
({name}`TauCeti.Symbol.exists_coefficient_compress_eq`) leave
$`i \sum_k \partial_k h \, \partial_{\xi_k} c` at $`e(x)`, up to a symbol of order $`m - 2`, which
does not change the principal symbol at $`e(x)`
({name}`TauCeti.ClassicalSymbol.coefficient_principal_eq_of_forall_coefficient_eq_add`). Reading the
frequency derivative of $`\sigma(c)(e x, \cdot)` on $`T^*_x M` gives the formula.

## Main results

* {forward}`TauCeti.smulCommutator_mem_classicalPseudodifferentialOperators`: the commutator
  $`u \mapsto P(g u) - g P u` ({name}`TauCeti.smulCommutator`) has order $`m - 1`; this is
  $`-[g, P]`.
* {forward}`TauCeti.classicalPrincipalSymbol_lie_mulLeft_ofReal`: the principal symbol of $`[f, P]`.
* {forward}`TauCeti.smulCommutator_pow_mem_classicalPseudodifferentialOperators`,
  {forward}`TauCeti.classicalPrincipalSymbol_smulCommutator_pow_ofReal`: the order and the principal
  symbol of the $`k`-fold commutator $`[\cdots[P, f], \ldots, f]`.
* {forward}`TauCeti.chartClassicalPrincipalSymbol_lie`: the Poisson bracket formula for the
  principal symbol of $`[P, Q]`, in a chart.
* {forward}`TauCeti.sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators`:
  square partitions of unity reproduce $`P` up to order $`m - 2`.
* {forward}`TauCeti.sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators` and
  {forward (full := TauCeti.sum_chartQuantization_sub_sum_chartQuantization_mem_classicalPseudodifferentialOperators)}`sum_chartQuantization_sub_sum_chartQuantization_mem_classicalPseudodifferentialOperators`:
  the symmetric patched quantization over a square partition of unity, compared with $`P` and with
  the ordinary patched quantization.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1, Theorem 18.1.8.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §§2 and 8.
* R. Melrose, _Introduction to Microlocal Analysis_, §5.3.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

/-! ### The Euclidean computation -/

section Euclidean

variable {n : ℕ} {m : ℝ}

/-- Let {lean}`c` be a classical symbol of order {lean}`m`, and {lean}`φ`, {lean}`h` compactly
supported smooth real functions with $`\varphi = 1` near {lean}`y`. If the classical symbol
{lean}`s` of order $`m - 1` has the coefficient $`h (c \# \varphi) - \varphi (c \# h)` of the
operator $`u \mapsto h \operatorname{Op}(c) (\varphi u) - \varphi \operatorname{Op}(c) (h u)`, then
its principal symbol at {lean}`y` is
$`i \sum_k \partial_k h(y) \, \partial_{\xi_k} \sigma(c)(y, \cdot)`. -/
private theorem coefficient_principal_eq_of_coefficient_eq_compress_sub
    (c : ClassicalSymbol n ℂ ℂ m) (s : ClassicalSymbol n ℂ ℂ (m - 1))
    {φ h : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (hs : ∀ p, s.toSymbol.coefficient p = (c.toSymbol.compress h φ hh hφ hφc).coefficient p -
      (c.toSymbol.compress φ h hφ hh hhc).coefficient p)
    {y : CoordinateSpace n} (hφy : φ =ᶠ[𝓝 y] fun _ ↦ 1) (η : CoordinateSpace n) :
    s.principal.coefficient (y, η) = Complex.I • ∑ k, coordinateDeriv [k] h y •
      (c.principal.frequencyDeriv (EuclideanSpace.single k 1)).coefficient (y, η) := by
  obtain ⟨r₁, hr₁⟩ := c.toSymbol.exists_coefficient_compress_eq hh hφ hφc
  obtain ⟨r₂, hr₂⟩ := c.toSymbol.exists_coefficient_compress_eq hφ hh hhc
  have hφ1 : φ y = 1 := hφy.self_of_nhds
  have hdφ (k : Fin n) : coordinateDeriv [k] φ y = 0 := by
    rw [coordinateDeriv_singleton, hφy.fderiv_eq]
    simp
  -- At `y`, `s = i ∑ₖ ∂ₖh(y) ∂_{ξₖ} c + (r₁ - r₂)` with `r₁ - r₂` of order `m - 2`.
  set c' : ClassicalSymbol n ℂ ℂ (m - 1) :=
    Complex.I • ∑ k, ((coordinateDeriv [k] h y : ℝ) : ℂ) • ClassicalSymbol.frequencyDeriv k c
  have hcoef (ζ : CoordinateSpace n) : s.toSymbol.coefficient (y, ζ) =
      c'.toSymbol.coefficient (y, ζ) + (r₁ - r₂).coefficient (y, ζ) := by
    simp_rw [c', ClassicalSymbol.toSymbol_smul, ClassicalSymbol.toSymbol_sum,
      ClassicalSymbol.toSymbol_smul, ClassicalSymbol.toSymbol_frequencyDeriv,
      Symbol.coefficient_smul, Symbol.coefficient_sum, Symbol.coefficient_smul]
    rw [hs, hr₁, hr₂, Symbol.coefficient_sub]
    simp only [hφ1, hdφ, mul_one, one_mul, mul_zero, zero_smul, Finset.sum_const_zero, smul_zero,
      sub_zero, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Complex.coe_smul]
    abel
  rw [ClassicalSymbol.coefficient_principal_eq_of_forall_coefficient_eq_add (by linarith) hcoef]
  simp_rw [c', ClassicalSymbol.principal_smul, ClassicalSymbol.principal_sum,
    ClassicalSymbol.principal_smul, ClassicalSymbol.principal_frequencyDeriv]
  simp [Complex.coe_smul]

end Euclidean

/-! ### The commutator in a chart -/

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include he

/-- *The commutator with a real function in a chart.* Let {lean}`c` be the symbol of the chart
compression of {lean}`P` by a cutoff {lean}`χ` equal to $`1` on the support of {lean}`φ`. Then the
chart compression of $`[f, P]` by {lean}`φ` and {lean}`φ` is
$`u \mapsto h \operatorname{Op}(c) (\varphi u) - \varphi \operatorname{Op}(c) (h u)`, where
$`h = \varphi \cdot (f \circ e^{-1})`. -/
private theorem complexChartCompression_lie_mulLeft_ofReal_apply {m : ℝ}
    {φ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ : ∀ y ∈ tsupport φ, χ y = 1)
    {c : ClassicalSymbol n ℂ ℂ m}
    (hc : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue c.toSymbol.coefficient u y =
        e.complexChartCompression he χ χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (u : 𝓢(CoordinateSpace n, ℂ))
    (y : CoordinateSpace n) :
    e.complexChartCompression he φ φ ⁅LinearMap.mulLeft ℂ (ContMDiffMap.ofReal f), P⁆
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y =
      e.cutoffPushforward he φ f y •
          quantizeSchwartzValue c.toSymbol.coefficient (SchwartzMap.smulLeftCLM ℂ ⇑φ u) y -
        φ y • quantizeSchwartzValue c.toSymbol.coefficient
          (SchwartzMap.smulLeftCLM ℂ ⇑(e.cutoffPushforward he φ f) u) y := by
  set h := e.cutoffPushforward he φ f
  have hh : (⇑h : CoordinateSpace n → ℝ) = fun y ↦ φ y * f (e.symm y) :=
    funext (e.cutoffPushforward_apply he φ f)
  have hht : (⇑h : CoordinateSpace n → ℝ).HasTemperateGrowth :=
    (e.hasCompactSupport_cutoffPushforward he φ f).hasTemperateGrowth
      (e.contDiff_cutoffPushforward he φ f)
  set g := e.complexCutoffPullback he φ (ContMDiffMap.ofContDiff u (u.smooth ⊤))
  -- Read on `M` through `χ`, the inputs `φ u` and `h u` are `g` and `f g`.
  have h₁ : e.complexCutoffPullback he χ (ContMDiffMap.ofContDiff
      (SchwartzMap.smulLeftCLM ℂ ⇑φ u) (SchwartzMap.smooth _ ⊤)) = g :=
    e.complexCutoffPullback_ofContDiff_smulLeftCLM he hχ u
  have h₂ : e.complexCutoffPullback he χ (ContMDiffMap.ofContDiff
      (SchwartzMap.smulLeftCLM ℂ ⇑h u) (SchwartzMap.smooth _ ⊤)) = ContMDiffMap.ofReal f * g := by
    ext q
    by_cases hq : q ∈ e.source
    · simp only [g, OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hq,
        ContMDiffMap.coe_ofContDiff, SchwartzMap.smulLeftCLM_apply_apply hht, ContMDiffMap.coe_mul,
        Pi.mul_apply, ContMDiffMap.ofReal_apply, h, OpenPartialHomeomorph.cutoffPushforward_apply,
        e.left_inv hq]
      by_cases hφq : φ (e q) = 0
      · simp [hφq]
      · rw [hχ _ (subset_tsupport _ hφq), one_smul]
        simp only [Complex.real_smul]
        push_cast
        ring
    · simp [g, OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hq]
  rw [hc, hc, OpenPartialHomeomorph.complexChartCompression_apply,
    OpenPartialHomeomorph.complexChartCompression_apply,
    OpenPartialHomeomorph.complexChartCompression_apply, h₁, h₂, Ring.lie_def,
    LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, congrFun hh y]
  by_cases hφy : φ y = 0
  · simp [hφy]
  rw [hχ _ (subset_tsupport _ hφy), one_smul, one_smul]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply,
    ContMDiffMap.ofReal_apply, smul_sub, Complex.real_smul]
  push_cast
  ring

/-- *The chart symbol of the commutator with a real function.* In the setting of
{name}`complexChartCompression_lie_mulLeft_ofReal_apply`, the symbol {lean}`s` of the chart
compression of $`[f, P]` by {lean}`φ` and {lean}`φ` has the coefficient
$`h (c \# \varphi) - \varphi (c \# h)` of two compressions of {lean}`c`. -/
private theorem coefficient_eq_compress_sub_of_lie_mulLeft_ofReal {m m' : ℝ}
    {φ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ : ∀ y ∈ tsupport φ, χ y = 1)
    {c : ClassicalSymbol n ℂ ℂ m}
    (hc : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue c.toSymbol.coefficient u y =
        e.complexChartCompression he χ χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) {s : ClassicalSymbol n ℂ ℂ m'}
    (hs : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue s.toSymbol.coefficient u y =
        e.complexChartCompression he φ φ ⁅LinearMap.mulLeft ℂ (ContMDiffMap.ofReal f), P⁆
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    (hhd : ContDiff ℝ ∞ (⇑(e.cutoffPushforward he φ f) : CoordinateSpace n → ℝ))
    (hhc : HasCompactSupport (⇑(e.cutoffPushforward he φ f) : CoordinateSpace n → ℝ))
    (p : CoordinateSpace n × CoordinateSpace n) :
    s.toSymbol.coefficient p =
      (c.toSymbol.compress (e.cutoffPushforward he φ f) φ hhd φ.contDiff
          φ.hasCompactSupport).coefficient p -
        (c.toSymbol.compress φ (e.cutoffPushforward he φ f) φ.contDiff hhd hhc).coefficient p := by
  set A := c.toSymbol.compress (e.cutoffPushforward he φ f) φ hhd φ.contDiff φ.hasCompactSupport
  set B := c.toSymbol.compress φ (e.cutoffPushforward he φ f) φ.contDiff hhd hhc
  have hcs := Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq (a := s.toSymbol)
    (b := A - B) fun u _ ↦ funext fun y ↦ by
    have hsub := Symbol.quantizeSchwartzValue_coefficient_add (A - B) B u y
    rw [← Symbol.coefficient_add, sub_add_cancel] at hsub
    rw [hs, complexChartCompression_lie_mulLeft_ofReal_apply he hχ hc,
      eq_sub_of_add_eq hsub.symm, Symbol.quantizeSchwartzValue_compress,
      Symbol.quantizeSchwartzValue_compress]
  rw [hcs, Symbol.coefficient_sub, Pi.sub_apply]

end Chart

/-! ### The principal symbol of the commutator -/

section PrincipalSymbol

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- *Fibre derivatives of the principal symbol in a chart.* Let {lean}`c` be the symbol of the chart
compression of {lean}`P` by a cutoff {lean}`χ` with {lean}`χ (e x) = 1`, and $`\eta` the frequency
of the nonzero covector $`\xi \in T^*_x M` in the chart. If {lean}`h` agrees with $`f \circ e^{-1}`
near {lean}`e x`, the derivative of $`\sigma_m(P)(x, \cdot)` at {lean}`ξ` in the direction $`df_x`
is $`\sum_k \partial_k h(e(x)) \, \partial_{\xi_k} \sigma(c)(e(x), \eta)`. -/
private theorem deriv_classicalPrincipalSymbol_eq_sum_coefficient_frequencyDeriv {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {c : ClassicalSymbol n ℂ ℂ m}
    (hc : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue c.toSymbol.coefficient u y =
        e.complexChartCompression he χ χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {x : M} (hx : x ∈ e.source) (hχx : χ (e x) = 1)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) {h : CoordinateSpace n → ℝ}
    (hh : h =ᶠ[𝓝 (e x)] fun y ↦ f (e.symm y)) :
    deriv (fun t : ℝ ↦ classicalPrincipalSymbol m P x
        (ξ + t • mvfderiv 𝓘(ℝ, CoordinateSpace n) f x)) 0 =
      (∑ k, coordinateDeriv [k] h (e x) •
        (c.principal.frequencyDeriv (EuclideanSpace.single k 1)).coefficient
          (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse))) 1 := by
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  -- The linear map `L : ξ' ↦ η'` from covectors at `x` to their frequencies in the chart.
  set D := mvfderiv 𝓘(ℝ, CoordinateSpace n) e x
  let L : (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) →ₗ[ℝ] CoordinateSpace n :=
    { toFun := fun ξ' ↦ (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm (ξ'.comp D.inverse)
      map_add' := fun ξ₁ ξ₂ ↦ by simp [ContinuousLinearMap.add_comp]
      map_smul' := fun a ξ' ↦ by simp [ContinuousLinearMap.smul_comp] }
  have hL (ξ' : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      L ξ' = (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm (ξ'.comp D.inverse) :=
    rfl
  set η := L ξ
  have hη : η ≠ 0 := toDual_symm_comp_inverse_mvfderiv_ne_zero he₁ hx hξ
  -- `σ_m(P)(x, ·) = g ∘ L` for the principal symbol `g` of `c` at `e x`, read at `1`.
  set ev := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ
  set g : CoordinateSpace n → ℂ := ev ∘ fun η' ↦ c.principal.coefficient (e x, η')
  have hσ (ξ' : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      classicalPrincipalSymbol m P x ξ' = g (L ξ') := by
    have h' := coefficient_principal_apply_eq_classicalPrincipalSymbol hP he χ χ hc hx ξ'
    rw [hχx, mul_one, Complex.ofReal_one, one_mul] at h'
    exact h'.symm
  have hcd : DifferentiableAt ℝ (fun η' ↦ c.principal.coefficient (e x, η')) η :=
    (c.principal.differentiableAt_coefficient (p := (e x, η)) hη).comp η
      ((differentiableAt_const _).prodMk differentiableAt_id)
  -- Along the line `t ↦ ξ + t df_x`, `σ_m(P)(x, ·)` is `g` along `t ↦ η + t v`, `v = L(df_x)`.
  obtain ⟨v, hvL⟩ : ∃ v, L (mvfderiv 𝓘(ℝ, CoordinateSpace n) f x) = v := ⟨_, rfl⟩
  have hline : (fun t : ℝ ↦ classicalPrincipalSymbol m P x
      (ξ + t • mvfderiv 𝓘(ℝ, CoordinateSpace n) f x)) = g ∘ fun t : ℝ ↦ η + t • v :=
    funext fun t ↦ by simp [hσ, η, ← hvL]
  have hlin : HasDerivAt (fun t : ℝ ↦ η + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add η
  have hgη : HasFDerivAt g (ev.comp (fderiv ℝ (fun η' ↦ c.principal.coefficient (e x, η')) η))
      (η + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ev.hasFDerivAt.comp η hcd.hasFDerivAt
  -- The vector `v` is the gradient `∑ₖ ∂ₖh(e x) eₖ` of `f ∘ e⁻¹` at `e x`.
  have hv : v = ∑ k, coordinateDeriv [k] h (e x) • EuclideanSpace.single k 1 := by
    rw [← hvL, hL, toDual_symm_mvfderiv_comp_inverse_eq_gradient he₁ hx hh, gradient,
      ← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' (InnerProductSpace.toDual ℝ
        (CoordinateSpace n) |>.symm (fderiv ℝ h (e x)))]
    simp only [EuclideanSpace.basisFun_apply, real_inner_comm _ (EuclideanSpace.single _ _),
      InnerProductSpace.toDual_symm_apply, coordinateDeriv_singleton]
  rw [hline, (hgη.comp_hasDerivAt 0 hlin).deriv, hv, map_sum]
  simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [c.principal.coefficient_frequencyDeriv (EuclideanSpace.single k 1)
    (ξ := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm (ξ.comp D.inverse)) hη]
  simp only [ev, η, hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply]

/-- *The principal symbol of a commutator with a multiplication operator.* Let {lean}`P` be a
classical pseudodifferential operator of order {lean}`m` on {lean}`M` and {lean}`f` a real smooth
function. The commutator $`[f, P] = f P - P f`, of order $`m - 1`, has the principal symbol

$`\sigma_{m-1}([f, P])(x, \xi) = i \frac{d}{dt} \sigma_m(P)(x, \xi + t\, df_x)|_{t = 0}`

at every nonzero covector $`\xi \in T^*_x M`: the derivative of $`\sigma_m(P)(x, \cdot)` at
{lean}`ξ` in the direction of the covector $`df_x`. In coordinates this is
$`i \sum_k \partial_k f \, \partial_{\xi_k} \sigma_m(P) = -i \{f, \sigma_m(P)\}`, the Poisson
bracket formula. At $`\xi = 0` the left side vanishes while the right side need not, for instance
when $`\sigma_m(P)(x, \cdot)` is linear. -/
theorem classicalPrincipalSymbol_lie_mulLeft_ofReal {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (m - 1) ⁅LinearMap.mulLeft ℂ (ContMDiffMap.ofReal f), P⁆ x ξ =
      Complex.I * deriv (fun t : ℝ ↦ classicalPrincipalSymbol m P x
        (ξ + t • mvfderiv 𝓘(ℝ, CoordinateSpace n) f x)) 0 := by
  set e := chartAt (CoordinateSpace n) x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source _ x
  -- Cutoffs: `φ = 1` near `e x`, and `χ = 1` on the support of `φ`.
  obtain ⟨φ, hφx⟩ := TestFunction.exists_eventually_eq_one_nhds (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) (e.map_source hx)
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) φ.hasCompactSupport.isCompact φ.tsupport_subset
  have hφ1 : φ (e x) = 1 := hφx.self_of_nhds
  have hχ1 : ∀ y ∈ tsupport φ, χ y = 1 := fun y hy ↦ hχ.self_of_nhdsSet y hy
  have hχx : χ (e x) = 1 := hχ1 _ (subset_tsupport _ (by simp [hφ1]))
  -- The chart symbols `c` of `P` by `χ`, `χ` and `s` of `⁅f, P⁆` by `φ`, `φ`.
  obtain ⟨c, hc⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e he χ χ
  have hQ := lie_mulLeft_mem_classicalPseudodifferentialOperators hP (ContMDiffMap.ofReal f)
  obtain ⟨s, hs⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hQ).2 e he φ φ
  -- The function `h = φ · (f ∘ e⁻¹)` on the chart, equal to `f ∘ e⁻¹` near `e x`.
  set h := e.cutoffPushforward he φ f
  have hhd : ContDiff ℝ ∞ (⇑h : CoordinateSpace n → ℝ) := e.contDiff_cutoffPushforward he φ f
  have hhc : HasCompactSupport (⇑h : CoordinateSpace n → ℝ) :=
    e.hasCompactSupport_cutoffPushforward he φ f
  have hhe : (⇑h : CoordinateSpace n → ℝ) =ᶠ[𝓝 (e x)] fun y ↦ f (e.symm y) := by
    filter_upwards [hφx] with y hy
    rw [e.cutoffPushforward_apply he φ f, hy, one_mul]
  -- Read the principal symbol of `⁅f, P⁆` in the chart, where its symbol is
  -- `h (c # φ) - φ (c # h)`.
  have hL' := coefficient_principal_apply_eq_classicalPrincipalSymbol hQ he φ φ hs hx ξ
  rw [hφ1, mul_one, Complex.ofReal_one, one_mul] at hL'
  rw [← hL', coefficient_principal_eq_of_coefficient_eq_compress_sub c s φ.contDiff
    φ.hasCompactSupport hhd hhc (coefficient_eq_compress_sub_of_lie_mulLeft_ofReal he hχ1 hc f hs
      hhd hhc) hφx,
    deriv_classicalPrincipalSymbol_eq_sum_coefficient_frequencyDeriv hP he hc hx hχx hξ f hhe,
    smul_apply, smul_eq_mul]

end PrincipalSymbol

/-! ### The Poisson bracket formula -/

section PoissonBracket

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include he

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- *The commutator away from the diagonal.* With $`X = \chi` and $`\Theta = \theta` read on
{lean}`M` and $`\chi = 1` near the support of {lean}`θ`, the parts $`\Theta P (1 - X) Q` and
$`\Theta Q (1 - X) P` of $`\Theta [P, Q]` have order $`-\infty` by pseudolocality, so their
difference has order $`m' + m - 2`. -/
private theorem mulLeft_comp_comp_mulLeft_one_sub_comp_sub_mem {m m' : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m')
    (hQ : Q ∈ classicalPseudodifferentialOperators m) {θ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχ : ∀ᶠ z in 𝓝ˢ (tsupport θ), χ z = 1) :
    (LinearMap.mulLeft ℂ (e.complexCutoffPullback he θ 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (1 - e.complexCutoffPullback he χ 1)) ∘ₗ Q -
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he θ 1) ∘ₗ Q ∘ₗ
          LinearMap.mulLeft ℂ (1 - e.complexCutoffPullback he χ 1)) ∘ₗ P ∈
      classicalPseudodifferentialOperators (m' + m - 1 - 1) := by
  have hdisj := e.disjoint_tsupport_complexCutoffPullback_one_sub he hχ
  refine sub_mem ?_ ?_
  · have h := comp_mem_classicalPseudodifferentialOperators
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (m' - 2)
        (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP hdisj)) hQ
    rwa [show m' - 2 + m = m' + m - 1 - 1 by ring] at h
  · have h := comp_mem_classicalPseudodifferentialOperators
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (m - 2)
        (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hQ hdisj)) hP
    rwa [show m - 2 + m' = m' + m - 1 - 1 by ring] at h

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The commutator in a chart.* Let {lean}`a` and {lean}`b` be the symbols of the chart
compressions of {lean}`P` and {lean}`Q` by {lean}`χ` and {lean}`χ₂`, where $`\chi = 1` near the
support of {lean}`θ`, $`\theta = 1` on the support of {lean}`φ`, and $`\chi_2 = 1` on the support of
{lean}`χ`. Then the chart compression of {lean}`⁅P, Q⁆` by {lean}`φ` and {lean}`φ` is
$`u \mapsto \varphi \operatorname{Op}(a \# b - b \# a) (\varphi u) + \operatorname{Op}(d) u`, where
$`d` is the chart symbol of the part of {lean}`⁅P, Q⁆` away from the diagonal
({name}`mulLeft_comp_comp_mulLeft_one_sub_comp_sub_mem`). -/
private theorem complexChartCompression_lie_apply {m m' : ℝ}
    {φ θ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθφ : ∀ z ∈ tsupport φ, θ z = 1)
    (hχφ : ∀ z ∈ tsupport φ, χ z = 1) (hχ₂χ : ∀ z ∈ tsupport χ, χ₂ z = 1)
    {a : ClassicalSymbol n ℂ ℂ m'} {b : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he χ χ₂ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    (hb : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.toSymbol.coefficient u y =
        e.complexChartCompression he χ χ₂ Q (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    (u : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace n) :
    e.complexChartCompression he φ φ ⁅P, Q⁆ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) z =
      φ z • (quantizeSchwartzValue (a.sharp b
            (hasCompactSpatialSupport_of_eq_complexChartCompression he hb)).toSymbol.coefficient
            (SchwartzMap.smulLeftCLM ℂ ⇑φ u) z -
          quantizeSchwartzValue (b.sharp a
            (hasCompactSpatialSupport_of_eq_complexChartCompression he ha)).toSymbol.coefficient
            (SchwartzMap.smulLeftCLM ℂ ⇑φ u) z) +
        e.complexChartCompression he φ φ
          ((LinearMap.mulLeft ℂ (e.complexCutoffPullback he θ 1) ∘ₗ P ∘ₗ
              LinearMap.mulLeft ℂ (1 - e.complexCutoffPullback he χ 1)) ∘ₗ Q -
            (LinearMap.mulLeft ℂ (e.complexCutoffPullback he θ 1) ∘ₗ Q ∘ₗ
              LinearMap.mulLeft ℂ (1 - e.complexCutoffPullback he χ 1)) ∘ₗ P)
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) z := by
  -- Split `⁅P, Q⁆ = (P X Q - Q X P) + (P (1 - X) Q - Q (1 - X) P)`; `φ` sees the second part
  -- only through `Θ`, and the first one is `φ Op(a # b - b # a) φ`.
  set X := e.complexCutoffPullback he χ 1
  have hχ₂φ : ∀ z ∈ tsupport φ, χ₂ z = 1 := fun z hz ↦
    hχ₂χ z (subset_tsupport _ (by simp [hχφ z hz]))
  rw [quantizeSchwartzValue_sharp_eq_complexChartCompression_comp_mulLeft_comp he hχ₂χ ha hb,
    quantizeSchwartzValue_sharp_eq_complexChartCompression_comp_mulLeft_comp he hχ₂χ hb ha,
    smul_sub, OpenPartialHomeomorph.smul_complexChartCompression_smulLeftCLM he hχφ hχ₂φ,
    OpenPartialHomeomorph.smul_complexChartCompression_smulLeftCLM he hχφ hχ₂φ, Ring.lie_def,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.comp_eq_comp_mulLeft_comp_add_comp_mulLeft_one_sub_comp P Q X,
    LinearMap.comp_eq_comp_mulLeft_comp_add_comp_mulLeft_one_sub_comp Q P X]
  simp only [X, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply, LinearMap.comp_assoc,
    OpenPartialHomeomorph.complexChartCompression_mulLeft_comp_of_eq_one he hθφ]
  ring

/-- *The commutator symbol in a chart.* Let {lean}`a` and {lean}`b` be the symbols of the chart
compressions of {lean}`P` and {lean}`Q` by cutoffs {lean}`χ` and {lean}`χ₂` equal to $`1` near
{lean}`y`. The classical symbol $`c_0` of order $`m' + m - 1` of their commutator $`a \# b - b \# a`
has, at $`(y, \eta)` with $`\eta \ne 0`, the principal symbol $`-i \{p, q\}`, for the principal
symbols $`p` of {lean}`P` and $`q` of {lean}`Q` read in the chart. -/
private theorem exists_inclusion_eq_sharpCommutator_and_coefficient_principal_eq {m m' : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m')
    (hQ : Q ∈ classicalPseudodifferentialOperators m) {χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {a : ClassicalSymbol n ℂ ℂ m'} {b : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he χ χ₂ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    (hb : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.toSymbol.coefficient u y =
        e.complexChartCompression he χ χ₂ Q (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {y η : CoordinateSpace n} (hy : y ∈ e.target) (hχ : ∀ᶠ z in 𝓝 y, χ z = 1)
    (hχ₂ : ∀ᶠ z in 𝓝 y, χ₂ z = 1) (hη : η ≠ 0) :
    ∃ c₀ : ClassicalSymbol n ℂ ℂ (m' + m - 1),
      ClassicalSymbol.inclusion 1 (by simp) c₀ = a.sharpCommutator b
        (hasCompactSpatialSupport_of_eq_complexChartCompression he ha)
        (hasCompactSpatialSupport_of_eq_complexChartCompression he hb) ∧
      c₀.principal.coefficient (y, η) 1 = -Complex.I * ∑ k,
        (fderiv ℝ (chartClassicalPrincipalSymbol m' P e) (y, η) (0, EuclideanSpace.single k 1) *
            fderiv ℝ (chartClassicalPrincipalSymbol m Q e) (y, η) (EuclideanSpace.single k 1, 0) -
          fderiv ℝ (chartClassicalPrincipalSymbol m' P e) (y, η) (EuclideanSpace.single k 1, 0) *
            fderiv ℝ (chartClassicalPrincipalSymbol m Q e) (y, η)
              (0, EuclideanSpace.single k 1)) := by
  obtain ⟨c₀, hc₀, hσ₀⟩ := ClassicalSymbol.exists_inclusion_eq_sharpCommutator_of_scalar a b
    (hasCompactSpatialSupport_of_eq_complexChartCompression he ha)
    (hasCompactSpatialSupport_of_eq_complexChartCompression he hb)
  refine ⟨c₀, hc₀, ?_⟩
  have hlin (f : ℂ →L[ℂ] ℂ) (w : ℂ) : f w = f 1 * w := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hσ₀]
  simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    fderiv_chartClassicalPrincipalSymbol hP he ha hy hχ hχ₂ hη,
    fderiv_chartClassicalPrincipalSymbol hQ he hb hy hχ hχ₂ hη,
    HomogeneousSymbol.coefficient_frequencyDeriv_eq_fderiv _ _ hη,
    HomogeneousSymbol.coefficient_spatialDeriv_eq_fderiv]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hlin (fderiv ℝ a.principal.coefficient (y, η) (0, EuclideanSpace.single k 1)),
    hlin (fderiv ℝ a.principal.coefficient (y, η) (EuclideanSpace.single k 1, 0))]

/-- *The Poisson bracket formula.* Let {lean}`P` and {lean}`Q` be classical pseudodifferential
operators of orders {lean}`m'` and {lean}`m` on {lean}`M`, so that their commutator
{lean}`⁅P, Q⁆ = P ∘ Q - Q ∘ P` has order $`m' + m - 1`. Read the principal symbols
$`p = \sigma_{m'}(P)` and $`q = \sigma_m(Q)` in a chart {lean}`e` as functions of a position
{lean}`y` and a frequency {lean}`η` ({name}`TauCeti.chartClassicalPrincipalSymbol`). Then at every
point of the chart target and every nonzero frequency,

$`\sigma_{m'+m-1}([P, Q]) = -i \{p, q\}`,
$`\{p, q\} = \sum_k (\partial_{\eta_k} p \, \partial_{y_k} q - \partial_{y_k} p \, \partial_{\eta_k} q)`,

$`-i` times the Poisson bracket of the principal symbols. -/
theorem chartClassicalPrincipalSymbol_lie {m m' : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m')
    (hQ : Q ∈ classicalPseudodifferentialOperators m) {y η : CoordinateSpace n}
    (hy : y ∈ e.target) (hη : η ≠ 0) :
    chartClassicalPrincipalSymbol (m' + m - 1) ⁅P, Q⁆ e (y, η) =
      -Complex.I * ∑ k,
        (fderiv ℝ (chartClassicalPrincipalSymbol m' P e) (y, η) (0, EuclideanSpace.single k 1) *
            fderiv ℝ (chartClassicalPrincipalSymbol m Q e) (y, η) (EuclideanSpace.single k 1, 0) -
          fderiv ℝ (chartClassicalPrincipalSymbol m' P e) (y, η) (EuclideanSpace.single k 1, 0) *
            fderiv ℝ (chartClassicalPrincipalSymbol m Q e) (y, η)
              (0, EuclideanSpace.single k 1)) := by
  -- Cutoffs in the chart: `φ = 1` near `y`, `θ = 1` near the support of `φ`, `χ = 1` near the
  -- support of `θ`, and `χ₂ = 1` near the support of `χ`.
  obtain ⟨φ, hφy⟩ := TestFunction.exists_eventually_eq_one_nhds (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) hy
  obtain ⟨θ, hθ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) θ.hasCompactSupport.isCompact θ.tsupport_subset
  obtain ⟨χ₂, hχ₂, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) χ.hasCompactSupport.isCompact χ.tsupport_subset
  have hθφ : ∀ z ∈ tsupport φ, θ z = 1 := fun z hz ↦ hθ.self_of_nhdsSet z hz
  have hχ₂χ : ∀ z ∈ tsupport χ, χ₂ z = 1 := fun z hz ↦ hχ₂.self_of_nhdsSet z hz
  have hχφ : ∀ z ∈ tsupport φ, χ z = 1 := fun z hz ↦
    hχ.self_of_nhdsSet z (subset_tsupport _ (by simp [hθφ z hz]))
  have hχ₂φ : ∀ z ∈ tsupport φ, χ₂ z = 1 := fun z hz ↦
    hχ₂χ z (subset_tsupport _ (by simp [hχφ z hz]))
  have hφsupp : ∀ᶠ z in 𝓝 y, z ∈ tsupport φ :=
    hφy.mono fun z hz ↦ subset_tsupport _ (by simp [hz])
  -- The chart symbols: `a` of `P` and `b` of `Q` by `χ` and `χ₂`, `s` of `⁅P, Q⁆` by `φ` and
  -- `φ`, `d` of its part away from the diagonal, and `c₀` of the commutator `a # b - b # a`.
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e he χ χ₂
  obtain ⟨b, hb⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hQ).2 e he χ χ₂
  have hPQ := lie_mem_classicalPseudodifferentialOperators hP hQ
  obtain ⟨s, hs⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hPQ).2 e he φ φ
  obtain ⟨d, hd⟩ := (mem_classicalPseudodifferentialOperators_iff.1
    (mulLeft_comp_comp_mulLeft_one_sub_comp_sub_mem he hP hQ hχ)).2 e he φ φ
  obtain ⟨c₀, hc₀, hσ₀⟩ := exists_inclusion_eq_sharpCommutator_and_coefficient_principal_eq he
    hP hQ ha hb hy (hφsupp.mono hχφ) (hφsupp.mono hχ₂φ) hη
  -- In the chart `s = φ (c₀ # φ) + d`, so `s` and `c₀` have the same principal symbol at `y`.
  have hσ := c₀.coefficient_principal_eq_of_coefficient_eq_compress_add s d.toSymbol φ.contDiff
    φ.hasCompactSupport (ClassicalSymbol.coefficient_eq_compress_add_of_sharpCommutator hc₀
      φ.contDiff φ.hasCompactSupport fun u z ↦ by
      rw [hs, complexChartCompression_lie_apply he hθφ hχφ hχ₂χ ha hb, hd]) hφy η
  have hL : s.principal.coefficient (y, η) 1 =
      chartClassicalPrincipalSymbol (m' + m - 1) ⁅P, Q⁆ e (y, η) :=
    (eventuallyEq_chartClassicalPrincipalSymbol hPQ he hs hy hφy hφy η).self_of_nhds
  rw [← hL, hσ, hσ₀]

end PoissonBracket

/-! ### Square partitions of unity -/

section SquarePartition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ} {ι : Type*} {s : Finset ι}

/-- *Commutators with multiplication operators lose one order.* If {lean}`P` is a classical
pseudodifferential operator of order {lean}`m` and {lean}`g` a complex-valued smooth function on
{lean}`M`, the commutator $`u \mapsto P(g u) - g P u` ({name}`TauCeti.smulCommutator`) is a
classical pseudodifferential operator of order $`m - 1`. -/
theorem smulCommutator_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    smulCommutator ℂ g P ∈ classicalPseudodifferentialOperators (m - 1) := by
  rw [smulCommutator_eq_neg_lie_mulLeft]
  exact neg_mem (lie_mulLeft_mem_classicalPseudodifferentialOperators hP g)

/-- *Sums of double commutators with multiplication operators lose two orders.* If {lean}`P` is a
classical pseudodifferential operator of order {lean}`m` and the $`g_i` are complex-valued smooth
functions on {lean}`M`, then $`\sum_i [[P, g_i], g_i]` ({name}`TauCeti.smulCommutator`) is a
classical pseudodifferential operator of order $`m - 2`. -/
theorem sum_smulCommutator_smulCommutator_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∑ i ∈ s, smulCommutator ℂ (g i) (smulCommutator ℂ (g i) P) ∈
      classicalPseudodifferentialOperators (m - 2) :=
  Submodule.sum_mem _ fun i _ ↦ by
    simpa [sub_sub, one_add_one_eq_two] using
      smulCommutator_mem_classicalPseudodifferentialOperators
        (smulCommutator_mem_classicalPseudodifferentialOperators hP (g i)) (g i)

/-- *Square partitions reproduce an operator modulo order $`m - 2`.* If {lean}`P` is a classical
pseudodifferential operator of order {lean}`m` and the smooth functions $`g_i` satisfy
$`\sum_i g_i^2 = 1`, then $`\sum_i g_i P g_i - P` has order $`m - 2`, not only $`m - 1`: it is
$`-\frac{1}{2} \sum_i [g_i, [g_i, P]]`, and each commutator with a multiplication operator lowers
the order by one. -/
theorem sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : ∑ i ∈ s, g i ^ 2 = 1) :
    ∑ i ∈ s, LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i) - P ∈
      classicalPseudodifferentialOperators (m - 2) := by
  -- `gᵢ P gᵢ` is `gᵢ • P ∘ₗ Algebra.lsmul ℂ ℂ _ gᵢ`.
  have hcomp : ∑ i ∈ s, LinearMap.mulLeft ℂ (g i) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ (g i) =
      ∑ i ∈ s, g i • P ∘ₗ Algebra.lsmul ℂ ℂ _ (g i) := by
    simp only [← Algebra.lsmul_eq_mulLeft, Algebra.lsmul_eq_smul_one, LinearMap.smul_comp,
      Module.End.one_eq_id, LinearMap.id_comp]
  rw [hcomp, ← neg_mem_iff, neg_sub, sub_sum_smul_comp_lsmul_eq hg]
  exact Submodule.smul_mem _ _
    (sum_smulCommutator_smulCommutator_mem_classicalPseudodifferentialOperators hP g)

variable {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ρ φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {a : ι → ClassicalSymbol n ℂ ℂ m}

/-- *Symmetric quantization over a square partition of unity.* Let $`\rho_i` be cutoffs in charts
$`e_i` whose squares, read on {lean}`M`, add up to $`1`, and $`a_i` the symbol of the chart
compression of a classical pseudodifferential operator {lean}`P` of order {lean}`m` by $`\rho_i` and
$`\rho_i`. If $`\varphi_i` and $`\psi_i` are cutoffs equal to $`1` on the supports of the $`\rho_i`,
the symmetric patched operator $`\sum_i \operatorname{Op}_{e_i}(a_i)`, localized by $`\varphi_i` on
the left and $`\psi_i` on the right, is $`\sum_i \rho_i P \rho_i`, and it differs from {lean}`P` by
an operator of order $`m - 2`. -/
theorem sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hρ : ∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1 ^ 2 = 1)
    (ha : ∀ i ∈ s, ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u x =
        (e i).complexChartCompression (he i) (ρ i) (ρ i) P
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (hφ : ∀ i ∈ s, EqOn (φ i) 1 (tsupport (ρ i)))
    (hψ : ∀ i ∈ s, EqOn (ψ i) 1 (tsupport (ρ i))) :
    ∑ i ∈ s, (e i).chartQuantization (he i) (φ i) (ψ i) (a i) - P ∈
      classicalPseudodifferentialOperators (m - 2) := by
  rw [Finset.sum_congr rfl fun i hi ↦ (e i).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he i)
    (ha i hi) (hφ i hi) (hψ i hi)]
  exact sum_mulLeft_comp_comp_mulLeft_sub_mem_classicalPseudodifferentialOperators hP hρ

/-- *The symmetric and the ordinary patched quantizations differ by order $`m - 2`.* The symmetric
quantization of {lean}`P` over a square partition of unity
({name}`TauCeti.sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators`) and the
ordinary quantization over a partition of unity
({name}`TauCeti.sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`) differ by an
operator of order $`m - 2`. -/
theorem sum_chartQuantization_sub_sum_chartQuantization_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hρ : ∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1 ^ 2 = 1)
    (ha : ∀ i ∈ s, ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u x =
        (e i).complexChartCompression (he i) (ρ i) (ρ i) P
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (hφ : ∀ i ∈ s, EqOn (φ i) 1 (tsupport (ρ i))) (hψ : ∀ i ∈ s, EqOn (ψ i) 1 (tsupport (ρ i)))
    {κ : Type*} {t : Finset κ}
    {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ρ' χ' φ' ψ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    {b : κ → ClassicalSymbol n ℂ ℂ m}
    (hρ' : ∑ j ∈ t, (e' j).complexCutoffPullback (he' j) (ρ' j) 1 = 1)
    (hχ' : ∀ j ∈ t, ∀ᶠ y in 𝓝ˢ (tsupport (ρ' j)), χ' j y = 1)
    (hb : ∀ j ∈ t, ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue (b j).toSymbol.coefficient u x =
        (e' j).complexChartCompression (he' j) (ρ' j) (χ' j) P
          (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (hφ' : ∀ j ∈ t, EqOn (φ' j) 1 (tsupport (ρ' j)))
    (hψ' : ∀ j ∈ t, EqOn (ψ' j) 1 (tsupport (χ' j))) :
    ∑ i ∈ s, (e i).chartQuantization (he i) (φ i) (ψ i) (a i) -
        ∑ j ∈ t, (e' j).chartQuantization (he' j) (φ' j) (ψ' j) (b j) ∈
      classicalPseudodifferentialOperators (m - 2) := by
  rw [← sub_add_sub_cancel _ P]
  exact add_mem (sum_chartQuantization_sub_mem_classicalPseudodifferentialOperators hP hρ ha hφ hψ)
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _
      (sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators hP hρ' hχ' hb hφ' hψ'))

end SquarePartition

/-! ### Iterated commutators with a function -/

section IteratedCommutator

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

/-- *Iterated commutators with a function lose one order each.* If {lean}`P` is a classical
pseudodifferential operator of order {lean}`m` and {lean}`g` a complex-valued smooth function, the
{lean}`k`-fold commutator $`[\cdots[P, g], \ldots, g]` ({name}`TauCeti.smulCommutator`) has order
$`m - k`. -/
theorem smulCommutator_pow_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (k : ℕ) :
    (smulCommutator ℂ g ^ k) P ∈ classicalPseudodifferentialOperators (m - k) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, ← sub_sub]
    exact smulCommutator_mem_classicalPseudodifferentialOperators ih g

/-- *The principal symbol of an iterated commutator with a real function.* For a classical
pseudodifferential operator {lean}`P` of order {lean}`m` and a real smooth function {lean}`f`, the
{lean}`k`-fold commutator $`[\cdots[P, f], \ldots, f]` of order $`m - k` has the principal symbol

$`\sigma_{m-k}([\cdots[P, f], \ldots, f])(x, \xi) = (-i)^k d^k/dt^k \sigma_m(P)(x, \xi + t df_x)|_{t = 0}`

at every nonzero covector $`\xi \in T^*_x M`: up to the factor $`(-i)^k`, the {lean}`k`-th
derivative of $`\sigma_m(P)(x, \cdot)` at {lean}`ξ` in the direction of $`df_x`. For $`k = 1` this
is {name}`TauCeti.classicalPrincipalSymbol_lie_mulLeft_ofReal`, since $`[P, f] = -[f, P]`; for
instance $`[D, x] = -i` for $`D = -i \frac{d}{dx}` on $`\mathbb{R}`, whose principal symbol is
{lean}`ξ`. -/
theorem classicalPrincipalSymbol_smulCommutator_pow_ofReal
    (hP : P ∈ classicalPseudodifferentialOperators m) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (k : ℕ) (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (m - k) ((smulCommutator ℂ (ContMDiffMap.ofReal f) ^ k) P) x ξ =
      (-Complex.I) ^ k * iteratedDeriv k (fun t : ℝ ↦ classicalPrincipalSymbol m P x
        (ξ + t • mvfderiv 𝓘(ℝ, CoordinateSpace n) f x)) 0 := by
  set v := mvfderiv 𝓘(ℝ, CoordinateSpace n) f x
  induction k generalizing ξ with
  | zero => simp
  | succ k ih =>
    set g : ℝ → ℂ := fun s ↦ classicalPrincipalSymbol m P x (ξ + s • v)
    -- Near `t = 0` the covector `ξ + t df_x` is nonzero, so the formula of order `k` applies.
    have hne : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • v ≠ 0 :=
      (show Continuous fun t : ℝ ↦ ξ + t • v by fun_prop).continuousAt.eventually_ne
        (by simpa using hξ)
    have hd : (fun t : ℝ ↦ classicalPrincipalSymbol (m - k)
          ((smulCommutator ℂ (ContMDiffMap.ofReal f) ^ k) P) x (ξ + t • v)) =ᶠ[𝓝 0]
        fun t ↦ (-Complex.I) ^ k * iteratedDeriv k g t := by
      filter_upwards [hne] with t ht
      rw [ih ht]
      congr 1
      have hshift := congrFun (iteratedDeriv_comp_add_const (n := k) (f := g) (s := t)) 0
      rw [zero_add] at hshift
      rw [← hshift]
      congr 2
      ext s
      simp only [g, add_smul, add_assoc, add_comm (s • v)]
    -- The commutator with `f` is `-⁅f, ·⁆`, whose principal symbol is a derivative along `df_x`.
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, ← sub_sub, smulCommutator_eq_neg_lie_mulLeft,
      classicalPrincipalSymbol_neg,
      classicalPrincipalSymbol_lie_mulLeft_ofReal
        (smulCommutator_pow_mem_classicalPseudodifferentialOperators hP _ k) f x hξ,
      hd.deriv_eq, deriv_const_mul_field', iteratedDeriv_succ, pow_succ]
    ring

end IteratedCommutator

end TauCeti
