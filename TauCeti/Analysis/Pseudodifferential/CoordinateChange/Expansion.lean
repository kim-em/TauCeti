/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Expansion
public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The complete expansion of a symbol under a change of coordinates

Let $`\kappa` be a smooth homeomorphism of $`\mathbb{R}^n`, $`a` a symbol of order $`m` vanishing at
positions outside a compact set $`K` and $`\psi` a smooth compactly supported cutoff, such that
$`D\kappa` is invertible on the support of $`\psi` and the averaged derivative
$`\operatorname{hadamardFactor}(\kappa, y, x)` of $`\kappa` on the segment from $`y` to $`x` is
invertible whenever $`\kappa x \in K` and $`y` lies in the support of $`\psi` (the hypotheses of
{name}`TauCeti.Symbol.exists_quantizeSchwartzValue_comp_eq`). The transported operator
$`u \mapsto \operatorname{Op}(a) ((\psi u) \circ \kappa^{-1}) \circ \kappa` is
$`\operatorname{Op}(b)` for a symbol $`b` of order $`m`. This file gives the complete asymptotic
expansion of $`b`, with terms depending only on $`a`, $`\kappa` and $`\psi`:

$`b \sim \sum_k T_k(a)`,
$`T_k(a)(x, \xi) = \frac{(-i)^k}{k!} \sum_{|\alpha| = k} \partial_y^\alpha \partial_\xi^\alpha c(x, y, \xi) |_{y = x}`,

where $`c` is the Kuranishi amplitude
$`c(x, y, \xi) = \psi(y) |\det D\kappa(y)| |\det N(x, y)| a(\kappa x, N(x, y) \xi)`
({name}`TauCeti.kuranishiCoefficient`), $`N(x, y) = (\Phi(x, y)^{-1})^*` for the averaged derivative
$`\Phi(x, y)` of $`\kappa` on the segment from $`y` to $`x`
($`\operatorname{hadamardFactor}(\kappa, y, x)`), and the sum runs over the words $`\alpha` of
coordinate indices of length $`k` ({forward}`TauCeti.kuranishiTerm`). That is: each $`T_k(a)` is a
symbol of order $`m - k` and $`b` is their asymptotic sum in the sense of
{name}`TauCeti.Symbol.IsAsymptoticSum`, so for every $`N`, $`b - \sum_{k < N} T_k(a)` is a symbol of
order $`m - N`
({forward}`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_quantizeSchwartzValue_comp_eq`).
The leading term is the pullback of $`a` by the cotangent map of $`\kappa`,
$`T_0(a)(x, \xi) = \psi(x) a(\kappa x, (D\kappa(x)^*)^{-1} \xi)`
({forward}`TauCeti.kuranishiTerm_zero`).

This is the coordinate transformation law of full symbols (Hörmander, Theorem 18.1.17). The symbol
$`b` is the left symbol of an amplitude $`g(x, y) a(\kappa x, M(x, y) \xi)` built by Kuranishi's
trick ({name}`TauCeti.Symbol.exists_amplitude_quantizeSchwartzValue_comp_eq`), whose expansion is
the amplitude expansion $`b \sim \sum_k \operatorname{leftTerm}(k)` (with
{name}`TauCeti.Amplitude.leftTerm`) ({name}`TauCeti.Amplitude.isAsymptoticSum_leftSymbol`). The data
$`M` and $`g` involve choices of cutoffs, but the amplitude agrees with the Kuranishi amplitude near
every point $`(x, x, \xi)` of the diagonal, and the $`k`-th term of the amplitude expansion only
involves derivatives at the diagonal ({name}`TauCeti.Amplitude.coefficient_leftTerm`), which only
see the amplitude near the diagonal ({name}`Filter.EventuallyEq.iteratedFDerivAlong`). So the terms
of the expansion are those of the Kuranishi amplitude, whatever the choices.

## Main definitions

* $`\operatorname{kuranishiTerm}(\kappa, \psi, f, k)`: the term $`T_k` of order $`m - k` of the
  expansion.

## Main results

* {forward}`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_quantizeSchwartzValue_comp_eq`:
  the transported operator is $`\operatorname{Op}(b)` with $`b \sim \sum_k T_k(a)`, the $`T_k(a)`
  being symbols of order $`m - k`.
* {forward}`TauCeti.kuranishiTerm_zero`: the leading term is
  $`\psi(x) a(\kappa x, (D\kappa(x)^*)^{-1} \xi)`.
* {forward}`Filter.EventuallyEq.kuranishiTerm_eq`,
  {forward}`TauCeti.kuranishiTerm_eq_zero_of_notMem_tsupport`: the term at $`x` only depends on the
  Kuranishi amplitude near $`(x, x, \xi)`, and vanishes off the support of $`\psi`.
* {forward}`TauCeti.kuranishiTerm_sum`: the terms are additive in the cutoff $`\psi`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1,
  Theorem 18.1.17 and its proof.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8.
-/

public section

noncomputable section

open Filter
open scoped ContDiff SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- *The term of order $`m - k` of the expansion of a symbol under a change of coordinates.* For
the change of coordinates $`z = \kappa x` with cutoff {lean}`ψ`, it is

$`T_k(f)(x, \xi) = \frac{(-i)^k}{k!} \sum_{|\alpha| = k} \partial_y^\alpha \partial_\xi^\alpha c(x, y, \xi) |_{y = x}`,

where $`c` = {lean}`TauCeti.kuranishiCoefficient κ ψ f` is the Kuranishi amplitude of {lean}`f` and
the sum runs over the words $`\alpha` of coordinate indices of length {lean}`k`. This is the formula
of the {lean}`k`-th term of the expansion of the left symbol of an amplitude
({name}`TauCeti.Amplitude.coefficient_leftTerm`), applied to $`c`. -/
def kuranishiTerm (κ : CoordinateSpace n → CoordinateSpace n) (ψ : CoordinateSpace n → ℝ)
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (k : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ((-Complex.I) ^ k / k.factorial) • ∑ w : Fin k → Fin n,
    iteratedFDerivAlong ℝ (amplitudeDirections [] (List.ofFn w) (List.ofFn w))
      (kuranishiCoefficient κ ψ f) (p.1, p.1, p.2)

theorem kuranishiTerm_apply (κ : CoordinateSpace n → CoordinateSpace n) (ψ : CoordinateSpace n → ℝ)
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (k : ℕ) (x ξ : CoordinateSpace n) :
    kuranishiTerm κ ψ f k (x, ξ) = ((-Complex.I) ^ k / k.factorial) • ∑ w : Fin k → Fin n,
      iteratedFDerivAlong ℝ (amplitudeDirections [] (List.ofFn w) (List.ofFn w))
        (kuranishiCoefficient κ ψ f) (x, x, ξ) :=
  (rfl)

/-- The terms of a change of coordinates at {lean}`x` only depend on the Kuranishi amplitude near
$`(x, x, \xi)`. -/
theorem _root_.Filter.EventuallyEq.kuranishiTerm_eq {κ₁ κ₂ : CoordinateSpace n → CoordinateSpace n}
    {ψ₁ ψ₂ : CoordinateSpace n → ℝ} {f₁ f₂ : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    {x ξ : CoordinateSpace n}
    (h : kuranishiCoefficient κ₁ ψ₁ f₁ =ᶠ[𝓝 (x, x, ξ)] kuranishiCoefficient κ₂ ψ₂ f₂) (k : ℕ) :
    kuranishiTerm κ₁ ψ₁ f₁ k (x, ξ) = kuranishiTerm κ₂ ψ₂ f₂ k (x, ξ) := by
  rw [kuranishiTerm_apply, kuranishiTerm_apply]
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ (h.iteratedFDerivAlong _).eq_of_nhds

/-- *The leading term of a change of coordinates is the pullback by the cotangent map.* Where
$`D\kappa(x)` is invertible, $`T_0(f)(x, \xi) = \psi(x) f(\kappa x, (D\kappa(x)^*)^{-1} \xi)`. -/
theorem kuranishiTerm_zero (κ : CoordinateSpace n → CoordinateSpace n) (ψ : CoordinateSpace n → ℝ)
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) {x : CoordinateSpace n}
    (hx : IsUnit (fderiv ℝ κ x)) (ξ : CoordinateSpace n) :
    kuranishiTerm κ ψ f 0 (x, ξ) =
      ψ x • f (κ x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)) ξ) := by
  rw [kuranishiTerm_apply, Fintype.sum_unique]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, List.ofFn_zero,
    amplitudeDirections_def, List.map_nil, List.nil_append, iteratedFDerivAlong_nil,
    kuranishiCoefficient_apply, hadamardFactor_self, ← abs_mul,
    ContinuousLinearMap.det_mul_det_adjoint_ringInverse hx, abs_one, mul_one]

/-- *The terms of a change of coordinates are supported in the support of the cutoff.* Outside
the support of {lean}`ψ`, every term $`T_k(f)` vanishes. -/
theorem kuranishiTerm_eq_zero_of_notMem_tsupport (κ : CoordinateSpace n → CoordinateSpace n)
    {ψ : CoordinateSpace n → ℝ} (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (k : ℕ) {x : CoordinateSpace n} (hx : x ∉ tsupport ψ) (ξ : CoordinateSpace n) :
    kuranishiTerm κ ψ f k (x, ξ) = 0 := by
  -- Near `(x, x, ξ)` the cutoff `ψ(y)` vanishes, hence so does the Kuranishi amplitude.
  have h : kuranishiCoefficient κ ψ f =ᶠ[𝓝 (x, x, ξ)] 0 := by
    filter_upwards [((continuous_fst.comp continuous_snd).tendsto (x, x, ξ)).eventually
      (notMem_tsupport_iff_eventuallyEq.1 hx)] with ⟨x', y, η⟩ hp
    simp [show ψ y = 0 from hp]
  simp [kuranishiTerm_apply, iteratedFDerivAlong_eq_zero_of_eventuallyEq_zero h]

/-- *The terms of a change of coordinates are additive in the cutoff*, when the Kuranishi amplitudes
of the pieces are smooth (as they are for a smooth {lean}`κ` all of whose Hadamard factors are
invertible, {name}`TauCeti.contDiff_kuranishiCoefficient`). -/
theorem kuranishiTerm_sum (κ : CoordinateSpace n → CoordinateSpace n) {ι : Type*} (s : Finset ι)
    {ψ : ι → CoordinateSpace n → ℝ} {f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hψf : ∀ i ∈ s, ContDiff ℝ ∞ (kuranishiCoefficient κ (ψ i) f)) (k : ℕ) :
    kuranishiTerm κ (∑ i ∈ s, ψ i) f k = ∑ i ∈ s, kuranishiTerm κ (ψ i) f k := by
  have hsum : kuranishiCoefficient κ (∑ i ∈ s, ψ i) f = ∑ i ∈ s, kuranishiCoefficient κ (ψ i) f :=
    funext fun ⟨x', y, η⟩ ↦ by
      simp [kuranishiCoefficient_apply, Finset.sum_apply, Finset.sum_mul, Finset.sum_smul]
  funext ⟨x, ξ⟩
  simp only [kuranishiTerm_apply, hsum, iteratedFDerivAlong_sum s hψf _ (by simp),
    Finset.sum_apply]
  rw [Finset.sum_comm, Finset.smul_sum]

variable [CompleteSpace W]

/-- *The complete expansion of a symbol under a change of coordinates.* Let {lean}`κ` be a smooth
homeomorphism of $`\mathbb{R}^n`, {lean}`a` a symbol of order {lean}`m` vanishing at positions
outside a compact set {lean}`K`, and {lean}`ψ` a smooth compactly supported cutoff such that
$`D\kappa` is invertible on the support of {lean}`ψ`. Suppose the averaged derivative
$`\operatorname{hadamardFactor}(\kappa, y, x)` of {lean}`κ` on the segment from $`y` to $`x` is
invertible whenever $`\kappa x \in K` and $`y` lies in the support of {lean}`ψ`. Then the
transported operator $`u \mapsto \operatorname{Op}(a) ((\psi u) \circ \kappa^{-1}) \circ \kappa` is
$`\operatorname{Op}(b)` for a symbol $`b` of order {lean}`m` with

$`b \sim \sum_k T_k(a)` ({name}`TauCeti.Symbol.IsAsymptoticSum`),

where $`T_k(a)` = {lean}`TauCeti.kuranishiTerm κ ψ a.coefficient` applied to $`k` is a symbol
$`t(k)` of order $`m - k` computed from the Kuranishi amplitude of {lean}`a` alone, and
$`T_0(a)(x, \xi) = \psi(x) a(\kappa x, (D\kappa(x)^*)^{-1} \xi)`
({name}`TauCeti.kuranishiTerm_zero`). In particular $`b` is determined by {lean}`a`, {lean}`κ` and
{lean}`ψ` modulo smoothing symbols
({name}`TauCeti.Symbol.IsAsymptoticSum.isAsymptoticSum_iff_isSmoothing_sub`). -/
theorem Symbol.exists_isAsymptoticSum_kuranishiTerm_and_quantizeSchwartzValue_comp_eq {m : ℝ}
    (a : Symbol n V W m) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0)
    (κ : CoordinateSpace n ≃ₜ CoordinateSpace n) (hκ : ContDiff ℝ ∞ κ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hκ' : ∀ y ∈ tsupport ψ, IsUnit (fderiv ℝ κ y))
    (hΦ : ∀ x, κ x ∈ K → ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor κ y x)) :
    ∃ (b : Symbol n V W m) (t : ∀ k : ℕ, Symbol n V W (m - k)),
      (∀ k, (t k).coefficient = kuranishiTerm κ ψ a.coefficient k) ∧
      Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (Symbol.inclusion (by simp) b) t ∧
      ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y, v (κ y) = ψ y • u y) → ∀ x,
        quantizeSchwartzValue a.coefficient v (κ x) = quantizeSchwartzValue b.coefficient u x := by
  obtain ⟨M, g, hM, hg, hgc, hgM, -, -, hloc, hop⟩ :=
    a.exists_amplitude_quantizeSchwartzValue_comp_eq hK haK κ hκ hψ hψc hκ' hΦ
  have hc := a.hasProperInputSupport_compAmplitude hκ hM hg hgc hgM
  -- The terms of the amplitude expansion are the Kuranishi terms, since the amplitude is the
  -- Kuranishi amplitude near the diagonal.
  have hterm (k : ℕ) (x ξ : CoordinateSpace n) :
      ((a.compAmplitude hκ hM hg hgc hgM).leftTerm k).coefficient (x, ξ) =
        kuranishiTerm κ ψ a.coefficient k (x, ξ) := by
    rw [Amplitude.coefficient_leftTerm, kuranishiTerm_apply]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ ((hloc x ξ).iteratedFDerivAlong _).eq_of_nhds
  exact ⟨_, _, fun k ↦ funext fun p ↦ hterm k p.1 p.2, Amplitude.isAsymptoticSum_leftSymbol hc,
    hop⟩

end TauCeti
