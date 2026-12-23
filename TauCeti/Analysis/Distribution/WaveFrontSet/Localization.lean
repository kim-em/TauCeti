/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.FourierSeries
public import TauCeti.Analysis.Distribution.WaveFrontSet.Basic
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.BanachSteinhaus
import TauCeti.Analysis.Distribution.ContDiffMapSupportedIn
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.FourierAtom
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Normed.Module.Cone
import scripts.DocRoles

set_option doc.verso true

/-!
# Localization of the wave front set

The definition of microlocal smoothness of a distribution $`T` at $`(x, \xi)` asks for _one_ cutoff
$`\varphi` with $`\varphi x \ne 0` whose localized Fourier transform
$`\eta \mapsto T(\varphi e_{\eta})` decays rapidly in an open cone around $`\xi`. This file shows
that the choice of cutoff does not matter near $`x`: multiplying $`\varphi` by a smooth function
keeps rapid decay, at the price of shrinking the cone (Hörmander I, Lemma 8.1.1). Consequently the
wave front set of a sum lies in the union of the wave front sets, multiplication by a smooth
function $`g` does not enlarge the wave front set and leaves it unchanged where $`g \ne 0` (for the
inclusion, $`g` need only be smooth on $`\Omega`), and the wave front set of the restriction of a
distribution to an open subset is the part of its wave front set lying over that subset. In
particular the wave front set over an open set depends only on the restriction to it.

The proof expands the multiplier in a Fourier series. If $`\psi = \varphi g` with $`g` smooth,
choose a compact set $`K` around the support of $`\varphi` and a full lattice $`L` none of whose
nonzero translates of $`K` meet $`K`. On $`K`, the function $`g` (times a cutoff) is the sum, in the
topology of smooth functions supported in $`K`, of its Fourier series along the dual lattice
$`L^\vee`, with rapidly decreasing coefficients $`a_m`
({name}`ContDiffMapSupportedIn.hasSum_fourier_smul_modulate`). Pairing with $`T` turns this into the
discrete convolution formula

$`T(\psi e_{\eta}) = \sum_{m \in L^\vee} a_m T(\varphi e_{\eta - m})`

({forward}`Distribution.exists_hasSum_localFourier_of_eq_mul`). The localized Fourier transform
grows at most polynomially ({forward}`Distribution.exists_norm_localFourier_le`). For $`\eta` in a
smaller cone $`\Gamma'`, the terms with $`\|m\| \le c \|\eta\|` evaluate the transform of
$`\varphi T` inside the original cone $`\Gamma`, where it decays rapidly, and the remaining terms
are controlled by the rapid decay of $`a_m`.

## Main results

* {forward}`Distribution.localFourier_eq_complexPairing_modulate`,
  {forward}`Distribution.localFourier_eq_complexPairing_mul_modulate`: the localized Fourier
  transform as the pairing with a modulated test function;
  {forward}`Distribution.hasSum_mul_localFourier_neg` pairs $`T` with a convergent series of
  modulated cutoffs termwise.
* {forward}`Distribution.exists_norm_localFourier_le`: the localized Fourier transform of a
  distribution grows at most polynomially, with a degree and a constant that are uniform over the
  cutoffs supported in a fixed compact set with bounded derivatives
  ({forward}`Distribution.exists_forall_norm_localFourier_le`), and also over a set of distributions
  bounded at every test function ({forward}`Distribution.exists_norm_localFourier_le_of_bddAbove`,
  {forward}`Distribution.exists_forall_norm_localFourier_le_of_bddAbove`, by the Banach–Steinhaus
  theorem); it is moreover Lipschitz with a polynomially growing constant
  ({forward}`Distribution.exists_norm_localFourier_sub_le`).
* {forward}`Distribution.exists_forall_hasSum_localFourier_of_eq_mul`,
  {forward}`Distribution.exists_hasSum_localFourier_of_eq_mul`: the localized Fourier transform with
  cutoff $`\varphi g` is a superposition of translates of the one with cutoff $`\varphi`, whose
  coefficients are the Fourier coefficients $`\kappa \mathcal{F}(\chi g)(m)` of $`g` cut off near
  the support of $`\varphi`, rapidly decreasing in $`m`, with the same lattice, constant $`\kappa`
  and cutoff $`\chi` for every $`g`; {forward}`Distribution.hasSum_localFourier_ofSupportedIn` is
  the same formula for a cutoff $`\varphi` supported in a compact set $`K` and a fixed cutoff
  $`\chi` equal to one on its support, with the explicit Fourier coefficients of $`\varphi`.
* {forward}`Distribution.hasSum_fourier_mul_localFourier`,
  {forward}`Distribution.hasSum_fourier_ofReal_mul_localFourier`: at the frequency $`0`, the pairing
  of $`T` with a test function $`\varphi` as the lattice series
  $`T(\varphi) = \sum_m \operatorname{covolume}(L)^{-1} \mathcal{F}\varphi(m) \operatorname{localFourier}(T, \chi, -m)`;
  {forward}`Distribution.hasSum_fourier_add_mul_localFourier` is the same series for
  $`\varphi e_{\eta}`,
  $`T(\varphi e_{\eta}) = \sum_m \operatorname{covolume}(L)^{-1} \mathcal{F}\varphi(m + \eta) \operatorname{localFourier}(T, \chi, -m)`,
  whose frequencies $`-m` do not depend on $`\eta`.
* {forward}`Distribution.exists_one_add_norm_pow_mul_norm_localFourier_le_of_eq_mul`: decay of each
  order of the localized Fourier transform on a set $`\Gamma` survives multiplication of the cutoff
  by a smooth function, on any set $`\Gamma'` whose conic neighbourhoods
  $`\operatorname{closedBall}(\eta, c \|\eta\|)` lie in $`\Gamma`.
* {forward}`Distribution.IsMicrolocallySmoothAt.exists_nhds_cone`: at a point of microlocal
  smoothness there are a neighbourhood $`U` of $`x` and an open cone $`\Gamma` around $`\xi` such
  that every cutoff supported in $`U` has localized Fourier transform rapidly decreasing on
  $`\Gamma`;
  {forward (full := Distribution.IsMicrolocallySmoothAt.exists_nhds_cone_forall_one_add_norm_pow_mul_norm_localFourier_le)}`IsMicrolocallySmoothAt.exists_nhds_cone_forall_one_add_norm_pow_mul_norm_localFourier_le`
  makes the decay uniform over the cutoffs supported in $`U` with bounded derivatives of some order,
  so that it applies to cutoffs depending on the frequency;
  {forward}`Distribution.exists_nhds_cone_forall_forall_one_add_norm_pow_mul_norm_localFourier_le`
  does so for finitely many distributions on one neighbourhood and one cone.
* {forward}`Distribution.exists_isOpen_cone_forall_decay_of_isCompact`: the same holds uniformly
  over a compact set $`K` of points of microlocal smoothness: there is an open $`W \supseteq K` such
  that it holds for every cutoff supported in $`W \cup (\operatorname{dsupport}(T))^c`, that is,
  whose support meets the support of $`T` only inside $`W`;
  {forward (full := Distribution.exists_isOpen_cone_forall_one_add_norm_pow_mul_norm_localFourier_le_of_isCompact)}`exists_isOpen_cone_forall_one_add_norm_pow_mul_norm_localFourier_le_of_isCompact`
  makes the decay uniform over the cutoffs supported in $`K` with bounded derivatives of some order,
  and {forward}`Distribution.exists_isOpen_cone_forall_decay_of_isClosed_cone` makes the cone
  contain all the nonzero directions of a closed cone at which $`T` is microlocally smooth over
  $`K`.
* {forward}`Distribution.exists_forall_one_add_norm_pow_mul_norm_localFourier_le_of_disjoint`: rapid
  decay of a localized Fourier transform on a closed cone of directions avoiding the wave front set
  over the support of the cutoff.
* {forward}`Distribution.IsMicrolocallySmoothAt.add`,
  {forward}`Distribution.IsMicrolocallySmoothAt.sum`,
  {forward}`Distribution.waveFrontSet_add_subset`, {forward}`Distribution.waveFrontSet_sub_subset`,
  {forward}`Distribution.waveFrontSet_sum_subset`: the wave front set of a sum lies in the union of
  the wave front sets.
* {forward}`Distribution.IsMicrolocallySmoothAt.re`: the real part of a distribution is microlocally
  smooth at $`(x, \xi)` if the distribution is microlocally smooth at $`(x, \xi)` and at
  $`(x, -\xi)`.
* {forward}`Distribution.IsMicrolocallySmoothAt.smulLeftCLM`,
  {forward}`Distribution.isMicrolocallySmoothAt_smulLeftCLM_iff`,
  {forward}`Distribution.waveFrontSet_smulLeftCLM_subset`,
  {forward}`Distribution.mem_waveFrontSet_smulLeftCLM_iff`: the wave front set of a smooth multiple
  $`g T` lies in that of $`T` over $`\operatorname{tsupport}(g)`, with equality at the points where
  $`g \ne 0`, and everywhere when $`g` vanishes nowhere over $`\operatorname{WF}(T)`
  ({forward}`Distribution.waveFrontSet_smulLeftCLM_of_forall_mem_ne_zero`), for instance nowhere on
  $`\Omega` ({forward}`Distribution.waveFrontSet_smulLeftCLM_of_ne_zero`).
* {forward}`Distribution.IsMicrolocallySmoothAt.smulLeftCLMOfContDiffOn`,
  {forward}`Distribution.waveFrontSet_smulLeftCLMOfContDiffOn_subset`: the same inclusion for a
  multiplier $`g` that is smooth on $`\Omega` only.
* {forward}`Distribution.isMicrolocallySmoothAt_restrictCLM_iff`,
  {forward}`Distribution.waveFrontSet_restrictCLM`: for an open subset $`\Omega' \le \Omega`,
  $`\operatorname{WF}(T|_{\Omega'}) = \operatorname{WF}(T) \cap (\Omega' \times E)`.
* {forward}`Distribution.waveFrontSet_inter_eq_of_restrictCLM_eq`: distributions with the same
  restriction to an open set have the same wave front set over it;
  {forward}`Distribution.mem_waveFrontSet_iff_of_isVanishingOn_sub` is the same statement over one
  point, for distributions whose difference vanishes on an open neighbourhood of it.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Lemma 8.1.1 and §8.1.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, Lecture I, §7.
-/

public section

noncomputable section

open Complex Filter Function Metric Set TopologicalSpace TestFunction
open scoped Distributions Topology FourierTransform RealInnerProductSpace ContDiff SchwartzMap

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

omit [FiniteDimensional ℝ E] in
/-- The localized Fourier transform of {lean}`T` with cutoff {lean}`φ` at {lean}`η` pairs {lean}`T`
with the modulation by $`-\eta` of any test function {lean}`f` supported in a compact set
$`K \subseteq \Omega` that agrees with {lean}`φ`. -/
theorem localFourier_eq_complexPairing_modulate (T : 𝓓'(Ω, ℂ)) {φ : 𝓓(Ω, ℂ)} {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) {f : 𝓓_{K}(E, ℂ)} (hf : ∀ x, f x = φ x) (η : E) :
    T.localFourier φ η = T.complexPairing (ofSupportedIn hKΩ (f.modulate (-η))) := by
  refine localFourier_eq T φ fun x ↦ ?_
  simp only [coe_ofSupportedIn, ContDiffMapSupportedIn.modulate_apply, smul_eq_mul, hf]
  rw [mul_comm, Real.fourierChar_apply, inner_neg_right]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℝ E] in
/-- *The pairing with a series of modulated cutoffs.* If the series
$`\sum_m c(m) \cdot \chi e_{w(m)}` of modulations of the cutoff {lean}`χ` converges in
$`\mathcal{D}_{\operatorname{tsupport}(\chi)}`, then the pairing of {lean}`T` with it is the series
{lean}`∑' m, c m * T.localFourier χ (-w m)`. -/
theorem hasSum_mul_localFourier_neg (T : 𝓓'(Ω, ℂ)) (χ : 𝓓(Ω, ℂ)) {ι : Type*} {c : ι → ℂ}
    {w : ι → E} (hc : Summable fun m ↦ c m • χ.toSupportedInTSupport.modulate (w m)) :
    HasSum (fun m ↦ c m * T.localFourier χ (-w m)) (T.complexPairing
      (ofSupportedIn χ.tsupport_subset (∑' m, c m • χ.toSupportedInTSupport.modulate (w m)))) := by
  have hfun : (fun m ↦ c m * T.localFourier χ (-w m)) =
      (T.complexPairing.comp (ofSupportedInCLM ℂ χ.tsupport_subset)) ∘
        fun m ↦ c m • χ.toSupportedInTSupport.modulate (w m) := by
    ext m
    rw [Function.comp_apply, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      coe_ofSupportedInCLM, localFourier_eq_complexPairing_modulate T χ.tsupport_subset
        (f := χ.toSupportedInTSupport) (congrFun (coe_toSupportedInTSupport χ)), neg_neg]
  rw [hfun]
  exact (T.complexPairing.comp (ofSupportedInCLM ℂ χ.tsupport_subset)).hasSum hc.hasSum

omit [FiniteDimensional ℝ E] in
/-- If the cutoff {lean}`ψ` is $`\varphi f` with {lean}`f` a test function supported in a compact
set $`K \subseteq \Omega`, the localized Fourier transform of {lean}`T` with cutoff {lean}`ψ` at
{lean}`η` pairs {lean}`T` with {lean}`φ` times the modulation of {lean}`f` by $`-\eta`. -/
theorem localFourier_eq_complexPairing_mul_modulate (T : 𝓓'(Ω, ℂ)) {φ ψ : 𝓓(Ω, ℂ)}
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω) {f : 𝓓_{K}(E, ℂ)} (hψ : ∀ x, ψ x = φ x * f x)
    (η : E) :
    T.localFourier ψ η = T.complexPairing (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
      φ.contDiff (ofSupportedIn hKΩ (f.modulate (-η)))) := by
  have hψK : support ψ ⊆ K := fun x hx ↦
    f.support_subset (right_ne_zero_of_mul (a := φ x) (by rwa [← hψ]))
  let ψK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset ψ.contDiff hψK
  rw [localFourier_eq_complexPairing_modulate T hKΩ (f := ψK)
    (fun _ ↦ by simp [ψK, ContDiffMapSupportedIn.coe_of_support_subset]) η]
  congr 1
  ext x
  simp [ψK, ContDiffMapSupportedIn.coe_of_support_subset, TestFunction.bilinLeftCLM_apply, hψ]
  ring

omit [FiniteDimensional ℝ E] in
/-- *Polynomial growth of the localized Fourier transform, uniformly in the cutoff and over a
pointwise bounded set of distributions.* Let {lean}`B` be a set of complex distributions whose
values at every real test function are bounded, and $`K \subseteq \Omega` compact. There are a
degree $`k` and a constant $`C` such that for every $`T \in B` and every complex test function
$`\varphi` supported in {lean}`K` whose derivatives of order at most $`k` are bounded by $`M`, the
localized Fourier transform $`\eta \mapsto T(\varphi e_{\eta})` is bounded by
$`C M (1 + \|\eta\|)^k`. -/
theorem exists_forall_norm_localFourier_le_of_bddAbove {B : Set 𝓓'(Ω, ℂ)}
    (hB : ∀ φ : 𝓓(Ω, ℝ), BddAbove ((fun T : 𝓓'(Ω, ℂ) ↦ ‖T φ‖) '' B)) {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ T ∈ B, ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ K → ∀ M : ℝ,
      (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M) →
        ∀ η, ‖T.localFourier φ η‖ ≤ C * M * (1 + ‖η‖) ^ k := by
  -- One continuous seminorm dominates all the members of `B` (Banach–Steinhaus).
  obtain ⟨q, hq, hqB⟩ := exists_continuous_seminorm_forall_norm_complexPairing_le_of_bddAbove hB hKΩ
  -- The modulations of a cutoff grow polynomially in every continuous seminorm.
  obtain ⟨k, C, hk⟩ := ContDiffMapSupportedIn.exists_seminorm_modulate_le q hq
  refine ⟨k, max C 0, le_max_right _ _, fun T hT φ hφ M hM η ↦ ?_⟩
  let φK : 𝓓_{K}(E, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset φ.contDiff ((subset_tsupport _).trans hφ)
  have h : T.localFourier φ η = T.complexPairing (ofSupportedIn hKΩ (φK.modulate (-η))) :=
    localFourier_eq_complexPairing_modulate T hKΩ
      (fun _ ↦ by simp [φK, ContDiffMapSupportedIn.coe_of_support_subset]) η
  have hS : ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k φK ≤ M :=
    ContDiffMapSupportedIn.supSeminorm_le_of_forall_norm_iteratedFDeriv_le
      ((norm_nonneg _).trans (hM 0 (Nat.zero_le _) η)) hM
  calc ‖T.localFourier φ η‖ ≤ C * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k φK *
        (1 + ‖-η‖) ^ k := by rw [h]; exact (hqB T hT _).trans (hk φK (-η))
    _ ≤ max C 0 * M * (1 + ‖η‖) ^ k := by
        rw [norm_neg]
        gcongr
        exact le_max_left _ _

omit [FiniteDimensional ℝ E] in
/-- *Polynomial growth of the localized Fourier transform, uniformly in the cutoff.* For a complex
distribution {lean}`T` and a compact set $`K \subseteq \Omega` there are a degree $`k` and a
constant $`C` such that for every complex test function $`\varphi` supported in {lean}`K` whose
derivatives of order at most $`k` are bounded by $`B`, the localized Fourier transform
$`\eta \mapsto T(\varphi e_{\eta})` is bounded by $`C B (1 + \|\eta\|)^k`. -/
theorem exists_forall_norm_localFourier_le (T : 𝓓'(Ω, ℂ)) {K : Compacts E}
    (hKΩ : (K : Set E) ⊆ Ω) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ K → ∀ B : ℝ,
      (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ B) →
        ∀ η, ‖T.localFourier φ η‖ ≤ C * B * (1 + ‖η‖) ^ k := by
  obtain ⟨k, C, hC, h⟩ := exists_forall_norm_localFourier_le_of_bddAbove (B := {T})
    (fun φ ↦ by simp) hKΩ
  exact ⟨k, C, hC, h T rfl⟩

omit [FiniteDimensional ℝ E] in
/-- *Polynomial growth of the localized Fourier transform, uniformly over a pointwise bounded set of
distributions.* Let {lean}`B` be a set of complex distributions whose values at every real test
function are bounded. For a complex test function {lean}`φ`, the localized Fourier transforms
$`\eta \mapsto T(\varphi e_{\eta})`, $`T \in B`, are bounded by $`C (1 + \|\eta\|)^k` for some $`C`
and $`k` independent of $`T`. -/
theorem exists_norm_localFourier_le_of_bddAbove {B : Set 𝓓'(Ω, ℂ)}
    (hB : ∀ φ : 𝓓(Ω, ℝ), BddAbove ((fun T : 𝓓'(Ω, ℂ) ↦ ‖T φ‖) '' B)) (φ : 𝓓(Ω, ℂ)) :
    ∃ (C : ℝ) (k : ℕ), ∀ T ∈ B, ∀ η, ‖T.localFourier φ η‖ ≤ C * (1 + ‖η‖) ^ k := by
  let K : Compacts E := ⟨tsupport φ, φ.hasCompactSupport⟩
  obtain ⟨k, C, -, hk⟩ := exists_forall_norm_localFourier_le_of_bddAbove hB (K := K)
    φ.tsupport_subset
  let φK : 𝓓_{K}(E, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset φ.contDiff (subset_tsupport _)
  refine ⟨C * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K k φK, k,
    fun T hT ↦ hk T hT φ subset_rfl _ fun i hi x ↦ ?_⟩
  have h := ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ (i := i) (f := φK)
    (x := x)
  simp only [φK] at h
  exact h.trans (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K)
    (Finset.mem_Iic.2 hi) φK)

omit [FiniteDimensional ℝ E] in
/-- *Polynomial growth of the localized Fourier transform.* For a complex distribution {lean}`T` and
a complex test function {lean}`φ`, the localized Fourier transform
$`\eta \mapsto T(\varphi e_{\eta})` is bounded by $`C (1 + \|\eta\|)^k` for some $`C` and $`k`. -/
theorem exists_norm_localFourier_le (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    ∃ (C : ℝ) (k : ℕ), ∀ η, ‖T.localFourier φ η‖ ≤ C * (1 + ‖η‖) ^ k := by
  obtain ⟨C, k, h⟩ := exists_norm_localFourier_le_of_bddAbove (B := {T}) (fun φ ↦ by simp) φ
  exact ⟨C, k, h T rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Leibniz's rule for the derivatives of $`(1 - e_{\theta}) f`, where
$`e_{\theta} = \operatorname{fourierAtom}(\theta)`: if the derivatives of {lean}`f` of order at most
{lean}`i` at {lean}`x` are bounded by {lean}`S`, and $`\|\theta\| \le 1`, the derivative of order
{lean}`i` of $`(1 - e_{\theta}) f` at {lean}`x` is at most
$`2\pi (1 + 2\pi)^i (1 + \|x\|) S \|\theta\|`. -/
private theorem norm_iteratedFDeriv_one_sub_fourierAtom_mul_le {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) {θ : E} (hθ : ‖θ‖ ≤ 1) (x : E) {i : ℕ} {S : ℝ}
    (hS : ∀ m ≤ i, ‖iteratedFDeriv ℝ m f x‖ ≤ S) :
    ‖iteratedFDeriv ℝ i (fun y ↦ (1 - TauCeti.fourierAtom θ y) * f y) x‖ ≤
      2 * Real.pi * (1 + 2 * Real.pi) ^ i * (1 + ‖x‖) * S * ‖θ‖ := by
  refine (norm_iteratedFDeriv_mul_le (contDiff_const.sub (TauCeti.contDiff_fourierAtom θ)) hf x
    (by exact_mod_cast le_top)).trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (fun y ↦ 1 - TauCeti.fourierAtom θ y) x‖ *
          ‖iteratedFDeriv ℝ (i - j) f x‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ((2 * Real.pi) ^ (j + 1) * (1 + ‖x‖) * ‖θ‖) * S := by
        gcongr with j _
        · exact TauCeti.norm_iteratedFDeriv_one_sub_fourierAtom_le hθ x j
        · exact hS _ (Nat.sub_le i j)
    _ = 2 * Real.pi * (1 + ‖x‖) * S * ‖θ‖ * ∑ j ∈ Finset.range (i + 1),
          (2 * Real.pi) ^ j * 1 ^ (i - j) * (i.choose j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = _ := by
        rw [← add_pow, add_comm (2 * Real.pi)]
        ring

omit [FiniteDimensional ℝ E] in
/-- *The localized Fourier transform is Lipschitz with polynomially growing constant.* For a complex
distribution {lean}`T` and a complex test function {lean}`φ` there are $`A` and $`k` with
$`\|T (\varphi e_{\eta}) - T (\varphi e_{\zeta})\| \le A (1 + \|\eta\|)^k \|\eta - \zeta\|` whenever
$`\|\eta - \zeta\| \le 1`. Indeed
$`\varphi e_{\eta} - \varphi e_{\zeta} = (1 - e_{\zeta - \eta}) \varphi e_{\eta}`, and the
derivatives of the cutoff $`(1 - e_{\zeta - \eta}) \varphi` are $`O(\|\eta - \zeta\|)`. -/
theorem exists_norm_localFourier_sub_le (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    ∃ (A : ℝ) (k : ℕ), ∀ η ζ : E, ‖η - ζ‖ ≤ 1 →
      ‖T.localFourier φ η - T.localFourier φ ζ‖ ≤ A * (1 + ‖η‖) ^ k * ‖η - ζ‖ := by
  let K : Compacts E := ⟨tsupport φ, φ.hasCompactSupport⟩
  obtain ⟨k, C, -, hC⟩ := exists_forall_norm_localFourier_le T (K := K) φ.tsupport_subset
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
  -- A bound `S` for the derivatives of `φ` of order at most `k`.
  obtain ⟨S, hS0, hS⟩ := φ.hasCompactSupport.exists_bound_iteratedFDeriv φ.contDiff k
  set B := 2 * Real.pi * (1 + 2 * Real.pi) ^ k * (1 + |R|) * S
  refine ⟨C * B, k, fun η ζ hηζ ↦ ?_⟩
  set θ := ζ - η
  have hθ : ‖θ‖ = ‖η - ζ‖ := norm_sub_rev _ _
  -- The difference of the localized transforms is the one with cutoff `ψ = (1 - e_θ) φ`.
  let ψ : 𝓓(Ω, ℂ) := bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
    ((contDiff_const (c := (1 : ℂ))).sub (TauCeti.contDiff_fourierAtom θ)) φ
  have hψ : (ψ : E → ℂ) = fun x ↦ (1 - TauCeti.fourierAtom θ x) * φ x := by
    ext x
    simp [ψ, bilinLeftCLM_apply, mul_comm]
  have hdiff : T.localFourier φ η - T.localFourier φ ζ = T.localFourier ψ η := by
    rw [localFourier_def, localFourier_def, localFourier_def, ← map_sub]
    congr 1
    ext x
    have hζ : ζ = η + θ := by simp [θ]
    simp only [FunLike.coe_sub, Pi.sub_apply, bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
      ψ, hζ, TauCeti.fourierAtom_add_left]
    ring
  have hsupp : tsupport ψ ⊆ K := by
    rw [hψ]
    exact tsupport_mul_subset_right
  -- The derivatives of `ψ` of order at most `k` are at most `B ‖θ‖`.
  have hψder : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ B * ‖θ‖ := by
    intro i hi x
    by_cases hx : x ∈ tsupport φ
    · rw [hψ]
      refine (norm_iteratedFDeriv_one_sub_fourierAtom_mul_le φ.contDiff (hθ ▸ hηζ) x
        fun m hm ↦ hS m (hm.trans hi) x).trans ?_
      have hpow : (1 + 2 * Real.pi) ^ i ≤ (1 + 2 * Real.pi) ^ k :=
        pow_le_pow_right₀ (by linarith [Real.pi_pos]) hi
      have hxR : 1 + ‖x‖ ≤ 1 + |R| := by linarith [hR x hx, le_abs_self R]
      simp only [B]
      gcongr
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp (tsupport_iteratedFDeriv_subset i h)),
        norm_zero]
      positivity
  rw [hdiff]
  calc ‖T.localFourier ψ η‖ ≤ C * (B * ‖θ‖) * (1 + ‖η‖) ^ k := hC ψ hsupp _ hψder η
    _ = _ := by rw [hθ]; ring

/-- *The localized Fourier transform of a smooth multiple, with explicit coefficients.* For a cutoff
{lean}`φ` and a neighbourhood {lean}`U` of {lean}`tsupport φ`, there are a discrete subgroup $`L` of
{lean}`E`, a constant $`\kappa` and a smooth compactly supported $`\chi` with
$`\operatorname{tsupport}(\chi) \subseteq U \cap \Omega` such that for every $`g` smooth on
{lean}`Ω` and every cutoff $`\psi = \varphi g`,
$`T(\psi e_{\eta}) = \sum_{m \in L} \kappa \mathcal{F}(\chi g)(m) T(\varphi e_{\eta - m})` for every
frequency $`\eta`. This is the discrete form of the convolution formula
$`(\varphi g T)^{\wedge} = \hat{g} * (\varphi T)^{\wedge}`: the coefficients are those of a Fourier
series of $`\chi g` on a compact set around the support of {lean}`φ`, and the same $`L`, $`\kappa`
and $`\chi` serve for every $`g`.
-/
theorem exists_forall_hasSum_localFourier_of_eq_mul [MeasurableSpace E] [BorelSpace E]
    (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {U : Set E} (hU : U ∈ 𝓝ˢ (tsupport φ)) :
    ∃ (L : Submodule ℤ E) (κ : ℂ) (χ : E → ℝ), DiscreteTopology L ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ U ∩ Ω ∧
      ∀ ⦃g : E → ℂ⦄, ContDiffOn ℝ ∞ g Ω → ∀ ⦃ψ : 𝓓(Ω, ℂ)⦄, (∀ x, ψ x = φ x * g x) → ∀ η,
        HasSum (fun m : L ↦ κ * 𝓕 (fun x ↦ (χ x : ℂ) * g x) m * T.localFourier φ (η - m))
          (T.localFourier ψ η) := by
  -- Enclose the inner test’s support in `K` and choose a lattice with disjoint translates of `K`.
  obtain ⟨χ₁, -, hχ₁1, hχ₁U⟩ := φ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) hU
  obtain ⟨K₂, hK₂, hχ₁K₂, hKΩ⟩ :=
    exists_compact_between χ₁.hasCompactSupport Ω.isOpen χ₁.tsupport_subset
  let K : Compacts E := ⟨K₂, hK₂⟩
  obtain ⟨χ, hχ⟩ := ContDiffMapSupportedIn.exists_eqOn_one_of_subset_interior
    (K := ⟨tsupport χ₁, χ₁.hasCompactSupport⟩) (K' := K) (n := ⊤) (F := ℂ) hχ₁K₂
  have hχ₁φ {x : E} (hx : φ x ≠ 0) : χ₁ x = 1 := hχ₁1.self_of_nhdsSet x (subset_tsupport _ hx)
  obtain ⟨L, _, _, hL⟩ := ZLattice.exists_forall_add_mem_eq_zero_of_isBounded hK₂.isBounded
  refine ⟨ZLattice.dual L, (ZLattice.covolume L : ℂ)⁻¹, χ₁, inferInstance, χ₁.contDiff,
    χ₁.hasCompactSupport, subset_inter (subset_of_mem_nhdsSet hχ₁U) χ₁.tsupport_subset,
    fun g hg ψ hψ η ↦ ?_⟩
  -- The function `χ₁ g`, expanded in the modulations of the cutoff `χ`.
  have hχ₁g : ContDiff ℝ ∞ fun x ↦ (χ₁ x : ℂ) * g x := by
    simpa [Complex.real_smul] using hg.contDiff_smul_of_tsupport_subset Ω.isOpen
      χ₁.contDiff.contDiffOn χ₁.tsupport_subset
  have hfχ : support (fun x ↦ (χ₁ x : ℂ) * g x) ⊆ tsupport χ₁ :=
    fun _ hx ↦ subset_tsupport _ (by simpa using left_ne_zero_of_mul hx)
  let f : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset hχ₁g
    (hfχ.trans (hχ₁K₂.trans interior_subset))
  have hf : ⇑f = fun x ↦ (χ₁ x : ℂ) * g x :=
    funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _
  have hexp := ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L f χ
    (fun x hx ℓ h ↦ Subtype.ext (hL x hx ℓ ℓ.property h)) (hχ.mono (by rw [hf]; exact hfχ))
  -- Pair the expansion with `T`, after modulating by `-η` and multiplying by `φ`.
  let Λ : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.complexPairing ∘L
    (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.contDiff ∘L
      ofSupportedInCLM ℂ (K := K) hKΩ ∘L ContDiffMapSupportedIn.modulateCLM (-η))
  have hΛ (h : 𝓓_{K}(E, ℂ)) : Λ h = T.complexPairing
      (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) φ.contDiff
        (ofSupportedIn hKΩ (h.modulate (-η)))) := by
    simp only [Λ, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM,
      ContDiffMapSupportedIn.modulateCLM_apply]
  have h1 : Λ f = T.localFourier ψ η := by
    rw [hΛ, localFourier_eq_complexPairing_mul_modulate T hKΩ (φ := φ) (f := f) fun x ↦ ?_]
    by_cases hx : φ x = 0
    · simp [hψ, hx]
    · simp [hf, hψ, hχ₁φ hx]
  have h2 (m : ZLattice.dual L) (a : ℂ) :
      Λ (a • χ.modulate m) = a * T.localFourier φ (η - m) := by
    rw [map_smul, smul_eq_mul, hΛ, ContDiffMapSupportedIn.modulate_modulate,
      localFourier_eq_complexPairing_mul_modulate T hKΩ (φ := φ) (f := χ) fun x ↦ ?_, neg_sub,
      sub_eq_add_neg]
    by_cases hx : φ x = 0
    · simp [hx]
    · have hxχ : χ x = 1 := hχ (subset_tsupport χ₁ (by simp [hχ₁φ hx]))
      simp [hxχ]
  rw [← h1, ← hf]
  exact (hexp.map Λ Λ.continuous).congr_fun fun m ↦ (h2 m _).symm

/-- *The localized Fourier transform of a smooth multiple.* If the cutoff {lean}`ψ` is $`\varphi g`
with {lean}`g` smooth on {lean}`Ω`, then there are a subgroup $`L` of {lean}`E` and rapidly
decreasing coefficients $`a : L \to \mathbb{C}` such that
$`T(\psi e_{\eta}) = \sum_{m \in L} a(m) T(\varphi e_{\eta - m})` for every frequency $`\eta`. This
is the discrete form of the convolution formula
$`(\varphi g T)^{\wedge} = \hat{g} * (\varphi T)^{\wedge}`: the coefficients are those of a Fourier
series of {lean}`g` on a compact set around the support of {lean}`φ`
({name}`Distribution.exists_forall_hasSum_localFourier_of_eq_mul`). -/
theorem exists_hasSum_localFourier_of_eq_mul (T : 𝓓'(Ω, ℂ)) {φ ψ : 𝓓(Ω, ℂ)} {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hψ : ∀ x, ψ x = φ x * g x) :
    ∃ (L : Submodule ℤ E) (a : L → ℂ),
      (∀ j : ℕ, Summable fun m : L ↦ (1 + ‖(m : E)‖) ^ j * ‖a m‖) ∧
        ∀ η, HasSum (fun m : L ↦ a m * T.localFourier φ (η - m)) (T.localFourier ψ η) := by
  borelize E
  obtain ⟨L, κ, χ, hL, hχ, hχc, hχΩ, hsum⟩ :=
    exists_forall_hasSum_localFourier_of_eq_mul T φ univ_mem
  refine ⟨L, fun m ↦ κ * 𝓕 (fun x ↦ (χ x : ℂ) * g x) m, fun j ↦ ?_, hsum hg hψ⟩
  -- `χ g` is a test function on `tsupport χ`, whose Fourier transform decays rapidly along `L`.
  have hχg : ContDiff ℝ ∞ fun x ↦ (χ x : ℂ) * g x := by
    simpa [Complex.real_smul] using hg.contDiff_smul_of_tsupport_subset Ω.isOpen
      hχ.contDiffOn (hχΩ.trans inter_subset_right)
  have hsupp : support (fun x ↦ (χ x : ℂ) * g x) ⊆ (⟨tsupport χ, hχc⟩ : Compacts E) :=
    fun x hx ↦ subset_tsupport _ (by simpa using left_ne_zero_of_mul hx)
  have h := ContDiffMapSupportedIn.summable_one_add_norm_pow_mul_norm_fourier L
    (ContDiffMapSupportedIn.of_support_subset hχg hsupp) j
  rw [show ⇑(ContDiffMapSupportedIn.of_support_subset hχg hsupp) = fun x ↦ (χ x : ℂ) * g x from
    funext <| ContDiffMapSupportedIn.coe_of_support_subset _ _] at h
  refine (h.mul_left ‖κ‖).congr fun m ↦ ?_
  rw [norm_mul]
  ring

/-- *Localization of decay* (Hörmander I, Lemma 8.1.1). Suppose $`(1 + \|\eta\|)^N` times the
localized Fourier transform of {lean}`T` with cutoff {lean}`φ` is bounded on a set {lean}`Γ`, and
{lean}`Γ'` is a set such that for some $`c > 0` the closed ball of radius $`c \|\eta\|` about every
$`\eta \in \Gamma'` lies in {lean}`Γ`. Then for every cutoff $`\psi = \varphi g` with {lean}`g`
smooth on {lean}`Ω`, $`(1 + \|\eta\|)^N` times the localized Fourier transform of {lean}`T` with
cutoff {lean}`ψ` is bounded on {lean}`Γ'`. Each point $`\xi` of an open cone {lean}`Γ` lies in an
open cone {lean}`Γ'` of this kind ({name}`IsOpen.exists_cone_closedBall_subset`). -/
theorem exists_one_add_norm_pow_mul_norm_localFourier_le_of_eq_mul {T : 𝓓'(Ω, ℂ)}
    {φ ψ : 𝓓(Ω, ℂ)} {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω) (hψ : ∀ x, ψ x = φ x * g x)
    {Γ Γ' : Set E} {c : ℝ} (hc : 0 < c) (hΓ' : ∀ η ∈ Γ', closedBall η (c * ‖η‖) ⊆ Γ)
    {N : ℕ} (hdecay : ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C) :
    ∃ C, ∀ η ∈ Γ', (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ ≤ C := by
  obtain ⟨L, a, ha, hsum⟩ := exists_hasSum_localFourier_of_eq_mul T hg hψ
  obtain ⟨C₀, k, hF⟩ := exists_norm_localFourier_le T φ
  obtain ⟨D, -, hD⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_le_of_hasSum (𝕜 := ℂ)
    (fun m : L ↦ (m : E)) hF hc hΓ' hdecay
  exact ⟨_, fun η hη ↦ hD a (ha _) η hη _ (hsum η)⟩

/-- *Independence of the cutoff.* If {lean}`T` is microlocally smooth at $`(x, \xi)`, then there are
a neighbourhood $`U` of {lean}`x` and an open cone $`\Gamma` containing {lean}`ξ` such that for
_every_ test function $`\psi` supported in $`U`, the localized Fourier transform of {lean}`T` with
cutoff $`\psi` decays rapidly on $`\Gamma`. -/
theorem IsMicrolocallySmoothAt.exists_nhds_cone {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySmoothAt x ξ) :
    ∃ U ∈ 𝓝 x, ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U →
        ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ ≤ C := by
  obtain ⟨φ, hφx, Γ, hΓ, hξ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 h
  obtain ⟨Γ', hΓ'o, hξ', hcone', c, hc, hΓ'⟩ := hΓ.exists_cone_closedBall_subset hcone hξ
  -- Near `x` every cutoff is a smooth multiple of `φ`.
  refine ⟨Function.support φ, φ.continuous.isOpen_support.mem_nhds hφx, Γ', hΓ'o, hξ', hcone',
    fun ψ hψ N ↦ ?_⟩
  obtain ⟨g, hψg⟩ :=
    exists_eq_mul_of_tsupport_subset_support (fun _ _ ↦ φ.contDiff.contDiffAt) hψ
  exact exists_one_add_norm_pow_mul_norm_localFourier_le_of_eq_mul g.contDiff.contDiffOn hψg hc hΓ'
    (hdecay N)

/-- *The localized Fourier transform as a discrete convolution.* Let {lean}`L` be a full lattice and
$`K \subseteq \Omega` a compact set meeting none of its translates by nonzero vectors of {lean}`L`,
and let {lean}`χ` be a smooth function supported in {lean}`K` equal to one on the support of
{lean}`φ`. Then the localized Fourier transform of {lean}`T` with cutoff {lean}`φ` is the
superposition of translates of the one with cutoff {lean}`χ`,

$`T(\varphi e_{\eta}) = \sum_{m \in L^\vee} (\operatorname{covolume}(L)^{-1} \mathcal{F}\varphi(m)) T(\chi e_{\eta - m})`,

obtained by pairing {lean}`T` with the Fourier expansion
{name}`ContDiffMapSupportedIn.hasSum_fourier_smul_modulate` of {lean}`φ` in the modulations of
{lean}`χ`. -/
theorem hasSum_localFourier_ofSupportedIn [MeasurableSpace E] [BorelSpace E] (T : 𝓓'(Ω, ℂ))
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω) (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L]
    (hL : ∀ x ∈ K, ∀ ℓ : L, x + ℓ ∈ K → ℓ = 0) {φ χ : 𝓓_{K}(E, ℂ)}
    (hχ : EqOn χ 1 (support φ)) (η : E) :
    HasSum (fun m : ZLattice.dual L ↦ ((ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (φ : E → ℂ) m) •
      T.localFourier (ofSupportedIn hKΩ χ) (η - m)) (T.localFourier (ofSupportedIn hKΩ φ) η) := by
  let Λ : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.complexPairing ∘L ofSupportedInCLM ℂ hKΩ ∘L
    ContDiffMapSupportedIn.modulateCLM (-η)
  have h1 : Λ φ = T.localFourier (ofSupportedIn hKΩ φ) η := by
    simp only [Λ, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM,
      ContDiffMapSupportedIn.modulateCLM_apply]
    exact (localFourier_eq_complexPairing_modulate T hKΩ (fun _ ↦ rfl) η).symm
  have h2 (m : ZLattice.dual L) (a : ℂ) :
      Λ (a • χ.modulate m) = a • T.localFourier (ofSupportedIn hKΩ χ) (η - m) := by
    simp only [Λ, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM, map_smul,
      ContDiffMapSupportedIn.modulateCLM_apply, ContDiffMapSupportedIn.modulate_modulate]
    rw [localFourier_eq_complexPairing_modulate T hKΩ (f := χ) (fun _ ↦ rfl), neg_sub,
      sub_eq_add_neg]
  have hsum := (ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L φ χ hL hχ).map Λ
    Λ.continuous
  rw [h1] at hsum
  simpa only [Function.comp_def, h2] using hsum

/-- *The pairing with a test function as a lattice Fourier series.* Let {lean}`L` be a full lattice
none of whose nonzero vectors translates {lean}`tsupport χ` into a set meeting it. If $`\chi = 1` on
the support of a test function {lean}`φ`, then

$`T(\varphi) = \sum_{m \in L^\vee} \operatorname{covolume}(L)^{-1} \mathcal{F}\varphi(m) \operatorname{localFourier}(T, \chi, -m)`.

This is the frequency $`\eta = 0` of {name}`Distribution.hasSum_localFourier_ofSupportedIn`. -/
theorem hasSum_fourier_mul_localFourier [MeasurableSpace E] [BorelSpace E] (T : 𝓓'(Ω, ℂ))
    (χ : 𝓓(Ω, ℂ)) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ∀ x ∈ tsupport χ, ∀ ℓ ∈ L, x + ℓ ∈ tsupport χ → ℓ = 0) {φ : 𝓓(Ω, ℂ)}
    (hφ : EqOn (χ : E → ℂ) 1 (support φ)) :
    HasSum (fun m : ZLattice.dual L ↦ (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (φ : E → ℂ) m *
      T.localFourier χ (-m)) (T.complexPairing φ) := by
  let K : Compacts E := ⟨tsupport χ, χ.hasCompactSupport⟩
  have hKΩ : (K : Set E) ⊆ Ω := χ.tsupport_subset
  have hφK : support (φ : E → ℂ) ⊆ K := fun y hy ↦ subset_tsupport _ (by simp [hφ hy])
  let χK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset χ.contDiff (subset_tsupport _)
  let φK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset φ.contDiff hφK
  have hχK : ofSupportedIn hKΩ χK = χ := by
    ext y
    simp [χK, ContDiffMapSupportedIn.coe_of_support_subset]
  have hφK' : ofSupportedIn hKΩ φK = φ := by
    ext y
    simp [φK, ContDiffMapSupportedIn.coe_of_support_subset]
  have hφK'' : (φK : E → ℂ) = φ := funext (ContDiffMapSupportedIn.coe_of_support_subset _ _)
  have h := hasSum_localFourier_ofSupportedIn T hKΩ L
    (fun x hx ℓ h ↦ Subtype.ext (hL x hx ℓ ℓ.property h)) (φ := φK) (χ := χK) (fun y hy ↦ by
      rw [hφK''] at hy
      simpa [χK, ContDiffMapSupportedIn.coe_of_support_subset] using hφ hy) 0
  rw [hχK, hφK', localFourier_at_zero, hφK''] at h
  simpa only [zero_sub, smul_eq_mul] using h

/-- *The localized Fourier transform as a lattice series.* Let {lean}`L` be a full lattice none of
whose nonzero vectors translates {lean}`tsupport χ` into a set meeting it. If $`\chi = 1` on the
support of a test function {lean}`φ`, then

$`T(\varphi e_{\eta}) = \sum_{m \in L^\vee} \operatorname{covolume}(L)^{-1} \mathcal{F}\varphi(m + \eta) \operatorname{localFourier}(T, \chi, -m)`.

Unlike {name}`Distribution.hasSum_localFourier_ofSupportedIn`, the frequencies $`-m` at which the
localized Fourier transform of {lean}`T` is evaluated do not depend on {lean}`η`. -/
theorem hasSum_fourier_add_mul_localFourier [MeasurableSpace E] [BorelSpace E] (T : 𝓓'(Ω, ℂ))
    (χ : 𝓓(Ω, ℂ)) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ∀ x ∈ tsupport χ, ∀ ℓ ∈ L, x + ℓ ∈ tsupport χ → ℓ = 0) {φ : 𝓓(Ω, ℂ)}
    (hφ : EqOn (χ : E → ℂ) 1 (support φ)) (η : E) :
    HasSum (fun m : ZLattice.dual L ↦ (ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (φ : E → ℂ) (m + η) *
      T.localFourier χ (-m)) (T.localFourier φ η) := by
  have h := hasSum_fourier_mul_localFourier T χ L hL
    (φ := bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ)
    fun y hy ↦ hφ (by simpa [bilinLeftCLM_apply] using hy)
  rw [← localFourier_def] at h
  simpa only [TestFunction.fourier_bilinLeftCLM_fourierAtom] using h

/-- {name}`Distribution.hasSum_fourier_mul_localFourier` for a real test function {lean}`φ`:
$`T(\varphi) = \sum_{m \in L^\vee} \operatorname{covolume}(L)^{-1} \mathcal{F}\varphi(m) \operatorname{localFourier}(T, \chi, -m)`.
-/
theorem hasSum_fourier_ofReal_mul_localFourier [MeasurableSpace E] [BorelSpace E]
    (T : 𝓓'(Ω, ℂ)) (χ : 𝓓(Ω, ℂ)) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ∀ x ∈ tsupport χ, ∀ ℓ ∈ L, x + ℓ ∈ tsupport χ → ℓ = 0) {φ : 𝓓(Ω, ℝ)}
    (hφ : EqOn (χ : E → ℂ) 1 (support φ)) :
    HasSum (fun m : ZLattice.dual L ↦ (ZLattice.covolume L : ℂ)⁻¹ *
      𝓕 (fun y ↦ (φ y : ℂ)) m * T.localFourier χ (-m)) (T φ) := by
  have h := hasSum_fourier_mul_localFourier T χ L hL (φ := postcompCLM (𝕜 := ℝ) ofRealCLM φ)
    fun y hy ↦ hφ (by simpa using hy)
  simpa only [complexPairing_postcompCLM_ofRealCLM, postcompCLM_apply, Function.comp_def,
    ofRealCLM_apply] using h

/-- *Uniform independence of the cutoff.* If {lean}`T` is microlocally smooth at $`(x, \xi)`, then
there are a neighbourhood $`U` of {lean}`x` and an open cone $`\Gamma` containing {lean}`ξ` on which
the decay of every order $`N` holds uniformly over the cutoffs supported in $`U` with bounded
derivatives: for some $`r` and $`C`, every test function $`\varphi` supported in $`U` whose
derivatives of order at most $`r` are bounded by $`B` satisfies
$`(1 + \|\eta\|)^N \|T (\varphi e_{\eta})\| \le C B` for $`\eta \in \Gamma`. This is the form in
which the decay applies to cutoffs that depend on the frequency $`\eta` itself. -/
theorem IsMicrolocallySmoothAt.exists_nhds_cone_forall_one_add_norm_pow_mul_norm_localFourier_le
    {T : 𝓓'(Ω, ℂ)} {x ξ : E} (h : T.IsMicrolocallySmoothAt x ξ) :
    ∃ U ∈ 𝓝 x, ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∀ N : ℕ, ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U → ∀ B : ℝ,
        (∀ i ≤ r, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ B) →
          ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C * B := by
  borelize E
  have hx : x ∈ Ω := by
    obtain ⟨φ, hφ, -⟩ := isMicrolocallySmoothAt_iff.1 h
    exact φ.tsupport_subset (subset_tsupport _ hφ)
  obtain ⟨U₀, hU₀, Γ₀, hΓ₀, hξ₀, hcone₀, hdecay₀⟩ := h.exists_nhds_cone
  obtain ⟨Γ, hΓ, hξ, hcone, c, hc, hΓΓ₀⟩ := hΓ₀.exists_cone_closedBall_subset hcone₀ hξ₀
  obtain ⟨K, K₁, hKU, hK₁x, hK₁K, ⟨χ, hχ1⟩, L, _, _, hL⟩ :=
    ContDiffMapSupportedIn.exists_compacts_cutoff_lattice (inter_mem hU₀ (Ω.isOpen.mem_nhds hx))
  have hKΩ : (K : Set E) ⊆ Ω := hKU.trans inter_subset_right
  -- The localized Fourier transform of `T` with the fixed cutoff `χ` decays on `Γ₀`.
  let χT : 𝓓(Ω, ℂ) := ofSupportedIn hKΩ χ
  obtain ⟨C₀, k, hF⟩ := exists_norm_localFourier_le T χT
  refine ⟨K₁, hK₁x, Γ, hΓ, hξ, hcone, fun N ↦ ?_⟩
  obtain ⟨D, hD0, hD⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_le_of_hasSum (𝕜 := ℂ)
    (fun m : ZLattice.dual L ↦ (m : E)) hF hc hΓΓ₀
    (hdecay₀ χT (χ.tsupport_subset.trans (hKU.trans inter_subset_left)) N)
  obtain ⟨r, C₁, hC₁0, hC₁⟩ :=
    ContDiffMapSupportedIn.exists_tsum_one_add_norm_pow_mul_norm_fourier_le (K := K)
      (ZLattice.dual L) (N + 2 * k)
  refine ⟨r, D * (‖(ZLattice.covolume L : ℂ)⁻¹‖ * C₁), by positivity, fun φ hφ B hB η hη ↦ ?_⟩
  -- Expand `φ` in the modulations of `χ`; the coefficients decay uniformly in `φ`.
  let φK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset φ.contDiff
    ((subset_tsupport _).trans (hφ.trans hK₁K))
  have hsum := hasSum_localFourier_ofSupportedIn T hKΩ L hL (φ := φK) (χ := χ)
    (fun y hy ↦ hχ1 y (hφ (subset_tsupport _ (by simpa [φK] using hy)))) η
  have hS : ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K r φK ≤ B :=
    ContDiffMapSupportedIn.supSeminorm_le_of_forall_norm_iteratedFDeriv_le
      ((norm_nonneg _).trans (hB 0 (Nat.zero_le _) x)) hB
  have hsumm := (ContDiffMapSupportedIn.summable_one_add_norm_pow_mul_norm_fourier
    (ZLattice.dual L) φK (N + 2 * k)).mul_left ‖(ZLattice.covolume L : ℂ)⁻¹‖
  refine (hD _ (hsumm.congr fun m ↦ by rw [norm_mul]; ring) η hη _ hsum).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD0
  calc ∑' m : ZLattice.dual L, (1 + ‖(m : E)‖) ^ (N + 2 * k) *
        ‖(ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (φK : E → ℂ) m‖
      = ‖(ZLattice.covolume L : ℂ)⁻¹‖ * ∑' m : ZLattice.dual L,
          (1 + ‖(m : E)‖) ^ (N + 2 * k) * ‖𝓕 (φK : E → ℂ) m‖ := by
        rw [← tsum_mul_left]
        congr 1 with m
        rw [norm_mul]
        ring
    _ ≤ ‖(ZLattice.covolume L : ℂ)⁻¹‖ * (C₁ * B) := by
        gcongr
        exact (hC₁ φK).trans (by gcongr)
    _ = ‖(ZLattice.covolume L : ℂ)⁻¹‖ * C₁ * B := by ring

/-- Rapid decay of the localized Fourier transforms of finitely many distributions microlocally
smooth at $`(x, \xi)`, on one neighbourhood of {lean}`x` and one cone around {lean}`ξ`, uniformly
over the cutoffs with bounded derivatives. -/
theorem exists_nhds_cone_forall_forall_one_add_norm_pow_mul_norm_localFourier_le
    {ι : Type*} [Finite ι] {R : ι → 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : ∀ j, (R j).IsMicrolocallySmoothAt x ξ) :
    ∃ U ∈ 𝓝 x, ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∀ N : ℕ, ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ j, ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U → ∀ B : ℝ,
        (∀ l ≤ r, ∀ y, ‖iteratedFDeriv ℝ l φ y‖ ≤ B) →
          ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖(R j).localFourier φ η‖ ≤ C * B := by
  have := Fintype.ofFinite ι
  choose U hU Γ hΓ hξ hcone hdecay using fun j ↦
    (h j).exists_nhds_cone_forall_one_add_norm_pow_mul_norm_localFourier_le
  refine ⟨⋂ j, U j, Filter.iInter_mem.2 hU, ⋂ j, Γ j, isOpen_iInter_of_finite hΓ,
    mem_iInter.2 hξ, fun t ht η hη ↦ mem_iInter.2 fun j ↦ hcone j t ht η (mem_iInter.1 hη j),
    fun N ↦ ?_⟩
  choose r C hC0 hC using fun j ↦ hdecay j N
  refine ⟨∑ j, r j, ∑ j, C j, Finset.sum_nonneg fun j _ ↦ hC0 j, fun j φ hφ B hB η hη ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  refine (hC j φ (hφ.trans (iInter_subset _ j)) B (fun l hl ↦ hB l (hl.trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)))) η
    (mem_iInter.1 hη j)).trans ?_
  gcongr
  exact Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ j)

/-- *Uniform decay over a compact set.* If {lean}`T` is microlocally smooth at $`(x, \xi)` for every
$`x` in a compact set {lean}`K`, then there are an open set $`W` containing {lean}`K` and an open
cone $`\Gamma` containing {lean}`ξ` such that every cutoff $`\psi` supported in
$`W \cup (\operatorname{dsupport}(T))^c`, that is, whose support meets the support of {lean}`T` only
inside $`W`, has localized Fourier transform rapidly decreasing on $`\Gamma`. -/
theorem exists_isOpen_cone_forall_decay_of_isCompact {T : 𝓓'(Ω, ℂ)} {K : Set E} {ξ : E}
    (hK : IsCompact K) (h : ∀ x ∈ K, T.IsMicrolocallySmoothAt x ξ) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧
      (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ W ∪ (dsupport T)ᶜ →
        ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ ≤ C := by
  -- Finitely many of the neighbourhoods given by `exists_nhds_cone` cover `K`.
  choose U hU Γ hΓ hξΓ hcone hdecay using fun x : K ↦ (h x x.property).exists_nhds_cone
  obtain ⟨t, ht, hΓt, hξΓt, hconet⟩ :=
    TauCeti.exists_finset_subset_biUnion_interior_and_isOpen_cone hK hU hΓ hξΓ hcone
  refine ⟨⋃ x ∈ t, interior (U x), isOpen_biUnion fun _ _ ↦ isOpen_interior, ht, ⋂ x ∈ t, Γ x,
    hΓt, hξΓt, hconet, fun ψ hψ N ↦ ?_⟩
  -- Split `ψ` into pieces supported in these neighbourhoods and one piece off the support of `T`.
  obtain ⟨ψ₀, ψs, hψ₀, hψs, hsum⟩ := ψ.exists_add_sum_eq_of_tsupport_subset_biUnion_union
    (fun _ _ ↦ isOpen_interior) isClosed_dsupport.isOpen_compl hψ
  choose C hC using fun x : t ↦ hdecay x (ψs x) ((hψs x).trans interior_subset) N
  refine ⟨∑ x, C x, fun η hη ↦ ?_⟩
  rw [← hsum, localFourier_add_cutoff, localFourier_eq_zero_of_disjoint_dsupport
    (disjoint_left.2 fun _ hz ↦ hψ₀ hz), zero_add, localFourier_sum_cutoff]
  calc (1 + ‖η‖) ^ N * ‖∑ x, T.localFourier (ψs x) η‖
      ≤ ∑ x, (1 + ‖η‖) ^ N * ‖T.localFourier (ψs x) η‖ := by
        rw [← Finset.mul_sum]
        gcongr
        exact norm_sum_le _ _
    _ ≤ ∑ x, C x := Finset.sum_le_sum fun x _ ↦ hC x η (mem_iInter₂.1 hη x x.property)

/-- *Uniform decay over a compact set and a closed cone.* If {lean}`T` is microlocally smooth at
$`(x, \xi)` for every $`x` in a compact set {lean}`K` and every nonzero $`\xi` in a closed cone
{lean}`V`, then there are an open set $`W` containing {lean}`K` and an open cone $`\Gamma`
containing the nonzero vectors of {lean}`V` such that every cutoff $`\psi` supported in
$`W \cup (\operatorname{dsupport}(T))^c` has localized Fourier transform rapidly decreasing on
$`\Gamma`. -/
theorem exists_isOpen_cone_forall_decay_of_isClosed_cone {T : 𝓓'(Ω, ℂ)} {K V : Set E}
    (hK : IsCompact K) (hV : IsClosed V) (hVcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ V, t • ξ ∈ V)
    (h : ∀ x ∈ K, ∀ ξ ∈ V, ξ ≠ 0 → T.IsMicrolocallySmoothAt x ξ) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ∃ Γ : Set E, IsOpen Γ ∧ (∀ ξ ∈ V, ξ ≠ 0 → ξ ∈ Γ) ∧
      (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ W ∪ (dsupport T)ᶜ →
        ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ ≤ C := by
  -- Around each unit vector of `V` there is a cone of uniform decay over `K`; the other unit
  -- vectors get the empty cone.
  have hdir (ξ : sphere (0 : E) 1) : ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ∃ Γ : Set E, IsOpen Γ ∧
      ((ξ : E) ∈ V → (ξ : E) ∈ Γ) ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ W ∪ (dsupport T)ᶜ →
        ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ ≤ C := by
    by_cases hξV : (ξ : E) ∈ V
    · obtain ⟨W, hW, hKW, Γ, hΓ, hξΓ, hcone, hdecay⟩ := exists_isOpen_cone_forall_decay_of_isCompact
        hK fun x hx ↦ h x hx ξ hξV (ne_zero_of_mem_unit_sphere ξ)
      exact ⟨W, hW, hKW, Γ, hΓ, fun _ ↦ hξΓ, hcone, hdecay⟩
    · exact ⟨univ, isOpen_univ, subset_univ _, ∅, isOpen_empty, fun h ↦ (hξV h).elim, by simp,
        fun _ _ _ ↦ ⟨0, by simp⟩⟩
  choose W hW hKW Γ hΓ hξΓ hcone hdecay using hdir
  -- Finitely many of these cones cover the nonzero vectors of `V`.
  obtain ⟨t, ht⟩ := TauCeti.exists_finset_diff_singleton_subset_biUnion hV hVcone hΓ hξΓ hcone
  refine ⟨⋂ ξ ∈ t, W ξ, isOpen_biInter_finset fun ξ _ ↦ hW ξ, subset_iInter₂ fun ξ _ ↦ hKW ξ,
    ⋃ ξ ∈ t, Γ ξ, isOpen_biUnion fun ξ _ ↦ hΓ ξ, fun ξ hξ hξ0 ↦ ht ⟨hξ, hξ0⟩,
    fun s hs η hη ↦ ?_, fun ψ hψ N ↦ ?_⟩
  · obtain ⟨ξ, hξt, hηξ⟩ := mem_iUnion₂.1 hη
    exact mem_iUnion₂.2 ⟨ξ, hξt, hcone ξ s hs η hηξ⟩
  · have hpiece (ξ : sphere (0 : E) 1) (hξ : ξ ∈ t) :
        ∃ C, ∀ η ∈ Γ ξ, (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ ≤ C :=
      hdecay ξ ψ (hψ.trans (union_subset_union_left _ (biInter_subset_of_mem hξ))) N
    choose! C hC using hpiece
    exact TauCeti.exists_forall_le_of_diff_singleton_subset_biUnion
      (V := ⋃ ξ ∈ t, Γ ξ) (fun η hη ↦ hη.1) hC |>.imp fun _ h ↦ h.2

/-- *Rapid decay on a closed cone.* If {lean}`V` is a closed cone of frequencies such that no point
of the wave front set of {lean}`T` lies over the support of {lean}`φ` in a direction of {lean}`V`,
then the localized Fourier transform $`\eta \mapsto T(\varphi e_{\eta})` decreases rapidly on all of
{lean}`V`: for every {lean}`N` there is a constant $`C` with
$`(1 + \|\eta\|)^N \|T (\varphi e_{\eta})\| \le C` for $`\eta \in V`. -/
theorem exists_forall_one_add_norm_pow_mul_norm_localFourier_le_of_disjoint {T : 𝓓'(Ω, ℂ)}
    {φ : 𝓓(Ω, ℂ)} {V : Set E} (hV : IsClosed V) (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ V, t • η ∈ V)
    (h : Disjoint (tsupport φ ×ˢ V) T.waveFrontSet) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ η ∈ V, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C := by
  obtain ⟨W, -, hKW, Γ, -, hVΓ, -, hdecay⟩ := exists_isOpen_cone_forall_decay_of_isClosed_cone
    φ.hasCompactSupport.isCompact hV hcone fun x hx ξ hξ hξ0 ↦ by
      by_contra hns
      exact h.ne_of_mem (mk_mem_prod hx hξ)
        (mem_waveFrontSet_iff.2 ⟨φ.tsupport_subset hx, hξ0, hns⟩) rfl
  obtain ⟨C, hC⟩ := hdecay φ (hKW.trans subset_union_left) N
  refine ⟨|C| + ‖T.localFourier φ 0‖, by positivity, fun η hη ↦ ?_⟩
  rcases eq_or_ne η 0 with rfl | hη0
  · simp
  · exact (hC η (hVΓ η hη hη0)).trans ((le_abs_self C).trans (le_add_of_nonneg_right
      (norm_nonneg _)))

/-- *Uniform decay over a compact set, uniformly in the cutoff.* If {lean}`T` is microlocally smooth
at $`(x, \xi)` for every $`x` in a compact set {lean}`K`, then there is an open cone $`\Gamma`
containing {lean}`ξ` on which the decay of every order $`N` holds uniformly over the cutoffs
supported in {lean}`K` with bounded derivatives: for some $`r` and $`C`, every test function
$`\varphi` supported in {lean}`K` whose derivatives of order at most $`r` are bounded by $`B`
satisfies $`(1 + \|\eta\|)^N \|T (\varphi e_{\eta})\| \le C B` for $`\eta \in \Gamma`. -/
theorem exists_isOpen_cone_forall_one_add_norm_pow_mul_norm_localFourier_le_of_isCompact
    {T : 𝓓'(Ω, ℂ)} {K : Set E} {ξ : E} (hK : IsCompact K)
    (h : ∀ x ∈ K, T.IsMicrolocallySmoothAt x ξ) :
    ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∀ N : ℕ, ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ K → ∀ B : ℝ,
        (∀ i ≤ r, ∀ y, ‖iteratedFDeriv ℝ i φ y‖ ≤ B) →
          ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C * B := by
  have hKΩ : K ⊆ Ω := fun x hx ↦ by
    obtain ⟨φ, hφ, -⟩ := isMicrolocallySmoothAt_iff.1 (h x hx)
    exact φ.tsupport_subset (subset_tsupport _ hφ)
  -- Finitely many of the neighbourhoods given at the points of `K` cover `K`.
  choose U hU Γ hΓ hξΓ hcone hdecay using fun x : K ↦
    (h x x.property).exists_nhds_cone_forall_one_add_norm_pow_mul_norm_localFourier_le
  obtain ⟨t, ht, hΓt, hξΓt, hconet⟩ :=
    TauCeti.exists_finset_subset_biUnion_interior_and_isOpen_cone hK hU hΓ hξΓ hcone
  -- A cutoff equal to one near `K`, split into pieces supported in these neighbourhoods.
  obtain ⟨χ, -, hχ1, hχW⟩ := exists_cutoff_tsupport_subset (n := ⊤) hK
    ((isOpen_biUnion fun x _ ↦ isOpen_interior).mem_nhdsSet.2 ht) hKΩ
  obtain ⟨s, χs, hχs, hsum, -⟩ := χ.exists_sum_subordinate (fun x : t ↦ interior (U x))
    (fun _ ↦ isOpen_interior) fun z hz ↦ by
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hχW hz)
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hzx⟩
  refine ⟨⋂ x ∈ t, Γ x, hΓt, hξΓt, hconet, fun N ↦ ?_⟩
  choose r C hC0 hC using fun i : s ↦ hdecay i.val.val N
  set R := Finset.univ.sup r
  choose A hA0 hA using fun i : s ↦
    ((χs i).hasCompactSupport.comp_left ofReal_zero).exists_bound_iteratedFDeriv
      (ofRealCLM.contDiff.comp (χs i).contDiff) R
  refine ⟨R, ∑ i, C i * (2 ^ R * A i), Finset.sum_nonneg fun i _ ↦ by
    have := hC0 i; have := hA0 i; positivity, fun φ hφ B hB η hη ↦ ?_⟩
  -- Since `χ = 1` on the support of `φ`, `φ` is the sum of the pieces `χᵢ φ`.
  have hφsum : φ = ∑ i, TestFunction.smulLeftCLM _ _ _ (χs i) φ := by
    ext y
    simp only [sum_apply, TestFunction.smulLeftCLM_apply_apply (χs _).contDiff, ← Finset.sum_smul]
    by_cases hy : y ∈ tsupport φ
    · rw [← sum_apply, hsum, hχ1.self_of_nhdsSet y (hφ hy), one_smul]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  calc (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖
      ≤ ∑ i, (1 + ‖η‖) ^ N *
          ‖T.localFourier (TestFunction.smulLeftCLM _ _ _ (χs i) φ) η‖ := by
        conv_lhs => rw [hφsum, localFourier_sum_cutoff]
        rw [← Finset.mul_sum]
        gcongr
        exact norm_sum_le _ _
    -- Each piece is supported in one of the neighbourhoods, with derivatives bounded by
    -- `2 ^ R A B`.
    _ ≤ ∑ i, C i * (2 ^ R * A i * B) := Finset.sum_le_sum fun i _ ↦
        hC i _ ((TestFunction.tsupport_smulLeftCLM_subset _ φ).trans
          (inter_subset_left.trans ((hχs i).trans interior_subset))) _
          (fun j hj y ↦ TestFunction.norm_iteratedFDeriv_smulLeftCLM_le (χs i).contDiff φ subset_rfl
            (hA0 i) (fun l hl z _ ↦ hA i l hl z) hB j (hj.trans (Finset.le_sup (by simp))) y)
          η (mem_iInter₂.1 hη i.val i.val.property)
    _ = (∑ i, C i * (2 ^ R * A i)) * B := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The sum of two distributions microlocally smooth at $`(x, \xi)` is microlocally smooth there. -/
theorem IsMicrolocallySmoothAt.add {S T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (hS : S.IsMicrolocallySmoothAt x ξ) (hT : T.IsMicrolocallySmoothAt x ξ) :
    (S + T).IsMicrolocallySmoothAt x ξ := by
  have hx : x ∈ Ω := by
    obtain ⟨φ, hφ, -⟩ := isMicrolocallySmoothAt_iff.1 hS
    exact φ.tsupport_subset (subset_tsupport _ hφ)
  obtain ⟨U, hU, Γ, hΓ, hξ, hcone, hdS⟩ := hS.exists_nhds_cone
  obtain ⟨V, hV, Γ', hΓ', hξ', hcone', hdT⟩ := hT.exists_nhds_cone
  -- A cutoff supported in `U ∩ V` serves for both distributions, on the cone `Γ ∩ Γ'`.
  obtain ⟨ψ, hψ, hψx⟩ := exists_tsupport_subset_apply_eq (n := ⊤) (inter_mem hU hV) hx (1 : ℂ)
  refine isMicrolocallySmoothAt_iff.2 ⟨ψ, by simp [hψx], Γ ∩ Γ', hΓ.inter hΓ', ⟨hξ, hξ'⟩,
    fun t ht η hη ↦ ⟨hcone t ht η hη.1, hcone' t ht η hη.2⟩, fun N ↦ ?_⟩
  obtain ⟨C, hC⟩ := hdS ψ (hψ.trans inter_subset_left) N
  obtain ⟨C', hC'⟩ := hdT ψ (hψ.trans inter_subset_right) N
  refine ⟨C + C', fun η hη ↦ ?_⟩
  rw [localFourier_add]
  calc (1 + ‖η‖) ^ N * ‖S.localFourier ψ η + T.localFourier ψ η‖
      ≤ (1 + ‖η‖) ^ N * ‖S.localFourier ψ η‖ + (1 + ‖η‖) ^ N * ‖T.localFourier ψ η‖ := by
        rw [← mul_add]
        gcongr
        exact norm_add_le _ _
    _ ≤ C + C' := add_le_add (hC η hη.1) (hC' η hη.2)

/-- A finite sum of distributions microlocally smooth at $`(x, \xi)`, for $`x \in \Omega`, is
microlocally smooth there. -/
theorem IsMicrolocallySmoothAt.sum {ι : Type*} (s : Finset ι) {T : ι → 𝓓'(Ω, ℂ)} {x ξ : E}
    (hx : x ∈ Ω) (h : ∀ i ∈ s, (T i).IsMicrolocallySmoothAt x ξ) :
    (∑ i ∈ s, T i).IsMicrolocallySmoothAt x ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isMicrolocallySmoothAt_zero hx ξ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The real part of a distribution {lean}`T` is microlocally smooth at $`(x, \xi)` if {lean}`T` is
microlocally smooth at $`(x, \xi)` and at $`(x, -\xi)`: it is the average of {lean}`T` and its
complex conjugate, and conjugation reflects the frequency. -/
theorem IsMicrolocallySmoothAt.re {T : 𝓓'(Ω, ℂ)} {x ξ : E} (h : T.IsMicrolocallySmoothAt x ξ)
    (h' : T.IsMicrolocallySmoothAt x (-ξ)) :
    (mapCLM (ofRealCLM ∘L reCLM) T).IsMicrolocallySmoothAt x ξ := by
  rw [mapCLM_ofRealCLM_comp_reCLM]
  exact (h.add (isMicrolocallySmoothAt_conj_iff.2 h')).smul _

/-- The wave front set of a sum lies in the union of the wave front sets. -/
theorem waveFrontSet_add_subset (S T : 𝓓'(Ω, ℂ)) :
    (S + T).waveFrontSet ⊆ S.waveFrontSet ∪ T.waveFrontSet := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hx, hξ, h⟩ := mem_waveFrontSet_iff.1 hp
  by_contra hST
  simp only [mem_union, mem_waveFrontSet_iff, not_or, not_and, not_not] at hST
  exact h ((hST.1 hx hξ).add (hST.2 hx hξ))

/-- The wave front set of a difference lies in the union of the wave front sets. -/
theorem waveFrontSet_sub_subset (S T : 𝓓'(Ω, ℂ)) :
    (S - T).waveFrontSet ⊆ S.waveFrontSet ∪ T.waveFrontSet := by
  simpa [sub_eq_add_neg] using waveFrontSet_add_subset S (-T)

/-- The wave front set of a finite sum lies in the union of the wave front sets. -/
theorem waveFrontSet_sum_subset {ι : Type*} (s : Finset ι) (T : ι → 𝓓'(Ω, ℂ)) :
    (∑ i ∈ s, T i).waveFrontSet ⊆ ⋃ i ∈ s, (T i).waveFrontSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (waveFrontSet_add_subset _ _).trans (union_subset_union_right _ ih)

section SmulLeft

variable {g : E → ℝ}

/-- A multiple $`g T` of a distribution microlocally smooth at $`(x, \xi)`, by a function {lean}`g`
smooth on {lean}`Ω` only, is microlocally smooth there. -/
theorem IsMicrolocallySmoothAt.smulLeftCLMOfContDiffOn {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySmoothAt x ξ) (hg : ContDiffOn ℝ ∞ g Ω) :
    (smulLeftCLMOfContDiffOn hg T).IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφx, Γ, hΓ, hξ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 h
  obtain ⟨Γ', hΓ'o, hξ', hcone', c, hc, hΓ'⟩ := hΓ.exists_cone_closedBall_subset hcone hξ
  -- The same cutoff `φ` works for `g T` on the smaller cone `Γ'`, since `g T` with cutoff `φ`
  -- is `T` with cutoff `g φ`, and Lemma 8.1.1 only needs `g` smooth on `Ω`.
  refine isMicrolocallySmoothAt_iff.2 ⟨φ, hφx, Γ', hΓ'o, hξ', hcone', fun N ↦ ?_⟩
  simp only [localFourier_smulLeftCLMOfContDiffOn]
  exact exists_one_add_norm_pow_mul_norm_localFourier_le_of_eq_mul
    (ofRealCLM.contDiff.comp_contDiffOn hg) (fun y ↦ by simp [mul_comm]) hc hΓ' (hdecay N)

/-- *Multiplication by a function smooth on {lean}`Ω`* (Hörmander I, §8.1). The wave front set of
$`g T`, for {lean}`g` smooth on {lean}`Ω` with no condition off {lean}`Ω`, lies in the wave front
set of {lean}`T`, over the support of {lean}`g`. -/
theorem waveFrontSet_smulLeftCLMOfContDiffOn_subset (T : 𝓓'(Ω, ℂ)) (hg : ContDiffOn ℝ ∞ g Ω) :
    (smulLeftCLMOfContDiffOn hg T).waveFrontSet ⊆ T.waveFrontSet ∩ tsupport g ×ˢ univ := by
  rintro ⟨x, ξ⟩ hp
  obtain ⟨hx, hξ, hT⟩ := mem_waveFrontSet_iff.1 hp
  exact ⟨mem_waveFrontSet_iff.2 ⟨hx, hξ, fun h ↦ hT (h.smulLeftCLMOfContDiffOn hg)⟩,
    (dsupport_smulLeftCLMOfContDiffOn_subset_inter hg T
      (waveFrontSet_subset_dsupport _ hp).1).1, trivial⟩

/-- A smooth multiple $`g T` of a distribution microlocally smooth at $`(x, \xi)` is microlocally
smooth there. -/
theorem IsMicrolocallySmoothAt.smulLeftCLM {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySmoothAt x ξ) (hg : ContDiff ℝ ∞ g) :
    (smulLeftCLM Ω ℂ ⊤ g T).IsMicrolocallySmoothAt x ξ :=
  smulLeftCLMOfContDiffOn_eq_smulLeftCLM (Ω := Ω) (F := ℂ) hg ▸
    h.smulLeftCLMOfContDiffOn hg.contDiffOn

/-- Where {lean}`g` does not vanish, a smooth multiple $`g T` is microlocally smooth exactly where
{lean}`T` is. -/
theorem isMicrolocallySmoothAt_smulLeftCLM_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} (hg : ContDiff ℝ ∞ g)
    (hx : g x ≠ 0) :
    (smulLeftCLM Ω ℂ ⊤ g T).IsMicrolocallySmoothAt x ξ ↔ T.IsMicrolocallySmoothAt x ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smulLeftCLM hg⟩
  -- A cutoff `φ` for `g T` gives the cutoff `g φ` for `T`, which does not vanish at `x`.
  obtain ⟨φ, hφx, Γ, hΓ, hξ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 h
  refine isMicrolocallySmoothAt_iff.2
    ⟨TestFunction.smulLeftCLM _ _ _ g φ, by simp [hg, hx, hφx], Γ, hΓ, hξ, hcone, ?_⟩
  simpa [localFourier_smulLeftCLM T hg] using hdecay

/-- *Smooth multiplication* (Hörmander I, §8.1). The wave front set of a smooth multiple
$`g T` lies in the wave front set of {lean}`T`, over the support of {lean}`g`. -/
theorem waveFrontSet_smulLeftCLM_subset (T : 𝓓'(Ω, ℂ)) (hg : ContDiff ℝ ∞ g) :
    (smulLeftCLM Ω ℂ ⊤ g T).waveFrontSet ⊆ T.waveFrontSet ∩ tsupport g ×ˢ univ :=
  smulLeftCLMOfContDiffOn_eq_smulLeftCLM (Ω := Ω) (F := ℂ) hg ▸
    waveFrontSet_smulLeftCLMOfContDiffOn_subset T hg.contDiffOn

/-- Over the points where {lean}`g` does not vanish, a smooth multiple $`g T` has the same wave
front set as {lean}`T`. -/
theorem mem_waveFrontSet_smulLeftCLM_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} (hg : ContDiff ℝ ∞ g)
    (hx : g x ≠ 0) : (x, ξ) ∈ (smulLeftCLM Ω ℂ ⊤ g T).waveFrontSet ↔ (x, ξ) ∈ T.waveFrontSet := by
  simp [isMicrolocallySmoothAt_smulLeftCLM_iff hg hx]

/-- Multiplying by a smooth function that vanishes nowhere over the wave front set does not change
the wave front set. -/
theorem waveFrontSet_smulLeftCLM_of_forall_mem_ne_zero (T : 𝓓'(Ω, ℂ)) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ p ∈ T.waveFrontSet, g p.1 ≠ 0) :
    (smulLeftCLM Ω ℂ ⊤ g T).waveFrontSet = T.waveFrontSet :=
  Subset.antisymm (fun _ hp ↦ (waveFrontSet_smulLeftCLM_subset T hg hp).1)
    fun p hp ↦ (mem_waveFrontSet_smulLeftCLM_iff hg (hg0 p hp)).2 hp

/-- Multiplying by a smooth function that vanishes nowhere on {lean}`Ω` does not change the wave
front set. -/
theorem waveFrontSet_smulLeftCLM_of_ne_zero (T : 𝓓'(Ω, ℂ)) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ x ∈ Ω, g x ≠ 0) : (smulLeftCLM Ω ℂ ⊤ g T).waveFrontSet = T.waveFrontSet :=
  waveFrontSet_smulLeftCLM_of_forall_mem_ne_zero T hg fun p hp ↦
    hg0 p.1 (mem_waveFrontSet_iff.1 hp).1

end SmulLeft

section Restriction

variable {Ω' : Opens E}

/-- At a point of an open subset $`\Omega' \le \Omega`, the restriction $`T|_{\Omega'}` is
microlocally smooth exactly where {lean}`T` is. -/
theorem isMicrolocallySmoothAt_restrictCLM_iff (h : Ω' ≤ Ω) {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (hx : x ∈ Ω') :
    (restrictCLM T : 𝓓'(Ω', ℂ)).IsMicrolocallySmoothAt x ξ ↔ T.IsMicrolocallySmoothAt x ξ := by
  constructor
  · -- A cutoff on `Ω'`, extended by zero, is a cutoff on `Ω`.
    intro hT
    obtain ⟨φ, hφx, Γ, hΓ, hξ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 hT
    exact isMicrolocallySmoothAt_iff.2 ⟨TestFunction.monoCLM ℝ φ, by simpa [h] using hφx, Γ, hΓ,
      hξ, hcone, by simpa using hdecay⟩
  · -- Every cutoff supported near `x` works for `T`; take one supported in `Ω'`.
    intro hT
    obtain ⟨U, hU, Γ, hΓ, hξ, hcone, hdecay⟩ := hT.exists_nhds_cone
    obtain ⟨φ, hφ, hφx⟩ := exists_tsupport_subset_apply_eq (Ω := Ω') (n := ⊤) hU hx (1 : ℂ)
    refine isMicrolocallySmoothAt_iff.2 ⟨φ, by simp [hφx], Γ, hΓ, hξ, hcone, fun N ↦ ?_⟩
    simp only [localFourier_restrictCLM]
    exact hdecay _ (by simpa [h] using hφ) N

/-- *Restriction* to an open subset $`\Omega' \le \Omega` cuts the wave front set down to the points
of {lean}`Ω'`. -/
theorem waveFrontSet_restrictCLM (h : Ω' ≤ Ω) (T : 𝓓'(Ω, ℂ)) :
    (restrictCLM T : 𝓓'(Ω', ℂ)).waveFrontSet = T.waveFrontSet ∩ (Ω' : Set E) ×ˢ univ := by
  ext ⟨x, ξ⟩
  simp only [mem_inter_iff, mem_waveFrontSet_iff, mem_prod, mem_univ, and_true]
  constructor
  · rintro ⟨hx, hξ, hT⟩
    exact ⟨⟨h hx, hξ, fun h' ↦ hT ((isMicrolocallySmoothAt_restrictCLM_iff h hx).2 h')⟩, hx⟩
  · rintro ⟨⟨-, hξ, hT⟩, hx⟩
    exact ⟨hx, hξ, fun h' ↦ hT ((isMicrolocallySmoothAt_restrictCLM_iff h hx).1 h')⟩

/-- The wave front set is local: two distributions with the same restriction to an open set
$`U \le \Omega` have the same wave front set over {lean}`U`. -/
theorem waveFrontSet_inter_eq_of_restrictCLM_eq {S T : 𝓓'(Ω, ℂ)} {U : Opens E} (hU : U ≤ Ω)
    (h : (restrictCLM S : 𝓓'(U, ℂ)) = restrictCLM T) :
    S.waveFrontSet ∩ (U : Set E) ×ˢ univ = T.waveFrontSet ∩ (U : Set E) ×ˢ univ := by
  rw [← waveFrontSet_restrictCLM hU, h, waveFrontSet_restrictCLM hU]

/-- The wave front set is local: if $`S - T` vanishes on an open set $`O \ni x`, then {lean}`S` and
{lean}`T` have the same singularities over {lean}`x`. -/
theorem mem_waveFrontSet_iff_of_isVanishingOn_sub {S T : 𝓓'(Ω, ℂ)} {O : Set E} {x ξ : E}
    (hO : IsOpen O) (hx : x ∈ O) (h : IsVanishingOn ⇑(S - T) O) :
    (x, ξ) ∈ S.waveFrontSet ↔ (x, ξ) ∈ T.waveFrontSet := by
  rw [mem_waveFrontSet_iff, mem_waveFrontSet_iff]
  refine and_congr_right fun hxΩ ↦ and_congr_right fun _ ↦ not_congr ?_
  have hd : (S - T).IsMicrolocallySmoothAt x ξ := isMicrolocallySmoothAt_of_notMem_dsupport hxΩ
    (fun h' ↦ (h.disjoint_dsupport hO).ne_of_mem hx h' rfl) ξ
  refine ⟨fun hS ↦ ?_, fun hT ↦ ?_⟩
  · convert hS.add (hd.smul (-1)) using 1
    module
  · convert hT.add hd using 1
    abel

end Restriction

end Distribution
