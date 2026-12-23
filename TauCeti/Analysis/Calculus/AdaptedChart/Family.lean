/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Family
import scripts.DocRoles

set_option doc.verso true

/-!
# Families of adapted charts

Let $`\gamma : V \to W` parametrize a totally real submanifold for a structure $`J_0`, as in
{name}`TauCeti.exists_adaptedChart`, and let $`J i \to J_0` be structures converging in
$`C^{\mathcal{l}}` along the submanifold, with $`1 \le \mathcal{l}`. The adapted normal extensions
$`\Phi(i) = \operatorname{adaptedNormalExtension}(\gamma, J(i))` then converge to
$`\Phi_0 = \operatorname{adaptedNormalExtension}(\gamma, J_0)` in $`C^{\mathcal{l}}`
({name}`TauCeti.tendstoContDiffAt_adaptedNormalExtension`). By the inverse function theorem for
converging families, the adapted extensions restrict to adapted charts $`e(i)` (partial
homeomorphisms with underlying map $`\Phi i`) with one common source, whose targets all contain a
neighbourhood $`T` of $`\gamma x_0`; on $`T` the inverses $`(e i)^{-1}` converge to $`e_0^{-1}` in
$`C^{\mathcal{l}}` ({forward}`TauCeti.exists_adaptedChart_family`). This is the last clause of
McDuff–Salamon Exercise B.4.10 in the model case $`M = W`, $`L = \gamma (U)`: for $`J_m \to J` in
$`C^{\mathcal{l}}` the adapted charts can be chosen to converge in $`C^{\mathcal{l}}`.

The charts of the family are adapted charts for the structures $`J(i)` in the sense of
{module}`TauCeti.Analysis.Calculus.AdaptedChart`: their underlying maps are the adapted extensions,
which are normal extensions ({name}`TauCeti.adaptedNormalExtension_eq_normalExtension`), so
flattening ({name}`OpenPartialHomeomorph.isImage_of_coe_eq_normalExtension`) applies to each of them
unconditionally. Intertwining
({name}`OpenPartialHomeomorph.fderiv_symm_apply_of_coe_eq_adaptedNormalExtension`) applies to a
chart $`e(i)` at a point $`\gamma x` with $`(x, 0)` in the common source, once $`\gamma` is $`C^1`
at $`x`, $`J(i)` is continuous at $`\gamma x` with $`(J i (\gamma x))^2 = -1`, and $`(e i)^{-1}` is
differentiable at $`\gamma x`; the theorem assumes the square identity only for $`J_0` at
$`\gamma x_0`. Convergence is continuous convergence of the derivatives of order at most
$`\mathcal{l}` ({name}`TauCeti.TendstoContDiffAt`), which on open sets is locally uniform
convergence of these derivatives ({name}`TauCeti.tendstoContDiffAt_iff_tendstoLocallyUniformlyOn`).

The regularity is {forward_lean (ns := TauCeti)}`ℓ : ℕ∞`, and for $`\mathcal{l} = \infty` the
convergence is at every finite order. In particular, for smooth structures converging in
$`C^{\infty}`, the adapted charts can be chosen to converge in $`C^{\infty}`.

## Main declarations

* {forward}`TauCeti.exists_adaptedChart_family`: adapted charts with a common domain converging in
  $`C^{\mathcal{l}}`, for {forward_lean (ns := TauCeti)}`ℓ : ℕ∞`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Exercise B.4.10.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace TauCeti

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {γ : V → W} {ι : Type*} {l : Filter ι}
  {J : ι → W → W →L[𝕜] W} {J₀ : W → W →L[𝕜] W} {U : Set V} {Ω : Set W} {ℓ : ℕ∞}

/-- *Adapted charts converging in $`C^{\mathcal{l}}`.* Let {lean}`γ` be $`C^{\mathcal{l}+1}` on an
open {lean}`U`, for {lean}`ℓ : ℕ∞` (possibly $`\infty`) with $`1 \le \mathcal{l}`, mapping {lean}`U`
into an open {lean}`Ω`, and let {lean}`J₀` and eventually all $`J(i)` be $`C^{\mathcal{l}}` on
{lean}`Ω` with $`J i \to J_0` in $`C^{\mathcal{l}}` at every point of $`\gamma (U)`. If at
$`x_0 \in U` the tangent map $`D\gamma(x_0)` is injective with image maximal totally real for
{lean}`J₀ (γ x₀)`, and $`J_0 (\gamma x_0)^2 = -1`, then the adapted extensions of {lean}`J₀` and,
eventually along {lean}`l`, of all $`J(i)` restrict to partial homeomorphisms with a common source
containing $`(x_0, 0)` inside $`U \times V`, whose inverses are $`C^{\mathcal{l}}` on their targets,
and whose targets contain a common open neighbourhood $`T \subseteq \Omega` of {lean}`γ x₀`. On $`T`
the inverses $`(e i)^{-1}` of these adapted charts converge to $`e_0^{-1}` in $`C^{\mathcal{l}}`. -/
theorem exists_adaptedChart_family [CompleteSpace V] [CompleteSpace W] (hU : IsOpen U)
    (hΩ : IsOpen Ω) {x₀ : V} (hx₀ : x₀ ∈ U) (hℓ : 1 ≤ ℓ)
    (hγ : ContDiffOn 𝕜 ((ℓ : ℕ∞ω) + 1) γ U) (hγΩ : MapsTo γ U Ω)
    (hJ : ∀ᶠ i in l, ContDiffOn 𝕜 ℓ (J i) Ω) (hJ₀ : ContDiffOn 𝕜 ℓ J₀ Ω)
    (hconv : ∀ x ∈ U, TendstoContDiffAt 𝕜 ℓ J J₀ l (γ x))
    (hsq : ∀ v, J₀ (γ x₀) (J₀ (γ x₀) v) = -v) (hinj : Function.Injective (fderiv 𝕜 γ x₀))
    (htr : IsMaximalTotallyReal (J₀ (γ x₀)).toLinearMap (fderiv 𝕜 γ x₀).range) :
    ∃ (e₀ : OpenPartialHomeomorph (V × V) W) (e : ι → OpenPartialHomeomorph (V × V) W)
      (T : Set W), IsOpen T ∧ γ x₀ ∈ T ∧ T ⊆ Ω ∧
      ⇑e₀ = adaptedNormalExtension γ J₀ ∧ (x₀, 0) ∈ e₀.source ∧ e₀.source ⊆ U ×ˢ univ ∧
      T ⊆ e₀.target ∧ ContDiffOn 𝕜 ℓ e₀.symm e₀.target ∧
      (∀ᶠ i in l, ⇑(e i) = adaptedNormalExtension γ (J i) ∧ (e i).source = e₀.source ∧
        T ⊆ (e i).target ∧ ContDiffOn 𝕜 ℓ (e i).symm (e i).target) ∧
      ∀ y ∈ T, TendstoContDiffAt 𝕜 ℓ (fun i ↦ ⇑(e i).symm) e₀.symm l y := by
  have hℓ₁ : ((1 : ℕ∞) : ℕ∞ω) ≤ (ℓ : ℕ∞ω) + 1 := by exact_mod_cast hℓ.trans le_self_add
  have hγ₁ : ContDiffAt 𝕜 1 γ x₀ := (hγ.contDiffAt (hU.mem_nhds hx₀)).of_le hℓ₁
  have hJc : ContinuousAt J₀ (γ x₀) := hJ₀.continuousOn.continuousAt (hΩ.mem_nhds (hγΩ hx₀))
  have hinv := (isInvertible_fderiv_adaptedNormalExtension_zero_iff hγ₁ hJc hsq hinj).2 htr
  obtain ⟨e₀, e, T, hT, hx₀T, he₀, hx₀s, hs, hT₀, hc₀, hev, hlim⟩ :=
    exists_openPartialHomeomorph_tendstoContDiffAt_symm
      (Φ := fun i ↦ adaptedNormalExtension γ (J i)) (hU.prod isOpen_univ)
      ⟨hx₀, mem_univ (0 : V)⟩ hℓ
      (by filter_upwards [hJ] with i hi using contDiffOn_adaptedNormalExtension hU hγ hi hγΩ)
      (contDiffOn_adaptedNormalExtension hU hγ hJ₀ hγΩ)
      (fun p hp ↦ tendstoContDiffAt_adaptedNormalExtension hU hΩ hγ hγΩ hJ hJ₀ hp.1
        (hconv _ hp.1)) hinv
  rw [adaptedNormalExtension_zero] at hx₀T
  refine ⟨e₀, e, T ∩ Ω, hT.inter hΩ, ⟨hx₀T, hγΩ hx₀⟩, inter_subset_right, he₀, hx₀s, hs,
    inter_subset_left.trans hT₀, hc₀, ?_, fun y hy ↦ hlim y hy.1⟩
  filter_upwards [hev] with i ⟨hei, hes, hiT, hic⟩
  exact ⟨hei, hes, inter_subset_left.trans hiT, hic⟩

end TauCeti
