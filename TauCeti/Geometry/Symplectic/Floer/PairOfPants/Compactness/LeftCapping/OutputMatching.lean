/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Breaking
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import scripts.DocRoles

set_option doc.verso true

/-!
# Matching the levels along the recentred output end of the left capping family

The pair-of-pants product is unital on the left because gluing the negative PSS plane of $`H_0` into
the input end at $`0` of the pair of pants gives a cylinder whose counts compare with continuation
maps. The comparison runs along the input-exchange family capped at $`0`, the data $`K_{L,c}` =
{name}`TauCeti.Floer.cappedExchangePerturbation` applied to $`H`, $`L` and $`c`, $`0 \le c \le 1`,
on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}`, whose output end is recentred at $`c`. Let
$`u_k` be solutions of this family in a closed manifold $`M`, for neck lengths $`L_k \ge 2` and
parameters $`0 \le c_k \le 1`, with structures that are the end structures $`J_{\infty}(t)` beyond a
common height $`T_0` of the output end. Read the output end in the positive end chart
$`\zeta \mapsto \varphi_{\infty}(-\zeta)` of $`\infty` moved by $`c_k`, through the readings
$`w_k(z) = u_k(\varphi_{\infty}(-z) + (c_k, 0))`. For energies bounded by a common $`E_0`, along a
subsequence, Gromov–Floer compactness gives a limit of the $`w_k` far out on the end and, at heights
$`R_k \to \infty`, a level $`g`, the limit of the translated readings $`w_k(z + (R_k, 0))`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_cappedExchange)}`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_cappedExchange`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). For the limit configuration to be a
broken solution, these levels must be joined at orbits. This file proves the matching conditions
along the recentred output end, in the same namespace, assuming that every one-periodic orbit of
$`-H_{\infty}(-t)` is nondegenerate. The limit along the end is any map $`v` of the half-strip to
which the readings converge, such as $`z \mapsto u(\varphi_{\infty}(-z) + (c, 0))` for a limit $`u`
of the solutions on $`S_1` and the limit $`c` of the parameters.

* *The first level starts at the end orbit of the limit.* If no energy is lost along the neck
  between the limit and the level, that is, over $`(\rho, R_k - \rho) \times [0, 1]` for large
  $`\rho`, and the loops of $`v` converge to an orbit $`x` as $`s \to \infty`, then the loops of
  $`g` converge to $`x` as $`s \to -\infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange)}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange`);
  conversely, if the loops of $`g` converge to $`x` as $`s \to -\infty`, then so do the loops of
  $`v` as $`s \to \infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_endChart_inf_cappedExchange_of_tendstoUniformlyOn_atBot)}`tendstoUniformlyOn_endChart_inf_cappedExchange_of_tendstoUniformlyOn_atBot`).
* *The last level ends at the end orbit of the solutions.* If every $`w_k` converges to the same
  orbit $`x` as $`s \to \infty`, and no energy is lost beyond the level, over
  $`(R_k + \rho, \infty) \times [0, 1]` for large $`\rho`, then the loops of $`g` converge to $`x`
  as $`s \to \infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_inf_cappedExchange)}`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_inf_cappedExchange`).
* *Without breaking the limit keeps the end orbit.* If every $`w_k` converges to the same orbit $`x`
  as $`s \to \infty`, and no energy is lost along the whole end, over
  $`(\rho, \infty) \times [0, 1]` for large $`\rho`, then the loops of $`v` converge to $`x` as
  $`s \to \infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_endChart_inf_cappedExchange_of_forall_tendstoUniformlyOn)}`tendstoUniformlyOn_endChart_inf_cappedExchange_of_forall_tendstoUniformlyOn`).

Convergence is uniform in $`t \in [0, 1]` after applying an injective immersion $`e : M \to F` into
a finite-dimensional normed space, such as a Whitney embedding, and the convergence of the readings
to $`v` and to $`g` is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. No bound on the energy of the
solutions is assumed. These are the matching conditions along an end read through affine maps
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart)}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart`
and its companions in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`), applied to the
translations $`w \mapsto c_k + 1 w` of the positive end chart of $`\infty`: beyond the height
$`\max T_0 2` these carry the end data $`H_{\infty}(t) dt` and $`J_{\infty}(-t)`, the time reversed
by the positive end chart. They are stated in the reversed frame of the positive end chart; run
backwards, the orbits of $`-H_{\infty}(-t)` are those of $`H_{\infty}`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The first level of the output end -/

/-- *The first level along the recentred output end of the left capping family starts at the end
orbit of the limit.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let
$`H_{\infty}` be $`C^3` and of period one, with every one-periodic orbit of the reversed Hamiltonian
$`-H_{\infty}(-t)` nondegenerate, and let $`J_{\infty}(t)` be structures on the tangent spaces of
{lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`. Let
$`e : M \to F` be an injective $`C^1` map with injective differential into a finite-dimensional
normed space.

Let $`u_k` be $`C^3` solutions on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}` of the Floer
equation of the left capping data $`K_{L_k,c_k}`, $`L_k \ge 2`, $`0 \le c_k \le 1`, for structures
$`J_k` which are $`J_{\infty}(t)` beyond the height {lean}`T₀` of the output end read through
$`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c_k, 0)`, and write
$`w_k(z) = u_k(\varphi_{\infty}(-z) + (c_k, 0))`. No bound on the energy of the $`u_k` is assumed.
Let $`R_k \to \infty`, and suppose that no energy is lost along the necks between the heights
$`\rho` and $`R_k - \rho` of the end: for every $`\delta > 0` there is $`\rho` such that the energy
of $`w_k` for the datum $`-H_{\infty}(-t) dt` over $`(\rho, R_k - \rho) \times [0, 1]` is eventually
less than $`\delta`. Let $`e(w_k(s, t)) \to e(v(s, t))` for all large $`s`, and
$`e(w_k(s + R_k, t)) \to e(g(s, t))` for all $`s` close enough to $`-\infty`, for $`t \in [0, 1]`.
If the loops of {lean}`v` converge uniformly to $`e \circ x` as $`s \to \infty`, then the loops of
the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to -\infty`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 ≤ L k) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s + R k, t)) + (c k, 0)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- Beyond `max T₀ 2` the output end, read through `w ↦ cₖ + 1 w` in its positive end chart
  -- `ζ ↦ φ_∞(-ζ)`, carries the end data `-H_∞(-t) dt` and `J_∞(-t)`.
  have hk (k : ℕ) :=
    cappedExchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem
      (H := H) (hL k) (hc₀ k) (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun k ↦ (hk k).2.2) hu hfl hR
    ?_ ?_ ?_ hvx
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf,
      positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hv
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hg

/-- *The limit along the recentred output end of the left capping family ends at the start of the
first level.* Under the hypotheses of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange`, if the loops of
the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to -\infty`, then the loops of the
limit {lean}`v` along the end converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_endChart_inf_cappedExchange_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 ≤ L k) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s + R k, t)) + (c k, 0)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the output end, read through `w ↦ cₖ + 1 w` in its positive end chart
  -- `ζ ↦ φ_∞(-ζ)`, carries the end data `-H_∞(-t) dt` and `J_∞(-t)`.
  have hk (k : ℕ) :=
    cappedExchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem
      (H := H) (hL k) (hc₀ k) (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_tendstoUniformlyOn_atBot
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun k ↦ (hk k).2.2) hu hfl hR
    ?_ ?_ ?_ hgx
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf,
      positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hv
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hg

/-! ### The end orbit of the solutions -/

/-- *The last level along the recentred output end of the left capping family ends at the end orbit
of the solutions.* Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange`, let $`u_k` be
$`C^3` solutions of the left capping family, with readings
$`w_k(z) = u_k(\varphi_{\infty}(-z) + (c_k, 0))` of the output end whose loops all converge
uniformly to $`e \circ x` as $`s \to \infty`. Let $`R_k \to \infty`, and suppose that no energy is
lost beyond the heights $`R_k`: for every $`\delta > 0` there is $`\rho` such that the energy of
$`w_k` over $`(R_k + \rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If
$`e(w_k(s + R_k, t)) \to e(g(s, t))` for all large $`s` and $`t \in [0, 1]`, then the loops of the
level {lean}`g` converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_inf_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 ≤ L k) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s + R k, t)) + (c k, 0)))) atTop
        (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the output end, read through `w ↦ cₖ + 1 w` in its positive end chart
  -- `ζ ↦ φ_∞(-ζ)`, carries the end data `-H_∞(-t) dt` and `J_∞(-t)`.
  have hk (k : ℕ) :=
    cappedExchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem
      (H := H) (hL k) (hc₀ k) (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun k ↦ (hk k).2.2) hu hfl
    ?_ hR ?_ ?_
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hux
  · simpa only [comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf,
      positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hg

/-- *Without breaking along the recentred output end of the left capping family, the limit keeps the
end orbit.* Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_cappedExchange`, let $`u_k` be
$`C^3` solutions of the left capping family, with readings
$`w_k(z) = u_k(\varphi_{\infty}(-z) + (c_k, 0))` of the output end whose loops all converge
uniformly to $`e \circ x` as $`s \to \infty`. Suppose that no energy is lost along the end: for
every $`\delta > 0` there is $`\rho` such that the energy of $`w_k` over
$`(\rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If $`e(w_k(s, t)) \to e(v(s, t))`
for all large $`s` and $`t \in [0, 1]`, then the loops of the limit {lean}`v` along the end converge
uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_endChart_inf_cappedExchange_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {L c : ℕ → ℝ} (hL : ∀ k, 2 ≤ L k) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) atTop
        (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the output end, read through `w ↦ cₖ + 1 w` in its positive end chart
  -- `ζ ↦ φ_∞(-ζ)`, carries the end data `-H_∞(-t) dt` and `J_∞(-t)`.
  have hk (k : ℕ) :=
    cappedExchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem
      (H := H) (hL k) (hc₀ k) (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_forall_tendstoUniformlyOn
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun k ↦ (hk k).2.2) hu hfl
    ?_ ?_ ?_
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hux
  · simpa only [comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf,
      positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hv

end TauCeti.SmoothTwoForm.IsNondegenerate
