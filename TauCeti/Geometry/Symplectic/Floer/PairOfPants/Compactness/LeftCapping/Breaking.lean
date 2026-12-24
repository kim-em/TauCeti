/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer cylinders breaking off along the ends of the left capping family

The pair-of-pants product is unital on the left because gluing the negative PSS plane of $`H_0` into
the input end at $`0` of the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` gives a cylinder
whose counts compare with continuation maps. The comparison runs along the input-exchange family
capped at $`0`: the data $`K_{L,c}` given by {name}`TauCeti.Floer.cappedExchangePerturbation`
applied to $`H`, $`L` and $`c`, $`0 \le c \le 1`, with neck length $`L > 2`, on the capped domain
$`S_1 = \mathbb{C} \setminus \{1\}`. This domain has two ends, the input end at $`1` and the output
end recentred at $`c`. Beyond the height $`L` of the input end at $`1`, every member of the family
is the cylindrical datum $`H_1(t) dt`, whatever $`L` and $`c`
({name}`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm`). Solutions of the family
with bounded energy converge off finitely many bubbling points to a solution with an asymptotic
orbit at each end
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.LimitOrbit`).
Energy may also escape along an end, where a Floer cylinder breaks off. This file finds it along
both ends.

* *The input end at $`1`.* Read the input end at $`1` in its end chart $`\varphi_1(s, t)`
  ({name}`TauCeti.Floer.endChart`), in which $`s \to \infty` along the end. Its whole image lies in
  $`S_1`, since the chart never takes the value $`1` of the centre of the end
  ({name}`TauCeti.Floer.equivRealProdCLM_symm_endChart_ne_endCenter`). So the reading
  $`w_k = u_k \circ \varphi_1` of a smooth solution $`u_k` on $`S_1` is smooth on the whole
  cylinder, of period one in $`t`. Beyond the height $`\max T_0 \Lambda`, where $`L_k \le \Lambda`
  and the structures are end structures $`J_1(t)` beyond $`T_0`, the reading solves the Floer
  equation of the cylindrical datum $`H_1(t) dt` for the structures $`J_1(t)`, and its energy over
  the half-strip beyond that height is at most the energy of $`u_k`. On this end of sign $`+1` the
  positive end chart $`\varphi'_1` is $`\varphi_1`
  ({name}`TauCeti.Floer.positiveEndChart_of_endSign_eq_one`), so the breaking of Floer cylinders
  along an end where the data are cylindrical,
  {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking`, applies to the
  readings beyond $`\max T_0 \Lambda`, with a threshold $`\delta` that depends only on the end data,
  not on the neck lengths or the parameters.
* *The output end recentred at $`c`.* Read the output end through its end chart moved by $`c`,
  $`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c, 0)`, in which $`s \to \infty` along the end. This
  reading meets the puncture $`1` for small $`s`, but its part $`s > 0` lies in $`S_1`
  ({name}`TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one`). Beyond the height
  $`2`, every member of the family with $`L \ge 2` is $`H_{\infty}(t) dt` there, whatever $`L` and
  $`c` ({name}`TauCeti.Floer.cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm`).
  In the positive end chart $`\zeta \mapsto \varphi_{\infty}(-\zeta)` moved by $`c`, in which the
  output end is a positive end, the reading of a solution $`u_k` with structures $`J_{\infty}(t)`
  beyond the height $`T_0` is therefore a Floer half-cylinder of the reversed Hamiltonian
  $`-H_{\infty}(-t)` and the structures $`J_{\infty}(-t)` beyond the height $`\max T_0 2`, with
  energy at most that of $`u_k`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart)}`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). The breaking of Floer
  half-cylinders smooth on a half-cylinder,
  {module}`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`, applies to these readings,
  again with a threshold $`\delta` independent of the neck lengths and the parameters.

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange`:
  for smooth solutions of the left capping family with neck lengths $`2 < L_k \le \Lambda`,
  parameters $`0 \le c_k \le 1` and energy at most $`E_0`, and heights $`R_k \to \infty`, a
  subsequence of the translated readings $`u_k(\varphi_1(z + (R_k, 0)))` converges in $`C^1`, off
  the translates $`Z + (0, n)` of a finite set $`Z` of the strip with $`\#Z \cdot \delta \le E_0`,
  to a $`C^1` Floer cylinder of $`H_1(t) dt` and $`J_1(t)` of energy at most $`E_0`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_one_cappedExchange)}`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_one_cappedExchange`:
  when moreover the one-periodic orbits of $`H_1` are nondegenerate, the limit cylinder runs from an
  orbit $`x_-` at $`s \to -\infty` to an orbit $`x_+` at $`s \to \infty`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_cappedExchange)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_cappedExchange`:
  for smooth solutions of the left capping family with neck lengths $`L_k \ge 2`, parameters
  $`0 \le c_k \le 1` and energy at most $`E_0`, and heights $`R_k \to \infty`, a subsequence of the
  translated readings $`u_k(\varphi_{\infty}(-(z + (R_k, 0))) + (c_k, 0))` of the recentred output
  end converges in $`C^1`, off the translates $`Z + (0, n)` of a finite set $`Z` of the strip with
  $`\#Z \cdot \delta \le E_0`, to a $`C^1` Floer cylinder of $`-H_{\infty}(-t) dt` and
  $`J_{\infty}(-t)` of energy at most $`E_0`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_cappedExchange)}`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_cappedExchange`:
  when moreover the one-periodic orbits of $`-H_{\infty}(-t)` are nondegenerate, the limit cylinder
  runs from an orbit $`x_-` at $`s \to -\infty` to an orbit $`x_+` at $`s \to \infty`.

Reflected back, $`w \mapsto v(-w)` is a Floer cylinder of $`H_{\infty}` and $`J_{\infty}(t)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection")}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`),
and the orbits of $`-H_{\infty}(-t)`, run backwards, are those of $`H_{\infty}`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

These are the first broken levels along the two ends. The selection of the heights of all levels
with no loss of energy and the bubbles at the points of $`Z` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- The end chart of the end at $`1` never takes the value $`1`, so it maps into
$`S_1 = \mathbb{C} \setminus \{1\}`. -/
private theorem equivRealProdCLM_symm_endChart_one_ne_one (ζ : ℝ × ℝ) :
    equivRealProdCLM.symm (endChart one ζ) ≠ 1 := by
  simpa only [endCenter_one] using equivRealProdCLM_symm_endChart_ne_endCenter one ζ

/-- *The translated input ends of solutions of the left capping family in a closed manifold converge
in $`C^1` to a Floer cylinder of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a
closed manifold {lean}`M`, let {lean}`H` be Hamiltonians with $`H_1` of period one and $`C^3`, and
let $`K_{L,c}` be the member $`c` of the input-exchange family capped at $`0`, with neck length
$`L`, on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}`. Let $`J_1(t)` be end structures on
the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the charts of
{lean}`M`, and let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the
Whitney embedding. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be
smooth maps on $`S_1` solving the Floer equation of $`K_{L_k,c_k}` there for structures $`J_k`, with
$`2 < L_k \le \Lambda` and $`0 \le c_k \le 1`, where beyond the height $`T_0` of the input end at
$`1` the structures $`J_k` are the end structures $`J_1(t)`, and with energy over $`S_1` at most
$`E_0 \ge 0`. Let $`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`, a finite
set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map $`v`
of period one in $`t` such that, along $`\varphi`, for the translated ends
$`v_k(z) = u_k(\varphi_1(z + (R_k, 0)))` in the end chart and writing {lean}`G` for the complement
of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the datum
  $`H_1(t) dt`;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J_1(t, v) (\partial_t v - X_{H_1(t)}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃Λ T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 < L k) → (∀ k, L k ≤ Λ) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H one w.2)
          (fun w ↦ u (φ n) (endChart one (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart one (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (endChart one (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (endChart one (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y ≤
          E₀ := by
  -- Breaking along the end at `1`, of sign `+1`, whose positive end chart and Hamiltonian are
  -- `φ_1` and `H_1`.
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart hω hH
      hHs hJq hJqt hJqp he he_inj
  rw [positiveEndChart_of_endSign_eq_one endSign_one,
    positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at h1
  refine ⟨δ, hδ, fun Λ T₀ L c u J R E₀ hL2 hLΛ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ Λ` the data are `H_1(t) dt` and the structures `J_1(t)`, and `φ_1` maps into
  -- `S₁`.
  exact h1 (fun k w x hw ↦ cappedExchangePerturbation_eq_smul_endAngularForm_one
      (by linarith [hL2 k]) (hc₀ k) (hc₁ k)
      (by linarith [hL2 k, hLΛ k, le_max_right T₀ Λ]) x)
    (fun k s t x hs ↦ hJe k s t x ((le_max_left T₀ Λ).trans hs))
    (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    equivRealProdCLM_symm_endChart_one_ne_one hR hu hfl hE0 hE

/-- *The translated input ends of solutions of the left capping family in a closed manifold converge
to a Floer cylinder between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange`,
let moreover $`H_1` be $`C^4`, the end structures $`J_1(t)` be $`C^3` in the charts of {lean}`M`,
{lean}`e` have injective differential into a finite-dimensional space, and let every one-periodic
orbit of $`H_1` be nondegenerate. There is a threshold $`\delta > 0` with the following property.
Let $`u_k` be smooth solutions on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}` of the Floer
equation of $`K_{L_k,c_k}` for structures $`J_k`, with $`2 < L_k \le \Lambda` and
$`0 \le c_k \le 1`, equal to $`J_1(t)` beyond the height $`T_0` of the input end at $`1`, and with
energy over $`S_1` at most $`E_0 \ge 0`, and let $`R_k \to \infty` be heights. Then there are a
subsequence $`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`, $`C^1` off the translates
$`Z + (0, n)` of $`Z` and solving there the Floer equation of $`H_1(t) dt` and $`J_1(t)`, whose
energy density is integrable over the strip with integral at most $`E_0`, such that the translated
ends $`u_{\varphi n}(\varphi_1(z + (R_{\varphi n}, 0)))` converge to $`v` off the translates of
$`Z`, locally uniformly after applying {lean}`e`, and the loops of $`v` converge uniformly after
applying {lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit $`x_-` of $`H_1` as
$`s \to -\infty` and to a one-periodic orbit $`x_+` of $`H_1` as $`s \to \infty`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_one_cappedExchange
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃Λ T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 < L k) → (∀ k, L k ≤ Λ) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart one (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y ≤
          E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking along the end at `1`, of sign `+1`, whose positive end chart and Hamiltonian are
  -- `φ_1` and `H_1`.
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart hω hH
      hHs hJq hJqt hJqp he he_inj hde
      (by rwa [positiveEndHamiltonian_of_endSign_eq_one H endSign_one])
  rw [positiveEndChart_of_endSign_eq_one endSign_one,
    positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at h1
  refine ⟨δ, hδ, fun Λ T₀ L c u J R E₀ hL2 hLΛ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ Λ` the data are `H_1(t) dt` and the structures `J_1(t)`, and `φ_1` maps into
  -- `S₁`.
  exact h1 (fun k w x hw ↦ cappedExchangePerturbation_eq_smul_endAngularForm_one
      (by linarith [hL2 k]) (hc₀ k) (hc₁ k)
      (by linarith [hL2 k, hLΛ k, le_max_right T₀ Λ]) x)
    (fun k s t x hs ↦ hJe k s t x ((le_max_left T₀ Λ).trans hs))
    (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    equivRealProdCLM_symm_endChart_one_ne_one hR hu hfl hE0 hE

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### The output end recentred at the parameter

The results of this section read solutions through a moved end chart
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart)}`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`).
-/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] in
/-- *The recentred output end of the left capping family as an end read through an affine map.* For
the member $`K_{L,c}`, $`L \ge 2`, $`0 \le c \le 1`, of the left capping family, read through the
translation $`w \mapsto c + 1 w` in the positive end chart of the output end: beyond the height
{lean}`max T₀ 2` the datum is $`H_{\infty}(t) dt`, structures equal to $`J_{\infty}(t)` beyond
{lean}`T₀` in the chart $`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c, 0)` are the end structures
$`J_{\infty}(-t)`, with the time reversed by the positive end chart, and the end lies in
$`S_1 = \mathbb{C} \setminus \{1\}`. These are the hypotheses on the data of the results along ends
read through affine maps, such as
{name}`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`.
-/
theorem
    cappedExchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem
    {T₀ L c : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c, 0)) x = Jq t x) :
    (∀ w x, max T₀ 2 ≤ inf.endSign * (inf.endCoord w).re →
      (cappedExchangePerturbation H L c (c + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H inf (inf.endCoord w).im x • inf.endAngularForm w) ∧
      (∀ s t x, max T₀ 2 ≤ s →
        J (realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart inf (s, t))) x = Jq (-t) x) ∧
      ∀ ζ : ℝ × ℝ, max T₀ 2 < ζ.1 →
        realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart inf ζ) ∈
          {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} := by
  refine ⟨fun w x hw ↦ cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hL hc₀
    hc₁ w x ((le_max_right T₀ 2).trans hw), fun s t x hs ↦ ?_, fun ζ hζ ↦ ?_⟩
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf, Prod.neg_mk] using
      hJe s (-t) x ((le_max_left T₀ 2).trans hs)
  · rw [TauCeti.Complex.realChart_ofReal_add_one_mul]
    exact equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁
      (two_pos.trans_le ((le_max_right T₀ 2).trans hζ.le))

omit [I.Boundaryless] [CompactSpace M] in
/-- *The recentred output end of a solution of the left capping family is a Floer half-cylinder.*
Let $`L \ge 2` and $`0 \le c \le 1`, and let {lean}`u` be a $`C^n` solution, $`n \ge 1`, of the
Floer equation for $`K_{L,c}` and $`J(z, x)` on $`S_1 = \mathbb{C} \setminus \{1\}`, of energy at
most $`E_0 \ge 0` there, where {lean}`J` is the structure $`J_{\infty}(t, x)`, tamed by {lean}`ω`,
beyond {lean}`T₀` on the output end read through $`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c, 0)`.
Then $`v(z) = u(\varphi_{\infty}(-z) + (c, 0))` is $`C^n` on $`s > \max T_0 2` and of period one in
$`t`, and it solves the Floer equation for the reversed Hamiltonian $`-H_{\infty}(-t)` and the
structures $`J_{\infty}(-t)` on $`s \ge \max T_0 2 + 1`, with integrable energy density over the
half-strip $`[\max T_0 2 + 1, \infty) \times [0, 1)` and energy at most {lean}`E₀` there. -/
private theorem floer_and_setIntegral_le_endChart_inf_cappedExchange (hω : ω.IsNondegenerate)
    (hH : Periodic (H inf) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (H inf)))
    {L c T₀ : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c, 0)) x = Jq t x)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) u
          z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E₀) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z ↦ u (endChart inf (-z) + (c, 0)))
        (Ioi (max T₀ 2) ×ˢ univ) ∧
      (∀ s t, u (endChart inf (-(s, t + 1)) + (c, 0)) = u (endChart inf (-(s, t)) + (c, 0))) ∧
      (∀ z, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (-z.2) (u (endChart inf (-z) + (c, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
          (fun z ↦ u (endChart inf (-z) + (c, 0))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u (endChart inf (-z) + (c, 0)))) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ -H inf (-w.2) x) (fun z ↦ u (endChart inf (-z) + (c, 0))) z ≤ E₀ := by
  have hk :=
    cappedExchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem
      (H := H) hL hc₀ hc₁ hJe
  have hend := hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart
    (K := cappedExchangePerturbation H L c) (q := inf) (c := c) (a := 1) one_ne_zero
    (T := max T₀ 2) hk.1 hH hHs (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    hk.2.2 hn hu (Jq := fun t ↦ Jq (-t)) hk.2.1 (fun t x ↦ hJt (-t) x) hfl hE0 hE
    (b := max T₀ 2 + 1) (lt_add_one _)
  rwa [comp_realChart_ofReal_add_one_mul_comp_positiveEndChart_inf,
    positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf] at hend

/-- *The translated recentred output ends of solutions of the left capping family in a closed
manifold converge in $`C^1` to a Floer cylinder of finite energy.* Let {lean}`ω` be a nondegenerate
two-form on a closed manifold {lean}`M`, let {lean}`H` be Hamiltonians with $`H_{\infty}` of period
one and $`C^3`, and let $`K_{L,c}` be the member $`c` of the input-exchange family capped at $`0`,
with neck length $`L`, on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}`. Let
$`J_{\infty}(t)` be end structures on the tangent spaces of {lean}`M`, of period one, tamed by
{lean}`ω` and $`C^2` in the charts of {lean}`M`, and let $`e : M \to F` be an injective $`C^1` map
into a normed space, such as the Whitney embedding. There is a threshold $`\delta > 0` with the
following property. Let $`u_k` be smooth maps on $`S_1` solving the Floer equation of $`K_{L_k,c_k}`
there for structures $`J_k`, with $`L_k \ge 2` and $`0 \le c_k \le 1`, where beyond the height
$`T_0` of the output end, read through $`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c_k, 0)`, the
structures $`J_k` are the end structures $`J_{\infty}(t)`, and with energy over $`S_1` at most
$`E_0 \ge 0`. Let $`R_k \to \infty` be heights. Read the output end in the positive end chart
$`\zeta \mapsto \varphi_{\infty}(-\zeta)` moved by $`c_k`, through the translates
$`v_k(z) = u_k(\varphi_{\infty}(-(z + (R_k, 0))) + (c_k, 0))`. Then there are a subsequence
$`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t` such that, along $`\varphi`,
writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the reversed
  datum $`-H_{\infty}(-t) dt`;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation for the reversed Hamiltonian $`-H_{\infty}(-t)` and the structures
  $`J_{\infty}(-t)` on {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`.

Reflected back, $`w \mapsto v(-w)` is a Floer cylinder of $`H_{\infty}` and $`J_{\infty}(t)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection")}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`).
-/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 ≤ L k) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
          (fun w ↦ u (φ n) (endChart inf (-(w + (R (φ n), 0))) + (c (φ n), 0))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart inf (-(w + (R (φ n), 0))) + (c (φ n), 0))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (endChart inf (-(z + (R (φ n), 0))) + (c (φ n), 0))) atTop
            (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (endChart inf (-(w + (R (φ n), 0))) + (c (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v y ≤ E₀ := by
  -- Breaking of Floer half-cylinders of the reversed end data `-H_∞(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    (H := fun t x ↦ -H inf (-t) x) (J := fun t ↦ Jq (-t))
    (hHs.comp ((contDiff_neg.contMDiff (n := 3)).prodMap contMDiff_id)).neg
    (hH.comp_neg.comp Neg.neg) (fun α ↦ contDiffOn_almostComplexInChartAt_comp
      (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt _ x) hJqp.comp_neg he he_inj
  refine ⟨δ, hδ, fun T₀ L c u J R E₀ hL hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Read in the positive end chart of `∞` moved by `cₖ`, every `uₖ` is a Floer half-cylinder of
  -- the reversed end data beyond `max T₀ 2`.
  have hend (k : ℕ) := floer_and_setIntegral_le_endChart_inf_cappedExchange hω hH
    (hHs.of_le (by norm_num)) (hL k) (hc₀ k) (hc₁ k) (hJe k) hJqt (by simp) (hu k)
    (fun z hz ↦ hfl k z hz) hE0 (hE k)
  exact h hR (lt_add_one (max T₀ 2)) (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1)
    (fun k ↦ (hend k).2.2.1) (fun k ↦ (hend k).2.2.2.1) fun k ↦ (hend k).2.2.2.2

/-- *The translated recentred output ends of solutions of the left capping family in a closed
manifold converge to a Floer cylinder between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_cappedExchange`,
let moreover $`H_{\infty}` be $`C^4`, the end structures $`J_{\infty}(t)` be $`C^3` in the charts of
{lean}`M`, {lean}`e` have injective differential into a finite-dimensional space, and let every
one-periodic orbit of the reversed Hamiltonian $`-H_{\infty}(-t)` be nondegenerate. There is a
threshold $`\delta > 0` with the following property. Let $`u_k` be smooth solutions on the capped
domain $`S_1 = \mathbb{C} \setminus \{1\}` of the Floer equation of $`K_{L_k,c_k}` for structures
$`J_k`, with $`L_k \ge 2` and $`0 \le c_k \le 1`, equal to $`J_{\infty}(t)` beyond the height $`T_0`
of the output end read through $`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c_k, 0)`, and with energy
over $`S_1` at most $`E_0 \ge 0`, and let $`R_k \to \infty` be heights. Then there are a subsequence
$`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`, $`C^1` off the translates
$`Z + (0, n)` of $`Z` and solving there the Floer equation of $`-H_{\infty}(-t) dt` and
$`J_{\infty}(-t)`, whose energy density is integrable over the strip with integral at most $`E_0`,
such that the translated ends
$`u_{\varphi n}(\varphi_{\infty}(-(z + (R_{\varphi n}, 0))) + (c_{\varphi n}, 0))` converge to $`v`
off the translates of $`Z`, locally uniformly after applying {lean}`e`, and the loops of $`v`
converge uniformly after applying {lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit
$`x_-` of $`-H_{\infty}(-t)` as $`s \to -\infty` and to a one-periodic orbit $`x_+` of
$`-H_{\infty}(-t)` as $`s \to \infty`. Run backwards, these are orbits of $`H_{\infty}`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).
-/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_cappedExchange
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 ≤ L k) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart inf (-(w + (R (φ n), 0))) + (c (φ n), 0))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders of the reversed end data `-H_∞(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    (H := fun t x ↦ -H inf (-t) x) (J := fun t ↦ Jq (-t))
    (hHs.comp ((contDiff_neg.contMDiff (n := 4)).prodMap contMDiff_id)).neg
    (hH.comp_neg.comp Neg.neg) (fun α ↦ contDiffOn_almostComplexInChartAt_comp
      (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt _ x) hJqp.comp_neg he he_inj hde hnd
  refine ⟨δ, hδ, fun T₀ L c u J R E₀ hL hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Read in the positive end chart of `∞` moved by `cₖ`, every `uₖ` is a Floer half-cylinder of
  -- the reversed end data beyond `max T₀ 2`.
  have hend (k : ℕ) := floer_and_setIntegral_le_endChart_inf_cappedExchange hω hH
    (hHs.of_le (by norm_num)) (hL k) (hc₀ k) (hc₁ k) (hJe k) hJqt (by simp) (hu k)
    (fun z hz ↦ hfl k z hz) hE0 (hE k)
  exact h hR (lt_add_one (max T₀ 2)) (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1)
    (fun k ↦ (hend k).2.2.1) (fun k ↦ (hend k).2.2.2.1) fun k ↦ (hend k).2.2.2.2

end TauCeti.SmoothTwoForm.IsNondegenerate
