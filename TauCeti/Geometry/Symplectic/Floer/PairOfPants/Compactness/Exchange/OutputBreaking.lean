/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer cylinders breaking off along the output end of the input-exchange family

Graded commutativity of the pair-of-pants product runs through the input-exchange family of Floer
data on $`S = \mathbb{C} \setminus \{0, 1\}`: the perturbations $`K_c` =
{name}`TauCeti.Floer.exchangePerturbation` $`H` $`c`, $`0 \le c \le 1`, whose output end is the end
of $`\infty` recentred at the parameter $`c`, with end lift $`z \mapsto c + \varphi_{\infty}(z)`.
Solutions of the family with bounded energy converge off finitely many bubbling points to a solution
with an asymptotic orbit at each end
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.LimitOrbit`).
Energy may also escape along an end, where a Floer cylinder breaks off. This file finds it along the
output end, which moves with the parameter.

Read the output end through its end chart moved by $`c`,
$`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c, 0)`, in which $`s \to \infty` along the end. Beyond
the height $`2`, every member of the family, read through the translation $`w \mapsto c + 1 w`, is
$`H_{\infty}(t) dt` on the output end
({name}`TauCeti.Floer.exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm`). For small $`s`
the moved end chart may meet the punctures $`0` and $`1`, but its part $`s \ge 1` lies in $`S` for
$`0 \le c \le 1` ({name}`TauCeti.Floer.positiveEndChart_inf_add_mem_thricePuncturedSphereReal`). So
the breaking of Floer cylinders along ends read through affine maps
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`) applies in the positive end chart
$`\zeta \mapsto \varphi_{\infty}(-\zeta)` of the output end, an end of sign $`-1`
({name}`TauCeti.ThricePuncturedSphere.Puncture.endSign_inf`), whose end data are the reversed
Hamiltonian $`-H_{\infty}(-t)` and the structures $`J_{\infty}(-t)`
({name}`TauCeti.Floer.positiveEndHamiltonian_of_endSign_eq_neg_one`). The threshold $`\delta`
depends only on the end data, not on the parameters.

## Main results

Both in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_exchange)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_exchange`:
  for smooth solutions of the input-exchange family with parameters $`0 \le c_k \le 1` and energy at
  most $`E_0`, and heights $`R_k \to \infty`, a subsequence of the translated readings
  $`u_k(\varphi_{\infty}(-(z + (R_k, 0))) + (c_k, 0))` of the recentred output end converges in
  $`C^1`, off the translates $`Z + (0, n)` of a finite set $`Z` of the strip with
  $`\#Z \cdot \delta \le E_0`, to a $`C^1` Floer cylinder of $`-H_{\infty}(-t) dt` and
  $`J_{\infty}(-t)` of energy at most $`E_0`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_exchange)}`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_exchange`:
  when moreover the one-periodic orbits of $`-H_{\infty}(-t)` are nondegenerate, the limit cylinder
  runs from an orbit $`x_-` at $`s \to -\infty` to an orbit $`x_+` at $`s \to \infty`.

Reflected back, $`w \mapsto v(-w)` is a Floer cylinder of $`H_{\infty}` and $`J_{\infty}(t)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection")}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`),
and the orbits of $`-H_{\infty}(-t)`, run backwards, are those of $`H_{\infty}`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

These are the first broken levels along the output end. The selection of the heights of all levels
with no loss of energy and the bubbles at the points of $`Z` are not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer
open TauCeti.Complex (realChart realChart_ofReal_add_one_mul)

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] in
/-- *The output end of the input-exchange family as an end read through an affine map.* For the
member $`c \in [0, 1]` of the input-exchange family, read through the translation
$`w \mapsto c + 1 w` in the positive end chart of the output end: beyond the height
{lean}`max T₀ 2`, the datum is $`H_{\infty}(t) dt`, structures equal to $`J_{\infty}(t)` beyond
{lean}`T₀` in the chart $`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c, 0)` are the end structures
$`J_{\infty}(-t)`, with the time reversed by the positive end chart, and the end lies in $`S`. These
are the hypotheses on the data of the results along ends read through affine maps, such as
{name}`exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart`. -/
theorem exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem
    {T₀ c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c, 0)) x = Jq t x) :
    (∀ w x, max T₀ 2 ≤ inf.endSign * (inf.endCoord w).re →
      (exchangePerturbation H c (c + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H inf (inf.endCoord w).im x • inf.endAngularForm w) ∧
      (∀ s t x, max T₀ 2 ≤ s →
        J (realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart inf (s, t))) x = Jq (-t) x) ∧
      ∀ ζ : ℝ × ℝ, max T₀ 2 < ζ.1 →
        realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart inf ζ) ∈
          thricePuncturedSphereReal := by
  refine ⟨fun w x hw ↦ exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hc₀ hc₁ w x
    ((le_max_right T₀ 2).trans hw), fun s t x hs ↦ ?_, fun ζ hζ ↦ ?_⟩
  · simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf, Prod.neg_mk] using
      hJe s (-t) x ((le_max_left T₀ 2).trans hs)
  · rw [realChart_ofReal_add_one_mul]
    exact positiveEndChart_inf_add_mem_thricePuncturedSphereReal (abs_le.2 ⟨by linarith, hc₁⟩)
      (zero_lt_two.trans_le ((le_max_right T₀ 2).trans hζ.le))

/-- *The translated recentred output ends of solutions of the input-exchange family in a closed
manifold converge in $`C^1` to a Floer cylinder of finite energy.* Let {lean}`ω` be a nondegenerate
two-form on a closed manifold {lean}`M`, let {lean}`H` be Hamiltonians with $`H_{\infty}` of period
one and $`C^3`, and let $`K_c` = {name}`TauCeti.Floer.exchangePerturbation` $`H` $`c` be the
input-exchange family on $`S = \mathbb{C} \setminus \{0, 1\}`. Let $`J_{\infty}(t)` be end
structures on the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the
charts of {lean}`M`, and let $`e : M \to F` be an injective $`C^1` map into a normed space, such as
the Whitney embedding. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be
smooth maps on $`S` solving the Floer equation of $`K_{c_k}` there for structures $`J_k`, with
$`0 \le c_k \le 1`, where beyond the height $`T_0` of the output end, read through
$`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c_k, 0)`, the structures $`J_k` are the end structures
$`J_{\infty}(t)`, and with energy over $`S` at most $`E_0 \ge 0`. Let $`R_k \to \infty` be heights.
Read the output end in the positive end chart $`\zeta \mapsto \varphi_{\infty}(-\zeta)` moved by
$`c_k`, through the translates $`v_k(z) = u_k(\varphi_{\infty}(-(z + (R_k, 0))) + (c_k, 0))`. Then
there are a subsequence $`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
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
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_exchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ ENNReal.ofReal E₀) →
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
  -- Breaking along the output end read through the translations `w ↦ cₖ + 1 w`, in its positive
  -- end chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-H_∞(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart
      (q := inf) (Jq := fun t ↦ Jq (-t)) hH hHs
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj
  refine ⟨δ, hδ, fun T₀ c u J R E₀ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_∞(t) dt` on the recentred output end, the structures are
  -- those of the end, and the recentred output end lies in `S`.
  have hk (k : ℕ) :=
    exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem (H := H)
      (hc₀ k) (hc₁ k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ exchangePerturbation H (c k)) (U := fun _ ↦ thricePuncturedSphereReal)
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun _ ↦ isOpen_thricePuncturedSphereReal) (fun k ↦ (hk k).2.2) hR hu hfl hE0 hE
  simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf,
    positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using h'

/-- *The translated recentred output ends of solutions of the input-exchange family in a closed
manifold converge to a Floer cylinder between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_exchange`, let
moreover $`H_{\infty}` be $`C^4`, the end structures $`J_{\infty}(t)` be $`C^3` in the charts of
{lean}`M`, {lean}`e` have injective differential into a finite-dimensional space, and let every
one-periodic orbit of the reversed Hamiltonian $`-H_{\infty}(-t)` be nondegenerate. There is a
threshold $`\delta > 0` with the following property. Let $`u_k` be smooth solutions on
$`S = \mathbb{C} \setminus \{0, 1\}` of the Floer equation of $`K_{c_k}` =
{name}`TauCeti.Floer.exchangePerturbation` $`H` $`c_k` for structures $`J_k`, with
$`0 \le c_k \le 1`, equal to $`J_{\infty}(t)` beyond the height $`T_0` of the output end read
through $`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c_k, 0)`, and with energy over $`S` at most
$`E_0 \ge 0`, and let $`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`, a
finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map
$`v` of period one in $`t`, $`C^1` off the translates $`Z + (0, n)` of $`Z` and solving there the
Floer equation of $`-H_{\infty}(-t) dt` and $`J_{\infty}(-t)`, whose energy density is integrable
over the strip with integral at most $`E_0`, such that the translated ends
$`u_{\varphi n}(\varphi_{\infty}(-(z + (R_{\varphi n}, 0))) + (c_{\varphi n}, 0))` converge to $`v`
off the translates of $`Z`, locally uniformly after applying {lean}`e`, and the loops of $`v`
converge uniformly after applying {lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit
$`x_-` of $`-H_{\infty}(-t)` as $`s \to -\infty` and to a one-periodic orbit $`x_+` of
$`-H_{\infty}(-t)` as $`s \to \infty`. Run backwards, these are orbits of $`H_{\infty}`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).
-/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_exchange
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ ENNReal.ofReal E₀) →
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
  -- Breaking along the output end read through the translations `w ↦ cₖ + 1 w`, in its positive
  -- end chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-H_∞(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart
      (q := inf) (Jq := fun t ↦ Jq (-t)) hH hHs
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
  refine ⟨δ, hδ, fun T₀ c u J R E₀ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_∞(t) dt` on the recentred output end, the structures are
  -- those of the end, and the recentred output end lies in `S`.
  have hk (k : ℕ) :=
    exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem (H := H)
      (hc₀ k) (hc₁ k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ exchangePerturbation H (c k)) (U := fun _ ↦ thricePuncturedSphereReal)
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun _ ↦ isOpen_thricePuncturedSphereReal) (fun k ↦ (hk k).2.2) hR hu hfl hE0 hE
  simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf,
    positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using h'

end TauCeti.SmoothTwoForm.IsNondegenerate
