/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairs of pants with core perturbations break off Floer cylinders along their ends

The pair-of-pants product counts solutions $`u` on $`S = \mathbb{C} \setminus \{0, 1\}` of the Floer
equation $`(du - X_{K + \delta})^{0,1} = 0`, where
{forward_lean}`K = TauCeti.Floer.pairOfPantsPerturbation H` is the pair-of-pants perturbation of the
end Hamiltonians $`H_q`, and $`\delta = \delta_s ds + \delta_t dt` is a core perturbation, used for
transversality, supported in a set $`D` on which the signed longitudinal coordinate of the end $`q`
is at most $`1`; for $`\delta = 0` these are the Floer pairs of pants themselves. Bounded-energy
sequences of such solutions converge off finitely many bubbling points to a solution with an
asymptotic orbit at each end
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.LimitOrbit`).
Energy may also escape along an end, where a Floer cylinder breaks off. This file finds it, along
each of the three ends.

Read the end $`q` in its positive end chart $`\varphi'_q` ({name}`TauCeti.Floer.positiveEndChart`),
in which $`s \to \infty` along the end, both on the input ends $`0` and $`1` and on the output end
$`\infty`. Beyond the height $`2` of the end the datum $`K + \delta` is the cylindrical datum
$`H_q(t) dt` ({name}`TauCeti.Floer.exists_eq_pairOfPantsPerturbation_add`), and the part $`s > 0` of
the end lies in $`S` ({name}`TauCeti.Floer.positiveEndChart_mem_thricePuncturedSphereReal`). So if
beyond the height $`T_0` the structures are end structures $`J'_q(t)` in the positive end chart, the
breaking along the ends of solutions on $`S`,
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking`, applies beyond
$`\max T_0 2`: the readings $`u \circ \varphi'_q` are there Floer half-cylinders of the datum
$`H'_q(t) dt` of the positive end ({name}`TauCeti.Floer.positiveEndHamiltonian`, which is $`H_q` on
an input end and the reversed Hamiltonian $`-H_{\infty}(-t)` on the output end) and of the
structures $`J'_q(t)`, with energy at most that of $`u`. The threshold $`\delta` depends only on the
end data, not on the core perturbations, the height $`T_0` or the structures over the core.

The whole image of $`\varphi'_q` does not lie in $`S`: for some $`s < 0` the positive end chart of
every end reaches an input puncture other than its own centre. So the readings are half-cylinders
only beyond a height, and the variant of the breaking for a domain containing the whole end does not
apply.

## Main results

Both in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* The convergence of the translated ends,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pairOfPantsPerturbation_add)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pairOfPantsPerturbation_add`:
  for smooth solutions on $`S` of the Floer equation of $`K + \delta_k`, with core perturbations
  $`\delta_k` supported in a common set $`D` of the core of the end $`q` and energy at most $`E_0`,
  and heights $`R_k \to \infty`, a subsequence of the translated readings
  $`u_k(\varphi'_q(z + (R_k, 0)))` converges in $`C^1`, off the translates $`Z + (0, n)` of a finite
  set $`Z` of the strip with $`\#Z \cdot \delta \le E_0`, to a $`C^1` Floer cylinder of
  $`H'_q(t) dt` and $`J'_q(t)` of energy at most $`E_0`.
* The orbits at both ends of the limit cylinder,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_pairOfPantsPerturbation_add)}`exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_pairOfPantsPerturbation_add`:
  when moreover the one-periodic orbits of $`H'_q` are nondegenerate, the limit cylinder runs from
  an orbit $`x_-` at $`s \to -\infty` to an orbit $`x_+` at $`s \to \infty`.

These are the first levels of the broken limits along the three ends. That consecutive levels meet
is {module -checked}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`; the
selection of the heights of all levels with no loss of energy and the bubbles at the points of $`Z`
are not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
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

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

variable [I.Boundaryless] [CompactSpace M]

/-- *The translated ends of pairs of pants with core perturbations converge in $`C^1` to a Floer
cylinder of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold
{lean}`M`, let $`H_q` be a Hamiltonian of period one and $`C^3` for the end {lean}`q`, let
$`J'_q(t)` be end structures on the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω`
and $`C^2` in the charts of {lean}`M`, and let $`e : M \to F` be an injective $`C^1` map into a
normed space, such as the Whitney embedding. There is a threshold $`\delta > 0` with the following
property. Let $`\delta_k = \delta_{s,k} ds + \delta_{t,k} dt` be core perturbations vanishing off a
set $`D` on which the signed longitudinal coordinate of the end {lean}`q` is at most $`1`, let
$`u_k` be smooth maps on $`S = \mathbb{C} \setminus \{0, 1\}` solving there the Floer equation of
$`K + \delta_k`, for the pair-of-pants perturbation $`K` of the Hamiltonians {lean}`H`, and
structures $`J_k`, which beyond the height $`T_0` are the end structures $`J'_q(t)` in the positive
end chart $`\varphi'_q`, with energy over $`S` at most $`E_0 \ge 0`. Let $`R_k \to \infty` be
heights. Then there are a subsequence $`\varphi`, a finite set $`Z` in the strip
$`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`
such that, along $`\varphi`, for the translated ends $`v_k(z) = u_k(\varphi'_q(z + (R_k, 0)))` and
writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the datum
  $`H'_q(t) dt` of the positive end;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J'_q(t, v) (\partial_t v - X_{H'_q(t)}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`.

On an input end $`H'_q` is $`H_q`; on the output end it is the reversed Hamiltonian
$`-H_{\infty}(-t)`, and reflected back, $`w \mapsto v(-w)` is a Floer cylinder of $`H_{\infty}`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection")}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`).
-/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃D : Set (ℝ × ℝ)⦄ ⦃δs δt : ℕ → ℝ × ℝ → M → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, (∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1) →
      (∀ k, ∀ z ∉ D, δs k z = 0) → (∀ k, ∀ z ∉ D, δt k z = 0) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt k z x) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt k z x)
        (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J'_q(t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart
      hω hH hHs hJq hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun T₀ D δs δt u J R E₀ hcore hs ht hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The perturbed data as one-forms on `ℂ`, equal to `H_q(t) dt` beyond the height `2`; beyond
  -- `max T₀ 2` the structures are `J'_q`.
  obtain ⟨K, hK1, hKI, hKH⟩ :=
    exists_forall_eq_pairOfPantsPerturbation_add (le_max_right T₀ 2) hcore hs ht
  exact h1 (T₀ := max T₀ 2) hKH (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs'))
    hR hu (fun k ↦ by rw [hK1 k, hKI k]; exact hfl k) hE0
    (fun k ↦ by rw [hK1 k, hKI k]; exact hE k)

/-- *The translated ends of pairs of pants with core perturbations converge to a Floer cylinder
between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pairOfPantsPerturbation_add`,
let moreover $`H_q` be $`C^4`, the end structures $`J'_q(t)` be $`C^3` in the charts of {lean}`M`,
{lean}`e` have injective differential into a finite-dimensional space, and let every one-periodic
orbit of the Hamiltonian $`H'_q` of the positive end be nondegenerate. There is a threshold
$`\delta > 0` with the following property. Let $`\delta_k` be core perturbations vanishing off a set
$`D` on which the signed longitudinal coordinate of the end {lean}`q` is at most $`1`, let $`u_k` be
smooth solutions on $`S = \mathbb{C} \setminus \{0, 1\}` of the Floer equation of $`K + \delta_k`
for structures $`J_k`, equal to $`J'_q(t)` beyond $`T_0` in the positive end chart, with energy over
$`S` at most $`E_0 \ge 0`, and let $`R_k \to \infty` be heights. Then there are a subsequence
$`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`, $`C^1` off the translates
$`Z + (0, n)` of $`Z` and solving there the Floer equation of $`H'_q(t) dt` and $`J'_q(t)`, whose
energy density is integrable over the strip with integral at most $`E_0`, such that the translated
ends $`u_{\varphi n}(\varphi'_q(z + (R_{\varphi n}, 0)))` converge to $`v` off the translates of
$`Z`, locally uniformly after applying {lean}`e`, and the loops of $`v` converge uniformly after
applying {lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit $`x_-` of $`H'_q` as
$`s \to -\infty` and to a one-periodic orbit $`x_+` of $`H'_q` as $`s \to \infty`. On the output end
these are orbits of the reversed Hamiltonian $`-H_{\infty}(-t)`, which run backwards are orbits of
$`H_{\infty}`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).
-/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_pairOfPantsPerturbation_add
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
          0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃D : Set (ℝ × ℝ)⦄ ⦃δs δt : ℕ → ℝ × ℝ → M → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, (∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1) →
      (∀ k, ∀ z ∉ D, δs k z = 0) → (∀ k, ∀ z ∉ D, δt k z = 0) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt k z x) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt k z x)
        (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J'_q(t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart
      hω hH hHs hJq hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun T₀ D δs δt u J R E₀ hcore hs ht hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The perturbed data as one-forms on `ℂ`, equal to `H_q(t) dt` beyond the height `2`; beyond
  -- `max T₀ 2` the structures are `J'_q`.
  obtain ⟨K, hK1, hKI, hKH⟩ :=
    exists_forall_eq_pairOfPantsPerturbation_add (le_max_right T₀ 2) hcore hs ht
  exact h1 (T₀ := max T₀ 2) hKH (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs'))
    hR hu (fun k ↦ by rw [hK1 k, hKI k]; exact hfl k) hE0
    (fun k ↦ by rw [hK1 k, hKI k]; exact hE k)

end TauCeti.SmoothTwoForm.IsNondegenerate
