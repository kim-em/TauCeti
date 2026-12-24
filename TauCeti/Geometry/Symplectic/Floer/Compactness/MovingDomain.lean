/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of limits of Floer solutions on moving domains

Some families of Floer data live on domains that move with the parameter: the spheres behind the
associativity of the pair-of-pants product have input punctures depending on the parameter. A
solution $`u_n` for the parameter $`p_n` is then defined on its own domain $`\Omega_n`, and the
limit $`v` on the domain $`S` of the limit parameter, which no $`\Omega_n` need contain. The $`C^1`
convergence of such solutions off finitely many bubbling points is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling")}`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_isComplexLinearMap_of_eventually_subset`,
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling`. This file accounts for
their energy, as the energy accounting over converging parameters of that file does when all the
domains agree: no energy is created in the limit, and every bubbling point carries a mass at least
the quantum of energy concentrating there.

Extend the energy density of $`u_n` by zero off $`\Omega_n`. These extensions are nonnegative, since
the structures are tamed, and converge locally uniformly to the energy density of $`v` off the
bubbling points, because every point there has a neighbourhood which eventually lies in the
$`\Omega_n`, on which the density convergence theorem
{name}`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`
applies to the tail of the sequence. When $`\Omega_n \setminus S` is a null set, as when the domains
differ from $`S` by finitely many punctures, their integrals over a disc meeting $`S` are the
energies of $`u_n` over the part of the disc in $`\Omega_n`, and the concentration-compactness
accounting
{name}`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration`
applies.

## Main results

* In the namespace {name}`TauCeti.SmoothTwoForm`,
  {forward (full := TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset)}`tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset`:
  the energy densities of maps on varying domains, extended by zero, converge with the maps.
* In the namespace {name}`TauCeti.SmoothTwoForm`,
  {forward (full := TauCeti.SmoothTwoForm.integrableOn_floerEnergyDensity_and_setIntegral_le_of_eventually_subset)}`integrableOn_floerEnergyDensity_and_setIntegral_le_of_eventually_subset`:
  the limit of maps on varying domains with nonnegative energy densities and energies at most $`E_0`
  has energy at most $`E_0`, by Fatou's lemma along the domains
  ({name}`TauCeti.integrableOn_and_setIntegral_le_of_tendsto`).
* In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_eventually_subset)}`exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_eventually_subset`:
  the energy of the limit and of the bubbling points, for solutions on varying domains.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {e : M → F} {K : Set M}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- *The energy densities of maps on varying domains converge.* Let the perturbations $`K_{s,p}`,
$`K_{t,p}`, the compact set $`K \subseteq M`, the map $`e : M \to F`, the parameters $`p_n \to p_0`
and the open set {lean}`S` be as in
{name}`tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`. Let $`u_n` be
differentiable maps on sets $`\Omega_n` with values in {lean}`K`, such that every point of {lean}`S`
has a neighbourhood which eventually lies in the $`\Omega_n`, and let {lean}`v` be $`C^1` on
{lean}`S` with values in {lean}`K`. If the $`u_n` converge to {lean}`v` on {lean}`S` in $`C^1`,
locally uniformly through {lean}`e` and, in every chart at a point of {lean}`K`, with their
derivatives, then the energy densities of the $`u_n` for $`K_{p_n}`, extended by zero off the
domains $`\Omega_n`, converge to that of {lean}`v` for $`K_{p_0}` locally uniformly on {lean}`S`: on
a disc about each point of {lean}`S` contained in the domains of the tail of the sequence, this is
{name}`tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric` for the tail. No Floer
equation is assumed. -/
theorem tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset
    {P : Type*} [UniformSpace P] {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))}
    (hK : IsCompact K)
    (hXs : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K) {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀)) (hSW : ∀ z ∈ S, W ∈ 𝓝 (p₀, z))
    {Ω : ℕ → Set (ℝ × ℝ)} (hΩ : ∀ y ∈ S, ∃ N ∈ 𝓝 y, ∀ᶠ n in atTop, N ⊆ Ω n)
    {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) (Ω n)) (huK : ∀ n, MapsTo (u n) (Ω n) K)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S) (hvK : MapsTo v S K)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hdconv : ∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn
      (fun n ↦ (Ω n).indicator (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)))
      (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) atTop S := by
  have hloc (y : ℝ × ℝ) (hy : y ∈ S) : ∃ B, IsOpen B ∧ y ∈ B ∧ TendstoLocallyUniformlyOn
      (fun n ↦ (Ω n).indicator (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)))
      (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) atTop B := by
    -- A disc `B` about `y` in `S` lies in the domains of the tail `n ↦ u (n + N₀)`.
    obtain ⟨N, hN, hNΩ⟩ := hΩ y hy
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hS.mem_nhds hy))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hNΩ
    have hBΩ (n : ℕ) : ball y r ⊆ Ω (n + N₀) :=
      (hrN.trans inter_subset_left).trans (hN₀ _ (Nat.le_add_left _ _))
    have hBS : ball y r ⊆ S := hrN.trans inter_subset_right
    have htail : Tendsto (· + N₀) atTop atTop := tendsto_add_atTop_nat N₀
    have h := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric hK hXs hXt he
      he_inj isOpen_ball (p := fun n ↦ p (n + N₀)) (hp.comp htail) (fun z hz ↦ hSW z (hBS hz))
      (u := fun n ↦ u (n + N₀)) (fun n ↦ (hu _).mono (hBΩ n))
      (fun n ↦ (huK _).mono_left (hBΩ n)) (hv.mono hBS) (hvK.mono_left hBS)
      ((hconv.mono hBS).comp_tendsto htail)
      fun α hα ↦ ((hdconv α hα).mono (inter_subset_inter_left _ hBS)).comp_tendsto htail
    refine ⟨ball y r, isOpen_ball, mem_ball_self hr, ?_⟩
    -- On the disc the extension by zero is the energy density along the tail.
    rw [← map_add_atTop_eq_nat N₀, tendstoLocallyUniformlyOn_map_iff]
    exact h.congr fun n z hz ↦ (indicator_of_mem (hBΩ n hz) _).symm
  choose! B hBo hyB hB using hloc
  exact (tendstoLocallyUniformlyOn_biUnion hBo hB).mono fun y hy ↦ mem_biUnion hy (hyB y hy)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- *The energy of the limit of Floer solutions on exhausting domains.* Let the perturbations
$`K_{s,p}`, $`K_{t,p}`, the compact set $`K \subseteq M`, the map $`e : M \to F`, the parameters
$`p_k \to p_0`, the open set {lean}`S`, the maps $`u_k` on the domains $`U_k` and their limit
{lean}`v` on {lean}`S` be as in
{name}`tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset`, and let
moreover the domains $`U_k` be measurable and the energy densities $`\rho(u_k)` for $`K_{p_k}` be
nonnegative and integrable on $`U_k`, with $`\int_{U_k} \rho(u_k) \le E_0`; this holds for Floer
solutions of energy at most {lean}`E₀` for structures tamed by {lean}`ω`
({name}`TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`). Then the energy density of the limit
{lean}`v` for $`K_{p_0}` is integrable over {lean}`S`, and $`\int_S \rho(v) \le E_0`: no energy is
created in the limit. -/
theorem integrableOn_floerEnergyDensity_and_setIntegral_le_of_eventually_subset {P : Type*}
    [UniformSpace P] {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hK : IsCompact K)
    (hXs : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K) {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀)) (hSW : ∀ z ∈ S, W ∈ 𝓝 (p₀, z))
    {U : ℕ → Set (ℝ × ℝ)} (hU : ∀ k, MeasurableSet (U k))
    (hUS : ∀ y ∈ S, ∃ N ∈ 𝓝 y, ∀ᶠ k in atTop, N ⊆ U k) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) (U k)) (huK : ∀ k, MapsTo (u k) (U k) K)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k)) (U k))
    (hf0 : ∀ k, ∀ y ∈ U k, 0 ≤ ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k) y) {E₀ : ℝ}
    (hE : ∀ k, ∫ y in U k, ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k) y ≤ E₀)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S) (hvK : MapsTo v S K)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hdconv : ∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) :
    IntegrableOn (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) S ∧
      ∫ y in S, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y ≤ E₀ := by
  -- Every point of `S` eventually lies in the domains, where the extension by zero is the density.
  have hsU (y : ℝ × ℝ) (hy : y ∈ S) : ∀ᶠ k in atTop, y ∈ U k :=
    let ⟨_, hN, hNU⟩ := hUS y hy
    hNU.mono fun _ hk ↦ hk (mem_of_mem_nhds hN)
  exact TauCeti.integrableOn_and_setIntegral_le_of_tendsto (.of_forall hU) (.of_forall hint)
    (.of_forall fun k ↦ ae_restrict_of_forall_mem (hU k) (hf0 k)) (.of_forall hE)
    (ae_restrict_of_forall_mem hS.measurableSet fun y hy ↦ ⟨hsU y hy,
      ((tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset hK hXs hXt he
        he_inj hS hp hSW hUS hu huK hv hvK hconv hdconv).tendsto_at hy).congr'
          ((hsU y hy).mono fun _ hk ↦ indicator_of_mem hk _)⟩)

namespace IsNondegenerate

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- *The energy of the limit and of the bubbling points, on varying domains.* This is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`
when each solution $`u_n` lives on its own measurable domain $`\Omega_n`, as when the punctures of
the domain move with the parameter. Let {lean}`Z` be a finite subset of an open set {lean}`S`, such
that every point of {lean}`S \ Z` has a neighbourhood which eventually lies in the domains
$`\Omega_n` and such that each $`\Omega_n \setminus S` is a null set. Let $`u_n` be solutions on
$`\Omega_n`, with values in {lean}`K`, of the Floer equation for $`K_{p_n}` and structures
$`J_{p_n}(z, u_n)` tamed by {lean}`ω`, with integrable energy densities and energies over
$`\Omega_n` at most {lean}`A`, where $`p_n \to p_0` and {lean}`W` is a neighbourhood of $`(p_0, z)`
for $`z \in S \setminus Z`. Suppose that energy at least {lean}`δ` concentrates at every point of
{lean}`Z`, and that off {lean}`Z` the $`u_n` converge in $`C^1` to a $`C^1` map {lean}`v` with
values in {lean}`K`: through {lean}`e`, and in every chart at a point of {lean}`K`. Then the energy
density of {lean}`v` for $`K_{p_0}` is integrable over {lean}`S \ Z`, and along a subsequence
$`\psi` every point $`z \in Z` carries a mass $`m z \ge \delta`: for every small $`\varepsilon > 0`
the energy of $`u_{\psi n}` over the part of the disc $`B_{\varepsilon}(z)` in its domain converges
to $`m z` plus the energy of {lean}`v` over the punctured disc. The energy of {lean}`v` over
{lean}`S \ Z` and the masses together are at most {lean}`A`. -/
theorem exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_eventually_subset
    (hω : ω.IsNondegenerate) {P : Type*} [UniformSpace P] {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hK : IsCompact K)
    (hXs : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K) {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {Z : Finset (ℝ × ℝ)} (hZS : ↑Z ⊆ S) {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀))
    (hSW : ∀ z ∈ S \ ↑Z, W ∈ 𝓝 (p₀, z)) {Ω : ℕ → Set (ℝ × ℝ)} (hΩm : ∀ n, MeasurableSet (Ω n))
    (hΩ : ∀ y ∈ S \ ↑Z, ∃ N ∈ 𝓝 y, ∀ᶠ n in atTop, N ⊆ Ω n) (hΩS : ∀ n, volume (Ω n \ S) = 0)
    (hJt : ∀ n, ∀ z ∈ Ω n, ∀ y, (hω.symplecticFormAt y).Tames (J (p n) z y))
    {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) (Ω n)) (huK : ∀ n, MapsTo (u n) (Ω n) K)
    (hfl : ∀ n, ∀ z ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) z (u n z)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (Ω n))
    {A δ : ℝ} (hA : ∀ n, ∫ y in Ω n, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A)
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ y in ball z ε ∩ Ω n, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (S \ ↑Z)) (hvK : MapsTo v (S \ ↑Z) K)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop (S \ ↑Z))
    (hdconv : ∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop ((S \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) :
    ∃ (ψ : ℕ → ℕ) (m : ℝ × ℝ → ℝ), StrictMono ψ ∧
      IntegrableOn (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) (S \ ↑Z) ∧
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω (ψ n),
        ω.floerEnergyDensity (Ks (p (ψ n))) (Kt (p (ψ n))) (u (ψ n)) y) ∧
      (∀ z ∈ Z, δ ≤ m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε ∩ Ω (ψ n),
          ω.floerEnergyDensity (Ks (p (ψ n))) (Kt (p (ψ n))) (u (ψ n)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y))) ∧
      (∫ y in S \ ↑Z, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) + ∑ z ∈ Z, m z ≤ A := by
  -- Extend the energy densities by zero off the domains `Ωₙ`, and apply the accounting on `S`.
  set ρ := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)
  -- The energy densities are nonnegative on the domains, since the structures are tamed.
  have hnn (n : ℕ) (y : ℝ × ℝ) (hy : y ∈ Ω n) : 0 ≤ ρ n y :=
    floerEnergyDensity_nonneg hω (hJt n y hy _) (hfl n y hy)
  -- Off a null set, a disc meets `S ∩ Ωₙ` where it meets `Ωₙ`.
  have hset (n : ℕ) (D : Set (ℝ × ℝ)) :
      ∫ y in D ∩ S, (Ω n).indicator (ρ n) y = ∫ y in D ∩ Ω n, ρ n y := by
    rw [setIntegral_indicator (hΩm n)]
    refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, measure_mono_null ?_ (hΩS n)⟩)
    · exact measure_mono_null (fun y hy ↦ (hy.2 ⟨hy.1.1.1, hy.1.2⟩).elim) measure_empty
    · exact fun y hy ↦ ⟨hy.1.2, fun hyS ↦ hy.2 ⟨⟨hy.1.1, hyS⟩, hy.1.2⟩⟩
  obtain ⟨ψ, m, hψ, hint_v, -, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration
      (e := fun n ↦ (Ω n).indicator (ρ n)) hS hZS
      (fun n y _ ↦ indicator_nonneg (hnn n) y)
      (fun n ↦ ((hint n).integrable_indicator (hΩm n)).integrableOn)
      (fun n ↦ by
        rw [← inter_self S, hset]
        exact (setIntegral_mono_set (hint n)
          ((ae_restrict_iff' (hΩm n)).2 (.of_forall (hnn n)))
          (ae_of_all _ fun y (hy : y ∈ S ∩ Ω n) ↦ hy.2)).trans (hA n))
      (tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset hK hXs hXt he
        he_inj (hS.sdiff Z.finite_toSet.isClosed) hp hSW hΩ (fun n ↦ hu n) huK hv hvK hconv
        hdconv)
      fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦ (hset n _).symm ▸ hn
  refine ⟨ψ, m, hψ, hint_v, fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε), hδm,
    fun z hz ↦ (hm z hz).mono fun ε hε ↦ ?_, hmE⟩
  simpa only [setIntegral_indicator (hΩm _)] using hε

end IsNondegenerate

end TauCeti.SmoothTwoForm
