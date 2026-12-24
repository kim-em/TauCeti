/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Matching the levels along a Floer half-cylinder with its end orbits

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, let $`H'` be a Hamiltonian of
period one in time, every one-periodic orbit of which is nondegenerate, and let $`J'(t)` be almost
complex structures of period one in $`t`, tamed by $`\omega`. Let $`u_k` be $`C^3` maps on the
half-cylinder $`s > T`, of period one in $`t`, which solve there the Floer equation of the
cylindrical data $`H'(t)\,dt` and $`J'(t)`. These are the ends of the Floer domains of Hamiltonian
Floer theory, read in coordinates in which their data are cylindrical beyond a height $`T`: the ends
of pairs of pants, and the moving ends of the family of four-punctured spheres of the associativity
of the pair-of-pants product. Along a subsequence, Gromov–Floer compactness gives a limit $`v` of
the $`u_k`, and at heights $`R_k \to \infty` a level $`g`, the limit of the translates
$`u_k(s + R_k, t)`. This file proves, in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`, the matching conditions that join these levels at
orbits.

* *The first level starts at the end orbit of the limit.* If no energy is lost along the necks
  between the heights $`\rho` and $`R_k - \rho` and the loops of $`v` converge to an orbit $`x` as
  $`s \to \infty`, then the loops of $`g` converge to $`x` as $`s \to -\infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop)}`tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop`);
  conversely, if the loops of $`g` converge to $`x` as $`s \to -\infty`, then so do the loops of
  $`v` as $`s \to \infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_floer_Ioi_of_tendstoUniformlyOn_atBot)}`tendstoUniformlyOn_atTop_of_floer_Ioi_of_tendstoUniformlyOn_atBot`).
* *The last level ends at the end orbit of the maps.* If every $`u_k` converges to the same orbit
  $`x` as $`s \to \infty`, and no energy is lost beyond the heights $`R_k`, then the loops of $`g`
  converge to $`x` as $`s \to \infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop_of_eventually_le)}`tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop_of_eventually_le`).
* *Without breaking the limit keeps the end orbit.* If every $`u_k` converges to the same orbit
  $`x`, and no energy is lost along the whole half-cylinder, then the loops of $`v` converge to $`x`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop)}`tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop`).

Convergence is uniform in $`t \in [0, 1]` after applying an injective immersion $`e : M \to F` into
a finite-dimensional normed space, such as a Whitney embedding, and the convergence of the maps to
$`v` and to $`g` is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. These are the matching conditions
for Floer cylinders of {module}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`,
with the constant shift {forward_lean}`max T 0`, under hypotheses on the data rather than on their
charts.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *The first level along a half-cylinder starts at the end orbit of the limit.* Let {lean}`ω` be a
nondegenerate two-form on a closed manifold {lean}`M`, let {lean}`H'` be $`C^3` and of period one,
with every one-periodic orbit nondegenerate, and let $`J'(t)` be structures on the tangent spaces of
{lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`. Let
$`e : M \to F` be an injective $`C^1` map with injective differential into a finite-dimensional
normed space.

Let $`u_k` be $`C^3` maps on the half-cylinder $`s > T`, of period one in $`t`, which solve there
the Floer equation of $`H'(t)\,dt` and $`J'(t)`, such as the readings of an end of Floer solutions
whose data are cylindrical beyond the height {lean}`T`. Let $`R_k \to \infty`, and suppose that no
energy is lost along the necks between the heights $`\rho` and $`R_k - \rho`: for every
$`\delta > 0` there is $`\rho` such that the energy of $`u_k` over
$`(\rho, R_k - \rho) \times [0, 1]` is eventually less than $`\delta`. Let
$`e(u_k(s, t)) \to e(v(s, t))` for all large $`s`, and $`e(u_k(s + R_k, t)) \to e(g(s, t))` for all
$`s` close enough to $`-\infty`, for $`t \in [0, 1]`. If the loops of {lean}`v` converge uniformly
to $`e \circ x` as $`s \to \infty`, then the loops of the level {lean}`g` converge uniformly to
$`e \circ x` as $`s \to -\infty`. -/
theorem tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop
    (hω : ω.IsNondegenerate) {H' : ℝ → M → ℝ} (hH : Periodic H' 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0))
    {T : ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi T ×ˢ univ))
    (hper : ∀ k s, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z : ℝ × ℝ, T < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  have hH₂ := hHs.of_le (m := 2) (by norm_num)
  obtain ⟨hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt hHs hJq hJqt hJqp he
      he_inj hnd
  -- Beyond the height `T₁ = max T 0` the maps are Floer cylinders, and the limit `v` is the level
  -- at the constant shift `T₁`.
  set T₁ := max T 0
  refine tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hH hJ hX he he_inj hde hc
    hJc hiso (σ := fun _ ↦ T₁) (σ' := R)
    (fun k ↦ (hu k).mono (prod_mono (fun s hs ↦ (le_max_left T 0).trans_lt hs.1) subset_rfl))
    (fun k s _ ↦ hper k s) (fun k z hz ↦ hfl k z ((le_max_left T 0).trans_lt hz.1.1))
    (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
    (g := fun z ↦ v (z.1 + T₁, z.2))
    ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg
    (hvx.comp_tendsto (tendsto_atTop_add_const_right atTop T₁ tendsto_id))
  -- No energy is lost on the neck past the height `T₁`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith [le_max_right T 0]) le_rfl) subset_rfl)).trans_lt hk⟩

/-- *The limit along a half-cylinder ends at the start of the first level.* Under the hypotheses of
{name}`tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop`, if the loops of the level
{lean}`g` converge uniformly to $`e \circ x` as $`s \to -\infty`, then the loops of the limit
{lean}`v` converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_atTop_of_floer_Ioi_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) {H' : ℝ → M → ℝ} (hH : Periodic H' 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0))
    {T : ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi T ×ˢ univ))
    (hper : ∀ k s, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z : ℝ × ℝ, T < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  have hH₂ := hHs.of_le (m := 2) (by norm_num)
  obtain ⟨hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt hHs hJq hJqt hJqp he
      he_inj hnd
  set T₁ := max T 0
  -- The limit `v` is the lower level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T₁, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hH hJ hX he he_inj hde
      hc hJc hiso (σ := fun _ ↦ T₁) (σ' := R)
      (fun k ↦ (hu k).mono (prod_mono (fun s hs ↦ (le_max_left T 0).trans_lt hs.1) subset_rfl))
      (fun k s _ ↦ hper k s) (fun k z hz ↦ hfl k z ((le_max_left T 0).trans_lt hz.1.1))
      (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
      (g := fun z ↦ v (z.1 + T₁, z.2))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg hgx
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
      (Ioo_subset_Ioo (by linarith [le_max_right T 0]) le_rfl) subset_rfl)).trans_lt hk⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

/-- *The last level along a half-cylinder ends at the end orbit of the maps.* Under the hypotheses
on the data of {name}`tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop`, let $`u_k`
be $`C^3` maps on the half-cylinder $`s > T`, of period one in $`t`, which solve there the Floer
equation of $`H'(t)\,dt` and $`J'(t)`, and whose loops $`t \mapsto u_k(s, t)` all converge uniformly
to $`e \circ x` as $`s \to \infty`. Let $`R_k \ge T` eventually, and suppose that no energy is lost
beyond the heights $`R_k`: for every $`\delta > 0` there is $`\rho` such that the energy of $`u_k`
over $`(R_k + \rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If
$`e(u_k(s + R_k, t)) \to e(g(s, t))` for all large $`s` and $`t \in [0, 1]`, then the loops of the
level {lean}`g` converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop_of_eventually_le
    (hω : ω.IsNondegenerate) {H' : ℝ → M → ℝ} (hH : Periodic H' 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0))
    {T : ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi T ×ˢ univ))
    (hper : ∀ k s, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z : ℝ × ℝ, T < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z).toLinearMap)
    {x : ℝ → M}
    (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : ∀ᶠ k in atTop, T ≤ R k)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  have hH₂ := hHs.of_le (m := 2) (by norm_num)
  obtain ⟨hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt hHs hJq hJqt hJqp he
      he_inj hnd
  -- The shifts `max Rₖ T` lie beyond the height `T`, and are eventually the heights `Rₖ`.
  have hRT : ∀ᶠ k in atTop, max (R k) T = R k := hR.mono fun _ hk ↦ max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hH hJ hX
    he he_inj hde hc hJc hiso (σ' := fun k ↦ max (R k) T)
    (fun k ↦ (hu k).mono (prod_mono (fun s hs ↦ (le_max_right _ _).trans_lt hs) subset_rfl))
    (fun k s _ ↦ hper k s)
    (fun k z hz ↦ hfl k z ((le_max_right _ _).trans_lt hz.1)) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hRT.mono fun k hk ↦ by simp only [hk]))
  -- No energy is lost beyond the shifts, which are eventually the heights `Rₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hRT).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

/-- *Without breaking along a half-cylinder, the limit keeps the end orbit.* Under the hypotheses on
the data of {name}`tendstoUniformlyOn_atBot_of_floer_Ioi_of_tendstoUniformlyOn_atTop`, let $`u_k` be
$`C^3` maps on the half-cylinder $`s > T`, of period one in $`t`, which solve there the Floer
equation of $`H'(t)\,dt` and $`J'(t)`, and whose loops $`t \mapsto u_k(s, t)` all converge uniformly
to $`e \circ x` as $`s \to \infty`. Suppose that no energy is lost along the half-cylinder: for
every $`\delta > 0` there is $`\rho` such that the energy of $`u_k` over
$`(\rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If $`e(u_k(s, t)) \to e(v(s, t))`
for all large $`s` and $`t \in [0, 1]`, then the loops of {lean}`v` converge uniformly to
$`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop
    (hω : ω.IsNondegenerate) {H' : ℝ → M → ℝ} (hH : Periodic H' 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0))
    {T : ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (Ioi T ×ˢ univ))
    (hper : ∀ k s, Periodic (fun t ↦ u k (s, t)) 1)
    (hfl : ∀ k, ∀ z : ℝ × ℝ, T < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z).toLinearMap)
    {x : ℝ → M}
    (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- No energy is lost beyond the constant heights `T`.
  have hET (δ : ℝ) (hδ : 0 < δ) : ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (T + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (u k) z) <
        ENNReal.ofReal δ := by
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ - T, by simpa only [add_sub_cancel] using hρ⟩
  -- The limit `v` is the level at the constant heights `T`, shifted back.
  have hlev :=
    tendstoUniformlyOn_atTop_of_floer_Ioi_of_forall_tendstoUniformlyOn_atTop_of_eventually_le
      hω hH hHs hJq hJqt hJqp he he_inj hde hnd hu hper hfl hux (R := fun _ ↦ T)
      (.of_forall fun _ ↦ le_rfl) hET (g := fun z ↦ v (z.1 + T, z.2))
      ((tendsto_atTop_add_const_right atTop T tendsto_id).eventually hv)
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T) tendsto_id)

end TauCeti.SmoothTwoForm.IsNondegenerate
