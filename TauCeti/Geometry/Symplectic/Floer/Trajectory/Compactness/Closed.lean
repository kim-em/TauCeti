/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Pseudo.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of Floer trajectories in a closed manifold off finitely many bubbling points

Let $`\omega` be a nondegenerate two-form on a compact boundaryless manifold $`M`, such as a closed
symplectic manifold. A Floer trajectory in $`M` is a map $`u : \mathbb{R} \times \mathbb{R} \to M`
of period one in $`t`, that is, a map on the cylinder $`\mathbb{R} \times S^1`, solving the Floer
equation $`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0` for the cylindrical perturbation
$`K = H_t dt`. Its energy is the integral of the Floer energy density over the strip
$`\mathbb{R} \times [0, 1)`. Floer cylinders are counted by the Floer differential, and they are the
levels that break off along the ends of a pair of pants.

Compactness off finitely many bubbling points in a closed manifold is known on one compact window of
the domain at a time, with a threshold depending on the window
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset)}`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset`,
in the namespace {name}`TauCeti.SmoothTwoForm`). This file proves it on the whole cylinder with a
single threshold $`\delta`, for data invariant under the translations of the domain by the integer
points $`(m, n)`, and for data of period one in $`t` which are independent of $`s` for $`s \le a`
and for $`s \ge b`, such as the data of continuation cylinders: there is a subsequence converging
off the translates $`Z + (0, n)` of a finite set $`Z` in the strip with $`\#Z \cdot \delta \le E`.
As there, sizes in $`M` are measured through an injective differentiable map $`e : M \to F` into a
normed space, such as the Whitney embedding, with respect to which the structures are uniformly tame
and the Hamiltonian vector fields are bounded; the solutions converge locally uniformly after
applying $`e`, and pointwise in $`M`. This is the closed-manifold counterpart of
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness")}`TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic`
for a symplectic vector space.

The translate $`z \mapsto u(z + (m, n))` of a solution solves the same equation
({name}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`) and has the
translated energy density ({name}`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_add_right`). For
doubly periodic data the threshold of the window theorem on the closed unit disc about the origin
serves for the open unit disc about every integer point. For data independent of $`s` for $`s \le a`
and for $`s \ge b`, the data on the unit disc about $`(m, n)` are the translates of the data on the
unit disc about $`(r, 0)`, where $`r` is $`m` moved into the segment from $`\lfloor a\rfloor - 1` to
$`\lceil b\rceil + 1`; so the least of the finitely many thresholds of the closed unit discs about
these points serves for every integer point. The energy over such a disc is at most twice the energy
over the strip ({name}`TauCeti.setIntegral_ball_intCast_le_two_mul_of_periodic`), and the windows
are assembled into one statement on the cylinder by
{name}`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic`, which accounts for
the threshold $`\delta / 2` of the result. The limit is read back in $`M` through $`e`
({name}`IsCompact.exists_tendsto_of_tendsto_comp`).

The solutions need not be defined as solutions on the whole cylinder: it is enough that $`u_k`
solves the equation on a band $`\sigma_k \le s \le \tau_k`, with $`\sigma_k \to -\infty`,
$`\tau_k \to \infty` and the energy over the rectangle $`[\sigma_k, \tau_k] \times [0, 1)` bounded.
Each unit disc about an integer point then lies in all but finitely many of these bands, and the
energy densities restricted to the bands are nonnegative and of period one in $`t`, which is what
the assembly uses. Such sequences arise on the necks of a neck-stretching family, read at heights
that move with the neck length, and on half-cylinders $`s \ge \sigma_k`, as when a piece of a broken
limit, such as a PSS plane at the long-neck end of such a family, is read in coordinates that move
with the neck length.

The five results, in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`, are:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_periodic)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_periodic`:
  compactness off finitely many bubbling points on the cylinder, for data invariant under integer
  translations, with the tameness and boundedness constants as hypotheses.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends`:
  compactness off finitely many bubbling points on the cylinder, for $`C^3` perturbations $`K` and
  structures $`J` of period one in $`t` and independent of $`s` for $`s \le a` and for $`s \ge b`;
  the constants come from the compactness of $`M` and of the closed unit discs. Its case of
  continuation cylinders is in
  {module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Closed`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Icc)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Icc`:
  the same for solutions on bands $`\sigma_k \le s \le \tau_k` with $`\sigma_k \to -\infty` and
  $`\tau_k \to \infty`; the previous result is its case $`\sigma_k = -k`, $`\tau_k = k`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Ici)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Ici`:
  the same for solutions on half-cylinders $`s \ge \sigma_k` with $`\sigma_k \to -\infty`, as
  solutions on the bands $`\sigma_k \le s \le k`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical`:
  the case of Floer trajectories, $`K = H_t dt` with $`J_t` depending on $`t` only, both of period
  one; it is the case $`a = b = 0` of
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends`.

The data $`J_t` and $`H_t dt` of a Floer cylinder are $`C^n` in the charts of $`M` when $`J_t` is
$`C^n` and $`H` is $`C^{n+1}`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical)}`contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical`,
in the same namespace), and by elliptic regularity a $`C^1` Floer cylinder is then $`C^n`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical)}`contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical`,
in the same namespace).

The convergence is locally uniform. Energy may escape along the cylinder as $`s \to \pm\infty`,
which is how broken trajectories arise; that is not treated here. For smooth Floer cylinders, the
regularity of the limit (it is a $`C^1` Floer cylinder off the translates of $`Z`, and the solutions
converge to it in $`C^1`) and the energy accounting at the points of $`Z` are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity`, and the
bubbles at the points of $`Z` are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Bubble`.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The Floer energy density of a $`C^1` map on the plane is continuous when the Hamiltonian vector
fields of $`K_s` and $`K_t`, read in the charts of {lean}`M`, are $`C^2`. -/
private theorem continuous_floerEnergyDensity_of_contDiffOn_inChartAt {u : ℝ × ℝ → M}
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) : Continuous (ω.floerEnergyDensity Ks Kt u) :=
  continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_univ
    hu.contMDiffOn (fun α ↦ (hXs α).continuousOn) fun α ↦ (hXt α).continuousOn)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The Floer energy density of a solution on the region $`S \times \mathbb{R}` of the cylinder, for
a measurable set {lean}`S` of values of $`s` such as a half-line $`s \ge \sigma` or a band
$`\sigma \le s \le \tau`, of period one in $`t` for data of period one in $`t`, restricted to that
region, is of period one in $`t`, and integrable over the strip $`\mathbb{R} \times [0, 1)` with
integral at most {lean}`E₀` when the density is integrable over $`S \times [0, 1)` with integral at
most {lean}`E₀`. These are the hypotheses on the densities of the assembly of windows on the
cylinder. -/
theorem periodic_and_integrableOn_and_setIntegral_indicator_le {u : ℝ × ℝ → M} {S : Set ℝ}
    {E₀ : ℝ} (hS : MeasurableSet S)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (S ×ˢ Ico 0 1))
    (hE : ∫ z in S ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt u z ≤ E₀) :
    (∀ s t, (S ×ˢ univ).indicator (ω.floerEnergyDensity Ks Kt u) (s, t + 1) =
      (S ×ˢ univ).indicator (ω.floerEnergyDensity Ks Kt u) (s, t)) ∧
    IntegrableOn ((S ×ˢ univ).indicator (ω.floerEnergyDensity Ks Kt u)) (univ ×ˢ Ico 0 1) ∧
    ∫ z in univ ×ˢ Ico 0 1, (S ×ˢ univ).indicator (ω.floerEnergyDensity Ks Kt u) z ≤ E₀ := by
  have hSm : MeasurableSet (S ×ˢ (univ : Set ℝ)) := hS.prod MeasurableSet.univ
  have hstrip : univ ×ˢ Ico (0 : ℝ) 1 ∩ S ×ˢ univ = S ×ˢ Ico 0 1 := by
    rw [prod_inter_prod, univ_inter, inter_univ]
  -- The energy density is `1`-periodic in `t`.
  have hρ := ω.floerEnergyDensity_add_one_of_periodic hKsper hKtper hper
  refine ⟨fun s t ↦ by classical simp only [indicator_apply, mem_prod, mem_univ, and_true, hρ],
    (integrable_indicator_iff hSm).2 ?_, ?_⟩
  · rw [IntegrableOn, Measure.restrict_restrict hSm, inter_comm, hstrip]
    exact hint
  · rw [setIntegral_indicator hSm, hstrip]
    exact hE

namespace IsNondegenerate

/-- The compactness theorem on the closed unit disc about the origin for the data translated by
{lean}`w`, applied to any data $`K'_s`, $`K'_t`, $`J'` which agree with these translates on the open
unit disc. The threshold $`\delta` depends only on the translates and on the constants {lean}`c` and
{lean}`B` of tameness and boundedness, with respect to {lean}`e`, on the closed unit disc about
{lean}`w`. -/
private theorem exists_pos_forall_subseq_ball_of_eqOn_comp_add (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) (w : ℝ × ℝ) {c B : ℝ} (hc : 0 < c)
    (hcB : ∀ z ∈ closedBall w 1, ∀ x,
      (∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃Ks' Kt' : ℝ × ℝ → M → ℝ⦄
      ⦃J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ z ∈ ball (0 : ℝ × ℝ) 1, Ks' z = Ks (z + w) ∧ Kt' z = Kt (z + w) ∧ J' z = J (z + w)) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (ball 0 1)) →
      (∀ k, ∀ y ∈ ball (0 : ℝ × ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' y (u k y)) (ω.perturbedMFDeriv Ks' Kt' (u k) y).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks' Kt' (u k)) (ball 0 1)) →
      (∀ k, ∫ y in ball (0 : ℝ × ℝ) 1, ω.floerEnergyDensity Ks' Kt' (u k) y ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ ball 0 1, ω.floerEnergyDensity Ks' Kt' (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ ball 0 1 \ ↑Z →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks' Kt' (u (φ n)) y ≤ A) ∧
        ∃ v : ℝ × ℝ → M, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (ball 0 1 \ ↑Z) := by
  -- Translating the first argument keeps the data in the charts `C²`.
  have hT : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × E ↦ (p.1 + w, p.2)) univ :=
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
  have hTm (α : M) : MapsTo (fun p : (ℝ × ℝ) × E ↦ (p.1 + w, p.2))
      (univ ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have hmem {z : ℝ × ℝ} (hz : z ∈ closedBall (0 : ℝ × ℝ) 1) : z + w ∈ closedBall w 1 := by
    simpa [mem_closedBall, dist_eq_norm] using hz
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (Ks := fun z ↦ Ks (z + w)) (Kt := fun z ↦ Kt (z + w)) (J := fun z ↦ J (z + w)) he he_inj
    isOpen_univ (isCompact_closedBall (0 : ℝ × ℝ) 1) (subset_univ _)
    (fun α ↦ by
      rw [funext (Floer.almostComplexInChartAt_comp (I := I) (α := α) (J := J) (· + w))]
      exact (hJ α).comp (hT.mono (subset_univ _)) (hTm α))
    (fun α ↦ by
      rw [funext (ω.hamiltonianVectorFieldInChartAt_comp α Ks (· + w))]
      exact (hXs α).comp (hT.mono (subset_univ _)) (hTm α))
    (fun α ↦ by
      rw [funext (ω.hamiltonianVectorFieldInChartAt_comp α Kt (· + w))]
      exact (hXt α).comp (hT.mono (subset_univ _)) (hTm α))
    (fun z _ ↦ hJt _) hc (fun z hz x ↦ (hcB _ (hmem hz) x).1)
    (fun z hz x ↦ (hcB _ (hmem hz) x).2.1) fun z hz x ↦ (hcB _ (hmem hz) x).2.2
  refine ⟨δ, hδ, fun Ks' Kt' J' u E₀ hdat hu hfl hint hE ↦ ?_⟩
  -- On the open unit disc the data `K'`, `J'` are the translates, and so are the densities.
  have hf (k : ℕ) (y : ℝ × ℝ) (hy : y ∈ ball (0 : ℝ × ℝ) 1) :
      ω.floerEnergyDensity Ks' Kt' (u k) y =
        ω.floerEnergyDensity (fun z ↦ Ks (z + w)) (fun z ↦ Kt (z + w)) (u k) y :=
    ω.floerEnergyDensity_congr_perturbation _ (hdat y hy).1 (hdat y hy).2.1
  obtain ⟨φ, hφ, Z, -, -, hconc, hbd, v, -, hlim, -⟩ := hconv isOpen_ball ball_subset_closedBall hu
    (fun k y hy ↦ by
      obtain ⟨hs, ht, hJy⟩ := hdat y hy
      rw [← hJy, ← ω.perturbedMFDeriv_congr_perturbation _ hs ht]
      exact hfl k y hy)
    (fun k ↦ (hint k).congr_fun (hf k) isOpen_ball.measurableSet)
    (fun k ↦ by rw [← setIntegral_congr_fun isOpen_ball.measurableSet (hf k)]; exact hE k)
  refine ⟨φ, hφ, Z, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun n hn ↦ ?_,
    fun C hC hCZ ↦ ?_, v, hlim⟩
  · rwa [setIntegral_congr_fun (measurableSet_ball.inter isOpen_ball.measurableSet)
      fun y hy ↦ hf (φ n) y hy.2]
  · obtain ⟨A, hA⟩ := hbd C hC hCZ
    exact ⟨A, fun n y hy ↦ (hf (φ n) y (hCZ hy).1).trans_le (hA n y hy)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The Floer energy density of a solution on the region $`S \times \mathbb{R}` of the cylinder,
restricted to that region, is nonnegative everywhere. -/
theorem indicator_floerEnergyDensity_nonneg (hω : ω.IsNondegenerate)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M} {S : Set ℝ}
    (hfl : ∀ z, z.1 ∈ S → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) (y : ℝ × ℝ) :
    0 ≤ (S ×ˢ univ).indicator (ω.floerEnergyDensity Ks Kt u) y :=
  indicator_nonneg (fun y (hy : y ∈ S ×ˢ (univ : Set ℝ)) ↦
    floerEnergyDensity_nonneg hω (hJt _ _) (hfl y hy.1)) y

/-- The windows of the compactness theorems on the cylinder. Let {lean}`R` be a finite set of
integer points such that on the unit disc about every integer point $`c = (m, n)` the data $`K_s`,
$`K_t` and {lean}`J` are the translates of the data on the unit disc about some point $`r \in R`,
and let the structures be uniformly tame with respect to {lean}`e`, and the pushforwards through
{lean}`e` of the Hamiltonian vector fields bounded, on the closed unit disc about every point of
{lean}`R`. Then one threshold $`\delta`, the least of the thresholds of the closed unit discs about
the points of {lean}`R`, serves for the open unit disc about every integer point. Solutions on the
disc about $`c` with energy at most $`E_0` there have a subsequence and a finite set $`Z` in the
unit disc {lean}`ball 0 1` such that, off the translate $`Z + c` of $`Z`, the energy densities are
uniformly bounded on compact subsets of the disc about $`c` and the solutions read through {lean}`e`
converge locally uniformly there, and energy at least $`\delta` concentrates at the points of
$`Z + c` inside that disc. -/
private theorem exists_pos_forall_subseq_ball_add_int (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {R : Finset (ℤ × ℤ)}
    (hcB : ∀ r ∈ R, ∃ c > 0, ∃ B, ∀ z ∈ closedBall ((r.1 : ℝ), (r.2 : ℝ)) 1, ∀ x,
      (∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hR : ∀ m : ℤ × ℤ, ∃ r ∈ R, ∀ z ∈ ball (0 : ℝ × ℝ) 1,
      Ks (z + ((m.1 : ℝ), (m.2 : ℝ))) = Ks (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      Kt (z + ((m.1 : ℝ), (m.2 : ℝ))) = Kt (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      J (z + ((m.1 : ℝ), (m.2 : ℝ))) = J (z + ((r.1 : ℝ), (r.2 : ℝ)))) :
    ∃ δ > 0, ∀ (m : ℤ × ℤ) ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k, ∀ z ∈ ball ((m.1 : ℝ), (m.2 : ℝ)) 1,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, ∫ z in ball ((m.1 : ℝ), (m.2 : ℝ)) 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → F), StrictMono ψ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop, δ ≤ ∫ y in ball z ε ∩ ball 0 1,
          ω.floerEnergyDensity Ks Kt (u (ψ k)) (y + ((m.1 : ℝ), (m.2 : ℝ)))) ∧
        (∀ C, IsCompact C → C ⊆ (· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z) →
          ∃ A, ∀ k, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (ψ k)) y ≤ A) ∧
        TendstoLocallyUniformlyOn (fun k ↦ e ∘ u (ψ k)) v atTop
          ((· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z)) := by
  -- The threshold of the closed unit disc about each point of `R`; the least of them serves.
  choose! c hc B hcB using hcB
  choose! δ hδ hconv using fun r hr ↦ hω.exists_pos_forall_subseq_ball_of_eqOn_comp_add he he_inj
    hJ hXs hXt hJt ((r.1 : ℝ), (r.2 : ℝ)) (hc r hr) (hcB r hr)
  obtain ⟨r₀, hr₀, -⟩ := hR 0
  have hRne : R.Nonempty := ⟨r₀, hr₀⟩
  refine ⟨R.inf' hRne δ, (Finset.lt_inf'_iff hRne).2 hδ, fun m u E₀ hu hfl hE ↦ ?_⟩
  obtain ⟨r, hr, hdat⟩ := hR m
  set c : ℝ × ℝ := ((m.1 : ℝ), (m.2 : ℝ))
  -- The window `z ↦ u k (z + c)` solves the Floer equation of the translated data, whose energy
  -- density is a translate; on the unit disc these are the data translated by `r`.
  have hfw (k : ℕ) :
      ω.floerEnergyDensity (fun y ↦ Ks (y + c)) (fun y ↦ Kt (y + c)) (fun y ↦ u k (y + c)) =
        fun y ↦ ω.floerEnergyDensity Ks Kt (u k) (y + c) :=
    funext (ω.floerEnergyDensity_comp_add_right Ks Kt (u k) c)
  obtain ⟨ψ, hψ, Z, hconc, hbd, v, hlim⟩ := hconv r hr (Ks' := fun y ↦ Ks (y + c))
    (Kt' := fun y ↦ Kt (y + c)) (J' := fun y ↦ J (y + c)) (u := fun k y ↦ u k (y + c))
    (E₀ := E₀) hdat
    (fun k ↦ ((hu k).comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn)
    (fun k y hy ↦ by
      rw [ω.perturbedMFDeriv_comp_add_right]
      exact hfl k (y + c)
        (mem_ball_iff_norm.2 (by rwa [add_sub_cancel_right, ← mem_ball_zero_iff])))
    (fun k ↦ by
      rw [hfw]
      exact (((continuous_floerEnergyDensity_of_contDiffOn_inChartAt hXs hXt
        ((hu k).of_le (by norm_num))).comp (continuous_id.add continuous_const)).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
    (fun k ↦ by
      simp only [hfw]
      rw [setIntegral_ball_comp_add_right, zero_add]
      exact hE k)
  -- Carry the conclusions back from the window to the plane.
  refine ⟨ψ, Z, fun y ↦ e (v (y - c)), hψ, fun z hz ε hε ↦ (hconc z hz ε hε).mono fun k hk ↦ ?_,
    fun C hC hCZ ↦ ?_, (hlim.comp (· - c) (mapsTo_preimage _ _)
      (continuous_sub_right _).continuousOn).congr fun k y _ ↦ ?_⟩
  · simp only [hfw] at hk
    exact (Finset.inf'_le δ hr).trans hk
  · obtain ⟨A, hA⟩ := hbd _ (hC.image (continuous_sub_right c)) (image_subset_iff.2 hCZ)
    refine ⟨A, fun k y hy ↦ ?_⟩
    simpa [hfw] using hA k (y - c) (mem_image_of_mem _ hy)
  · simp

/-- The windows of the compactness theorems on the cylinder, for solutions on bands. With the data
of {name}`exists_pos_forall_subseq_ball_add_int`, let the $`u_k` solve the Floer equation on the
bands $`a_k \le s \le b_k`, with $`a_k \to -\infty` and $`b_k \to \infty`, with energy at most
$`E_0` over each unit disc about an integer point lying there. Every unit disc about an integer
point lies in all these bands from some index on, so the conclusion of
{name}`exists_pos_forall_subseq_ball_add_int` holds on it, with energy at least $`\delta` of the
densities restricted to the bands concentrating at the points of $`Z + c`. -/
private theorem exists_pos_forall_subseq_ball_add_int_Icc (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {R : Finset (ℤ × ℤ)}
    (hcB : ∀ r ∈ R, ∃ c > 0, ∃ B, ∀ z ∈ closedBall ((r.1 : ℝ), (r.2 : ℝ)) 1, ∀ x,
      (∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hR : ∀ m : ℤ × ℤ, ∃ r ∈ R, ∀ z ∈ ball (0 : ℝ × ℝ) 1,
      Ks (z + ((m.1 : ℝ), (m.2 : ℝ))) = Ks (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      Kt (z + ((m.1 : ℝ), (m.2 : ℝ))) = Kt (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      J (z + ((m.1 : ℝ), (m.2 : ℝ))) = J (z + ((r.1 : ℝ), (r.2 : ℝ)))) :
    ∃ δ > 0, ∀ ⦃a b : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto a atTop atBot →
      Tendsto b atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, z.1 ∈ Icc (a k) (b k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k (m : ℤ × ℤ), ball ((m.1 : ℝ), (m.2 : ℝ)) 1 ⊆ Icc (a k) (b k) ×ˢ univ →
        ∫ z in ball ((m.1 : ℝ), (m.2 : ℝ)) 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∀ m : ℤ × ℤ, ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → F), StrictMono ψ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop, δ ≤ ∫ y in ball (z + ((m.1 : ℝ), (m.2 : ℝ))) ε,
          (Icc (a (ψ k)) (b (ψ k)) ×ˢ univ).indicator
            (ω.floerEnergyDensity Ks Kt (u (ψ k))) y) ∧
        (∀ C, IsCompact C → C ⊆ (· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z) →
          ∃ A, ∀ k, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (ψ k)) y ≤ A) ∧
        TendstoLocallyUniformlyOn (fun k ↦ e ∘ u (ψ k)) v atTop
          ((· - ((m.1 : ℝ), (m.2 : ℝ))) ⁻¹' (ball 0 1 \ ↑Z)) := by
  obtain ⟨δ, hδ, hwin⟩ := hω.exists_pos_forall_subseq_ball_add_int he he_inj hJ hXs hXt hJt hcB hR
  refine ⟨δ, hδ, fun a b u E₀ ha hb hu hfl hE m ↦ ?_⟩
  set c : ℝ × ℝ := ((m.1 : ℝ), (m.2 : ℝ))
  -- From some index `N` on, the unit disc about `c` lies in the bands `aₖ ≤ s ≤ bₖ`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually_ball_subset_Icc_prod hb c 1)
  have hball (k : ℕ) : ball c 1 ⊆ Icc (a (k + N)) (b (k + N)) ×ˢ univ :=
    hN _ (Nat.le_add_left N k)
  obtain ⟨ψ, Z, v, hψ, hconc, hbd, hlim⟩ := hwin m (u := fun k ↦ u (k + N)) (fun k ↦ hu _)
    (fun k z hz ↦ hfl _ z (hball k hz).1) fun k ↦ hE _ m (hball k)
  refine ⟨fun k ↦ ψ k + N, Z, v, fun _ _ h ↦ Nat.add_lt_add_right (hψ h) N,
    fun z hz ε hε ↦ (hconc z hz ε hε).mono fun k hk ↦ ?_, hbd, hlim⟩
  -- On the unit disc the density is its restriction to the band, which is nonnegative; the
  -- restriction is integrable on discs as the restriction of a continuous density.
  have hint : IntegrableOn (fun y ↦ (Icc (a (ψ k + N)) (b (ψ k + N)) ×ˢ univ).indicator
      (ω.floerEnergyDensity Ks Kt (u (ψ k + N))) (y + c)) (ball z ε) :=
    (((((continuous_floerEnergyDensity_of_contDiffOn_inChartAt hXs hXt
      ((hu _).of_le (by norm_num))).comp (continuous_id.add continuous_const)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall z ε)).mono_set ball_subset_closedBall).indicator
      ((measurableSet_Icc.prod MeasurableSet.univ).preimage (measurable_add_const c))).congr_fun
      (fun y _ ↦ indicator_comp_right (· + c)) measurableSet_ball
  refine (hk.trans_eq (setIntegral_congr_fun (measurableSet_ball.inter measurableSet_ball)
    fun y hy ↦ (indicator_of_mem (hball _ (mem_ball_iff_norm.2 (by
      rw [add_sub_cancel_right]; exact mem_ball_zero_iff.1 hy.2))) _).symm)).trans <|
    (setIntegral_mono_set hint (Eventually.of_forall fun y ↦
      indicator_floerEnergyDensity_nonneg hω hJt (hfl _) _)
      inter_subset_left.eventuallySubset).trans_eq (setIntegral_ball_comp_add_right _ z c ε)

/-- *Assembly of the windows on the cylinder.* For data of period one in $`t` whose restrictions to
the unit discs about the integer points are translates of their restrictions to the discs about the
points of a finite set {lean}`R`, with the constants of tameness and boundedness on the closed unit
discs about the points of {lean}`R`, solutions on bands $`a_k \le s \le b_k` with
$`a_k \to -\infty`, $`b_k \to \infty` and energy at most $`E_0` over the rectangles
$`[a_k, b_k] \times [0, 1)` converge off the translates of finitely many bubbling points. The
compactness theorems on the cylinder below are its cases {lean}`R = {0}`, for data invariant under
all integer translations, and {lean}`R` a finite segment of the real axis, for data independent of
$`s` near the two ends of the cylinder; solutions on the whole cylinder are the case $`a_k = -k`,
$`b_k = k`. -/
private theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_ball_add_int
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    {R : Finset (ℤ × ℤ)}
    (hcB : ∀ r ∈ R, ∃ c > 0, ∃ B, ∀ z ∈ closedBall ((r.1 : ℝ), (r.2 : ℝ)) 1, ∀ x,
      (∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hR : ∀ m : ℤ × ℤ, ∃ r ∈ R, ∀ z ∈ ball (0 : ℝ × ℝ) 1,
      Ks (z + ((m.1 : ℝ), (m.2 : ℝ))) = Ks (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      Kt (z + ((m.1 : ℝ), (m.2 : ℝ))) = Kt (z + ((r.1 : ℝ), (r.2 : ℝ))) ∧
      J (z + ((m.1 : ℝ), (m.2 : ℝ))) = J (z + ((r.1 : ℝ), (r.2 : ℝ)))) :
    ∃ δ > 0, ∀ ⦃a b : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto a atTop atBot →
      Tendsto b atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, z.1 ∈ Icc (a k) (b k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Icc (a k) (b k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Icc (a k) (b k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hwin⟩ :=
    hω.exists_pos_forall_subseq_ball_add_int_Icc he he_inj hJ hXs hXt hJt hcB hR
  refine ⟨δ / 2, half_pos hδ, fun a b u E₀ ha hb hu hper hfl hint hE ↦ ?_⟩
  -- The energy densities, restricted to the bands where the solutions are given, are nonnegative
  -- and of period one in `t`, with energy at most `E₀` over the strip.
  have hf0 (k : ℕ) := indicator_floerEnergyDensity_nonneg hω hJt (hfl k)
  have hf (k : ℕ) := periodic_and_integrableOn_and_setIntegral_indicator_le measurableSet_Icc
    hKsper hKtper (hper k) (hint k) (hE k)
  -- The energy over the unit disc about each integer point in the band is at most `2 * E₀`, so
  -- the windows apply to every subsequence; they are assembled into one subsequence on the
  -- cylinder.
  have hE2 (k : ℕ) (m : ℤ × ℤ) (hm : ball ((m.1 : ℝ), (m.2 : ℝ)) 1 ⊆ Icc (a k) (b k) ×ˢ univ) :
      ∫ z in ball ((m.1 : ℝ), (m.2 : ℝ)) 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ 2 * E₀ := by
    rw [setIntegral_congr_fun measurableSet_ball fun y hy ↦ (indicator_of_mem (hm hy) _).symm]
    exact setIntegral_ball_intCast_le_two_mul_of_periodic (μ := volume) (hf0 k) (hf k).1
      (hf k).2.1 (hf k).2.2 (m.1 : ℝ) m.2
  obtain ⟨φ, Z, w, hφ, hZ, hcard, hconc, hbd, -, hlim⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_of_periodic (F := fun k ↦ e ∘ u k)
      hδ hf0 (fun k ↦ (hf k).1) (fun k ↦ (hf k).2.1) (fun k ↦ (hf k).2.2)
      (fun k s t ↦ by simp [hper])
      (fun k ↦ continuous_floerEnergyDensity_of_contDiffOn_inChartAt hXs hXt
        ((hu k).of_le (by norm_num))) fun m ψ hψ ↦ by
        obtain ⟨φ, Z, v, hφ, hconc, hbd, hlim⟩ := hwin (a := fun k ↦ a (ψ k))
          (b := fun k ↦ b (ψ k)) (u := fun k ↦ u (ψ k)) (ha.comp hψ.tendsto_atTop)
          (hb.comp hψ.tendsto_atTop) (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hE2 _) m
        exact ⟨φ, hφ, Z, v, hconc, hbd, hlim⟩
  -- The limit is read back in `M` through `e`; as a pointwise limit it has period one in `t`.
  have hec : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have hw : ContinuousOn w {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} :=
    hlim.continuousOn (Frequently.of_forall fun n ↦ (hec.comp (hu (φ n)).continuous).continuousOn)
  obtain ⟨v, hv, -, hev, hpt⟩ := isCompact_univ.exists_tendsto_of_tendsto_comp hec.continuousOn
    he_inj.injOn (fun _ _ ↦ .of_forall fun _ ↦ mem_univ _) hw fun z hz ↦ hlim.tendsto_at hz
  have : T2Space M := .of_injective_continuous he_inj hec
  have : Nonempty M := ⟨u 0 0⟩
  have hvv : EqOn (fun y ↦ limUnder atTop fun n ↦ u (φ n) y) v
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := fun y hy ↦ (hpt y hy).limUnder_eq
  refine ⟨φ, Z, fun y ↦ limUnder atTop fun n ↦ u (φ n) y, hφ, hZ, by linarith,
    fun z hz ε hε ↦ ?_, hbd, hv.congr hvv, fun s t ↦ by simp only [hper],
    hlim.congr_right fun y hy ↦ ?_, fun y hy ↦ hvv hy ▸ hpt y hy⟩
  · -- Eventually the disc lies in the band, where the restricted density is the density.
    filter_upwards [hconc z hz ε hε, (ha.comp hφ.tendsto_atTop).eventually_ball_subset_Icc_prod
      (hb.comp hφ.tendsto_atTop) z ε] with n hn han
    exact (half_le_self hδ.le).trans (hn.trans_eq (setIntegral_congr_fun measurableSet_ball
      fun y hy ↦ indicator_of_mem (han hy) _))
  · simp only [comp_apply, hvv hy]
    exact (hev hy).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- A solution on the region $`T \times \mathbb{R}` of the cylinder is a solution on every smaller
region $`S \times \mathbb{R}`, with energy over $`S \times [0, 1)` at most its energy over
$`T \times [0, 1)`. For instance a solution on the whole cylinder is one on every half-cylinder
$`s \ge a` and on every band $`a \le s \le b`, and a solution on a half-cylinder is one on every
band in it. -/
theorem integrableOn_and_setIntegral_prod_le_of_subset (hω : ω.IsNondegenerate)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M} {S T : Set ℝ} {E₀ : ℝ}
    (hT : MeasurableSet T) (hST : S ⊆ T)
    (hfl : ∀ z, z.1 ∈ T → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (T ×ˢ Ico 0 1))
    (hE : ∫ z in T ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt u z ≤ E₀) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt u) (S ×ˢ Ico 0 1) ∧
      ∫ z in S ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt u z ≤ E₀ := by
  have hsub : S ×ˢ Ico (0 : ℝ) 1 ⊆ T ×ˢ Ico 0 1 := prod_mono hST subset_rfl
  exact ⟨hint.mono_set hsub, (setIntegral_mono_set hint (ae_restrict_of_forall_mem
    (hT.prod measurableSet_Ico) fun z hz ↦ floerEnergyDensity_nonneg hω (hJt z _) (hfl z hz.1))
    hsub.eventuallySubset).trans hE⟩

/-- *Floer cylinders in a closed manifold with doubly periodic data converge off finitely many
bubbling points.* Let {lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold
{lean}`M`, let $`e : M \to F` be an injective differentiable map into a normed space, and let
$`K = K_s ds + K_t dt` and $`J(z, x)` be invariant under the translations of the domain by the
integer points $`(m, n)`. Let $`J(z, x)` and the Hamiltonian vector fields of $`K_s` and $`K_t`,
read in the chart at every point, be $`C^2`, with $`J(z, x)` tamed by {lean}`ω`, uniformly tame with
respect to {lean}`e`, $`c \|d e\, v\|^2 \le \omega(v, J v)` with $`c > 0`, and the pushforwards
$`d e (X_{K_s})`, $`d e (X_{K_t})` at most {lean}`B`. There is a threshold $`\delta > 0` with the
following property. Let $`u_k : \mathbb{R} \times \mathbb{R} \to M` be $`C^3` solutions of the Floer
equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)`, of period one in $`t` (that is, maps on the
cylinder $`\mathbb{R} \times S^1`), with integrable Floer energy density over the strip
$`\mathbb{R} \times [0, 1)` and Floer energy
$`\int_{\mathbb{R} \times [0, 1)} \omega(\partial_s u_k - X_{K_s}, \partial_t u_k - X_{K_t}) \le E_0`.
Then there are a subsequence $`\varphi`, a finite set $`Z` in the strip with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`, continuous off the translates
$`Z + (0, n)` of $`Z`, such that along $`\varphi`

* every disc about a point of $`Z` eventually carries Floer energy at least $`\delta`;
* the energy densities are uniformly bounded on every compact set disjoint from the translates
  of $`Z`;
* the solutions converge to $`v` off the translates of $`Z`, locally uniformly after applying
  {lean}`e` and pointwise in {lean}`M`.

No condition is put on the images of the solutions. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_periodic
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (univ ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hKsper : ∀ (m n : ℤ) z, Ks (z + ((m : ℝ), (n : ℝ))) = Ks z)
    (hKtper : ∀ (m n : ℤ) z, Kt (z + ((m : ℝ), (n : ℝ))) = Kt z)
    (hJper : ∀ (m n : ℤ) z, J (z + ((m : ℝ), (n : ℝ))) = J z) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_ball_add_int hω he
      he_inj hJ hXs hXt hJt (fun s t ↦ by simpa using hKsper 0 1 (s, t))
      (fun s t ↦ by simpa using hKtper 0 1 (s, t)) (R := {0})
      (fun _ _ ↦ ⟨c, hc, B, fun z _ x ↦ ⟨hJc z x, hBs z x, hBt z x⟩⟩)
      fun m ↦ ⟨0, Finset.mem_singleton_self _, fun z _ ↦ by
        simp [hKsper, hKtper, hJper, Prod.mk_zero_zero]⟩
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  -- Solutions on the whole cylinder are solutions on the bands `-k ≤ s ≤ k`.
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω hJt MeasurableSet.univ
    (subset_univ (Icc (-(k : ℝ)) k)) (fun z _ ↦ hfl k z) (hint k) (hE k)
  exact hconv (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop hu hper (fun k z _ ↦ hfl k z) (fun k ↦ (hband k).1)
    fun k ↦ (hband k).2

omit [I.Boundaryless] [CompactSpace M] in
/-- The data $`J_t` and $`H_t dt` of a Floer cylinder, read in the chart at {lean}`α` as functions
of $`(s, t)`, are $`C^n` when the structures $`J_t` read in that chart are $`C^n` and {lean}`H` is
$`C^{n+1}`. -/
theorem contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
    (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {n : ℕ∞}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ n (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (α : M) :
    ContDiffOn ℝ n (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target) ∧
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target) := by
  refine ⟨?_, hω.contDiffOn_hamiltonianVectorFieldInChartAt_snd hH α⟩
  rw [funext (Floer.almostComplexInChartAt_comp (I := I) (α := α) (J := J) Prod.snd)]
  exact (hJ α).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩

omit [CompactSpace M] in
/-- *Elliptic regularity of Floer cylinders.* For a nondegenerate two-form {lean}`ω`, a $`C^{n+1}`
Hamiltonian {lean}`H` and almost complex structures $`J_t` that are $`C^n` in the charts of
{lean}`M`, a $`C^1` solution {lean}`g` of the Floer equation
$`\partial_s g + J_t(g) (\partial_t g - X_{H_t}(g)) = 0` is $`C^n`. -/
theorem contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical (hω : ω.IsNondegenerate)
    {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {g : ℝ × ℝ → M} {n : ℕ∞} (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ n (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 g)
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n g := by
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical hH hJ α
  rw [← contMDiffOn_univ]
  exact ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ (fun α ↦ (hreg α).1)
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α) (fun α ↦ (hreg α).2)
    hg.contMDiffOn fun y _ ↦ hgfl y

/-- The integer point of the real axis about which the data of a cylinder, independent of $`s` for
$`s \le a` and for $`s \ge b`, are read on the unit disc about $`(m, n)`: {lean}`m` itself, moved to
the end $`\lfloor a\rfloor - 1` or $`\lceil b\rceil + 1` of the segment between them when it lies
beyond that end. -/
private def endWindowIndex (a b : ℝ) (m : ℤ) : ℤ :=
  if m < ⌊a⌋ - 1 then ⌊a⌋ - 1 else if ⌈b⌉ + 1 < m then ⌈b⌉ + 1 else m

private theorem endWindowIndex_mem (a b : ℝ) (m : ℤ) :
    endWindowIndex a b m ∈ Finset.Icc (min (⌊a⌋ - 1) (⌈b⌉ + 1)) (max (⌊a⌋ - 1) (⌈b⌉ + 1)) := by
  rw [Finset.mem_Icc]
  unfold endWindowIndex
  split_ifs <;> omega

/-- Data on the plane of period one in $`t`, and independent of $`s` for $`s \le a` and for
$`s \ge b`, take on the unit disc about an integer point $`(m, n)` the values they take on the unit
disc about $`(\operatorname{endWindowIndex}(a, b, m), 0)`. -/
private theorem apply_add_eq_apply_add_endWindowIndex {X : Type*} {f : ℝ × ℝ → X} {a b : ℝ}
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) (ha : ∀ s t, s ≤ a → f (s, t) = f (a, t))
    (hb : ∀ s t, b ≤ s → f (s, t) = f (b, t)) (m : ℤ × ℤ) {z : ℝ × ℝ}
    (hz : z ∈ ball (0 : ℝ × ℝ) 1) :
    f (z + ((m.1 : ℝ), (m.2 : ℝ))) = f (z + ((endWindowIndex a b m.1 : ℝ), ((0 : ℤ) : ℝ))) := by
  have hz1 : |z.1| < 1 := by
    simpa [Real.norm_eq_abs] using (norm_fst_le z).trans_lt (mem_ball_zero_iff.1 hz)
  obtain ⟨hl, hr⟩ := abs_lt.1 hz1
  -- Integer translations in `t` do not change the data.
  have ht (s : ℝ) (n : ℤ) (t : ℝ) : f (s, t + n) = f (s, t) := by
    simpa using (show Periodic (fun t ↦ f (s, t)) 1 from fun t ↦ hper s t).int_mul n t
  obtain ⟨x, y⟩ := z
  simp only [Prod.mk_add_mk, Int.cast_zero, add_zero, ht] at hl hr ⊢
  unfold endWindowIndex
  split_ifs with h₁ h₂
  · -- Both points lie in the part `s ≤ a`.
    have hm : (m.1 : ℝ) ≤ ⌊a⌋ - 2 := by exact_mod_cast (by omega : m.1 ≤ ⌊a⌋ - 2)
    rw [ha (x + m.1) y (by linarith [Int.floor_le a]),
      ha (x + ((⌊a⌋ - 1 : ℤ) : ℝ)) y (by push_cast; linarith [Int.floor_le a])]
  · -- Both points lie in the part `s ≥ b`.
    have hm : (⌈b⌉ : ℝ) + 2 ≤ m.1 := by exact_mod_cast (by omega : ⌈b⌉ + 2 ≤ m.1)
    rw [hb (x + m.1) y (by linarith [Int.le_ceil b]),
      hb (x + ((⌈b⌉ + 1 : ℤ) : ℝ)) y (by push_cast; linarith [Int.le_ceil b])]
  · rfl

/-- *Floer solutions on long necks with data independent of $`s` near the ends converge off finitely
many bubbling points.* Let {lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold
{lean}`M`. Let $`K = K_s ds + K_t dt` have $`C^3` components and let $`J(z, x)` be almost complex
structures tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`, all of period one in $`t` and
independent of $`s` for $`s \le a` and for $`s \ge b`: there they are the data at $`(a, t)` and at
$`(b, t)`. Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney
embedding. There is a threshold $`\delta > 0` with the following property. Let
$`\sigma_k \to -\infty` and $`\tau_k \to \infty`, and let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be $`C^3` maps of period one in $`t` which solve the
Floer equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)` on the bands $`\sigma_k \le s \le \tau_k`,
with integrable Floer energy density over the rectangles $`[\sigma_k, \tau_k] \times [0, 1)` and
Floer energy over them at most $`E_0`. Then there are a subsequence $`\varphi`, a finite set $`Z` in
the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one
in $`t`, continuous off the translates $`Z + (0, n)` of $`Z`, such that along $`\varphi` every disc
about a point of $`Z` eventually carries Floer energy at least $`\delta`, the energy densities are
uniformly bounded on every compact set disjoint from the translates of $`Z`, and the solutions
converge to $`v` off the translates of $`Z`, locally uniformly after applying {lean}`e` and
pointwise in {lean}`M`.

Such sequences arise when the necks of a family of Floer data stretch: a solution on a neck
$`0 \le s \le L_k`, read at a height $`R_k` with $`R_k \to \infty` and $`L_k - R_k \to \infty`, is a
solution on the band $`-R_k \le s \le L_k - R_k`. Only the values of the maps on the bands matter.
-/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Icc
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃σ τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      Tendsto τ atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, z.1 ∈ Icc (σ k) (τ k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Icc (σ k) (τ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Icc (σ k) (τ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) :
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α K) (univ ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt) α
  -- On every closed unit disc the structures are uniformly tame and the vector fields bounded.
  have hcB (r : ℤ × ℤ) : ∃ c > 0, ∃ B, ∀ z ∈ closedBall ((r.1 : ℝ), (r.2 : ℝ)) 1, ∀ x,
      (∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B := by
    obtain ⟨c, hc, B, hJc, hB⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le
      (isCompact_closedBall ((r.1 : ℝ), (r.2 : ℝ)) 1)
      (fun α ↦ (hJ α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl)) (fun z _ ↦ hJt z)
      (fun _ _ _ ↦ hKs.contMDiffAt.of_le (by norm_num))
      (fun _ _ _ ↦ hKt.contMDiffAt.of_le (by norm_num)) he
    exact ⟨c, hc, B, fun z hz x ↦ ⟨hJc z hz x, hB z hz x⟩⟩
  -- The windows are read about the finitely many integer points of the real axis between the
  -- ends, moved there by `endWindowIndex`.
  exact exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_ball_add_int hω
    (he.mdifferentiable one_ne_zero) he_inj hJ (hX hKs) (hX hKt) hJt hKsper hKtper
    (R := Finset.Icc (min (⌊a⌋ - 1) (⌈b⌉ + 1)) (max (⌊a⌋ - 1) (⌈b⌉ + 1)) ×ˢ {0})
    (fun r _ ↦ hcB r) fun m ↦ ⟨(endWindowIndex a b m.1, 0),
      Finset.mem_product.2 ⟨endWindowIndex_mem a b m.1, Finset.mem_singleton_self _⟩,
      fun z hz ↦ ⟨apply_add_eq_apply_add_endWindowIndex hKsper hKsa hKsb m hz,
        apply_add_eq_apply_add_endWindowIndex hKtper hKta hKtb m hz,
        apply_add_eq_apply_add_endWindowIndex hJper hJa hJb m hz⟩⟩

/-- *Floer solutions on half-cylinders with data independent of $`s` near the ends converge off
finitely many bubbling points.* Let {lean}`ω` be a nondegenerate two-form on a compact boundaryless
manifold {lean}`M`. Let $`K = K_s ds + K_t dt` have $`C^3` components and let $`J(z, x)` be almost
complex structures tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`, all of period one in
$`t` and independent of $`s` for $`s \le a` and for $`s \ge b`: there they are the data at $`(a, t)`
and at $`(b, t)`. Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the
Whitney embedding. There is a threshold $`\delta > 0` with the following property. Let
$`\sigma_k \to -\infty`, and let $`u_k : \mathbb{R} \times \mathbb{R} \to M` be $`C^3` maps of
period one in $`t` which solve the Floer equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)` on the
half-cylinders $`s \ge \sigma_k`, with integrable Floer energy density over the half-strips
$`[\sigma_k, \infty) \times [0, 1)` and Floer energy over them at most $`E_0`. Then there are a
subsequence $`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`, continuous off the translates
$`Z + (0, n)` of $`Z`, such that along $`\varphi` every disc about a point of $`Z` eventually
carries Floer energy at least $`\delta`, the energy densities are uniformly bounded on every compact
set disjoint from the translates of $`Z`, and the solutions converge to $`v` off the translates of
$`Z`, locally uniformly after applying {lean}`e` and pointwise in {lean}`M`. Such sequences arise
when the pieces of a broken limit are read in coordinates that move with the neck length. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Ici
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃σ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, σ k ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Ici (σ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici (σ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Icc
      hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun σ u E₀ hσ hu hper hfl hint hE ↦ ?_⟩
  -- Solutions on the half-cylinders `s ≥ σₖ` are solutions on the bands `σₖ ≤ s ≤ k`.
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω hJt measurableSet_Ici
    (Icc_subset_Ici_self : Icc (σ k) k ⊆ Ici (σ k)) (hfl k) (hint k) (hE k)
  exact hconv hσ tendsto_natCast_atTop_atTop hu hper (fun k z hz ↦ hfl k z hz.1)
    (fun k ↦ (hband k).1) fun k ↦ (hband k).2

/-- *Floer cylinders in a closed manifold with data independent of $`s` near the ends converge off
finitely many bubbling points.* Let {lean}`ω` be a nondegenerate two-form on a compact boundaryless
manifold {lean}`M`. Let $`K = K_s ds + K_t dt` have $`C^3` components and let $`J(z, x)` be almost
complex structures tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`, all of period one in
$`t` and independent of $`s` for $`s \le a` and for $`s \ge b`: there they are the data at $`(a, t)`
and at $`(b, t)`. The continuation homotopy between two Floer data is such a datum, with $`a = 0`
and $`b = 1`. Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney
embedding. There is a threshold $`\delta > 0` with the following property. Let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be $`C^3` solutions of the Floer equation
$`(du - X_K)^{0,1} = 0` for $`J(z, u)`, of period one in $`t`, with integrable Floer energy density
over the strip $`\mathbb{R} \times [0, 1)` and Floer energy over it at most $`E_0`. Then there are a
subsequence $`\varphi`, a finite set $`Z` in the strip with $`\#Z \cdot \delta \le E_0`, and a map
$`v` of period one in $`t`, continuous off the translates $`Z + (0, n)` of $`Z`, such that along
$`\varphi` every disc about a point of $`Z` eventually carries Floer energy at least $`\delta`, the
energy densities are uniformly bounded on every compact set disjoint from the translates of $`Z`,
and the solutions converge to $`v` off the translates of $`Z`, locally uniformly after applying
{lean}`e` and pointwise in {lean}`M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Icc
      hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  -- Solutions on the whole cylinder are solutions on the bands `-k ≤ s ≤ k`.
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω hJt MeasurableSet.univ
    (subset_univ (Icc (-(k : ℝ)) k)) (fun z _ ↦ hfl k z) (hint k) (hE k)
  exact hconv (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop hu hper (fun k z _ ↦ hfl k z) (fun k ↦ (hband k).1)
    fun k ↦ (hband k).2

/-- *Floer trajectories in a closed manifold converge off finitely many bubbling points.* Let
{lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold {lean}`M`, let {lean}`H` be
a $`C^3` Hamiltonian of period one in time, and let $`J_t(x)` be almost complex structures on the
tangent spaces of {lean}`M`, of period one in $`t`, tamed by {lean}`ω` and $`C^2` in the charts of
{lean}`M`. Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney
embedding. There is a threshold $`\delta > 0` with the following property. Let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be $`C^3` solutions of the Floer equation
$`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0`, of period one in $`t` (that is, Floer
cylinders $`\mathbb{R} \times S^1 \to M`), with integrable Floer energy density over the strip
$`\mathbb{R} \times [0, 1)` and Floer energy over it at most $`E_0`. Then there are a subsequence
$`\varphi`, a finite set $`Z` in the strip with $`\#Z \cdot \delta \le E_0`, and a map $`v` of
period one in $`t`, continuous off the translates $`Z + (0, n)` of $`Z`, such that along $`\varphi`
every disc about a point of $`Z` eventually carries Floer energy at least $`\delta`, the energy
densities are uniformly bounded on every compact set disjoint from the translates of $`Z`, and the
solutions converge to $`v` off the translates of $`Z`, locally uniformly after applying {lean}`e`
and pointwise in {lean}`M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
  hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) (fun _ t ↦ hJper t)
    (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj

end IsNondegenerate

end TauCeti.SmoothTwoForm
