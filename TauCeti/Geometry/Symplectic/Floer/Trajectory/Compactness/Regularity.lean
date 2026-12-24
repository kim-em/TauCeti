/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Compactness.MovingDomain
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.MetricSpace.Pseudo.Prod
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The limit of Floer cylinders in a closed manifold is a Floer cylinder of finite energy

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, such as a closed symplectic
manifold, let $`H` be a Hamiltonian of period one in time and $`J_t` almost complex structures of
period one in $`t`, tamed by $`\omega`. A Floer cylinder is a map
$`u : \mathbb{R} \times \mathbb{R} \to M` of period one in $`t` solving
$`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0`, that is, the Floer equation for the
cylindrical perturbation $`K = H_t dt`; its energy is the integral of the Floer energy density
$`\rho(u)` over the strip $`\mathbb{R} \times [0, 1)`. A sequence of Floer cylinders of energy at
most $`E_0` has a subsequence converging off the translates $`Z + (0, n)` of a finite set $`Z` of
bubbling points in the strip, locally uniformly after an injective $`C^1` map $`e : M \to F` into a
normed space, such as the Whitney embedding. In the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`, this is
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical`.

This file proves that for smooth solutions the limit $`v` is itself a Floer cylinder of finite
energy off the bubbling points, and accounts for the energy lost at them. It does so for Floer data
$`K = K_s ds + K_t dt` and $`J(z, x)` of period one in $`t` and independent of $`s` for $`s \le a`
and for $`s \ge b`, the data of the compactness theorem
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends`).
Such data include the continuation homotopies between two Floer data, whose solutions are the
continuation cylinders of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`. More
generally it does so for solutions on bands $`\sigma_k \le s \le \tau_k` with
$`\sigma_k \to -\infty` and $`\tau_k \to \infty`, the data of
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Icc)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Icc`,
as arise on the necks of a neck-stretching family read at heights moving with the neck length
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Icc)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Icc`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`):
the limit is then a solution on the whole cylinder off the translates of $`Z`, of finite energy over
the whole strip, although no member of the sequence need be. The whole-cylinder statements are the
case $`\sigma_k = -k`, $`\tau_k = k`. Solutions on half-cylinders $`s \ge \sigma_k`, as arise when
the pieces of a broken limit are read in coordinates moving with the neck length, are solutions on
the bands $`\sigma_k \le s \le k`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici`).
For the cylindrical data $`K = H_t dt` and $`J_t` of Floer cylinders, in the same namespace:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical`:
  the limit $`v` is $`C^1` off the translates of $`Z`, solves the Floer equation there, and the
  solutions converge to it in $`C^1`: in the chart at every point of $`M`, the derivatives of the
  coordinate expressions converge locally uniformly where $`v` lies in the chart source.
* The energy of the limit,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical`:
  along a further subsequence every bubbling point $`z \in Z` carries a mass $`m z \ge \delta`, the
  limit of the energies of small discs about $`z` minus the energy of $`v` over the punctured disc,
  and $`\int_{\mathbb{R} \times [0, 1)} \rho(v) + \sum m(z) \le E_0`. So $`v` has finite energy, at
  most $`E_0 - \#Z \cdot \delta`.

The $`C^1` statement applies the elliptic $`C^1` convergence theorem for Floer solutions on varying
domains,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_isComplexLinearMap_of_eventually_subset)}`contMDiffOn_and_isComplexLinearMap_of_eventually_subset`
in the same namespace, on the open set of points off the translates of $`Z`
({name}`TauCeti.isOpen_setOf_fract_snd_notMem`): every such point has a neighbourhood which
eventually lies in the bands, and the compactness theorem bounds the energy densities on compact
sets there. The restrictions of the energy densities to the bands then converge off the translates
of $`Z`
({name (full := TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset)}`tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset`,
in the namespace {name}`TauCeti.SmoothTwoForm`), and they agree with the densities on every disc
eventually. The energy accounting on the cylinder
({name}`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic`),
applied to these restrictions, which are nonnegative and of period one in $`t`
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.indicator_floerEnergyDensity_nonneg`,
{name}`TauCeti.SmoothTwoForm.periodic_and_integrableOn_and_setIntegral_indicator_le`), gives the
masses. These are the inputs of Floer breaking along the ends of the limit and of the bubbles at the
points of $`Z`, which are not treated here.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

section OfEnds

variable {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [I.Boundaryless] [CompactSpace M] in
/-- The Hamiltonian vector field of a $`C^3` perturbation, read in a chart and as a constant family
over the one-point parameter space {name}`Unit`, is $`C^2`. -/
private lemma contDiffOn_hamiltonianVectorFieldInChartAt_unit (hω : ω.IsNondegenerate)
    {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K)) (α : M) :
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry fun (_ : Unit) ↦ K))
      ((univ ×ˢ univ) ×ˢ (extChartAt I α).target) :=
  contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt) α)
    fun _ hq ↦ ⟨mem_univ _, hq.2⟩

/-- *Floer solutions on long necks with data independent of $`s` near the ends converge in $`C^1`
off finitely many bubbling points.* Let {lean}`ω` be a nondegenerate two-form on a compact
boundaryless manifold {lean}`M`. Let $`K = K_s ds + K_t dt` have $`C^3` components and let
$`J(z, x)` be almost complex structures tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`,
all of period one in $`t` and independent of $`s` for $`s \le a` and for $`s \ge b`. Let
$`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney embedding. There
is a threshold $`\delta > 0` with the following property. Let $`\sigma_k \to -\infty` and
$`\tau_k \to \infty`, and let $`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth maps of period
one in $`t` which solve the Floer equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)` on the bands
$`\sigma_k \le s \le \tau_k`, with integrable Floer energy density over the rectangles
$`[\sigma_k, \tau_k] \times [0, 1)` and Floer energy over them at most $`E_0`. Then there are a
subsequence $`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t` such that, along $`\varphi`,
writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries Floer energy at least $`\delta`;
* the energy densities are uniformly bounded on every compact subset of {lean}`G`;
* $`v` is $`C^1` on {lean}`G`, and the solutions converge to $`v` on {lean}`G`, locally uniformly
  after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`(dv - X_K)^{0,1} = 0` for $`J(z, v)` on the whole of {lean}`G`.

Such sequences arise on the necks of a neck-stretching family, read at heights that move with the
neck length. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Icc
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
      Tendsto τ atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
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
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Icc
      hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun σ τ u E₀ hσ hτ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt⟩ :=
    h0 hσ hτ (fun k ↦ (hu k).of_le (by norm_cast)) hper hfl hint hE
  -- The data, as a constant family over a one-point parameter space.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ univ) ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨mem_univ _, hq.2⟩
  -- Off the translates of `Z` every point has a neighbourhood which eventually lies in the bands
  -- and on which the energy densities are bounded, so the elliptic `C¹` convergence theorem on
  -- varying domains applies there.
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_subset (J := fun (_ : Unit) ↦ J)
      (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (isOpen_setOf_fract_snd_notMem Z) isCompact_univ
      (isOpen_univ.prod isOpen_univ)
      (fun α _ ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
      (contDiffOn_hamiltonianVectorFieldInChartAt_unit hω hKs)
      (contDiffOn_hamiltonianVectorFieldInChartAt_unit hω hKt) he.continuous.continuousOn
      he_inj.injOn (p := fun _ ↦ ()) tendsto_const_nhds
      (Ω := fun n ↦ Icc (σ (φ n)) (τ (φ n)) ×ˢ univ)
      (fun y _ ↦ ⟨ball y 1, ball_mem_nhds y one_pos,
        (hσ.comp hφ.tendsto_atTop).eventually_ball_subset_Icc_prod (hτ.comp hφ.tendsto_atTop) y 1⟩)
      (fun _ _ _ ↦ ⟨mem_univ _, mem_univ _⟩) (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
      (fun _ z _ ↦ hJt z) (fun z _ ↦ hJt z) (fun n ↦ (hu (φ n)).contMDiffOn)
      (fun _ ↦ mapsTo_univ _ _) (fun n z hz ↦ hfl (φ n) z hz.1)
      (fun y hy ↦ by
        obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.1
          ((isOpen_setOf_fract_snd_notMem Z).mem_nhds hy)
        obtain ⟨A, hA⟩ := hbd _ (isCompact_closedBall y r) hrG
        exact ⟨closedBall y r, closedBall_mem_nhds y hr, A, .of_forall fun n ↦ hA n⟩)
      hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hvC1, hvper, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- *The energy of the limit of Floer solutions on long necks with data independent of $`s` near the
ends, and of its bubbling points.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Icc`,
there is a threshold $`\delta > 0` with the following property. Let $`\sigma_k \to -\infty` and
$`\tau_k \to \infty`, and let $`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth maps of period
one in $`t` which solve the Floer equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)` on the bands
$`\sigma_k \le s \le \tau_k`, with integrable Floer energy density over the rectangles
$`[\sigma_k, \tau_k] \times [0, 1)` and Floer energy over them at most $`E_0`. Then there are a
subsequence $`\varphi`, a finite set $`Z` in the strip with $`\#Z \cdot \delta \le E_0`, a map $`v`
of period one in $`t` and masses $`m` such that, along $`\varphi`, writing {lean}`G` for the
complement of the translates $`Z + (0, n)` of $`Z`, the conclusions of that theorem hold, and

* the energy density of $`v` is integrable over the whole strip $`\mathbb{R} \times [0, 1)`;
* every point $`z \in Z` carries a mass $`m z \ge \delta`: for every small $`\varepsilon > 0` the
  energy of $`u_{\varphi n}` over the disc $`B_{\varepsilon}(z)` converges to $`m z` plus the energy
  of $`v` over the punctured disc;
* the energy of $`v` over the strip and the masses together are at most $`E_0`.

In particular the limit $`v` is a solution of finite energy, at most $`E_0 - \#Z \cdot \delta`, on
the whole cylinder off the translates of the bubbling points, although no $`u_k` need be a solution
on the whole cylinder. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc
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
      Tendsto τ atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, z.1 ∈ Icc (σ k) (τ k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Icc (σ k) (τ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Icc (σ k) (τ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ := by
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Icc
      hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun σ τ u E₀ hσ hτ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt, hdconv, hvfl⟩ :=
    h1 hσ hτ hu hper hfl hint hE
  have hΩ (y : ℝ × ℝ) (r : ℝ) :=
    (hσ.comp hφ.tendsto_atTop).eventually_ball_subset_Icc_prod (hτ.comp hφ.tendsto_atTop) y r
  -- The energy is accounted for with the densities restricted to the bands, which are
  -- nonnegative and of period one in `t`, with energy at most `E₀` over the strip. On every disc
  -- they eventually agree with the densities.
  set f : ℕ → ℝ × ℝ → ℝ := fun n ↦
    (Icc (σ (φ n)) (τ (φ n)) ×ˢ univ).indicator (ω.floerEnergyDensity Ks Kt (u (φ n)))
  have heq (y : ℝ × ℝ) (r : ℝ) :
      ∀ᶠ n in atTop, EqOn (f n) (ω.floerEnergyDensity Ks Kt (u (φ n))) (ball y r) :=
    (hΩ y r).mono fun _ hn _ hz ↦ indicator_of_mem (hn hz) _
  have hf (n : ℕ) := periodic_and_integrableOn_and_setIntegral_indicator_le measurableSet_Icc
    hKsper hKtper (hper (φ n)) (hint (φ n)) (hE (φ n))
  -- Off the translates of `Z` they converge to the energy density of `v`.
  have hflim : TendstoLocallyUniformlyOn f (ω.floerEnergyDensity Ks Kt v) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} :=
    tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset
      (Ks := fun _ : Unit ↦ Ks) (Kt := fun _ : Unit ↦ Kt) (W := univ ×ˢ univ) isCompact_univ
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_unit hω hKs α).continuousOn)
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_unit hω hKt α).continuousOn)
      he.continuous.continuousOn he_inj.injOn (isOpen_setOf_fract_snd_notMem Z)
      (p := fun _ ↦ ()) tendsto_const_nhds
      (fun _ _ ↦ (isOpen_univ.prod isOpen_univ).mem_nhds ⟨mem_univ _, mem_univ _⟩)
      (fun y _ ↦ ⟨ball y 1, ball_mem_nhds y one_pos, hΩ y 1⟩)
      (fun n ↦ ((hu (φ n)).mdifferentiable (by simp)).mdifferentiableOn)
      (fun _ ↦ mapsTo_univ _ _) hv (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  obtain ⟨ψ, m, hψ, hvint, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic (e := f) hZ
      (fun n ↦ indicator_floerEnergyDensity_nonneg hω hJt (hfl (φ n)))
      (fun n ↦ (hf n).1) (ω.floerEnergyDensity_add_one_of_periodic hKsper hKtper hvper)
      (fun n ↦ (hf n).2.1) (fun n ↦ (hf n).2.2) hflim fun z hz ε hε ↦ by
        filter_upwards [hconc z hz ε hε, heq z ε] with n hn hn'
        rwa [setIntegral_congr_fun measurableSet_ball hn']
  refine ⟨φ ∘ ψ, Z, v, m, hφ.comp hψ, hZ, hcard,
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε),
    fun C hC hCZ ↦ (hbd C hC hCZ).imp fun _ h n ↦ h (ψ n), hv, hvper,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hvint, hδm,
    fun z hz ↦ (hm z hz).mono fun ε hε ↦ hε.congr' ?_, hmE⟩
  -- The masses are read with the densities themselves, which agree with the restricted ones on
  -- every disc eventually.
  exact (hψ.tendsto_atTop.eventually (heq z ε)).mono fun n hn ↦
    setIntegral_congr_fun measurableSet_ball hn

/-- *The energy of the limit of Floer solutions on half-cylinders with data independent of $`s` near
the ends, and of its bubbling points.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Icc`,
there is a threshold $`\delta > 0` with the following property. Let $`\sigma_k \to -\infty`, and let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth maps of period one in $`t` which solve the
Floer equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)` on the half-cylinders $`s \ge \sigma_k`, with
integrable Floer energy density over the half-strips $`[\sigma_k, \infty) \times [0, 1)` and Floer
energy over them at most $`E_0`. Then the conclusions of
{name}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`
hold: there are a subsequence along which the solutions converge in $`C^1` off the translates of a
finite set $`Z` of bubbling points with $`\#Z \cdot \delta \le E_0`, to a solution $`v` on the whole
cylinder off those translates, and masses $`m z \ge \delta` at the points of $`Z` with
$`\int_{\mathbb{R} \times [0, 1)} \rho(v) + \sum m(z) \le E_0`. Such sequences arise when the pieces
of a broken limit are read in coordinates that move with the neck length. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici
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
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, σ k ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Ici (σ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici (σ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc
      hω hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun σ u E₀ hσ hu hper hfl hint hE ↦ ?_⟩
  -- Solutions on the half-cylinders `s ≥ σₖ` are solutions on the bands `σₖ ≤ s ≤ k`.
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω hJt measurableSet_Ici
    (Icc_subset_Ici_self : Icc (σ k) k ⊆ Ici (σ k)) (hfl k) (hint k) (hE k)
  exact h1 hσ tendsto_natCast_atTop_atTop hu hper (fun k z hz ↦ hfl k z hz.1)
    (fun k ↦ (hband k).1) fun k ↦ (hband k).2

/-- *Floer cylinders in a closed manifold with data independent of $`s` near the ends converge in
$`C^1` off finitely many bubbling points.* Let {lean}`ω` be a nondegenerate two-form on a compact
boundaryless manifold {lean}`M`. Let $`K = K_s ds + K_t dt` have $`C^3` components and let
$`J(z, x)` be almost complex structures tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`,
all of period one in $`t` and independent of $`s` for $`s \le a` and for $`s \ge b`, as for a
continuation homotopy. Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as
the Whitney embedding. There is a threshold $`\delta > 0` with the following property. Let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth solutions of the Floer equation
$`(du - X_K)^{0,1} = 0` for $`J(z, u)`, of period one in $`t`, with integrable Floer energy density
over the strip $`\mathbb{R} \times [0, 1)` and Floer energy over it at most $`E_0`. Then there are a
subsequence $`\varphi`, a finite set $`Z` in the strip with $`\#Z \cdot \delta \le E_0`, and a map
$`v` of period one in $`t` such that, along $`\varphi`, writing {lean}`G` for the complement of the
translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries Floer energy at least $`\delta`;
* the energy densities are uniformly bounded on every compact subset of {lean}`G`;
* $`v` is $`C^1` on {lean}`G`, and the solutions converge to $`v` on {lean}`G`, locally uniformly
  after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`(dv - X_K)^{0,1} = 0` for $`J(z, v)` on {lean}`G`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends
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
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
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
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap := by
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Icc
      hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  -- Solutions on the whole cylinder are solutions on the bands `-k ≤ s ≤ k`.
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω hJt MeasurableSet.univ
    (subset_univ (Icc (-(k : ℝ)) k)) (fun z _ ↦ hfl k z) (hint k) (hE k)
  exact h1 (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    hu hper (fun k z _ ↦ hfl k z) (fun k ↦ (hband k).1) fun k ↦ (hband k).2

/-- *The energy of the limit of Floer cylinders with data independent of $`s` near the ends, and of
its bubbling points.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends`,
there is a threshold $`\delta > 0` with the following property. Let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth solutions of the Floer equation
$`(du - X_K)^{0,1} = 0` for $`J(z, u)`, of period one in $`t`, with integrable Floer energy density
over the strip $`\mathbb{R} \times [0, 1)` and Floer energy over it at most $`E_0`. Then there are a
subsequence $`\varphi`, a finite set $`Z` in the strip with $`\#Z \cdot \delta \le E_0`, a map $`v`
of period one in $`t` and masses $`m` such that, along $`\varphi`, writing {lean}`G` for the
complement of the translates $`Z + (0, n)` of $`Z`, the conclusions of that theorem hold, and

* the energy density of $`v` is integrable over the strip;
* every point $`z \in Z` carries a mass $`m z \ge \delta`: for every small $`\varepsilon > 0` the
  energy of $`u_{\varphi n}` over the disc $`B_{\varepsilon}(z)` converges to $`m z` plus the energy
  of $`v` over the punctured disc;
* the energy of $`v` over the strip and the masses together are at most $`E_0`.

In particular the limit $`v` is a solution of finite energy, at most $`E_0 - \#Z \cdot \delta`, off
the translates of the bubbling points. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends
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
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc
      hω hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  -- Solutions on the whole cylinder are solutions on the bands `-k ≤ s ≤ k`.
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω hJt MeasurableSet.univ
    (subset_univ (Icc (-(k : ℝ)) k)) (fun z _ ↦ hfl k z) (hint k) (hE k)
  exact h1 (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    hu hper (fun k z _ ↦ hfl k z) (fun k ↦ (hband k).1) fun k ↦ (hband k).2

end OfEnds

section Cylindrical

variable {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Floer cylinders in a closed manifold converge in $`C^1` off finitely many bubbling points, to a
Floer cylinder.* Let {lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold
{lean}`M`, let {lean}`H` be a $`C^3` Hamiltonian of period one in time, and let $`J_t(x)` be almost
complex structures on the tangent spaces of {lean}`M`, of period one in $`t`, tamed by {lean}`ω` and
$`C^2` in the charts of {lean}`M`. Let $`e : M \to F` be an injective $`C^1` map into a normed
space, such as the Whitney embedding. There is a threshold $`\delta > 0` with the following
property. Let $`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth solutions of the Floer equation
$`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0`, of period one in $`t`, with integrable
Floer energy density over the strip $`\mathbb{R} \times [0, 1)` and Floer energy over it at most
$`E_0`. Then there are a subsequence $`\varphi`, a finite set $`Z` in the strip with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t` such that, along $`\varphi`,
writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries Floer energy at least $`\delta`;
* the energy densities are uniformly bounded on every compact subset of {lean}`G`;
* $`v` is $`C^1` on {lean}`G`, and the solutions converge to $`v` on {lean}`G`, locally uniformly
  after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J_t(v) (\partial_t v - X_{H_t}(v)) = 0` on
  {lean}`G`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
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
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap :=
  hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) (fun _ t ↦ hJper t)
    (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj

/-- *The energy of the limit of Floer cylinders in a closed manifold, and of its bubbling points.*
Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical`,
there is a threshold $`\delta > 0` with the following property. Let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth solutions of the Floer equation
$`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0`, of period one in $`t`, with integrable
Floer energy density over the strip $`\mathbb{R} \times [0, 1)` and Floer energy over it at most
$`E_0`. Then there are a subsequence $`\varphi`, a finite set $`Z` in the strip with
$`\#Z \cdot \delta \le E_0`, a map $`v` of period one in $`t` and masses $`m` such that, along
$`\varphi`, writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`, the
conclusions of that theorem hold, and

* the energy density of $`v` is integrable over the strip;
* every point $`z \in Z` carries a mass $`m z \ge \delta`: for every small $`\varepsilon > 0` the
  energy of $`u_{\varphi n}` over the disc $`B_{\varepsilon}(z)` converges to $`m z` plus the energy
  of $`v` over the punctured disc;
* the energy of $`v` over the strip and the masses together are at most $`E_0`.

In particular the limit $`v` is a Floer cylinder of finite energy, at most
$`E_0 - \#Z \cdot \delta`, off the translates of the bubbling points. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ :=
  hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) (fun _ t ↦ hJper t)
    (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj

end Cylindrical

end TauCeti.SmoothTwoForm.IsNondegenerate
