/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.AssociativityPath
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of spheres with moving input ends in a closed manifold

The associativity of the pair-of-pants product compares the two broken products
$`(a \star b) \star c` and $`a \star (b \star c)` through a family of four-punctured spheres whose
three inputs sit at moving punctures of $`\mathbb{C}`. A configuration of input ends is a family of
centers $`c(i)` and nonzero scales $`a(i)`; the sphere carries the perturbation datum
{name}`TauCeti.Floer.puncturedSpherePerturbation` of $`c`, $`a`, $`H` and $`Hout`, which is
$`H_i(t) dt` far out on the input end $`i` and $`\mathrm{Hout}(t)\, dt` far out on the output end at
$`\infty`. The truncation $`\Sigma_R`
({name}`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`) cuts the sphere along the circle
$`s = R` of every end.

This file proves the interior part of Gromov–Floer compactness for this family in a closed manifold
$`M`, uniformly over a compact window of configurations, with no condition on where the solutions
take their values. The theorems of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.Manifold`
assume instead that the images stay in a compact subset of one symplectic chart.

The compactness theorem over a compact parameter window in a closed manifold,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset)}`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`
in the namespace {name}`TauCeti.SmoothTwoForm`
({module}`TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`), applies once its hypotheses are
checked for the family.

* *The data in the charts of $`M`.* Along a $`C^3` family of configurations $`p \mapsto (c p, a p)`
  with nonzero scales, the datum is $`C^3` jointly in the parameter, the domain point off the
  centers and the target point
  ({name}`TauCeti.Floer.isOpen_and_contMDiffAt_puncturedSpherePerturbation`), so its Hamiltonian
  vector fields read in the chart at any point of $`M` are $`C^2`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`).
* *The energy bound.* If the discs $`\|w - c i\| < \|a i\| / 2` are pairwise disjoint and lie in
  $`\|w\| \le 2 \exp (2\pi)`, and $`|H i| \le B i`, $`|\mathrm{Hout}| \le \mathrm{Bout}`, the Floer
  energy of a solution over any part of $`\Sigma_R` is at most its topological energy on $`\Sigma_R`
  plus $`\sum_i B(i) + \mathrm{Bout}`, uniformly in the configuration
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le)}`IsNondegenerate.setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le`
  in the namespace {name}`TauCeti.SmoothTwoForm`).
* *The associativity path.* Along the path
  $`\tau \mapsto (\operatorname{associativityCenter}(f, \tau), \operatorname{associativityScale}(f, \tau))`
  joining the two broken products, for a plumbing factor $`0 < f` with $`3 f \le 1`, the separation
  and nonvanishing hypotheses hold automatically. For the structures
  {name}`TauCeti.SmoothTwoForm.Compatible.puncturedSphereAlmostComplex` of the path, built from a
  compatible base structure and period-one $`C^2` end structures, the structures read in the charts
  are $`C^2` in $`(\tau, z, y)` off the centers
  ({name}`TauCeti.SmoothTwoForm.Compatible.contMDiffAt_puncturedSphereAlmostComplex_associativity`,
  read in the charts by
  {name}`TauCeti.Floer.contDiffOn_almostComplexInChartAt_almostComplexStructureAt`), and they are
  tame everywhere ({name}`TauCeti.SmoothTwoForm.Compatible.tames_puncturedSphereAlmostComplex`).

As in {module}`TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`, sizes in $`M` are measured
through an injective differentiable map $`e : M \to F` into a normed space, such as the Whitney
embedding of a closed manifold, with the structures uniformly tame with respect to $`e` and the
pushforwards through $`e` of the Hamiltonian vector fields bounded.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_puncturedSphere)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_puncturedSphere`:
  for a $`C^3` family of configurations over a finite-dimensional normed space of parameters,
  structures $`J_p` which are $`C^2` read in the charts of $`M` near the parameter and domain
  windows, and a compact window $`D` of the domain lying in the truncation $`\Sigma_R` of every
  configuration of the parameter window, there is a threshold $`\delta > 0` such that every sequence
  of solutions with topological energy on $`\Sigma_R` at most $`A` has a subsequence with convergent
  parameters, converging on an open $`\Omega \subseteq D` off a finite set $`Z` with
  $`\#Z \cdot \delta \le A + \sum_i B(i) + \mathrm{Bout}`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_associativity)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_associativity`:
  the same along the associativity path.

In the namespace {name}`TauCeti.SmoothTwoForm.Compatible`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_associativity)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_associativity`:
  the same along the associativity path, for the almost complex structures of the path.

The regularity of the limit, the bubbles at the points of $`Z` and breaking along the ends are not
treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Hout : ℝ → M → ℝ} {e : M → F}

namespace IsNondegenerate

variable {ι : Type*} [Fintype ι] {H : ι → ℝ → M → ℝ}

/-- *Solutions on spheres with moving input ends in a closed manifold converge off finitely many
bubbling points, uniformly over a compact window of configurations.* Let {lean}`ω` be a
nondegenerate two-form on a closed manifold {lean}`M`, let $`H(i)` and {lean}`Hout` be period-one
$`C^3` Hamiltonians with $`|H i| \le B i` and $`|\mathrm{Hout}| \le \mathrm{Bout}`, and let
$`p \mapsto (c p, a p)` be a $`C^3` family of configurations of input ends on an open set {lean}`U`
of a finite-dimensional normed space. Fix a compact window $`C \subseteq U` of parameters at which
the scales are nonzero, the discs $`\|w - c i\| < \|a i\| / 2` are pairwise disjoint and lie in
$`\|w\| \le 2 \exp (2\pi)`, a cutoff $`R \ge 1` and a compact window {lean}`D` of the domain lying
in the truncation $`\Sigma_R` of every configuration of {lean}`C`. Let the structures $`J_p(z, x)`
on the tangent spaces of {lean}`M` be tamed by {lean}`ω` on $`\Sigma_R`, and read in the chart at
every point of {lean}`M` be $`C^2` jointly in $`(p, z, y)` on $`W \times (\text{chart target})` for
an open {lean}`W` containing $`C \times D`. Let $`e : M \to F` be injective and differentiable, with
the structures uniformly tame with respect to {lean}`e` over $`C \times D`,
$`\kappa \|d e(v)\|^2 \le \omega(v, J_p(z) v)` with $`\kappa > 0`, and the pushforwards through
{lean}`e` of the Hamiltonian vector fields of the two components of the datum at most {lean}`L`
there. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be $`C^3` maps
from the sphere minus the centers of the configuration $`p_k \in C` into {lean}`M` solving the Floer
equation for the datum of $`p_k` and the structures $`J_{p_k}` on $`\Sigma_R`, with topological
energy on $`\Sigma_R` at most $`A`, and let $`\Omega \subseteq D` be open. Then there are a
subsequence $`\varphi`, a limit $`p_0 \in C` of the parameters $`p_{\varphi n}` and a finite set
$`Z \subseteq \Omega` with $`\#Z \cdot \delta \le A + (\sum_i B(i) + \mathrm{Bout})` such that,
along $`\varphi`, every disc about a point of $`Z` eventually carries energy at least $`\delta`, the
energy densities are uniformly bounded on every compact subset of $`\Omega \setminus Z`, and the
solutions converge on $`\Omega \setminus Z` to a continuous map $`v`, locally uniformly after
applying {lean}`e` and pointwise in {lean}`M`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_puncturedSphere
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) {B : ι → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {c a : P → ι → ℂ} {U : Set P} (hU : IsOpen U) (hc : ContDiffOn ℝ 3 c U)
    (ha : ContDiffOn ℝ 3 a U) {C : Set P} (hC : IsCompact C) (hCU : C ⊆ U)
    (ha₀ : ∀ p ∈ C, ∀ i, a p i ≠ 0)
    (hsep : ∀ p ∈ C, Pairwise fun i j => ‖a p i‖ / 2 + ‖a p j‖ / 2 ≤ ‖c p i - c p j‖)
    (hout : ∀ p ∈ C, ∀ i, ‖c p i‖ + ‖a p i‖ / 2 ≤ 2 * Real.exp (2 * π)) {R : ℝ} (hR : 1 ≤ R)
    {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : ∀ p ∈ C, D ⊆ equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c p) (a p) R)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c p) (a p) R,
      ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L : ℝ} (hκ : 0 < κ)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hLs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ puncturedSpherePerturbation (c p) (a p) H Hout (equivRealProdCLM.symm z) y 1) x)‖ ≤
        L)
    (hLt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ puncturedSpherePerturbation (c p) (a p) H Hout (equivRealProdCLM.symm z) y
        Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k)
        {z | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i}) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c (p k)) (a (p k)) R,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ puncturedSpherePerturbation (c (p k)) (a (p k)) H Hout
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation (c (p k)) (a (p k)) H Hout
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, (∫ z in equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c (p k)) (a (p k)) R,
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        Real.smoothTransition (R - 1) * ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u k (equivRealProdCLM
            (c (p k) i + a (p k) i * zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u k (equivRealProdCLM
            (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + (∑ i, B i + Bout) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation (c (p (φ n))) (a (p (φ n))) H Hout
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation (c (p (φ n))) (a (p (φ n))) H Hout
            (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ L', IsCompact L' → L' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L', ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation (c (p (φ n))) (a (p (φ n))) H Hout
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation (c (p (φ n))) (a (p (φ n))) H Hout
            (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  set S := {q : P × (ℝ × ℝ) | q.1 ∈ U ∧ (∀ i, a q.1 i ≠ 0) ∧
    ∀ i, equivRealProdCLM.symm q.2 ≠ c q.1 i}
  obtain ⟨hSo, hK⟩ :=
    isOpen_and_contMDiffAt_puncturedSpherePerturbation (I := I) hH hHs hHout hHouts hU hc ha
  have hCDS : C ×ˢ D ⊆ W ∩ S := fun q hq ↦ ⟨hCDW hq, hCU hq.1, ha₀ _ hq.1,
    fun i ↦ ne_of_mem_puncturedSphereTruncation (ha₀ _ hq.1 i) (hDT _ hq.1 hq.2)⟩
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
      (Ks := fun p z x ↦
        puncturedSpherePerturbation (c p) (a p) H Hout (equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦
        puncturedSpherePerturbation (c p) (a p) H Hout (equivRealProdCLM.symm z) x Complex.I)
      he he_inj (hW.inter hSo) hC hD hCDS
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
        (fun q hq x ↦ (hK 1 q hq x).of_le (by norm_num)) α).mono
        (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
        (fun q hq x ↦ (hK Complex.I q hq x).of_le (by norm_num)) α).mono
        (prod_mono inter_subset_right subset_rfl))
      (fun p hp z hz ↦ hJt p hp z (hDT p hp hz)) hκ hJc hLs hLt
  refine ⟨δ, hδ, fun Ω p u A hΩ hΩD hpC hu hfl hA ↦ ?_⟩
  have hΩT (k : ℕ) := hΩD.trans (hDT _ (hpC k))
  -- Over `Ω` the energy density is integrable, with energy at most `A + ∑ i, B i + Bout`.
  have hE (k : ℕ) :=
    hω.integrableOn_and_setIntegral_floerEnergyDensity_puncturedSpherePerturbation_le hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) (ha₀ _ (hpC k))
      (hsep _ (hpC k)) (hout _ (hpC k)) hB hBout ((hu k).of_le (by norm_num)) hR
      (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k) (hA k) (hΩT k)
  exact hconv hΩ hΩD hpC (fun k ↦ (hu k).mono fun z hz i ↦
      ne_of_mem_puncturedSphereTruncation (ha₀ _ (hpC k) i) (hΩT k hz))
    (fun k z hz ↦ hfl k z (hΩT k hz)) (fun k ↦ (hE k).1) fun k ↦ (hE k).2

/-- *Solutions along the associativity path in a closed manifold converge off finitely many bubbling
points.* For a plumbing factor $`0 < f` with $`3 f \le 1`, the configurations
$`\tau \mapsto (\operatorname{associativityCenter}(f, \tau), \operatorname{associativityScale}(f, \tau))`
of the three input ends join the two broken products $`(a \star b) \star c` (for $`\tau \le 0`) and
$`a \star (b \star c)` (for $`\tau \ge 1`). Over a compact window $`C \subseteq \mathbb{R}` of
parameters, with a compact window {lean}`D` of the domain lying in the truncation $`\Sigma_R`,
$`R \ge 1`, of every configuration of {lean}`C`, solutions in a closed manifold of bounded
topological energy on $`\Sigma_R` have a subsequence converging off finitely many bubbling points,
as in
{name}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_puncturedSphere`.
-/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_associativity
    (hω : ω.IsNondegenerate) {H : Fin 3 → ℝ → M → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) {B : Fin 3 → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {f : ℝ} (hf : 0 < f)
    (hf₃ : 3 * f ≤ 1) {C : Set ℝ} (hC : IsCompact C) {R : ℝ} (hR : 1 ≤ R) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D)
    (hDT : ∀ τ ∈ C, D ⊆ equivRealProdCLM.symm ⁻¹'
      puncturedSphereTruncation (associativityCenter f τ) (associativityScale f τ) R)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ C, ∀ z ∈ equivRealProdCLM.symm ⁻¹'
      puncturedSphereTruncation (associativityCenter f τ) (associativityScale f τ) R,
      ∀ x, (hω.symplecticFormAt x).Tames (J τ z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L : ℝ} (hκ : 0 < κ)
    (hJc : ∀ τ ∈ C, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J τ z x v))
    (hLs : ∀ τ ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ puncturedSpherePerturbation (associativityCenter f τ) (associativityScale f τ) H
        Hout (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ τ ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ puncturedSpherePerturbation (associativityCenter f τ) (associativityScale f τ) H
        Hout (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k)
        {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter f (τ k) i}) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter f (τ k)) (associativityScale f (τ k)) R,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ k))
              (associativityScale f (τ k)) H Hout (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ k))
              (associativityScale f (τ k)) H Hout (equivRealProdCLM.symm z) x Complex.I) (u k)
            z).toLinearMap) →
      (∀ k, (∫ z in equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
            (associativityCenter f (τ k)) (associativityScale f (τ k)) R,
          (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        Real.smoothTransition (R - 1) * ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u k (equivRealProdCLM
            (associativityCenter f (τ k) i + associativityScale f (τ k) i *
              zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u k (equivRealProdCLM
            (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + (∑ i, B i + Bout) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ (φ n)))
            (associativityScale f (τ (φ n))) H Hout (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ (φ n)))
            (associativityScale f (τ (φ n))) H Hout (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ L', IsCompact L' → L' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L', ω.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ (φ n)))
            (associativityScale f (τ (φ n))) H Hout (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ (φ n)))
            (associativityScale f (τ (φ n))) H Hout (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
  hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_puncturedSphere
    hH hHs hHout hHouts hB hBout isOpen_univ (contDiff_associativityCenter f).contDiffOn
    (contDiff_associativityScale f).contDiffOn hC (subset_univ C)
    (fun τ _ ↦ associativityScale_ne_zero hf τ)
    (fun τ _ ↦ pairwise_add_le_norm_associativityCenter_sub hf.le hf₃ τ)
    (fun τ _ ↦ norm_associativityCenter_add_le hf.le (by linarith) τ) hR hD hDT hW hCDW hJ hJt
    he he_inj hκ hJc hLs hLt

end IsNondegenerate

namespace Compatible

variable {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- *Solutions along the associativity path in a closed manifold converge off finitely many bubbling
points, for the structures of the path.* Let {lean}`σ` be a two-form on a closed manifold {lean}`M`
compatible with a smooth almost complex structure {lean}`J₀`, and let the input structures
$`J(i, t)` and the output structures $`\mathrm{Jout}(t)` be tamed by {lean}`σ`, of period one in
$`t` and jointly $`C^2` on $`\mathbb{R} \times M`. For a plumbing factor $`0 < f` with $`3 f \le 1`,
take the structures {name}`TauCeti.SmoothTwoForm.Compatible.puncturedSphereAlmostComplex` of the
configurations of the associativity path, and otherwise the hypotheses of
{name}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_associativity` in
the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`: the structures of the path are tame and
regular in the charts of {lean}`M`, so only the uniform tameness with respect to {lean}`e` and the
bound on the Hamiltonian vector fields remain as hypotheses. Then there is a threshold $`\delta > 0`
such that every sequence of solutions for parameters in a compact window {lean}`C` with topological
energy on $`\Sigma_R` at most $`A` has a subsequence whose parameters converge in {lean}`C` and
which converges on an open $`\Omega \subseteq D` off a finite set $`Z` of bubbling points, with
$`\#Z \cdot \delta \le A + (\sum_i B(i) + \mathrm{Bout})`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_associativity
    (h₀ : σ.Compatible J₀) {J : Fin 3 → ℝ → SmoothAlmostComplexStructure I M}
    (hJ : ∀ i t, σ.Tames (J i t)) (hJp : ∀ i, Periodic (J i) 1)
    (hJs : ∀ i, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J i p.1).toEndomorphism p.2)))
    {Jout : ℝ → SmoothAlmostComplexStructure I M} (hJout : ∀ t, σ.Tames (Jout t))
    (hJoutp : Periodic Jout 1)
    (hJouts : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jout p.1).toEndomorphism p.2)))
    {H : Fin 3 → ℝ → M → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) {B : Fin 3 → ℝ} {Bout : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout) {f : ℝ} (hf : 0 < f)
    (hf₃ : 3 * f ≤ 1) {C : Set ℝ} (hC : IsCompact C) {R : ℝ} (hR : 1 ≤ R) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D)
    (hDT : ∀ τ ∈ C, D ⊆ equivRealProdCLM.symm ⁻¹'
      puncturedSphereTruncation (associativityCenter f τ) (associativityScale f τ) R)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L : ℝ} (hκ : 0 < κ)
    (hJc : ∀ τ ∈ C, ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.puncturedSphereAlmostComplex J hJ Jout hJout (associativityCenter f τ)
        (associativityScale f τ) (pairwise_mul_exp_add_le_norm_associativityCenter_sub hf.le hf₃ τ)
        (norm_associativityCenter_add_mul_exp_le hf.le (by linarith) τ)
        (equivRealProdCLM.symm z) x v))
    (hLs : ∀ τ ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ puncturedSpherePerturbation (associativityCenter f τ) (associativityScale f τ) H
        Hout (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ τ ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ puncturedSpherePerturbation (associativityCenter f τ) (associativityScale f τ) H
        Hout (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k)
        {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter f (τ k) i}) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter f (τ k)) (associativityScale f (τ k)) R,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.puncturedSphereAlmostComplex J hJ Jout hJout (associativityCenter f (τ k))
            (associativityScale f (τ k))
            (pairwise_mul_exp_add_le_norm_associativityCenter_sub hf.le hf₃ (τ k))
            (norm_associativityCenter_add_mul_exp_le hf.le (by linarith) (τ k))
            (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ k))
              (associativityScale f (τ k)) H Hout (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ k))
              (associativityScale f (τ k)) H Hout (equivRealProdCLM.symm z) x Complex.I) (u k)
            z).toLinearMap) →
      (∀ k, (∫ z in equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
            (associativityCenter f (τ k)) (associativityScale f (τ k)) R,
          (SmoothBundleForm.eval₂ σ (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        Real.smoothTransition (R - 1) * ((∑ i, ∫ t in (0 : ℝ)..1, H i t (u k (equivRealProdCLM
            (associativityCenter f (τ k) i + associativityScale f (τ k) i *
              zero.cylindricalEndLift (↑R + ↑t * Complex.I))))) -
          ∫ t in (0 : ℝ)..1, Hout t (u k (equivRealProdCLM
            (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I))))) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + (∑ i, B i + Bout) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ (φ n)))
            (associativityScale f (τ (φ n))) H Hout (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ (φ n)))
            (associativityScale f (τ (φ n))) H Hout (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ L', IsCompact L' → L' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L', σ.floerEnergyDensity
          (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ (φ n)))
            (associativityScale f (τ (φ n))) H Hout (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ puncturedSpherePerturbation (associativityCenter f (τ (φ n)))
            (associativityScale f (τ (φ n))) H Hout (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hω := h₀.isNondegenerate
  have hf₁ : f ≤ 1 := by linarith
  -- The parameters and the domain points off the centers of the path form an open set.
  set S := {q : ℝ × (ℝ × ℝ) | ∀ i, equivRealProdCLM.symm q.2 ≠ associativityCenter f q.1 i}
  have hSo : IsOpen S := isOpen_setOf_forall_ne_associativityCenter _
  -- The structures of the path are `C²` jointly in `(τ, z, x)` off the centers.
  have hJ' (q : ℝ × (ℝ × ℝ)) (hq : q ∈ S) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℝ × (ℝ × ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (2 : ℕ∞)
        (fun p : (ℝ × (ℝ × ℝ)) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
          ((h₀.puncturedSphereAlmostComplex J hJ Jout hJout (associativityCenter f p.1.1)
            (associativityScale f p.1.1)
            (pairwise_mul_exp_add_le_norm_associativityCenter_sub hf.le hf₃ p.1.1)
            (norm_associativityCenter_add_mul_exp_le hf.le hf₁ p.1.1)
            (equivRealProdCLM.symm p.1.2)).toEndomorphism p.2)) (q, x) :=
    (h₀.contMDiffAt_puncturedSphereAlmostComplex_associativity Jout hJout (n := 2) hJ hJp hJs
      hJoutp hJouts (f := fun _ ↦ f) (τ := fun p : (ℝ × (ℝ × ℝ)) × M ↦ p.1.1)
      (g := fun p ↦ equivRealProdCLM.symm p.1.2) (b := Prod.snd) (y₀ := (q, x))
      (fun p ↦ pairwise_mul_exp_add_le_norm_associativityCenter_sub hf.le hf₃ p.1.1)
      (fun p ↦ norm_associativityCenter_add_mul_exp_le hf.le hf₁ p.1.1) contMDiffAt_const
      (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffAt
      ((equivRealProdCLM.symm.contDiff.comp contDiff_snd).contMDiff.comp contMDiff_fst).contMDiffAt
      contMDiffAt_snd hf hq).of_le (by norm_num)
  have hCDS : C ×ˢ D ⊆ S := fun q hq i ↦
    ne_of_mem_puncturedSphereTruncation (associativityScale_ne_zero hf q.1 i) (hDT _ hq.1 hq.2)
  exact hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_associativity
    (J := fun τ z ↦ (h₀.puncturedSphereAlmostComplex J hJ Jout hJout (associativityCenter f τ)
      (associativityScale f τ) (pairwise_mul_exp_add_le_norm_associativityCenter_sub hf.le hf₃ τ)
      (norm_associativityCenter_add_mul_exp_le hf.le hf₁ τ)
      (equivRealProdCLM.symm z)).almostComplexStructureAt)
    hH hHs hHout hHouts hB hBout hf hf₃ hC hR hD hDT hSo hCDS
    (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := 2)
      (J := fun q : ℝ × (ℝ × ℝ) ↦ h₀.puncturedSphereAlmostComplex J hJ Jout hJout
        (associativityCenter f q.1)
        (associativityScale f q.1)
        (pairwise_mul_exp_add_le_norm_associativityCenter_sub hf.le hf₃ q.1)
        (norm_associativityCenter_add_mul_exp_le hf.le hf₁ q.1) (equivRealProdCLM.symm q.2)) hJ')
    (fun τ _ z _ x ↦ hω.tames_iff.1 (h₀.tames_puncturedSphereAlmostComplex J hJ Jout hJout _ _
      _) x) he he_inj hκ
    (fun τ hτ z hz x v ↦ by
      simpa only [IsNondegenerate.symplecticFormAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJc τ hτ z hz x v)
    hLs hLt

end Compatible

end TauCeti.SmoothTwoForm
