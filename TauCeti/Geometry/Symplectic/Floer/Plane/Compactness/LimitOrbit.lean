/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Closed
import scripts.DocRoles

set_option doc.verso true

/-!
# The limit of PSS planes in a closed manifold has an asymptotic orbit at its end

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, such as a closed symplectic
manifold, and let $`K` be the perturbation {name}`TauCeti.Floer.PSSPlane.perturbation` of a PSS
plane $`p` with end sign $`\varepsilon`, given by a period-one $`C^3` Hamiltonian $`H` with
$`|H| \le B`. A sequence of smooth PSS planes $`u_k : \mathbb{C} \to M`, solutions of
$`(du - X_K)^{0,1} = 0` whose capped end actions $`a_k` satisfy $`\varepsilon a_k \le A`, has a
subsequence which converges in $`C^1` off a finite set $`Z` of bubbling points to a solution $`v` of
the same equation, of finite energy off $`Z` (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
the theorem on the convergence of the Floer energy density on balls off the bubbling set, in
{module}`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity`).

This file proves that the limit $`v` breaks off a one-periodic orbit at its end: there are a
one-periodic orbit $`x` of the Hamiltonian vector field of $`H` and radii $`R_n \to \infty` such
that the loops $`t \mapsto v(\varphi(\varepsilon R_n + i t))` along the circles
$`\|w\| = \exp (2\pi R_n)`, where $`\varphi` is the end lift of $`p`, converge to $`x`, pointwise in
$`M` and uniformly after applying an injective $`C^1` immersion $`e : M \to F` into a
finite-dimensional normed space, such as the Whitney embedding.

* *Solutions off a bounded set.* The orbit exists for every map $`v` that is $`C^1` and solves the
  Floer equation off a bounded set $`Z` of the plane, with finite energy off $`Z`, for structures
  that are cylindrical on the end beyond a height $`T_0`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_isBounded)}`exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_isBounded`,
  in {module}`TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold`, with its finite-set form
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_finset)}`exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_finset`).
* *The limit of PSS planes.* The limit of the energy theorem is such a map, off its finite set of
  bubbling points
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation)}`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation`).
  The statement keeps the whole conclusion of the energy theorem along the same subsequence, so the
  orbit belongs to the limit configuration whose bubbling points and masses it describes.
* *Convergence along the whole end.* For a $`C^4` Hamiltonian all of whose one-periodic orbits are
  nondegenerate and structures that are $`C^3` in the charts of $`M`, the loops of the limit
  converge as $`R \to \infty`, not only along a sequence, to a single orbit
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation)}`exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation`,
  from
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded)}`exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded`
  in {module}`TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Closed`). So the limit has a
  well-defined asymptotic orbit at its end.

The theorems are in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`. The Floer cylinders
that break off between the solutions and the limit along the end, and the bubbles at the points of
$`Z`, are not treated here.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation)}`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation`:
  along a subsequence, PSS planes in a closed manifold converge in $`C^1` off finitely many bubbling
  points to a PSS plane of finite energy, whose loops along a sequence of circles going to the end
  converge to a one-periodic orbit.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation)}`exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation`:
  for nondegenerate orbits and more regular data, the loops of the limit converge along the whole
  end to one orbit.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  asymptotics of the perturbed planes of the PSS maps.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart)
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- *The limit of PSS planes in a closed manifold has an asymptotic orbit at its end.* Let {lean}`ω`
be a nondegenerate two-form on a closed manifold {lean}`M`, such as a closed symplectic manifold,
let $`K` be the perturbation of a PSS plane {lean}`p` with end sign $`\varepsilon` given by a
period-one $`C^3` Hamiltonian {lean}`H` with $`|H| \le B`, and let $`J(z, x)` be structures on the
tangent spaces of {lean}`M`, tamed by {lean}`ω` and $`C^2` read in the chart at every point of
{lean}`M`, which far out on the end are structures $`J_{\infty}(t, x)` in the end coordinates:
$`J(\varphi(s, t), x) = J_{\infty}(t, x)` for $`s \ge T_0`, where $`\varphi` is the end lift of the
positive plane in real coordinates. Let $`e : M \to F` be an injective $`C^1` map with injective
differential into a finite-dimensional normed space, such as the Whitney embedding. There is a
threshold $`\delta > 0` with the following property. Let $`u_k` be smooth solutions of
$`(du - X_K)^{0,1} = 0` on the plane for $`J(z, u)`, whose end loops along the circles
$`\|w\| = \exp(2\pi R)`, each capped by the disc {forward_lean}`uₖ ∘ endDisc R` of the plane that it
bounds, have capped actions converging to $`a_k` as $`R \to \infty`, with $`\varepsilon a_k \le A`.
Then there are a subsequence $`\varphi`, a finite set $`Z` of the plane, a map $`v` and masses $`m`
with the properties of
{name}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`:

* every disc about a point of $`Z` eventually carries energy at least $`\delta`;
* $`v` is $`C^1` off $`Z`, and the solutions converge to $`v` off $`Z`, locally uniformly after
  applying {lean}`e` and pointwise in {lean}`M`, and in $`C^1` in every chart of {lean}`M`;
* $`v` solves the Floer equation $`(dv - X_K)^{0,1} = 0` off $`Z` for $`J(z, v)`;
* the energy density of $`v` is integrable off $`Z`, every point $`z \in Z` carries a mass
  $`m z \ge \delta`, the limit of the energies over small discs about $`z` minus the energy of $`v`
  over the punctured disc, and the energy of $`v` off $`Z` and the masses together are at most
  $`A + B`;

and moreover there are a one-periodic orbit $`x` of the Hamiltonian vector field of {lean}`H` and
radii $`R_n \to \infty` such that the loops $`t \mapsto v(\varphi_p(\varepsilon R_n + i t))` of the
limit, where $`\varphi_p` is the end lift {lean}`p.cylindricalEndLift`, converge to $`x`, pointwise
in {lean}`M` and uniformly after applying {lean}`e`. -/
theorem
exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, p.endSign * a k ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, m z ≤ A + B ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (equivRealProdCLM
              (p.cylindricalEndLift (↑(p.endSign * R n) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (equivRealProdCLM
              (p.cylindricalEndLift (↑(p.endSign * R n) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  -- The name of the energy theorem fills a whole line, so it starts at the first column.
  obtain ⟨δ, hδ, h0⟩ :=
exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation
    hω p hH hHs hB hJ hJt hJe he he_inj
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE⟩ :=
    h0 hu hfl ha hA
  exact ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE,
    exists_mem_periodicSolutions_tendstoUniformly_pssPlanePerturbation_of_finset hω p hH
      (hHs.of_le (by norm_num)) he he_inj hde (fun α ↦ (hJ α).continuousOn) hJt hJe hv hvfl hint⟩

/-- *The limit of PSS planes in a closed manifold converges to one orbit along its end.* Under the
hypotheses of
{name}`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_finset_pssPlanePerturbation`,
suppose moreover that {lean}`H` is $`C^4` with all its one-periodic orbits nondegenerate, and that
the structures {lean}`J` are $`C^3` read in the chart at every point of {lean}`M`. Then the
subsequence $`\varphi`, the bubbling set $`Z`, the limit $`v` and the masses $`m` of the energy
theorem
{name}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`
can be chosen so that, besides its conclusions, the loops
$`t \mapsto v(\varphi_p(\varepsilon R + i t))` of the limit, where
$`\varphi_p` is the end lift {lean}`p.cylindricalEndLift` and $`\varepsilon` is {lean}`p.endSign`,
converge as $`R \to \infty` to a single one-periodic orbit $`x` of the
Hamiltonian vector field of {lean}`H`, pointwise in {lean}`M` and uniformly after applying
{lean}`e`. -/
theorem
exists_pos_forall_exists_mem_periodicSolutions_atTop_subseq_off_finset_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, p.endSign * a k ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, m z ≤ A + B ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          TendstoUniformly (fun R t ↦ e (v (equivRealProdCLM
            (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ x) atTop ∧
          ∀ t, Tendsto (fun R ↦ v (equivRealProdCLM
            (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  -- The name of the energy theorem fills a whole line, so it starts at the first column.
  obtain ⟨δ, hδ, h0⟩ :=
exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation
    hω p hH (hHs.of_le (by norm_num)) hB (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJe he he_inj
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE⟩ :=
    h0 hu hfl ha hA
  exact ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE,
    exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded hω p hH
      hHs hnd hJ hJt hJe he he_inj hde Z.finite_toSet.isBounded hv hvfl
      hint.setLIntegral_lt_top.ne⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
