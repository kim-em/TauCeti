/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The limit of continuation cylinders in a closed manifold is a continuation cylinder

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, such as a closed symplectic
manifold, and let $`H_0`, $`H_1` be Hamiltonians of period one in time. A continuation cylinder from
$`H_0` to $`H_1` is a map $`u : \mathbb{R} \times \mathbb{R} \to M` of period one in $`t` solving
the Floer equation $`\partial_s u + J_z(u) (\partial_t u - X_{H_z}(u)) = 0` for the continuation
homotopy $`H_{(s, t)} = H_0(t) + \beta(s) (H_1(t) - H_0(t))`
({name}`TauCeti.Floer.continuationHomotopy`), with almost complex structures $`J_z` tamed by
$`\omega`, of period one in $`t` and independent of $`s` for $`s \le 0` and for $`s \ge 1`.
Continuation cylinders define the continuation maps between Floer complexes, and they are the levels
that break off along the ends of the families of pairs of pants comparing the pair-of-pants products
of two choices of Floer data.

A sequence of continuation cylinders of energy at most $`E_0` has a subsequence converging off the
translates $`Z + (0, n)` of a finite set $`Z` of bubbling points in the strip
$`\mathbb{R} \times [0, 1)`, locally uniformly after an injective $`C^1` map $`e : M \to F` into a
normed space, such as the Whitney embedding
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Closed")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves that for smooth
solutions the limit $`v` is itself a continuation cylinder of finite energy off the bubbling points,
and accounts for the energy lost at them. In the same namespace:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_continuationHomotopy)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_continuationHomotopy`:
  the limit $`v` is $`C^1` off the translates of $`Z`, solves the Floer equation of the continuation
  homotopy there, and the solutions converge to it in $`C^1`: in the chart at every point of $`M`,
  the derivatives of the coordinate expressions converge locally uniformly where $`v` lies in the
  chart source.
* The energy of the limit,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_continuationHomotopy)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_continuationHomotopy`:
  along a further subsequence every bubbling point $`z \in Z` carries a mass $`m z \ge \delta`, the
  limit of the energies of small discs about $`z` minus the energy of $`v` over the punctured disc,
  and $`\int_{\mathbb{R} \times [0, 1)} \rho(v) + \sum m(z) \le E_0`. So $`v` has finite energy, at
  most $`E_0 - \#Z \cdot \delta`.

Both are the case $`a = 0`, $`b = 1` of the theorems for Floer data of period one in $`t` and
independent of $`s` for $`s \le a` and for $`s \ge b`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends`):
the continuation homotopy of $`C^3` Hamiltonians is $`C^3`
({name}`TauCeti.Floer.contMDiff_uncurry_continuationHomotopy`), of period one in $`t`
({name}`TauCeti.Floer.continuationHomotopy_add_one`), and equal to $`H_0` for $`s \le 0` and to
$`H_1` for $`s \ge 1` ({name}`TauCeti.Floer.continuationHomotopy_eq_of_nonpos`,
{name}`TauCeti.Floer.continuationHomotopy_eq_of_one_le`).

The limit $`v` is a continuation cylinder of finite energy on the whole cylinder minus the
translates of $`Z`. Energy may also escape along the cylinder as $`s \to \pm\infty`, which is how
Floer cylinders break off its ends; that breaking is not treated here. The bubbles at the points of
$`Z` are in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Bubble`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the compactness of Floer cylinders and continuation
  cylinders.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {H₀ H₁ : ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Continuation cylinders in a closed manifold converge in $`C^1` off finitely many bubbling
points, to a continuation cylinder.* Let {lean}`ω` be a nondegenerate two-form on a compact
boundaryless manifold {lean}`M`, let {lean}`H₀` and {lean}`H₁` be $`C^3` Hamiltonians of period one
in time, and let $`J(z, x)` be almost complex structures on the tangent spaces of {lean}`M`, tamed
by {lean}`ω`, $`C^2` in the charts of {lean}`M`, of period one in $`t`, and independent of $`s` for
$`s \le 0` and for $`s \ge 1`. Let $`e : M \to F` be an injective $`C^1` map into a normed space,
such as the Whitney embedding. There is a threshold $`\delta > 0` with the following property. Let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth continuation cylinders from {lean}`H₀` to
{lean}`H₁`, that is, solutions of the Floer equation
$`\partial_s u + J_z(u) (\partial_t u - X_{H_z}(u)) = 0` for the continuation homotopy $`H_z`, of
period one in $`t`, with integrable Floer energy density over the strip $`\mathbb{R} \times [0, 1)`
and Floer energy over it at most $`E_0`. Then there are a subsequence $`\varphi`, a finite set $`Z`
in the strip with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t` such that, along
$`\varphi`, writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries Floer energy at least $`\delta`;
* the energy densities are uniformly bounded on every compact subset of {lean}`G`;
* $`v` is $`C^1` on {lean}`G`, and the solutions converge to $`v` on {lean}`G`, locally uniformly
  after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi(n)}` converge to the
  derivative of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of
  points of {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J_z(v) (\partial_t v - X_{H_z}(v)) = 0` on
  {lean}`G`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y ≤ A) ∧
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
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap :=
  hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends
    contMDiff_const (contMDiff_uncurry_continuationHomotopy hH₀ hH₁) hJ hJt (fun _ _ ↦ rfl)
    (continuationHomotopy_add_one hH₀per hH₁per) hJper (a := 0) (b := 1) (fun _ _ _ ↦ rfl)
    (fun _ t hs ↦ continuationHomotopy_eq_of_nonpos hs t) hJ₀
    (fun _ _ _ ↦ rfl) (fun _ t hs ↦ continuationHomotopy_eq_of_one_le hs t) hJ₁ he he_inj

/-- *The energy of the limit of continuation cylinders in a closed manifold, and of its bubbling
points.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_continuationHomotopy`,
there is a threshold $`\delta > 0` with the following property. Let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth continuation cylinders from {lean}`H₀` to
{lean}`H₁`, of period one in $`t`, with integrable Floer energy density over the strip
$`\mathbb{R} \times [0, 1)` and Floer energy over it at most $`E_0`. Then there are a subsequence
$`\varphi`, a finite set $`Z` in the strip with $`\#Z \cdot \delta \le E_0`, a map $`v` of period
one in $`t` and masses $`m` such that, along $`\varphi`, writing {lean}`G` for the complement of the
translates $`Z + (0, n)` of $`Z`, the conclusions of that theorem hold, and

* the energy density of $`v` is integrable over the strip;
* every point $`z \in Z` carries a mass $`m z \ge \delta`: for every small $`\varepsilon > 0` the
  energy of $`u_{\varphi n}` over the disc $`B_{\varepsilon}(z)` converges to $`m z` plus the energy
  of $`v` over the punctured disc;
* the energy of $`v` over the strip and the masses together are at most $`E_0`.

In particular the limit $`v` is a continuation cylinder of finite energy, at most
$`E_0 - \#Z \cdot \delta`, off the translates of the bubbling points. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y ≤ A) ∧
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
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y) +
          ∑ z ∈ Z, m z ≤ E₀ :=
  hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends
    contMDiff_const (contMDiff_uncurry_continuationHomotopy hH₀ hH₁) hJ hJt (fun _ _ ↦ rfl)
    (continuationHomotopy_add_one hH₀per hH₁per) hJper (a := 0) (b := 1) (fun _ _ _ ↦ rfl)
    (fun _ t hs ↦ continuationHomotopy_eq_of_nonpos hs t) hJ₀
    (fun _ _ _ ↦ rfl) (fun _ t hs ↦ continuationHomotopy_eq_of_one_le hs t) hJ₁ he he_inj

end TauCeti.SmoothTwoForm.IsNondegenerate
