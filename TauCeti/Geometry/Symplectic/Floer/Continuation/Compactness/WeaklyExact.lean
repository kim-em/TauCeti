/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.WeaklyExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of continuation cylinders in a closed weakly exact manifold

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`. Continuation maps between the
Floer complexes of two period-one Hamiltonians $`H_0` and $`H_1` count continuation cylinders: maps
$`u : \mathbb{R} \times \mathbb{R} \to M` of period one in $`t` solving the Floer equation
$`\partial_s u + J_{(s, t)}(u) (\partial_t u - X_{H_{(s, t)}}(u)) = 0` for the continuation homotopy
$`H_{(s, t)} = H_0(t) + \beta(s) (H_1(t) - H_0(t))` ({name}`TauCeti.Floer.continuationHomotopy`) and
almost complex structures $`J_{(s, t)}` independent of $`s` for $`s \le 0` and for $`s \ge 1`. They
are also the levels that break off along the ends of the families of pairs of pants comparing the
pair-of-pants products of two choices of Floer data.

In general a sequence of continuation cylinders of bounded energy converges, along a subsequence,
off finitely many bubbling points up to the period, each of which carries a plane holomorphic for
the structure frozen there, of area at least a positive quantum and at most the mass lost there (in
the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Bubble")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_continuationHomotopy`).
When $`\omega` is weakly exact ({name}`TauCeti.IsWeaklyExact`), as the symplectic form of a closed
symplectically aspherical manifold is, no bubbling occurs: the sequence has a subsequence converging
in $`C^1` on compact subsets of the whole cylinder to a continuation cylinder of energy at most the
bound (in the same namespace,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_subseq_continuationHomotopy_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_subseq_continuationHomotopy_of_isWeaklyExact`).
This is the case $`a = 0`, $`b = 1` of compactness without bubbling for Floer data independent of
$`s` for $`s \le a` and for $`s \ge b`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_subseq_of_ends_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_subseq_of_ends_of_isWeaklyExact`).

The energy may still escape along the ends $`s \to \pm\infty`, where Floer cylinders of $`H_0` and
of $`H_1` break off; that breaking is not treated here.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the compactness of Floer cylinders and continuation
  cylinders.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {H₀ H₁ : ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Compactness of continuation cylinders in a closed weakly exact manifold.* Let {lean}`ω` be a
nondegenerate two-form on a closed manifold {lean}`M` that is weakly exact, its integral over every
sphere vanishing ({name}`TauCeti.IsWeaklyExact`). Let {lean}`H₀` and {lean}`H₁` be $`C^3`
Hamiltonians of period one in time, and let $`J(z, x)` be almost complex structures on the tangent
spaces of {lean}`M`, tamed by {lean}`ω`, $`C^2` in the charts of {lean}`M`, of period one in $`t`,
independent of $`s` for $`s \le 0` and for $`s \ge 1`, with every frozen structure $`J_z` a smooth
almost complex structure. Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as
the Whitney embedding. Let $`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth continuation
cylinders from {lean}`H₀` to {lean}`H₁`, that is, solutions of the Floer equation
$`\partial_s u + J_z(u) (\partial_t u - X_{H_z}(u)) = 0` for the continuation homotopy $`H_z`, of
period one in $`t`, with integrable Floer energy density over the strip $`\mathbb{R} \times [0, 1)`
and Floer energy over it at most {lean}`E₀`. Then no bubbling occurs: there are a subsequence
$`\varphi` and a map $`v` of period one in $`t` such that, along $`\varphi`,

* the energy densities are uniformly bounded on every compact set;
* $`v` is $`C^1`, and the solutions converge to $`v` locally uniformly after applying {lean}`e`, and
  pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi(n)}` converge to the
  derivative of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of
  points at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` is a continuation cylinder from {lean}`H₀` to {lean}`H₁`, with integrable energy density over
  the strip and energy at most {lean}`E₀`. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_continuationHomotopy_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (hJs : ∀ z, ∃ J' : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J' x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k)) (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      (∀ C, IsCompact C → ∃ A, ∀ n, ∀ y ∈ C,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y ≤ A) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
        (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y ≤ E₀ :=
  hω.exists_tendstoLocallyUniformly_comp_subseq_of_ends_of_isWeaklyExact hW contMDiff_const
    (contMDiff_uncurry_continuationHomotopy hH₀ hH₁) hJ hJt hJs (fun _ _ ↦ rfl)
    (continuationHomotopy_add_one hH₀per hH₁per) hJper (a := 0) (b := 1) (fun _ _ _ ↦ rfl)
    (fun _ t hs ↦ continuationHomotopy_eq_of_nonpos hs t) hJ₀ (fun _ _ _ ↦ rfl)
    (fun _ t hs ↦ continuationHomotopy_eq_of_one_le hs t) hJ₁ he he_inj hu hper hfl hint hE

end TauCeti.SmoothTwoForm.IsNondegenerate
