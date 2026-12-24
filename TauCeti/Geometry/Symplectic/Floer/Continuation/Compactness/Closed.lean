/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of continuation cylinders in a closed manifold

Let $`\omega` be a nondegenerate two-form on a compact boundaryless manifold $`M`, such as a closed
symplectic manifold. Continuation maps between the Floer complexes of two period-one Hamiltonians
$`H_0` and $`H_1` count _continuation cylinders_: maps $`u : \mathbb{R} \times \mathbb{R} \to M` of
period one in $`t`, that is, maps on the cylinder $`\mathbb{R} \times S^1`, solving the Floer
equation $`\partial_s u + J_{(s, t)}(u) (\partial_t u - X_{H_{(s, t)}}(u)) = 0` for the continuation
homotopy $`H_{(s, t)} = H_0(t) + \beta(s) (H_1(t) - H_0(t))`
({name}`TauCeti.Floer.continuationHomotopy`), which is $`H_0` for $`s \le 0` and $`H_1` for
$`s \ge 1`, and for almost complex structures $`J_{(s, t)}` which are likewise independent of $`s`
for $`s \le 0` and for $`s \ge 1`. Continuation cylinders are also the levels that break off along
the ends of the families of pairs of pants comparing the pair-of-pants products of two choices of
Floer data.

This file proves Gromov–Floer compactness off finitely many bubbling points for continuation
cylinders on the whole cylinder, with one threshold $`\delta`: a sequence of continuation cylinders
of bounded energy has a subsequence converging off the translates $`Z + (0, n)` of a finite set $`Z`
in the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta` at most the energy bound (in the
namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy`).
It is the case $`a = 0`, $`b = 1` of the theorem for Floer data of period one in $`t` and
independent of $`s` for $`s \le a` and $`s \ge b`, in the same namespace,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends`,
whose hypotheses on the Hamiltonian part hold for the continuation homotopy of $`C^3` Hamiltonians:
it is $`C^3` ({name}`TauCeti.Floer.contMDiff_uncurry_continuationHomotopy`), of period one in $`t`
({name}`TauCeti.Floer.continuationHomotopy_add_one`), and equal to $`H_0` for $`s \le 0` and to
$`H_1` for $`s \ge 1` ({name}`TauCeti.Floer.continuationHomotopy_eq_of_nonpos`,
{name}`TauCeti.Floer.continuationHomotopy_eq_of_one_le`). As in
{module}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed`, sizes in $`M` are
measured through an injective $`C^1` map $`e : M \to F` into a normed space, such as the Whitney
embedding; the solutions converge locally uniformly after applying $`e`, and pointwise in $`M`. For
a symplectic vector space target, compactness of continuation cylinders on compact windows of height
at most one is in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness`.

Energy may escape along the cylinder as $`s \to \pm\infty`, which is how broken configurations of a
continuation cylinder and Floer cylinders arise; that is not treated here. The $`C^1` regularity of
the limit and the energy at the bubbling points are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`, and the
bubbles at the points of $`Z` are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Bubble`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the compactness of Floer cylinders and continuation
  cylinders.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {e : M → F}

/-- *Continuation cylinders in a closed manifold converge off finitely many bubbling points.* Let
{lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold {lean}`M`, let {lean}`H₀`
and {lean}`H₁` be $`C^3` Hamiltonians of period one in time, and let $`J(z, x)` be almost complex
structures on the tangent spaces of {lean}`M`, tamed by {lean}`ω`, $`C^2` in the charts of
{lean}`M`, of period one in $`t`, and independent of $`s` for $`s \le 0` and for $`s \ge 1`. Let
$`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney embedding. There
is a threshold $`\delta > 0` with the following property. Let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be $`C^3` continuation cylinders from {lean}`H₀` to
{lean}`H₁`, that is, solutions of the Floer equation
$`\partial_s u + J_z(u) (\partial_t u - X_{H_z}(u)) = 0` for the continuation homotopy $`H_z`, of
period one in $`t`, with integrable Floer energy density over the strip $`\mathbb{R} \times [0, 1)`
and Floer energy over it at most $`E_0`. Then there are a subsequence $`\varphi`, a finite set $`Z`
in the strip with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`, continuous off
the translates $`Z + (0, n)` of $`Z`, such that along $`\varphi` every disc about a point of $`Z`
eventually carries Floer energy at least $`\delta`, the energy densities are uniformly bounded on
every compact set disjoint from the translates of $`Z`, and the solutions converge to $`v` off the
translates of $`Z`, locally uniformly after applying {lean}`e` and pointwise in {lean}`M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy
    (hω : ω.IsNondegenerate) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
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
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
  hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends
      contMDiff_const (contMDiff_uncurry_continuationHomotopy hH₀ hH₁) hJ hJt (fun _ _ ↦ rfl)
      (continuationHomotopy_add_one hH₀per hH₁per) hJper
      (a := 0) (b := 1) (fun _ _ _ ↦ rfl)
      (fun _ t hs ↦ continuationHomotopy_eq_of_nonpos hs t) hJ₀
      (fun _ _ _ ↦ rfl) (fun _ t hs ↦ continuationHomotopy_eq_of_one_le hs t) hJ₁ he he_inj

end TauCeti.SmoothTwoForm.IsNondegenerate
