/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Bubble
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of PSS planes in a closed weakly exact manifold

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M` that is weakly exact, its
integral over every sphere vanishing ({name}`TauCeti.IsWeaklyExact`), as for the symplectic form of
a closed symplectically aspherical manifold. Let $`K` be the perturbation
{name}`TauCeti.Floer.PSSPlane.perturbation` of a PSS plane $`p` with end sign $`\varepsilon`, given
by a period-one Hamiltonian $`H` with $`|H| \le B`, and let $`J(z, x)` be structures tamed by
$`\omega`, equal far out on the end to structures $`J_{\infty}(t, x)` in the end coordinates. PSS
planes, the solutions of $`(du - X_K)^{0,1} = 0` on the plane $`\mathbb{C}`, are counted by the
Piunikhin–Salamon–Schwarz maps and by the unit of the pair-of-pants product.

In general, smooth solutions $`u_k` whose capped end actions $`a_k` satisfy $`\varepsilon a_k \le A`
have a subsequence converging in $`C^1` off a finite set $`Z` of bubbling points, and every point of
$`Z` carries a bubble: a plane holomorphic for the structure frozen at the bubbling point, whose
area lies between a positive quantum and the mass lost there (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_pssPlanePerturbation)}`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_pssPlanePerturbation`).
In a weakly exact manifold such a plane of finite area has area zero
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so $`Z` is
empty and no sphere bubbles off. This file draws the consequence, in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

* *Compactness without bubbling*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_subseq_pssPlanePerturbation_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_subseq_pssPlanePerturbation_of_isWeaklyExact`).
  Along a subsequence the solutions converge in $`C^1` on compact subsets of the whole plane to a
  $`C^1` PSS plane $`v` with energy at most $`A + B`.

The energy may still escape along the end, where Floer cylinders break off; that breaking is not
treated here. The same statement for Floer cylinders is, in the same namespace,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.WeaklyExact")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Chapter 12 (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- *Compactness of PSS planes in a closed weakly exact manifold.* Let {lean}`ω` be a nondegenerate
two-form on a closed manifold {lean}`M` that is weakly exact, let $`K` be the perturbation of a PSS
plane {lean}`p` with end sign $`\varepsilon` given by a period-one $`C^3` Hamiltonian {lean}`H` with
$`|H| \le B`, and let $`J(z, x)` be structures on the tangent spaces of {lean}`M`, tamed by
{lean}`ω` and $`C^2` read in the chart at every point of {lean}`M`, which far out on the end are
structures $`J_{\infty}(t, x)` in the end coordinates, and with every frozen structure
$`J(z, \cdot)` a smooth almost complex structure. Let $`e : M \to F` be an injective $`C^1` map into
a normed space, such as the Whitney embedding. Let $`u_k` be smooth solutions of
$`(du - X_K)^{0,1} = 0` on the plane for $`J(z, u)`, whose end loops along the circles
$`\|w\| = \exp(2\pi R)`, each capped by the disc {forward_lean}`uₖ ∘ endDisc R` of the plane that it
bounds, have capped actions converging to $`a_k` as $`R \to \infty`, with $`\varepsilon a_k \le A`.
Then no bubbling occurs: there are a subsequence $`\varphi` and a map $`v` such that, along
$`\varphi`,

* $`v` is $`C^1`, and the solutions converge to $`v` locally uniformly after applying {lean}`e`, and
  pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi(n)}` converge to the
  derivative of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of
  points at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation, with integrable energy density and energy at most $`A + B`. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_pssPlanePerturbation_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {a : ℕ → ℝ}
    {A : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    (ha : ∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
        (𝓝 (a k)))
    (hA : ∀ k, p.endSign * a k ≤ A) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
      Integrable (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) ∧
      ∫ y, ω.floerEnergyDensity (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y ≤ A + B := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_pssPlanePerturbation p
      hH hHs hB hJ hJt hJe hJ₀ he he_inj
  obtain ⟨φ, Z, v, m, hφ, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE, hbub⟩ :=
    hcomp hu hfl ha hA
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ z > 0` and at most
  -- the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ z).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hW (hJt z) (hJ₀ z)
      (hw.of_le (by simp)) hwhol (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, compl_empty, contMDiffOn_univ, tendstoLocallyUniformlyOn_univ,
    mem_univ, forall_const] at hv hconv hpt hvfl
  simp only [Finset.coe_empty, compl_empty, univ_inter] at hdconv
  simp only [Finset.coe_empty, compl_empty, integrableOn_univ] at hint_v
  simp only [Finset.coe_empty, compl_empty, setIntegral_univ, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, v, hφ, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
