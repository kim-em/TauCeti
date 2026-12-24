/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Bubble
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of pairs of pants with core perturbations in a closed weakly exact manifold

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M` that is weakly exact, its
integral over every sphere vanishing ({name}`TauCeti.IsWeaklyExact`), as for the symplectic form of
a closed symplectically aspherical manifold. Transversality for the pair-of-pants product perturbs
the canonical datum {forward_lean}`K = TauCeti.Floer.pairOfPantsPerturbation H` on
$`S = \mathbb{C} \setminus \{0, 1\}` by Hamiltonian one-forms
$`\delta_p = \delta_{s,p} ds + \delta_{t,p} dt`, depending on a parameter $`p` of a
finite-dimensional space $`P`, supported in a compact set of the interior of the core, with
structures $`J_p`. The counts of the product are counts of solutions of
$`(du - X_{K + \delta_p})^{0,1} = 0` for a regular parameter $`p`.

In general, smooth solutions $`u_k` for parameters in a compact window $`A`, of bounded topological
energy, have a subsequence converging in $`C^1` off a finite set $`Z` of bubbling points, and every
point of $`Z` carries a bubble: a plane holomorphic for the structure frozen at the limit parameter
and the bubbling point, whose area lies between a positive quantum and the mass lost there (in the
namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add)}`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add`).
In a weakly exact manifold such a plane of finite area has area zero
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so $`Z` is
empty and no sphere bubbles off, not even in the support of the core perturbations. This file draws
the consequence, in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

* *Compactness without bubbling*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_pairOfPantsPerturbation_add_of_isWeaklyExact)}`exists_tendstoLocallyUniformlyOn_comp_subseq_pairOfPantsPerturbation_add_of_isWeaklyExact`).
  There is a constant $`c \ge 0`, depending only on the data, such that along a subsequence the
  parameters converge to some $`p_0 \in A`, and the solutions converge in $`C^1` on compact subsets
  of the whole pair of pants to a $`C^1` solution $`v` for the limit parameter, whose energy is at
  most the topological energy bound plus $`B_0 + B_1 + B_{\infty} + c`.

The same conclusion for an abstract family cylindrical on the ends,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.WeaklyExact")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_of_cylindrical_of_isWeaklyExact`,
takes a bound on the Floer energy, its integrability and bounds on the Hamiltonian vector fields as
hypotheses. Here these come from the family, and only the topological energy, read off the
asymptotic loops, is bounded.

The energy may still escape along the three ends, where Floer cylinders break off; that breaking
is not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {e : M → F}

/-- *Compactness of pairs of pants with core perturbations in a closed weakly exact manifold.* Let
{lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M` that is weakly exact, let $`K`
be the pair-of-pants perturbation of period-one $`C^3` Hamiltonians $`H_q` with $`|H_q| \le B_q`,
and let $`\delta_p = \delta_{s,p} ds + \delta_{t,p} dt` be a jointly $`C^3` family of perturbations,
supported for $`p` in a compact window {lean}`A` in a common compact set {lean}`D` of the core, with
structures $`J_p(z, x)` under the hypotheses of the bubble theorem
{name}`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add`:
$`C^2` in the charts of {lean}`M` on an open set $`W \supseteq A \times S`, tamed by {lean}`ω` and
uniformly tame over compact subsets of {lean}`W` lying over $`S`, cylindrical on the three ends,
with every frozen structure $`J_p(z, \cdot)`, $`p \in A`, $`z \in S`, a smooth almost complex
structure; and $`e : M \to F` is an injective $`C^1` map into a normed space, such as the Whitney
embedding. There is a constant $`c \ge 0` with the following property. Let $`u_k` be smooth
solutions of $`(du - X_{K + \delta_{p_k}})^{0,1} = 0` on $`S` for $`J_{p_k}(z, u)` and parameters
$`p_k \in A`, whose end loops converge pointwise to loops $`x_k q`, whose symplectic area densities
are integrable over $`S`, and whose topological energy
$`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_k(q, t))\, dt` is at most {lean}`E`. Then no
bubbling occurs: there are a subsequence $`\varphi`, a limit $`p_0 \in A` of the parameters
$`p_{\varphi n}` and a map $`v` such that, along $`\varphi`,

* $`v` is $`C^1` on $`S`, and the solutions converge to $`v` on $`S`, locally uniformly after
  applying {lean}`e`, and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  $`S` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`(dv - X_{K + \delta_{p_0}})^{0,1} = 0` on $`S` for
  $`J_{p_0}(z, v)`, with integrable energy density and energy at most
  $`E + B_0 + B_1 + B_{\infty} + c`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_pairOfPantsPerturbation_add_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ W → (∀ q ∈ D', q.2 ∈ thricePuncturedSphereReal) →
      ∃ κ > 0, ∀ q ∈ D', ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ v : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          thricePuncturedSphereReal ∧
        (∀ z ∈ thricePuncturedSphereReal, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (thricePuncturedSphereReal ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) thricePuncturedSphereReal ∧
        ∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y ≤ E + ((∑ q, B q) + c) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨c, hc, _, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add
      hH hHs hB hδs hδt hA hD hU hDU hcore hs ht hW hAW hJ hJt hJc hJ₀ hJe he he_inj
  refine ⟨c, hc, fun p u x E hpA hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZS, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE,
    hbub⟩ := hcomp hpA hu hfl hx harea htop
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(p₀, z) > 0` and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ p₀ hp₀ z (hZS hz)).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt (p₀, z) (hAW ⟨hp₀, hZS hz⟩) (hZS hz)) (hJ₀ p₀ hp₀ z (hZS hz)) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hv hconv hpt hdconv hvfl hint_v
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, hφ, p₀, hp₀, hpφ, v, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
