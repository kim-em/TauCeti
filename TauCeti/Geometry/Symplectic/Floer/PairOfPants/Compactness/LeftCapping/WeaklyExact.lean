/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Bubble
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of the input-exchange family capped at $`0` in a closed weakly exact manifold

The pair-of-pants product is unital on the left because gluing the negative PSS plane of $`H_0` into
the input at $`0` of the pair of pants gives a cylinder whose counts compare with continuation maps.
The comparison runs along the input-exchange family capped at $`0`: the perturbations $`K_c = `
{name}`TauCeti.Floer.cappedExchangePerturbation` $`(H, L, c)`, $`c \in [0, 1]`, at a fixed neck
length $`L > 4`, on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}`, with structures $`J_c`.

In a closed manifold, a sequence of smooth solutions for parameters in a compact window, of bounded
topological energy, has a subsequence converging in $`C^1` off a finite set $`Z` of bubbling points,
and every point of $`Z` carries a bubble: a plane holomorphic for the structure frozen at the limit
parameter and the bubbling point, whose area lies between a positive quantum and the mass lost there
(in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one)}`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one`).
When the two-form is weakly exact ({name}`TauCeti.IsWeaklyExact`), as the symplectic form of a
closed symplectically aspherical manifold is, such a plane of finite area has area zero
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so $`Z` is
empty and no sphere bubbles off, not even at the point $`0` where the plane is inserted. This file
draws the consequence, in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

* *Compactness without bubbling*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_cappedExchange_ne_one_of_isWeaklyExact)}`exists_tendstoLocallyUniformlyOn_comp_subseq_cappedExchange_ne_one_of_isWeaklyExact`).
  Along a subsequence the parameters converge to some $`c_0`, and the solutions converge in $`C^1`
  on compact subsets of the whole capped domain to a $`C^1` solution $`v` for the limit datum
  $`K_{c_0}`, $`J_{c_0}`, whose energy is bounded by the topological energy bound plus the bounds of
  the Hamiltonians.

The energy may still escape along the two ends, where Floer cylinders break off; that breaking is
not treated here.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L : ℝ} {e : M → F}

/-- *Compactness of the input-exchange family capped at $`0` in a closed weakly exact manifold.* Let
{lean}`ω` be a nondegenerate weakly exact two-form on a closed manifold {lean}`M`, let $`H_q` be
period-one $`C^3` Hamiltonians with $`|H_q| \le B_q`, fix a neck length $`L > 4`, let $`K_c` be the
perturbations of the input-exchange family capped at $`0`, and let $`J_c(z, x)` be structures under
the hypotheses of the compactness theorem with bubbles
{name}`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one`: $`C^2`
in the charts of {lean}`M` on an open set $`W \supseteq C \times S_1` for a compact window
$`C \subseteq [0, 1]` and the capped domain $`S_1 = \mathbb{C} \setminus \{1\}`, tamed by {lean}`ω`
and uniformly tame over compact subsets of {lean}`W` off the puncture $`1`, cylindrical beyond
{lean}`T₀` on the input ends and on the output end recentred at {lean}`c`, with every frozen
structure $`J_c(z, \cdot)`, $`c \in C`, $`z \in S_1`, a smooth almost complex structure; and
$`e : M \to F` is an injective $`C^1` map into a normed space, such as the Whitney embedding. Let
$`u_k` be smooth solutions of $`(du - X_{K_{c_k}})^{0,1} = 0` on $`S_1` for $`J_{c_k}(z, u)` and
$`c_k \in C`, whose loops along the input end at $`1` and along the output end recentred at $`c_k`
converge pointwise to loops $`x_{1k}` and $`x_{\infty k}`, with integrable area density over
$`S = \mathbb{C} \setminus \{0, 1\}` and topological energy at most {lean}`A`. Then no bubbling
occurs: there are a subsequence $`\varphi`, a limit $`c_0 \in C` of the $`c_{\varphi n}` and a map
$`v` such that, along $`\varphi`,

* $`v` is $`C^1` on $`S_1`, and the solutions converge to $`v` on $`S_1`, locally uniformly after
  applying {lean}`e`, and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  $`S_1` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation for $`K_{c_0}`, $`J_{c_0}` on $`S_1`, with integrable energy
  density and energy at most $`A + (B_0 + (B_0 + B_1 + B_{\infty}))`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_cappedExchange_ne_one_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, equivRealProdCLM.symm q.2 ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 1) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {c : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {x₁ xinf : ℕ → ℝ → M} {A : ℝ} (hcC : ∀ k, c k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hx₁ : ∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t)))
    (hxinf : ∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
      ∃ v : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {z | equivRealProdCLM.symm z ≠ 1} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {z | equivRealProdCLM.symm z ≠ 1} ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1}, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          {z | equivRealProdCLM.symm z ≠ 1} ∧
        ∫ y in {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y ≤ A + (B zero + ∑ q, B q) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one hH hHs
      hB hL hW hC hC₀₁ hCW hJ hJt hJc hJ₀ hJe hJe' he he_inj
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZS, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE,
    hbub⟩ := hcomp hcC hu hfl hx₁ hxinf harea htop
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(c₀, z) > 0` and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ c₀ hc₀ z (hZS hz)).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt (c₀, z) (hCW ⟨hc₀, hZS hz⟩) (hZS hz)) (hJ₀ c₀ hc₀ z (hZS hz)) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hv hconv hpt hdconv hvfl hint_v
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, hφ, c₀, hc₀, hcφ, v, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
