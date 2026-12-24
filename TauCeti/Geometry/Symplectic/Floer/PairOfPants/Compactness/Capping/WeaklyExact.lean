/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Bubble
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of the capping family in a closed weakly exact manifold

The pair-of-pants product is unital on the right because gluing the negative PSS plane of $`H_1`
into the input at $`1` of the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` gives a cylinder
whose counts compare with continuation maps. The comparison runs along the capping family: the
perturbations
$`K_L = \operatorname{plumbedPerturbation}(\operatorname{Pi.single}(\infty, H_1), H, 1, L)`
({name}`TauCeti.Floer.plumbedPerturbation`), for neck lengths $`L > 4`, on the capped plane
$`S_0 = \mathbb{C} \setminus \{0\}`, with structures $`J_L`.

In a closed manifold, a sequence of smooth solutions for neck lengths in a compact window, of
bounded change of capped action, has a subsequence converging in $`C^1` off a finite set $`Z` of
bubbling points, and every point of $`Z` carries a bubble: a plane holomorphic for the structure
frozen at the limit neck length and the bubbling point, whose area lies between a positive quantum
and the mass lost there (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero)}`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero`).
When the two-form is weakly exact ({name}`TauCeti.IsWeaklyExact`), as the symplectic form of a
closed symplectically aspherical manifold is, such a plane of finite area has area zero
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so $`Z` is
empty and no sphere bubbles off, not even at the point $`1` where the plane is inserted. This file
draws the consequence, in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

* *Compactness without bubbling*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_capping_ne_zero_of_isWeaklyExact)}`exists_tendstoLocallyUniformlyOn_comp_subseq_capping_ne_zero_of_isWeaklyExact`).
  Along a subsequence the neck lengths converge to some $`L_0`, and the solutions converge in $`C^1`
  on compact subsets of the whole capped plane to a $`C^1` solution $`v` for the limit datum
  $`K_{L_0}`, $`J_{L_0}`, whose energy is bounded by the bound on the change of capped action plus
  the bounds of the Hamiltonians.

The energy may still escape along the two ends, where Floer cylinders break off; that breaking is
not treated here, and neither is the long-neck end $`L \to \infty` of the family, which leaves every
compact window.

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
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ} {e : M → F}

/-- *Compactness of the capping family in a closed weakly exact manifold.* Let {lean}`ω` be a
nondegenerate weakly exact two-form on a closed manifold {lean}`M`, let {lean}`Hb` be period-one
$`C^3` Hamiltonians with $`|\mathit{Hb}(r)| \le \mathit{Bb}(r)`, let $`K_L` be the datum obtained by
plumbing the negative plane with Hamiltonian $`\mathit{Hb}(1)` into the input end at $`1` of the
pair of pants with Hamiltonians {lean}`Hb`, along a neck of length {lean}`L`, and let $`J_L(z, x)`
be structures under the hypotheses of the compactness theorem with bubbles
{name}`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero`: $`C^2` in
the charts of {lean}`M` on an open set $`W \supseteq C \times S_0` for a compact window
$`C \subseteq (4, \infty)` and the capped plane $`S_0 = \mathbb{C} \setminus \{0\}`, on {lean}`W`
smooth almost complex structures tamed by {lean}`ω` and uniformly tame over compact subsets,
cylindrical beyond {lean}`T₀` on each end of $`S = \mathbb{C} \setminus \{0, 1\}`; and
$`e : M \to F` is an injective $`C^1` map into a normed space, such as the Whitney embedding. Let
$`u_k` be smooth solutions of $`(du - X_{K_{L_k}})^{0,1} = 0` on $`S_0` for $`J_{L_k}(z, u)` and
$`L_k \in C`, whose loops in the coordinates $`(s, t)` of the end at $`0` converge pointwise to
$`x_{0k}` as $`s \to \infty` and to $`x_{\mathrm{inf},k}` as $`s \to -\infty`, with area density in
these coordinates integrable over the strip $`\mathbb{R} \times [0, 1]` and change of capped action
$`\int (u_k \circ \varphi_0)^*\omega + \int_0^1 \mathit{Hb}(0)(t, x_{0k}(t))\,dt - \int_0^1 \mathit{Hb}(\infty)(t, x_{\mathrm{inf},k}(t))\,dt`
at most {lean}`A`. Then no bubbling occurs: there are a subsequence $`\varphi`, a limit $`L_0 \in C`
of the $`L_{\varphi n}` and a map $`v` such that, along $`\varphi`,

* $`v` is $`C^1` on $`S_0`, and the solutions converge to $`v` on $`S_0`, locally uniformly after
  applying {lean}`e`, and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  $`S_0` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves $`(dv - X_{K_{L_0}})^{0,1} = 0` on $`S_0` for $`J_{L_0}(z, v)`, with integrable energy
  density and energy at most $`A + \mathit{Bb}(1) + \sum_r \mathit{Bb}(r)`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_capping_ne_zero_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ q ∈ W, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ κ > 0, ∀ q ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {x₀ x_inf : ℕ → ℝ → M} {A : ℝ} (hLC : ∀ k, L k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hx₀ : ∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atTop (𝓝 (x₀ k t)))
    (hx_inf : ∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atBot (𝓝 (x_inf k t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
      (univ ×ˢ Icc 0 1))
    (hA : ∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
      (∫ t in 0..1, Hb zero t (x₀ k t)) - (∫ t in 0..1, Hb inf t (x_inf k t)) ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
      ∃ v : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {z | equivRealProdCLM.symm z ≠ 0} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {z | equivRealProdCLM.symm z ≠ 0} ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0}, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J L₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v)
          {z | equivRealProdCLM.symm z ≠ 0} ∧
        ∫ y in {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v y ≤ A + Bb one + ∑ r, Bb r := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero hHb hHbs
      hBb hW hC hC₄ hCW hJ hJt hJ₀ hJc hJe he he_inj
  obtain ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZS, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE,
    hbub⟩ := hcomp hLC hu hfl hx₀ hx_inf harea hA
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(L₀, z) > 0` and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ L₀ hL₀ z (hZS hz)).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt (L₀, z) (hCW ⟨hL₀, hZS hz⟩)) (hJ₀ (L₀, z) (hCW ⟨hL₀, hZS hz⟩)) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hv hconv hpt hdconv hvfl hint_v
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, hφ, L₀, hL₀, hLφ, v, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
