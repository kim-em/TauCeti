/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Attachment
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import scripts.DocRoles

set_option doc.verso true

/-!
# A level of a bubble tree is attached to its parent at its bubbling point, under small neck energy

Let $`u_n` be Floer solutions in a closed manifold $`M`, for fixed data $`K = K_s ds + K_t dt` and
$`J(z, x)`, and let $`w \mapsto u_n(s_n + \varepsilon_n w)` be rescalings of them. A level of a
bubble tree at a point $`w_0` of the rescaled plane ({name}`TauCeti.SmoothTwoForm.IsBubbleLevel`)
has composed centres $`c_n = s_n + \varepsilon_n s'_n`, composed scales
$`\kappa_n = \varepsilon_n \varepsilon'_n`, bubbling points $`Z` and a sphere $`v`, to which the
maps $`z \mapsto u_n(c_n + \kappa_n z)` converge off $`Z`. Take a second level, of the rescalings at
these composed centres and scales, at any point $`z`, with sphere $`v''` and limit $`q''` at
infinity. When $`z \in Z` is a bubbling point of the parent, this is the configuration of a child
level of the bubble tree ({name}`TauCeti.SmoothTwoForm.IsBubbleTree`), though the theorem asks for
neither the tree nor $`z \in Z`. The bubble tree records the spheres and the masses of the levels,
but not how they fit together. This file proves that they do: under the soft rescaling hypotheses on
the neck between the two levels, the child is attached to its parent at the bubbling point,
$`v(z) = q''`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel`).

The neck between the two levels is the annulus
$`R \kappa_n \varepsilon''_n \le |w - \sigma_n| \le r \kappa_n` of the domain of the solutions,
about the composed centres $`\sigma_n = c_n + \kappa_n s''_n` of the child, which the parent reads
as $`R \varepsilon''_n \le |z - s''_n| \le r`. The hypotheses are those of
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested)}`IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested`,
in the namespace {name}`TauCeti.SmoothTwoForm`, for these centres and scales: the annulus
$`\kappa_n \varepsilon''_n / 4 \le |w - \sigma_n| \le 2 \rho \kappa_n` carries energy less than a
threshold $`\delta` depending only on the data, and the collars at its two ends carry little energy,
the inner collars for large $`R` and the outer ones for small $`r`. The rest is read off the two
levels: the parent converges to $`v` off $`Z`, the child converges to $`v''` near infinity, $`v''`
tends to $`q''` there, the centres $`s''_n` of the child tend to $`z`, and the ratio
$`\varepsilon''_n` of the two scales tends to $`0^+`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel`: a child
  level of a bubble tree is attached to its parent at its bubbling point, under the soft-rescaling
  hypotheses of small energy on the neck between them.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 4.7 (bubbles connect) and the proof of
  Theorem 5.3.1 (the bubble tree of a sequence of pseudoholomorphic spheres).
* T. H. Parker and J. G. Wolfson, _Pseudo-holomorphic maps and bubble trees_, J. Geom. Anal. *3*
  (1993), 63–98.
-/

public section

noncomputable section

open Complex Filter Function Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- *A child level of a bubble tree is attached to its parent at its bubbling point, under small
neck energy.* Under the hypotheses on the data of
{name}`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer`, there is
$`\delta > 0` with the following property. Let $`u_n` be eventually $`C^3` solutions of the Floer
equation on open sets $`\Omega_n \subseteq D`, let $`w \mapsto u_n(s_n + \varepsilon_n w)` be
rescalings with $`\varepsilon_n > 0`, let a level at $`w_0` of these rescalings have composed
centres $`c_n = s_n + \varepsilon_n s'_n`, composed scales
$`\kappa_n = \varepsilon_n \varepsilon'_n`, bubbling points $`Z` and sphere $`v`, and let a level at
a point $`z` of the rescalings at $`c_n` by $`\kappa_n`, such as a bubbling point $`z \in Z` of a
bubble tree, have centres $`s''_n`, scales $`\varepsilon''_n` and sphere $`v''` with limit $`q''` at
infinity, so that its composed centres are $`\sigma_n = c_n + \kappa_n s''_n` and its composed
scales $`\kappa_n \varepsilon''_n`. Suppose that, read in the complex coordinate $`w`, the annulus
$`\kappa_n \varepsilon''_n / 4 \le |w - \sigma_n| \le 2 \rho \kappa_n`, $`\rho > 0`, eventually lies
in $`\Omega_n` and carries energy less than $`\delta`, that for every $`\eta > 0` and all large $`R`
the inner collars
$`R \kappa_n \varepsilon''_n / 2 \le |w - \sigma_n| \le 3 R \kappa_n \varepsilon''_n / 2` eventually
carry energy less than $`\eta`, and that for every $`\eta > 0` and all small $`r > 0` the outer
collars $`r \kappa_n / 2 \le |w - \sigma_n| \le 3 r \kappa_n / 2` eventually carry energy less than
$`\eta`. Then $`v(z) = q''`. -/
theorem IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄
      ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄
      ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄ ⦃z : ℝ × ℝ⦄ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄
      ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' ρ : ℝ⦄,
      IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a'' →
      (∀ᶠ n in atTop, 0 < ε n) → 0 < ρ →
      (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | ε n * ε' n * ε'' n / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | ε n * ε' n * ε'' n / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∫ w in {w : ℂ | R * (ε n * ε' n * ε'' n) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (R * (ε n * ε' n * ε'' n)) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop, ∫ w in {w : ℂ | r * (ε n * ε' n) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (r * (ε n * ε' n)) / 2},
          ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η) →
      v z = q'' := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested he he_inj hV hD hDV hJ hXs hXt hJt
      hc hJc hBs hBt
  refine ⟨δ, hδ, fun u Ω s ε w₀ ε' s' Z v q m' a z ε'' s'' Z'' v'' q'' m'' a'' ρ hpar hch hε hρ hΩ
    hΩD hu hfl hAΩ hE hin hout ↦ ?_⟩
  -- The composed scales `κₙ = εₙ ε'ₙ` of the parent are eventually positive.
  have hκ0 : ∀ᶠ n in atTop, 0 < ε n * ε' n :=
    (hε.and (hpar.tendsto_scale self_mem_nhdsWithin)).mono fun n h ↦ mul_pos h.1 h.2
  -- Near `z`, the points of the plane other than `z` are not bubbling points of the parent.
  have hZ : ∀ᶠ y in 𝓝[≠] z, y ∉ (Z : Set (ℝ × ℝ)) := by
    have h₁ : ∀ᶠ y in 𝓝 z, y ∉ ((Z.erase z : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
      (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with y hy (hyz : y ≠ z) hyZ
    exact hy (by simp [hyZ, hyz])
  have hequiv : Tendsto equivRealProdCLM (𝓝[≠] (equivRealProdCLM.symm z)) (𝓝[≠] z) := by
    simpa [Tendsto] using (equivRealProdCLM.toHomeomorph.map_punctured_nhds_eq
      (equivRealProdCLM.symm z)).le
  -- Near infinity, the points of the plane are not bubbling points of the child.
  have hZ'' : ∀ᶠ w in cocompact ℂ, equivRealProdCLM w ∉ (Z'' : Set (ℝ × ℝ)) :=
    equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact
      Z''.finite_toSet.isCompact.compl_mem_cocompact
  refine h (s := fun n ↦ equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n))
    (c' := fun n ↦ equivRealProdCLM.symm (s n + ε n • s' n))
    (ε := fun n ↦ ε n * ε' n * ε'' n) (κ := fun n ↦ ε n * ε' n)
    (z₀ := equivRealProdCLM.symm z) (f := fun w ↦ v (equivRealProdCLM w))
    (g := fun w ↦ v'' (equivRealProdCLM w)) ?_ hκ0 hρ hΩ hΩD hu hfl hAΩ hE hin hout ?_ ?_ ?_ ?_
    ?_
  · -- The ratio of the two composed scales is the scale `ε''ₙ` of the child.
    refine hch.tendsto_scale.congr' (hκ0.mono fun n hn ↦ ?_)
    exact (mul_div_cancel_left₀ _ hn.ne').symm
  · -- Read in the parent, the centres of the child are its centres `s''ₙ`, which tend to `z`.
    refine ((equivRealProdCLM.symm.continuous.tendsto z).comp hch.tendsto_center).congr'
      (hκ0.mono fun n hn ↦ ?_)
    beta_reduce
    rw [comp_apply, ← map_sub, add_sub_cancel_left, map_smul, inv_smul_smul₀ hn.ne']
  · -- Off `Z`, the parent converges to `v`.
    filter_upwards [hequiv.eventually hZ] with y hy
    refine (hpar.tendstoLocallyUniformlyOn.tendsto_at hy).congr fun n ↦ ?_
    simp only [comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  · simpa [Function.comp_def] using ((hpar.contMDiff.continuous.comp
      equivRealProdCLM.continuous).tendsto
      (equivRealProdCLM.symm z)).mono_left nhdsWithin_le_nhds
  · -- Near infinity, the child converges to `v''`.
    filter_upwards [hZ''] with w hw
    refine (hch.tendstoLocallyUniformlyOn.tendsto_at hw).congr fun n ↦ ?_
    simp only [comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  · exact hch.tendsto_cocompact.comp
      equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact

end TauCeti.SmoothTwoForm
