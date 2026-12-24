/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Global
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The limit of the capping family in a closed manifold is a Floer solution

The pair-of-pants product is unital on the right because gluing the negative PSS plane of $`H_1`
into the input at $`1` of the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` gives a cylinder
whose counts compare with continuation maps. The comparison runs along the capping family: the
perturbations $`K_L`, given by
{forward_lean (ns := TauCeti.ThricePuncturedSphere.Puncture)}`Floer.plumbedPerturbation (Pi.single inf (H one)) H one L`,
for neck lengths $`L > 4`, on the capped plane $`S_0 = \mathbb{C} \setminus \{0\}`, with structures
$`J_L`. In a closed manifold $`M`, a sequence of solutions $`u_k` for neck lengths $`L_k` in a
compact window $`C \subseteq (4, \infty)`, of bounded change of capped action, has a subsequence
whose neck lengths converge to some $`L_0 \in C` and which converges on $`S_0` off a finite set
$`Z` of bubbling points, with energy densities eventually bounded near every point of
$`S_0 \setminus Z` (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_capping_ne_zero)}`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_capping_ne_zero`,
in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Global`). This file
proves that for smooth solutions the limit $`v` is itself a member of the family on
$`S_0 \setminus Z`, for the limit neck length: $`v` is $`C^1` on $`S_0 \setminus Z`, it solves
$`(dv - X_{K_{L_0}})^{0,1} = 0` there for $`J_{L_0}`, and the solutions converge to it in $`C^1`, in
the sense that the derivatives of the coordinate expressions in every chart of $`M` converge locally
uniformly. In the same namespace, this is
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_ne_zero)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_ne_zero`.
The point $`1`, where the plane is inserted, is treated like any other point of $`S_0`.

Each $`u_k` is smooth, so its energy density is continuous and hence bounded on every compact set;
together with the eventual local bounds, the energy densities along the subsequence are then
uniformly bounded on every compact subset of $`S_0 \setminus Z`
({name (scope := "TauCeti.Topology.Order.Compact")}`IsCompact.exists_forall_le_of_eventually_nhds`).
The data of the family are $`C^2` in the charts of $`M` jointly in the neck length, the domain point
and the chart coordinate: the structures by hypothesis, and the Hamiltonian vector fields of the
components of $`K_L` because these are $`C^3` jointly in $`(L, z, x)` at every point of $`S_0`
({name}`TauCeti.Floer.contMDiffAt_uncurry_plumbedPerturbation_single_inf_apply`). So the elliptic
$`C^1` convergence theorem over converging parameters applies near every point of
$`S_0 \setminus Z`, in its form for smooth solutions with eventually bounded energy densities, which
also supplies the uniform bounds (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric)}`contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`),
and the limit solves the equation of the limit data $`K_{L_0}`, $`J_{L_0}`. Since the convergence
off $`Z` was obtained on all of $`S_0` at once, no new bubbling point appears in this step.

*The energy of the limit.* No energy is lost off the bubbling points: along a further subsequence
every bubbling point $`z` carries a mass $`m z \ge \delta`, the limit of the energies of small discs
about $`z` minus the energy of $`v` on the punctured disc, with
$`\int_{S_0 \setminus Z} \rho(v) + \sum m(z) \le A + B_1 + (B_0 + B_1 + B_\infty)`, the bound on the
energy of each solution in terms of its change of capped action $`A` and bounds $`|H_r| \le B_r`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero`,
in the same namespace). So the limit $`v` is a member of the family of finite energy on
$`S_0 \setminus Z`, as the removal of its punctures at $`Z` and its convergence to periodic orbits
along the two ends require. This applies the energy accounting over converging parameters in a
closed manifold
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le)}`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`,
in {module}`TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling`), with the energy bound of the
family on the whole capped plane
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_and_setIntegral_floerEnergyDensity_capping_le)}`integrableOn_and_setIntegral_floerEnergyDensity_capping_le`,
in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Global`).

The bubbles at the points of $`Z` are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Bubble`; the
Floer cylinders breaking off along the two ends and the long-neck end $`L \to \infty` are not
treated here.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_ne_zero)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_ne_zero`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate`): solutions of the capping family in a closed
  manifold converge in $`C^1` off finitely many bubbling points of the capped plane to a solution
  for the limit neck length.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate`): the limit has finite energy on the capped plane
  off the bubbling points, and the energy of the solutions splits between the limit and masses of at
  least $`\delta` at the bubbling points.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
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

omit [I.Boundaryless] [CompactSpace M] in
/-- For $`C^{n+1}` Hamiltonians, each component $`(L, z) \mapsto K_L(z)(w)` of the capping family is
$`C^{n+1}` jointly in the neck length $`L > 4`, the point $`z` of the capped plane
$`S_0 = \mathbb{C} \setminus \{0\}` and the target point, so its Hamiltonian vector field is $`C^n`
in every chart of {lean}`M`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_capping (hω : ω.IsNondegenerate) {n : ℕ∞}
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry (Hb r))) (w : ℂ) (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x w))
      ((Ioi 4 ×ˢ {z | equivRealProdCLM.symm z ≠ 0}) ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt
    (fun (p : ℝ × (ℝ × ℝ)) (hp : p ∈ Ioi 4 ×ˢ {z | equivRealProdCLM.symm z ≠ 0}) x ↦
      contMDiffAt_uncurry_plumbedPerturbation_single_inf_apply (n := n + 1) (q := one)
        (by simp) hHb hHbs w hp.1 (eq_endCenter_one_or_of_ne_zero hp.2) x) α

/-- *Solutions of the capping family in a closed manifold converge in $`C^1` off finitely many
bubbling points of the capped plane, to a solution for the limit neck length.* Let {lean}`ω` be a
nondegenerate two-form on a closed manifold {lean}`M`, let {lean}`Hb` be period-one $`C^3`
Hamiltonians with $`|\mathrm{Hb}(r)| \le \mathrm{Bb}(r)`, and let $`K_L` be the datum obtained by
plumbing the negative plane with Hamiltonian {lean}`Hb one` into the input end at $`1` of the pair
of pants with Hamiltonians {lean}`Hb`, along a neck of length $`L`. Let $`J_L(z, x)` be structures
on the tangent spaces of {lean}`M`, tamed by {lean}`ω` for $`L` in a compact window
$`C \subseteq (4, \infty)` of neck lengths and $`z` in the capped plane
$`S_0 = \mathbb{C} \setminus \{0\}` (in real coordinates), which read in the chart at every point of
{lean}`M` are $`C^2` jointly in $`(L, z, y)` on $`W \times (\text{chart target})` for an open
$`W \supseteq C \times S_0`, and which beyond {lean}`T₀` are structures $`J_q(t, x)` independent of
$`L` in the end coordinates of each end $`q` of $`S = \mathbb{C} \setminus \{0, 1\}`. Let
$`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney embedding, and
over every compact $`D \subseteq S_0` let the structures $`J_L`, $`L \in C`, be uniformly tame with
respect to {lean}`e`. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be
smooth maps from $`S_0` to {lean}`M` solving the Floer equation $`(du - X_{K_{L_k}})^{0,1} = 0`
there for the structures $`J_{L_k}(z, u)`, with $`L_k \in C`. Read $`u_k` in the coordinates
$`(s, t)` of the end at $`0`, and suppose that its loops converge pointwise to $`x_{0k}` as
$`s \to \infty` and to $`x_{\operatorname{inf} k}` as $`s \to -\infty`, that its area density in
these coordinates is integrable over the strip $`\mathbb{R} \times [0, 1]`, and that the change of
capped action
$`\int (u_k \circ \varphi_0)^*\omega + \int_0^1 \mathrm{Hb}(0)(t, x_{0k}(t))\,dt - \int_0^1 \mathrm{Hb}(\infty)(t, x_{\operatorname{inf} k}(t))\,dt`
is at most $`A`. Then there are a subsequence $`\varphi`, a limit $`L_0 \in C` of the neck lengths
$`L_{\varphi n}`, a finite set $`Z \subseteq S_0` with
$`\#Z \cdot \delta \le A + \mathrm{Bb}(1) + \sum_r \mathrm{Bb}(r)` and a map $`v` such that, along
$`\varphi`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta`;
* the energy densities are uniformly bounded on every compact subset of $`S_0 \setminus Z`;
* $`v` is $`C^1` on $`S_0 \setminus Z`, and the solutions converge to $`v` on $`S_0 \setminus Z`,
  locally uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  $`S_0 \setminus Z` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`(dv - X_{K_{L_0}})^{0,1} = 0` on $`S_0 \setminus Z` for
  $`J_{L_0}(z, v)`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_ne_zero
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) → ∃ κ > 0, ∀ L ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J L z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₀ x_inf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, L k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atTop (𝓝 (x₀ k t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atBot (𝓝 (x_inf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ k t)) - (∫ t in 0..1, Hb inf t (x_inf k t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧
        Z.card * δ ≤ A + Bb one + ∑ r, Bb r ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ D, IsCompact D → D ⊆ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z → ∃ A', ∀ n, ∀ y ∈ D,
          ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J L₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap := by
  set S₀ := {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 0}
  have hS₀ : IsOpen S₀ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hX := contDiffOn_hamiltonianVectorFieldInChartAt_capping (n := 2) hω hHb hHbs
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_capping_ne_zero hHb hHbs hBb hW hC
      hC₄ hCW hJ hJt hJc hJe he he_inj
  refine ⟨δ, hδ, fun L u x₀ x_inf A hLC hu hfl hx₀ hx_inf hAr hA ↦ ?_⟩
  obtain ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, hZ, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hLC (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx₀ hx_inf hAr hA
  -- Off the bubbling points, the limit is a `C¹` solution for the limit neck length, and the
  -- energy densities are bounded on compact sets along the whole subsequence.
  obtain ⟨hvC1, hdconv, hvfl, hbd'⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (Ks := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x 1)
      (Kt := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x Complex.I)
      (hS₀.sdiff Z.finite_toSet.isClosed) isCompact_univ (hW.inter (isOpen_Ioi.prod hS₀))
      (subset_inter ((prod_mono subset_rfl sdiff_subset).trans hCW)
        (prod_mono hC₄ sdiff_subset))
      (fun α _ ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hX 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hX Complex.I α).mono (prod_mono inter_subset_right subset_rfl))
      he.continuous.continuousOn he_inj.injOn (fun L hL z hz ↦ hJt L hL z hz.1)
      (p := fun n ↦ L (φ n)) (fun n ↦ hLC (φ n)) hL₀ hLφ
      (fun n ↦ (hu (φ n)).mono sdiff_subset) (fun _ ↦ mapsTo_univ _ _)
      (fun n z hz ↦ hfl (φ n) z hz.1) hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, hZ, hcard, hconc, hbd', hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩


/-- *The energy of the limit of the capping family, and of its bubbling points.* Under the
hypotheses of {name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_ne_zero`,
there is a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth solutions of
the capping family on the capped plane $`S_0 = \mathbb{C} \setminus \{0\}`, for neck lengths $`L_k`
in the compact window $`C \subseteq (4, \infty)`, whose loops in the coordinates of the end at $`0`
converge to $`x_{0k}` as $`s \to \infty` and to $`x_{\operatorname{inf} k}` as $`s \to -\infty`,
with integrable area density in these coordinates and change of capped action at most $`A`. Then
there are a subsequence $`\varphi`, a limit $`L_0 \in C` of the neck lengths $`L_{\varphi n}`, a
finite set $`Z \subseteq S_0`, a map $`v` and masses $`m` such that, along $`\varphi`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta`;
* $`v` is $`C^1` on $`S_0 \setminus Z`, and the solutions converge to $`v` on $`S_0 \setminus Z`,
  locally uniformly after applying {lean}`e` and pointwise in {lean}`M`, and in $`C^1` in every
  chart of {lean}`M`;
* $`v` solves the Floer equation $`(dv - X_{K_{L_0}})^{0,1} = 0` on $`S_0 \setminus Z` for
  $`J_{L_0}(z, v)`;
* the energy density of $`v` for $`K_{L_0}` is integrable over $`S_0 \setminus Z`;
* every point $`z \in Z` carries a mass $`m z \ge \delta`: for every small $`\varepsilon > 0` the
  energy of $`u_{\varphi n}` over the disc $`B_{\varepsilon}(z)` converges to $`m(z)` plus the
  energy of $`v` over the punctured disc;
* the energy of $`v` over $`S_0 \setminus Z` and the masses together are at most
  $`A + \mathrm{Bb}(1) + \sum_r \mathrm{Bb}(r)`, the bound on the energy of each solution.

In particular the limit $`v` is a member of the family for the neck length $`L_0`, of finite energy,
on the capped plane punctured at the bubbling points. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) → ∃ κ > 0, ∀ L ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J L z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₀ x_inf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, L k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atTop (𝓝 (x₀ k t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atBot (𝓝 (x_inf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ k t)) - (∫ t in 0..1, Hb inf t (x_inf k t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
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
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤
          A + Bb one + ∑ r, Bb r := by
  set S₀ := {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 0}
  have hS₀ : IsOpen S₀ := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hX := contDiffOn_hamiltonianVectorFieldInChartAt_capping (n := 2) hω hHb hHbs
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_capping_ne_zero hHb hHbs hBb
      hW hC hC₄ hCW hJ hJt hJc hJe he he_inj
  refine ⟨δ, hδ, fun L u x₀ x_inf A hLC hu hfl hx₀ hx_inf hAr hA ↦ ?_⟩
  obtain ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, hZ, -, hconc, -, hv, hconv, hpt, hdconv, hvfl⟩ :=
    h0 hLC hu hfl hx₀ hx_inf hAr hA
  -- Each solution has integrable energy density on `S₀`, with energy at most
  -- `A + Bb 1 + ∑ r, Bb r`.
  have hEk (k : ℕ) := integrableOn_and_setIntegral_floerEnergyDensity_capping_le hω hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC k)) hBb ((hu k).of_le (by norm_cast))
    (fun z hz ↦ hJt _ (hLC k) z hz _) (hfl k) (hx₀ k) (hx_inf k) (hAr k) (hA k)
    hS₀.measurableSet subset_rfl
  -- Off the bubbling points the energy densities converge, and the bubbling points carry masses.
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (Ks := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x 1)
      (Kt := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x Complex.I) (J := J) isCompact_univ
      (fun α _ ↦ (hX 1 α).continuousOn) (fun α _ ↦ (hX Complex.I α).continuousOn)
      he.continuous.continuousOn he_inj.injOn hS₀ hZ hLφ
      (fun z hz ↦ (isOpen_Ioi.prod hS₀).mem_nhds ⟨hC₄ hL₀, hz.1⟩)
      (fun n z hz ↦ hJt _ (hLC (φ n)) z hz)
      (fun n ↦ (hu (φ n)).mdifferentiableOn (by simp)) (fun _ ↦ mapsTo_univ _ _)
      (fun n z hz ↦ hfl (φ n) z hz) (fun n ↦ (hEk (φ n)).1) (fun n ↦ (hEk (φ n)).2) hconc hv
      (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  exact ⟨φ ∘ ψ, hφ.comp hψ, L₀, hL₀, hLφ.comp hψ.tendsto_atTop, Z, v, m, hZ, hconcψ, hv,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
