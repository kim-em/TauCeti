/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Closed
import scripts.DocRoles

set_option doc.verso true

/-!
# The limit of the pair-of-pants continuation family in a closed manifold is a Floer solution

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and the
homotopy that proves it counts the pairs of pants with continuation necks on their ends: the
perturbations $`K_{L(p)}`, that is {name}`TauCeti.Floer.pairOfPantsContinuationPerturbation` applied
to $`G`, $`H` and $`L(p)` on $`S = \mathbb{C} \setminus \{0, 1\}`, with necks at the positions
$`L(p)` from the inner Hamiltonians $`G_q` to the outer ones $`H_q`, for parameters $`p` in a
finite-dimensional real normed space $`P`, with structures $`J_p`. In a closed manifold $`M`, a
sequence of solutions $`u_k` for parameters $`p_k` in a compact window $`C \subseteq P`, of bounded
topological energy, has a subsequence whose parameters converge to some $`p_0 \in C` and which
converges on $`S` off a finite set $`Z` of bubbling points, with energy densities eventually bounded
near every point of $`S \setminus Z` (the whole-domain compactness theorem of
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Closed`,
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_global`).
This file proves that for smooth solutions the limit $`v` is itself a member of the family on
$`S \setminus Z`, for the limit parameter: $`v` is $`C^1` on $`S \setminus Z`, it solves
$`(dv - X_{K_{L(p_0)}})^{0,1} = 0` there for $`J_{p_0}`, and the solutions converge to it in $`C^1`,
in the sense that the derivatives of the coordinate expressions in every chart of $`M` converge
locally uniformly. In the same namespace, this is
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation`.

Over the compact window $`C` the neck positions are bounded, so beyond a fixed height the
perturbations are the cylindrical data $`H_q(t) dt` of the outer Hamiltonians
({name}`TauCeti.Floer.exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm`),
and the family is cylindrical on the ends with data independent of $`p`. The data of the family are
$`C^2` in the charts of $`M` jointly in the parameter, the domain point and the chart coordinate:
the structures by hypothesis, and the Hamiltonian vector fields of the components of $`K_{L(p)}`
because these are $`C^3` jointly in $`(p, z, x)`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation)}`IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation`
in the namespace {name}`TauCeti.SmoothTwoForm`). So the $`C^1` convergence theorem for families of
Floer pairs of pants cylindrical in the fixed end charts applies (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_of_cylindrical)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_of_cylindrical`,
of {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity`), with the Floer
energy bounded by $`A + \sum_q (B_q + \Delta_q)` whatever the neck positions
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le)}`IsNondegenerate.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le`).

*The energy of the limit.* No energy is lost off the bubbling points: along a further subsequence
every bubbling point $`z` carries a mass $`m z \ge \delta`, the limit of the energies of small discs
about $`z` minus the energy of $`v` on the punctured disc, with
$`\int_{S \setminus Z} \rho(v) + \sum m z \le A + \sum_q (B_q + \Delta_q)`, the bound on the energy
of each solution in terms of its topological energy $`A`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation`,
in the same namespace). So the limit $`v` is a member of the family for the limit parameter, of
finite energy on $`S \setminus Z`, as its convergence to periodic orbits along the three ends and
the removal of its punctures at $`Z` require. This is the case of the continuation family of the
energy theorem for families cylindrical in the fixed end charts (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`).

The bubbles at the points of $`Z`, the Floer cylinders breaking off along the three ends and the
broken limits as the neck positions go to infinity are not treated here.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate`): solutions of the pair-of-pants continuation
  family in a closed manifold converge in $`C^1` off finitely many bubbling points to a solution for
  the limit parameter.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate`): the limit has finite energy off the bubbling
  points, and the energy of the solutions splits between the limit and masses of at least $`\delta`
  at the bubbling points.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- *The energy of the limit of the pair-of-pants continuation family, and of its bubbling points.*
Under the hypotheses of
{forward}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation`, there is
a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth solutions of the Floer
equation $`(du - X_{K_{L(p_k)}})^{0,1} = 0` on $`S = \mathbb{C} \setminus \{0, 1\}` for the
structures $`J_{p_k}(z, u)`, with $`p_k` in the compact window {lean}`C`, whose end loops converge
to loops $`x_k q`, with integrable symplectic area density over $`S` and topological energy
$`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_k(q, t))\,dt` at most $`A`, and with no
finiteness of their energy assumed. Then there are a subsequence $`\varphi`, a limit $`p_0 \in C` of
the parameters $`p_{\varphi n}`, a finite set $`Z \subseteq S` with
$`\#Z \cdot \delta \le A + \sum_q (B_q + \Delta_q)`, a map $`v` and masses $`m` such that, along
$`\varphi`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta`;
* the energy densities are uniformly bounded on every compact subset of $`S \setminus Z`;
* $`v` is $`C^1` on $`S \setminus Z`, and the solutions converge to $`v` on $`S \setminus Z`,
  locally uniformly after applying {lean}`e` and pointwise in {lean}`M`, and in $`C^1` in every
  chart of {lean}`M`;
* $`v` solves the Floer equation $`(dv - X_{K_{L(p_0)}})^{0,1} = 0` on $`S \setminus Z` for
  $`J_{p_0}(z, v)`;
* the energy density of $`v` for $`K_{L(p_0)}` is integrable over $`S \setminus Z`;
* every point $`z \in Z` carries a mass $`m z \ge \delta`: for every small $`\varepsilon > 0` the
  energy of $`u_{\varphi n}` over the disc $`B_{\varepsilon}(z)` converges to $`m z` plus the energy
  of $`v` over the punctured disc;
* the energy of $`v` over $`S \setminus Z` and the masses together are at most
  $`A + \sum_q (B_q + \Delta_q)`, the bound on the energy of each solution.

In particular the limit $`v` is a member of the family for the limit parameter $`p_0`, of finite
energy, on the pair of pants punctured at the bubbling points. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : P → Puncture → ℝ} (hL : ContDiff ℝ 3 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hLB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ L', ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y 1) x)‖ ≤ L' ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        L') :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ L'', IsCompact L'' → L'' ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L'',
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
              x Complex.I)
            v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I)
          v y) + ∑ z ∈ Z, m z ≤ A + ∑ q, (B q + Δ q) := by
  have hWS : IsOpen (W ∩ univ ×ˢ thricePuncturedSphereReal) :=
    hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)
  -- Over `C` the necks stay below a fixed height `T`, beyond which the perturbations are
  -- `H_q(t) dt`, so the family is cylindrical on the ends with data independent of `p`.
  obtain ⟨T, hT⟩ := exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm G H hC
    hL.continuous.continuousOn
  have hX (w : ℂ) (α : M) :=
    contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 2) hω hG hH hGs hHs hL w α
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical
      hω (K := fun p ↦ pairOfPantsContinuationPerturbation G H (L p)) hWS hC
      (subset_inter hCW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hX 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hX Complex.I α).mono (prod_mono inter_subset_right subset_rfl)) hJt hJc hLB
      (T₀ := max T₀ T)
      (fun p hp q w x hw ↦ hT p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs ↦ hJe p hp q s t x ((le_max_left _ _).trans hs)) he he_inj
  refine ⟨δ, hδ, fun p u x A hpC hu hfl hx harea htop ↦ ?_⟩
  -- The energy densities are integrable, since the solutions have converging end loops and
  -- integrable area densities.
  have hint (k : ℕ) := hω.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hHB
    ((hu k).of_le (by norm_num)) (hx k) (harea k) (J := fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k)
  -- The Floer energy over `S` exceeds the topological energy by at most `∑ q, (B_q + Δ_q)`,
  -- whatever the neck positions.
  exact hconv hpC hu hfl hint fun k ↦
    hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le hG hH
      (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hGB hHB hΔ
      ((hu k).of_le (by norm_num)) (hx k) (harea k)
      (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k) (htop k) subset_rfl

/-- *Solutions of the pair-of-pants continuation family in a closed manifold converge in $`C^1` off
finitely many bubbling points, to a solution for the limit parameter.* Let {lean}`ω` be a
nondegenerate two-form on a closed manifold {lean}`M`, let $`G_q`, $`H_q` be period-one $`C^3`
Hamiltonians with $`|G_q|, |H_q| \le B_q` and $`|H_q - G_q| \le \Delta_q`, and let the neck
positions $`L(p)` depend $`C^3` on a parameter $`p` in a finite-dimensional real normed space
{lean}`P`. Let $`J_p(z, x)` be structures on the tangent spaces of {lean}`M`, tamed by {lean}`ω` for
$`p` in a compact window $`C \subseteq P` of parameters and
$`z \in S = \mathbb{C} \setminus \{0, 1\}` (in real coordinates), which read in the chart at every
point of {lean}`M` are $`C^2` jointly in $`(p, z, y)` on $`W \times (\text{chart target})` for an
open $`W \supseteq C \times S`, and which beyond {lean}`T₀` on each end $`q` are structures
$`J_q(t, x)` independent of $`p` in the end coordinates. Let $`e : M \to F` be an injective $`C^1`
map into a normed space, such as the Whitney embedding, and over every compact $`D \subseteq S` let
the structures $`J_p`, $`p \in C`, be uniformly tame with respect to {lean}`e` and the pushforwards
through {lean}`e` of the Hamiltonian vector fields of the two components of $`K_{L(p)}` be bounded.
There is a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth maps from $`S`
to {lean}`M` solving the Floer equation $`(du - X_{K_{L(p_k)}})^{0,1} = 0` for the structures
$`J_{p_k}(z, u)`, with $`p_k \in C`, whose end loops $`u_k(\varphi_q(\pm R + i t))` converge
pointwise to loops $`x_k q` as $`R \to \infty`, whose symplectic area density is integrable over
$`S`, and whose topological energy $`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_k(q, t))\,dt`
is at most $`A`; finiteness of their energy is not assumed. Then there are a subsequence $`\varphi`,
a limit $`p_0 \in C` of the parameters $`p_{\varphi n}`, a finite set $`Z \subseteq S` with
$`\#Z \cdot \delta \le A + \sum_q (B_q + \Delta_q)` and a map $`v` such that, along $`\varphi`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta`;
* the energy densities are uniformly bounded on every compact subset of $`S \setminus Z`;
* $`v` is $`C^1` on $`S \setminus Z`, and the solutions converge to $`v` on $`S \setminus Z`,
  locally uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  $`S \setminus Z` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`(dv - X_{K_{L(p_0)}})^{0,1} = 0` on $`S \setminus Z` for
  $`J_{p_0}(z, v)`.
-/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : P → Puncture → ℝ} (hL : ContDiff ℝ 3 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hLB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ L', ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y 1) x)‖ ≤ L' ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦
        pairOfPantsContinuationPerturbation G H (L p) (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        L') :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ L'', IsCompact L'' → L'' ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L'',
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x Complex.I)
              v y).toLinearMap := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_pantsContinuation hω hG
      hH hGs hHs hGB hHB hΔ hL hW hC hCW hJ hJt hJe he he_inj hJc hLB
  refine ⟨δ, hδ, fun p u x A hpC hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, -, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl, -⟩ :=
    h hpC hu hfl hx harea htop
  exact ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
