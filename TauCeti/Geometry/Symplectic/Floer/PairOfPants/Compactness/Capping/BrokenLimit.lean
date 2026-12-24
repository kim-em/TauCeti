/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LimitOrbit
import scripts.DocRoles

set_option doc.verso true

/-!
# Solutions of the capping family converge to a broken configuration

The pair-of-pants product is unital on the right because of the capping family: plumbing the
negative PSS plane with Hamiltonian $`H_1` into the input end at $`1` of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` with Hamiltonians $`H_0`, $`H_1`, $`H_{\infty}`, along a neck
of length $`L`, gives the datum $`K_L`, given by {name}`TauCeti.Floer.plumbedPerturbation` applied
to {name}`Pi.single` at $`\infty` of $`H_1`, to $`H`, to $`1` and to $`L`, on the capped plane
$`S_0 = \mathbb{C} \setminus \{0\}`, a cylinder with the input end at $`0` and the output end at
$`\infty`. This file assembles the broken limit of solutions of this family over a compact window of
neck lengths, in a closed manifold $`M`: along one subsequence the solutions converge, off finitely
many bubbling points of $`S_0`, to a solution $`v` of the limit datum, and along each of the two
ends to a chain of Floer cylinders of the end data, which starts at the end orbit of $`v` and ends
at the common asymptotic orbit of the solutions at that end.

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_capping)}`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_capping`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`: the broken limit. It combines the
  compactness theorem of the family with the convergence of its limit along each whole end
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_capping_ne_zero)}`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_capping_ne_zero`)
  and the chains of levels along both ends
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_capping)}`exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_capping`).
  The chains hold along every further subsequence of their own extraction, so they hold along the
  subsequence on which the solutions converge on $`S_0`. The first orbit of a chain is the end orbit
  of every limit of the solutions along the end, and $`v` is such a limit
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq)}`tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq`).

The solutions are taken with fixed asymptotic orbits $`x_q` of $`H_q` at the two ends $`q \ne 1`,
read in the end charts $`\varphi_q`, and with change of capped action at most $`A`. This bounds
their energy over $`S_0` by $`A + B_1 + (B_0 + B_1 + B_{\infty})` for bounds $`|H_r| \le B_r`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_and_setIntegral_floerEnergyDensity_capping_le)}`integrableOn_and_setIntegral_floerEnergyDensity_capping_le`),
the energy budget of the levels. In the positive end chart $`\varphi'_q` of $`q`, in which
$`s \to \infty` along both ends, the end Hamiltonian is $`H'_q(t) = \pm H_q(\pm t)`
({name}`TauCeti.Floer.positiveEndHamiltonian`) and the asymptotic orbit is $`t \mapsto x_q(\pm t)`,
with the sign of the end: the orbit itself at the input end at $`0`, and the orbit run backwards at
the output end at $`\infty`. In the end coordinates of $`0`, in which the capped action is measured,
the output end is the translate by $`\log 4 / (2\pi)` of the end coordinates of $`\infty`
({name}`TauCeti.Floer.endChart_zero_eq_inf_add`).

The bubble trees at the bubbling points of $`S_0` and of the levels, the energy carried by the necks
between $`v` and its levels, and the long-neck end $`L \to \infty` of the family are not treated
here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}

/-- *Solutions of the capping family converge to a broken configuration.* Let {lean}`ω` be a
nondegenerate two-form on a closed smooth manifold {lean}`M`, and let $`K_L` be the datum obtained
by plumbing the negative plane with Hamiltonian $`\operatorname{Hb}(1)` into the input end at $`1`
of the pair of pants with Hamiltonians {lean}`Hb`, along a neck of length $`L`, on the capped plane
$`S_0 = \mathbb{C} \setminus \{0\}` (in real coordinates). Suppose the hypotheses of the compactness
theorem of the capping family with its end orbits,
{name}`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_capping_ne_zero`: the
Hamiltonians $`\operatorname{Hb}(r)` are $`C^4`, of period one and bounded by
$`\operatorname{Bb}(r)`, the structures $`J_L(z, x)` are $`C^3` in the charts of {lean}`M` jointly
in $`(L, z)` on an open $`W \supseteq C \times S_0` for a compact window $`C \subseteq (4, \infty)`
of neck lengths, tamed by {lean}`ω` and uniformly tame with respect to {lean}`e` over compact parts
of $`S_0`, and equal beyond the height {lean}`T₀` of every end $`q` to end structures $`J_q(t)` in
the end chart $`\varphi_q`, and every one-periodic orbit of $`\operatorname{Hb}(0)` and of
$`\operatorname{Hb}(\infty)` is nondegenerate. Suppose also that every one-periodic orbit of the end
Hamiltonians $`H'_q` of the positive end charts of these two ends is nondegenerate. Let
$`e : M \to F` be an injective $`C^1` map with injective differential into a finite-dimensional
normed space. Then there are a threshold $`\delta > 0` and constants $`\delta_q > 0`,
$`\mathcal{l}_q > 0` and $`\kappa_q > 0` for the ends with the following property.

Let $`u_k` be smooth solutions of the capping family on $`S_0` for neck lengths $`L_k \in C`, whose
loops $`t \mapsto u_k(\varphi_q(\pm s, t))` converge as $`s \to \infty` to a one-periodic orbit
$`x_q` of $`\operatorname{Hb}(q)`, the same for all $`k`, at each end $`q \ne 1`, with integrable
area density in the end coordinates of $`0` and change of capped action at most $`A`. Write
$`E = A + \operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`. Then along a subsequence $`\varphi`:

* the neck lengths converge to some $`L_0 \in C`, and the solutions converge, off a finite set
  $`Z \subseteq S_0`, to a solution $`v` of the limit datum $`K_{L_0}`, with every property of the
  compactness theorem of the family: bubbling masses $`m z \ge \delta` at the points of $`Z`, $`C^1`
  convergence off $`Z`, and energy of $`v` plus the masses at most {lean}`E`;
* along every end $`q \ne 1` there are heights $`\sigma i n`, $`i < N`, above {lean}`max T₀ 2 + 1`,
  escaping along the end and drifting apart, at which the energy of
  $`u_{\varphi n} \circ \varphi'_q` concentrates, with the window conditions of
  {name}`exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping` for the constants
  $`\delta_q` and $`\mathcal{l}_q`, and levels $`w(i)`, Floer cylinders of $`H'_q(t) dt` and
  $`J_q(\pm t)` of energy at most {lean}`E` off finite sets $`Z(i)` with
  $`\#(Z(i)) \cdot \kappa_q \le E`, to which the ends translated by the heights converge;
* the levels run between orbits $`\gamma 0, \ldots, \gamma N` of $`H'_q`, where $`\gamma N` is the
  asymptotic orbit $`t \mapsto x_q(\pm t)` of the solutions read in $`\varphi'_q`, and the chain
  starts at the end orbit of the limit: the loops $`t \mapsto v(\varphi'_q(s, t))` converge to
  $`\gamma 0` as $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying {lean}`e`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_capping
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) → ∃ κ > 0, ∀ L ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J L z x v))
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, q ≠ one → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (y 0))
    (hnd' : ∀ q, q ≠ one → ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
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
      (∀ q, q ≠ one → x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) →
      (∀ q, q ≠ one → ∀ k t,
        Tendsto (fun s ↦ u k (endChart q (q.endSign * s, t))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x zero t)) - (∫ t in 0..1, Hb inf t (x inf t)) ≤ A) →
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
          A + Bb one + ∑ r, Bb r ∧
        ∀ q, q ≠ one → ∃ N : ℕ, ∃ σ : Fin N → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (N + 1) → ℝ → M) (Zq : Fin N → Finset (ℝ × ℝ)) (w : Fin N → ℝ × ℝ → M),
            γ (Fin.last N) = (fun t ↦ x q (q.endSign * t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ q ≤ A + Bb one + ∑ r, Bb r ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (w i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                  (Jq q (q.endSign * y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i)) (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian Hb q w.2) (w i) y ≤ A + Bb one + ∑ r, Bb r ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  -- The limit on `S₀` and its end orbits.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_capping_ne_zero hHb
      hHbs hBb hW hC hC₄ hCW hJ hJt hJc hJe he he_inj hde hnd
  -- Without neck lengths there are no solutions; else the end structures are along circles of `S₀`.
  rcases C.eq_empty_or_nonempty with rfl | ⟨L₁, hL₁⟩
  · exact ⟨δ, hδ, 1, 1, 1, fun _ ↦ by simp, fun L _ _ _ hLC ↦ absurd (hLC 0) (notMem_empty _)⟩
  have hJq q := contDiffOn_and_tames_and_periodic_of_comp hω hCW hJ hJt hL₁
    ((contDiff_endChart q 3).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ (mem_thricePuncturedSphereReal_iff.1
      (endChart_mem_thricePuncturedSphereReal (by simp [← mul_assoc]))).1)
    (endChart_add_one q _) fun t x ↦ hJe L₁ hL₁ q (max T₀ 0) t x (le_max_left _ _)
  -- The chains of levels along the two ends.
  obtain ⟨δ', ℓ, κ, hδ', hℓ, hκ, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_capping
      (fun q _ ↦ hHb q) (fun q _ ↦ hHbs q) (fun q _ ↦ (hJq q).1) (fun q _ ↦ (hJq q).2.1)
      (fun q _ ↦ (hJq q).2.2) he he_inj hde hnd'
  refine ⟨δ, hδ, δ', ℓ, κ, fun q ↦ ⟨hδ' q, hℓ q, hκ q⟩, fun L u x A hLC hu hfl hx hux hAr hA ↦ ?_⟩
  -- The asymptotic orbits in the end coordinates of `0`, in which the capped action is measured.
  have hx₀ (k : ℕ) := tendsto_endChart_zero_of_forall_tendsto_endChart fun q hq ↦ hux q hq k
  -- The energy over `S₀` is at most `E = A + Bb 1 + ∑ r, Bb r`, which bounds the energy measures.
  have hS₀ := (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_zero).measurableSet
  have hE (k : ℕ) := integrableOn_and_setIntegral_floerEnergyDensity_capping_le hω hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC k)) hBb
    ((hu k).of_le (by exact_mod_cast le_top)) (fun z hz ↦ hJt _ (hLC k) z hz _) (hfl k)
    (fun t ↦ (hx₀ k t).1) (fun t ↦ (hx₀ k t).2) (hAr k) (hA k) hS₀ subset_rfl
  obtain ⟨-, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω hS₀
    (fun k ↦ hJt _ (hLC k)) hfl (fun k ↦ (hE k).1) fun k ↦ (hE k).2
  -- In the positive end charts, the asymptotic orbits are `t ↦ x_q(±t)`.
  have hux₁ q (hq : q ≠ one) k : Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop
      (𝓝 (e (x q (q.endSign * 0)))) := by
    simpa [positiveEndChart_mk, comp_def] using (he.continuous.tendsto _).comp (hux q hq k 0)
  obtain ⟨φ, hφ, hch⟩ := hlev (J := fun k ↦ J (L k)) (x₁ := fun q t ↦ x q (q.endSign * t))
    (fun k ↦ (hC₄ (hLC k)).out.le.trans' (by norm_num)) (fun q _ k ↦ hJe _ (hLC k) q) hu hfl
    hE0 hEl (fun q hq ↦ mem_periodicSolutions_positiveEndHamiltonian_iff.2
      (by simpa only [endSign_mul_endSign_mul] using hx q hq)) hux₁
  -- Along `φ`, a further subsequence `ψ` converges on `S₀` off the bubbling points.
  obtain ⟨ψ, hψ, L₀, hL₀, hLψ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, hend⟩ := hlim (L := fun k ↦ L (φ k)) (u := fun k ↦ u (φ k)) (fun k ↦ hLC _)
      (fun k ↦ hu _) (fun k ↦ hfl _) (fun k t ↦ (hx₀ _ t).1) (fun k t ↦ (hx₀ _ t).2)
      (fun k ↦ hAr _) fun k ↦ hA _
  refine ⟨φ ∘ ψ, hφ.comp hψ, L₀, hL₀, hLψ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE, fun q hq ↦ ?_⟩
  obtain ⟨N, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγN, hγ, hw, hbase⟩ := hch hψ q hq
  obtain ⟨y, hy, hyu, hyp⟩ := hend q hq
  -- The chain starts at the end orbit of `v`, a limit of the solutions on `S \ Z ⊆ S₀ \ Z`.
  exact ⟨N, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγN, hγ, hw,
    tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq he.continuous q
      (fun z hz ↦ hpt z ⟨(mem_thricePuncturedSphereReal_iff.1 hz.1).1, hz.2⟩) hy hyu hyp
      fun g hg x hx hgx ↦ hbase strictMono_id hg hx hgx⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
