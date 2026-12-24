/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Breaking
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import scripts.DocRoles

set_option doc.verso true

/-!
# The chains of levels breaking off along the ends of the left capping family

The pair-of-pants product is unital on the left because gluing the negative PSS plane of $`H_0` into
the input end at $`0` of the pair of pants gives a cylinder whose counts compare with continuation
maps. The comparison runs along the input-exchange family capped at $`0`: the data $`K_{L,c}`, given
by {name}`TauCeti.Floer.cappedExchangePerturbation` applied to $`H`, $`L` and $`c`,
$`0 \le c \le 1`, on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}`, whose two ends are the
input end at $`1` and the output end recentred at $`c`. Solutions $`u_k` of the family with neck
lengths $`L_k`, parameters $`c_k` and bounded energy lose energy along an end when a chain of Floer
cylinders breaks off there. The first broken level along each end is found in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Breaking`. This file
selects the heights of all levels along an end, at which the energy concentrates: every window there
carries energy at least a fixed $`\delta > 0`, while every window far out along the end and away
from all heights carries energy less than $`\delta`. It shows that along a subsequence the
translated ends converge to the whole chain, joined at orbits, from the end orbit of any limit of
the ends to the common end orbit of the solutions, sphere bubbles being allowed. The chain is found
along a subsequence $`\varphi` and persists along $`\varphi \circ \psi` for every further
subsequence $`\psi`, at the heights $`\sigma(i, \psi(n))`, so one subsequence carries the chains
along both ends at once.

* *The input end at $`1`.* Beyond the height $`2` of the input end at $`1`, every member of the
  family is $`H_1(t) dt` in the end chart $`\varphi_1`, whatever $`L_k \ge 0` and $`0 \le c_k \le 1`
  ({name}`TauCeti.Floer.cappedExchangePerturbation_zero_add_one_mul_comp_eq_smul_endAngularForm_one`),
  and this chart maps into $`S_1`
  ({name}`TauCeti.Floer.equivRealProdCLM_symm_endChart_ne_endCenter`). The end at $`1` is the end of
  sign $`+1`, so $`\varphi_1` is its positive end chart, read through the identity
  $`w \mapsto 0 + 1 w`. So the chain of levels along ends read through affine maps
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart)}`exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart`)
  applies to the solutions on $`S_1`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_endChart_one_cappedExchange)}`exists_pos_forall_exists_strictMono_forall_levels_endChart_one_cappedExchange`).
* *The output end recentred at $`c_k`.* Read the output end through its end chart moved by $`c_k`,
  $`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c_k, 0)`, in which $`s \to \infty` along the end.
  Beyond the height $`2`, every member of the family with $`L_k \ge 2`, read through the translation
  $`w \mapsto c_k + 1 w`, is $`H_{\infty}(t) dt` on the output end
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.cappedExchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem)}`cappedExchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem`).
  So the same theorem applies in the positive end chart $`\zeta \mapsto \varphi_{\infty}(-\zeta)` of
  the output end, whose end data are the reversed Hamiltonian $`-H_{\infty}(-t)` and the structures
  $`J_{\infty}(-t)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_cappedExchange)}`exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_cappedExchange`).
* *Both ends.* Extracting along the input end, then along the output end, one subsequence $`\varphi`
  carries along $`\varphi \circ \psi`, for every further subsequence $`\psi`, the chains along both
  ends, each with the constants of its end
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_cappedExchange)}`exists_pos_forall_exists_strictMono_forall_levels_cappedExchange`).

In each case the constants $`\delta`, $`\mathcal{l}` and $`\kappa` depend only on the end data, not
on the neck lengths, the parameters, the solutions or the height beyond which the structures are
cylindrical. The levels along the output end are Floer cylinders of $`-H_{\infty}(-t) dt` and
$`J_{\infty}(-t)` between orbits of $`-H_{\infty}(-t)`; reflected back, $`w \mapsto v(-w)` is a
Floer cylinder of $`H_{\infty}` and $`J_{\infty}(t)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection")}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`),
and the orbits of $`-H_{\infty}(-t)`, run backwards, are those of $`H_{\infty}`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

No upper bound on the neck lengths is needed: the neck lies in the capped part, away from both ends.
The comparison of the chains with the limit on $`S_1` of the solutions, whose end orbits start the
chains
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.LimitOrbit`),
the sphere bubbles at the bubbling points and, when $`L_k \to \infty`, the breaking along the neck
itself are not treated here. Nor is the energy accounting between the levels: the theorems bound
single windows by the fixed threshold $`\delta`, and do not show that the total energy between the
heights vanishes in the limit.

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_endChart_one_cappedExchange)}`exists_pos_forall_exists_strictMono_forall_levels_endChart_one_cappedExchange`:
  the chain of levels along the input end at $`1`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_cappedExchange)}`exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_cappedExchange`:
  the chain of levels along the recentred output end.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_cappedExchange)}`exists_pos_forall_exists_strictMono_forall_levels_cappedExchange`:
  the chains of levels along both ends, along one subsequence.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart realChart_zero_add_one_mul)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-! ### The input end at $`1` -/

section Input

variable {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Solutions of the left capping family converge to a chain of levels along the input end.* Let
{lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let $`H_1` be $`C^4` and of
period one, with every one-periodic orbit of $`H_1` nondegenerate, let $`J_1(t)` be structures on
the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^3` in the charts of
{lean}`M`, and let $`e : M \to F` be an injective $`C^1` map with injective differential into a
finite-dimensional normed space. Then there are $`\delta > 0`, $`\mathcal{l} > 0` and $`\kappa > 0`
with the following property.

Let $`u_k` be smooth solutions on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}` of the Floer
equation of $`K_{L_k,c_k}`, given by {name}`TauCeti.Floer.cappedExchangePerturbation` applied to
$`H`, $`L_k` and $`c_k` for structures $`J_k`, with $`L_k \ge 0` and $`0 \le c_k \le 1`, equal to
$`J_1(t)` beyond the height $`T_0` of the end chart $`\varphi_1` of the input end at $`1`, with
energy over $`S_1` at most $`E_0 \ge 0`, and let every $`e(u_k(\varphi_1(s, 0)))` converge to
$`e(x_1(0))` as $`s \to \infty`, for a one-periodic orbit $`x_1` of $`H_1`. Then there is a
subsequence $`\varphi` such that along $`\varphi \circ \psi`, for every further subsequence $`\psi`
(written $`\varphi` below), there are heights $`\sigma i n`, $`i < m`, such that:

* the heights drift apart, $`\sigma j n - \sigma i n \to \infty` for $`i < j`, and escape along the
  end, $`\sigma i n \to \infty`, all of them above $`\max T_0 2 + 1`;
* every window $`(\sigma i n, \sigma i n + \mathcal{l})` of $`u_{\varphi n} \circ \varphi_1` carries
  energy at least $`\delta` for the datum $`H_1(t) dt`, and for some $`D` every window
  $`(s, s + \mathcal{l})` with $`s \ge \max T_0 2 + 1 + D` and $`s` more than $`D` from every height
  carries energy less than $`\delta`;

and there are one-periodic orbits $`\gamma 0, \gamma 1, \ldots, \gamma m = x_1` of $`H_1`, finite
sets $`Z(i)` of the strip $`\mathbb{R} \times [0, 1)` with $`\#(Z(i)) \cdot \kappa \le E_0`, and
levels $`v(i)` of period one in $`t` such that, writing $`G(i)` for the complement of the translates
$`Z(i) + (0, n)`:

* $`v(i)` is $`C^1` on $`G(i)` and solves there the Floer equation of $`H_1(t) dt` and $`J_1(t)`;
* the translated ends $`z \mapsto u_{\varphi n}(\varphi_1(z + (\sigma i n, 0)))` converge to $`v(i)`
  on $`G(i)`, locally uniformly after applying {lean}`e`;
* the energy density of $`v(i)` is integrable over the strip, with energy at most $`E_0`;
* the loops $`t \mapsto v i (s, t)` converge to $`\gamma i` as $`s \to -\infty` and to
  $`\gamma (i + 1)` as $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying
  {lean}`e`;
* the chain starts at the end orbit of any limit of the ends: along every further subsequence
  $`\chi`, if $`e(u_{\varphi(\chi(n))}(\varphi_1(s, 0)))` converges to $`e(g(s, 0))` for all large
  $`s`, and $`e(g(s, 0))` converges to $`e(x(0))` as $`s \to \infty` for a one-periodic orbit $`x`
  of $`H_1`, then $`\gamma 0 = x`.

With no heights, $`\gamma 0 = x_1`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ L k) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart one (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
            (u (φ (ψ n)) ∘ endChart one) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
              (u (φ (ψ n)) ∘ endChart one) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart one (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
              (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart one (s, 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels along the input end at `1`, of sign `+1`, read through `w ↦ 0 + 1 w`; its
  -- positive end chart and Hamiltonian are `φ_1` and `H_1`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
      (q := one) hH hHs hJq hJqt hJqp he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_one H endSign_one] using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L c u J E₀ hL hc₀ hc₁ hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_1(t) dt` on the input end, whatever `Lₖ` and `cₖ`, the
  -- structures are those of the end, and the end lies in `S₁`.
  have h' := h (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero)
    (fun k w x hw ↦ cappedExchangePerturbation_zero_add_one_mul_comp_eq_smul_endAngularForm_one
      (hL k) (hc₀ k) (hc₁ k) w x ((le_max_right _ _).trans hw))
    (fun k s t x hs ↦ by
      simpa only [realChart_zero_add_one_mul, positiveEndChart_of_endSign_eq_one endSign_one]
        using hJe k s t x ((le_max_left _ _).trans hs))
    (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun _ ζ _ ↦ by
      simpa only [realChart_zero_add_one_mul, positiveEndChart_of_endSign_eq_one endSign_one,
        endCenter_one, mem_ofPred_eq] using equivRealProdCLM_symm_endChart_ne_endCenter one ζ)
    hu hfl hE0 hE
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one H endSign_one] using hx₁)
    (by simpa only [realChart_zero_add_one_mul, positiveEndChart_of_endSign_eq_one endSign_one]
      using hux₁)
  simp only [Function.comp_def, realChart_zero_add_one_mul,
    positiveEndChart_of_endSign_eq_one endSign_one,
    positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at h'
  exact h'

end Input

/-! ### The output end recentred at the parameter -/

section Output

variable {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Solutions of the left capping family converge to a chain of levels along the recentred output
end.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let $`H_{\infty}` be
$`C^4` and of period one, with every one-periodic orbit of the reversed Hamiltonian
$`-H_{\infty}(-t)` nondegenerate, let $`J_{\infty}(t)` be structures on the tangent spaces of
{lean}`M`, of period one, tamed by {lean}`ω` and $`C^3` in the charts of {lean}`M`, and let
$`e : M \to F` be an injective $`C^1` map with injective differential into a finite-dimensional
normed space. Then there are $`\delta > 0`, $`\mathcal{l} > 0` and $`\kappa > 0` with the following
property.

Let $`u_k` be smooth solutions on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}` of the Floer
equation of $`K_{L_k,c_k}`, given by {name}`TauCeti.Floer.cappedExchangePerturbation` applied to
$`H`, $`L_k` and $`c_k` for structures $`J_k`, with $`L_k \ge 2` and $`0 \le c_k \le 1`, equal to
$`J_{\infty}(t)` beyond the height $`T_0` of the output end read through
$`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c_k, 0)`, with energy over $`S_1` at most $`E_0 \ge 0`,
and let every $`e(u_k(\varphi_{\infty}(-s, 0) + (c_k, 0)))` converge to $`e(x_1(0))` as
$`s \to \infty`, for a one-periodic orbit $`x_1` of $`-H_{\infty}(-t)`. Write
$`U_k(\zeta) = u_k(\varphi_{\infty}(-\zeta) + (c_k, 0))` for the recentred output ends. Then there
is a subsequence $`\varphi` such that along $`\varphi \circ \psi`, for every further subsequence
$`\psi` (written $`\varphi` below), there are heights $`\sigma i n`, $`i < m`, such that:

* the heights drift apart, $`\sigma j n - \sigma i n \to \infty` for $`i < j`, and escape along the
  end, $`\sigma i n \to \infty`, all of them above $`\max T_0 2 + 1`;
* every window $`(\sigma i n, \sigma i n + \mathcal{l})` of $`U_{\varphi n}` carries energy at least
  $`\delta` for the datum $`-H_{\infty}(-t) dt`, and for some $`D` every window
  $`(s, s + \mathcal{l})` with $`s \ge \max T_0 2 + 1 + D` and $`s` more than $`D` from every height
  carries energy less than $`\delta`;

and there are one-periodic orbits $`\gamma 0, \gamma 1, \ldots, \gamma m = x_1` of
$`-H_{\infty}(-t)`, finite sets $`Z(i)` of the strip $`\mathbb{R} \times [0, 1)` with
$`\#(Z(i)) \cdot \kappa \le E_0`, and levels $`v(i)` of period one in $`t` such that, writing
$`G(i)` for the complement of the translates $`Z(i) + (0, n)`:

* $`v(i)` is $`C^1` on $`G(i)` and solves there the Floer equation of $`-H_{\infty}(-t) dt` and
  $`J_{\infty}(-t)`;
* the translated ends $`z \mapsto U_{\varphi n}(z + (\sigma i n, 0))` converge to $`v(i)` on
  $`G(i)`, locally uniformly after applying {lean}`e`;
* the energy density of $`v(i)` is integrable over the strip, with energy at most $`E_0`;
* the loops $`t \mapsto v i (s, t)` converge to $`\gamma i` as $`s \to -\infty` and to
  $`\gamma (i + 1)` as $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying
  {lean}`e`;
* the chain starts at the end orbit of any limit of the ends: along every further subsequence
  $`\chi`, if $`e(U_{\varphi(\chi(n))}(s, 0))` converges to $`e(g(s, 0))` for all large $`s`, and
  $`e(g(s, 0))` converges to $`e(x(0))` as $`s \to \infty` for a one-periodic orbit $`x` of
  $`-H_{\infty}(-t)`, then $`\gamma 0 = x`.

With no heights, $`\gamma 0 = x_1`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 ≤ L k) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart inf (-(s, 0)) + (c k, 0)))) atTop
        (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦
                u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦
              e (u (φ (ψ (χ n))) (endChart inf (-(s, 0)) + (c (φ (ψ (χ n))), 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄,
            x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels along the output end read through the translations `w ↦ cₖ + 1 w`, in its
  -- positive end chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-H_∞(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
      (q := inf) (Jq := fun t ↦ Jq (-t)) hH hHs
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L c u J E₀ hL hc₀ hc₁ hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_∞(t) dt` on the recentred output end, the structures are
  -- those of the end, and the recentred output end lies in `S₁`.
  have hk (k : ℕ) :=
    cappedExchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem
      (H := H) (hL k) (hc₀ k) (hc₁ k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ cappedExchangePerturbation H (L k) (c k))
    (U := fun _ ↦ {z | equivRealProdCLM.symm z ≠ 1}) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun k ↦ (hk k).2.2) hu hfl hE0 hE
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hx₁)
    (by simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hux₁)
  simp only [Function.comp_def, realChart_ofReal_add_one_mul_positiveEndChart_inf,
    positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] at h'
  exact h'

end Output

/-! ### Both ends along one subsequence -/

section Assembly

variable {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Solutions of the left capping family converge to chains of levels along both ends at once.* Let
{lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let the Hamiltonians $`H_1`
and $`H_{\infty}` be $`C^4` and of period one, with every one-periodic orbit of $`H_1` and of the
reversed Hamiltonian $`-H_{\infty}(-t)` nondegenerate, let the end structures $`J_1(t)` and
$`J_{\infty}(t)` be of period one, tamed by {lean}`ω` and $`C^3` in the charts of {lean}`M`, and let
$`e : M \to F` be an injective $`C^1` map with injective differential into a finite-dimensional
normed space. Then there are constants $`\delta, \mathcal{l}, \kappa > 0` for the input end at $`1`
and $`\delta', \mathcal{l}', \kappa' > 0` for the output end, depending only on the end data, with
the following property.

Let $`u_k` be smooth solutions on the capped domain $`S_1 = \mathbb{C} \setminus \{1\}` of the Floer
equation of $`K_{L_k,c_k}`, given by {name}`TauCeti.Floer.cappedExchangePerturbation` applied to
$`H`, $`L_k` and $`c_k` for structures $`J_k`, with $`L_k \ge 2`, $`0 \le c_k \le 1` and energy over
$`S_1` at most $`E_0 \ge 0`, which beyond the height $`T_0` are $`J_1(t)` in the end chart
$`\varphi_1` of the input end and $`J_{\infty}(t)` in the recentred chart
$`(s, t) \mapsto \varphi_{\infty}(-s, t) + (c_k, 0)` of the output end. Let their ends converge at
$`t = 0`, after applying {lean}`e`, to one-periodic orbits: to an orbit $`x_1` of $`H_1` along the
input end, and to an orbit $`x_{\infty}` of $`-H_{\infty}(-t)` along the recentred output end. Then
there is one subsequence $`\varphi` such that along $`\varphi \circ \psi`, for every further
subsequence $`\psi`, the conclusions of
{name}`exists_pos_forall_exists_strictMono_forall_levels_endChart_one_cappedExchange` at the input
end and of {name}`exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_cappedExchange` at
the output end hold with the constants of each end: along each end the solutions break into a chain
of levels, Floer cylinders of the end data between one-periodic orbits ending at the end orbit of
the solutions, at heights above $`\max T_0 2 + 1` drifting apart and escaping along the end, at
which windows carry energy at least the $`\delta` of that end while windows far from all heights
carry less, each chain starting at the end orbit of any limit along that end. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_cappedExchange (hω : ω.IsNondegenerate)
    (hH : ∀ q ≠ zero, Periodic (H q) 1)
    (hHs : ∀ q ≠ zero, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ q ≠ zero, ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ q ≠ zero, ∀ t x, (hω.symplecticFormAt x).Tames (Jq q t x))
    (hJqp : ∀ q ≠ zero, Periodic (Jq q) 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (x 0))
    (hndinf : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 ≤ L k) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq one t x) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq inf t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ x₂ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
      x₂ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart one (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart inf (-(s, 0)) + (c k, 0)))) atTop
        (𝓝 (e (x₂ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
            (u (φ (ψ n)) ∘ endChart one) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
              (u (φ (ψ n)) ∘ endChart one) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart one (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq one y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
              (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart one (s, 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y) ∧
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
            ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₂ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ' ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦
                u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦
              e (u (φ (ψ (χ n))) (endChart inf (-(s, 0)) + (c (φ (ψ (χ n))), 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄,
            y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  have h1 : one ≠ zero := by decide
  have h2 : inf ≠ zero := by decide
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hin⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_endChart_one_cappedExchange (hH one h1)
      (hHs one h1) (hJq one h1) (hJqt one h1) (hJqp one h1) he he_inj hde hnd
  obtain ⟨δ', hδ', ℓ', hℓ', κ', hκ', hout⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_cappedExchange (hH inf h2)
      (hHs inf h2) (hJq inf h2) (hJqt inf h2) (hJqp inf h2) he he_inj hde hndinf
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, δ', hδ', ℓ', hℓ', κ', hκ',
    fun T₀ L c u J E₀ hL hc₀ hc₁ hJe hJeinf hu hfl hE0 hE x₁ x₂ hx₁ hx₂ hux₁ hux₂ ↦ ?_⟩
  -- Extract along the input end, then along the output end; each chain persists along every
  -- further subsequence.
  obtain ⟨φ₁, hφ₁, hin'⟩ := hin (fun k ↦ zero_le_two.trans (hL k)) hc₀ hc₁ hJe hu hfl hE0 hE hx₁
    hux₁
  obtain ⟨φ₂, hφ₂, hout'⟩ := hout (L := fun k ↦ L (φ₁ k)) (c := fun k ↦ c (φ₁ k))
    (u := fun k ↦ u (φ₁ k)) (J := fun k ↦ J (φ₁ k)) (fun k ↦ hL (φ₁ k)) (fun k ↦ hc₀ (φ₁ k))
    (fun k ↦ hc₁ (φ₁ k)) (fun k ↦ hJeinf (φ₁ k)) (fun k ↦ hu (φ₁ k)) (fun k ↦ hfl (φ₁ k)) hE0
    (fun k ↦ hE (φ₁ k)) hx₂ fun k ↦ hux₂ (φ₁ k)
  exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun ψ hψ ↦ hin' (hφ₂.comp hψ), fun ψ hψ ↦ hout' hψ⟩

end Assembly

end TauCeti.SmoothTwoForm.IsNondegenerate
