/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Topology.Separation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The chains of levels breaking off along the ends of the associativity family

The associativity of the pair-of-pants product compares the two compositions $`(x_1 x_2) x_3` and
$`x_1 (x_2 x_3)` through the one-parameter family of Floer data $`K_{L,\tau}`, given by
{name}`TauCeti.Floer.associativityPerturbation` applied to $`H`, $`\operatorname{Hout}`, $`G`,
$`G'`, $`L` and $`\tau`, $`\tau \in \mathbb{R}`, on spheres with three input ends at the moving
punctures $`c(\tau, i) = \operatorname{associativityCenter}(f, \tau, i)`, of scales
$`a(\tau, i) = \operatorname{associativityScale}(f, \tau, i)`, for the plumbing factor
$`f = e^{-2\pi L} / 4`, and output end at $`\infty`. Solutions $`u_k` of the family with neck
lengths $`L_k > 2`, parameters $`\tau_k` and bounded energy lose energy along an end when a chain of
Floer cylinders breaks off there. The first broken level along each end is found in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Breaking`. This
file selects the heights of all levels along an end, at which the energy concentrates: every window
there carries energy at least a fixed $`\delta > 0`, while every window far out along the end and
away from all heights carries energy less than $`\delta`. It shows that along a subsequence the
translated ends converge to the whole chain, joined at orbits, from the end orbit of any limit of
the ends to the common end orbit of the solutions, sphere bubbles being allowed. The chain is found
along a subsequence $`\varphi` and persists along $`\varphi \circ \psi` for every further
subsequence $`\psi`, at the heights $`\sigma(i, \psi(n))`, so one subsequence carries the chains
along all four ends at once.

* *The input ends.* Read through the end lift $`z \mapsto c \tau i + a \tau i \varphi_0(z)` of the
  input end $`i`, every member of the family with $`L > 2` is $`H_i(t) dt` beyond the height $`2`,
  and the part $`s > 0` of the end avoids the punctures
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.inputEnd_associativityPerturbation)}`inputEnd_associativityPerturbation`).
  The end lift moves with $`(L_k, \tau_k)`, but in its coordinates the data do not, so the chain of
  levels along ends read through affine maps
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart)}`exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart`)
  applies to the solutions on the plane minus the punctures of $`(L_k, \tau_k)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation)}`exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation`).
* *The output end.* Read in the positive end chart $`\zeta \mapsto \varphi_{\infty}(-\zeta)` of the
  output end, every member with $`L > 2` is $`\operatorname{Hout}(t)\, dt` beyond the height $`2`,
  and that part of the end avoids the punctures
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.outputEnd_associativityPerturbation)}`outputEnd_associativityPerturbation`).
  So the same theorem applies, with the identity $`w \mapsto 0 + 1 w`, whose end data are the
  reversed Hamiltonian $`-\operatorname{Hout}(-t)` and the structures $`J_{\infty}(-t)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation)}`exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation`).
* *All four ends.* Extracting along the input ends $`0`, $`1` and $`2` in turn, then along the
  output end, one subsequence $`\varphi` carries along $`\varphi \circ \psi`, for every further
  subsequence $`\psi`, the chains along all four ends, each with the constants of its end
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation)}`exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation`).

In each case the constants $`\delta`, $`\mathcal{l}` and $`\kappa` depend only on the end data, not
on the neck lengths, the parameters, the solutions or the height beyond which the structures are
cylindrical. The levels along the output end are Floer cylinders of $`-\operatorname{Hout}(-t)\, dt`
and $`J_{\infty}(-t)` between orbits of $`-\operatorname{Hout}(-t)`; reflected back,
$`w \mapsto v(-w)` is a Floer cylinder of $`\operatorname{Hout}` and $`J_{\infty}(t)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection")}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`),
and the orbits of $`-\operatorname{Hout}(-t)`, run backwards, are those of $`\operatorname{Hout}`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

The comparison of the chains with the limit of the solutions on the sphere minus the punctures,
whose end orbits start the chains
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.LimitOrbit`),
the sphere bubbles at the bubbling points and the long-neck ends $`L \to \infty` of the family are
not treated here. Nor is the energy accounting between the levels: the theorems bound single windows
by the fixed threshold $`\delta`, and do not show that the total energy between the heights vanishes
in the limit.

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation)}`exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation`:
  the chain of levels along the input end $`i`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation)}`exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation`:
  the chain of levels along the output end.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation)}`exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation`:
  the chains of levels along all four ends, along one subsequence.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ}
  {Hout G G' : ℝ → M → ℝ} {e : M → F}

/-! ### An input end -/

section Input

variable {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Solutions of the associativity family converge to a chain of levels along an input end.* Let
{lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let $`H_i` be $`C^4` and of
period one, with every one-periodic orbit of $`H_i` nondegenerate, let $`J_i(t)` be structures on
the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^3` in the charts of
{lean}`M`, and let $`e : M \to F` be an injective $`C^1` map with injective differential into a
finite-dimensional normed space. Then there are $`\delta > 0`, $`\mathcal{l} > 0` and $`\kappa > 0`
with the following property.

Let $`u_k` be smooth solutions on the plane minus the punctures $`c \tau_k j` of $`(L_k, \tau_k)` of
the Floer equation of $`K_{L_k,\tau_k}`, given by {name}`TauCeti.Floer.associativityPerturbation`
applied to $`H`, $`\operatorname{Hout}`, $`G`, $`G'`, $`L_k` and $`\tau_k` for structures $`J_k`,
with $`L_k > 2`, equal to $`J_i(t)` beyond the height $`T_0` of the end lift
$`\psi_k(z) = c \tau_k i + a \tau_k i \varphi_0(z)` of the input end {lean}`i`, with energy over the
plane minus the punctures at most $`E_0 \ge 0`, and let every $`e(u_k(\psi_k(s, 0)))` converge to
$`e(x_1(0))` as $`s \to \infty`, for a one-periodic orbit $`x_1` of $`H_i`. Then there is a
subsequence $`\varphi` such that along $`\varphi \circ \psi`, for every further subsequence $`\psi`
(written $`\varphi` below), there are heights $`\sigma i n`, $`i < m`, such that:

* the heights drift apart, $`\sigma j n - \sigma i n \to \infty` for $`i < j`, and escape along the
  end, $`\sigma i n \to \infty`, all of them above $`\max T_0 2 + 1`;
* every window $`(\sigma i n, \sigma i n + \mathcal{l})` of $`u_{\varphi n} \circ \psi_{\varphi n}`
  carries energy at least $`\delta` for the datum $`H_i(t) dt`, and for some $`D` every window
  $`(s, s + \mathcal{l})` with $`s \ge \max T_0 2 + 1 + D` and $`s` more than $`D` from every height
  carries energy less than $`\delta`;

and there are one-periodic orbits $`\gamma 0, \gamma 1, \ldots, \gamma m = x_1` of $`H_i`, finite
sets $`Z(i)` of the strip $`\mathbb{R} \times [0, 1)` with $`\#(Z(i)) \cdot \kappa \le E_0`, and
levels $`v(i)` of period one in $`t` such that, writing {lean}`G i` for the complement of the
translates $`Z(i) + (0, n)`:

* $`v(i)` is $`C^1` on {lean}`G i` and solves there the Floer equation of $`H_i(t) dt` and
  $`J_i(t)`;
* the translated ends $`z \mapsto u_{\varphi n}(\psi_{\varphi n}(z + (\sigma i n, 0)))` converge to
  $`v(i)` on {lean}`G i`, locally uniformly after applying {lean}`e`;
* the energy density of $`v(i)` is integrable over the strip, with energy at most $`E_0`;
* the loops $`t \mapsto v i (s, t)` converge to $`\gamma i` as $`s \to -\infty` and to
  $`\gamma (i + 1)` as $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying
  {lean}`e`;
* the chain starts at the end orbit of any limit of the ends: along every further subsequence
  $`\chi`, if $`e(u_{\varphi(\chi(n))}(\psi_{\varphi(\chi(n))}(s, 0)))` converges to $`e(g(s, 0))`
  for all large $`s`, and $`e(g(s, 0))` converges to $`e(x(0))` as $`s \to \infty` for a
  one-periodic orbit $`x` of $`H_i`, then $`\gamma 0 = x`.

With no heights, $`\gamma 0 = x_1`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation
    (hω : ω.IsNondegenerate) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) →
      (∀ k s t x, T₀ ≤ s →
        J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
        (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
        (∀ i' n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
            (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                  zero.cylindricalEndLift w) z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) z)) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
          (∀ i', (Z i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i').card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i') {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ s t, v i' (s, t + 1) = v i' (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) (z + (σ i' n, 0))))
              (e ∘ v i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v i' y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i') y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i'))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (v i') y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n)))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n))))
                  i * zero.cylindricalEndLift w) (s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels along the input end `i` read through `w ↦ c τₖ i + a τₖ i w`, in the
  -- positive end chart of `0`, whose end data are `H_i(t)` and `J_i(t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
      (H := fun _ ↦ H i) (q := .zero) hH hHs hJq hJqt hJqp he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero]
        using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L τ u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_i(t) dt` on the moved end, the structures are those of the
  -- end, and the moved end avoids the punctures.
  have hk (k : ℕ) := inputEnd_associativityPerturbation (Hout := Hout) (G := G) (G' := G') hH
    (hL k) (τ k) (hJe k)
  have h' := h (T := max T₀ 2)
    (c := fun k ↦ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i)
    (a := fun k ↦ associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i)
    (K := fun k ↦ associativityPerturbation H Hout G G' (L k) (τ k))
    (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2.2) hu hfl
    hE0 hE
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero]
      using hx₁)
    (by simpa only [realChart_add_mul_positiveEndChart_zero] using hux₁)
  simpa only [Function.comp_def, realChart_add_mul_positiveEndChart_zero,
    positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero] using h'

end Input

/-! ### The output end -/

section Output

variable {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Solutions of the associativity family converge to a chain of levels along the output end.* Let
{lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let {lean}`Hout` be $`C^4` and
of period one, with every one-periodic orbit of the reversed Hamiltonian $`-\operatorname{Hout}(-t)`
nondegenerate, let $`J_{\infty}(t)` be structures on the tangent spaces of {lean}`M`, of period one,
tamed by {lean}`ω` and $`C^3` in the charts of {lean}`M`, and let $`e : M \to F` be an injective
$`C^1` map with injective differential into a finite-dimensional normed space. Then there are
$`\delta > 0`, $`\mathcal{l} > 0` and $`\kappa > 0` with the following property.

Let $`u_k` be smooth solutions on the plane minus the punctures $`c \tau_k j` of the Floer equation
of $`K_{L_k,\tau_k}`, given by {name}`TauCeti.Floer.associativityPerturbation` applied to $`H`,
$`\operatorname{Hout}`, $`G`, $`G'`, $`L_k` and $`\tau_k` for structures $`J_k`, with $`L_k > 2`,
equal to $`J_{\infty}(t)` beyond the height $`T_0` of the output end read through
$`(s, t) \mapsto \varphi_{\infty}(-s, t)`, with energy over the plane minus the punctures at most
$`E_0 \ge 0`, and let every $`e(u_k(\varphi_{\infty}(-s, 0)))` converge to $`e(x_1(0))` as
$`s \to \infty`, for a one-periodic orbit $`x_1` of $`-\operatorname{Hout}(-t)`. Write
$`U_k(\zeta) = u_k(\varphi_{\infty}(-\zeta))` for the output ends. Then there is a subsequence
$`\varphi` such that along $`\varphi \circ \psi`, for every further subsequence $`\psi` (written
$`\varphi` below), there are heights $`\sigma i n`, $`i < m`, such that:

* the heights drift apart, $`\sigma j n - \sigma i n \to \infty` for $`i < j`, and escape along the
  end, $`\sigma i n \to \infty`, all of them above $`\max T_0 2 + 1`;
* every window $`(\sigma i n, \sigma i n + \mathcal{l})` of $`U_{\varphi n}` carries energy at least
  $`\delta` for the datum $`-\operatorname{Hout}(-t)\, dt`, and for some $`D` every window
  $`(s, s + \mathcal{l})` with $`s \ge \max T_0 2 + 1 + D` and $`s` more than $`D` from every height
  carries energy less than $`\delta`;

and there are one-periodic orbits $`\gamma 0, \gamma 1, \ldots, \gamma m = x_1` of
$`-\operatorname{Hout}(-t)`, finite sets $`Z(i)` of the strip $`\mathbb{R} \times [0, 1)` with
$`\#(Z(i)) \cdot \kappa \le E_0`, and levels $`v(i)` of period one in $`t` such that, writing
$`G(i)` for the complement of the translates $`Z(i) + (0, n)`:

* $`v(i)` is $`C^1` on $`G(i)` and solves there the Floer equation of
  $`-\operatorname{Hout}(-t)\, dt` and $`J_{\infty}(-t)`;
* the translated ends $`z \mapsto U_{\varphi n}(z + (\sigma i n, 0))` converge to $`v(i)` on
  $`G(i)`, locally uniformly after applying {lean}`e`;
* the energy density of $`v(i)` is integrable over the strip, with energy at most $`E_0`;
* the loops $`t \mapsto v i (s, t)` converge to $`\gamma i` as $`s \to -\infty` and to
  $`\gamma (i + 1)` as $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying
  {lean}`e`;
* the chain starts at the end orbit of any limit of the ends: along every further subsequence
  $`\chi`, if $`e(U_{\varphi(\chi(n))}(s, 0))` converges to $`e(g(s, 0))` for all large $`s`, and
  $`e(g(s, 0))` converges to $`e(x(0))` as $`s \to \infty` for a one-periodic orbit $`x` of
  $`-\operatorname{Hout}(-t)`, then $`\gamma 0 = x`.

With no heights, $`\gamma 0 = x_1`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation
    (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) →
      (∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart .inf (-(s, 0))))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart .inf (-(z + (σ i n, 0)))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart .inf (-(s, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄,
            x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels along the output end read through the identity `w ↦ 0 + 1 w`, in its
  -- positive end chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-Hout(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
      (H := fun _ ↦ Hout) (q := .inf) (Jq := fun t ↦ Jq (-t)) hHout hHouts
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
      (by
        simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout)
          Puncture.endSign_inf] using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L τ u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Hout(t) dt` on the output end, the structures are those of
  -- the end, and the output end avoids the punctures.
  have hk (k : ℕ) := outputEnd_associativityPerturbation (H := H) (G := G) (G' := G') hHout
    (hL k) (τ k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ associativityPerturbation H Hout G G' (L k) (τ k))
    (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) (fun _ ↦ one_ne_zero)
    (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2) hu hfl
    hE0 hE
    (by
      simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout)
        Puncture.endSign_inf] using hx₁)
    (by
      simpa only [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_apply,
        Puncture.endSign_inf, neg_one_smul] using hux₁)
  simpa only [Function.comp_def, TauCeti.Complex.realChart_zero_add_one_mul,
    positiveEndChart_apply, Puncture.endSign_inf, neg_one_smul,
    positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout) Puncture.endSign_inf] using h'

end Output

/-! ### All four ends along one subsequence -/

section Assembly

variable {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Solutions of the associativity family converge to chains of levels along all four ends at
once.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let the
Hamiltonians $`H_i` of the input ends and {lean}`Hout` of the output end be $`C^4` and of period
one, with every one-periodic orbit of every $`H_i` and of the reversed Hamiltonian
$`-\operatorname{Hout}(-t)` nondegenerate, let the end structures $`J_i(t)` and $`J_{\infty}(t)` be
of period one, tamed by {lean}`ω` and $`C^3` in the charts of {lean}`M`, and let $`e : M \to F` be
an injective $`C^1` map with injective differential into a finite-dimensional normed space. Then
there are constants $`\delta_i, \mathcal{l}_i, \kappa_i > 0` for the input end $`i` and
$`\delta', \mathcal{l}', \kappa' > 0` for the output end, depending only on the end data, with the
following property.

Let $`u_k` be smooth solutions on the plane minus the punctures $`c \tau_k j` of the Floer equation
of $`K_{L_k,\tau_k}`, given by {name}`TauCeti.Floer.associativityPerturbation` applied to $`H`,
$`\operatorname{Hout}`, $`G`, $`G'`, $`L_k` and $`\tau_k` for structures $`J_k`, with $`L_k > 2` and
energy over the plane minus the punctures at most $`E_0 \ge 0`, which beyond the height $`T_0` are
$`J_i(t)` on the end lift $`z \mapsto c \tau_k i + a \tau_k i \varphi_0(z)` of every input end $`i`
and $`J_{\infty}(t)` on the output end read through $`(s, t) \mapsto \varphi_{\infty}(-s, t)`. Let
their ends converge at $`t = 0`, after applying {lean}`e`, to one-periodic orbits: to an orbit
$`x_i` of $`H_i` along the input end $`i`, and to an orbit $`x_{\infty}` of
$`-\operatorname{Hout}(-t)` along the output end. Then there is one subsequence $`\varphi` such that
along $`\varphi \circ \psi`, for every further subsequence $`\psi`, the conclusions of
{name}`exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation` at
every input end and of
{name}`exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation` at the
output end hold with the constants of each end: along each end the solutions break into a chain of
levels, Floer cylinders of the end data between one-periodic orbits ending at the end orbit of the
solutions, at heights above $`\max T_0 2 + 1` drifting apart and escaping along the end, at which
windows carry energy at least the $`\delta` of that end while windows far from all heights carry
less, each chain starting at the end orbit of any limit along that end. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i)))
    (hJin : ∀ i α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jin i))
      (univ ×ˢ (extChartAt I α).target))
    (hJint : ∀ i t x, (hω.symplecticFormAt x).Tames (Jin i t x))
    (hJinp : ∀ i, Periodic (Jin i) 1) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hJout : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJoutt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJoutp : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ i, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0))
    (hndout : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Fin 3 → ℝ, (∀ i, 0 < δ i ∧ 0 < ℓ i ∧ 0 < κ i) ∧ ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃T₀ : ℝ⦄ ⦃L τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) →
      (∀ i k s t x, T₀ ≤ s →
        J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, t)) x = Jin i t x) →
      (∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jout t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x : Fin 3 → ℝ → M⦄ ⦃x' : ℝ → M⦄,
      (∀ i, x i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) →
      x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
      (∀ i k, Tendsto (fun s ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, 0)))) atTop (𝓝 (e (x i 0)))) →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart .inf (-(s, 0))))) atTop (𝓝 (e (x' 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
        (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
        (∀ i' n, ENNReal.ofReal (δ i) ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ i) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
            (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                  zero.cylindricalEndLift w) z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
          ∫⁻ z in Ioo s (s + ℓ i) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) z)) z) < ENNReal.ofReal (δ i)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x i ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
          (∀ i', (Z i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i').card * κ i ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i') {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ s t, v i' (s, t + 1) = v i' (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) (z + (σ i' n, 0))))
              (e ∘ v i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin i y.2 (v i' y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i') y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i'))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (v i') y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n)))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n))))
                  i * zero.cylindricalEndLift w) (s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y) ∧
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x' ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ' ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart .inf (-(z + (σ i n, 0)))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart .inf (-(s, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄,
            y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  choose δ hδ ℓ hℓ κ hκ hin using fun i ↦
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation
      (Hout := Hout) (G := G) (G' := G') (i := i) (hH i) (hHs i) (hJin i) (hJint i) (hJinp i) he
      he_inj hde (hnd i)
  obtain ⟨δ', hδ', ℓ', hℓ', κ', hκ', hout⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation
      (H := H) (G := G) (G' := G') hHout hHouts hJout hJoutt hJoutp he he_inj hde hndout
  refine ⟨δ, ℓ, κ, fun i ↦ ⟨hδ i, hℓ i, hκ i⟩, δ', hδ', ℓ', hℓ', κ', hκ',
    fun T₀ L τ u J E₀ hL hJe hJe' hu hfl hE0 hE x x' hx hx' hux hux' ↦ ?_⟩
  -- Along a subsequence `θ`, the input end `i` has a chain of levels along a further
  -- subsequence, which persists along every subsequence of that one.
  have hstep (i : Fin 3) (θ : ℕ → ℕ) := hin i (L := fun k ↦ L (θ k)) (τ := fun k ↦ τ (θ k))
    (u := fun k ↦ u (θ k)) (J := fun k ↦ J (θ k)) (fun k ↦ hL (θ k)) (fun k ↦ hJe i (θ k))
    (fun k ↦ hu (θ k)) (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) (hx i) fun k ↦ hux i (θ k)
  -- Extract along the input ends `0`, `1` and `2` in turn, then along the output end.
  obtain ⟨φ₀, hφ₀, h₀⟩ := hin 0 hL (hJe 0) hu hfl hE0 hE (hx 0) (hux 0)
  obtain ⟨φ₁, hφ₁, h₁⟩ := hstep 1 φ₀
  obtain ⟨φ₂, hφ₂, h₂⟩ := hstep 2 (φ₀ ∘ φ₁)
  obtain ⟨φ₃, hφ₃, h₃⟩ := hout (L := fun k ↦ L (φ₀ (φ₁ (φ₂ k))))
    (τ := fun k ↦ τ (φ₀ (φ₁ (φ₂ k)))) (u := fun k ↦ u (φ₀ (φ₁ (φ₂ k))))
    (J := fun k ↦ J (φ₀ (φ₁ (φ₂ k)))) (fun k ↦ hL _) (fun k ↦ hJe' _) (fun k ↦ hu _)
    (fun k ↦ hfl _) hE0 (fun k ↦ hE _) hx' fun k ↦ hux' _
  -- Each chain holds along every further subsequence, here along the rest of the composite.
  refine ⟨φ₀ ∘ φ₁ ∘ φ₂ ∘ φ₃, hφ₀.comp (hφ₁.comp (hφ₂.comp hφ₃)), fun i ψ hψ ↦ ?_,
    fun ψ hψ ↦ h₃ hψ⟩
  fin_cases i
  · exact h₀ (hφ₁.comp (hφ₂.comp (hφ₃.comp hψ)))
  · exact h₁ (hφ₂.comp (hφ₃.comp hψ))
  · exact h₂ (hφ₃.comp hψ)

end Assembly

end TauCeti.SmoothTwoForm.IsNondegenerate
