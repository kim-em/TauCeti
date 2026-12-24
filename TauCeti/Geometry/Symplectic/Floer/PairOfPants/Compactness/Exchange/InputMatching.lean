/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
import scripts.DocRoles

set_option doc.verso true

/-!
# Matching the levels along the input ends of the input-exchange family with its end orbits

Graded commutativity of the pair-of-pants product runs through the input-exchange family of Floer
data on $`S = \mathbb{C} \setminus \{0, 1\}`: the perturbations
$`K_c = \operatorname{exchangePerturbation}(H, c)` ({name}`TauCeti.Floer.exchangePerturbation`
applied to $`H` and $`c`), $`0 \le c \le 1`. Beyond the height $`2` of an input end
$`q \in \{0, 1\}`, every member of the family is the cylindrical datum $`H_q(t) dt` in the end
coordinate of $`q`, whatever $`c`
({name}`TauCeti.Floer.exchangePerturbation_eq_smul_endAngularForm`).

Let $`u_k` be solutions of the family with parameters $`0 \le c_k \le 1`, for structures that are
end structures $`J_q(t)` beyond a common height $`T_0` of the input end $`q`, read in the end chart
$`\varphi_q` ({name}`TauCeti.Floer.endChart`), in which $`s \to \infty` along the end. Along a
subsequence, Gromov–Floer compactness gives a limit $`v` of the $`u_k` on $`S`, and at heights
$`R_k \to \infty` of the end a level $`g`, the limit of the translated readings
$`u_k(\varphi_q(s + R_k, t))`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Breaking")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_exchangePerturbation`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves, in the same
namespace, the matching conditions that join these levels at orbits, assuming that every
one-periodic orbit of $`H_q` is nondegenerate:

* *The first level starts at the end orbit of the limit.* If no energy is lost along the neck
  between the limit and the level, over $`\varphi_q((\rho, R_k - \rho) \times [0, 1])` for large
  $`\rho`, the level $`g` starts at the end orbit of $`v` as $`s \to -\infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation)}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation`),
  and conversely the limit $`v` ends at the start of $`g`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_endChart_of_tendstoUniformlyOn_atBot_exchangePerturbation)}`tendstoUniformlyOn_endChart_of_tendstoUniformlyOn_atBot_exchangePerturbation`).
* *The last level ends at the end orbit of the solutions.* If every $`u_k` converges along the end
  to the same orbit $`x`, and no energy is lost beyond the level, then $`g` ends at $`x`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation)}`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation`).
* *Without breaking the limit keeps the end orbit.* If every $`u_k` converges along the end to the
  same orbit $`x`, and no energy is lost along the whole end, then $`v` converges to $`x` along the
  end
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_endChart_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation)}`tendstoUniformlyOn_endChart_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation`).

On an input end the positive end chart and the end Hamiltonian are $`\varphi_q` and $`H_q`
({name}`TauCeti.Floer.positiveEndChart_of_endSign_eq_one`,
{name}`TauCeti.Floer.positiveEndHamiltonian_of_endSign_eq_one`), and beyond the height $`\max T_0 2`
the data of every member of the family are the cylindrical end data. So these are the matching
conditions at an end of the pair of pants of
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`, with the height
and the end structures uniform in the parameters $`c_k`. Convergence is uniform in $`t \in [0, 1]`
after applying an injective immersion $`e : M \to F` into a finite-dimensional normed space, and the
convergence of the solutions to $`v` and to $`g` is only assumed pointwise at heights far enough
out, as for the limits of Gromov–Floer compactness off their bubbling points.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [FiniteDimensional ℝ F] in
/-- Solutions of the input-exchange family satisfy the hypotheses on the data of the matching
conditions at an input end {lean}`q` of the pair of pants: beyond the height {lean}`max T₀ 2` the
datum is $`H_q(t) dt` and the structures read in the positive end chart $`\varphi'_q = \varphi_q`
are the end structures $`J_q(t)`. -/
private theorem exchangeInputData (hq : q ≠ inf) {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k)
    (hc₁ : ∀ k, c k ≤ 1) {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x) :
    (∀ k w x, max T₀ 2 ≤ q.endSign * (q.endCoord w).re →
      exchangePerturbation H (c k) w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      ∀ k s t x, max T₀ 2 ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x :=
  ⟨fun k w x hw ↦ exchangePerturbation_eq_smul_endAngularForm (hc₀ k) (hc₁ k) hq
      ((le_max_right T₀ 2).trans hw) x,
    fun k s t x hs ↦ by
      rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq)]
      exact hJe k s t x ((le_max_left T₀ 2).trans hs)⟩

/-! ### The first level of an input end -/

/-- *The first level along an input end of the input-exchange family starts at the end orbit of the
limit.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let $`H_q` be
$`C^3` and of period one for an input end $`q \ne \infty` of $`S = \mathbb{C} \setminus \{0, 1\}`,
with every one-periodic orbit of $`H_q` nondegenerate, and let $`J_q(t)` be structures on the
tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the charts of
{lean}`M`. Let $`e : M \to F` be an injective $`C^1` map with injective differential into a
finite-dimensional normed space.

Let $`u_k` be $`C^3` solutions on $`S` of the Floer equation of the input-exchange data $`K_{c_k}`,
$`0 \le c_k \le 1`, for structures $`J_k` which are $`J_q(t)` beyond the height {lean}`T₀` of the
end {lean}`q` in the end chart $`\varphi_q`. Let $`R_k \to \infty`, and suppose that no energy is
lost along the necks between the heights $`\rho` and $`R_k - \rho` of the end: for every
$`\delta > 0` there is $`\rho` such that the energy of $`u_k \circ \varphi_q` for the datum
$`H_q(t) dt` over $`(\rho, R_k - \rho) \times [0, 1]` is eventually less than $`\delta`. Let
$`e(u_k(\varphi_q(s, t))) \to e(v(\varphi_q(s, t)))` for all large $`s`, and
$`e(u_k(\varphi_q(s + R_k, t))) \to e(g(s, t))` for all $`s` close enough to $`-\infty`, for
$`t \in [0, 1]`. If the loops of {lean}`v` along the end converge uniformly to $`e \circ x` as
$`s \to \infty`, then the loops of the level {lean}`g` converge uniformly to $`e \circ x` as
$`s \to -\infty`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
        (u k ∘ endChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s, t)))) atTop (𝓝 (e (v (endChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M} (hvx : TendstoUniformlyOn (fun s t ↦ e (v (endChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hKH, hJe'⟩ := exchangeInputData (H := H) hq hc₀ hc₁ hJe
  -- On the input end `q`, the positive end chart and Hamiltonian are `φ_q` and `H_q`.
  have h1 := endSign_eq_one hq
  rw [← positiveEndHamiltonian_of_endSign_eq_one H h1] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one h1] at hE hv hg hvx
  exact tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt hJqp
    he he_inj hde hnd hKH hJe' hu hfl hR hE hv hg hvx

/-- *The limit along an input end of the input-exchange family ends at the start of the first
level.* Under the hypotheses of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation`, if the loops
of the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to -\infty`, then the loops
$`t \mapsto v(\varphi_q(s, t))` of the limit along the end converge uniformly to $`e \circ x` as
$`s \to \infty`. -/
theorem tendstoUniformlyOn_endChart_of_tendstoUniformlyOn_atBot_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
        (u k ∘ endChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s, t)))) atTop (𝓝 (e (v (endChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (endChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨hKH, hJe'⟩ := exchangeInputData (H := H) hq hc₀ hc₁ hJe
  have h1 := endSign_eq_one hq
  rw [← positiveEndHamiltonian_of_endSign_eq_one H h1] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one h1] at hE hv hg ⊢
  exact tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot hω hH hHs hJq hJqt hJqp
    he he_inj hde hnd hKH hJe' hu hfl hR hE hv hg hgx

/-! ### The end orbit of the solutions -/

/-- *The last level along an input end of the input-exchange family ends at the end orbit of the
solutions.* Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation`, let $`u_k` be
$`C^3` solutions on $`S` of the input-exchange data $`K_{c_k}`, $`0 \le c_k \le 1`, with structures
$`J_q(t)` beyond the height {lean}`T₀` of the input end {lean}`q`, whose loops
$`t \mapsto u_k(\varphi_q(s, t))` along the end all converge uniformly to $`e \circ x` as
$`s \to \infty`. Let $`R_k \to \infty`, and suppose that no energy is lost beyond the heights
$`R_k`: for every $`\delta > 0` there is $`\rho` such that the energy of $`u_k \circ \varphi_q` over
$`(R_k + \rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If
$`e(u_k(\varphi_q(s + R_k, t))) \to e(g(s, t))` for all large $`s` and $`t \in [0, 1]`, then the
loops of the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (endChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
        (u k ∘ endChart q) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hKH, hJe'⟩ := exchangeInputData (H := H) hq hc₀ hc₁ hJe
  have h1 := endSign_eq_one hq
  rw [← positiveEndHamiltonian_of_endSign_eq_one H h1] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one h1] at hux hE hg
  exact tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt
    hJqp he he_inj hde hnd hKH hJe' hu hfl hux hR hE hg

/-- *Without breaking along an input end, the limit of the input-exchange family keeps the end
orbit.* Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_exchangePerturbation`, let $`u_k` be
$`C^3` solutions on $`S` of the input-exchange data $`K_{c_k}`, $`0 \le c_k \le 1`, with structures
$`J_q(t)` beyond the height {lean}`T₀` of the input end {lean}`q`, whose loops
$`t \mapsto u_k(\varphi_q(s, t))` along the end all converge uniformly to $`e \circ x` as
$`s \to \infty`. Suppose that no energy is lost along the end: for every $`\delta > 0` there is
$`\rho` such that the energy of $`u_k \circ \varphi_q` over $`(\rho, \infty) \times [0, 1]` is
eventually less than $`\delta`. If $`e(u_k(\varphi_q(s, t))) \to e(v(\varphi_q(s, t)))` for all
large $`s` and $`t \in [0, 1]`, then the loops $`t \mapsto v(\varphi_q(s, t))` of the limit along
the end converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_endChart_of_forall_tendstoUniformlyOn_endChart_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (endChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
        (u k ∘ endChart q) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart q (s, t)))) atTop (𝓝 (e (v (endChart q (s, t)))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (endChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨hKH, hJe'⟩ := exchangeInputData (H := H) hq hc₀ hc₁ hJe
  have h1 := endSign_eq_one hq
  rw [← positiveEndHamiltonian_of_endSign_eq_one H h1] at hnd hE
  rw [← positiveEndChart_of_endSign_eq_one h1] at hux hE hv ⊢
  exact tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart hω hH
    hHs hJq hJqt hJqp he he_inj hde hnd hKH hJe' hu hfl hux hE hv

end TauCeti.SmoothTwoForm.IsNondegenerate
