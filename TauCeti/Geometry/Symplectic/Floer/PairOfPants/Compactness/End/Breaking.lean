/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer cylinders breaking off along the ends of the pair of pants

Solutions of bounded energy of a Floer problem in a closed manifold may lose energy along an end
$`q` of the thrice-punctured sphere, where a Floer cylinder breaks off. This file finds it for any
perturbations $`K_k` which beyond a common height of $`q` are the cylindrical datum $`H_q(t) dt`.

Read the end $`q` in its positive end chart $`\varphi'_q(s, t)`
({name}`TauCeti.Floer.positiveEndChart`), in which $`s \to \infty` along the end: it is the end
chart $`\varphi_q` ({name}`TauCeti.Floer.endChart`) on the input ends and
$`(s, t) \mapsto \varphi_{\infty}(-s, -t)` on the output end. In it the datum $`H_q(t) dt` reads as
the cylindrical datum $`H'_q(t) dt` of the end Hamiltonian $`H'_q(t) = \pm H_q(\pm t)`
({name}`TauCeti.Floer.positiveEndHamiltonian`).

*Solutions on an open set containing the whole end.* Let the structures be end structures $`J'_q(t)`
beyond a height $`a` in $`\varphi'_q`, and let $`u_k` be smooth solutions on an open set $`U`
containing the whole image of $`\varphi'_q`, with energy at most $`E_0`. Their readings
$`u_k \circ \varphi'_q` are Floer half-cylinders of $`H'_q(t) dt` beyond $`a`, with energy at most
$`E_0`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart)}`contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). The breaking of Floer
half-cylinders, {module}`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`, therefore applies
to the readings, with a threshold $`\delta` that depends only on the end data, not on the data $`K`
or the height $`a`. This applies to every family of Floer data on the pair of pants and its capped
domains whose members agree with $`H_q(t) dt` beyond a uniform height on the end $`q`, whenever the
whole end lies in the domain of the solutions.

*Solutions on the pair of pants.* On $`S = \mathbb{C} \setminus \{0, 1\}` itself, $`\varphi'_q`
meets the other punctures for negative $`s`, so the reading $`u_k \circ \varphi'_q` of a solution
$`u_k` on $`S` is only smooth on a half-cylinder. This covers, for instance, the members of the
input-exchange family along its input ends
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Breaking`).
Since $`\varphi'_q` maps the half-cylinder $`s > 0` into $`S`, the reading is smooth there and of
period one in $`t`. Beyond the height $`\max T_0 2 + 1` it solves the Floer equation of
$`H'_q(t) dt` and $`J_q(t)`, with energy over the half-strip at most the energy of $`u_k`, by the
readings of the ends of Floer pairs of pants
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback`). The breaking of Floer
half-cylinders, which only asks for maps smooth on a half-cylinder, applies to the readings, with a
threshold $`\delta` that depends only on the end data, not on the perturbations.

The end may also move with the members of the family. If, read through an affine map
$`A_k(w) = c_k + a_k w`, the member $`k` is $`H_q(t) dt` beyond the height $`T` on the end $`q`, as
on the input ends of the associativity family or on the output end of the input-exchange family,
recentred at its parameter, read the end through $`A_k \circ \varphi'_q`. Such a moved end may meet
the other punctures for small $`s`, so only its part $`s > T` is assumed to lie in the domain $`U_k`
of the member $`k`, which may move with $`k` as well, as the punctures of the associativity family
do. Beyond $`T` the readings are Floer half-cylinders of the same end data
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart)}`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`), and the breaking of Floer
half-cylinders applies again, with a threshold $`\delta` independent of the affine maps.

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart`:
  for solutions on an open set containing the whole end and heights $`R_k \to \infty`, a subsequence
  of the translated readings $`u_k(\varphi'_q(z + (R_k, 0)))` converges in $`C^1`, off the
  translates $`Z + (0, n)` of a finite set $`Z` of the strip with $`\#Z \cdot \delta \le E_0`, to a
  $`C^1` Floer cylinder of $`H'_q(t) dt` and $`J'_q(t)` of energy at most $`E_0`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart)}`exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart`:
  when moreover the one-periodic orbits of $`H'_q` are nondegenerate, the limit cylinder runs from
  an orbit $`x_-` at $`s \to -\infty` to an orbit $`x_+` at $`s \to \infty`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart`:
  for smooth solutions with energy at most $`E_0` of perturbations which are $`H_q(t) dt` beyond a
  common height of an end $`q`, and heights $`R_k \to \infty`, a subsequence of the translated
  readings $`u_k(\varphi'_q(z + (R_k, 0)))` converges in $`C^1`, off the translates $`Z + (0, n)` of
  a finite set $`Z` of the strip with $`\#Z \cdot \delta \le E_0`, to a $`C^1` Floer cylinder of
  $`H'_q(t) dt` and $`J_q(t)` of energy at most $`E_0`, and every disc about a point of $`Z`
  eventually carries energy at least $`\delta`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart)}`exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart`:
  when moreover the one-periodic orbits of $`H'_q` are nondegenerate, the limit cylinder runs from
  an orbit $`x_-` of $`H'_q` at $`s \to -\infty` to an orbit $`x_+` at $`s \to \infty`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart)}`exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart`:
  the same along ends read through affine maps $`A_k`, for the readings
  $`u_k(A_k(\varphi'_q(z + (R_k, 0))))`.

The bubbles at the points of $`Z` and the matching of the levels are not treated here.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points).
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the ends of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### Solutions on an open set containing the whole end -/

/-- *The translated ends of Floer solutions in a closed manifold converge in $`C^1` to a Floer
cylinder of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold
{lean}`M`, let $`H_q` be a Hamiltonian of period one and $`C^3` for the end {lean}`q`, let
$`J'_q(t)` be end structures on the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω`
and $`C^2` in the charts of {lean}`M`, and let $`e : M \to F` be an injective $`C^1` map into a
normed space, such as the Whitney embedding. There is a threshold $`\delta > 0` with the following
property. Let $`K_k` be data equal to $`H_q(t) dt` beyond the height $`a` of the end {lean}`q`, let
$`U` be an open set containing the whole image of the positive end chart $`\varphi'_q`, and let
$`u_k` be smooth maps on $`U` solving the Floer equation of $`K_k` there for structures $`J_k`,
which beyond $`a` are the end structures $`J'_q(t)` in the positive end chart, with energy over $`U`
at most $`E_0 \ge 0`. Let $`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`, a
finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map
$`v` of period one in $`t` such that, along $`\varphi`, for the translated ends
$`v_k(z) = u_k(\varphi'_q(z + (R_k, 0)))` and writing {lean}`G` for the complement of the translates
$`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the datum
  $`H'_q(t) dt` of the positive end;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J'_q(t, v) (\partial_t v - X_{H'_q(t)}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart
    (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, a ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, a ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      IsOpen U → (∀ ζ, positiveEndChart q ζ ∈ U) → Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) U) →
      (∀ k, ∀ z ∈ U,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J'_q(t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun a K U u J R E₀ hKH hJe hU hUq hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `a`.
  have h (k : ℕ) := contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart hω
    (hKH k) hH (hHs.of_le (by norm_num)) (hJe k) hJqt hU hUq (hu k) (hfl k) hE0 (hE k)
  exact h1 hR (sub_one_lt _) (fun k ↦ (h k).1.contMDiffOn)
    (fun k s t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun k ↦ (h k).2.1) (fun k ↦ (h k).2.2.1) fun k ↦ (h k).2.2.2

/-- *The translated ends of Floer solutions in a closed manifold converge to a Floer cylinder
between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart`, let
moreover $`H_q` be $`C^4`, the end structures $`J'_q(t)` be $`C^3` in the charts of {lean}`M`,
{lean}`e` have injective differential into a finite-dimensional space, and let every one-periodic
orbit of the Hamiltonian $`H'_q` of the positive end be nondegenerate. There is a threshold
$`\delta > 0` with the following property. Let $`K_k` be data equal to $`H_q(t) dt` beyond the
height $`a` of the end {lean}`q`, let $`U` be an open set containing the whole image of the positive
end chart $`\varphi'_q`, let $`u_k` be smooth solutions on $`U` of the Floer equation of $`K_k` for
structures $`J_k`, equal to $`J'_q(t)` beyond $`a` in the positive end chart, with energy over $`U`
at most $`E_0 \ge 0`, and let $`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`,
a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a
map $`v` of period one in $`t`, $`C^1` off the translates $`Z + (0, n)` of $`Z` and solving there
the Floer equation of $`H'_q(t) dt` and $`J'_q(t)`, whose energy density is integrable over the
strip with integral at most $`E_0`, such that the translated ends
$`u_{\varphi n}(\varphi'_q(z + (R_{\varphi n}, 0)))` converge to $`v` off the translates of $`Z`,
locally uniformly after applying {lean}`e`, and the loops of $`v` converge uniformly after applying
{lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit $`x_-` of $`H'_q` as $`s \to -\infty`
and to a one-periodic orbit $`x_+` of $`H'_q` as $`s \to \infty`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
          0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, a ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, a ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      IsOpen U → (∀ ζ, positiveEndChart q ζ ∈ U) → Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) U) →
      (∀ k, ∀ z ∈ U,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J'_q(t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun a K U u J R E₀ hKH hJe hU hUq hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `a`.
  have h (k : ℕ) := contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart hω
    (hKH k) hH (hHs.of_le (by norm_num)) (hJe k) hJqt hU hUq (hu k) (hfl k) hE0 (hE k)
  exact h1 hR (sub_one_lt _) (fun k ↦ (h k).1.contMDiffOn)
    (fun k s t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun k ↦ (h k).2.1) (fun k ↦ (h k).2.2.1) fun k ↦ (h k).2.2.2

/-! ### Solutions on the pair of pants -/

open TauCeti.ThricePuncturedSphere.Puncture

variable {q : Puncture}

/-! ### The end of one solution -/

omit [I.Boundaryless] [CompactSpace M] in
/-- *The energy of an end of a Floer solution with a cylindrical end.* Let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q` of $`S = \mathbb{C} \setminus \{0, 1\}`, and let
{lean}`u` be a $`C^1` solution on $`S` of the Floer equation of {lean}`K` for structures {lean}`J`
which on the end {lean}`q` beyond {lean}`T₀` are structures $`J_q(t)` in the positive end chart
$`\varphi'_q`, tamed by {lean}`ω`, with energy over $`S` at most $`E_0 \ge 0`. Then the energy
density of its reading $`u \circ \varphi'_q`, for the datum $`H'_q(t) dt`, is integrable over the
half-strip $`[\max T_0 2 + 1, \infty) \times [0, 1)`, with integral at most {lean}`E₀`. -/
private theorem integrableOn_and_setIntegral_le_comp_positiveEndChart (hω : ω.IsNondegenerate)
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀) :
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q)) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z ≤ E₀ := by
  set a := max T₀ 2
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  -- Beyond the height `a ≥ 2` the positive end chart maps into `S`.
  have hmem (z : ℝ × ℝ) (hz : a < z.1) : positiveEndChart q z ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right T₀ 2])
  -- The energy over the open half-band `(a, ∞) × (0, 1)` is at most that of `u`.
  have hΩ : IsOpen (Ioi a ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioi.prod isOpen_Ioo
  have hlin := (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen q
    hKH hH hHd isOpen_thricePuncturedSphereReal (hu.mdifferentiableOn one_ne_zero)
    (le_max_left T₀ 2) hmem hΩ.measurableSet (t₀ := 0) (by rw [zero_add])).trans hE
  have hnn (z : ℝ × ℝ) (hz : z ∈ Ioi a ×ˢ Ioo (0 : ℝ) 1) :
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) z :=
    floerEnergyDensity_nonneg hω (hJqt _ _)
      (isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le hKH hH hHs hJe hu hfl z
        hz.1.le)
  -- The vector fields of the data `0` and `H_q(t) dt` are continuous.
  have hX₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun w : ℝ × ℝ ↦ positiveEndHamiltonian H q w.2) := by
    rw [zero_add]
    exact (contMDiff_uncurry_positiveEndHamiltonian hHs).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨hint, hle⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ subset_rfl
    (hu.comp (contDiff_positiveEndChart q 1).contMDiff.contMDiffOn fun z hz ↦ hmem z hz.1)
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₀).continuous.continuousOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₁).continuous.continuousOn
    hnn hE0 hlin
  -- The half-strip `[a + 1, ∞) × [0, 1)` lies in the half-band up to a null set.
  have hsub : Ici (a + 1) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume] Ioi a ×ˢ Ioo (0 : ℝ) 1 := by
    have h : Ici (a + 1) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume] Ioi a ×ˢ Ico (0 : ℝ) 1 :=
      Eventually.of_forall fun y (hy : y ∈ Ici (a + 1) ×ˢ Ico (0 : ℝ) 1) ↦
        ⟨mem_Ioi.2 (by linarith [mem_Ici.1 hy.1]), hy.2⟩
    exact h.trans (Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ico.symm).subset
  exact ⟨hint.mono_set_ae hsub,
    (setIntegral_mono_set hint ((ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ hnn))
      hsub).trans hle⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- *The end of a Floer solution with a cylindrical end is a Floer half-cylinder.* Let {lean}`K` be
equal to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q` of
$`S = \mathbb{C} \setminus \{0, 1\}`. Let {lean}`u` be a smooth solution on $`S` of the Floer
equation of {lean}`K` for structures {lean}`J` which on the end {lean}`q` beyond {lean}`T₀` are
structures $`J_q(t)` in the positive end chart $`\varphi'_q`, tamed by {lean}`ω`, with energy over
$`S` at most $`E_0 \ge 0`. Then its reading $`u \circ \varphi'_q` is smooth on the half-cylinder
$`s > 0`, of period one in $`t`, and beyond the height {lean}`max T₀ 2 + 1` it solves the Floer
equation of $`H'_q(t) dt` and $`J_q(t)`, with integrable energy density over the half-strip beyond
that height and integral at most {lean}`E₀`. These are the hypotheses of the breaking of Floer
half-cylinders. -/
theorem contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart (hω : ω.IsNondegenerate)
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ positiveEndChart q) (Ioi 0 ×ˢ univ) ∧
      (∀ s t, (u ∘ positiveEndChart q) (s, t + 1) = (u ∘ positiveEndChart q) (s, t)) ∧
      (∀ z : ℝ × ℝ, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q)) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z ≤ E₀ := by
  have hu1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by norm_num)
  obtain ⟨hint, hle⟩ := integrableOn_and_setIntegral_le_comp_positiveEndChart hω hKH hH hHs hJqt
    hJe hu1 hfl hE0 hE
  obtain ⟨hr, hper, hfl'⟩ := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart
    hKH hH hHs hJe (by norm_num) hu hfl
  exact ⟨hr, fun s t ↦ hper s t, fun z hz ↦ hfl' z (by linarith), hint, hle⟩

/-! ### Breaking along the ends -/

/-- *The translated ends of Floer solutions with cylindrical ends in a closed manifold converge in
$`C^1` to a Floer cylinder of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a closed
manifold {lean}`M`, let {lean}`q` be an end of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}`, read in its positive end chart $`\varphi'_q`
({name}`TauCeti.Floer.positiveEndChart`), and let $`H_q` be $`C^3` and of period one, with end
Hamiltonian $`H'_q(t) = \pm H_q(\pm t)` in that chart
({name}`TauCeti.Floer.positiveEndHamiltonian`). Let $`J_q(t)` be structures on the tangent spaces of
{lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`, and let
$`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney embedding. There
is a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth maps on $`S` solving
the Floer equation of perturbations $`K_k` there for structures $`J_k`, where beyond the height
$`T_0` of the end {lean}`q` the perturbations $`K_k` are $`H_q(t) dt` and the structures $`J_k` are
$`J_q(t)` in the positive end chart, and with energy over $`S` at most $`E_0 \ge 0`. Let
$`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`, a finite set $`Z` in the
strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in
$`t` such that, along $`\varphi`, for the translated ends $`v_k(z) = u_k(\varphi'_q(z + (R_k, 0)))`
and writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the datum
  $`H'_q(t) dt`;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J_q(t, v) (\partial_t v - X_{H'_q(t)}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart
    (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in Metric.ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J_q(t)` of the end `q`.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun T₀ K u J R E₀ hKH hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ 2 + 1`, smooth for `s > 0`.
  have hk (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart hω (hKH k) hH
    (hHs.of_le (by norm_num)) hJqt (hJe k) (hu k) (hfl k) hE0 (hE k)
  exact h1 hR (by positivity) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1)
    (fun k ↦ (hk k).2.2.2.1) (fun k ↦ (hk k).2.2.2.2)

/-- *The translated ends of Floer solutions with cylindrical ends in a closed manifold converge to a
Floer cylinder between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart`, let
moreover $`H_q` be $`C^4`, the structures $`J_q(t)` be $`C^3` in the charts of {lean}`M`, {lean}`e`
have injective differential into a finite-dimensional normed space, and let every one-periodic orbit
of the end Hamiltonian $`H'_q` in the positive end chart be nondegenerate. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be smooth maps on $`S` solving the Floer
equation of perturbations $`K_k` there for structures $`J_k`, where beyond the height $`T_0` of the
end {lean}`q` the perturbations $`K_k` are $`H_q(t) dt` and the structures $`J_k` are $`J_q(t)` in
the positive end chart, and with energy over $`S` at most $`E_0 \ge 0`. Let $`R_k \to \infty` be
heights. Then there are a subsequence $`\varphi`, a finite set $`Z` in the strip
$`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`
such that, writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* $`v` is $`C^1` on {lean}`G` and solves there the Floer equation of $`H'_q(t) dt` and $`J_q(t)`;
* along $`\varphi` the translated ends $`z \mapsto u_k(\varphi'_q(z + (R_k, 0)))` converge to $`v`
  on {lean}`G`, locally uniformly after applying {lean}`e`;
* the energy density of $`v` is integrable over the strip $`\mathbb{R} \times [0, 1)`, with integral
  at most $`E_0`;
* there are one-periodic orbits $`x_-` and $`x_+` of $`H'_q` such that the loops
  $`t \mapsto v(s, t)` converge to $`x_-` as $`s \to -\infty` and to $`x_+` as $`s \to \infty`,
  pointwise in {lean}`M` and uniformly after applying {lean}`e`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J_q(t)` of the end `q`.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun T₀ K u J R E₀ hKH hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ 2 + 1`, smooth for `s > 0`.
  have hk (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart hω (hKH k) hH
    (hHs.of_le (by norm_num)) hJqt (hJe k) (hu k) (hfl k) hE0 (hE k)
  exact h1 hR (by positivity) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1)
    (fun k ↦ (hk k).2.2.2.1) (fun k ↦ (hk k).2.2.2.2)

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### Ends read through affine maps

The results of this section read solutions along an end through an affine map
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart)}`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`).
-/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer
open TauCeti.Complex (realChart)

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *The translated ends of Floer solutions along ends read through affine maps converge in $`C^1`
to a Floer cylinder of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a closed
manifold {lean}`M`, let $`H_q` be a Hamiltonian of period one and $`C^3` for the end {lean}`q`, let
$`J'_q(t)` be end structures on the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω`
and $`C^2` in the charts of {lean}`M`, and let $`e : M \to F` be an injective $`C^1` map into a
normed space, such as the Whitney embedding. There is a threshold $`\delta > 0` with the following
property. Let $`A_k(w) = c_k + a_k w`, $`a_k \ne 0`, be affine maps of $`\mathbb{C}`, and $`K_k`
data such that $`w \mapsto K_k(A_k w) \circ (a_k \cdot)` is $`H_q(t) dt` beyond the height $`T` of
the end {lean}`q`. Let $`U_k` be open sets, $`U_k` containing the image under $`A_k` of the part
$`s > T` of the positive end chart $`\varphi'_q`, and let $`u_k` be smooth maps on $`U_k` solving
the Floer equation of $`K_k` there for structures $`J_k`, which beyond $`T` are the end structures
$`J'_q(t)` in the chart $`A_k \circ \varphi'_q`, with energy over $`U_k` at most $`E_0 \ge 0`. Let
$`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`, a finite set $`Z` in the
strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in
$`t` such that, along $`\varphi`, for the translated ends
$`v_k(z) = u_k(A_k(\varphi'_q(z + (R_k, 0))))` and writing {lean}`G` for the complement of the
translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the datum
  $`H'_q(t) dt` of the positive end;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J'_q(t, v) (\partial_t v - X_{H'_q(t)}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart
    (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T : ℝ⦄ ⦃c a : ℕ → ℂ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃U : ℕ → Set (ℝ × ℝ)⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, (∀ k, a k ≠ 0) →
      (∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
        (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
          H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T ≤ s →
        J k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t))) x = Jq t x) →
      (∀ k, IsOpen (U k)) →
      (∀ k ζ, T < ζ.1 → realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (U k)) →
      (∀ k, ∀ z ∈ U k,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U k, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u (φ n) (realChart (fun w ↦ c (φ n) + a (φ n) * w)
            (positiveEndChart q (w + (R (φ n), 0))))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (realChart (fun w ↦ c (φ n) + a (φ n) * w)
            (positiveEndChart q (w + (R (φ n), 0)))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (realChart (fun w ↦ c (φ n) + a (φ n) * w)
            (positiveEndChart q (z + (R (φ n), 0))))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (realChart (fun w ↦ c (φ n) + a (φ n) * w)
              (positiveEndChart q (w + (R (φ n), 0))))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J'_q(t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun T c a K U u J R E₀ ha hKH hJe hU hUq hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings through `Aₖ ∘ φ'_q` are half-cylinders of these data beyond `T`.
  have h (k : ℕ) :=
    hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart (ha k) (hKH k)
      hH (hHs.of_le (by norm_num)) (hU k) (hUq k) (n := (⊤ : ℕ∞)) (by simp) (hu k) (hJe k) hJqt
      (hfl k) hE0 (hE k) (lt_add_one T)
  exact h1 (u := fun k ↦ (u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q) hR
    (lt_add_one T) (fun k ↦ (h k).1) (fun k ↦ (h k).2.1) (fun k ↦ (h k).2.2.1)
    (fun k ↦ (h k).2.2.2.1) fun k ↦ (h k).2.2.2.2

/-- *The translated ends of Floer solutions along ends read through affine maps converge to a Floer
cylinder between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart`, let
moreover $`H_q` be $`C^4`, the end structures $`J'_q(t)` be $`C^3` in the charts of {lean}`M`,
{lean}`e` have injective differential into a finite-dimensional space, and let every one-periodic
orbit of the Hamiltonian $`H'_q` of the positive end be nondegenerate. There is a threshold
$`\delta > 0` with the following property. Let $`A_k(w) = c_k + a_k w`, $`a_k \ne 0`, be affine maps
of $`\mathbb{C}`, and $`K_k` data such that $`w \mapsto K_k(A_k w) \circ (a_k \cdot)` is
$`H_q(t) dt` beyond the height $`T` of the end {lean}`q`. Let $`U_k` be open sets, $`U_k` containing
the image under $`A_k` of the part $`s > T` of the positive end chart $`\varphi'_q`, let $`u_k` be
smooth solutions on $`U_k` of the Floer equation of $`K_k` for structures $`J_k`, equal to
$`J'_q(t)` beyond $`T` in the chart $`A_k \circ \varphi'_q`, with energy over $`U_k` at most
$`E_0 \ge 0`, and let $`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`, a
finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map
$`v` of period one in $`t`, $`C^1` off the translates $`Z + (0, n)` of $`Z` and solving there the
Floer equation of $`H'_q(t) dt` and $`J'_q(t)`, whose energy density is integrable over the strip
with integral at most $`E_0`, such that the translated ends
$`u_{\varphi n}(A_{\varphi n}(\varphi'_q(z + (R_{\varphi n}, 0))))` converge to $`v` off the
translates of $`Z`, locally uniformly after applying {lean}`e`, and the loops of $`v` converge
uniformly after applying {lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit $`x_-` of
$`H'_q` as $`s \to -\infty` and to a one-periodic orbit $`x_+` of $`H'_q` as $`s \to \infty`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
          0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T : ℝ⦄ ⦃c a : ℕ → ℂ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃U : ℕ → Set (ℝ × ℝ)⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, (∀ k, a k ≠ 0) →
      (∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
        (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
          H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T ≤ s →
        J k (realChart (fun w ↦ c k + a k * w) (positiveEndChart q (s, t))) x = Jq t x) →
      (∀ k, IsOpen (U k)) →
      (∀ k ζ, T < ζ.1 → realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (U k)) →
      (∀ k, ∀ z ∈ U k,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U k, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (realChart (fun w ↦ c (φ n) + a (φ n) * w)
            (positiveEndChart q (w + (R (φ n), 0)))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J'_q(t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun T c a K U u J R E₀ ha hKH hJe hU hUq hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings through `Aₖ ∘ φ'_q` are half-cylinders of these data beyond `T`.
  have h (k : ℕ) :=
    hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart (ha k) (hKH k)
      hH (hHs.of_le (by norm_num)) (hU k) (hUq k) (n := (⊤ : ℕ∞)) (by simp) (hu k) (hJe k) hJqt
      (hfl k) hE0 (hE k) (lt_add_one T)
  exact h1 (u := fun k ↦ (u k ∘ realChart fun w ↦ c k + a k * w) ∘ positiveEndChart q) hR
    (lt_add_one T) (fun k ↦ (h k).1) (fun k ↦ (h k).2.1) (fun k ↦ (h k).2.2.1)
    (fun k ↦ (h k).2.2.2.1) fun k ↦ (h k).2.2.2.2

end TauCeti.SmoothTwoForm.IsNondegenerate
