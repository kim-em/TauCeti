/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Topology.Separation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Solutions of the associativity family break off Floer cylinders along their ends

The associativity of the pair-of-pants product compares the two compositions $`(x_1 x_2) x_3` and
$`x_1 (x_2 x_3)` through the one-parameter family of Floer data $`K_{\tau}` =
{name}`TauCeti.Floer.associativityPerturbation` applied to $`H`, $`\mathrm{Hout}`, $`G`, $`G'`, $`L`
and $`\tau`, $`\tau \in \mathbb{R}`, on spheres with three input ends at the moving punctures
$`c(\tau, i) = \operatorname{associativityCenter}(f, \tau, i)`, of scales
$`a(\tau, i) = \operatorname{associativityScale}(f, \tau, i)`, for the plumbing factor
$`f = e^{-2\pi L} / 4`, and output end at $`\infty`. In a closed manifold $`M`, a sequence $`u_k` of
solutions for parameters $`\tau_k` of bounded energy converges off finitely many bubbling points to
a solution of the limit datum, which breaks off a periodic orbit at each of its four ends
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.LimitOrbit`).
Energy may also escape along the ends, where Floer cylinders break off. This file finds them.

* *The input ends.* For $`L > 2` the family is $`H_i(t) dt` beyond the height $`2` of the input end
  $`i`, read through its end lift $`z \mapsto c \tau i + a \tau i \varphi_0(z)`
  ({name}`TauCeti.Floer.associativityPerturbation_cylindricalEndLift_of_two_le`), and the input
  discs of radius $`\|a \tau i\| / 2` about the punctures are pairwise disjoint, so the part
  $`s > 0` of every input end avoids the punctures
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.inputEnd_associativityPerturbation)}`inputEnd_associativityPerturbation`,
  beyond a height $`\max T_0 2`). Read through the end lift, each $`u_k` is therefore a Floer
  half-cylinder of $`H_i(t) dt` and of the end structures $`J_i(t)` beyond the height $`\max T_0 2`,
  with energy at most that of $`u_k`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart)}`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). The end lift moves with
  $`\tau_k`, but in its coordinates the half-cylinder and its data do not, so the breaking along
  ends read through affine maps applies
  ({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking`, with the
  punctures of $`\tau_k` removed from the domain of $`u_k`). Read at heights $`R_k \to \infty`, the
  translated ends $`u_k(c \tau_k i + a \tau_k i \varphi_0(z + R_k))` converge, off the translates
  $`Z + (0, n)` of a finite set $`Z`, to a Floer cylinder of $`H_i` and $`J_i(t)` of energy at most
  the energy bound
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_associativityPerturbation)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_associativityPerturbation`),
  which runs between two orbits of $`H_i` when they are nondegenerate
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_realChart_associativityPerturbation)}`exists_pos_forall_exists_mem_periodicSolutions_realChart_associativityPerturbation`).
* *The output end.* The family is $`\mathrm{Hout}(t)\,dt` beyond the height $`2` of the output end,
  read through $`\varphi_{\infty}`
  ({name}`TauCeti.Floer.associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two`), and the
  punctures lie in the disc of radius $`2 e^{2\pi}`, which the part $`s > 1` of the output end
  avoids
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.outputEnd_associativityPerturbation)}`outputEnd_associativityPerturbation`,
  beyond a height $`\max T_0 2`). Read in the positive end chart
  $`\zeta \mapsto \varphi_{\infty}(-\zeta)` of the output end, in which it is a positive end, each
  $`u_k` is a Floer half-cylinder of the reversed Hamiltonian $`-\mathrm{Hout}(-t)` and of the
  structures $`J_{\infty}(-t)`, so the breaking along ends read through affine maps applies again,
  with the identity $`w \mapsto 0 + 1 w`. The translated ends
  $`u_k(\varphi_{\infty}(-(z + (R_k, 0))))` converge to a Floer cylinder of $`-\mathrm{Hout}(-t)`
  and $`J_{\infty}(-t)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endChart_associativityPerturbation)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endChart_associativityPerturbation`),
  which runs between two orbits of $`-\mathrm{Hout}(-t)` when they are nondegenerate
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_endChart_associativityPerturbation)}`exists_pos_forall_exists_mem_periodicSolutions_endChart_associativityPerturbation`).

All results are in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`, and are instances of
the breaking of Floer half-cylinders,
{module}`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`. The energy bound is the Floer
energy of the solutions over the sphere minus the punctures, which the energy identity of the family
bounds by their topological energy
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity")}`TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le`
in the namespace {name}`TauCeti.SmoothTwoForm`). Only the end Hamiltonian and the end structures
need to be regular; nothing is assumed of the structures between the ends beyond the Floer equation.

These are the first levels of the broken limits along the four ends. That consecutive levels meet is
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`; the selection
of the heights of all levels with no loss of energy, the bubbles at the points of $`Z`, and the
long-neck ends $`L \to \infty` of the family are not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ} {L : ℝ} {e : M → F}

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] in
/-- *The input end {lean}`i` of the associativity family beyond {lean}`max T₀ 2`.* Let $`L > 2` and
$`\tau \in \mathbb{R}`. Read through $`w \mapsto c \tau i + a \tau i w`, whose scale $`a \tau i` is
nonzero, the datum $`K_{\tau}` is $`H_i(t) dt` beyond the height {lean}`max T₀ 2` of the end $`0`;
structures {lean}`J` that are $`J_i(t)` beyond {lean}`T₀` on the end lift
$`z \mapsto c \tau i + a \tau i \varphi_0(z)` are $`J_i(t)` there in the positive end chart of $`0`
moved by this map; and the part $`s > \max T_0 2` of that moved chart avoids the punctures of
{lean}`τ`. -/
theorem inputEnd_associativityPerturbation {i : Fin 3} (hH : Periodic (H i) 1)
    (hL : 2 < L) (τ : ℝ) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {T₀ : ℝ} {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin t x) :
    associativityScale (Real.exp (-(2 * π * L)) / 4) τ i ≠ 0 ∧
      (∀ w x, max T₀ 2 ≤ zero.endSign * (zero.endCoord w).re →
        (associativityPerturbation H Hout G G' L τ
            (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * w) x).comp
            (ContinuousLinearMap.mul ℝ ℂ (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)) =
          H i (zero.endCoord w).im x • zero.endAngularForm w) ∧
      (∀ s t x, max T₀ 2 ≤ s →
        J (realChart (fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * w)
            (positiveEndChart .zero (s, t))) x = Jin t x) ∧
      ∀ ζ : ℝ × ℝ, max T₀ 2 < ζ.1 →
        realChart (fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * w) (positiveEndChart .zero ζ) ∈
            {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} := by
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  refine ⟨ha i, fun w x hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm
      hL τ hH ((le_max_right T₀ 2).trans hw) x,
    fun s t x hs ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [realChart_add_mul_positiveEndChart_zero]
    exact hJe s t x ((le_max_left T₀ 2).trans hs)
  · rw [realChart_add_mul_positiveEndChart_zero]
    exact ThricePuncturedSphere.equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne
      hsep (ha i) (by linarith [le_max_right T₀ 2])
/-- *The translated input ends of solutions of the associativity family converge in $`C^1` to a
Floer cylinder of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a compact
boundaryless manifold {lean}`M`, let $`L > 2`, let $`H_i` be a period-one $`C^3` Hamiltonian, and
let $`J_{\tau}(z, x)` be structures which, for every parameter $`\tau \in C`, are equal to
$`J_i(t, x)` beyond {lean}`T₀` on the input end {lean}`i` read through its end lift
$`z \mapsto c \tau i + a \tau i \varphi_0(z)`, for end structures $`J_i(t)` of period one in $`t`,
tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`. Let $`e : M \to F` be an injective $`C^1`
map into a normed space, such as the Whitney embedding. There is a threshold $`\delta > 0` with the
following property. Let $`\tau_k \in C` be parameters, $`u_k` smooth solutions of the Floer equation
for $`K_{\tau_k}` and $`J_{\tau_k}` on the plane minus the punctures of $`\tau_k`, with energy at
most $`E_0 \ge 0` there, and $`R_k \to \infty` heights. Then there are a subsequence $`\varphi`, a
finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map
$`v` of period one in $`t` such that, along $`\varphi`, for the translated input ends
$`v_k(z) = u_k(c \tau_k i + a \tau_k i \varphi_0(z + (R_k, 0)))` and writing {lean}`G` for the
complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the datum
  $`H_i(t) dt`;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J_i(t, v) (\partial_t v - X_{H_i}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_associativityPerturbation
    [I.Boundaryless] [CompactSpace M] (hω : ω.IsNondegenerate) {i : Fin 3}
    (hH : Periodic (H i) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i)))
    (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin t x)
    (hJin : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jin) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jin t x)) (hJper : Periodic Jin 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H i w.2) (fun w ↦ u (φ n) (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                zero.cylindricalEndLift z) (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                zero.cylindricalEndLift z) (w + (R (φ n), 0)))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                zero.cylindricalEndLift z) (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (realChart (fun z ↦
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                  zero.cylindricalEndLift z) (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) v y ≤ E₀ := by
  -- Breaking along the input end `i` read through `w ↦ c τₖ i + a τₖ i w`, in the positive end
  -- chart of `0`, whose end data are `H_i(t)` and `J_i(t)`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart
      (H := fun _ ↦ H i) (q := .zero) hH hHs hJin hJt hJper he he_inj
  refine ⟨δ, hδ, fun τ u R E₀ hR hτC hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_i(t) dt` on the moved end, the structures are those of the
  -- end, and the moved end avoids the punctures.
  have hk (k : ℕ) := inputEnd_associativityPerturbation (Hout := Hout) (G := G) (G' := G') hH hL
    (τ k) (hJe (τ k) (hτC k))
  have h' := h (T := max T₀ 2) (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2.2) hR hu hfl
    hE0 hE
  simpa only [realChart_add_mul_positiveEndChart_zero,
    positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero] using h'

/-- *The translated input ends of solutions of the associativity family converge to a Floer cylinder
between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_associativityPerturbation`, let
moreover $`H_i` be $`C^4`, the end structures $`J_i(t)` be $`C^3` in the charts of {lean}`M`,
{lean}`e` have injective differential into a finite-dimensional space, and let every one-periodic
orbit of $`H_i` be nondegenerate. There is a threshold $`\delta > 0` with the following property.
Let $`\tau_k \in C` be parameters, $`u_k` smooth solutions of the Floer equation for $`K_{\tau_k}`
and $`J_{\tau_k}` on the plane minus the punctures of $`\tau_k`, with energy at most $`E_0 \ge 0`
there, and $`R_k \to \infty` heights. Then there are a subsequence $`\varphi`, a finite set $`Z` in
the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one
in $`t`, $`C^1` off the translates $`Z + (0, n)` of $`Z` and solving there the Floer equation for
$`H_i(t) dt` and $`J_i(t)`, whose energy density is integrable over the strip with integral at most
$`E_0`, such that the translated input ends
$`u_{\varphi n}(c \tau_{\varphi n} i + a \tau_{\varphi n} i \varphi_0(z + (R_{\varphi n}, 0)))`
converge to $`v` off the translates of $`Z`, locally uniformly after applying {lean}`e`, and the
loops of $`v` converge uniformly after applying {lean}`e`, and pointwise in {lean}`M`, to a
one-periodic orbit $`x_-` of $`H_i` as $`s \to -\infty` and to a one-periodic orbit $`x_+` of $`H_i`
as $`s \to \infty`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_realChart_associativityPerturbation
    [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i))) (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin t x)
    (hJin : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jin) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jin t x)) (hJper : Periodic Jin 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                zero.cylindricalEndLift z) (w + (R (φ n), 0)))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking along the input end `i` read through `w ↦ c τₖ i + a τₖ i w`, in the positive end
  -- chart of `0`, whose end data are `H_i(t)` and `J_i(t)`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart
      (H := fun _ ↦ H i) (q := .zero) hH hHs hJin hJt hJper he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero]
        using hnd)
  refine ⟨δ, hδ, fun τ u R E₀ hR hτC hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_i(t) dt` on the moved end, the structures are those of the
  -- end, and the moved end avoids the punctures.
  have hk (k : ℕ) := inputEnd_associativityPerturbation (Hout := Hout) (G := G) (G' := G') hH hL
    (τ k) (hJe (τ k) (hτC k))
  have h' := h (T := max T₀ 2) (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2.2) hR hu hfl
    hE0 hE
  simpa only [realChart_add_mul_positiveEndChart_zero,
    positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero] using h'

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] in
/-- *The output end of the associativity family beyond {lean}`max T₀ 2`.* Let $`L > 2` and
$`\tau \in \mathbb{R}`. Read through the identity $`w \mapsto 0 + 1 w`, the datum $`K_{\tau}` is
$`\mathrm{Hout}(t)\,dt` beyond the height {lean}`max T₀ 2` of the end $`\infty`; structures
{lean}`J` that are $`J_{\infty}(t)` beyond {lean}`T₀` on the output end, read through
$`(s, t) \mapsto \varphi_{\infty}(-s, t)`, are the end structures $`J_{\infty}(-t)`, with the time
reversed, in the positive end chart of $`\infty`; and the part $`s > \max T_0 2` of that chart
avoids the punctures of {lean}`τ`. -/
theorem outputEnd_associativityPerturbation (hHout : Periodic Hout 1) (hL : 2 < L)
    (τ : ℝ) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x) :
    (∀ w x, max T₀ 2 ≤ inf.endSign * (inf.endCoord w).re →
      (associativityPerturbation H Hout G G' L τ (0 + 1 * w) x).comp
          (ContinuousLinearMap.mul ℝ ℂ 1) =
        Hout (inf.endCoord w).im x • inf.endAngularForm w) ∧
      (∀ s t x, max T₀ 2 ≤ s →
        J (realChart (fun w ↦ 0 + 1 * w) (positiveEndChart .inf (s, t))) x = Jout (-t) x) ∧
      ∀ ζ : ℝ × ℝ, max T₀ 2 < ζ.1 →
        realChart (fun w ↦ 0 + 1 * w) (positiveEndChart .inf ζ) ∈
          {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} := by
  obtain ⟨-, -, hcn⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  refine ⟨fun w x hw ↦
      associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf (H := H)
        (G := G) (G' := G') hL τ hHout ((le_max_right T₀ 2).trans hw) x,
    fun s t x hs ↦ ?_, fun ζ hζ j hj ↦ ?_⟩
  · rw [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_inf]
    exact hJe s (-t) x ((le_max_left T₀ 2).trans hs)
  · rw [TauCeti.Complex.realChart_zero_add_one_mul] at hj
    have hne : equivRealProdCLM.symm (positiveEndChart .inf ζ) ≠ 0 := by
      rw [positiveEndChart_apply, ← Puncture.endCenter_inf]
      exact equivRealProdCLM_symm_endChart_ne_endCenter _ _
    have hlt := (lt_fst_positiveEndCoord_inf_iff (r := max T₀ 2) hne).1
      (by rwa [fst_positiveEndCoord_positiveEndChart])
    rw [hj] at hlt
    have hexp : Real.exp (2 * π) ≤ Real.exp (2 * π * max T₀ 2) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, le_max_right T₀ 2])
    linarith [hcn j, norm_nonneg (associativityScale (Real.exp (-(2 * π * L)) / 4) τ j)]

/-- *The translated output ends of solutions of the associativity family converge in $`C^1` to a
Floer cylinder of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a compact
boundaryless manifold {lean}`M`, let $`L > 2`, let {lean}`Hout` be a period-one $`C^3` Hamiltonian,
and let $`J_{\tau}(z, x)` be structures which, for every parameter $`\tau \in C`, are equal to
$`J_{\infty}(t, x)` beyond {lean}`T₀` on the output end read through
$`(s, t) \mapsto \varphi_{\infty}(-s, t)`, for end structures $`J_{\infty}(t)` of period one in
$`t`, tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`. Let $`e : M \to F` be an injective
$`C^1` map into a normed space, such as the Whitney embedding. There is a threshold $`\delta > 0`
with the following property. Let $`\tau_k \in C` be parameters, $`u_k` smooth solutions of the Floer
equation for $`K_{\tau_k}` and $`J_{\tau_k}` on the plane minus the punctures of $`\tau_k`, with
energy at most $`E_0 \ge 0` there, and $`R_k \to \infty` heights. Read the output end in the
positive end chart $`\zeta \mapsto \varphi_{\infty}(-\zeta)`, in which it is a positive end, through
the translates $`v_k(z) = u_k(\varphi_{\infty}(-(z + (R_k, 0))))`. Then there are a subsequence
$`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t` such that, along $`\varphi`,
writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the reversed
  datum $`-\mathrm{Hout}(-t)\,dt`;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation for the reversed Hamiltonian $`-\mathrm{Hout}(-t)` and the
  structures $`J_{\infty}(-t)` on {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`.

Reflected back, $`w \mapsto v(-w)` is a Floer cylinder of {lean}`Hout` and $`J_{\infty}(t)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection")}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`).
-/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endChart_associativityPerturbation
    [I.Boundaryless] [CompactSpace M] (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJper : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
          (fun w ↦ u (φ n) (endChart .inf (-(w + (R (φ n), 0))))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (endChart .inf (-(w + (R (φ n), 0))))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (endChart .inf (-(z + (R (φ n), 0))))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (endChart .inf (-(w + (R (φ n), 0))))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v y ≤ E₀ := by
  -- Breaking along the output end read through the identity `w ↦ 0 + 1 w`, in its positive end
  -- chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-Hout(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart
      (H := fun _ ↦ Hout) (q := .inf) (Jq := fun t ↦ Jout (-t)) hHout hHouts
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJout α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJt (-t) x) hJper.comp_neg he he_inj
  refine ⟨δ, hδ, fun τ u R E₀ hR hτC hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Hout(t) dt` on the output end, the structures are those of
  -- the end, and the output end avoids the punctures.
  have hk (k : ℕ) := outputEnd_associativityPerturbation (H := H) (G := G) (G' := G') hHout hL
    (τ k) (hJe (τ k) (hτC k))
  have h' := h (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) (fun _ ↦ one_ne_zero)
    (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2) hR hu hfl
    hE0 hE
  simpa only [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_apply,
    Puncture.endSign_inf, neg_one_smul,
    positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout) Puncture.endSign_inf] using h'

/-- *The translated output ends of solutions of the associativity family converge to a Floer
cylinder between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endChart_associativityPerturbation`, let
moreover {lean}`Hout` be $`C^4`, the end structures $`J_{\infty}(t)` be $`C^3` in the charts of
{lean}`M`, {lean}`e` have injective differential into a finite-dimensional space, and let every
one-periodic orbit of the reversed Hamiltonian $`-\mathrm{Hout}(-t)` be nondegenerate. There is a
threshold $`\delta > 0` with the following property. Let $`\tau_k \in C` be parameters, $`u_k`
smooth solutions of the Floer equation for $`K_{\tau_k}` and $`J_{\tau_k}` on the plane minus the
punctures of $`\tau_k`, with energy at most $`E_0 \ge 0` there, and $`R_k \to \infty` heights. Then
there are a subsequence $`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`, $`C^1` off the translates
$`Z + (0, n)` of $`Z` and solving there the Floer equation for $`-\mathrm{Hout}(-t)` and
$`J_{\infty}(-t)`, whose energy density is integrable over the strip with integral at most $`E_0`,
such that the translated output ends $`u_{\varphi n}(\varphi_{\infty}(-(z + (R_{\varphi n}, 0))))`
converge to $`v` off the translates of $`Z`, locally uniformly after applying {lean}`e`, and the
loops of $`v` converge uniformly after applying {lean}`e`, and pointwise in {lean}`M`, to a
one-periodic orbit $`x_-` of $`-\mathrm{Hout}(-t)` as $`s \to -\infty` and to a one-periodic orbit
$`x_+` of $`-\mathrm{Hout}(-t)` as $`s \to \infty`. Run backwards, these are orbits of {lean}`Hout`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).
-/
theorem exists_pos_forall_exists_mem_periodicSolutions_endChart_associativityPerturbation
    [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (hJout : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJper : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (endChart .inf (-(w + (R (φ n), 0))))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking along the output end read through the identity `w ↦ 0 + 1 w`, in its positive end
  -- chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-Hout(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart
      (H := fun _ ↦ Hout) (q := .inf) (Jq := fun t ↦ Jout (-t)) hHout hHouts
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJout α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJt (-t) x) hJper.comp_neg he he_inj hde
      (by
        simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout)
          Puncture.endSign_inf] using hnd)
  refine ⟨δ, hδ, fun τ u R E₀ hR hτC hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Hout(t) dt` on the output end, the structures are those of
  -- the end, and the output end avoids the punctures.
  have hk (k : ℕ) := outputEnd_associativityPerturbation (H := H) (G := G) (G' := G') hHout hL
    (τ k) (hJe (τ k) (hτC k))
  have h' := h (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) (fun _ ↦ one_ne_zero)
    (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2) hR hu hfl
    hE0 hE
  simpa only [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_apply,
    Puncture.endSign_inf, neg_one_smul,
    positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout) Puncture.endSign_inf] using h'

end TauCeti.SmoothTwoForm.IsNondegenerate
