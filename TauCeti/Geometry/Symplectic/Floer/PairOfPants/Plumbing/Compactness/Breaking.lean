/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer cylinders breaking off along the free ends of plumbed four-punctured spheres

Plumb the output end at $`\infty` of a pair of pants $`S'`, with Hamiltonians $`Ha`, into the input
end $`q \ne \infty` of a pair of pants $`S`, with Hamiltonians $`Hb(q) = Ha(\infty)`, along a neck
of length $`L`. The result is the four-punctured sphere
$`\Sigma_L = \mathbb{C} \setminus \{0, 1, \psi_L(1)\}`, for the plumbing map $`\psi_L`, defined as
{name}`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap` applied to $`q` and $`L`,
$`\psi_L(w) = c_q + f_L w`, with the plumbed perturbation {name}`TauCeti.Floer.plumbedPerturbation`.
As $`L \to \infty` these domains break into the two pairs of pants: this is the broken-product end
of the one-parameter families of four-punctured spheres behind the associativity of the
pair-of-pants product. A sequence $`u_k` of Floer solutions on $`\Sigma_{L_k}` of bounded energy
converges on both pieces off finitely many bubbling points
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness`), and Floer
cylinders of $`Hb(q)` break off along the neck
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Neck`). Energy
may also escape along the four free ends of $`\Sigma_{L_k}`, where Floer cylinders break off as
well. This file finds them.

* *The free ends of the receiving pair of pants.* These are the ends $`r \ne q` of $`S`. Beyond the
  height $`2` of such an end the plumbed perturbation is the cylindrical datum $`Hb(r)(t)\,dt`, for
  every $`L \ge 0` ({name}`TauCeti.Floer.plumbedPerturbation_eq_smul_endAngularForm_of_ne`), and the
  part $`s > 0` of the end lies in $`\Sigma_L`: it lies in $`\mathbb{C} \setminus \{0, 1\}`, on the
  side of the end $`q` where the neck has not begun. The end does not move with $`L`, so the
  breaking of the ends read through affine maps applies with the identity $`w \mapsto 0 + 1 w`, on
  the domains $`\Sigma_{L_k}`.
* *The inputs of the inserted pair of pants.* These are the ends $`p \ne \infty` of $`S'`, at the
  points $`\psi_L(0) = c_q` and $`\psi_L(1)` of $`\Sigma_L`. For $`L > 0` the plumbing map carries
  the part $`s > 0` of the end $`p` into the half $`s_q > L/2` of the end $`q`, where the plumbed
  perturbation is the pushforward along $`\psi_L` of the perturbation of $`S'`
  ({name}`TauCeti.Floer.plumbedPerturbation_def`). So read through $`\psi_L` it is $`Ha(p)(t)\,dt`
  beyond the height $`2` of the end $`p`, whatever the receiving Hamiltonians, and the plumbing map
  carries the part $`s > 0` of the end into $`\Sigma_L`
  ({name}`TauCeti.ThricePuncturedSphere.Puncture.realChart_plumbingMap_mem_plumbedSphere`). These
  ends move with $`L_k` and shrink with the plumbing factor $`f_{L_k}`, of size a constant times
  $`e^{-2\pi L_k}`, but read through the affine maps $`\psi_{L_k}` the data do not move, so the
  breaking along ends read through affine maps applies again.

In both cases the threshold $`\delta` of the breaking depends only on the end data, not on the neck
lengths. The results on the solutions are in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`, and are instances of the breaking along ends read
through affine maps
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart`
and
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart)}`exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart`
in that namespace), whose energy bound is the Floer energy of the solutions over $`\Sigma_{L_k}`.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_plumbedPerturbation)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_plumbedPerturbation`:
  along a free end $`r \ne q` of the receiving pair of pants, for neck lengths $`L_k \ge 0` and
  heights $`R_k \to \infty`, a subsequence of the translated readings
  $`u_k(\varphi'_r(z + (R_k, 0)))` converges in $`C^1`, off the translates $`Z + (0, n)` of a finite
  set $`Z` of the strip with $`\#Z \cdot \delta \le E_0`, to a $`C^1` Floer cylinder of the datum
  $`H'_r(t) dt` of the positive end, of energy at most $`E_0`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_plumbedPerturbation)}`exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_plumbedPerturbation`:
  when moreover the one-periodic orbits of $`H'_r` are nondegenerate, that cylinder runs from an
  orbit $`x_-` at $`s \to -\infty` to an orbit $`x_+` at $`s \to \infty`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_plumbingMap_plumbedPerturbation)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_plumbingMap_plumbedPerturbation`:
  along an input $`p \ne \infty` of the inserted pair of pants, for neck lengths $`L_k > 0`, the
  same for the translated readings $`u_k(\psi_{L_k}(\varphi'_p(z + (R_k, 0))))` and the datum
  $`Ha(p)(t)\,dt`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_realChart_plumbingMap_plumbedPerturbation)}`exists_pos_forall_exists_mem_periodicSolutions_realChart_plumbingMap_plumbedPerturbation`:
  when moreover the one-periodic orbits of $`Ha(p)` are nondegenerate, that cylinder runs between
  two of them.

In the namespace TauCeti.Floer:

* {forward (full := TauCeti.Floer.plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem)}`plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem`
  and
  {forward (full := TauCeti.Floer.plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem)}`plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem`:
  the data of the free ends of the receiving and of the inserted pair of pants, read through the
  identity and through the plumbing maps, as the results along ends read through affine maps take
  them.

These are the first levels of the broken limits along the free ends. That consecutive levels meet is
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, and that the
extreme levels meet the end orbits of the limits and of the solutions is
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Matching`; the
selection of the heights of all levels with no loss of energy and the bubbles at the points of $`Z`
are not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {q : Puncture}
  {Ha Hb : Puncture → ℝ → M → ℝ}

/-! ### The data along the free ends -/

/-- *A free end of the receiving pair of pants beyond {lean}`max T₀ 2`.* Let $`r \ne q` be an end of
the receiving pair of pants and $`L \ge 0`. Read through the identity $`w \mapsto 0 + 1 w`, the
plumbed perturbation is $`Hb(r)(t)\,dt` beyond the height {lean}`max T₀ 2` of the end {lean}`r`;
structures that are $`J_r(t)` beyond {lean}`T₀` in the positive end chart $`\varphi'_r` are still so
read through the identity; and the part $`s > \max T_0 2` of the end lies in the plumbed sphere
$`\Sigma_L`. These are the hypotheses on the data of the results along ends read through affine
maps, such as
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart)}`exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`. -/
theorem plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
    (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) {L : ℝ} (hL : 0 ≤ L)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {T₀ : ℝ} {Jr : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart r (s, t)) x = Jr t x) :
    (∀ w x, max T₀ 2 ≤ r.endSign * (r.endCoord w).re →
      (plumbedPerturbation Ha Hb q L (0 + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        Hb r (r.endCoord w).im x • r.endAngularForm w) ∧
      (∀ s t x, max T₀ 2 ≤ s →
        J (realChart (fun w ↦ 0 + 1 * w) (positiveEndChart r (s, t))) x = Jr t x) ∧
      ∀ ζ : ℝ × ℝ, max T₀ 2 < ζ.1 →
        realChart (fun w ↦ 0 + 1 * w) (positiveEndChart r ζ) ∈
          {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
            equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
  refine ⟨fun w x hw ↦ ?_, fun s t x hs ↦ ?_, fun ζ hζ ↦ ?_⟩
  · ext v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', zero_add, one_mul,
      one_mul, plumbedPerturbation_eq_smul_endAngularForm_of_ne hq hL hrq
        ((le_max_right T₀ 2).trans hw) x]
  · rw [TauCeti.Complex.realChart_zero_add_one_mul]
    exact hJe s t x ((le_max_left T₀ 2).trans hs)
  · rw [TauCeti.Complex.realChart_zero_add_one_mul]
    -- The point lies far out on the end `r`, hence in `ℂ ∖ {0, 1}` and off the end `q`.
    have hpos : 0 < r.endSign *
        (r.endCoord (equivRealProdCLM.symm (positiveEndChart r ζ))).re := by
      rw [endSign_mul_re_endCoord_positiveEndChart]
      linarith [le_max_right T₀ 2]
    refine ⟨r.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos hpos, fun h ↦ ?_⟩
    -- The point `ψ_L(1)` lies far out on the end `q`, at the height `L + Re ζ_∞(1) > 0`.
    have hnp := endSign_mul_re_endCoord_nonpos hrq hpos
    rw [h, endSign_eq_one hq, one_mul, re_endCoord_plumbingMap q L one_ne_zero] at hnp
    linarith [re_endCoord_inf_one_pos]

/-- *An input of the inserted pair of pants beyond {lean}`max T₀ 2`.* Let $`p \ne \infty` be an
input of the inserted pair of pants and $`L > 0`. Read through the plumbing map
$`\psi_L(w) = c_q + f_L w`, whose factor $`f_L` is nonzero
({name}`TauCeti.ThricePuncturedSphere.Puncture.plumbingFactor_ne_zero`), the plumbed perturbation is
$`Ha(p)(t)\,dt` beyond the height {lean}`max T₀ 2` of the end {lean}`p`; structures that are
$`J_p(t)` beyond {lean}`T₀` in the chart $`\psi_L \circ \varphi'_p` are still so; and the plumbing
map carries the part $`s > \max T_0 2` of the end into the plumbed sphere $`\Sigma_L`. These are the
hypotheses on the data of the results along ends read through the affine maps $`\psi_L`. -/
theorem plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
    (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    {L : ℝ} (hL : 0 < L)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jp : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart (q.plumbingMap L) (positiveEndChart p (s, t))) x =
      Jp t x) :
    (∀ w x, max T₀ 2 ≤ p.endSign * (p.endCoord w).re →
      (plumbedPerturbation Ha Hb q L (q.endCenter + q.plumbingFactor L * w) x).comp
          (ContinuousLinearMap.mul ℝ ℂ (q.plumbingFactor L)) =
        Ha p (p.endCoord w).im x • p.endAngularForm w) ∧
      (∀ s t x, max T₀ 2 ≤ s →
        J (realChart (fun w ↦ q.endCenter + q.plumbingFactor L * w)
          (positiveEndChart p (s, t))) x = Jp t x) ∧
      ∀ ζ : ℝ × ℝ, max T₀ 2 < ζ.1 →
        realChart (fun w ↦ q.endCenter + q.plumbingFactor L * w) (positiveEndChart p ζ) ∈
          {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
            equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
  -- Far out on the end `p ≠ ∞`, a point lies in `ℂ ∖ {0, 1}` and off the end at `∞`.
  have hfar {w : ℂ} (hw : 0 < p.endSign * (p.endCoord w).re) :
      (w ≠ 0 ∧ w ≠ 1) ∧ inf.endSign * (inf.endCoord w).re ≤ 0 :=
    ⟨p.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos hw, endSign_mul_re_endCoord_nonpos hp hw⟩
  refine ⟨fun w x hw ↦ ?_, fun s t x hs ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hw2 : 2 ≤ p.endSign * (p.endCoord w).re := (le_max_right T₀ 2).trans hw
    obtain ⟨hw01, hinf⟩ := hfar (w := w) (by linarith)
    rw [endSign_inf, neg_one_mul] at hinf
    -- The point `ψ_L(w)` lies in the half `s_q > L/2` of the end `q`, where the plumbed
    -- perturbation is the pushforward of the inserted one.
    have hre : L / 2 < (q.endCoord (q.endCenter + q.plumbingFactor L * w)).re := by
      rw [← plumbingMap_apply, re_endCoord_plumbingMap q L hw01.1]
      linarith
    ext v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', plumbedPerturbation_def,
      ite_eq_left hre, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      inv_mul_cancel_left₀ (q.plumbingFactor_ne_zero L), ← plumbingMap_apply,
      plumbingMap_sub_endCenter_div_plumbingFactor,
      pairOfPantsPerturbation_eq_smul_endAngularForm hw2]
  · rw [← plumbingMap_eq_endCenter_add_mul]
    exact hJe s t x ((le_max_left T₀ 2).trans hs)
  · rw [← plumbingMap_eq_endCenter_add_mul]
    have hpos : 0 < p.endSign *
        (p.endCoord (equivRealProdCLM.symm (positiveEndChart p ζ))).re := by
      rw [endSign_mul_re_endCoord_positiveEndChart]
      linarith [le_max_right T₀ 2]
    obtain ⟨hw01, hinf⟩ := hfar hpos
    exact realChart_plumbingMap_mem_plumbedSphere hq hL hw01 (hinf.trans (by linarith))

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Ha Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-! ### The free ends of the receiving pair of pants -/

/-- *The translated free ends of the receiving pair of pants converge in $`C^1` to a Floer cylinder
of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`. Plumb
the output end of a pair of pants with Hamiltonians {lean}`Ha` into the input end $`q \ne \infty` of
a pair of pants with Hamiltonians {lean}`Hb`, and let $`r \ne q` be one of the other ends of the
receiving pair of pants, with {lean}`Hb r` of period one and $`C^3`. Let $`J'_r(t)` be end
structures on the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the
charts of {lean}`M`, and $`e : M \to F` an injective $`C^1` map into a normed space, such as the
Whitney embedding. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be
smooth maps of the plumbed spheres $`\Sigma_{L_k} = \mathbb{C} \setminus \{0, 1, \psi_{L_k}(1)\}`,
$`L_k \ge 0`, read in real coordinates, which solve there the Floer equation of the plumbed
perturbation for structures $`J_k` equal to $`J'_r(t)` beyond the height $`T_0` in the positive end
chart $`\varphi'_r`, and whose Floer energy is at most $`E_0 \ge 0`. Let $`R_k \to \infty` be
heights. Then there are a subsequence $`\varphi`, a finite set $`Z` in the strip
$`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`
such that, along $`\varphi`, for the translated ends $`v_k(z) = u_k(\varphi'_r(z + (R_k, 0)))` and
writing {lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the datum
  $`H'_r(t) dt` of the positive end;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J'_r(t, v) (\partial_t v - X_{H'_r(t)}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Jr : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJr : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ L k) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
          (fun w ↦ u (φ n) (positiveEndChart r (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart r (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart r (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (positiveEndChart r (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jr y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb r w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb r w.2) v y ≤ E₀ := by
  -- Breaking along the end `r` read through the identity `w ↦ 0 + 1 w`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart
      (H := Hb) (q := r) hH hHs hJr hJrt hJrp he he_inj
  refine ⟨δ, hδ, fun T₀ L u J R E₀ hL hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Hb r (t) dt`, the structures are those of the end, and the
  -- end lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) (fun _ ↦ one_ne_zero)
    (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ isOpen_plumbedSphere q (L k))
    (fun k ↦ (hk k).2.2) hR hu hfl hE0 fun k ↦ (setLIntegral_le_lintegral _ _).trans (hE k)
  simpa only [TauCeti.Complex.realChart_zero_add_one_mul] using h'

/-- *The translated free ends of the receiving pair of pants converge to a Floer cylinder between
two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_plumbedPerturbation`, let
moreover {lean}`Hb r` be $`C^4`, the end structures $`J'_r(t)` be $`C^3` in the charts of {lean}`M`,
{lean}`e` have injective differential into a finite-dimensional space, and let every one-periodic
orbit of the Hamiltonian $`H'_r` of the positive end be nondegenerate. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be smooth solutions on the plumbed spheres
$`\Sigma_{L_k}`, $`L_k \ge 0`, of the Floer equation of the plumbed perturbation for structures
$`J_k` equal to $`J'_r(t)` beyond $`T_0` in the positive end chart $`\varphi'_r`, with energy at
most $`E_0 \ge 0`, and let $`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`, a
finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map
$`v` of period one in $`t`, $`C^1` off the translates $`Z + (0, n)` of $`Z` and solving there the
Floer equation of $`H'_r(t) dt` and $`J'_r(t)`, whose energy density is integrable over the strip
with integral at most $`E_0`, such that the translated ends
$`u_{\varphi n}(\varphi'_r(z + (R_{\varphi n}, 0)))` converge to $`v` off the translates of $`Z`,
locally uniformly after applying {lean}`e`, and the loops of $`v` converge uniformly after applying
{lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit $`x_-` of $`H'_r` as $`s \to -\infty`
and to a one-periodic orbit $`x_+` of $`H'_r` as $`s \to \infty`. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_plumbedPerturbation
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    {Jr : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJr : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t))
          0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ L k) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart r (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jr y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb r w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb r w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking along the end `r` read through the identity `w ↦ 0 + 1 w`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart
      (H := Hb) (q := r) hH hHs hJr hJrt hJrp he he_inj hde hnd
  refine ⟨δ, hδ, fun T₀ L u J R E₀ hL hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Hb r (t) dt`, the structures are those of the end, and the
  -- end lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) (fun _ ↦ one_ne_zero)
    (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ isOpen_plumbedSphere q (L k))
    (fun k ↦ (hk k).2.2) hR hu hfl hE0 fun k ↦ (setLIntegral_le_lintegral _ _).trans (hE k)
  simpa only [TauCeti.Complex.realChart_zero_add_one_mul] using h'

/-! ### The inputs of the inserted pair of pants -/

/-- *The translated inputs of the inserted pair of pants converge in $`C^1` to a Floer cylinder of
finite energy.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`. Plumb the
output end of a pair of pants with Hamiltonians {lean}`Ha` into the input end $`q \ne \infty` of a
pair of pants with Hamiltonians {lean}`Hb`, and let $`p \ne \infty` be an input of the inserted pair
of pants, with {lean}`Ha p` of period one and $`C^3`. Let $`J_p(t)` be end structures on the tangent
spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`, and
$`e : M \to F` an injective $`C^1` map into a normed space, such as the Whitney embedding. There is
a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth maps of the plumbed
spheres $`\Sigma_{L_k} = \mathbb{C} \setminus \{0, 1, \psi_{L_k}(1)\}`, $`L_k > 0`, read in real
coordinates, which solve there the Floer equation of the plumbed perturbation for structures $`J_k`
equal to $`J_p(t)` beyond the height $`T_0` in the chart $`\psi_{L_k} \circ \varphi'_p`, and whose
Floer energy is at most $`E_0 \ge 0`. Let $`R_k \to \infty` be heights. Then there are a subsequence
$`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t` such that, along $`\varphi`, for
the translated inputs $`v_k(z) = u_k(\psi_{L_k}(\varphi'_p(z + (R_k, 0))))` and writing {lean}`G`
for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the datum
  $`Ha(p)(t)\,dt`;
* $`v` is $`C^1` on {lean}`G`, and the translated inputs converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J_p(t, v) (\partial_t v - X_{Ha(p)(t)}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_plumbingMap_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha p)))
    {Jp : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJp : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 < L k) →
      (∀ k s t x, T₀ ≤ s →
        J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (fun w ↦ u (φ n)
            (realChart (q.plumbingMap (L (φ n))) (positiveEndChart p (w + (R (φ n), 0))))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n)
            (realChart (q.plumbingMap (L (φ n))) (positiveEndChart p (w + (R (φ n), 0))))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n)
            (realChart (q.plumbingMap (L (φ n))) (positiveEndChart p (z + (R (φ n), 0)))))
            atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u (φ n)
            (realChart (q.plumbingMap (L (φ n))) (positiveEndChart p (w + (R (φ n), 0))))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jp y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) v y ≤
          E₀ := by
  -- Breaking along the input `p` read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_add_mul_positiveEndChart
      (H := Ha) (q := p) hH hHs hJp hJpt hJpp he he_inj
  refine ⟨δ, hδ, fun T₀ L u J R E₀ hL hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Ha p (t) dt` read through the plumbing maps, the structures
  -- are those of the end, and the plumbing maps carry the end into the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hR hu hfl hE0
    fun k ↦ (setLIntegral_le_lintegral _ _).trans (hE k)
  simpa only [← plumbingMap_eq_endCenter_add_mul,
      positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using h'

/-- *The translated inputs of the inserted pair of pants converge to a Floer cylinder between two
orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_realChart_plumbingMap_plumbedPerturbation`,
let moreover {lean}`Ha p` be $`C^4`, the end structures $`J_p(t)` be $`C^3` in the charts of
{lean}`M`, {lean}`e` have injective differential into a finite-dimensional space, and let every
one-periodic orbit of {lean}`Ha p` be nondegenerate. There is a threshold $`\delta > 0` with the
following property. Let $`u_k` be smooth solutions on the plumbed spheres $`\Sigma_{L_k}`,
$`L_k > 0`, of the Floer equation of the plumbed perturbation for structures $`J_k` equal to
$`J_p(t)` beyond $`T_0` in the chart $`\psi_{L_k} \circ \varphi'_p`, with energy at most
$`E_0 \ge 0`, and let $`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`, a
finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, and a map
$`v` of period one in $`t`, $`C^1` off the translates $`Z + (0, n)` of $`Z` and solving there the
Floer equation of $`Ha(p)(t)\,dt` and $`J_p(t)`, whose energy density is integrable over the strip
with integral at most $`E_0`, such that the translated inputs
$`u_{\varphi n}(\psi_{L_{\varphi n}}(\varphi'_p(z + (R_{\varphi n}, 0))))` converge to $`v` off the
translates of $`Z`, locally uniformly after applying {lean}`e`, and the loops of $`v` converge
uniformly after applying {lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit $`x_-` of
{lean}`Ha p` as $`s \to -\infty` and to a one-periodic orbit $`x_+` of {lean}`Ha p` as
$`s \to \infty`. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_realChart_plumbingMap_plumbedPerturbation
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Ha p)))
    {Jp : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJp : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 < L k) →
      (∀ k s t x, T₀ ≤ s →
        J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n)
            (realChart (q.plumbingMap (L (φ n))) (positiveEndChart p (w + (R (φ n), 0))))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jp y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) v y ≤
          E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking along the input `p` read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`.
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_realChart_add_mul_positiveEndChart
      (H := Ha) (q := p) hH hHs hJp hJpt hJpp he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hnd)
  refine ⟨δ, hδ, fun T₀ L u J R E₀ hL hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Ha p (t) dt` read through the plumbing maps, the structures
  -- are those of the end, and the plumbing maps carry the end into the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hR hu hfl hE0
    fun k ↦ (setLIntegral_le_lintegral _ _).trans (hE k)
  simpa only [← plumbingMap_eq_endCenter_add_mul,
      positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using h'

end TauCeti.SmoothTwoForm.IsNondegenerate
