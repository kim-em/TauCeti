/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Sobolev.Local.Coordinates
import TauCeti.Analysis.Sobolev.Local.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Morrey's embedding for local Sobolev maps on planar domains

Let $`\Omega \subseteq \mathbb{C}` be open, let $`F` be a finite-dimensional real normed space and
let $`2 < p \le \infty`. This file proves that a map $`u \in W^{1,p}_{\mathrm{loc}}(\Omega, F)`, in
the sense of {name}`TauCeti.MemWkpLoc` with exponent p, domain Ω and order 1, has a representative
that is continuous on $`\Omega` and Hölder continuous with exponent $`\alpha = 1 - 2 / p` on compact
subsets of $`\Omega`, with the local Morrey inequality

$`\|u^*(x) - u^*(y)\| \le C \|Du\|_{L^p(B(x, 2|x - y|))} |x - y|^\alpha` whenever
$`\operatorname{closedBall}(x, 2|x - y|) \subseteq \Omega`.

The representative is the precise representative $`u^*` of $`u`, the limit of its averages over
shrinking balls; it agrees with $`u` almost everywhere on $`\Omega`. The constant $`C` depends only
on $`p` and $`F`. At the endpoint $`p = \infty` the exponent is $`1` and $`u^*` is Lipschitz on
compact subsets. Applied to the weak derivative, this shows that a continuous map in
$`W^{2,p}_{\mathrm{loc}}` is $`C^1`.

A real function in {name (full := TauCeti.MemWkpLoc)}`MemWkpLoc` with exponent p, domain Ω and order
1 is represented by an element of $`W^{1,p}(W)` on every open $`W` with compact closure in $`\Omega`
({name}`TauCeti.MemW1pLoc.exists_w1p`, applied through {name}`TauCeti.memWkpLoc_one_iff_memW1pLoc`).
The scalar Morrey inequality is the interior Morrey inequality
{name}`TauCeti.W1p.exists_dist_preciseRepresentative_le` applied on such a $`W`; the vector-valued
statement follows coordinatewise in a basis of $`F`.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.continuousOn_preciseRepresentative`: the precise representative is
  continuous on $`\Omega`.
* {forward}`TauCeti.MemWkpLoc.exists_dist_preciseRepresentative_le`: the local Morrey inequality.
* {forward}`TauCeti.MemWkpLoc.exists_norm_preciseRepresentative_le`: the local Morrey sup bound
  $`\|u^*(x)\| \le r^{-2/p} \|u\|_{L^p(B(x, r))} + C \|Du\|_{L^p(B(x, 2 r))} r^\alpha`, obtained by
  averaging the local Morrey inequality over $`B(x, r)`.
* {forward}`TauCeti.MemWkpLoc.eqOn_preciseRepresentative_sub`: precise representatives of members of
  {name (full := TauCeti.MemWkpLoc)}`MemWkpLoc` with exponent p, domain Ω and order 1 subtract on
  $`\Omega`.
* {forward}`TauCeti.MemWkpLoc.exists_holderOnWith_preciseRepresentative_of_isCompact`: Hölder
  continuity with exponent $`1 - 2 / p` on compact subsets of $`\Omega`.
* {forward}`TauCeti.MemWkpLoc.exists_lipschitzOnWith_preciseRepresentative_of_isCompact`: the
  endpoint $`p = \infty`.
* {forward}`TauCeti.not_memWkpLoc_two_top_of_not_isBoundedUnder`: a $`C^1` map whose classical
  second derivative is unbounded near a point of $`\Omega` is not in $`W^{2,\infty}_{\mathrm{loc}}`.
* {forward}`TauCeti.MemWkpLoc.contDiffOn_one_of_continuousOn`: a continuous member of
  $`W^{2,p}_{\mathrm{loc}}` is $`C^1` on $`\Omega`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1 (Morrey's embedding for local Sobolev spaces).
* L. C. Evans, _Partial Differential Equations_, §5.6.2, Theorem 4.
-/

public section

noncomputable section

open Filter Metric Set MeasureTheory Module TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

section Planar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens ℂ}
  {u : ℂ → F}

/-- The dimension of $`\mathbb{C}` over $`\mathbb{R}`, as an extended real exponent, is $`2`. -/
private theorem finrank_real_complex_lt (hp : 2 < p) : (finrank ℝ ℂ : ℝ≥0∞) < p := by
  rwa [Complex.finrank_real_complex, Nat.cast_ofNat]

/-- The real-valued case of {forward}`TauCeti.MemWkpLoc.continuousOn_preciseRepresentative`. -/
private theorem continuousOn_preciseRepresentative_real (hp : 2 < p) {u : ℂ → ℝ}
    (hu : MemWkpLoc p Ω 1 u) : ContinuousOn (preciseRepresentative volume u) Ω := by
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  obtain ⟨D, hD, -⟩ := hu.exists_weakFDeriv_of_isOpen
  intro x hx
  obtain ⟨W, hxW, hWΩ, hWc⟩ := Opens.exists_mem_and_isCompact_closure hx
  obtain ⟨v, hv, -⟩ := (memWkpLoc_one_iff_memW1pLoc.1 hu).exists_w1p hD hWc hWΩ
  have heq : EqOn (preciseRepresentative volume u) (preciseRepresentative volume (W1p.value v))
      W := fun z hz => (preciseRepresentative_congr_ae_nhds (W.isOpen.mem_nhds hz) hv).symm
  exact (((W1p.continuousOn_preciseRepresentative (finrank_real_complex_lt hp) v).congr
    heq).continuousAt (W.isOpen.mem_nhds hxW)).continuousWithinAt

/-- The real-valued case of {forward}`TauCeti.MemWkpLoc.exists_dist_preciseRepresentative_le`. -/
private theorem exists_dist_preciseRepresentative_le_real (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens ℂ} {u : ℂ → ℝ} {D : ℂ → ℂ →L[ℝ] ℝ}, MemWkpLoc p Ω 1 u →
      HasWeakFDerivOn volume Ω u D → ∀ {x y : ℂ}, closedBall x (2 * dist x y) ⊆ Ω →
        dist (preciseRepresentative volume u x) (preciseRepresentative volume u y) ≤
          C * (eLpNorm D p (volume.restrict (ball x (2 * dist x y)))).toReal *
            dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  obtain ⟨C, hC, hdist⟩ :=
    W1p.exists_dist_preciseRepresentative_le (mu := (volume : Measure ℂ))
      (finrank_real_complex_lt hp)
  refine ⟨C, hC, fun {Ω u D} hu hD x y hxy => ?_⟩
  obtain ⟨W, hBW, hWΩ, hWc⟩ :=
    Opens.exists_between_and_isCompact_closure (isCompact_closedBall _ _) hxy
  obtain ⟨v, hv, hgrad⟩ := (memWkpLoc_one_iff_memW1pLoc.1 hu).exists_w1p hD hWc hWΩ
  have hW : ∀ z ∈ closedBall x (2 * dist x y),
      preciseRepresentative volume (W1p.value v) z = preciseRepresentative volume u z :=
    fun z hz => preciseRepresentative_congr_ae_nhds (W.isOpen.mem_nhds (hBW hz)) hv
  have hy : y ∈ closedBall x (2 * dist x y) := by
    rw [mem_closedBall, dist_comm]
    linarith [dist_nonneg (x := x) (y := y)]
  have hnorm : eLpNorm (W1p.gradient v : ℂ → ℂ) p (volume.restrict (ball x (2 * dist x y))) =
      eLpNorm D p (volume.restrict (ball x (2 * dist x y))) := by
    have hBW' : volume.restrict (ball x (2 * dist x y)) ≤ volume.restrict (W : Set ℂ) :=
      Measure.restrict_mono (ball_subset_closedBall.trans hBW) le_rfl
    refine eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable _).mono_measure hBW')
      ((memLpLoc_iff.1 (hu.memLpLoc_of_hasWeakFDerivOn hD) _ hxy
        (isCompact_closedBall _ _)).mono_measure
          (Measure.restrict_mono ball_subset_closedBall le_rfl)).aestronglyMeasurable ?_
    filter_upwards [ae_mono (Measure.restrict_mono (ball_subset_closedBall.trans hBW) le_rfl)
      hgrad] with z hz
    rw [hz, LinearIsometryEquiv.norm_map]
  have h := hdist v hBW
  rwa [hW x (mem_closedBall_self (by positivity)), hW y hy, hnorm, Complex.finrank_real_complex,
    Nat.cast_ofNat] at h

variable [FiniteDimensional ℝ F]

/-- In the basis {lean}`Module.finBasis ℝ F`, the precise representative of $`u` satisfying
{lean}`(MemWkpLoc p Ω 1 : (ℂ → F) → Prop)` is, on {lean}`Ω`, the sum of the precise representatives
of the coordinates of {lean}`u` times the basis vectors. In particular it is continuous on
{lean}`Ω`. -/
private theorem eqOn_preciseRepresentative_coord (hp : 2 < p) (hu : MemWkpLoc p Ω 1 u) :
    EqOn (preciseRepresentative volume u)
      (fun z => ∑ i, preciseRepresentative volume
        (fun w => ((Module.finBasis ℝ F).coord i).toContinuousLinearMap (u w)) z •
          Module.finBasis ℝ F i) Ω ∧
    ContinuousOn (fun z => ∑ i, preciseRepresentative volume
        (fun w => ((Module.finBasis ℝ F).coord i).toContinuousLinearMap (u w)) z •
          Module.finBasis ℝ F i) Ω := by
  set b := Module.finBasis ℝ F
  have hp1 : 1 ≤ p := one_le_two.trans hp.le
  have hℓ : ∀ i w, (b.coord i).toContinuousLinearMap w = b.repr w i := fun i w => by
    rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  have hc : ∀ i, ContinuousOn (preciseRepresentative volume fun w => b.repr (u w) i) Ω :=
    fun i => by
      simpa only [hℓ] using continuousOn_preciseRepresentative_real hp
        (hu.clm_comp (b.coord i).toContinuousLinearMap)
  simp only [hℓ]
  exact ⟨b.eqOn_preciseRepresentative_sum_repr hp1 hu.memLpLoc hc,
    continuousOn_finsetSum _ fun i _ => (hc i).smul continuousOn_const⟩

/-- *Continuity of $`W^{1,p}_{\mathrm{loc}}` maps for $`p > 2`.* The precise representative of $`u`
satisfying {lean}`(MemWkpLoc p Ω 1 : (ℂ → F) → Prop)`, which agrees with {lean}`u` almost everywhere
on {lean}`Ω` ({name}`TauCeti.MemLpLoc.ae_eq_preciseRepresentative`), is continuous on {lean}`Ω`. -/
theorem MemWkpLoc.continuousOn_preciseRepresentative (hp : 2 < p) (hu : MemWkpLoc p Ω 1 u) :
    ContinuousOn (preciseRepresentative volume u) Ω :=
  let h := eqOn_preciseRepresentative_coord hp hu
  h.2.congr h.1

/-- For $`p > 2`, on {lean}`Ω` the precise representative of a difference of members of
{name (full := TauCeti.MemWkpLoc)}`MemWkpLoc` with exponent p, domain Ω and order 1 is the
difference of their precise representatives, both being continuous there. -/
theorem MemWkpLoc.eqOn_preciseRepresentative_sub (hp : 2 < p) {f g : ℂ → F}
    (hf : MemWkpLoc p Ω 1 f) (hg : MemWkpLoc p Ω 1 g) :
    EqOn (preciseRepresentative volume (f - g))
      (preciseRepresentative volume f - preciseRepresentative volume g) Ω := by
  have hp1 : 1 ≤ p := one_le_two.trans hp.le
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    ((hf.sub hg).memLpLoc.locallyIntegrableOn hp1 Ω.isOpen.isLocallyClosed) ?_
    ((hf.continuousOn_preciseRepresentative hp).sub (hg.continuousOn_preciseRepresentative hp))
  filter_upwards [hf.memLpLoc.ae_eq_preciseRepresentative hp1,
    hg.memLpLoc.ae_eq_preciseRepresentative hp1] with z hfz hgz
  simp only [Pi.sub_apply, hfz, hgz]

/-- *The local Morrey inequality for $`W^{1,p}_{\mathrm{loc}}` maps.* Let $`2 < p \le \infty` and
$`\alpha = 1 - 2 / p`. There is a constant $`C > 0`, depending only on {lean}`p` and {lean}`F`, such
that the following holds. Let $`u \in W^{1,p}_{\mathrm{loc}}(\Omega, F)` with weak derivative $`D`
on $`\Omega`, and let $`x, y` be points with
$`\operatorname{closedBall}(x, 2 |x - y|) \subseteq \Omega`. Then the precise representative $`u^*`
of $`u` satisfies

$`\|u^*(x) - u^*(y)\| \le C \|D\|_{L^p(B(x, 2 |x - y|))} |x - y|^\alpha`. -/
theorem MemWkpLoc.exists_dist_preciseRepresentative_le (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens ℂ} {u : ℂ → F} {D : ℂ → ℂ →L[ℝ] F}, MemWkpLoc p Ω 1 u →
      HasWeakFDerivOn volume Ω u D → ∀ {x y : ℂ}, closedBall x (2 * dist x y) ⊆ Ω →
        dist (preciseRepresentative volume u x) (preciseRepresentative volume u y) ≤
          C * (eLpNorm D p (volume.restrict (ball x (2 * dist x y)))).toReal *
            dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_dist_preciseRepresentative_le_real hp
  set b := Module.finBasis ℝ F
  set ℓ : Fin (finrank ℝ F) → F →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  refine ⟨C₀ * (1 + ∑ i, ‖ℓ i‖ * ‖b i‖), by positivity, fun {Ω u D} hu hD x y hxy => ?_⟩
  set B := ball x (2 * dist x y)
  set N := (eLpNorm D p (volume.restrict B)).toReal
  set a : ℝ := dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ)
  have hBK : volume.restrict B ≤ volume.restrict (closedBall x (2 * dist x y)) :=
    Measure.restrict_mono ball_subset_closedBall le_rfl
  have hDfin : eLpNorm D p (volume.restrict B) ≠ ∞ :=
    ((memLpLoc_iff.1 (hu.memLpLoc_of_hasWeakFDerivOn hD) _ hxy
      (isCompact_closedBall _ _)).mono_measure hBK).eLpNorm_ne_top
  have hcoord : ∀ i, dist (preciseRepresentative volume (fun w => ℓ i (u w)) x)
      (preciseRepresentative volume (fun w => ℓ i (u w)) y) ≤ C₀ * (‖ℓ i‖ * N) * a := by
    intro i
    refine (h₀ (hu.clm_comp (ℓ i)) (hD.clm_comp (ℓ i)) hxy).trans ?_
    gcongr
    have hmeas : AEStronglyMeasurable (fun z => (ℓ i).comp (D z)) (volume.restrict B) :=
      ((memLpLoc_iff.1 ((hu.clm_comp (ℓ i)).memLpLoc_of_hasWeakFDerivOn (hD.clm_comp (ℓ i))) _ hxy
        (isCompact_closedBall _ _)).mono_measure hBK).aestronglyMeasurable
    have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas
      (ae_of_all _ fun z => (ℓ i).opNorm_comp_le (D z)) p
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDfin) hle).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hx : x ∈ (Ω : Set ℂ) := hxy (mem_closedBall_self (by positivity))
  have hy : y ∈ (Ω : Set ℂ) := hxy (by
    rw [mem_closedBall, dist_comm]
    linarith [dist_nonneg (x := x) (y := y)])
  have heq := (eqOn_preciseRepresentative_coord hp hu).1
  rw [heq hx, heq hy, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ i, (preciseRepresentative volume (fun w => ℓ i (u w)) x • b i -
          preciseRepresentative volume (fun w => ℓ i (u w)) y • b i)‖
      ≤ ∑ i, ‖preciseRepresentative volume (fun w => ℓ i (u w)) x • b i -
          preciseRepresentative volume (fun w => ℓ i (u w)) y • b i‖ := norm_sum_le _ _
    _ = ∑ i, dist (preciseRepresentative volume (fun w => ℓ i (u w)) x)
          (preciseRepresentative volume (fun w => ℓ i (u w)) y) * ‖b i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, Real.dist_eq]
    _ ≤ ∑ i, C₀ * (‖ℓ i‖ * N) * a * ‖b i‖ := by
        gcongr with i
        exact hcoord i
    _ = C₀ * (∑ i, ‖ℓ i‖ * ‖b i‖) * N * a := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ C₀ * (1 + ∑ i, ‖ℓ i‖ * ‖b i‖) * N * a := by
        gcongr
        linarith

/-- *The local Morrey sup bound.* Let $`2 < p \le \infty` and $`\alpha = 1 - 2 / p`. There is a
constant $`C > 0`, depending only on {lean}`p` and {lean}`F`, such that the following holds. Let
$`u \in W^{1,p}_{\mathrm{loc}}(\Omega, F)` with weak derivative $`D` on $`\Omega`, let $`r > 0` and
let $`x` be a point with $`\operatorname{closedBall}(x, 2 r) \subseteq \Omega`. Then the precise
representative $`u^*` of $`u` satisfies

$`\|u^*(x)\| \le r^{-2/p} \|u\|_{L^p(B(x, r))} + C \|D\|_{L^p(B(x, 2 r))} r^\alpha`.

The proof averages the local Morrey inequality
{name}`TauCeti.MemWkpLoc.exists_dist_preciseRepresentative_le` over $`B(x, r)`, through
{name}`Complex.le_rpow_neg_mul_toReal_eLpNorm_restrict_ball_of_ae_le`. -/
theorem MemWkpLoc.exists_norm_preciseRepresentative_le (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens ℂ} {u : ℂ → F} {D : ℂ → ℂ →L[ℝ] F}, MemWkpLoc p Ω 1 u →
      HasWeakFDerivOn volume Ω u D → ∀ {x : ℂ} {r : ℝ}, 0 < r → closedBall x (2 * r) ⊆ Ω →
        ‖preciseRepresentative volume u x‖ ≤
          r ^ (-(2 / p.toReal)) * (eLpNorm u p (volume.restrict (ball x r))).toReal +
            C * (eLpNorm D p (volume.restrict (ball x (2 * r)))).toReal *
              r ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
  obtain ⟨C, hC, hdist⟩ := MemWkpLoc.exists_dist_preciseRepresentative_le (F := F) hp
  refine ⟨C, hC, fun {Ω u D} hu hD x r hr hxr => ?_⟩
  have hp1 : 1 ≤ p := one_le_two.trans hp.le
  set α : ℝ := (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ)
  set B := ball x r
  set N := (eLpNorm D p (volume.restrict (ball x (2 * r)))).toReal
  set c := preciseRepresentative volume u x
  have hBK : B ⊆ closedBall x (2 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hDfin : eLpNorm D p (volume.restrict (ball x (2 * r))) ≠ ∞ :=
    ((memLpLoc_iff.1 (hu.memLpLoc_of_hasWeakFDerivOn hD) _ hxr
      (isCompact_closedBall _ _)).mono_measure
        (Measure.restrict_mono ball_subset_closedBall le_rfl)).eLpNorm_ne_top
  -- Pointwise: `‖u*(x)‖ - C N r ^ α ≤ ‖u*(y)‖` for `y ∈ B`.
  have hpt : ∀ y ∈ B, ‖c‖ - C * N * r ^ α ≤ ‖preciseRepresentative volume u y‖ := by
    intro y hy
    have hxy : dist x y ≤ r := (dist_comm x y ▸ mem_ball.1 hy).le
    have hN : (eLpNorm D p (volume.restrict (ball x (2 * dist x y)))).toReal ≤ N :=
      ENNReal.toReal_mono hDfin (eLpNorm_mono_measure _
        (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl))
    have h : dist c (preciseRepresentative volume u y) ≤ C * N * r ^ α :=
      (hdist hu hD ((closedBall_subset_closedBall (by linarith)).trans hxr)).trans (by gcongr)
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' c (preciseRepresentative volume u y)]
  have hae : ∀ᵐ y ∂volume.restrict B, ‖c‖ - C * N * r ^ α ≤ ‖u y‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hBK.trans hxr)
      (hu.memLpLoc.ae_eq_preciseRepresentative hp1), self_mem_ae_restrict measurableSet_ball]
      with y hy hyB
    rw [hy]
    exact hpt y hyB
  -- Average the pointwise bound over `B`.
  have := Complex.le_rpow_neg_mul_toReal_eLpNorm_restrict_ball_of_ae_le
    (zero_lt_one.trans_le hp1).ne' hr
    ((memLpLoc_iff.1 hu.memLpLoc _ hxr (isCompact_closedBall _ _)).mono_measure
      (Measure.restrict_mono hBK le_rfl)).eLpNorm_ne_top hae
  linarith

/-- *Morrey's embedding for $`W^{1,p}_{\mathrm{loc}}` maps on compact sets.* If $`2 < p \le \infty`,
the precise representative of $`u` satisfying {lean}`(MemWkpLoc p Ω 1 : (ℂ → F) → Prop)` is Hölder
continuous with exponent $`1 - 2 / p` on every compact subset of {lean}`Ω`. -/
theorem MemWkpLoc.exists_holderOnWith_preciseRepresentative_of_isCompact (hp : 2 < p)
    (hu : MemWkpLoc p Ω 1 u) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - 2 / p).toNNReal
      (preciseRepresentative volume u) K := by
  set f := preciseRepresentative volume u
  obtain ⟨C, hC, hdist⟩ := MemWkpLoc.exists_dist_preciseRepresentative_le (F := F) hp
  obtain ⟨D, hD, -⟩ := hu.exists_weakFDeriv_of_isOpen
  obtain ⟨R, hR, hRK⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hu.continuousOn_preciseRepresentative hp).mono hKΩ)
  have hRc : IsCompact (cthickening R K) := hK.cthickening
  have hDfin : eLpNorm D p (volume.restrict (cthickening R K)) ≠ ∞ :=
    (memLpLoc_iff.1 (hu.memLpLoc_of_hasWeakFDerivOn hD) _ hRK hRc).eLpNorm_ne_top
  set N := (eLpNorm D p (volume.restrict (cthickening R K))).toReal
  refine ⟨_, HolderOnWith.of_dist_lt_of_dist_le (K := (C * N).toNNReal) (D := (2 * M).toNNReal)
    (Real.toNNReal_pos.2 (half_pos hR)) (fun x hx y _ hd => ?_) fun x hx y hy => ?_⟩
  · -- Nearby points: the local Morrey inequality on `closedBall x (2 |x - y|) ⊆ Ω`.
    rw [Real.coe_toNNReal _ (half_pos hR).le] at hd
    rw [Real.coe_toNNReal _ (mul_nonneg hC.le ENNReal.toReal_nonneg)]
    have hsub : closedBall x (2 * dist x y) ⊆ cthickening R K :=
      (closedBall_subset_cthickening hx _).trans (cthickening_mono (by linarith) K)
    refine (hdist hu hD (hsub.trans hRK)).trans ?_
    gcongr
    exact ball_subset_closedBall.trans hsub
  · -- Distant points: `‖f x - f y‖ ≤ 2M`.
    calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * M := by linarith [hM x hx, hM y hy]
      _ ≤ (2 * M).toNNReal := Real.le_coe_toNNReal _

/-- *$`W^{1,\infty}_{\mathrm{loc}}` maps are locally Lipschitz.* At the endpoint $`p = \infty` the
Morrey exponent $`1 - 2 / p` is $`1`: the precise representative of {lean}`u` with
{lean}`MemWkpLoc ∞ Ω 1 u` is Lipschitz on every compact subset of {lean}`Ω`. -/
theorem MemWkpLoc.exists_lipschitzOnWith_preciseRepresentative_of_isCompact
    (hu : MemWkpLoc ∞ Ω 1 u) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, LipschitzOnWith C (preciseRepresentative volume u) K := by
  obtain ⟨C, hC⟩ :=
    hu.exists_holderOnWith_preciseRepresentative_of_isCompact ENNReal.ofNat_lt_top hK hKΩ
  simp only [ENNReal.div_top, tsub_zero, ENNReal.toNNReal_one] at hC
  exact ⟨C, holderOnWith_one.1 hC⟩

/-- *Unbounded second derivatives rule out $`W^{2,\infty}_{\mathrm{loc}}`.* A map that is $`C^1` on
an open set {lean}`Ω` and whose classical second derivative is unbounded near a point
$`z_0 \in \Omega` is not in $`W^{2,\infty}_{\mathrm{loc}}` on {lean}`Ω`: its derivative would be in
$`W^{1,\infty}_{\mathrm{loc}}`, hence Lipschitz near {lean}`z₀`. -/
theorem not_memWkpLoc_two_top_of_not_isBoundedUnder {z₀ : ℂ} (hu : ContDiffOn ℝ 1 u Ω)
    (hz₀ : z₀ ∈ Ω)
    (hunb : ¬ IsBoundedUnder (· ≤ ·) (𝓝[≠] z₀) fun z ↦ ‖fderiv ℝ (fderiv ℝ u) z‖) :
    ¬ MemWkpLoc ∞ Ω 2 u := by
  intro h
  have hloc : LocallyIntegrableOn (fderiv ℝ u) Ω volume :=
    (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
      Ω.isOpen.measurableSet
  obtain ⟨D, hD, hDk⟩ := h.exists_weakFDeriv_of_isOpen
  have hdu : MemWkpLoc ∞ Ω 1 (fderiv ℝ u) := hDk.congr_ae (hD.ae_eq_fderiv hloc
    fun z hz ↦ (hu.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hz))
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen z₀ hz₀
  have hK : closedBall z₀ (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
  obtain ⟨C, hC⟩ := hdu.exists_lipschitzOnWith_preciseRepresentative_of_isCompact
    (isCompact_closedBall z₀ (r / 2)) hK
  have heq : EqOn (preciseRepresentative volume (fderiv ℝ u)) (fderiv ℝ u) (ball z₀ (r / 2)) :=
    eqOn_preciseRepresentative_of_continuousOn isOpen_ball
      (hloc.mono_set (ball_subset_closedBall.trans hK)) EventuallyEq.rfl
      ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).mono
        (ball_subset_closedBall.trans hK))
  have hlip : LipschitzOnWith C (fderiv ℝ u) (ball z₀ (r / 2)) := fun x hx y hy ↦ by
    rw [← heq hx, ← heq hy]
    exact hC (ball_subset_closedBall hx) (ball_subset_closedBall hy)
  refine hunb (isBoundedUnder_of_eventually_le (a := (C : ℝ)) ?_)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z₀ (half_pos hr))] with z hz
  exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz) hlip

/-- *Continuous $`W^{2,p}_{\mathrm{loc}}` maps are $`C^1` for $`p > 2`.* The weak derivative of
{lean}`u` with {lean}`MemWkpLoc p Ω 2 u` is in $`W^{1,p}_{\mathrm{loc}}`, so it agrees almost
everywhere with its continuous precise representative, which is then a continuous weak derivative of
{lean}`u`. If {lean}`u` itself is continuous on {lean}`Ω`, it is therefore $`C^1` there. -/
theorem MemWkpLoc.contDiffOn_one_of_continuousOn (hp : 2 < p) (hv : MemWkpLoc p Ω 2 u)
    (hc : ContinuousOn u Ω) : ContDiffOn ℝ 1 u Ω := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨D, hD, hD1⟩ := hv.exists_weakFDeriv_of_isOpen
  have hD' := hD.congr_ae_deriv (hD1.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp.le))
  simpa using hD'.contDiffOn_succ hc (n := 0)
    (contDiffOn_zero.2 (hD1.continuousOn_preciseRepresentative hp))

end Planar

end TauCeti
