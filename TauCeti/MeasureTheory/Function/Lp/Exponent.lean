/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Lowering the exponent of $`L^p` functions on a finite measure space

On a finite measure space $`\nu`, $`L^q(\nu) \subseteq L^p(\nu)` for $`p \le q` (Mathlib's
{name}`MeasureTheory.Lp.antitone`), with $`\|f\|_p \le \nu(\operatorname{univ})^{1/p - 1/q} \|f\|_q`
({name}`MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`). This file bundles the inclusion as
a continuous linear map, which does not change the underlying almost everywhere equivalence class,
and lowers the exponent of uniform $`L^p` bounds on families of functions.

## Main definitions

* {forward}`MeasureTheory.Lp.ofExponentLEL`: the continuous $`\mathbb{k}`-linear inclusion
  $`L^q(\nu) \to L^p(\nu)` for $`p \le q`, for any bounded scalar action of a normed ring
  $`\mathbb{k}`.

## Main results

* {forward}`MeasureTheory.Lp.coeFn_ofExponentLEL`, {forward}`MeasureTheory.Lp.ofExponentLEL_toLp`:
  the inclusion does not change the underlying function.
* {forward}`MeasureTheory.Lp.ofExponentLEL_injective`: the inclusion is injective.
* {forward}`MeasureTheory.Lp.opNorm_ofExponentLEL_le`,
  {forward}`MeasureTheory.Lp.norm_ofExponentLEL_apply_le`: the bound
  $`\nu(\operatorname{univ})^{1/p - 1/q}` on the operator norm.
* {forward}`MeasureTheory.Lp.norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow`: the norms of the
  inclusions are logarithmically convex in $`1 / p`.
* {forward}`MeasureTheory.Lp.ofExponentLEL_self`,
  {forward}`MeasureTheory.Lp.ofExponentLEL_ofExponentLEL`: the identity at $`p = q` and
  transitivity.
* {forward}`ContinuousLinearMap.compLpL_ofExponentLEL`: the inclusion commutes with postcomposition
  by a continuous linear map.
* {forward}`MeasureTheory.Lp.exists_opNorm_le_and_ae_eq_of_eLpNorm_le`: a linear map of $`L^p`
  bounded in the $`L^q` norm on $`L^p \cap L^q`, $`p \le q`, restricts to a bounded operator on
  $`L^q`.
* {forward}`MeasureTheory.exists_eLpNorm_le_mul_enorm_of_eLpNorm_le`: a bound
  $`\|v u\|_p \le K \|u\|` for every $`u` gives, for each $`q \le p`, a constant $`C` with
  $`\|v u\|_q \le C \|u\|` for every $`u`.

## References

* R. A. Adams and J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 2.14.
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open scoped ENNReal

variable {α 𝕜 F : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
  [NormedAddCommGroup F] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

omit [Fact (1 ≤ q)] in
/-- The norm bound of the inclusion $`L^q(\nu) \to L^p(\nu)`, on the underlying class. -/
private theorem norm_mk_le (hpq : p ≤ q) (f : Lp F q ν) :
    ‖(⟨f, Lp.antitone hpq f.property⟩ : Lp F p ν)‖ ≤
      (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal * ‖f‖ := by
  have hc : ν Set.univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hpq) (measure_ne_top ν _)
  rw [Lp.norm_def, Lp.norm_def, mul_comm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hc)
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f))

section NormedRing

variable [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]

variable (𝕜 F) in
/-- The continuous inclusion $`L^q(\nu) \to L^p(\nu)` for a finite measure {lean}`ν` and $`p \le q`,
with norm at most $`\nu(\operatorname{univ})^{1/p - 1/q}`; it does not change the underlying almost
everywhere equivalence class. -/
def ofExponentLEL (hpq : p ≤ q) : Lp F q ν →L[𝕜] Lp F p ν :=
  LinearMap.mkContinuous
    { toFun f := ⟨f, Lp.antitone hpq f.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal (norm_mk_le hpq)

/-- Lowering the exponent keeps the underlying almost everywhere equivalence class. -/
theorem ofExponentLEL_apply (hpq : p ≤ q) (f : Lp F q ν) :
    ofExponentLEL 𝕜 F hpq f = ⟨f, Lp.antitone hpq f.property⟩ :=
  (rfl)

/-- Lowering the exponent does not change the underlying function. -/
@[simp]
theorem coeFn_ofExponentLEL (hpq : p ≤ q) (f : Lp F q ν) : ⇑(ofExponentLEL 𝕜 F hpq f) = ⇑f :=
  (rfl)

/-- Lowering the exponent of the class of a function {lean}`f` gives the class of {lean}`f`. -/
@[simp]
theorem ofExponentLEL_toLp (hpq : p ≤ q) {f : α → F} (hf : MemLp f q ν) :
    ofExponentLEL 𝕜 F hpq (hf.toLp f) = (hf.mono_exponent hpq).toLp f :=
  (rfl)

/-- Lowering the exponent is injective. -/
theorem ofExponentLEL_injective (hpq : p ≤ q) :
    Function.Injective (ofExponentLEL (ν := ν) 𝕜 F hpq) := fun f g h =>
  Lp.ext (by rw [← coeFn_ofExponentLEL (𝕜 := 𝕜) hpq f, h, coeFn_ofExponentLEL])

/-- Lowering the exponent multiplies the norm by at most $`\nu(\operatorname{univ})^{1/p - 1/q}`. -/
theorem norm_ofExponentLEL_apply_le (hpq : p ≤ q) (f : Lp F q ν) :
    ‖ofExponentLEL 𝕜 F hpq f‖ ≤ (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal * ‖f‖ :=
  norm_mk_le hpq f

/-- *Logarithmic convexity of the $`L^p` norms under lowering the exponent.* If $`p, q \le r` and
$`1 / q = (1 - \theta) / p + \theta / r` with $`0 \le \theta \le 1`, then
$`\|f\|_q \le \|f\|_p^{1 - \theta} \|f\|_r^{\theta}` for every $`f \in L^r(\nu)`. -/
theorem norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow (hpr : p ≤ r) (hqr : q ≤ r) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * r⁻¹) (f : Lp F r ν) :
    ‖ofExponentLEL 𝕜 F hqr f‖ ≤ ‖ofExponentLEL 𝕜 F hpr f‖ ^ (1 - θ) * ‖f‖ ^ θ :=
  Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq hθ hq
    (.of_eq (by rw [coeFn_ofExponentLEL, coeFn_ofExponentLEL])) (.of_eq (coeFn_ofExponentLEL _ _))

/-- Lowering the exponent from {lean}`p` to itself is the identity. -/
@[simp]
theorem ofExponentLEL_self (f : Lp F p ν) : ofExponentLEL 𝕜 F le_rfl f = f :=
  (rfl)

/-- Exponent inclusions compose transitively. -/
@[simp]
theorem ofExponentLEL_ofExponentLEL (hpq : p ≤ q) (hqr : q ≤ r) (f : Lp F r ν) :
    ofExponentLEL 𝕜 F hpq (ofExponentLEL 𝕜 F hqr f) = ofExponentLEL 𝕜 F (hpq.trans hqr) f :=
  (rfl)

end NormedRing

/-- The operator norm of the inclusion $`L^q(\nu) \to L^p(\nu)` is at most
$`\nu(\operatorname{univ})^{1/p - 1/q}`.
-/
theorem opNorm_ofExponentLEL_le [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] (hpq : p ≤ q) :
    ‖ofExponentLEL (ν := ν) 𝕜 F hpq‖ ≤ (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- Lowering the exponent commutes with postcomposition by a continuous (semi)linear map. -/
theorem _root_.ContinuousLinearMap.compLpL_ofExponentLEL {𝕜' E : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] (L : E →SL[σ] F)
    (hpq : p ≤ q) (f : Lp E q ν) :
    L.compLpL p ν (ofExponentLEL 𝕜 E hpq f) = ofExponentLEL 𝕜' F hpq (L.compLpL q ν f) := by
  ext1
  filter_upwards [L.coeFn_compLpL (ofExponentLEL 𝕜 E hpq f), L.coeFn_compLpL f] with x hp hq
  rw [hp, coeFn_ofExponentLEL, coeFn_ofExponentLEL, hq]

open scoped NNReal in
/-- *Restricting an operator to a smaller $`L^p` space.* On a finite measure space, let $`p \le q`
and let {lean}`T` be a linear map of $`L^p(\nu)` with $`\|T f\|_q \le K \|f\|_q` for every
$`f \in L^p \cap L^q`. Then {lean}`T` restricts to an operator on $`L^q(\nu)` of norm at most
{lean}`K`, which agrees almost everywhere with {lean}`T` on $`L^q`. -/
theorem exists_opNorm_le_and_ae_eq_of_eLpNorm_le {G : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] (hpq : p ≤ q)
    (T : Lp F p ν →ₗ[𝕜] Lp G p ν) {K : ℝ≥0}
    (hT : ∀ f : Lp F p ν, MemLp f q ν → eLpNorm (T f) q ν ≤ K * eLpNorm f q ν) :
    ∃ S : Lp F q ν →L[𝕜] Lp G q ν, ‖S‖ ≤ K ∧
      ∀ f, ⇑(S f) =ᵐ[ν] ⇑(T (ofExponentLEL 𝕜 F hpq f)) := by
  have hle (f : Lp F q ν) : eLpNorm (T (ofExponentLEL 𝕜 F hpq f)) q ν ≤ K * eLpNorm f q ν := by
    have h := hT (ofExponentLEL 𝕜 F hpq f) (by rw [coeFn_ofExponentLEL]; exact Lp.memLp f)
    rwa [coeFn_ofExponentLEL] at h
  have hmem (f : Lp F q ν) : MemLp (T (ofExponentLEL 𝕜 F hpq f)) q ν :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne').2
      ((hle f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f)))
  let S : Lp F q ν →ₗ[𝕜] Lp G q ν :=
    { toFun f := (hmem f).toLp _
      map_add' f g := by
        refine Lp.ext ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          Lp.coeFn_add (T (ofExponentLEL 𝕜 F hpq f)) (T (ofExponentLEL 𝕜 F hpq g))]
          with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add, map_add, h₅, Pi.add_apply]
      map_smul' c f := by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp _), Lp.coeFn_smul c (T (ofExponentLEL 𝕜 F hpq f))]
          with x h₁ h₂ h₃ h₄
        rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂, map_smul, map_smul, h₄, Pi.smul_apply] }
  refine ⟨S.mkContinuous K fun f => ?_, LinearMap.mkContinuous_norm_le _ K.coe_nonneg _,
    fun f => (hmem f).coeFn_toLp⟩
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.coe_toReal K, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f)) ?_
  exact (eLpNorm_congr_ae (hmem f).coeFn_toLp).trans_le (hle f)

end MeasureTheory.Lp

namespace MeasureTheory

open scoped ENNReal NNReal

/-- *Lowering the exponent of a uniform bound.* Let {lean}`μ` be a finite measure and $`q \le p`. If
$`\|v u\|_{L^p(\mu)} \le K \|u\|` for every $`u`, then there is a constant $`C`, depending on
{lean}`q` but not on $`u`, with $`\|v u\|_{L^q(\mu)} \le C \|u\|` for every $`u`, by Hölder's
inequality. -/
theorem exists_eLpNorm_le_mul_enorm_of_eLpNorm_le {α X F : Type*} [MeasurableSpace α]
    {μ : Measure α} [ENorm X] [TopologicalSpace F] [ContinuousENorm F] {p q : ℝ≥0∞}
    (hμ : μ Set.univ ≠ ∞) (hq : q ≤ p) {v : X → α → F} {K : ℝ≥0}
    (hv : ∀ u, eLpNorm (v u) p μ ≤ K * ‖u‖ₑ) :
    ∃ C : ℝ≥0, ∀ u, eLpNorm (v u) q μ ≤ C * ‖u‖ₑ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · -- `eLpNorm f 0 μ` vanishes for an a.e. strongly measurable `f`; otherwise both sides are `∞`.
    refine ⟨K, fun u ↦ le_trans ?_ (hv u)⟩
    by_cases hf : AEStronglyMeasurable (v u) μ
    · simp [hf]
    · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  set c := μ Set.univ ^ (1 / q.toReal - 1 / p.toReal)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hq0 hq) hμ
  refine ⟨K * c.toNNReal, fun u ↦ ?_⟩
  calc eLpNorm (v u) q μ ≤ eLpNorm (v u) p μ * c :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hq (pos_iff_ne_zero.2 hq0)
    _ ≤ K * ‖u‖ₑ * c := by gcongr; exact hv u
    _ = ↑(K * c.toNNReal) * ‖u‖ₑ := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hc]
        ring

end MeasureTheory
