/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Filling.Checks
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.Singular.Lipschitz.Volume.Checks
import TauCeti.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Topology.EMetricSpace.Lipschitz.TruncatedDistance
import scripts.DocRoles

set_option doc.verso true

/-!
# The filling volume of a pair of points

Two points $`y_0`, $`y_1` of an extended metric space $`Y` give the Lipschitz zero-cycle
$`\langle y_1\rangle - \langle y_0\rangle`. Every Lipschitz one-chain $`\beta` with
$`\partial\beta = \langle y_1\rangle - \langle y_0\rangle` has mass at least
$`\operatorname{edist}(y_0, y_1)`, so the filling volume of
$`\langle y_1\rangle - \langle y_0\rangle` is at least the distance
({forward}`TauCeti.TopCat.edist_le_lipschitzChainFillingVolume_lipschitzPointChain_sub`). In a real
normed space the affine segment from $`y_0` to $`y_1`
({forward}`TauCeti.TopCat.lipschitzSegmentChain`) is a filling of mass
$`\operatorname{edist}(y_0, y_1)`, so the filling volume is the distance
({forward}`TauCeti.TopCat.lipschitzChainFillingVolume_lipschitzPointChain_sub`).

*Lower bound.* Let $`f : Y \to \mathbb{R}` be $`1`-Lipschitz and $`\beta = \sum_k c_k \sigma_k` a
filling. For a real $`t` put $`g_t y = 1` if $`t < f(y)` and $`g_t y = 0` otherwise. Evaluating
$`g_t` on the zero-chain
$`\partial\beta = \sum_k c_k (\langle\sigma_k(e_1)\rangle - \langle\sigma_k(e_0)\rangle)` gives

$`\sum_k c_k (g_t(\sigma_k(e_1)) - g_t(\sigma_k(e_0))) = g_t(y_1) - g_t(y_0)`,

which is $`1` for $`f y_0 \le t < f y_1`. When $`g_t(\sigma_k(e_1)) \ne g_t(\sigma_k(e_0))`, the
value $`t` lies between the values of $`f \circ \sigma_k` at the two vertices, so the connected
simplex has a point with $`f \circ \sigma_k = t`. Hence
$`1 \le \sum_k |c_k| \, \#(f \circ \sigma_k)^{-1}(t)` for these $`t`. Integrating over $`t` against
$`\mu\mathrm{HE}[1]`, which is Lebesgue measure on $`\mathbb{R}`, and using that the $`1`-Lipschitz
map $`f` does not increase the volume of a simplex counted with multiplicity
({name}`LipschitzWith.lintegral_toENNReal_encard_fiber_comp_le`) gives
$`f(y_1) - f(y_0) \le \operatorname{mass}(\beta)`
({forward}`LipschitzWith.ofReal_sub_le_lipschitzSingularChainMass`). The function
$`f(y) = \min(\operatorname{edist}(y_0, y), R)`, for real $`R`
({name}`TauCeti.lipschitzWith_toReal_min_edist`), then gives
$`\operatorname{edist}(y_0, y_1) \le \operatorname{mass}(\beta)`.

For Leuzinger and Young's filling volume this gives
$`\operatorname{FV}_1(\langle y_1\rangle - \langle y_0\rangle) = |y_1 - y_0|` in $`\mathbb{R}^n`.
Using the distance from $`y_0` instead of the projection onto the line through $`y_0` and $`y_1`
makes the lower bound hold in every extended metric space.

## Main results

* {forward}`LipschitzWith.ofReal_sub_le_lipschitzSingularChainMass`: a $`1`-Lipschitz function $`f`
  bounds the mass of a filling of $`\langle y_1\rangle - \langle y_0\rangle` below by
  $`f y_1 - f y_0`.
* {forward}`TauCeti.TopCat.edist_le_lipschitzSingularChainMass`,
  {forward}`TauCeti.TopCat.edist_le_lipschitzChainFillingVolume_lipschitzPointChain_sub`: every
  filling, hence the filling volume, of $`\langle y_1\rangle - \langle y_0\rangle` is at least
  $`\operatorname{edist}(y_0, y_1)`.
* {forward}`TauCeti.TopCat.lipschitzSegmentChain`: the affine segment from $`y_0` to $`y_1` in a
  real normed space, with boundary $`\langle y_1\rangle - \langle y_0\rangle` and mass
  $`\operatorname{edist}(y_0, y_1)`.
* {forward}`TauCeti.TopCat.lipschitzChainFillingVolume_lipschitzPointChain_sub`: in a real normed
  space the filling volume of $`\langle y_1\rangle - \langle y_0\rangle` is
  $`\operatorname{edist}(y_0, y_1)`.

## References

* E. Leuzinger and R. Young, _Filling functions of arithmetic groups_, §2.4, pp. 15–16.
-/

public section

noncomputable section

open CategoryTheory MeasureTheory Set
open scoped ENNReal NNReal Simplicial

universe u

namespace TauCeti.TopCat

open _root_.TopCat _root_.Convexity TauCeti.Convexity.StdSimplex

section ZeroChainEval

variable {Y : Type u} [PseudoEMetricSpace Y]

/-- Evaluation of an integer-valued function {lean}`g` on Lipschitz zero-chains:
$`\sum_i a_i \langle y_i\rangle \mapsto \sum_i a_i g(y_i)`. -/
private def zeroChainEval (g : Y → ℤ) : (lipschitzSingularChainComplex Y).X 0 →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ fun τ : (lipschitzSingularSubcomplex Y).obj (.op ⦋0⦌) ↦
    g (toSSetObj₀Equiv τ.val)).comp lipschitzSingularChainCoefficients.toLinearMap

private theorem zeroChainEval_ι (g : Y → ℤ) (τ : LipschitzSingularSimplex Y 0) (a : ℤ) :
    zeroChainEval g ((lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{u} ℤ)) τ (ULift.up a)) =
        a * g (toSSetObj₀Equiv τ.val) := by
  rw [zeroChainEval, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    lipschitzSingularChainCoefficients_ι, Finsupp.linearCombination_single, smul_eq_mul]

private theorem zeroChainEval_lipschitzPointChain (g : Y → ℤ) (y : Y) :
    zeroChainEval g (lipschitzPointChain y) = g y := by
  rw [lipschitzPointChain_def, zeroChainEval_ι, one_mul, toSSetObj₀Equiv_apply,
    toSSetObjEquiv_lipschitzPointSimplex_apply]

/-- The evaluation of {lean}`g` on the boundary of a one-chain $`\sum_k c_k \sigma_k` is
$`\sum_k c_k (g(\sigma_k(e_1)) - g(\sigma_k(e_0)))`. -/
private theorem zeroChainEval_d (g : Y → ℤ) (b : (lipschitzSingularChainComplex Y).X 1) :
    zeroChainEval g ((lipschitzSingularChainComplex Y).d 1 0 b) =
      (lipschitzSingularChainCoefficients b).sum fun σ c ↦
        c * (g (target₁ σ.val) - g (source₁ σ.val)) := by
  let L := (lipschitzSingularSubcomplex Y).toSSet
  let R := ModuleCat.of ℤ (ULift.{u} ℤ)
  let F₁ : (lipschitzSingularChainComplex Y).X 1 →ₗ[ℤ] ℤ :=
    (zeroChainEval g).comp ((lipschitzSingularChainComplex Y).d 1 0).hom
  let F₂ : (lipschitzSingularChainComplex Y).X 1 →ₗ[ℤ] ℤ :=
    (Finsupp.linearCombination ℤ fun σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋1⦌) ↦
      g (target₁ σ.val) - g (source₁ σ.val)).comp
        lipschitzSingularChainCoefficients.toLinearMap
  have h : F₁ = F₂ := by
    refine SSet.chainComplex_linearMap_ext L fun σ v ↦ ?_
    obtain ⟨a⟩ := v
    -- Read the bundled boundary morphism in `F₁` as a function on the generator.
    change zeroChainEval g ((lipschitzSingularChainComplex Y).d 1 0
      (L.ιChainComplex (R := R) σ (ULift.up a))) = F₂ _
    rw [lipschitzSingularChainComplex_d_ιChainComplex_one, map_sub, zeroChainEval_ι,
      zeroChainEval_ι]
    simp only [F₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [lipschitzSingularChainCoefficients_ι, Finsupp.linearCombination_single, smul_eq_mul]
    rw [lipschitzSingularSubcomplex_δ_val, lipschitzSingularSubcomplex_δ_val,
      toSSetObj₀Equiv_δ_zero, toSSetObj₀Equiv_δ_one, mul_sub]
  have hb := congrArg (· b) h
  simpa [F₁, F₂, Finsupp.linearCombination_apply, smul_eq_mul] using hb

end ZeroChainEval

section Crossing

variable {Y : Type u} [PseudoEMetricSpace Y]

/-- The indicator of the superlevel set {lean}`{y | t < f y}`, as an integer-valued function. -/
private def crossing (f : Y → ℝ) (t : ℝ) (y : Y) : ℤ := if t < f y then 1 else 0

/-- If the superlevel set $`\{t < f\}` contains exactly one vertex of a one-simplex {lean}`σ`, then
$`f \circ \sigma` takes the value {lean}`t`, since the simplex is connected. -/
private theorem natAbs_crossing_sub_le_encard {f : Y → ℝ} (hf : Continuous f)
    (σ : (toSSet.obj (of Y)) _⦋1⦌) (t : ℝ) :
    ((crossing f t (target₁ σ) - crossing f t (source₁ σ)).natAbs : ℝ≥0∞) ≤
      ((f ∘ (of Y).toSSetObjEquiv _ σ) ⁻¹' {t}).encard := by
  set s := (of Y).toSSetObjEquiv _ σ
  by_cases h : crossing f t (target₁ σ) = crossing f t (source₁ σ)
  · simp [h]
  have hpre : _root_.IsPreconnected (range (f ∘ s)) := isPreconnected_range (hf.comp s.continuous)
  have h₀ : f (source₁ σ) ∈ range (f ∘ s) := ⟨_, rfl⟩
  have h₁ : f (target₁ σ) ∈ range (f ∘ s) := ⟨_, rfl⟩
  have hmem : t ∈ range (f ∘ s) := by
    unfold crossing at h
    split_ifs at h with ha hb hb
    · exact (h rfl).elim
    · exact hpre.Icc_subset h₀ h₁ ⟨not_lt.1 hb, ha.le⟩
    · exact hpre.Icc_subset h₁ h₀ ⟨not_lt.1 ha, hb.le⟩
    · exact (h rfl).elim
  have hone : (crossing f t (target₁ σ) - crossing f t (source₁ σ)).natAbs = 1 := by
    unfold crossing at h ⊢
    split_ifs at h ⊢ <;> simp_all
  rw [hone, Nat.cast_one, ← ENat.toENNReal_one, ENat.toENNReal_le]
  exact Set.one_le_encard_iff_nonempty.2 hmem

/-- For $`f y_0 \le t < f y_1`, the simplices of a filling $`\sum_k c_k \sigma_k` of
$`\langle y_1\rangle - \langle y_0\rangle` meet the level set $`\{f = t\}` at least once in total,
counted with $`|c_k|` and multiplicity. -/
private theorem one_le_sum_encard_preimage {f : Y → ℝ} (hf : Continuous f) {y₀ y₁ : Y}
    {b : (lipschitzSingularChainComplex Y).X 1}
    (hb : (lipschitzSingularChainComplex Y).d 1 0 b =
      lipschitzPointChain y₁ - lipschitzPointChain y₀)
    {t : ℝ} (ht : t ∈ Ico (f y₀) (f y₁)) :
    1 ≤ ∑ σ ∈ (lipschitzSingularChainCoefficients b).support,
      ((lipschitzSingularChainCoefficients b σ).natAbs : ℝ≥0∞) *
        ((f ∘ (of Y).toSSetObjEquiv _ σ.val) ⁻¹' {t}).encard := by
  set a := lipschitzSingularChainCoefficients b
  let D : (lipschitzSingularSubcomplex Y).obj (.op ⦋1⦌) → ℤ := fun σ ↦
    crossing f t (target₁ σ.val) - crossing f t (source₁ σ.val)
  have h := zeroChainEval_d (crossing f t) b
  rw [hb, map_sub, zeroChainEval_lipschitzPointChain, zeroChainEval_lipschitzPointChain] at h
  have h₁ : crossing f t y₁ - crossing f t y₀ = 1 := by
    simp [crossing, ht.2, not_lt.2 ht.1]
  rw [h₁, Finsupp.sum] at h
  have hnat : 1 ≤ ∑ σ ∈ a.support, (a σ).natAbs * (D σ).natAbs := by
    calc 1 = (1 : ℤ).natAbs := Int.natAbs_one.symm
      _ = (∑ σ ∈ a.support, a σ * D σ).natAbs := by rw [h]
      _ ≤ ∑ σ ∈ a.support, (a σ * D σ).natAbs := Int.natAbs_sum_le _ _
      _ = _ := by simp only [Int.natAbs_mul]
  calc (1 : ℝ≥0∞) ≤ ((∑ σ ∈ a.support, (a σ).natAbs * (D σ).natAbs : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hnat
    _ = ∑ σ ∈ a.support, ((a σ).natAbs : ℝ≥0∞) * ((D σ).natAbs : ℝ≥0∞) := by
        simp only [Nat.cast_sum, Nat.cast_mul]
    _ ≤ _ := Finset.sum_le_sum fun σ _ ↦ by
        gcongr
        exact natAbs_crossing_sub_le_encard hf σ.val t

end Crossing

section LowerBound

variable {Y : Type u} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- *Fillings of a pair of points are long.* If {lean}`f` is $`1`-Lipschitz, every Lipschitz
one-chain with boundary $`\langle y_1\rangle - \langle y_0\rangle` has mass at least
{lean}`f y₁ - f y₀`. -/
theorem _root_.LipschitzWith.ofReal_sub_le_lipschitzSingularChainMass {f : Y → ℝ}
    (hf : LipschitzWith 1 f) {y₀ y₁ : Y} {b : (lipschitzSingularChainComplex Y).X 1}
    (hb : (lipschitzSingularChainComplex Y).d 1 0 b =
      lipschitzPointChain y₁ - lipschitzPointChain y₀) :
    ENNReal.ofReal (f y₁ - f y₀) ≤ lipschitzSingularChainMass b := by
  set a := lipschitzSingularChainCoefficients b
  let N : (lipschitzSingularSubcomplex Y).obj (.op ⦋1⦌) → ℝ → ℝ≥0∞ := fun σ t ↦
    ((f ∘ (of Y).toSSetObjEquiv _ σ.val) ⁻¹' {t}).encard
  have hN (σ) : Measurable (N σ) :=
    (hf.continuous.comp
      ((of Y).toSSetObjEquiv _ σ.val).continuous).measurable_toENNReal_encard_fiber
  -- A `1`-Lipschitz map does not increase the volume counted with multiplicity.
  have hvol (σ) : ∫⁻ t, N σ t ∂μHE[1] ≤ lipschitzSimplexVolume σ := by
    simpa [lipschitzSimplexVolume_def] using
      hf.lintegral_toENNReal_encard_fiber_comp_le ((of Y).toSSetObjEquiv _ σ.val).continuous 1
  have hμ : (μHE[1] : Measure ℝ) = volume := by
    rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real]
  calc ENNReal.ofReal (f y₁ - f y₀) = ∫⁻ t, (Ico (f y₀) (f y₁)).indicator 1 t ∂μHE[1] := by
        rw [lintegral_indicator_one measurableSet_Ico, hμ, Real.volume_Ico]
    _ ≤ ∫⁻ t, ∑ σ ∈ a.support, ((a σ).natAbs : ℝ≥0∞) * N σ t ∂μHE[1] := by
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ Ico (f y₀) (f y₁)
        · rw [indicator_of_mem ht, Pi.one_apply]
          exact one_le_sum_encard_preimage hf.continuous hb ht
        · rw [indicator_of_notMem ht]
          exact zero_le
    _ = ∑ σ ∈ a.support, ((a σ).natAbs : ℝ≥0∞) * ∫⁻ t, N σ t ∂μHE[1] := by
        rw [lintegral_finsetSum _ fun σ _ ↦ (hN σ).const_mul _]
        exact Finset.sum_congr rfl fun σ _ ↦ lintegral_const_mul _ (hN σ)
    _ ≤ lipschitzSingularChainMass b := by
        rw [lipschitzSingularChainMass_def, Finsupp.sum]
        exact Finset.sum_le_sum fun σ _ ↦ by
          gcongr
          exact hvol σ

/-- *Fillings of a pair of points are at least as long as their distance.* Every Lipschitz one-chain
with boundary $`\langle y_1\rangle - \langle y_0\rangle` has mass at least {lean}`edist y₀ y₁`. -/
theorem edist_le_lipschitzSingularChainMass {y₀ y₁ : Y}
    {b : (lipschitzSingularChainComplex Y).X 1}
    (hb : (lipschitzSingularChainComplex Y).d 1 0 b =
      lipschitzPointChain y₁ - lipschitzPointChain y₀) :
    edist y₀ y₁ ≤ lipschitzSingularChainMass b := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have h := (lipschitzWith_toReal_min_edist y₀ r).ofReal_sub_le_lipschitzSingularChainMass hb
  simpa [min_eq_right hr.le] using h

/-- *The filling volume of a pair of points is at least their distance*:
$`\operatorname{edist}(y_0, y_1) \le \operatorname{FV}_1(\langle y_1\rangle - \langle y_0\rangle)`.
-/
theorem edist_le_lipschitzChainFillingVolume_lipschitzPointChain_sub (y₀ y₁ : Y) :
    edist y₀ y₁ ≤ lipschitzChainFillingVolume (lipschitzPointChain y₁ - lipschitzPointChain y₀) :=
  le_lipschitzChainFillingVolume_iff.2 fun _ hb ↦
    edist_le_lipschitzSingularChainMass (mem_lipschitzChainFillings_iff.1 hb)

end LowerBound

section Segment

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine segment from {lean}`y₀` to {lean}`y₁` as a Lipschitz singular one-simplex: the weight
vector $`(1 - t, t)` goes to $`y_0 + t (y_1 - y_0)`. -/
def lipschitzSegmentSimplex (y₀ y₁ : E) : LipschitzSingularSimplex E 1 :=
  ⟨simplex₁ ⟨fun t ↦ AffineMap.lineMap y₀ y₁ (t : ℝ), by fun_prop⟩, by
    rw [mem_lipschitzSingularSubcomplex_iff, toSSetObjEquiv_simplex₁]
    refine lipschitzWeights_iff.2 ⟨nnDist y₀ y₁, lipschitzWithWeights_iff.2 fun w v ↦ ?_⟩
    refine ((lipschitzWith_lineMap y₀ y₁).edist_le_mul _ _).trans ?_
    gcongr
    have h := PiLp.edist_apply_le (WithLp.toLp 2 (⇑w.weights)) (WithLp.toLp 2 (⇑v.weights))
      (1 : Fin 2)
    rwa [WithLp.ofLp_toLp, WithLp.ofLp_toLp, ← StdSimplex.homeomorphI_apply_coe,
      ← StdSimplex.homeomorphI_apply_coe] at h⟩

/-- The segment simplex reads $`(1 - t, t) \mapsto y_0 + t (y_1 - y_0)` in barycentric coordinates.
-/
@[simp]
theorem toSSetObjEquiv_lipschitzSegmentSimplex_apply (y₀ y₁ : E) (w : StdSimplex ℝ (Fin 2)) :
    (of E).toSSetObjEquiv _ (lipschitzSegmentSimplex y₀ y₁).val w =
      AffineMap.lineMap y₀ y₁ (w.weights 1) := by
  rw [lipschitzSegmentSimplex, toSSetObjEquiv_simplex₁, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, ContinuousMap.coe_mk, StdSimplex.homeomorphI_apply_coe]

/-- The segment simplex is the line map $`t \mapsto y_0 + t (y_1 - y_0)` read through the
parametrization of the standard one-simplex by the unit interval. -/
private theorem coe_toSSetObjEquiv_lipschitzSegmentSimplex (y₀ y₁ : E) :
    ⇑((of E).toSSetObjEquiv _ (lipschitzSegmentSimplex y₀ y₁).val) =
      AffineMap.lineMap y₀ y₁ ∘ ((↑) : unitInterval → ℝ) ∘ StdSimplex.homeomorphI := by
  funext w
  rw [toSSetObjEquiv_lipschitzSegmentSimplex_apply, Function.comp_apply, Function.comp_apply,
    StdSimplex.homeomorphI_apply_coe]

/-- The image of the segment simplex is the segment $`[y_0, y_1]`. -/
theorem range_toSSetObjEquiv_lipschitzSegmentSimplex (y₀ y₁ : E) :
    range ((of E).toSSetObjEquiv _ (lipschitzSegmentSimplex y₀ y₁).val) = segment ℝ y₀ y₁ := by
  rw [coe_toSSetObjEquiv_lipschitzSegmentSimplex, range_comp, range_comp,
    StdSimplex.homeomorphI.range_coe, image_univ, Subtype.range_coe, segment_eq_image_lineMap]

/-- The affine segment has volume {lean}`edist y₀ y₁`. -/
@[simp]
theorem lipschitzSimplexVolume_lipschitzSegmentSimplex [MeasurableSpace E] [BorelSpace E]
    (y₀ y₁ : E) : lipschitzSimplexVolume (lipschitzSegmentSimplex y₀ y₁) = edist y₀ y₁ := by
  by_cases h : y₀ = y₁
  · subst h
    rw [edist_self]
    exact lipschitzSimplexVolume_eq_zero_of_constant _ one_pos y₀ fun w ↦ by
      rw [toSSetObjEquiv_lipschitzSegmentSimplex_apply, AffineMap.lineMap_same_apply]
  have hinj : Function.Injective ((of E).toSSetObjEquiv _ (lipschitzSegmentSimplex y₀ y₁).val) := by
    rw [coe_toSSetObjEquiv_lipschitzSegmentSimplex]
    exact (AffineMap.lineMap_injective ℝ h).comp
      (Subtype.val_injective.comp StdSimplex.homeomorphI.injective)
  rw [lipschitzSimplexVolume_eq_measure_range_of_injective _ hinj,
    range_toSSetObjEquiv_lipschitzSegmentSimplex, Measure.euclideanHausdorffMeasure_one,
    hausdorffMeasure_segment]

/-- The affine segment from {lean}`y₀` to {lean}`y₁` as a Lipschitz one-chain. -/
def lipschitzSegmentChain (y₀ y₁ : E) : (lipschitzSingularChainComplex E).X 1 :=
  (lipschitzSingularSubcomplex E).toSSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
    (lipschitzSegmentSimplex y₀ y₁) (ULift.up 1)

/-- The segment chain is the unit generator at the segment simplex. -/
theorem lipschitzSegmentChain_def (y₀ y₁ : E) :
    lipschitzSegmentChain y₀ y₁ = (lipschitzSingularSubcomplex E).toSSet.ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (lipschitzSegmentSimplex y₀ y₁) (ULift.up 1) := (rfl)

/-- A face of the segment simplex is the point simplex at the vertex it keeps. -/
private theorem lipschitzSingularSubcomplex_δ_lipschitzSegmentSimplex (y₀ y₁ : E) (i : Fin 2)
    (y : E) (hy : AffineMap.lineMap y₀ y₁
      ((StdSimplex.single (i.succAbove 0) : StdSimplex ℝ (Fin 2)).weights 1) = y) :
    (lipschitzSingularSubcomplex E).toSSet.δ i (lipschitzSegmentSimplex y₀ y₁) =
      lipschitzPointSimplex y := by
  apply Subtype.ext
  rw [lipschitzPointSimplex_val, lipschitzSingularSubcomplex_δ_val,
    ← Equiv.symm_apply_apply ((of E).toSSetObjEquiv (.op ⦋1⦌))
      (lipschitzSegmentSimplex y₀ y₁).val]
  refine δ_toSSetObjEquiv_symm_eq _ i _ fun z ↦ ?_
  rw [toSSetObjEquiv_lipschitzSegmentSimplex_apply, ContinuousMap.const_apply,
    Subsingleton.elim z (StdSimplex.single 0), StdSimplex.map_single, hy]

/-- The face $`\delta 0` of the segment from {lean}`y₀` to {lean}`y₁` is the point simplex at
{lean}`y₁`. Not {attr}`@[simp]`, since simpNF rewrites its left-hand side with
{name}`Subfunctor.toFunctor_obj`. -/
theorem lipschitzSingularSubcomplex_δ_zero_lipschitzSegmentSimplex (y₀ y₁ : E) :
    (lipschitzSingularSubcomplex E).toSSet.δ 0 (lipschitzSegmentSimplex y₀ y₁) =
      lipschitzPointSimplex y₁ :=
  lipschitzSingularSubcomplex_δ_lipschitzSegmentSimplex y₀ y₁ 0 y₁ (by simp)

/-- The face $`\delta 1` of the segment from {lean}`y₀` to {lean}`y₁` is the point simplex at
{lean}`y₀`. Not {attr}`@[simp]`, since simpNF rewrites its left-hand side with
{name}`Subfunctor.toFunctor_obj`. -/
theorem lipschitzSingularSubcomplex_δ_one_lipschitzSegmentSimplex (y₀ y₁ : E) :
    (lipschitzSingularSubcomplex E).toSSet.δ 1 (lipschitzSegmentSimplex y₀ y₁) =
      lipschitzPointSimplex y₀ :=
  lipschitzSingularSubcomplex_δ_lipschitzSegmentSimplex y₀ y₁ 1 y₀ (by simp)

/-- The boundary of the segment from {lean}`y₀` to {lean}`y₁` is
$`\langle y_1\rangle - \langle y_0\rangle`. -/
@[simp]
theorem lipschitzSingularChainComplex_d_lipschitzSegmentChain (y₀ y₁ : E) :
    (lipschitzSingularChainComplex E).d 1 0 (lipschitzSegmentChain y₀ y₁) =
      lipschitzPointChain y₁ - lipschitzPointChain y₀ := by
  rw [lipschitzSegmentChain_def, lipschitzSingularChainComplex_d_ιChainComplex_one,
    lipschitzSingularSubcomplex_δ_zero_lipschitzSegmentSimplex,
    lipschitzSingularSubcomplex_δ_one_lipschitzSegmentSimplex, lipschitzPointChain_def,
    lipschitzPointChain_def]

/-- The affine segment from {lean}`y₀` to {lean}`y₁` has mass {lean}`edist y₀ y₁`. -/
@[simp]
theorem lipschitzSingularChainMass_lipschitzSegmentChain [MeasurableSpace E] [BorelSpace E]
    (y₀ y₁ : E) : lipschitzSingularChainMass (lipschitzSegmentChain y₀ y₁) = edist y₀ y₁ := by
  rw [lipschitzSegmentChain_def, lipschitzSingularChainMass_ι,
    lipschitzSimplexVolume_lipschitzSegmentSimplex]
  simp

/-- *The filling volume of a pair of points in a normed space is their distance*:
$`\operatorname{FV}_1(\langle y_1\rangle - \langle y_0\rangle) = \operatorname{edist}(y_0, y_1)`,
attained by the affine segment. -/
@[simp]
theorem lipschitzChainFillingVolume_lipschitzPointChain_sub [MeasurableSpace E] [BorelSpace E]
    (y₀ y₁ : E) :
    lipschitzChainFillingVolume (lipschitzPointChain y₁ - lipschitzPointChain y₀) =
      edist y₀ y₁ :=
  le_antisymm ((lipschitzChainFillingVolume_le
      (lipschitzSingularChainComplex_d_lipschitzSegmentChain y₀ y₁)).trans_eq
        (lipschitzSingularChainMass_lipschitzSegmentChain y₀ y₁))
    (edist_le_lipschitzChainFillingVolume_lipschitzPointChain_sub y₀ y₁)

end Segment

end TauCeti.TopCat
