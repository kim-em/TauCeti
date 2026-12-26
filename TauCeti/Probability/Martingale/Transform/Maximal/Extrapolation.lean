/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.Lp
public import TauCeti.Probability.Martingale.Transform.OperatorField.Variation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.Probability.Martingale.Davis.TwoSided
import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import scripts.DocRoles

set_option doc.verso true

/-!
# Extrapolation of maximal martingale transforms

Let $`f` be a martingale on a cover ({name}`TauCeti.MartingaleOnCover`) of a σ-finite filtration
$`\mathcal{F}` indexed by $`\mathbb{Z}`, with values in a real Banach space $`E`, which is almost
everywhere constant up to time $`a` and from time $`b \ge a` on. For operator fields $`z` and $`v`
whose orbits are bounded by $`L`, the martingale transform
$`T_n f = z(f(a)) + \sum_{a < j \le n} v(j)(f(j) - f(j - 1))` ({name}`TauCeti.martingaleTransform`)
has the maximal function $`T^\star f = \max_{a \le n \le b} \|T_n f\|`.

Suppose that on every window the transforms of martingales vanishing at its start satisfy the
weak-type bound $`\|T u\|_{q, \infty} \le K \|u^\star\|_q` from $`H^q` to $`L^{q, \infty}` for one
exponent $`0 < q < \infty`. This single bound controls $`T^\star` from $`H^p` to $`L^p` at *every*
finite exponent $`p \ge 1`, including the Hardy endpoint $`p = 1`:

* {forward}`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le`: for
  $`1 \le p < \infty`, $`\|T^\star f\|_p \le (C (p + 2) + L (p + 1)) \|f^\star\|_p` with
  $`C = 2^{1 / p} (1 + p / q) (3 \cdot 2^{1 / q} e K + L)` the constant of the maximal transform
  estimate with a predictable majorant.
* {forward}`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le`: if moreover
  $`1 \le q` and the coefficients obey $`L \le 2^{1 / q} K`, the bound that coefficient
  normalization
  ({name (scope := "TauCeti.Probability.Martingale.Transform.Normalization")}`TauCeti.exists_normalized_coefficients`)
  gives from a weak-type bound, then $`\|T^\star f\|_p \le 113 p (1 + p / q) K \|f^\star\|_p`.

Here $`f^\star = \max_{a \le j \le b} \|f(j)\|`. Combined with Doob's inequality, under the
hypotheses of the normalized bound, $`1 \le q < \infty` and $`L \le 2^{1 / q} K`, the terminal
transform satisfies $`\|T_b f\|_p \le 113 p (1 + p / q) p' K \|f_b\|_p` for $`1 < p < \infty`, where
$`p' = p / (p - 1)` ({forward}`TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le`).

## Implementation notes

Split $`f = g + h` by the Davis decomposition of the window
({name}`TauCeti.MartingaleOnCover.exists_davis_decomposition_Icc`). The jumps of $`g` have a
predictable majorant $`w`, and $`\|\max(g^\star, w^\star)\|_p \le (p + 2) \|f^\star\|_p`, so the
maximal transform estimate with a predictable majorant
({name}`TauCeti.MartingaleOnCover.eLpNorm_iSup_transform_le`) bounds $`T^\star g` by
$`C (p + 2) \|f^\star\|_p`. The part $`h` has variation, including its starting value $`f(a)`, of
$`L^p` norm at most $`(p + 1) \|f^\star\|_p`, so the variation estimate
({name}`TauCeti.eLpNorm_iSup_eNorm_martingaleTransform_add_le`) bounds the transform of $`h` by
$`L (p + 1) \|f^\star\|_p`. In the normalized case $`2^{1 / p + 1 / q} (3 e + 1) \le 37` and
$`2^{1 / q} \le 1 + 1 / q \le 1 + p / q`, so the constant is at most
$`(37 (p + 2) + p + 1) (1 + p / q) \le 113 p (1 + p / q)`.

## References

* B. Davis, _On the integrability of the martingale square function_, Israel J. Math. 8 (1970),
  187–190.
* D. L. Burkholder, _Distribution function inequalities for martingales_, Ann. Probab. 1 (1973),
  19–42.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Theorem 3.5.4 and its proof, pp. 223–234.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 Y] {ℱ : Filtration ℤ m} {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y}
  {a b : ℤ}

/-- *The good part of the Davis decomposition.* Under the weak-type bound of
{name}`TauCeti.MartingaleOnCover.eLpNorm_iSup_transform_le`, the transform over $`[a, b]` of a
martingale on a cover {lean}`g` vanishing at time {lean}`a`, whose jumps have the predictable
majorant {lean}`w`, is bounded in $`L^p` by the constant of that estimate times the $`L^p` norm of
$`\max(g^\star, w^\star)`. -/
private theorem eLpNorm_iSup_eNorm_martingaleTransform_le_of_majorant [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] {q p : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) {K L : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u ℱ μ →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u b) q μ)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ j] fun ω ↦ v j ω x)
    (hvL : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖)
    {g : ℤ → Ω → E} (hg : MartingaleOnCover g ℱ μ) (hga : g a = 0)
    {w : ℤ → Ω → ℝ≥0} (hw : ∀ j, StronglyMeasurable[ℱ (j - 1)] (w j))
    (hgw : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖g j ω - g (j - 1) ω‖ₑ ≤ w j ω) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a g n ω‖ₑ) p μ ≤
      ENNReal.ofReal (2 ^ p.toReal⁻¹ * (1 + p.toReal / q.toReal) *
        (3 * 2 ^ q.toReal⁻¹ * Real.exp 1 * K + L)) *
        eLpNorm (fun ω ↦ max (⨆ j ∈ Icc a b, ‖g j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞))) p μ := by
  have hgm (j : ℤ) : StronglyMeasurable[ℱ j] (g j) := hg.stronglyAdapted j
  -- Since `g a = 0`, the initial coefficient does not enter the transform of `g`.
  have hz : martingaleTransform z v a g = martingaleTransform 0 v a g := by
    ext n ω
    simp [martingaleTransform_apply, hga]
  rw [hz]
  refine hg.eLpNorm_iSup_transform_le hq₀ hq hp₀ hp hK
    (fun n hn ↦ stronglyMeasurable_martingaleTransform (fun j _ ↦ hgm j) (mem_Icc.1 hn).1
      (fun _ ↦ by simpa using stronglyMeasurable_const)
      fun j hj x ↦ hv j (Ioc_subset_Ioc_right (mem_Icc.1 hn).2 hj) x)
    (by simp [hga]) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j _ ↦ hw j) hgw
  · -- One step of the transform adds the coefficient applied to the difference.
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have h := martingaleTransform_add_one 0 v a (n := j - 1) (by have := (mem_Ioc.1 hj).1; omega)
      g ω
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_left]
  · have hd : AEStronglyMeasurable (fun ω ↦ g j ω - g (j - 1) ω) μ :=
      ((hgm j).mono (ℱ.le j)).aestronglyMeasurable.sub
        ((hgm (j - 1)).mono (ℱ.le _)).aestronglyMeasurable
    exact hd.ae_norm_clm_apply_le_of_forall (c := fun _ ↦ (L : ℝ)) (hvL j hj)

/-- *Extrapolation of maximal martingale transforms.* Let {lean}`ℱ` be σ-finite and
$`0 < q < \infty`, and suppose that on every window $`a' \le b'` the transforms
$`\sum_{a' < j \le b'} v j (u j - u (j - 1))` of all martingales on a cover $`u` that vanish up to
time $`a'`, are constant from time $`b'` on and have $`u b' \in L^q` satisfy the weak-type bound
$`\left\|\sum_{a' < j \le b'} v(j)(u(j) - u(j - 1))\right\|_{q, \infty} \le K \|u^\star\|_q` from
$`H^q` to $`L^{q, \infty}`. Let the orbits of {lean}`z` be almost everywhere strongly measurable,
those of $`v(j)` strongly $`\mathcal{F} j`-measurable, and all of them bounded by $`L \|x\|` almost
everywhere. Let {lean}`f` be a martingale on a cover that is almost everywhere constant up to time
{lean}`a` and from time $`b \ge a` on. Then for $`1 \le p < \infty` the maximal function of the
transform $`T_n f = z(f(a)) + \sum_{a < j \le n} v(j)(f(j) - f(j - 1))` over $`[a, b]` satisfies

$`\|\max_{a \le n \le b} \|T_n f\|\|_p \le (C (p + 2) + L (p + 1)) \|\max_{a \le j \le b} \|f j\|\|_p`,

where $`C = 2^{1 / p} (1 + p / q) (3 \cdot 2^{1 / q} e K + L)`. -/
theorem MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] {q p : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {K L : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u ℱ μ →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u b) q μ)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ) (hzL : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ L * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ j] fun ω ↦ v j ω x)
    (hvL : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b)
    (ha : ∀ j ≤ a, f j =ᵐ[μ] f a) (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ) p μ ≤
      ENNReal.ofReal (2 ^ p.toReal⁻¹ * (1 + p.toReal / q.toReal) *
        (3 * 2 ^ q.toReal⁻¹ * Real.exp 1 * K + L) * (p.toReal + 2) + L * (p.toReal + 1)) *
        eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hvae (j : ℤ) (hj : j ∈ Ioc a b) (x : E) : AEStronglyMeasurable (fun ω ↦ v j ω x) μ :=
    ((hv j hj x).mono (ℱ.le j)).aestronglyMeasurable
  have hae {u : ℤ → Ω → E} (hu : MartingaleOnCover u ℱ μ) (j : ℤ) : AEStronglyMeasurable (u j) μ :=
    ((hu.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable
  set C := 2 ^ p.toReal⁻¹ * (1 + p.toReal / q.toReal) * (3 * 2 ^ q.toReal⁻¹ * Real.exp 1 * K + L)
  set F := eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ
  rcases eq_or_ne L 0 with rfl | hL
  · -- With vanishing coefficients the transform vanishes almost everywhere.
    refine (eLpNorm_iSup_eNorm_martingaleTransform_le_mul (hae hf a) (fun j _ ↦ hae hf j) hz hzL
      hvae hvL).trans ?_
    simp
  have hC : 0 ≤ C := by positivity
  by_cases hM : F = ∞
  · rw [hM, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by
      have : (0 : ℝ) < L := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL)
      have := ENNReal.toReal_nonneg (a := p)
      positivity)).ne']
    exact le_top
  obtain ⟨g, h, w, hg, hh, hgh, hg₀, hw, hgw, hbd⟩ :=
    hf.exists_davis_decomposition_Icc hab ha hb hp hp_top hM
  obtain ⟨hvar, hmax⟩ := hbd hp
  have hga : g a = 0 := hg₀ a le_rfl
  have hha : h a = f a := by rw [← hgh, Pi.add_apply, hga, zero_add]
  calc eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ) p μ
      = eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a (g + h) n ω‖ₑ) p μ := by
        rw [hgh]
    _ ≤ eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a g n ω‖ₑ) p μ +
          L * eLpNorm (fun ω ↦ ‖h a ω‖ₑ + ∑ j ∈ Ioc a b, ‖h j ω - h (j - 1) ω‖ₑ) p μ :=
        eLpNorm_iSup_eNorm_martingaleTransform_add_le hp (hae hg a) (fun j _ ↦ hae hg j)
          (hae hh a) (fun j _ ↦ hae hh j) hz hzL hvae hvL
    _ ≤ ENNReal.ofReal C * ((p + 2) * F) + L * ((p + 1) * F) := by
        rw [hha]
        gcongr
        exact (eLpNorm_iSup_eNorm_martingaleTransform_le_of_majorant hq₀ hq hp₀ hp_top hK hv hvL
          hg hga hw hgw).trans (by gcongr)
    _ = ENNReal.ofReal (C * (p.toReal + 2) + L * (p.toReal + 1)) * F := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        simp [ENNReal.ofReal_mul, ENNReal.ofReal_add, hC, hp_top]
        ring

/-- The numerical estimate behind the normalized extrapolation constant: for $`1 \le p`, $`1 \le q`
and $`L \le 2^{1 / q} K`, the constant of
{name}`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le` is at most
$`113 p (1 + p / q) K`. -/
private theorem extrapolation_constant_le {p q K L : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hLK : L ≤ 2 ^ q⁻¹ * K) :
    2 ^ p⁻¹ * (1 + p / q) * (3 * 2 ^ q⁻¹ * Real.exp 1 * K + L) * (p + 2) + L * (p + 1) ≤
      113 * p * (1 + p / q) * K := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  -- `2 ^ x ≤ 1 + x` for `0 ≤ x ≤ 1`, by concavity.
  have htwo {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : (2 : ℝ) ^ x ≤ 1 + x := by
    simpa [one_add_one_eq_two, mul_one] using
      rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hx₀ hx₁
  have hp' : (2 : ℝ) ^ p⁻¹ ≤ 2 := (htwo (by positivity) (inv_le_one_of_one_le₀ hp)).trans
    (by linarith [inv_le_one_of_one_le₀ hp])
  have hqi : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hq' : (2 : ℝ) ^ q⁻¹ ≤ 1 + q⁻¹ := htwo (by positivity) hqi
  have hq2 : (2 : ℝ) ^ q⁻¹ ≤ 2 := hq'.trans (by linarith)
  have hpq : 1 + q⁻¹ ≤ 1 + p / q := by
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.2 hq₀]
  have he := Real.exp_one_lt_d9
  have hr : 0 ≤ 1 + p / q := by positivity
  -- The good part: `2 ^ (1 / p) (3 · 2 ^ (1 / q) e K + L) ≤ 37 K`.
  have hgood : 2 ^ p⁻¹ * (3 * 2 ^ q⁻¹ * Real.exp 1 * K + L) ≤ 37 * K := by
    have h1 : 3 * 2 ^ q⁻¹ * Real.exp 1 * K + L ≤ 2 ^ q⁻¹ * ((3 * Real.exp 1 + 1) * K) := by
      linarith
    have h2 : 2 ^ q⁻¹ * ((3 * Real.exp 1 + 1) * K) ≤ 2 * ((3 * Real.exp 1 + 1) * K) :=
      mul_le_mul_of_nonneg_right hq2 (by positivity)
    calc 2 ^ p⁻¹ * (3 * 2 ^ q⁻¹ * Real.exp 1 * K + L)
        ≤ 2 * (2 * ((3 * Real.exp 1 + 1) * K)) :=
          mul_le_mul hp' (h1.trans h2) (by positivity) zero_le_two
      _ ≤ 37 * K := by nlinarith
  -- The variation part: `L ≤ (1 + p / q) K`.
  have hvar : L ≤ (1 + p / q) * K :=
    hLK.trans (mul_le_mul_of_nonneg_right (hq'.trans hpq) hK)
  calc 2 ^ p⁻¹ * (1 + p / q) * (3 * 2 ^ q⁻¹ * Real.exp 1 * K + L) * (p + 2) + L * (p + 1)
      = (1 + p / q) * (2 ^ p⁻¹ * (3 * 2 ^ q⁻¹ * Real.exp 1 * K + L)) * (p + 2) +
          L * (p + 1) := by ring
    _ ≤ (1 + p / q) * (37 * K) * (p + 2) + (1 + p / q) * K * (p + 1) := by
        gcongr
    _ ≤ 113 * p * (1 + p / q) * K := by nlinarith [mul_nonneg hr hK]

/-- *Extrapolation of maximal martingale transforms, normalized coefficients.* Under the hypotheses
of {name}`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le` with
$`1 \le q < \infty`, if the coefficient bound satisfies $`L \le 2^{1 / q} K`, the bound that
{name (scope := "TauCeti.Probability.Martingale.Transform.Normalization")}`TauCeti.exists_normalized_coefficients`
gives vector by vector for normalized coefficients, then for $`1 \le p < \infty`

$`\|\max_{a \le n \le b} \|T_n f\|\|_p \le 113 p (1 + p / q) K \|\max_{a \le j \le b} \|f j\|\|_p`.
-/
theorem MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] {q p : ℝ≥0∞} (hq₁ : 1 ≤ q) (hq : q ≠ ∞) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {K L : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u ℱ μ →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u b) q μ)
    (hLK : (L : ℝ) ≤ 2 ^ q.toReal⁻¹ * K)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ) (hzL : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ L * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ j] fun ω ↦ v j ω x)
    (hvL : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b)
    (ha : ∀ j ≤ a, f j =ᵐ[μ] f a) (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ) p μ ≤
      ENNReal.ofReal (113 * p.toReal * (1 + p.toReal / q.toReal)) * K *
        eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ := by
  refine (hf.eLpNorm_iSup_eNorm_martingaleTransform_le (zero_lt_one.trans_le hq₁).ne' hq hp
    hp_top hK hz hzL hv hvL hab ha hb).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal (p := K), ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact extrapolation_constant_le (by simpa using ENNReal.toReal_mono hp_top hp)
    (by simpa using ENNReal.toReal_mono hq hq₁) K.coe_nonneg L.coe_nonneg hLK

/-- *Extrapolation of the terminal transform.* Let {lean}`g` be a martingale on a cover of a
σ-finite filtration indexed by $`\mathbb{Z}` that is almost everywhere constant up to time {lean}`a`
and from time $`b \ge a` on, and let {lean}`z` and $`v(j)`, $`a < j \le b`, be random operator
coefficients whose orbits are controlled: each orbit $`\omega \mapsto z \omega x` is almost
everywhere strongly measurable, each orbit $`\omega \mapsto v j \omega x` is strongly
$`\mathcal{F} j`-measurable, and each of these orbits is almost everywhere bounded by $`L \|x\|`. If
the transforms by {lean}`v` of test martingales satisfy the weak-type bound from $`H^r` to
$`L^{r, \infty}` with a constant {lean}`K`, where $`1 \le r < \infty` and $`L \le 2^{1 / r} K`, then
for $`1 < p < \infty` the transform $`T_b g = z(g(a)) + \sum_{a < j \le b} v(j)(g(j) - g(j - 1))`
satisfies $`\|T_b g\|_p \le 113 p (1 + p / r) p' K \|g_b\|_p`, where $`p' = p / (p - 1)`. This
combines {name}`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le` with
Doob's inequality {name}`TauCeti.MartingaleOnCover.eLpNorm_biSup_eNorm_le`. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] {g : ℤ → Ω → E} (hg : MartingaleOnCover g ℱ μ) {L : ℝ≥0}
    {r : ℝ} (hr : 1 ≤ r) {K : ℝ≥0} (hLK : (L : ℝ) ≤ 2 ^ r⁻¹ * K)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u ℱ μ →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) (.ofReal r) μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) (.ofReal r) ∞ μ ≤
        K * eLpNorm (runningMax u b) (.ofReal r) μ)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ) (hzL : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ L * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ j] fun ω ↦ v j ω x)
    (hvL : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖)
    (hab : a ≤ b) (ha : ∀ j ≤ a, g j =ᵐ[μ] g a) (hb : ∀ j, b ≤ j → g j =ᵐ[μ] g b) {p : ℝ}
    (hp : 1 < p) :
    eLpNorm (martingaleTransform z v a g b) (.ofReal p) μ ≤
      ENNReal.ofReal (113 * p * (1 + p / r) * (p / (p - 1))) * K * eLpNorm (g b) (.ofReal p) μ := by
  have hgm (j : ℤ) : StronglyMeasurable (g j) := (hg.stronglyAdapted j).mono (ℱ.le j)
  have hm : AEStronglyMeasurable (martingaleTransform z v a g b) μ :=
    (hgm a).aestronglyMeasurable.martingaleTransform
      (fun j _ ↦ (hgm j).aestronglyMeasurable) hz
      fun j hj x ↦ ((hv j hj x).mono (ℱ.le j)).aestronglyMeasurable
  have hext := hg.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le (L := L) (q := .ofReal r)
    (p := .ofReal p) (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top
    (ENNReal.one_le_ofReal.2 hp.le) ENNReal.ofReal_ne_top hK
    (by rwa [ENNReal.toReal_ofReal (by linarith)]) hz hzL hv hvL hab ha hb
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at hext
  calc _ ≤ eLpNorm (fun ω ↦ ⨆ m ∈ Icc a b, ‖martingaleTransform z v a g m ω‖ₑ) (.ofReal p) μ :=
        eLpNorm_mono_eNorm hm fun ω ↦ by
          rw [eNorm_eq_self]
          exact le_iSup₂_of_le b (right_mem_Icc.2 hab) le_rfl
    _ ≤ ENNReal.ofReal (113 * p * (1 + p / r)) * K *
          eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) (.ofReal p) μ := hext
    _ ≤ ENNReal.ofReal (113 * p * (1 + p / r)) * K *
          (ENNReal.ofReal (p / (p - 1)) * eLpNorm (g b) (.ofReal p) μ) := by
        gcongr
        refine le_trans (eLpNorm_mono_eNorm ?_ fun ω ↦ ?_) (hg.eLpNorm_biSup_eNorm_le hp)
        · exact (Measurable.biSup _ (Icc a b).countable_toSet fun j _ ↦
            (hgm j).eNorm).aestronglyMeasurable
        · simp only [eNorm_eq_self]
          exact biSup_mono fun j hj ↦ (mem_Icc.1 hj).2
    _ = _ := by
        rw [ENNReal.ofReal_mul (p := 113 * p * (1 + p / r)) (q := p / (p - 1)) (by positivity)]
        ring

end TauCeti
