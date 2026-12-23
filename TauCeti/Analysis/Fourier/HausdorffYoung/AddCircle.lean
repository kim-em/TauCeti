/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hausdorff–Young inequality for Fourier series

On the circle {name}`AddCircle` of period $`T` with its normalized Haar measure, the Fourier
coefficients $`\hat{f}(n) = \int e_{-n} f` and the Fourier series $`\sum c(n) e_n` exchange $`L^p`
and $`\mathcal{l}^{p'}`, for $`1 \le p \le 2` and the conjugate exponent $`p'`
($`1 / p + 1 / p' = 1`). Sequences on $`\mathbb{Z}` are measured by the $`L^p` seminorms of the
counting measure, which are the $`\mathcal{l}^p` norms
({name}`MeasureTheory.eLpNorm_count_eq_tsum`).

* *Hausdorff's inequality* $`\|\hat{f}\|_{\mathcal{l}^{p'}(\mathbb{Z})} \le \|f\|_{L^p}`
  ({forward}`TauCeti.eLpNorm_fourierCoeff_le`). No hypothesis on $`f` is needed: a function that is
  not integrable has all Fourier coefficients $`0`. In particular the Fourier coefficients of
  $`f \in L^p` lie in $`\mathcal{l}^{p'}` ({forward}`MeasureTheory.MemLp.memℓp_fourierCoeff`).
* *Young's inequality* $`\|\sum c(n) e_n\|_{L^{p'}} \le \|c\|_{\mathcal{l}^p(\mathbb{Z})}`: for
  trigonometric polynomials ({forward}`TauCeti.eLpNorm_sum_fourier_smul_le`), and, for every
  $`c \in \mathcal{l}^p(\mathbb{Z})`, the sum in $`L^2` of the Fourier series is a function with
  Fourier coefficients $`c` and $`L^{p'}` norm at most $`\|c\|_{\mathcal{l}^p}`
  ({forward}`Memℓp.exists_memLp_and_fourierCoeff_eq_and_eLpNorm_le`).

At $`p = 2` both are Parseval's identity, which in this normalization reads
$`\|\hat{f}\|_{\mathcal{l}^2(\mathbb{Z})} = \|f\|_{L^2}`
({name}`MeasureTheory.MemLp.eLpNorm_fourierCoeff_two_eq`); at $`p = 1` they are the trivial bounds
$`\|\hat{f}\|_{\mathcal{l}^{\infty}} \le \|f\|_{L^1}` ({name}`TauCeti.eLpNorm_fourierCoeff_top_le`)
and $`\|\sum c(n) e_n\|_{L^{\infty}} \le \|c\|_{\mathcal{l}^1}`
({name}`TauCeti.eLpNorm_sum_fourier_smul_top_le`), since $`|e_n| = 1`.

## The argument

Both inequalities interpolate these endpoints by the Riesz–Thorin theorem between the bounds
$`L^1 \to L^{\infty}` and $`L^2 \to L^2`
({name}`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le`), which is stated for linear maps on
simple functions. For Hausdorff's inequality the map sends a simple function on the circle to its
Fourier coefficients; the Haar measure is finite, so simple functions are integrable and the
coefficients are linear on them. An integrable $`f` is the limit in $`L^1` of simple functions
$`g_n` with $`\|g_n\|_p \to \|f\|_p`; the $`L^1` convergence makes $`\hat{g}_n \to \hat{f}` at every
frequency, by the $`\mathcal{l}^{\infty}` bound, and Fatou's lemma for the $`\mathcal{l}^{p'}` norms
passes the inequality to the limit ({name}`MeasureTheory.MemLp.eLpNorm_le_of_forall_simpleFunc`).
This is the argument for the Fourier integral on a Euclidean space
({name (scope := "TauCeti.Analysis.Fourier.HausdorffYoung")}`MeasureTheory.Integrable.eLpNorm_fourier_le`),
with the counting measure on the frequency side.

For Young's inequality the map sends a simple sequence $`c` to the trigonometric polynomial
$`\sum_{n \in s} c n e_n` over a fixed finite set $`s`; its Fourier coefficients are those of $`c`
on $`s` ({name}`TauCeti.fourierCoeff_sum_fourier_smul`), so Parseval's identity gives the $`L^2`
bound. A sequence $`c \in \mathcal{l}^p(\mathbb{Z})` lies in $`\mathcal{l}^2(\mathbb{Z})`, so it is
the coefficient sequence of an $`L^2` function $`F`, whose Fourier series converges to $`F` in
$`L^2`. Along a sequence of partial sums the convergence holds almost everywhere, and Fatou's lemma
passes the inequality for the partial sums to $`F`.

## References

* F. Hausdorff, _Eine Ausdehnung des Parsevalschen Satzes über Fourierreihen_, Math. Z. 16
  (1923).
* W. H. Young, *On the determination of the summability of a function by means of its Fourier
  constants*, Proc. London Math. Soc. 12 (1913).
* Y. Katznelson, _An Introduction to Harmonic Analysis_, 3rd ed., Chapter IV, §2.
* A. Zygmund, _Trigonometric Series_, Chapter XII, §2.
* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Theorem 1.3.4 (Riesz–Thorin).
-/

public section

open MeasureTheory Filter Topology Set AddCircle
open scoped ENNReal NNReal

variable {T : ℝ} [Fact (0 < T)]

namespace TauCeti.HausdorffYoung

/-- The Fourier coefficients of simple functions on the circle, as a linear map into
almost-everywhere classes of sequences for the counting measure. It is the operator to which
Riesz–Thorin is applied. -/
private noncomputable def fourierCoeffSimpleFunc :
    SimpleFunc (AddCircle T) ℂ →ₗ[ℂ] (ℤ →ₘ[Measure.count] ℂ) where
  toFun g := AEEqFun.mk (AddCircle.fourierCoeff g) .of_discrete
  map_add' g h := by
    rw [AEEqFun.mk_add_mk, FunLike.coe_add,
      AddCircle.fourierCoeff_add (SimpleFunc.integrable_of_isFiniteMeasure g)
        (SimpleFunc.integrable_of_isFiniteMeasure h)]
  map_smul' c g := by
    rw [AEEqFun.smul_mk, FunLike.coe_smul]
    congr 1
    exact funext (AddCircle.fourierCoeff_const_smul g c)

/-- The norms of {name}`fourierCoeffSimpleFunc` are those of the Fourier coefficients. -/
private theorem eLpNorm_fourierCoeffSimpleFunc (g : SimpleFunc (AddCircle T) ℂ) (q : ℝ≥0∞) :
    eLpNorm (fourierCoeffSimpleFunc g) q Measure.count = eLpNorm (AddCircle.fourierCoeff g) q
        Measure.count :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

/-- The Hausdorff–Young inequality for simple functions on the circle. -/
private theorem eLpNorm_fourierCoeff_simpleFunc_le (g : SimpleFunc (AddCircle T) ℂ) {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (AddCircle.fourierCoeff g) p.conjExponent Measure.count ≤ eLpNorm g p haarAddCircle :=
        by
  have : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le (μ := haarAddCircle)
    (p := p) (q := p.conjExponent) (T := fourierCoeffSimpleFunc) (M₀ := 1) (M₁ := 1)
    (fun g' ↦ ?_) (fun g' ↦ ?_)
    (ENNReal.two_le_conjExponent hp₂) g
  · simpa [eLpNorm_fourierCoeffSimpleFunc] using key
  · rw [eLpNorm_fourierCoeffSimpleFunc, ENNReal.coe_one, one_mul]
    exact eLpNorm_fourierCoeff_top_le _
  · rw [eLpNorm_fourierCoeffSimpleFunc, ENNReal.coe_one, one_mul,
      MemLp.eLpNorm_fourierCoeff_two_eq (SimpleFunc.memLp_of_isFiniteMeasure g' 2 haarAddCircle)]

end TauCeti.HausdorffYoung

namespace TauCeti

open HausdorffYoung in
/-- *The Hausdorff–Young inequality for Fourier series.* For $`1 \le p \le 2` the Fourier
coefficients of a function {lean}`f` on the circle satisfy
$`\|\hat{f}\|_{\mathcal{l}^{p'}(\mathbb{Z})} \le \|f\|_{L^p}`, where $`p'` = {lean}`p.conjExponent`
is the conjugate exponent and $`\mathcal{l}^{p'}(\mathbb{Z})` carries the counting measure. -/
theorem eLpNorm_fourierCoeff_le (f : AddCircle T → ℂ) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (AddCircle.fourierCoeff f) p.conjExponent Measure.count ≤ eLpNorm f p haarAddCircle :=
        by
  by_cases hf : Integrable f haarAddCircle
  swap
  · rw [fourierCoeff_eq_zero_of_not_integrable hf, eLpNorm_zero]
    exact bot_le
  -- Approximate `f` by simple functions; the `L¹` convergence makes the Fourier coefficients
  -- converge at every frequency, by the `ℓ^∞` bound.
  simpa using (memLp_one_iff_integrable.2 hf).eLpNorm_le_of_forall_simpleFunc
    ENNReal.one_ne_top (C := 1)
    (fun g _ ↦ by simpa using eLpNorm_fourierCoeff_simpleFunc_le g hp₁ hp₂)
    fun g hg hg₁ ↦ ae_of_all _ fun k ↦ by
      rw [tendsto_iff_edist_tendsto_0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg₁ (fun _ ↦ bot_le)
        fun n ↦ ?_
      rw [eDist_eq_eNorm_sub, ← fourierCoeff_sub (memLp_one_iff_integrable.1 (hg n)) hf]
      exact eNorm_fourierCoeff_le_eLpNorm_one _ k

end TauCeti

namespace MeasureTheory.MemLp

/-- For $`1 \le p \le 2` the Fourier coefficients of a function in $`L^p` of the circle lie in
$`\mathcal{l}^{p'}(\mathbb{Z})`, where $`p'` = {lean}`p.conjExponent` is the conjugate exponent. -/
theorem memℓp_fourierCoeff {f : AddCircle T → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p AddCircle.haarAddCircle)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) : Memℓp (AddCircle.fourierCoeff f) p.conjExponent :=
  (memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans (ENNReal.one_lt_conjExponent
    (hp₂.trans_lt ENNReal.ofNat_lt_top).ne)).ne').2
    ((TauCeti.eLpNorm_fourierCoeff_le f hp₁ hp₂).trans_lt hf.eLpNorm_lt_top)

end MeasureTheory.MemLp

/-! ### Young's inequality: from $`\mathcal{l}^p(\mathbb{Z})` to $`L^{p'}` -/

namespace TauCeti.HausdorffYoung

/-- The trigonometric polynomials $`\sum_{n \in s} c n e_n` with coefficients a simple function
$`c`, as a linear map into almost-everywhere classes on the circle. It is the operator to which
Riesz–Thorin is applied. -/
private noncomputable def fourierSumSimpleFunc (s : Finset ℤ) :
    SimpleFunc ℤ ℂ →ₗ[ℂ] (AddCircle T →ₘ[haarAddCircle] ℂ) where
  toFun c := AEEqFun.mk (fun x ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
    (continuous_sum_fourier_smul s c).aestronglyMeasurable
  map_add' c d := by
    rw [AEEqFun.mk_add_mk]
    congr 1
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    rw [AEEqFun.smul_mk]
    congr 1
    ext x
    simp [Finset.mul_sum, mul_left_comm]

/-- The norms of {name}`fourierSumSimpleFunc` are those of the trigonometric polynomials. -/
private theorem eLpNorm_fourierSumSimpleFunc (s : Finset ℤ) (c : SimpleFunc ℤ ℂ) (q : ℝ≥0∞) :
    eLpNorm (fourierSumSimpleFunc (T := T) s c) q haarAddCircle =
      eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) q haarAddCircle :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

end TauCeti.HausdorffYoung

namespace TauCeti

open HausdorffYoung in
/-- *Young's inequality for trigonometric polynomials.* For $`1 \le p \le 2` and every finite set
$`s \subseteq \mathbb{Z}`,
$`\|\sum_{n \in s} c(n) e_n\|_{L^{p'}} \le \|c\|_{\mathcal{l}^p(\mathbb{Z})}`, where $`p'` =
{lean}`p.conjExponent` is the conjugate exponent and $`\mathcal{l}^p(\mathbb{Z})` carries the
counting measure. -/
theorem eLpNorm_sum_fourier_smul_le (s : Finset ℤ) (c : ℤ → ℂ) {p : ℝ≥0∞} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ 2) :
    eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s,
        AddCircle.fourier n x • c n) p.conjExponent haarAddCircle ≤
      eLpNorm c p Measure.count := by
  have : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le (μ := Measure.count)
    (p := p) (q := p.conjExponent) (T := fourierSumSimpleFunc (T := T) s) (M₀ := 1) (M₁ := 1)
    (fun d ↦ ?_) (fun d ↦ ?_)
    (ENNReal.two_le_conjExponent hp₂) (SimpleFunc.finsetIndicator s c)
  · -- The polynomial with coefficients `c` on `s` and `0` elsewhere is the same polynomial.
    have hsum : (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • (s : Set ℤ).indicator c n) =
        fun x ↦ ∑ n ∈ s, AddCircle.fourier n x • c n :=
      funext fun x ↦ Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    rw [eLpNorm_fourierSumSimpleFunc, SimpleFunc.coe_finsetIndicator, hsum] at key
    simp only [NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul] at key
    exact key.trans (eLpNorm_indicator_le _ MeasurableSet.of_discrete.nullMeasurableSet)
  · rw [eLpNorm_fourierSumSimpleFunc, ENNReal.coe_one, one_mul]
    exact eLpNorm_sum_fourier_smul_top_le s d
  · -- Parseval's identity, since the coefficients of the polynomial are `d` on `s`.
    have h₂ := MemLp.eLpNorm_fourierCoeff_two_eq
      (ContinuousMap.memLp (haarAddCircle (T := T)) ℂ ⟨_, continuous_sum_fourier_smul s d⟩)
    rw [ContinuousMap.coe_mk, fourierCoeff_sum_fourier_smul] at h₂
    rw [eLpNorm_fourierSumSimpleFunc, ENNReal.coe_one, one_mul, ← h₂]
    exact eLpNorm_indicator_le _ MeasurableSet.of_discrete.nullMeasurableSet

end TauCeti

namespace Memℓp

/-- *The Hausdorff–Young inequality for Fourier series, in Young's form.* For $`1 \le p \le 2`,
every sequence $`c \in \mathcal{l}^p(\mathbb{Z})` is the sequence of Fourier coefficients of a
function $`f` on the circle, square integrable, with
$`\|f\|_{L^{p'}} \le \|c\|_{\mathcal{l}^p(\mathbb{Z})}`, where $`p'` = {lean}`p.conjExponent` is the
conjugate exponent and $`\mathcal{l}^p(\mathbb{Z})` carries the counting measure. The function $`f`
is the sum in $`L^2` of the Fourier series $`\sum c(n) e_n`. -/
theorem exists_memLp_and_fourierCoeff_eq_and_eLpNorm_le {c : ℤ → ℂ} {p : ℝ≥0∞} (hc : Memℓp c p)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ f : AddCircle T → ℂ, MemLp f 2 haarAddCircle ∧ AddCircle.fourierCoeff f = c ∧
      eLpNorm f p.conjExponent haarAddCircle ≤ eLpNorm c p Measure.count := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  -- The `L²` function `F` with Fourier coefficients `c`.
  set F : Lp ℂ 2 (haarAddCircle (T := T)) := AddCircle.fourierBasis.repr.symm ⟨c,
      hc.of_exponent_ge hp₂⟩
  have hF : AddCircle.fourierCoeff F = c := funext fun n ↦ by
    rw [← AddCircle.fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  refine ⟨F, Lp.memLp F, hF, ?_⟩
  -- The partial sums `G s` of its Fourier series converge to `F` in `L²`.
  set G : Finset ℤ → AddCircle T → ℂ := fun s x ↦ ∑ n ∈ s, AddCircle.fourier n x • c n
  have hG (s : Finset ℤ) :
      ⇑(∑ n ∈ s, AddCircle.fourierCoeff F n • AddCircle.fourierLp 2 n) =ᵐ[haarAddCircle] G s := by
    filter_upwards [Lp.coeFn_finsetSum s fun n ↦ AddCircle.fourierCoeff F n • AddCircle.fourierLp
        (T := T) 2 n,
      ae_all_iff.2 fun n : ℤ ↦ Lp.coeFn_smul (AddCircle.fourierCoeff F n) (AddCircle.fourierLp (T
          := T) 2 n),
      ae_all_iff.2 fun n : ℤ ↦ AddCircle.coeFn_fourierLp (T := T) 2 n] with x hx hsmul hfour
    rw [hx, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hsmul n, Pi.smul_apply, hfour n, hF, smul_eq_mul, smul_eq_mul, mul_comm]
  have hL2 : Tendsto (fun s ↦ eLpNorm (G s - ⇑F) 2 haarAddCircle) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ F).1 (AddCircle.hasSum_fourier_series_L2 F)).congr fun s
        ↦
      eLpNorm_congr_ae ((hG s).sub (ae_eq_refl _))
  -- Along a sequence of partial sums the convergence is almost everywhere; conclude by Fatou's
  -- lemma and Young's inequality for the partial sums.
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2).exists_seq_tendsto_ae'
  calc eLpNorm F p.conjExponent haarAddCircle
      ≤ atTop.liminf fun k ↦ eLpNorm (G (ns k)) p.conjExponent haarAddCircle :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun k ↦ (TauCeti.continuous_sum_fourier_smul (ns k) c).aestronglyMeasurable) _
          (Lp.aestronglyMeasurable F) hns
    _ ≤ atTop.liminf fun _ ↦ eLpNorm c p Measure.count :=
        liminf_le_liminf (Eventually.of_forall fun k ↦
          TauCeti.eLpNorm_sum_fourier_smul_le (ns k) c hp₁ hp₂)
    _ = eLpNorm c p Measure.count := liminf_const _

end Memℓp
