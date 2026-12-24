/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.UniformlyLocal.Basic
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.BumpFunction.Translates
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of chart in the semiclassical Sobolev norms

Let $`E` be a finite-dimensional real inner product space and $`h > 0` a length scale. The
semiclassical Sobolev norm $`\|f\|_{k,h} = h^{-n/2} \sum_{i \le k} h^i \|D^i f\|_2`
({name}`TauCeti.semiclassicalSobolevNorm`) measures the derivatives of $`f` in units of $`h`. This
file proves that it is stable under changes of chart *with constants independent of $`h`*, provided
the chart is controlled at the same scale.

A _chart at scale $`h`_ is a $`C^k` injective map $`\Phi : E \to E` with

* $`h^{i-1} \|D^i \Phi(x)\| \le L` for $`1 \le i \le k` and every $`x`, and
* $`c \le |\det D\Phi(x)|` for every $`x`, with $`c > 0`.

The first condition says that $`x \mapsto h^{-1} \cdot \Phi (h \cdot x)`, the chart read in
coordinates in which the scale $`h` has unit size, has derivatives of orders $`1` through $`k`
bounded by $`L`. It allows charts that vary on the scale $`h`, such as
$`x \mapsto h \cdot \psi (h^{-1} \cdot x)` for a fixed $`\psi` with bounded derivatives, and, when
$`h \le 1`, it holds for every fixed chart with bounded derivatives. For such a chart and $`f` of
class $`C^k` with square-integrable derivatives through order $`k`:

* the derivatives of $`f \circ \Phi` through order $`k` are square integrable; for a chart with
  unweighted bounds $`\|D^i \Phi\| \le L` this is {forward}`TauCeti.memLp_iteratedFDeriv_comp`;
* $`\|f \circ \Phi\|_{k,h} \le K \|f\|_{k,h}`, where
  {forward_lean}`K = TauCeti.Wkp.compLBound 2 k L c` depends only on $`k`, $`L` and $`c`
  ({forward}`TauCeti.semiclassicalSobolevNorm_comp_le`), the constant of the unscaled change of
  variables in $`W^{k,2}` ({name}`TauCeti.Wkp.compL`);
* the same holds for a fixed chart with $`\|D^i \Phi\| \le L` when $`h \le 1`
  ({forward}`TauCeti.semiclassicalSobolevNorm_comp_le_of_le_one`);
* if $`\Phi` has a right inverse $`\Psi` that is also a chart at scale $`h`, with constants $`L'`
  and $`c'`, the two norms are equivalent: $`\|f\|_{k,h} \le K' \|f \circ \Phi\|_{k,h}` with
  {forward_lean}`K' = TauCeti.Wkp.compLBound 2 k L' c'`
  ({forward}`TauCeti.semiclassicalSobolevNorm_le_mul_semiclassicalSobolevNorm_comp`).

These are the norm-transfer estimates needed to patch the local semiclassical norms of a manifold
from bounded-overlap charts at scale $`h`, with comparison constants that do not degenerate as
$`h \to 0`.

*The uniformly local norms.* The uniformly local norm
$`\|f\|_{k,h,\eta} = \sup_x \|\eta (h^{-1} \cdot (\cdot - x)) f\|_{k,h}`
({name}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm`) localizes $`f` about every centre $`x`. A
chart moves these centres: the localization of $`f \circ \Phi` about $`x` is $`g \cdot f` read
through $`\Phi`, where $`g = \eta (h^{-1} \cdot (\Psi \cdot - x))` is the cutoff read through the
inverse chart $`\Psi`. If $`\Psi` is also controlled at scale $`h`, with
$`h^{i - 1} \|D^i \Psi\| \le L'`, then $`g` has the semiclassical bounds
$`h^i \|D^i g\| \le \max(1, L')^i \cdot \#\{\text{ordered partitions of } i\} \cdot A` whenever
$`\|D^i \eta\| \le A` ({name}`TauCeti.pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub`,
{name}`ContDiffAt.pow_mul_norm_iteratedFDeriv_comp_le`). If $`\eta` is supported in the ball of
radius $`R`, then $`g` is supported in the ball of radius $`L h R` about $`\Phi x`, since
$`\|D\Phi\| \le L`. So for a cutoff $`\chi` equal to one on the ball of radius $`L R`, $`g \cdot f`
is $`g` times the localization of $`f` about $`\Phi x` by $`\chi`. Multiplication by $`g` and the
change of chart are bounded on the semiclassical norm, so

$`\|f \circ \Phi\|_{k,h,\eta} \le K \|f\|_{k,h,\chi}`

with {forward_lean}`K = TauCeti.uniformlyLocalCompBound k L L' c A` depending only on $`k`, $`L`,
$`L'`, $`c` and $`A` ({forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_comp_le`), for
functions with values in any real normed space. For $`2k > n` and real-valued functions the
uniformly local norms of all nonzero compactly supported cutoffs are equivalent, so the same cutoff
can be used on both sides: $`\|f \circ \Phi\|_{k,h,\eta} \le C \|f\|_{k,h,\eta}`, where $`C` depends
only on $`\eta`, $`k`, $`L`, $`L'` and $`c`
({forward}`TauCeti.exists_uniformlyLocalSemiclassicalSobolevNorm_comp_le`). If instead the inverse
chart satisfies $`c' \le |\det D\Psi|` for some $`c' > 0`, then
$`\|f\|_{k,h,\eta} \le C' \|f \circ \Phi\|_{k,h,\eta}`, where $`C'` depends only on $`\eta`, $`k`,
$`L`, $`L'` and $`c'`
({forward}`TauCeti.exists_uniformlyLocalSemiclassicalSobolevNorm_le_mul_comp`). Neither constant
depends on $`h` or on the particular charts $`\Phi` and $`\Psi`.

The proof differentiates $`f \circ \Phi` by Faà di Bruno's formula. Weighted by the scale, the
$`i`-th derivative obeys
$`h^i \|D^i (f \circ \Phi)(x)\| \le \max(1, L)^i \sum_\pi h^{|\pi|} \|D^{|\pi|} f(\Phi(x))\|`, the
sum running over the ordered partitions $`\pi` of $`i`
({name}`ContDiffAt.pow_mul_norm_iteratedFDeriv_comp_le_sum`), since the block sizes of $`\pi` add up
to $`i`. Each term is then pulled back in $`L^2` by the change of variables formula, which costs the
factor $`c^{-1/2}`
({name}`TauCeti.Wkp.IsChangeOfVariables.ofReal_pow_mul_eLpNorm_iteratedFDeriv_comp_le`), and is
bounded by the whole sum $`\sum_{j \le k} h^j \|D^j f\|_2`
({name}`TauCeti.Wkp.IsChangeOfVariables.ofReal_pow_mul_eLpNorm_iteratedFDeriv_comp_le_of_le`).

## References

* M. Zworski, _Semiclassical Analysis_, Graduate Studies in Mathematics 138, American
  Mathematical Society, 2012 (semiclassical Sobolev spaces and their invariance under changes of
  coordinates).
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open MeasureTheory Module Function TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {h L c : ℝ} {f : E → F} {Φ : E → E}

/-- The derivatives of order $`i \le k` of $`f \circ \Phi`, for a chart {lean}`Φ` at scale
{lean}`h`, are square integrable, and $`h^i \|D^i (f \circ \Phi)\|_2` is bounded by
$`\max(1, L)^i \cdot \#\{\text{ordered partitions of } i\} \cdot c^{-1/2} \sum_{j \le k} h^j \|D^j f\|_2`.
-/
private theorem memLp_and_pow_mul_lpNorm_iteratedFDeriv_comp_le (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hΦ : ContDiff ℝ k Φ)
    (hΦd : Differentiable ℝ Φ) (hinj : Injective Φ) (hh : 0 < h)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x, c ≤ |(fderiv ℝ Φ x).det|) {i : ℕ} (hi : i ≤ k) :
    MemLp (iteratedFDeriv ℝ i (f ∘ Φ)) 2 ∧
      h ^ i * lpNorm (iteratedFDeriv ℝ i (f ∘ Φ)) 2 volume ≤
        max 1 L ^ i * Fintype.card (OrderedFinpartition i) * c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal *
          ∑ j ∈ Finset.range (k + 1), h ^ j * lpNorm (iteratedFDeriv ℝ j f) 2 volume := by
  -- `Φ` is a change of variables of order `0` of the whole space.
  have hcv : Wkp.IsChangeOfVariables 0 ⊤ ⊤ Φ 0 c :=
    { contDiffOn := contDiffOn_zero.2 hΦd.continuous.continuousOn
      differentiableOn := hΦd.differentiableOn
      injOn := hinj.injOn
      mapsTo := Set.mapsTo_univ _ _
      norm_iteratedFDeriv_le := fun _ h1 h0 ↦ by omega
      pos := hc
      le_abs_det := fun x _ ↦ hdet x }
  have hS : 0 ≤ ∑ j ∈ Finset.range (k + 1), h ^ j * lpNorm (iteratedFDeriv ℝ j f) 2 volume :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hh.le j) lpNorm_nonneg
  -- Each weighted derivative `hʲ ‖Dʲ f‖₂` with `j ≤ i` is one term of the sum.
  have hle := hcv.ofReal_pow_mul_eLpNorm_iteratedFDeriv_comp_le_of_le (mu := volume) (p := 2)
    hΦ.contDiffOn hh.le (fun j hj1 hjk x _ ↦ hL j hj1 hjk x) hf.contDiffOn hi
    (fun j hj ↦ by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact hfm j (hj.trans hi))
    (fun j hj ↦ by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact Finset.single_le_sum (f := fun j ↦ h ^ j * lpNorm (iteratedFDeriv ℝ j f) 2 volume)
        (fun j _ ↦ mul_nonneg (pow_nonneg hh.le j) lpNorm_nonneg)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (hj.trans hi))))
  simp only [Opens.coe_top, Measure.restrict_univ] at hle
  have hfin : eLpNorm (iteratedFDeriv ℝ i (f ∘ Φ)) 2 volume < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt ENNReal.ofReal_lt_top).ne
      (ENNReal.ofReal_pos.2 (pow_pos hh i)).ne'
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hfin, ?_⟩
  rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (pow_nonneg hh.le i), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hS) hle

/-- *Pullbacks along charts stay square integrable.* Let $`\Phi : E \to E` be $`C^k`, differentiable
and injective, with derivatives of orders $`1` through {lean}`k` bounded by {lean}`L` and Jacobian
determinant at least $`c > 0`. If {lean}`f` is $`C^k` with square-integrable derivatives through
order {lean}`k`, then $`D^i (f \circ \Phi)` is square integrable for each $`i \le k`. -/
theorem memLp_iteratedFDeriv_comp (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hΦ : ContDiff ℝ k Φ)
    (hΦd : Differentiable ℝ Φ) (hinj : Injective Φ)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x, c ≤ |(fderiv ℝ Φ x).det|) {i : ℕ} (hi : i ≤ k) :
    MemLp (iteratedFDeriv ℝ i (f ∘ Φ)) 2 :=
  (memLp_and_pow_mul_lpNorm_iteratedFDeriv_comp_le hf hfm hΦ hΦd hinj one_pos
    (by simpa using hL) hc hdet hi).1

/-- *Change of chart in the semiclassical norm.* Let $`h > 0` and let $`\Phi : E \to E` be a chart
at scale {lean}`h`: $`C^k`, differentiable and injective, with $`h^{i-1} \|D^i \Phi(x)\| \le L` for
$`1 \le i \le k` and Jacobian determinant at least $`c > 0`. For {lean}`f` of class $`C^k` with
square-integrable derivatives through order {lean}`k`, $`\|f \circ \Phi\|_{k,h} \le K \|f\|_{k,h}`
with {forward_lean}`K = TauCeti.Wkp.compLBound 2 k L c`, a constant depending only on {lean}`k`,
{lean}`L` and {lean}`c`, not on {lean}`h`. -/
theorem semiclassicalSobolevNorm_comp_le (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hΦ : ContDiff ℝ k Φ)
    (hΦd : Differentiable ℝ Φ) (hinj : Injective Φ) (hh : 0 < h)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x, c ≤ |(fderiv ℝ Φ x).det|) :
    semiclassicalSobolevNorm k h (f ∘ Φ) ≤
      Wkp.compLBound 2 k L c * semiclassicalSobolevNorm k h f := by
  rw [semiclassicalSobolevNorm_def, semiclassicalSobolevNorm_def, Wkp.compLBound_def,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh.le _)
  calc ∑ i ∈ Finset.range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i (f ∘ Φ)) 2 volume
      ≤ ∑ i ∈ Finset.range (k + 1),
          max 1 L ^ i * Fintype.card (OrderedFinpartition i) * c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal *
            ∑ j ∈ Finset.range (k + 1), h ^ j * lpNorm (iteratedFDeriv ℝ j f) 2 volume :=
        Finset.sum_le_sum fun i hi ↦ (memLp_and_pow_mul_lpNorm_iteratedFDeriv_comp_le hf hfm hΦ
          hΦd hinj hh hL hc hdet (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm (∑ i ∈ _, _)]

/-- *Change of a fixed chart in the semiclassical norm.* For $`0 < h \le 1` and a $`C^k`,
differentiable, injective $`\Phi : E \to E` with derivatives of orders $`1` through {lean}`k`
bounded by {lean}`L` and Jacobian determinant at least $`c > 0`,
$`\|f \circ \Phi\|_{k,h} \le K \|f\|_{k,h}` with {forward_lean}`K = TauCeti.Wkp.compLBound 2 k L c`,
uniformly in {lean}`h`. -/
theorem semiclassicalSobolevNorm_comp_le_of_le_one (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hΦ : ContDiff ℝ k Φ)
    (hΦd : Differentiable ℝ Φ) (hinj : Injective Φ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x, c ≤ |(fderiv ℝ Φ x).det|) :
    semiclassicalSobolevNorm k h (f ∘ Φ) ≤
      Wkp.compLBound 2 k L c * semiclassicalSobolevNorm k h f :=
  semiclassicalSobolevNorm_comp_le hf hfm hΦ hΦd hinj hh
    (fun i hi1 hik x ↦ (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ hh.le hh1)).trans (hL i hi1 hik x)) hc hdet

/-- *Equivalence of the semiclassical norms under a change of chart.* If {lean}`Φ` is a chart at
scale {lean}`h` as in {name}`TauCeti.semiclassicalSobolevNorm_comp_le`, and {lean}`Ψ` is a right
inverse of {lean}`Φ` ({lean}`∀ y, Φ (Ψ y) = y`) which is itself a chart at scale {lean}`h`, with
constants {lean}`L'` and {lean}`c'`, then $`\|f\|_{k,h} \le K' \|f \circ \Phi\|_{k,h}` with
{forward_lean}`K' = TauCeti.Wkp.compLBound 2 k L' c'`. Together with
{name}`TauCeti.semiclassicalSobolevNorm_comp_le`, the norms of {lean}`f` and $`f \circ \Phi` are
equivalent with constants independent of {lean}`h`. -/
theorem semiclassicalSobolevNorm_le_mul_semiclassicalSobolevNorm_comp {Ψ : E → E} {L' c' : ℝ}
    (hf : ContDiff ℝ k f) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2)
    (hΦ : ContDiff ℝ k Φ) (hΦd : Differentiable ℝ Φ) (hinj : Injective Φ) (hh : 0 < h)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x, c ≤ |(fderiv ℝ Φ x).det|) (hΨ : ContDiff ℝ k Ψ) (hΨd : Differentiable ℝ Ψ)
    (hΦΨ : RightInverse Ψ Φ)
    (hL' : ∀ i, 1 ≤ i → i ≤ k → ∀ y, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Ψ y‖ ≤ L') (hc' : 0 < c')
    (hdet' : ∀ y, c' ≤ |(fderiv ℝ Ψ y).det|) :
    semiclassicalSobolevNorm k h f ≤
      Wkp.compLBound 2 k L' c' * semiclassicalSobolevNorm k h (f ∘ Φ) := by
  have hfΦ : (f ∘ Φ) ∘ Ψ = f := funext fun y ↦ congrArg f (hΦΨ y)
  have hle := semiclassicalSobolevNorm_comp_le (hf.comp hΦ)
    (fun i hi ↦ (memLp_and_pow_mul_lpNorm_iteratedFDeriv_comp_le hf hfm hΦ hΦd hinj hh hL hc
      hdet hi).1) hΨ hΨd hΦΨ.injective hh hL' hc' hdet'
  rwa [hfΦ] at hle

/-! ### Changes of chart in the uniformly local norms -/

section UniformlyLocal

variable {Ψ : E → E} {L' A R : ℝ}

/-- The constant $`K (k + 1) 2^k B` in the change of chart for the uniformly local semiclassical
Sobolev norms ({forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_comp_le`), for a chart with
constants {lean}`L` and {lean}`c` whose inverse has constant {lean}`L'`, and a cutoff whose
derivatives of order at most {lean}`k` are bounded by {lean}`A`. Here
{forward_lean}`K = TauCeti.Wkp.compLBound 2 k L c` and
$`B = A \sum_{i \le k} \max(1, L')^i \cdot \#\{\text{ordered partitions of } i\}`. -/
def uniformlyLocalCompBound (k : ℕ) (L L' c A : ℝ) : ℝ :=
  Wkp.compLBound 2 k L c * ((k + 1) * 2 ^ k * (A * ∑ i ∈ Finset.range (k + 1),
    max 1 L' ^ i * (Fintype.card (OrderedFinpartition i) : ℝ)))

/-- The formula for the constant {lean}`TauCeti.uniformlyLocalCompBound k L L' c A`. -/
theorem uniformlyLocalCompBound_def (k : ℕ) (L L' c A : ℝ) :
    uniformlyLocalCompBound k L L' c A =
      Wkp.compLBound 2 k L c * ((k + 1) * 2 ^ k * (A * ∑ i ∈ Finset.range (k + 1),
        max 1 L' ^ i * (Fintype.card (OrderedFinpartition i) : ℝ))) :=
  (rfl)

/-- The constant {lean}`TauCeti.uniformlyLocalCompBound k L L' c A` is nonnegative when $`0 < c` and
$`0 \le A`. -/
theorem uniformlyLocalCompBound_nonneg (k : ℕ) (L L' : ℝ) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    0 ≤ uniformlyLocalCompBound k L L' c A :=
  mul_nonneg (Wkp.compLBound_nonneg 2 k L hc) (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Where the cutoff {lean}`η` about {lean}`x` is nonzero, the chart {lean}`Φ` keeps the point
within $`L h R` of {lean}`Φ x`, where a cutoff {lean}`χ` equal to one on the ball of radius $`L R`
is one about {lean}`Φ x`. So the localization of $`f \circ \Phi` about {lean}`x` by {lean}`η` is the
localization of {lean}`f` about {lean}`Φ x` by {lean}`χ`, multiplied by the cutoff read through the
inverse chart, and read through {lean}`Φ`. -/
private theorem smul_comp_eq_comp {η χ : E → ℝ} (hk : 1 ≤ k) (hΦ : ContDiff ℝ k Φ)
    (hinj : Injective Φ)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    (hΦΨ : RightInverse Ψ Φ) (hηR : support η ⊆ Metric.closedBall 0 R)
    (hχ1 : Set.EqOn χ 1 (Metric.closedBall 0 (L * R))) (x : E) :
    (fun y ↦ η (h⁻¹ • (y - x)) • (f ∘ Φ) y) =
      (fun z ↦ η (h⁻¹ • (Ψ z - x)) • χ (h⁻¹ • (z - Φ x)) • f z) ∘ Φ := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by exact_mod_cast (by omega : k ≠ 0))
  have hL1 (z : E) : ‖fderiv ℝ Φ z‖ ≤ L := by simpa [norm_iteratedFDeriv_one] using hL 1 le_rfl hk z
  ext y
  simp only [Function.comp_apply, hinj (hΦΨ (Φ y))]
  by_cases hy : η (h⁻¹ • (y - x)) = 0
  · simp [hy]
  rw [hχ1 ?_, Pi.one_apply, one_smul]
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖h⁻¹ • (Φ y - Φ x)‖ = ‖h⁻¹‖ * ‖Φ y - Φ x‖ := norm_smul _ _
    _ ≤ ‖h⁻¹‖ * (L * ‖y - x‖) := by
        gcongr
        exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hΦd z)
          (fun z _ ↦ hL1 z) (Set.mem_univ x) (Set.mem_univ y)
    _ = L * ‖h⁻¹ • (y - x)‖ := by rw [norm_smul]; ring
    _ ≤ L * R := by
        gcongr
        · exact (norm_nonneg _).trans (hL1 0)
        · simpa [Metric.mem_closedBall, dist_zero_right] using hηR hy

/-- *Moving a localization through a chart.* Let $`h > 0`, $`k \ge 1`, and let $`\Phi : E \to E` be
a chart at scale {lean}`h` as in {name}`TauCeti.semiclassicalSobolevNorm_comp_le`, with constants
{lean}`L` and {lean}`c`, whose inverse {lean}`Ψ` is of class $`C^k` with
$`h^{i-1} \|D^i \Psi\| \le L'` for $`1 \le i \le k`. Let {lean}`η` be a cutoff of class $`C^k`
supported in the closed ball of radius {lean}`R`, with $`\|D^i \eta\| \le A` for $`i \le k`, and let
{lean}`χ` be a compactly supported cutoff of class $`C^k` equal to one on the closed ball of radius
$`L R`. For {lean}`f` of class $`C^k` and every centre {lean}`x`, the localization of
$`f \circ \Phi` about {lean}`x` is bounded by the localization of {lean}`f` about {lean}`Φ x`:

$`\|\eta (h^{-1} \cdot (\cdot - x)) (f \circ \Phi)\|_{k,h} \le K \|\chi (h^{-1} \cdot (\cdot - \Phi x)) f\|_{k,h}`,

where {forward_lean}`K = TauCeti.uniformlyLocalCompBound k L L' c A` depends only on {lean}`k`,
{lean}`L`, {lean}`L'`, {lean}`c` and {lean}`A`, not on {lean}`h` or {lean}`x`. -/
theorem semiclassicalSobolevNorm_smul_comp_le {η χ : E → ℝ} (hk : 1 ≤ k) (hh : 0 < h)
    (hΦ : ContDiff ℝ k Φ) (hinj : Injective Φ)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x, c ≤ |(fderiv ℝ Φ x).det|) (hΨ : ContDiff ℝ k Ψ) (hΦΨ : RightInverse Ψ Φ)
    (hL' : ∀ i, 1 ≤ i → i ≤ k → ∀ y, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Ψ y‖ ≤ L')
    (hη : ContDiff ℝ k η) (hA : ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i η y‖ ≤ A)
    (hηR : support η ⊆ Metric.closedBall 0 R) (hχ : ContDiff ℝ k χ) (hχc : HasCompactSupport χ)
    (hχ1 : Set.EqOn χ 1 (Metric.closedBall 0 (L * R))) (hf : ContDiff ℝ k f) (x : E) :
    semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • (f ∘ Φ) y) ≤
      uniformlyLocalCompBound k L L' c A *
        semiclassicalSobolevNorm k h (fun z ↦ χ (h⁻¹ • (z - Φ x)) • f z) := by
  set g : E → ℝ := fun z ↦ η (h⁻¹ • (Ψ z - x))
  set v : E → F := fun z ↦ χ (h⁻¹ • (z - Φ x)) • f z
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 k.zero_le 0)
  have hterm (i : ℕ) : 0 ≤ max 1 L' ^ i * (Fintype.card (OrderedFinpartition i) : ℝ) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) (Nat.cast_nonneg _)
  -- The cutoff read through `Ψ` has semiclassical bounds independent of `h` and `x`.
  have hB (i : ℕ) (hi : i ≤ k) (z : E) : h ^ i * ‖iteratedFDeriv ℝ i g z‖ ≤
      A * ∑ j ∈ Finset.range (k + 1),
        max 1 L' ^ j * (Fintype.card (OrderedFinpartition j) : ℝ) := by
    refine ((hη.comp_inv_smul_sub h x).contDiffAt.of_le (by exact_mod_cast hi)
      |>.pow_mul_norm_iteratedFDeriv_comp_le (hΨ.contDiffAt.of_le (by exact_mod_cast hi)) hh.le
      (fun j hj1 hji ↦ hL' j hj1 (hji.trans hi) z) fun j hj ↦
        (pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub η hh x j _).trans_le
          (hA j (hj.trans hi) _)).trans ?_
    rw [mul_comm _ A]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hterm j)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) hA0
  have hg : ContDiff ℝ k g := (hη.comp_inv_smul_sub h x).comp hΨ
  have hv : ContDiff ℝ k v := (hχ.comp_inv_smul_sub h (Φ x)).smul hf
  have hvm (i : ℕ) (hi : i ≤ k) : MemLp (iteratedFDeriv ℝ i v) 2 :=
    hv.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi)
      (hχc.comp_inv_smul_sub hh.ne' (Φ x)).smul_right
  obtain ⟨hgvm, hgv⟩ := semiclassicalSobolevNorm_smul_le_of_le_left hg hv hvm hh hB
  rw [smul_comp_eq_comp hk hΦ hinj hL hΦΨ hηR hχ1 x, uniformlyLocalCompBound_def, mul_assoc]
  exact (semiclassicalSobolevNorm_comp_le (hg.smul hv) hgvm hΦ
    (hΦ.differentiable (by exact_mod_cast (by omega : k ≠ 0))) hinj hh hL hc hdet).trans
    (mul_le_mul_of_nonneg_left hgv (Wkp.compLBound_nonneg 2 k L hc))

/-- *Change of chart in the uniformly local norm.* Let $`h > 0`, $`k \ge 1`, and let
$`\Phi : E \to E` be a chart at scale {lean}`h` as in
{name}`TauCeti.semiclassicalSobolevNorm_comp_le`, with constants {lean}`L` and {lean}`c`, whose
inverse {lean}`Ψ` is of class $`C^k` with $`h^{i-1} \|D^i \Psi\| \le L'` for $`1 \le i \le k`. Let
{lean}`η` be a cutoff of class $`C^k` supported in the closed ball of radius {lean}`R`, with
$`\|D^i \eta\| \le A` for $`i \le k`, and let {lean}`χ` be a compactly supported cutoff of class
$`C^k` equal to one on the closed ball of radius $`L R`. For {lean}`f` of class $`C^k` whose
localizations by {lean}`χ` are bounded above, the localizations of $`f \circ \Phi` by {lean}`η` are
bounded above and

$`\|f \circ \Phi\|_{k,h,\eta} \le K \|f\|_{k,h,\chi}`,

where {forward_lean}`K = TauCeti.uniformlyLocalCompBound k L L' c A` depends only on {lean}`k`,
{lean}`L`, {lean}`L'`, {lean}`c` and {lean}`A`, not on {lean}`h`. -/
theorem uniformlyLocalSemiclassicalSobolevNorm_comp_le {η χ : E → ℝ} (hk : 1 ≤ k) (hh : 0 < h)
    (hΦ : ContDiff ℝ k Φ) (hinj : Injective Φ)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x, c ≤ |(fderiv ℝ Φ x).det|) (hΨ : ContDiff ℝ k Ψ) (hΦΨ : RightInverse Ψ Φ)
    (hL' : ∀ i, 1 ≤ i → i ≤ k → ∀ y, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Ψ y‖ ≤ L')
    (hη : ContDiff ℝ k η) (hA : ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i η y‖ ≤ A)
    (hηR : support η ⊆ Metric.closedBall 0 R) (hχ : ContDiff ℝ k χ) (hχc : HasCompactSupport χ)
    (hχ1 : Set.EqOn χ 1 (Metric.closedBall 0 (L * R))) (hf : ContDiff ℝ k f)
    (hb : BddAbove (Set.range fun x ↦
      semiclassicalSobolevNorm k h fun y ↦ χ (h⁻¹ • (y - x)) • f y)) :
    BddAbove (Set.range fun x ↦
        semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • (f ∘ Φ) y) ∧
      uniformlyLocalSemiclassicalSobolevNorm k h η (f ∘ Φ) ≤
        uniformlyLocalCompBound k L L' c A * uniformlyLocalSemiclassicalSobolevNorm k h χ f := by
  have hle (x : E) := (semiclassicalSobolevNorm_smul_comp_le hk hh hΦ hinj hL hc hdet hΨ hΦΨ hL'
    hη hA hηR hχ hχc hχ1 hf x).trans (mul_le_mul_of_nonneg_left
      (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hb (Φ x))
      (uniformlyLocalCompBound_nonneg k L L' hc ((norm_nonneg _).trans (hA 0 k.zero_le 0))))
  exact ⟨⟨_, Set.forall_mem_range.2 hle⟩, uniformlyLocalSemiclassicalSobolevNorm_le hle⟩

/-- *The uniformly local norm under a change of chart, with one cutoff.* Let $`2k > \dim E`, let
$`\eta \ne 0` be a compactly supported cutoff of class $`C^k`, and let {lean}`L`, {lean}`L'` and
$`c > 0` be constants. There is a constant $`C \ge 0` such that for every $`h > 0`, every chart
$`\Phi` at scale $`h` with constants {lean}`L` and {lean}`c` (as in
{name}`TauCeti.semiclassicalSobolevNorm_comp_le`) whose inverse $`\Psi` is of class $`C^k` with
$`h^{i-1} \|D^i \Psi\| \le L'` for $`1 \le i \le k`, and every real $`f` of class $`C^k` whose
localizations by {lean}`η` are bounded above, the localizations of $`f \circ \Phi` are bounded above
and $`\|f \circ \Phi\|_{k,h,\eta} \le C \|f\|_{k,h,\eta}`. -/
theorem exists_uniformlyLocalSemiclassicalSobolevNorm_comp_le (hk : finrank ℝ E < 2 * k)
    {η : E → ℝ} (hη : ContDiff ℝ k η) (hηc : HasCompactSupport η) (hη0 : η ≠ 0) (L L' : ℝ)
    (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ Φ Ψ : E → E, ContDiff ℝ k Φ → Injective Φ →
      (∀ i, 1 ≤ i → i ≤ k → ∀ x, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) →
      (∀ x, c ≤ |(fderiv ℝ Φ x).det|) → ContDiff ℝ k Ψ → RightInverse Ψ Φ →
      (∀ i, 1 ≤ i → i ≤ k → ∀ y, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Ψ y‖ ≤ L') →
      ∀ f : E → ℝ, ContDiff ℝ k f →
        BddAbove (Set.range fun x ↦
          semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y) →
        BddAbove (Set.range fun x ↦
            semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • (f ∘ Φ) y) ∧
          uniformlyLocalSemiclassicalSobolevNorm k h η (f ∘ Φ) ≤
            C * uniformlyLocalSemiclassicalSobolevNorm k h η f := by
  obtain ⟨A, hA0, hA⟩ := hηc.exists_bound_iteratedFDeriv_of_contDiff hη
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hηc.isCompact.isBounded
  -- A smooth cutoff equal to one on the ball of radius `L R`, which contains the supports of the
  -- cutoffs read through the inverse charts.
  let χ : ContDiffBump (0 : E) :=
    ⟨max (L * R) 0 + 1, max (L * R) 0 + 2, by positivity, by linarith⟩
  have hχ1 : Set.EqOn χ 1 (Metric.closedBall 0 (L * R)) := fun y hy ↦
    χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
      (by simp only [χ]; linarith [le_max_left (L * R) 0]) hy)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_uniformlyLocalSemiclassicalSobolevNorm_le_mul hk hη hηc hη0
    χ.contDiff χ.hasCompactSupport
  have hK0 := uniformlyLocalCompBound_nonneg k L L' hc hA0
  refine ⟨uniformlyLocalCompBound k L L' c A * C₁, mul_nonneg hK0 hC₁0,
    fun h hh Φ Ψ hΦ hinj hL hdet hΨ hΦΨ hL' f hf hb ↦ ?_⟩
  obtain ⟨hbχ, hχle⟩ := hC₁ h hh f hf hb
  obtain ⟨hb', hle⟩ := uniformlyLocalSemiclassicalSobolevNorm_comp_le (by omega) hh hΦ hinj hL hc
    hdet hΨ hΦΨ hL' hη hA ((subset_tsupport η).trans hR) χ.contDiff χ.hasCompactSupport hχ1 hf hbχ
  refine ⟨hb', hle.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hχle hK0

/-- *The uniformly local norm under the inverse of a change of chart.* Let $`2k > \dim E`, let
$`\eta \ne 0` be a compactly supported cutoff of class $`C^k`, and let {lean}`L`, {lean}`L'` and
$`c' > 0` be constants. There is a constant $`C \ge 0` such that for every $`h > 0`, every $`C^k`
injective $`\Phi` with $`h^{i-1} \|D^i \Phi\| \le L` for $`1 \le i \le k` whose inverse $`\Psi` is a
chart at scale $`h` with constants {lean}`L'` and {lean}`c'`, and every real $`f` of class $`C^k`
such that the localizations of $`f \circ \Phi` by {lean}`η` are bounded above, the localizations of
$`f` are bounded above and $`\|f\|_{k,h,\eta} \le C \|f \circ \Phi\|_{k,h,\eta}`. Together with
{name}`TauCeti.exists_uniformlyLocalSemiclassicalSobolevNorm_comp_le`, the uniformly local norms of
$`f` and $`f \circ \Phi` are equivalent, with constants independent of $`h`. -/
theorem exists_uniformlyLocalSemiclassicalSobolevNorm_le_mul_comp (hk : finrank ℝ E < 2 * k)
    {η : E → ℝ} (hη : ContDiff ℝ k η) (hηc : HasCompactSupport η) (hη0 : η ≠ 0) (L L' : ℝ)
    {c' : ℝ} (hc' : 0 < c') :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ Φ Ψ : E → E, ContDiff ℝ k Φ → Injective Φ →
      (∀ i, 1 ≤ i → i ≤ k → ∀ x, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) →
      ContDiff ℝ k Ψ → RightInverse Ψ Φ →
      (∀ i, 1 ≤ i → i ≤ k → ∀ y, h ^ (i - 1) * ‖iteratedFDeriv ℝ i Ψ y‖ ≤ L') →
      (∀ y, c' ≤ |(fderiv ℝ Ψ y).det|) →
      ∀ f : E → ℝ, ContDiff ℝ k f →
        BddAbove (Set.range fun x ↦
          semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • (f ∘ Φ) y) →
        BddAbove (Set.range fun x ↦
            semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y) ∧
          uniformlyLocalSemiclassicalSobolevNorm k h η f ≤
            C * uniformlyLocalSemiclassicalSobolevNorm k h η (f ∘ Φ) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_uniformlyLocalSemiclassicalSobolevNorm_comp_le hk hη hηc hη0 L' L hc'
  refine ⟨C, hC0, fun h hh Φ Ψ hΦ hinj hL hΨ hΦΨ hL' hdet' f hf hb ↦ ?_⟩
  -- `Ψ` is a chart at scale `h` with inverse `Φ`, and `(f ∘ Φ) ∘ Ψ = f`.
  have hΨΦ : RightInverse Φ Ψ := fun y ↦ hinj (hΦΨ (Φ y))
  have hfΦΨ : (f ∘ Φ) ∘ Ψ = f := funext fun y ↦ congrArg f (hΦΨ y)
  simpa only [hfΦΨ] using
    hC h hh Ψ Φ hΨ hΦΨ.injective hL' hdet' hΦ hΨΦ hL (f ∘ Φ) (hf.comp hΦ) hb

end UniformlyLocal

end TauCeti
