/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Leibniz
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leibniz rule for the weak gradient and the weak Hessian

Let $`\zeta` be a smooth function on a finite-dimensional real inner product space. This file
computes the recorded weak derivatives of any Sobolev function whose value is $`\zeta u`:

* if $`u, w \in W^{1,p}(\Omega)` and $`w = \zeta u` almost everywhere on $`\Omega`, then
  $`\nabla w = \zeta \nabla u + u \nabla\zeta`
  ({forward}`TauCeti.Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul`);
* if $`u, w \in W^{2,p}(\Omega)` and $`w = \zeta u` almost everywhere on $`\Omega`, then the weak
  Hessian is

  $`D^2w = \zeta D^2u + \nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta`

  ({forward}`TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul`), where $`D^2w` is
  {name}`TauCeti.Wkp.iteratedGradient` of order $`1` applied to $`w`, a field of endomorphisms of
  $`E`, and $`a \otimes b` denotes the rank-one map $`v \mapsto \langle a, v\rangle b`. The
  remainder $`\nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta`
  ({forward}`TauCeti.leibnizRemainder`) is at most
  $`2 \|\nabla\zeta\| \|\nabla u\| + \|D^2\zeta\| |u|` pointwise in operator norm
  ({forward}`TauCeti.norm_leibnizRemainder_le`), and it vanishes off the support of $`\zeta`
  ({forward}`TauCeti.leibnizRemainder_eq_zero_of_notMem_tsupport`).
* consequently $`\|D^2w - \zeta D^2u\| \le 2 c_1 \|\nabla u\| + c_2 \|u\|` for
  $`\|\nabla\zeta\| \le c_1`, $`\|D^2\zeta\| \le c_2`
  ({forward}`TauCeti.Wkp.norm_iteratedGradient_one_sub_toLp_le_of_value_ae_eq_mul`), and for a
  cutoff $`\zeta` with $`|\zeta| \le 1`, $`\|D^2w\| \le \|D^2u\| + 2 c_1 \|\nabla u\| + c_2 \|u\|`
  ({forward}`TauCeti.Wkp.norm_iteratedGradient_one_le_of_value_ae_eq_mul`).

Nothing is assumed about $`\zeta` beyond smoothness, nor about $`\Omega` beyond openness: the
formulas follow from uniqueness of weak derivatives, so they hold for every $`w` with value
$`\zeta u`, however it was produced. When $`\zeta` has compact support in $`\Omega` and
$`p < \infty`, such a $`w` exists in $`W^{k,p}_0(\Omega)` by
{name}`TauCeti.Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul`.

Such a $`w` also exists in $`W^{k,p}(\Omega)` whenever $`\zeta` is $`C^k` on a set of unique
differentiability, for instance an open set, containing the compact set
$`\operatorname{closure}(\Omega)` ({forward}`TauCeti.Wkp.exists_value_ae_eq_mul_of_contDiffOn`), for
every $`1 \le p \le \infty`. The factor need not be differentiable away from
$`\operatorname{closure}(\Omega)`: this is the form in which the derivatives of a coefficient field
of class $`C^{k+1}` on a larger domain act on Sobolev functions on a compactly contained subdomain.
On an arbitrary open $`\Omega`, such a $`w` exists in $`W^{k,p}(\Omega)` whenever $`\zeta` has
compact support ({forward}`TauCeti.Wkp.exists_value_ae_eq_mul_of_hasCompactSupport`); the support
may meet $`\partial\Omega`, which is the situation of a cutoff near a boundary point.

The Hessian formula is what localizes a second-order estimate. Writing
$`L = \sum_{ij} a_{ij} \partial_i \partial_j`, it gives
$`L(\zeta u) = \zeta L u + (\text{terms in } \nabla u \text{ and } u)`, so an estimate for compactly
supported functions, applied to $`\zeta u`, controls $`\zeta D^2u` by $`\zeta L u` and lower-order
norms of $`u`. In that form, for $`\zeta` compactly supported with $`\|\nabla\zeta\| \le M_1` and
$`\|D^2\zeta\| \le M_2`, the remainder is an element $`T` of $`L^p` vanishing off the support of
$`\zeta` with $`\|T\| \le 2 M_1 \|\nabla u\| + M_2 \|u\|`, and $`\|\zeta D^2u\| = \|D^2w - T\|`
({forward}`TauCeti.Wkp.exists_iteratedGradient_one_ae_eq_smul_add_of_value_ae_eq_mul`). For
$`U \subseteq \Omega` open of finite measure, $`\zeta` compactly supported in $`U` and $`q \le p`
finite, the product $`\zeta u` lies in $`W^{2,q}_0(U)` with weak Hessian $`\zeta D^2u + T`
({forward}`TauCeti.Wkp.exists_mem_wkp0Submodule_iteratedGradient_ae_eq`), and the remainder lies in
$`L^p(U)` with $`\|T\| \le 2 M_1 \|\nabla u\| + M_2 \|u\|`
({forward}`TauCeti.Wkp.memLp_leibnizRemainder_and_lpNorm_le`). For $`\zeta` compactly supported in a
set $`K \subseteq \Omega` and $`p < \infty`, the product $`\zeta u`, extended by zero, lies in
$`W^{2,p}(E)` with value $`1_K \zeta u` and weak Hessian $`1_\Omega (\zeta D^2u + T)`
({forward}`TauCeti.Wkp.exists_value_ae_eq_indicator_mul`).

## References

* L. C. Evans, _Partial Differential Equations_, §5.2.3, Theorem 1(iv).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  proof of Theorem 9.11.
-/

public section

namespace TauCeti

open scoped Gradient

section LeibnizRemainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Leibniz remainder $`\nabla\zeta \otimes v + v \otimes \nabla\zeta + s D^2\zeta` at {lean}`x`
of the weak Hessian of $`\zeta u`, for $`v = \nabla u(x)` and $`s = u(x)`
({forward}`TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul`), where $`a \otimes b` is the
rank-one map $`w \mapsto \langle a, w\rangle b`. -/
noncomputable def leibnizRemainder (zeta : E → ℝ) (v : E) (s : ℝ) (x : E) : E →L[ℝ] E :=
  (innerSL ℝ (∇ zeta x)).smulRight v + (innerSL ℝ v).smulRight (∇ zeta x) + s • fderiv ℝ (∇ zeta) x

/-- The defining formula $`\nabla\zeta \otimes v + v \otimes \nabla\zeta + s D^2\zeta` of the
Leibniz remainder. -/
theorem leibnizRemainder_def (zeta : E → ℝ) (v : E) (s : ℝ) (x : E) :
    leibnizRemainder zeta v s x = (innerSL ℝ (∇ zeta x)).smulRight v +
      (innerSL ℝ v).smulRight (∇ zeta x) + s • fderiv ℝ (∇ zeta) x :=
  (rfl)

/-- The Leibniz remainder $`\nabla\zeta \otimes v + v \otimes \nabla\zeta + s D^2\zeta` is at most
$`2 \|\nabla\zeta\| \|v\| + \|D^2\zeta\| |s|` in operator norm. -/
theorem norm_leibnizRemainder_le (zeta : E → ℝ) (v : E) (s : ℝ) (x : E) :
    ‖leibnizRemainder zeta v s x‖ ≤ 2 * ‖∇ zeta x‖ * ‖v‖ + ‖fderiv ℝ (∇ zeta) x‖ * ‖s‖ := by
  refine norm_add₃_le.trans (le_of_eq ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, innerSL_apply_norm, norm_smul]
  ring

/-- The Leibniz remainder $`\nabla\zeta \otimes v + v \otimes \nabla\zeta + s D^2\zeta` vanishes off
the support of $`\zeta`. -/
theorem leibnizRemainder_eq_zero_of_notMem_tsupport {zeta : E → ℝ} {x : E}
    (hx : x ∉ tsupport zeta) (v : E) (s : ℝ) : leibnizRemainder zeta v s x = 0 := by
  have hs0 := tsupport_iteratedGradientChain_subset zeta 0
  have hs1 := tsupport_iteratedGradientChain_subset zeta 1
  rw [iteratedGradientChain_zero] at hs0
  rw [iteratedGradientChain_succ, iteratedGradientChain_zero] at hs1
  have h1 : ∇ zeta x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs0 h)
  have h2 : fderiv ℝ (∇ zeta) x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs1 h)
  simp [leibnizRemainder_def, h1, h2]

end LeibnizRemainder

namespace Wkp

open MeasureTheory TopologicalSpace
open scoped Gradient ContDiff

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {zeta : E → ℝ}

/-- *The Leibniz rule for the weak gradient.* If $`u, w \in W^{1,p}(\Omega)` and $`w = \zeta u`
almost everywhere on $`\Omega` for a smooth $`\zeta`, then
$`\nabla w = \zeta \nabla u + u \nabla\zeta` almost everywhere on $`\Omega`. -/
theorem iteratedGradient_zero_ae_eq_of_value_ae_eq_mul (hzeta : ContDiff ℝ ∞ zeta)
    {u w : Wkp mu Omega p 1}
    (hw : (value 1 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 1 u x) :
    (iteratedGradient 0 w : E → E) =ᵐ[mu.restrict Omega]
      fun x => zeta x • iteratedGradient 0 u x + value 1 u x • ∇ zeta x := by
  have h := ((hasWeakFDerivOn_value u).contDiff_smul_gradient hzeta).congr_ae
    (w := (value 1 w : E → ℝ)) (hw.mono fun x hx => by simp only [hx, smul_eq_mul])
  filter_upwards [(hasWeakFDerivOn_value w).ae_eq h] with x hx
  exact innerSL_inj.1 hx

/-- *The Leibniz rule for the weak Hessian.* If $`u, w \in W^{2,p}(\Omega)` and $`w = \zeta u`
almost everywhere on $`\Omega` for a smooth $`\zeta`, then almost everywhere on $`\Omega`

$`D^2w = \zeta D^2u + \nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta`,

where $`D^2` is the weak Hessian {name}`TauCeti.Wkp.iteratedGradient` of order $`1`, $`\nabla u` is
the weak gradient {lean}`TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)`, and
$`a \otimes b` is the rank-one map $`v \mapsto \langle a, v\rangle b`; the last three terms form the
Leibniz remainder {name}`TauCeti.leibnizRemainder`. -/
theorem iteratedGradient_one_ae_eq_of_value_ae_eq_mul (hzeta : ContDiff ℝ ∞ zeta)
    {u w : Wkp mu Omega p 2}
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    (iteratedGradient 1 w : E → E →L[ℝ] E) =ᵐ[mu.restrict Omega] fun x =>
      zeta x • iteratedGradient 1 u x +
        leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x := by
  -- The weak gradient of `w` is `ζ ∇u + u ∇ζ`, by the first-order rule.
  have hgrad := iteratedGradient_zero_ae_eq_of_value_ae_eq_mul (u := lowerOrder 1 u)
    (w := lowerOrder 1 w) hzeta (by simpa only [value_succ] using hw)
  -- Differentiate the two summands by the two forms of the Leibniz rule.
  have h₁ := (hasWeakFDerivOn_iteratedGradient 0 u).contDiff_smul hzeta
  have h₂ := (hasWeakFDerivOn_value (lowerOrder 1 u)).smul_contDiff
    (hzeta.gradient_right (m := ∞) (by simp))
  have h := (h₁.add h₂).congr_ae hgrad.symm
  have hfd : ∀ x, fderiv ℝ zeta x = innerSL ℝ (∇ zeta x) := fun _ => toDual_gradient.symm
  filter_upwards [(hasWeakFDerivOn_iteratedGradient 0 w).ae_eq h] with x hx
  simp only [hx, Pi.add_apply, value_succ, hfd, leibnizRemainder_def]
  abel

/-- *The Leibniz remainder of a product is measurable.* If $`u, w \in W^{2,p}(\Omega)` and
$`w = \zeta u` almost everywhere on $`\Omega` for a smooth $`\zeta`, then the Leibniz remainder
$`\nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta` is almost everywhere
strongly measurable on $`\Omega`: it is $`D^2w - \zeta D^2u`. -/
theorem aestronglyMeasurable_leibnizRemainder_of_value_ae_eq_mul (hzeta : ContDiff ℝ ∞ zeta)
    {u w : Wkp mu Omega p 2}
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    AEStronglyMeasurable
      (fun x => leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x)
      (mu.restrict Omega) := by
  refine ((Lp.aestronglyMeasurable (iteratedGradient 1 w)).sub
    (hzeta.continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (iteratedGradient 1 u)))).congr ?_
  filter_upwards [iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hw] with x hx
  rw [Pi.sub_apply, hx, Pi.smul_apply', add_sub_cancel_left]

/-- *The weak Hessian of a product, minus the principal part.* If $`u, w \in W^{2,p}(\Omega)` and
$`w = \zeta u` almost everywhere on $`\Omega` for a smooth $`\zeta` with $`\|\nabla\zeta\| \le c_1`
and $`\|D^2\zeta\| \le c_2`, and $`\zeta D^2u \in L^p(\Omega)`, then

$`\|D^2w - \zeta D^2u\| \le 2 c_1 \|\nabla u\| + c_2 \|u\|`. -/
theorem norm_iteratedGradient_one_sub_toLp_le_of_value_ae_eq_mul {u w : Wkp mu Omega p 2}
    {c₁ c₂ : ℝ} (hzeta : ContDiff ℝ ∞ zeta) (hg : ∀ x, ‖∇ zeta x‖ ≤ c₁)
    (hh : ∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ c₂)
    (hzu : MemLp (fun x => zeta x • iteratedGradient 1 u x) p (mu.restrict Omega))
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    ‖iteratedGradient 1 w - hzu.toLp _‖ ≤
      2 * c₁ * ‖iteratedGradient 0 (lowerOrder 1 u)‖ + c₂ * ‖value 2 u‖ := by
  have hc₁ : 0 ≤ c₁ := (norm_nonneg _).trans (hg 0)
  have hc₂ : 0 ≤ c₂ := (norm_nonneg _).trans (hh 0)
  have hD := iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hw
  refine MeasureTheory.Lp.norm_le_add_of_ae_norm_le (by positivity) hc₂ ?_
  filter_upwards [Lp.coeFn_sub (iteratedGradient 1 w) (hzu.toLp _), hD, hzu.coeFn_toLp] with
    x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, add_sub_cancel_left]
  exact (norm_leibnizRemainder_le zeta _ _ x).trans (by gcongr <;> apply_assumption)

/-- *The weak Hessian of a cutoff.* If $`u, w \in W^{2,p}(\Omega)` and $`w = \eta u` almost
everywhere on $`\Omega` for a smooth $`\eta` with $`|\eta| \le 1`, $`\|\nabla\eta\| \le c_1` and
$`\|D^2\eta\| \le c_2`, then

$`\|D^2w\| \le \|D^2u\| + 2 c_1 \|\nabla u\| + c_2 \|u\|`. -/
theorem norm_iteratedGradient_one_le_of_value_ae_eq_mul {u w : Wkp mu Omega p 2} {c₁ c₂ : ℝ}
    (hzeta : ContDiff ℝ ∞ zeta) (habs : ∀ x, |zeta x| ≤ 1)
    (hg : ∀ x, ‖∇ zeta x‖ ≤ c₁) (hh : ∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ c₂)
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    ‖iteratedGradient 1 w‖ ≤ ‖iteratedGradient 1 u‖ +
      (2 * c₁ * ‖iteratedGradient 0 (lowerOrder 1 u)‖ + c₂ * ‖value 2 u‖) := by
  have hzu : MemLp (fun x => zeta x • iteratedGradient 1 u x) p (mu.restrict Omega) :=
    (memLp_top_of_bound hzeta.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using habs x)).smul
      (Lp.memLp _)
  have hzun : ‖hzu.toLp _‖ ≤ ‖iteratedGradient 1 u‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hzu.coeFn_toLp] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (habs x)
  have h := norm_add_le (hzu.toLp _)
    (iteratedGradient 1 w - hzu.toLp _)
  rw [add_sub_cancel] at h
  exact h.trans
    (add_le_add hzun (norm_iteratedGradient_one_sub_toLp_le_of_value_ae_eq_mul hzeta hg hh hzu hw))

/-- *The Leibniz remainder in $`L^p`.* For $`u \in W^{2,p}(\Omega)`, an open $`U \subseteq \Omega`
and a smooth $`\zeta` with $`\|\nabla\zeta\| \le M_1` and $`\|D^2\zeta\| \le M_2`, the Leibniz
remainder $`T = \nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta`
({name}`TauCeti.leibnizRemainder`), when measurable, lies in $`L^p(U)` with
$`\|T\| \le 2 M_1 \|\nabla u\| + M_2 \|u\|`. -/
theorem memLp_leibnizRemainder_and_lpNorm_le {U : Opens E} (hU : U ≤ Omega) {M₁ M₂ : ℝ}
    (hM₁ : ∀ x, ‖∇ zeta x‖ ≤ M₁) (hM₂ : ∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ M₂) (u : Wkp mu Omega p 2)
    (hT : AEStronglyMeasurable (fun x =>
      leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x)
      (mu.restrict U)) :
    MemLp (fun x => leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x)
        p (mu.restrict U) ∧
      lpNorm (fun x => leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x)
        (value 2 u x) x) p (mu.restrict U) ≤
        2 * M₁ * lpNorm (iteratedGradient 0 (lowerOrder 1 u)) p (mu.restrict U) +
          M₂ * lpNorm (value 2 u) p (mu.restrict U) := by
  have hres : mu.restrict (U : Set E) ≤ mu.restrict (Omega : Set E) :=
    Measure.restrict_mono hU le_rfl
  have hG := (Lp.memLp (iteratedGradient 0 (lowerOrder 1 u))).mono_measure hres
  have hV := (Lp.memLp (value 2 u)).mono_measure hres
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hle (x : E) :
      ‖leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x‖ ≤
        2 * M₁ * ‖iteratedGradient 0 (lowerOrder 1 u) x‖ + M₂ * ‖value 2 u x‖ := by
    refine (norm_leibnizRemainder_le zeta _ _ x).trans ?_
    gcongr
    · exact hM₁ x
    · exact hM₂ x
  have hbd := (hG.norm.const_mul (2 * M₁)).add (hV.norm.const_mul M₂)
  refine ⟨hbd.of_le hT (ae_of_all _ fun x => (hle x).trans (Real.le_norm_self _)),
    (lpNorm_mono_real hbd hle).trans ((lpNorm_add_le (hG.norm.const_mul _) Fact.out).trans ?_)⟩
  refine add_le_add ?_ ?_
  · refine (lpNorm_le_mul_lpNorm_of_ae_le_mul (hG.norm.const_mul (2 * M₁)).aestronglyMeasurable hG
      (ae_of_all _ fun x => ?_))
    rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_norm]
  · refine (lpNorm_le_mul_lpNorm_of_ae_le_mul (hV.norm.const_mul M₂).aestronglyMeasurable hV
      (ae_of_all _ fun x => ?_))
    rw [norm_mul, Real.norm_of_nonneg hM₂0, norm_norm]

/-- *The Leibniz remainder of a cutoff in $`L^p`.* Let $`\zeta` be smooth with
$`\|\nabla\zeta\| \le M_1` and $`\|D^2\zeta\| \le M_2`, and let $`u, w \in W^{2,p}(\Omega)` with
$`w = \zeta u` almost everywhere on $`\Omega`. Then $`D^2w = \zeta D^2u + T` for some
$`T \in L^p(\Omega)` that vanishes off the support of $`\zeta` and satisfies
$`\|T\| \le 2 M_1 \|\nabla u\| + M_2 \|u\|`, where $`\nabla u` is the weak gradient
{lean}`TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)`; in particular
$`\|\zeta D^2u\|_{L^p(\Omega)} = \|D^2w - T\|`. This is the form in which the Leibniz rule
{name}`TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul` enters the localization of
second-order estimates. -/
theorem exists_iteratedGradient_one_ae_eq_smul_add_of_value_ae_eq_mul (hzeta : ContDiff ℝ ∞ zeta)
    {M₁ M₂ : ℝ} (hM₁ : ∀ x, ‖∇ zeta x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ M₂) {u w : Wkp mu Omega p 2}
    (hw : (value 2 w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => zeta x * value 2 u x) :
    ∃ T : Lp (IteratedGradient E 1) p (mu.restrict Omega),
      (∀ᵐ x ∂mu.restrict Omega, iteratedGradient 1 w x = zeta x • iteratedGradient 1 u x + T x) ∧
      (∀ᵐ x ∂mu.restrict Omega, x ∉ tsupport zeta → T x = 0) ∧
      ‖T‖ ≤ 2 * M₁ * ‖iteratedGradient 0 (lowerOrder 1 u)‖ + M₂ * ‖value 2 u‖ ∧
      lpNorm (fun x => zeta x • iteratedGradient 1 u x) p (mu.restrict Omega) =
        ‖iteratedGradient 1 w - T‖ := by
  -- `D²w - ζ D²u` is the Leibniz remainder, which lies in `Lᵖ`, so `ζ D²u ∈ Lᵖ` too.
  have hDT : (fun x => iteratedGradient 1 w x - zeta x • iteratedGradient 1 u x)
      =ᵐ[mu.restrict Omega] fun x =>
        leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x := by
    filter_upwards [iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hw] with x hx
    rw [hx, add_sub_cancel_left]
  have hR := (memLp_leibnizRemainder_and_lpNorm_le le_rfl hM₁ hM₂ u
    (aestronglyMeasurable_leibnizRemainder_of_value_ae_eq_mul hzeta hw)).1.ae_eq hDT.symm
  have hζH : MemLp (fun x => zeta x • iteratedGradient 1 u x) p (mu.restrict Omega) := by
    convert (Lp.memLp (iteratedGradient 1 w)).sub hR using 1
    ext x
    simp
  have hT : ∀ᵐ x ∂mu.restrict Omega, (iteratedGradient 1 w - hζH.toLp _) x =
      leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x := by
    filter_upwards [Lp.coeFn_sub (iteratedGradient 1 w) (hζH.toLp _), hDT, hζH.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h3]
    exact h2
  refine ⟨iteratedGradient 1 w - hζH.toLp _, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (iteratedGradient 1 w) (hζH.toLp _), hζH.coeFn_toLp]
      with x h1 h2
    rw [h1, Pi.sub_apply, h2, add_sub_cancel]
  · filter_upwards [hT] with x hx hxK
    rw [hx, leibnizRemainder_eq_zero_of_notMem_tsupport hxK]
  · exact norm_iteratedGradient_one_sub_toLp_le_of_value_ae_eq_mul hzeta hM₁ hM₂ hζH hw
  · rw [sub_sub_cancel, Lp.norm_toLp, toReal_eLpNorm]

/-- *The cutoff of a $`W^{2,p}` function in $`W^{2,q}_0`.* On an open set $`U \subseteq \Omega` of
finite measure, for $`q \le p` with $`q < \infty` and a smooth $`\zeta` with compact support in
{lean}`U`, the product $`\zeta u` of $`u \in W^{2,p}(\Omega)` lies in $`W^{2,q}_0(U)`, with weak
Hessian $`\zeta D^2u + T` for the Leibniz remainder
$`T = \nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta`
({name}`TauCeti.leibnizRemainder`). -/
theorem exists_mem_wkp0Submodule_iteratedGradient_ae_eq {q : ENNReal} [Fact (1 ≤ q)]
    (hqp : q ≤ p) (hq : q ≠ ⊤) {U : Opens E} (hU : U ≤ Omega) (hUfin : mu U ≠ ⊤)
    (hzeta : ContDiff ℝ ∞ zeta) (hcpt : HasCompactSupport zeta) (hzetaU : tsupport zeta ⊆ U)
    (u : Wkp mu Omega p 2) :
    ∃ w ∈ wkp0Submodule mu U q 2, ∀ᵐ x ∂mu.restrict U,
      iteratedGradient 1 w x = zeta x • iteratedGradient 1 u x +
        leibnizRemainder zeta (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x := by
  have : IsFiniteMeasure (mu.restrict (U : Set E)) := isFiniteMeasure_restrict.2 hUfin
  set v := ofExponentLEL hqp 2 (restrictL hU 2 u) with hv
  obtain ⟨w, hw0, hwv⟩ := exists_mem_wkp0Submodule_value_ae_eq_mul hq hzeta hcpt hzetaU 2 v
  refine ⟨w, hw0, ?_⟩
  -- The weak derivatives of `v` are those of `u` on `U`.
  have hHv : (iteratedGradient 1 v : E → _) =ᵐ[mu.restrict U] iteratedGradient 1 u :=
    (iteratedGradient_ofExponentLEL_ae hqp 1 _).trans (iteratedGradient_restrictL_ae hU 1 u)
  have hGv : (iteratedGradient 0 (lowerOrder 1 v) : E → _) =ᵐ[mu.restrict U]
      iteratedGradient 0 (lowerOrder 1 u) := by
    rw [hv, lowerOrder_ofExponentLEL]
    refine (iteratedGradient_ofExponentLEL_ae hqp 0 _).trans ?_
    rw [lowerOrder_restrictL]
    exact iteratedGradient_restrictL_ae hU 0 (lowerOrder 1 u)
  have hVv : (value 2 v : E → ℝ) =ᵐ[mu.restrict U] value 2 u :=
    (value_ofExponentLEL_ae hqp 2 _).trans (value_restrictL_ae hU 2 u)
  filter_upwards [iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hwv, hHv, hGv, hVv]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- *The cutoff of a $`W^{2,p}` function, extended by zero.* For $`p < \infty` and a smooth $`\zeta`
with compact support in a set $`K \subseteq \Omega`, some $`w \in W^{2,p}(E)` has value
$`1_K \zeta u` and weak Hessian $`1_\Omega (\zeta D^2u + T)`, where
$`T = \nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta` is the Leibniz
remainder ({name}`TauCeti.leibnizRemainder`); the remainder is measurable on $`\Omega`. -/
theorem exists_value_ae_eq_indicator_mul (hp_top : p ≠ ⊤) {K : Set E}
    (hKΩ : K ⊆ Omega) (hzeta : ContDiff ℝ ∞ zeta) (hcpt : HasCompactSupport zeta)
    (hts : tsupport zeta ⊆ K) (u : Wkp mu Omega p 2) :
    ∃ w : Wkp mu ⊤ p 2,
      (value 2 w : E → ℝ) =ᵐ[mu] K.indicator (fun x => zeta x * value 2 u x) ∧
      (iteratedGradient 1 w : E → E →L[ℝ] E) =ᵐ[mu] (Omega : Set E).indicator (fun x =>
        zeta x • (iteratedGradient 1 u x : E →L[ℝ] E) + leibnizRemainder zeta
          (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x) ∧
      AEStronglyMeasurable (fun x => leibnizRemainder zeta
        (iteratedGradient 0 (lowerOrder 1 u) x) (value 2 u x) x)
        (mu.restrict (Omega : Set E)) := by
  have hΩm := Omega.isOpen.measurableSet
  have hz : ∀ x ∉ K, zeta x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hts h)
  obtain ⟨w0, hw0, hwv⟩ :=
    exists_mem_wkp0Submodule_value_ae_eq_mul hp_top hzeta hcpt (hts.trans hKΩ) 2 u
  obtain ⟨W, rfl⟩ : ∃ W : Wkp0 mu Omega p 2, (W : Wkp mu Omega p 2) = w0 :=
    ⟨⟨w0, hw0⟩, rfl⟩
  have hD0 := iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hwv
  have hv := coeFn_extendByZeroLpₗᵢ ℝ hΩm.nullMeasurableSet (SetLike.coe_subset_coe.mpr le_top)
    (value 2 (W : Wkp mu Omega p 2))
  have hD := Wkp0.iteratedGradient_extendByZeroₗᵢ_ae_eq_indicator le_top 1 W
  rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top] at hv hD
  refine ⟨Wkp0.extendByZeroₗᵢ le_top 2 W, ?_, ?_, ?_⟩
  · rw [Wkp0.value_extendByZeroₗᵢ]
    filter_upwards [hv, (ae_restrict_iff' hΩm).1 hwv] with x h₁ h₂
    rw [h₁]
    by_cases hxΩ : x ∈ (Omega : Set E)
    · rw [Set.indicator_of_mem hxΩ, h₂ hxΩ]
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
      · rw [Set.indicator_of_notMem hxK, hz x hxK, zero_mul]
    · rw [Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem fun h => hxΩ (hKΩ h)]
  · filter_upwards [hD, (ae_restrict_iff' hΩm).1 hD0] with x h₁ h₂
    rw [h₁]
    by_cases hxΩ : x ∈ (Omega : Set E)
    · rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ, h₂ hxΩ]
    · rw [Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem hxΩ]
  · exact aestronglyMeasurable_leibnizRemainder_of_value_ae_eq_mul hzeta hwv

/-- *Multiplication by a $`C^k` function in $`W^{k,p}`.* Let $`\Omega` have compact closure inside a
set {lean}`U` of unique differentiability, for instance an open set. If $`\psi` is $`C^k` on
{lean}`U` and $`u \in W^{k,p}(\Omega)`, then $`\psi u` lies in $`W^{k,p}(\Omega)`: some element of
$`W^{k,p}(\Omega)` has value $`\psi u` almost everywhere on $`\Omega`.

The hypothesis asks for as many derivatives of $`\psi` as the Sobolev order. No bound on $`\psi` or
its derivatives is assumed: they are bounded on the compact set $`\operatorname{closure}(\Omega)`,
so this is a case of {name}`TauCeti.Wkp.exists_value_ae_eq_mul_of_bddDerivOn`. The set {lean}`U`
need not be open, so $`\psi` may be $`C^k` only up to the boundary of $`\Omega`, as for the chart
reading of a smooth function on a manifold with boundary. On $`\Omega` the derivative of $`\psi`
within {lean}`U` is its derivative. -/
theorem exists_value_ae_eq_mul_of_contDiffOn {U : Set E} (hU : UniqueDiffOn ℝ U)
    (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ)
    {psi : E → ℝ} (hpsi : ContDiffOn ℝ k psi U) (u : Wkp mu Omega p k) :
    ∃ w : Wkp mu Omega p k, (value k w : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * value k u x :=
  exists_value_ae_eq_mul_of_bddDerivOn
    (hpsi.bddDerivOn_of_isCompact_closure hU Omega.isOpen hΩ hΩU) u

/-- *Multiplication by a compactly supported smooth function in $`W^{k,p}`.* If $`\psi` is smooth
with compact support and $`u \in W^{k,p}(\Omega)`, then $`\psi u` lies in $`W^{k,p}(\Omega)`: some
element of $`W^{k,p}(\Omega)` has value $`\psi u` almost everywhere on $`\Omega`. The open set
$`\Omega` is arbitrary, and the support of $`\psi` may meet $`\partial\Omega`. -/
theorem exists_value_ae_eq_mul_of_hasCompactSupport (k : ℕ) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ∞ psi) (hcpt : HasCompactSupport psi) (u : Wkp mu Omega p k) :
    ∃ w : Wkp mu Omega p k, (value k w : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * value k u x := by
  -- Multiply on the bounded set `Ω ∩ B(0, r)` containing `Ω ∩ tsupport ψ`, then extend by zero.
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).1 hcpt.isCompact.isBounded
  set Omega' : Opens E := Omega ⊓ ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hsub : Omega' ≤ Omega := inf_le_left
  have hcl : closure (Omega' : Set E) ⊆ Metric.closedBall 0 r :=
    closure_minimal (fun x hx => Metric.ball_subset_closedBall hx.2) Metric.isClosed_closedBall
  obtain ⟨w', hw'⟩ := exists_value_ae_eq_mul_of_contDiffOn uniqueDiffOn_univ
    ((isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure hcl) (Set.subset_univ _) k
    (hpsi.contDiffOn.of_le (by simp)) (restrictL hsub k u)
  obtain ⟨w, hw⟩ := exists_value_ae_eq_indicator_of_isClosed (V := Omega) (isClosed_tsupport psi)
    (fun x hx => Opens.mem_inf.2 ⟨hx.1, hr hx.2⟩) k w' (by
      filter_upwards [hw'] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  have hm : MeasurableSet (Omega' : Set E) := Omega'.isOpen.measurableSet
  refine ⟨w, ?_⟩
  filter_upwards [hw, ae_restrict_of_ae ((ae_restrict_iff' hm).1 hw'),
    ae_restrict_of_ae ((ae_restrict_iff' hm).1 (value_restrictL_ae hsub k u)),
    ae_restrict_mem Omega.isOpen.measurableSet] with x h₁ h₂ h₃ hxΩ
  rw [h₁]
  by_cases hx : x ∈ (Omega' : Set E)
  · rw [Set.indicator_of_mem hx, h₂ hx, h₃ hx]
  · have hxψ : x ∉ tsupport psi := fun h => hx (Opens.mem_inf.2 ⟨hxΩ, hr h⟩)
    rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hxψ, zero_mul]

end Wkp

end TauCeti
