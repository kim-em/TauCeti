/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Holder.OpenSet.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Algebra.Order.Ring.MaxOneMul
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Equicontinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Inclusions between Hölder spaces of different exponents

A bounded function which is $`\alpha`-Hölder is $`\beta`-Hölder for every $`\beta \le \alpha`, on
every metric space: for $`d(x, y) < 1` the quotient is controlled by
$`d(x, y)^{\alpha} \le d(x, y)^{\beta}`, and for $`d(x, y) \ge 1` by
$`\|f(x) - f(y)\| \le 2 \|f\|_{\infty}`, so $`[f]_{\beta} \le \max (2 \|f\|_{\infty}) [f]_{\alpha}`.
This file packages the resulting inclusion $`C^{0,\alpha}(X) \to C^{0,\beta}(X)` as a bounded linear
map, of norm at most $`3`. On a bounded space of diameter $`D` the bound
$`d(x, y)^{\alpha} \le D^{\alpha - \beta} d(x, y)^{\beta}` gives the norm bound
$`\max 1 (D^{\alpha - \beta})` instead, which is smaller on small spaces. The constant $`3` cannot
be improved: on $`\mathbb{R}`, with $`0 < \alpha` and $`\beta = 0`, the functions
$`\sin(\varepsilon(x))` have $`C^{0,0}` norm $`3`, while their $`C^{0,\alpha}` norm tends to $`1` as
$`\varepsilon \to 0`. The global supremum bound is what makes the inclusion hold on unbounded
spaces: on $`\mathbb{R}`, the unbounded function $`x` is Lipschitz but not $`\beta`-Hölder for any
$`\beta < 1`, and on every nontrivial real normed space, at every order and for $`0 < \alpha \le 1`,
some $`C^k` function has $`\alpha`-Hölder $`k`-th derivative that is $`\beta`-Hölder for no
$`\beta < \alpha`
({name (scope := "TauCeti.Analysis.Holder.Examples")}`TauCeti.exists_contDiff_and_forall_exists_holderWith_iteratedFDeriv_iff`).

The same holds for the spaces of higher order. On an open set $`\Omega` of a normed space, the norm
of $`C^{k,\alpha}(\Omega)` bounds the supremum of the $`k`-th derivative field, so
$`C^{k,\alpha}(\Omega) \to C^{k,\beta}(\Omega)` is a continuous linear map of norm at most $`3`, and
of norm at most $`\max 1 (D^{\alpha - \beta})` when $`\Omega` is bounded of diameter $`D`. Likewise
for the bounded $`C^{k,\alpha}` maps on the whole space. These also include into the space of one
order less: for $`\alpha \le 1` the $`k`-th derivative of a bounded $`C^{k+1,\alpha}` map is bounded
with bounded derivative, hence $`\alpha`-Hölder.

For $`\beta < \alpha`, totally bounded $`X` and a proper codomain $`Y` the inclusion
$`C^{0,\alpha}(X) \to C^{0,\beta}(X)` is a compact operator; this covers compact $`X`, and also
bounded open sets of a finite-dimensional space, which are not compact. A bounded set of
$`C^{0,\alpha}(X, Y)` is uniformly bounded and uniformly equicontinuous, with the common modulus
$`t \mapsto C t^{\alpha}`. Since $`Y` is proper, uniform boundedness puts the values in a compact
ball of $`Y`, and the Arzelà–Ascoli theorem on a totally bounded space
({name}`TauCeti.totallyBounded_of_uniformEquicontinuous`) shows that the set is totally bounded for
the supremum norm. For an infinite-dimensional codomain both this and the compactness of the
inclusion fail. The interpolation inequality

$`[f]_{\beta} \le [f]_{\alpha}^{\beta/\alpha} (2 \|f\|_{\infty})^{1 - \beta/\alpha}`

then shows that on a bounded set of $`C^{0,\alpha}(X)` the $`C^{0,\beta}` norm is small whenever the
supremum norm is, so the set is also totally bounded in $`C^{0,\beta}(X)`. The exponent gap is
needed: the identity of an infinite-dimensional Banach space is never compact.

## Main declarations

* {forward}`TauCeti.HolderSpace.holderWith_of_le`: a bounded $`\alpha`-Hölder function is
  $`\beta`-Hölder with constant $`\max (2 \|f\|_{\infty}) [f]_{\alpha}`, for every
  $`\beta \le \alpha`.
* {forward}`TauCeti.HolderSpace.inclusionL`: the inclusion $`C^{0,\alpha}(X) \to C^{0,\beta}(X)` for
  $`\beta \le \alpha`, of norm at most $`3`
  ({forward}`TauCeti.HolderSpace.norm_inclusionL_le_three`), and at most
  $`\max 1 (D^{\alpha - \beta})` on a bounded space
  ({forward}`TauCeti.HolderSpace.norm_inclusionL_le`).
* {forward}`TauCeti.CkHolderSpaceOn.inclusionL`: the inclusion
  $`C^{k,\alpha}(\Omega) \to C^{k,\beta}(\Omega)` for $`\beta \le \alpha` on an open set, with the
  same two norm bounds {forward}`TauCeti.CkHolderSpaceOn.norm_inclusionL_le_three` and, for bounded
  $`\Omega`, {forward}`TauCeti.CkHolderSpaceOn.norm_inclusionL_le`.
* {forward}`TauCeti.CkHolderSpace.inclusionL`: the inclusion of bounded $`C^{k,\alpha}` maps on the
  whole space into bounded $`C^{k,\beta}` maps, of norm at most $`3`.
* {forward}`TauCeti.CkHolderSpace.inclusionSuccL`: for $`\alpha \le 1`, the inclusion of bounded
  $`C^{k+1,\alpha}` maps on the whole space into bounded $`C^{k,\alpha}` maps, of norm at most
  $`k + 4`.
* {forward}`TauCeti.CkHolderSpace.exists_coe_eq_of_le`: for $`\alpha \le 1`, a bounded
  $`C^{k,\alpha}` map is a bounded $`C^{j,\alpha}` map for every $`j \le k`.
* {forward}`TauCeti.HolderSpace.nnHolderNorm_le_interpolate`: the interpolation inequality for the
  Hölder seminorms.
* {forward}`TauCeti.HolderSpace.norm_inclusionL_le_interpolate`: the resulting bound for the
  $`C^{0,\beta}` norm, and
  {forward}`TauCeti.HolderSpace.tendsto_inclusionL_of_tendsto_toBoundedContinuousFunction`: a
  sequence bounded in $`C^{0,\alpha}` and converging uniformly converges in $`C^{0,\beta}` for
  $`\beta < \alpha`.
* {forward}`TauCeti.HolderSpace.isCompactOperator_inclusionL_of_totallyBounded`: the inclusion is
  compact for $`\beta < \alpha` on a totally bounded space with proper codomain, and
  {forward}`TauCeti.HolderSpace.isCompactOperator_inclusionL` on a compact space.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Lemma 6.33.
-/

public section

noncomputable section

namespace TauCeti

open Filter Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The scalar inequality behind the bound $`3` on the exponent inclusions: if the top seminorm is
replaced by {lean}`max (2 * s) H`, with {lean}`s` a part of the sum {lean}`a`, the sum $`a + H`
grows by at most the factor $`3`. -/
private theorem add_max_le_three_mul {a s H : ℝ} (hs : 0 ≤ s) (hsa : s ≤ a) (hH : 0 ≤ H) :
    a + max (2 * s) H ≤ 3 * (a + H) := by
  have := max_le_add_of_nonneg (by positivity : 0 ≤ 2 * s) hH
  linarith

namespace HolderSpace

variable {α β : ℝ≥0} {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section Inclusion

/-- An element of a Hölder space is Hölder of exponent $`0` with constant $`2 \|f\|_{\infty}`: its
values differ by at most twice its supremum norm. -/
theorem holderWith_zero (f : HolderSpace α X Y) :
    HolderWith (2 * ‖f.toBoundedContinuousFunction‖₊) 0 (f : X → Y) :=
  holderWith_zero_of_nnnorm_le fun x ↦ by
    simpa using f.toBoundedContinuousFunction.nnNorm_coe_le_nnNorm x

/-- On every space, a bounded {lean}`α`-Hölder function is {lean}`β`-Hölder for every
$`\beta \le \alpha`, with constant $`\max (2 \|f\|_{\infty}) [f]_{\alpha}`: nearby points are
controlled by the {lean}`α`-Hölder bound and distant ones by the supremum norm. -/
theorem holderWith_of_le (hβα : β ≤ α) (f : HolderSpace α X Y) :
    HolderWith (max (2 * ‖f.toBoundedContinuousFunction‖₊) (nnHolderNorm α (f : X → Y))) β f :=
  f.holderWith_zero.of_le_of_le f.holderWith zero_le hβα

/-- On every space, the {lean}`β`-Hölder seminorm of a bounded {lean}`α`-Hölder function is at most
$`\max (2 \|f\|_{\infty}) [f]_{\alpha}` for every $`\beta \le \alpha`. -/
theorem nnHolderNorm_le_max (hβα : β ≤ α) (f : HolderSpace α X Y) :
    nnHolderNorm β (f : X → Y) ≤
      max (2 * ‖f.toBoundedContinuousFunction‖₊) (nnHolderNorm α (f : X → Y)) :=
  (f.holderWith_of_le hβα).nnholderNorm_le

/-- The $`C^{0,\beta}` norm of a bounded {lean}`α`-Hölder function is at most three times its
$`C^{0,\alpha}` norm, for every $`\beta \le \alpha`. -/
private theorem norm_le_three_mul (hβα : β ≤ α) (f : HolderSpace α X Y)
    (g : HolderSpace β X Y) (hg : g.toBoundedContinuousFunction = f.toBoundedContinuousFunction) :
    ‖g‖ ≤ 3 * ‖f‖ := by
  have h := NNReal.coe_le_coe.2 (nnHolderNorm_le_max hβα f)
  rw [NNReal.coe_max, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm] at h
  rw [norm_def, norm_def f, hg, coe_toBoundedContinuousFunction]
  exact (add_le_add_right h _).trans
    (add_max_le_three_mul (norm_nonneg _) le_rfl (NNReal.coe_nonneg _))

/-- *The inclusion of Hölder spaces.* A bounded {lean}`α`-Hölder function is {lean}`β`-Hölder for
every $`\beta \le \alpha`, and the inclusion is a bounded linear map, of norm at most $`3` on every
space ({forward}`TauCeti.HolderSpace.norm_inclusionL_le_three`) and at most
$`\max 1 (D^{\alpha - \beta})` on a space of diameter $`D`
({forward}`TauCeti.HolderSpace.norm_inclusionL_le`). -/
def inclusionL (hβα : β ≤ α) : HolderSpace α X Y →L[ℝ] HolderSpace β X Y :=
  LinearMap.mkContinuous
    { toFun f := ofBoundedContinuousFunction f.toBoundedContinuousFunction (by
        simpa only [coe_toBoundedContinuousFunction] using (f.holderWith_of_le hβα).memHolder)
      map_add' f g := ext fun x ↦ by simp
      map_smul' c f := ext fun x ↦ by simp }
    3 fun f ↦
      norm_le_three_mul hβα f _ (toBoundedContinuousFunction_ofBoundedContinuousFunction _ _)

@[simp]
theorem inclusionL_apply (hβα : β ≤ α) (f : HolderSpace α X Y) (x : X) :
    inclusionL hβα f x = f x := by
  simp [inclusionL]

@[simp]
theorem toBoundedContinuousFunction_inclusionL (hβα : β ≤ α) (f : HolderSpace α X Y) :
    (inclusionL hβα f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := by
  simp [inclusionL]

/-- The inclusion of Hölder spaces has norm at most $`3`. -/
theorem norm_inclusionL_le_three (hβα : β ≤ α) :
    ‖inclusionL (X := X) (Y := Y) hβα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ zero_le_three _

/-- The inclusion of Hölder spaces is injective. -/
theorem inclusionL_injective (hβα : β ≤ α) :
    Function.Injective (inclusionL (X := X) (Y := Y) hβα) := fun f g h ↦
  ext fun x ↦ by simpa using congrArg (fun k : HolderSpace β X Y ↦ k x) h

section BoundedSpace

variable [BoundedSpace X]

/-- On a bounded space, an {lean}`α`-Hölder function is {lean}`β`-Hölder for every
$`\beta \le \alpha`, with the seminorm growing by at most the factor $`D^{\alpha - \beta}` for $`D`
the diameter. -/
theorem nnHolderNorm_le_of_le (hβα : β ≤ α) (f : HolderSpace α X Y) :
    nnHolderNorm β (f : X → Y) ≤
      nnHolderNorm α (f : X → Y) * (diam (univ : Set X)).toNNReal ^ ((α : ℝ) - β) :=
  (f.holderWith.of_le Metric.edist_le_diam_univ hβα).nnholderNorm_le

/-- On a bounded space, the inclusion of Hölder spaces has norm at most
$`\max 1 (D^{\alpha - \beta})`, with $`D` the diameter of the space. -/
theorem norm_inclusionL_le (hβα : β ≤ α) :
    ‖inclusionL (X := X) (Y := Y) hβα‖ ≤
      max 1 (((diam (univ : Set X)).toNNReal : ℝ) ^ ((α : ℝ) - β)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left _ _)) fun f ↦ ?_
  have hD' : (nnHolderNorm β (f : X → Y) : ℝ) ≤
      ((diam (univ : Set X)).toNNReal : ℝ) ^ ((α : ℝ) - β) * nnHolderNorm α (f : X → Y) := by
    rw [mul_comm]
    exact_mod_cast nnHolderNorm_le_of_le hβα f
  rw [norm_def, norm_def f, toBoundedContinuousFunction_inclusionL,
    coe_toBoundedContinuousFunction]
  exact (add_le_add_right hD' _).trans
    (add_mul_le_max_one_mul_add (norm_nonneg _) (NNReal.coe_nonneg _))

end BoundedSpace

end Inclusion

/-- *Interpolation of Hölder seminorms.* For $`\beta \le \alpha` with $`\alpha \ne 0`, the
{lean}`β`-Hölder seminorm of a bounded {lean}`α`-Hölder function is at most
$`[f]_{\alpha}^{\beta/\alpha} (2 \|f\|_{\infty})^{1 - \beta/\alpha}`. -/
theorem nnHolderNorm_le_interpolate (hβα : β ≤ α) (hα : α ≠ 0) (f : HolderSpace α X Y) :
    nnHolderNorm β (f : X → Y) ≤ nnHolderNorm α (f : X → Y) ^ ((β / α : ℝ≥0) : ℝ) *
      (2 * ‖f.toBoundedContinuousFunction‖₊) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
  have hθ : β / α + (1 - β / α) = 1 := add_tsub_cancel_of_le (div_le_one_of_le₀ hβα α.coe_nonneg)
  have hexp : α * (β / α) + 0 * (1 - β / α) = β := by
    rw [zero_mul, add_zero, mul_div_cancel₀ _ hα]
  have h := f.holderWith.interpolate f.holderWith_zero hθ
  rw [hexp] at h
  exact h.nnholderNorm_le

/-- *The interpolation bound for the exponent inclusion.* For $`\beta \le \alpha` with
$`\alpha \ne 0`, the $`C^{0,\beta}` norm of a bounded {lean}`α`-Hölder function {lean}`f` is at most
$`s + \|f\|^{\theta} (2 s)^{1 - \theta}`, with $`s = \|f\|_{\infty}` its supremum norm, $`\|f\|` its
$`C^{0,\alpha}` norm and $`\theta = \beta / \alpha`. So for $`\beta < \alpha`, on a bounded set of
$`C^{0,\alpha}(X)` the $`C^{0,\beta}` norm is small whenever the supremum norm is. -/
theorem norm_inclusionL_le_interpolate (hβα : β ≤ α) (hα : α ≠ 0) (f : HolderSpace α X Y) :
    ‖inclusionL hβα f‖ ≤ ‖f.toBoundedContinuousFunction‖ +
      ‖f‖ ^ ((β / α : ℝ≥0) : ℝ) *
        (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
  have h := nnHolderNorm_le_interpolate hβα hα f
  have hR : (nnHolderNorm β (f : X → Y) : ℝ) ≤
      (nnHolderNorm α (f : X → Y) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
        (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
    have := NNReal.coe_le_coe.2 h
    simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, coe_nnNorm] using this
  have hA : (nnHolderNorm α (f : X → Y) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) ≤ ‖f‖ ^ ((β / α : ℝ≥0) : ℝ) :=
    Real.rpow_le_rpow (NNReal.coe_nonneg _)
      (by simpa using f.nnHolderNorm_le : (nnHolderNorm α (f : X → Y) : ℝ) ≤ ‖f‖)
      (NNReal.coe_nonneg _)
  rw [norm_def, toBoundedContinuousFunction_inclusionL]
  have hB : 0 ≤ (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  rw [coe_toBoundedContinuousFunction]
  nlinarith [mul_le_mul_of_nonneg_right hA hB]

/-- The interpolation bound in the form used for compactness: if $`\|f\|_{C^{\alpha}} \le 2`, then
the $`C^{0,\beta}` norm of {lean}`f` is at most $`s + 2^{\theta} (2 s)^{1 - \theta}` with
$`s = \|f\|_{\infty}` and $`\theta = \beta / \alpha`. -/
private theorem norm_inclusionL_le_of_norm_le_two (hβα : β ≤ α) (hα : α ≠ 0)
    {f : HolderSpace α X Y} (hf : ‖f‖ ≤ 2) :
    ‖inclusionL hβα f‖ ≤ ‖f.toBoundedContinuousFunction‖ +
      (2 : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
        (2 * ‖f.toBoundedContinuousFunction‖) ^ ((1 - β / α : ℝ≥0) : ℝ) :=
  (norm_inclusionL_le_interpolate hβα hα f).trans (by gcongr)

/-- On a totally bounded space, with values in a proper space and for $`\alpha \ne 0`, the closed
unit ball of $`C^{0,\alpha}(X, Y)` is totally bounded for the supremum norm: by Arzelà–Ascoli, since
its elements are bounded by $`1` and share the modulus of continuity $`t \mapsto t^{\alpha}`. -/
private theorem totallyBounded_image_closedBall_one [ProperSpace Y]
    (hX : TotallyBounded (univ : Set X)) (hα : α ≠ 0) :
    TotallyBounded (toBoundedContinuousFunction '' closedBall (0 : HolderSpace α X Y) 1) := by
  refine totallyBounded_of_uniformEquicontinuous hX
    (isCompact_closedBall (0 : Y) 1).totallyBounded ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩ x
    exact mem_closedBall_zero_iff.2 (by
      simpa using (f.norm_apply_le x).trans (mem_closedBall_zero_iff.1 hf))
  · refine Metric.uniformEquicontinuous_of_continuity_modulus (fun t ↦ t ^ (α : ℝ)) ?_ _ ?_
    · simpa [Real.zero_rpow (NNReal.coe_ne_zero.2 hα)] using
        (Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr (NNReal.coe_nonneg α))).tendsto
    · rintro x y ⟨_, f, hf, rfl⟩
      have h := f.holderWith_nnnorm.dist_le x y
      have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.1 hf
      calc dist (f.toBoundedContinuousFunction x) (f.toBoundedContinuousFunction y)
          ≤ ‖f‖ * dist x y ^ (α : ℝ) := by simpa using h
        _ ≤ 1 * dist x y ^ (α : ℝ) := by gcongr
        _ = dist x y ^ (α : ℝ) := one_mul _

/-- *Compactness of the Hölder inclusion.* On a totally bounded space, with values in a proper
space, the inclusion $`C^{0,\alpha}(X) \to C^{0,\beta}(X)` is a compact operator for every
$`\beta < \alpha`. -/
theorem isCompactOperator_inclusionL_of_totallyBounded [ProperSpace Y]
    (hX : TotallyBounded (univ : Set X)) (hβα : β < α) :
    IsCompactOperator (inclusionL (X := X) (Y := Y) hβα.le) := by
  have hα : α ≠ 0 := (pos_of_gt hβα).ne'
  have hθ : (0 : ℝ) < ((1 - β / α : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pos, tsub_pos_iff_lt, div_lt_one (pos_of_gt hβα)]
    exact hβα
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (inclusionL (X := X) (Y := Y) hβα.le : HolderSpace α X Y →ₗ[ℝ] HolderSpace β X Y)
    one_pos).2 ?_
  set B : Set (HolderSpace α X Y) := closedBall 0 1
  set A : Set (X →ᵇ Y) := toBoundedContinuousFunction '' B
  have hA : TotallyBounded A := totallyBounded_image_closedBall_one hX hα
  -- The interpolation bound tends to zero with the supremum norm.
  set Φ : ℝ → ℝ := fun s ↦ s + (2 : ℝ) ^ ((β / α : ℝ≥0) : ℝ) * (2 * s) ^ ((1 - β / α : ℝ≥0) : ℝ)
  have hΦ : ContinuousAt Φ 0 := by
    refine continuousAt_id.add (continuousAt_const.mul ?_)
    exact (Real.continuousAt_rpow_const _ _ (Or.inr hθ.le)).comp
      (continuousAt_const.mul continuousAt_id)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, Real.zero_rpow hθ.ne']
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨δ, hδ, hΦδ⟩ := Metric.continuousAt_iff.1 hΦ ε hε
  obtain ⟨t, htA, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hA δ hδ
  refine ⟨inclusionL hβα.le '' (B ∩ toBoundedContinuousFunction ⁻¹' t),
    ((htfin.preimage toBoundedContinuousFunction_injective.injOn).subset
      inter_subset_right).image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (hcover (mem_image_of_mem _ hf))
  obtain ⟨g, hg, rfl⟩ := htA hyt
  refine mem_iUnion₂.2 ⟨inclusionL hβα.le g, mem_image_of_mem _ ⟨hg, hyt⟩, ?_⟩
  have hfg : ‖f - g‖ ≤ 2 := by
    have := norm_sub_le f g
    rw [mem_closedBall_zero_iff] at hf hg
    linarith
  have hsup : ‖(f - g).toBoundedContinuousFunction‖ < δ := by
    rw [toBoundedContinuousFunction_sub, ← dist_eq_norm]
    exact hy
  have hlt := hΦδ (x := ‖(f - g).toBoundedContinuousFunction‖)
    (by rwa [Real.dist_eq, sub_zero, abs_norm])
  rw [hΦ0, Real.dist_eq, sub_zero] at hlt
  rw [mem_ball, dist_eq_norm, ContinuousLinearMap.coe_coe, ← map_sub]
  exact (norm_inclusionL_le_of_norm_le_two hβα.le hα hfg).trans_lt ((le_abs_self _).trans_lt hlt)

/-- *Compactness of the Hölder inclusion on a compact space.* On a compact space, with values in a
proper space, the inclusion $`C^{0,\alpha}(X) \to C^{0,\beta}(X)` is a compact operator for every
$`\beta < \alpha`. -/
theorem isCompactOperator_inclusionL [CompactSpace X] [ProperSpace Y] (hβα : β < α) :
    IsCompactOperator (inclusionL (X := X) (Y := Y) hβα.le) :=
  isCompactOperator_inclusionL_of_totallyBounded isCompact_univ.totallyBounded hβα

/-- *Uniform convergence on bounded sets of $`C^{0,\alpha}` is convergence in $`C^{0,\beta}`.* For
$`\beta < \alpha`, if the functions $`f(i)` are eventually bounded in $`C^{0,\alpha}(X)` and
converge uniformly to {lean}`g`, then they converge to {lean}`g` in $`C^{0,\beta}(X)`. -/
theorem tendsto_inclusionL_of_tendsto_toBoundedContinuousFunction (hβα : β < α) {ι : Type*}
    {l : Filter ι} {f : ι → HolderSpace α X Y} {g : HolderSpace α X Y} {K : ℝ}
    (hK : ∀ᶠ i in l, ‖f i‖ ≤ K)
    (hfg : Tendsto (fun i ↦ (f i).toBoundedContinuousFunction) l
      (𝓝 g.toBoundedContinuousFunction)) :
    Tendsto (fun i ↦ inclusionL hβα.le (f i)) l (𝓝 (inclusionL hβα.le g)) := by
  have hα : α ≠ 0 := (pos_of_gt hβα).ne'
  have hθ : (0 : ℝ) < ((1 - β / α : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pos, tsub_pos_iff_lt, div_lt_one (pos_of_gt hβα)]
    exact hβα
  -- The interpolation bound for `f i - g`, whose `C^{0,α}` norm is at most `K + ‖g‖`.
  set Φ : ℝ → ℝ := fun s ↦
    s + (K + ‖g‖) ^ ((β / α : ℝ≥0) : ℝ) * (2 * s) ^ ((1 - β / α : ℝ≥0) : ℝ)
  have hΦ : Tendsto Φ (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt Φ 0 := continuousAt_id.add (continuousAt_const.mul
      ((Real.continuousAt_rpow_const _ _ (Or.inr hθ.le)).comp
        (continuousAt_const.mul continuousAt_id)))
    simpa [Φ, Real.zero_rpow hθ.ne'] using hc.tendsto
  have hs : Tendsto (fun i ↦ ‖(f i - g).toBoundedContinuousFunction‖) l (𝓝 0) := by
    simpa [toBoundedContinuousFunction_sub] using tendsto_iff_norm_sub_tendsto_zero.1 hfg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hΦ.comp hs)
  filter_upwards [hK] with i hi
  rw [← map_sub]
  refine (norm_inclusionL_le_interpolate hβα.le hα _).trans ?_
  dsimp only [Function.comp_apply, Φ]
  gcongr
  exact (norm_sub_le _ _).trans (by linarith)

end HolderSpace

namespace CkHolderSpaceOn

open TopologicalSpace

variable {k : ℕ} {α β : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- The $`C^{k,\beta}(\Omega)` norm of an element with the derivative fields of an element {lean}`f`
of $`C^{k,\alpha}(\Omega)` is at most $`3 \|f\|`, for every $`\beta \le \alpha`. -/
private theorem norm_le_three_mul (hβα : β ≤ α) (f : CkHolderSpaceOn k α Ω F)
    (g : CkHolderSpaceOn k β Ω F) (hg : ∀ i x, g.iteratedFDeriv i x = f.iteratedFDeriv i x) :
    ‖g‖ ≤ 3 * ‖f‖ := by
  have hH := f.iteratedFDerivHolder.holderWith_of_le hβα
  rw [toBoundedContinuousFunction_iteratedFDerivHolder, coe_iteratedFDerivHolder] at hH
  have hfun : (g.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) =
      f.iteratedFDeriv (Fin.last k) := funext (hg _)
  refine (norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
    (M := fun i ↦ ‖f.iteratedFDeriv i‖) (fun i ↦ norm_nonneg (f.iteratedFDeriv i))
    (fun i x ↦ by rw [hg]; exact (f.iteratedFDeriv i).norm_coe_le_norm x)
    (by rw [hfun]; exact hH)).trans ?_
  rw [norm_eq f]
  push_cast
  exact add_max_le_three_mul (norm_nonneg _)
    (Finset.single_le_sum (fun i _ ↦ norm_nonneg (f.iteratedFDeriv i)) (Finset.mem_univ _))
    (NNReal.coe_nonneg _)

/-- *The exponent inclusion of Hölder spaces on an open set.* For $`\beta \le \alpha`, every element
of $`C^{k,\alpha}(\Omega)` lies in $`C^{k,\beta}(\Omega)`, and the inclusion is a continuous linear
map, of norm at most $`3` on every open set
({forward}`TauCeti.CkHolderSpaceOn.norm_inclusionL_le_three`) and at most
$`\max 1 (D^{\alpha - \beta})` on a bounded open set of diameter $`D`
({forward}`TauCeti.CkHolderSpaceOn.norm_inclusionL_le`). No boundedness of {lean}`Ω` is needed,
since the norm already bounds the {lean}`k`-th derivative field: for points at distance at least
$`1` its supremum controls the {lean}`β`-Hölder quotient. -/
def inclusionL (hβα : β ≤ α) : CkHolderSpaceOn k α Ω F →L[ℝ] CkHolderSpaceOn k β Ω F :=
  LinearMap.mkContinuous
    { toFun f := ofContDiffOn f.extend f.contDiffOn_extend
        (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_extend_le hi⟩) (by
          have h := (f.iteratedFDerivHolder.holderWith_of_le hβα).memHolder
          rw [coe_iteratedFDerivHolder] at h
          convert h using 1
          exact funext fun x ↦ f.iteratedFDeriv_extend (Fin.last k) x)
      map_add' f g := by ext x; simp
      map_smul' c f := by ext x; simp }
    3 fun f ↦ norm_le_three_mul hβα f _ fun i x ↦ by simp [iteratedFDeriv_extend]

/-- The exponent inclusion does not change values. -/
@[simp]
theorem inclusionL_apply (hβα : β ≤ α) (f : CkHolderSpaceOn k α Ω F) (x : Ω) :
    inclusionL hβα f x = f x := by
  simp [inclusionL]

/-- The exponent inclusion keeps the derivative fields. -/
@[simp]
theorem iteratedFDeriv_inclusionL (hβα : β ≤ α) (f : CkHolderSpaceOn k α Ω F) (i : Fin (k + 1))
    (x : Ω) : (inclusionL hβα f).iteratedFDeriv i x = f.iteratedFDeriv i x := by
  simp [inclusionL, iteratedFDeriv_extend]

/-- The exponent inclusion is injective. -/
theorem inclusionL_injective (hβα : β ≤ α) :
    Function.Injective (inclusionL (k := k) (Ω := Ω) (F := F) hβα) := fun f g h ↦
  ext fun x ↦ by simpa using congrArg (fun u : CkHolderSpaceOn k β Ω F ↦ u x) h

/-- The exponent inclusion $`C^{k,\alpha}(\Omega) \to C^{k,\beta}(\Omega)` has norm at most $`3`. -/
theorem norm_inclusionL_le_three (hβα : β ≤ α) :
    ‖inclusionL (k := k) (Ω := Ω) (F := F) hβα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ zero_le_three _

/-- On a bounded open set {lean}`Ω` of diameter $`D`, the exponent inclusion
$`C^{k,\alpha}(\Omega) \to C^{k,\beta}(\Omega)` has norm at most $`\max 1 (D^{\alpha - \beta})`. -/
theorem norm_inclusionL_le (hΩ : Bornology.IsBounded (Ω : Set E)) (hβα : β ≤ α) :
    ‖inclusionL (k := k) (Ω := Ω) (F := F) hβα‖ ≤
      max 1 (((diam (Ω : Set E)).toNNReal : ℝ) ^ ((α : ℝ) - β)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left _ _)) fun f ↦ ?_
  set D : ℝ≥0 := (diam (Ω : Set E)).toNNReal
  set H := nnHolderNorm α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F)
  have hH : HolderWith (H * D ^ ((α : ℝ) - β)) β
      ((inclusionL hβα f).iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) := by
    convert f.memHolder_iteratedFDeriv.holderWith.of_le
      (fun x y : Ω ↦ edist_le_diam_of_mem hΩ x.property y.property) hβα using 1
    exact funext fun x ↦ iteratedFDeriv_inclusionL hβα f _ x
  have hM0 : ∀ i, 0 ≤ ‖f.iteratedFDeriv i‖ := fun i ↦ norm_nonneg (f.iteratedFDeriv i)
  refine (norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
    (M := fun i ↦ ‖f.iteratedFDeriv i‖) hM0 (fun i x ↦ by
      rw [iteratedFDeriv_inclusionL]
      exact (f.iteratedFDeriv i).norm_coe_le_norm x) hH).trans ?_
  have hsum : ∑ i, ‖f.iteratedFDeriv i‖ + H = ‖f‖ := (norm_eq f).symm
  rw [← hsum, NNReal.coe_mul, NNReal.coe_rpow, mul_comm (H : ℝ)]
  exact add_mul_le_max_one_mul_add (Finset.sum_nonneg fun i _ ↦ hM0 i) (NNReal.coe_nonneg H)

end CkHolderSpaceOn

namespace CkHolderSpace

variable {k : ℕ} {α β : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded $`C^{k,\beta}` map with the same underlying function as an element {lean}`f` of the
bounded $`C^{k,\alpha}` maps has norm at most $`3 \|f\|`, for every $`\beta \le \alpha`. -/
private theorem norm_le_three_mul (hβα : β ≤ α) (f : CkHolderSpace k α E F)
    (g : CkHolderSpace k β E F) (hg : ⇑g = ⇑f) : ‖g‖ ≤ 3 * ‖f‖ := by
  have hfield : ∀ i, g.iteratedFDeriv i = f.iteratedFDeriv i := fun i ↦ by
    ext1 x
    rw [← iteratedFDeriv_eq, ← iteratedFDeriv_eq, hg]
  have hH := NNReal.coe_le_coe.2 (f.iteratedFDerivHolder.nnHolderNorm_le_max hβα)
  simp only [toBoundedContinuousFunction_iteratedFDerivHolder, coe_iteratedFDerivHolder,
    NNReal.coe_max, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm] at hH
  rw [norm_eq, norm_eq f, hg]
  simp only [hfield]
  exact (add_le_add_right hH _).trans (add_max_le_three_mul (norm_nonneg _)
    (Finset.single_le_sum (fun i _ ↦ norm_nonneg (f.iteratedFDeriv i)) (Finset.mem_univ _))
    (NNReal.coe_nonneg _))

/-- *The exponent inclusion of bounded Hölder spaces.* For $`\beta \le \alpha`, every bounded
$`C^{k,\alpha}` map on {lean}`E` is a bounded $`C^{k,\beta}` map, and the inclusion is a continuous
linear map of norm at most $`3` ({forward}`TauCeti.CkHolderSpace.norm_inclusionL_le_three`). -/
def inclusionL (hβα : β ≤ α) : CkHolderSpace k α E F →L[ℝ] CkHolderSpace k β E F :=
  LinearMap.mkContinuous
    { toFun f := ofContDiff f f.contDiff (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le hi⟩)
        (by simpa using (f.iteratedFDerivHolder.holderWith_of_le hβα).memHolder)
      map_add' f g := by ext x; simp
      map_smul' c f := by ext x; simp }
    3 fun f ↦ norm_le_three_mul hβα f _ (by rw [LinearMap.coe_mk, AddHom.coe_mk, coe_ofContDiff])

/-- The exponent inclusion does not change the underlying function. -/
@[simp]
theorem coe_inclusionL (hβα : β ≤ α) (f : CkHolderSpace k α E F) :
    ⇑(inclusionL hβα f) = ⇑f := by
  simp [inclusionL]

/-- The exponent inclusion keeps the derivative fields. -/
@[simp]
theorem iteratedFDeriv_inclusionL (hβα : β ≤ α) (f : CkHolderSpace k α E F) (i : Fin (k + 1)) :
    (inclusionL hβα f).iteratedFDeriv i = f.iteratedFDeriv i := by
  ext1 x
  rw [← iteratedFDeriv_eq, ← iteratedFDeriv_eq, coe_inclusionL]

/-- The exponent inclusion is injective. -/
theorem inclusionL_injective (hβα : β ≤ α) :
    Function.Injective (inclusionL (k := k) (E := E) (F := F) hβα) := fun f g h ↦
  ext fun x ↦ by simpa using congrFun (congrArg DFunLike.coe h) x

/-- The exponent inclusion of bounded $`C^{k,\alpha}` maps has norm at most $`3`. -/
theorem norm_inclusionL_le_three (hβα : β ≤ α) :
    ‖inclusionL (k := k) (E := E) (F := F) hβα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ zero_le_three _

/-- A bounded $`C^{k+1,\alpha}` map read as a bounded $`C^{k,\alpha}` map, for $`\alpha \le 1`;
{forward}`inclusionSuccL` is its bundled form. -/
private def ofSucc (hα : α ≤ 1) (f : CkHolderSpace (k + 1) α E F) : CkHolderSpace k α E F :=
  ofContDiff f (f.contDiff.of_le (by exact_mod_cast k.le_succ))
    (fun _ hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (by omega)⟩)
    (f.holderWith_iteratedFDeriv_of_le hα k.le_succ).memHolder

private theorem coe_ofSucc (hα : α ≤ 1) (f : CkHolderSpace (k + 1) α E F) : ⇑(ofSucc hα f) = ⇑f :=
  coe_ofContDiff _ _ _ _

private theorem norm_ofSucc_le (hα : α ≤ 1) (f : CkHolderSpace (k + 1) α E F) :
    ‖ofSucc hα f‖ ≤ (k + 4) * ‖f‖ := by
  have h := norm_le_of_norm_iteratedFDeriv_le_of_holderWith (f := ofSucc hα f) (M := ‖f‖)
    (K := 3 * ‖f‖₊)
    (fun i hi x ↦ by
      rw [coe_ofSucc]
      exact f.norm_iteratedFDeriv_apply_le (by omega) x)
    (by
      rw [coe_ofSucc]
      exact f.holderWith_iteratedFDeriv_of_le hα k.le_succ)
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm] at h
  linarith

/-- *The order inclusion of bounded Hölder spaces.* For $`\alpha \le 1`, every bounded
$`C^{k+1,\alpha}` map on {lean}`E` is a bounded $`C^{k,\alpha}` map: its {lean}`k`-th derivative is
bounded with bounded derivative, hence {lean}`α`-Hölder. The inclusion is a continuous linear map of
norm at most $`k + 4` ({forward}`TauCeti.CkHolderSpace.norm_inclusionSuccL_le`). -/
def inclusionSuccL (hα : α ≤ 1) : CkHolderSpace (k + 1) α E F →L[ℝ] CkHolderSpace k α E F :=
  LinearMap.mkContinuous
    { toFun := ofSucc hα
      map_add' f g := ext fun x ↦ by simp [coe_ofSucc]
      map_smul' c f := ext fun x ↦ by simp [coe_ofSucc] }
    (k + 4) (norm_ofSucc_le hα)

/-- The order inclusion does not change the underlying function. -/
@[simp]
theorem coe_inclusionSuccL (hα : α ≤ 1) (f : CkHolderSpace (k + 1) α E F) :
    ⇑(inclusionSuccL hα f) = ⇑f :=
  coe_ofSucc hα f

/-- The order inclusion keeps the derivative fields of order at most {lean}`k`. -/
@[simp]
theorem iteratedFDeriv_inclusionSuccL (hα : α ≤ 1) (f : CkHolderSpace (k + 1) α E F)
    (i : Fin (k + 1)) : (inclusionSuccL hα f).iteratedFDeriv i = f.iteratedFDeriv i.castSucc := by
  ext1 x
  rw [← iteratedFDeriv_eq, coe_inclusionSuccL]
  -- `i.castSucc` is `i` as a natural number by definition.
  exact iteratedFDeriv_eq f i.castSucc x

/-- The order inclusion has norm at most $`k + 4`. -/
theorem norm_inclusionSuccL_le (hα : α ≤ 1) :
    ‖inclusionSuccL (k := k) (E := E) (F := F) hα‖ ≤ k + 4 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- For $`\alpha \le 1`, a bounded $`C^{k,\alpha}` map is a bounded $`C^{j,\alpha}` map for every
$`j \le k`. -/
theorem exists_coe_eq_of_le (hα : α ≤ 1) {j : ℕ} (h : j ≤ k) (f : CkHolderSpace k α E F) :
    ∃ g : CkHolderSpace j α E F, ⇑g = ⇑f := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨f, rfl⟩
  | succ k _ ih =>
    obtain ⟨g, hg⟩ := ih (inclusionSuccL hα f)
    exact ⟨g, hg.trans (coe_inclusionSuccL hα f)⟩

end CkHolderSpace

end TauCeti
