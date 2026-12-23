/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Operator-norm series of positive continuous linear maps

For an indexed family $`f`, indexed by $`\iota`, with values in the positive continuous
$`\Bbbk`-linear maps from $`E_1` to $`E_2` of positive continuous linear maps between seminormed
ordered vector spaces whose codomain has a closed order compatible with addition, the operator-norm
infinite sum $`\sum'_{i} f(i)`, taken in the continuous $`\Bbbk`-linear maps from $`E_1` to $`E_2`
is again monotone and therefore defines a positive continuous $`\Bbbk`-linear map from $`E_1` to
$`E_2`, written {forward}`PositiveContinuousLinearMap.tsum` $`f`.

When the series converges in operator norm, it evaluates pointwise
({forward}`PositiveContinuousLinearMap.hasSum_tsum_apply`,
{forward}`PositiveContinuousLinearMap.tsum_apply`), dominates every summand on nonnegative elements
({forward}`PositiveContinuousLinearMap.le_tsum_apply`), and vanishes at a nonnegative element if and
only if every summand vanishes there
({forward}`PositiveContinuousLinearMap.tsum_apply_eq_zero_iff`). The bundled sum satisfies
{name}`tsum_zero`, {name}`tsum_eq_zero_of_not_summable`, {name}`tsum_eq_sum`, {name}`tsum_add`,
{forward (full := PositiveContinuousLinearMap.tsum_comp)}`tsum_comp`, and
{forward (full := PositiveContinuousLinearMap.comp_tsum)}`comp_tsum`.

## Main declarations

* {forward}`PositiveContinuousLinearMap.tsum`: the operator-norm {name}`tsum` of an indexed family
  of positive continuous linear maps.
* {forward}`PositiveContinuousLinearMap.toContinuousLinearMap_tsum`: coercion to the
  continuous $`\Bbbk`-linear maps ({name}`ContinuousLinearMap`) from $`E_1` to $`E_2`.
* {forward}`PositiveContinuousLinearMap.tsum_zero`,
  {forward}`PositiveContinuousLinearMap.tsum_eq_zero_of_not_summable`,
  {forward}`PositiveContinuousLinearMap.tsum_eq_sum`,
  {forward}`PositiveContinuousLinearMap.tsum_add`,
  {forward}`PositiveContinuousLinearMap.tsum_comp`,
  {forward}`PositiveContinuousLinearMap.comp_tsum`: algebraic, composition, finite-support, and
  nonsummable simplification laws.
* {forward}`PositiveContinuousLinearMap.hasSum_tsum_apply`,
  {forward}`PositiveContinuousLinearMap.tsum_apply`: pointwise evaluation of a summable positive
  series.
* {forward}`PositiveContinuousLinearMap.le_tsum_apply`,
  {forward}`PositiveContinuousLinearMap.tsum_apply_eq_zero_iff`: termwise domination and kernel
  characterization on the positive cone.
-/

public section

noncomputable section

open Filter Topology

namespace PositiveContinuousLinearMap

section

variable {ι 𝕜 E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [PartialOrder E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [PartialOrder E₂]
  [IsOrderedAddMonoid E₂] [OrderClosedTopology E₂]

private theorem tsum_monotone (f : ι → E₁ →P[𝕜] E₂) :
    Monotone ⇑(∑' i, (f i : E₁ →L[𝕜] E₂)) := by
  intro x y hxy
  by_cases hf : Summable fun i => (f i : E₁ →L[𝕜] E₂)
  · exact hasSum_le (fun i => (f i).mono hxy) (hasSum_apply hf.hasSum x) (hasSum_apply hf.hasSum y)
  · rw [tsum_eq_zero_of_not_summable hf, _root_.zero_apply, _root_.zero_apply]

/-- The sum of an indexed family of positive continuous linear maps, formed as the operator-norm
{name}`tsum` in {lean}`E₁ →L[𝕜] E₂` (or $`0` if the family is not summable). -/
def tsum (f : ι → E₁ →P[𝕜] E₂) : E₁ →P[𝕜] E₂ :=
  { __ := ∑' i, (f i : E₁ →L[𝕜] E₂), monotone' := tsum_monotone f }

/-- The underlying continuous linear map of {lean}`tsum f` is the operator-norm {name}`tsum`. -/
@[simp]
theorem toContinuousLinearMap_tsum (f : ι → E₁ →P[𝕜] E₂) :
    (tsum f : E₁ →L[𝕜] E₂) = ∑' i, (f i : E₁ →L[𝕜] E₂) :=
  (rfl)

/-- The {name}`tsum` of the zero family is $`0`. -/
@[simp]
theorem tsum_zero : tsum (fun _ : ι => (0 : E₁ →P[𝕜] E₂)) = 0 :=
  toContinuousLinearMap_injective <| by
    rw [toContinuousLinearMap_tsum]
    exact _root_.tsum_zero

/-- A nonsummable family has {name}`tsum` equal to $`0`. -/
@[simp]
theorem tsum_eq_zero_of_not_summable {f : ι → E₁ →P[𝕜] E₂}
    (hf : ¬ Summable fun i => (f i : E₁ →L[𝕜] E₂)) : tsum f = 0 :=
  toContinuousLinearMap_injective <| by
    simpa [toContinuousLinearMap_tsum] using _root_.tsum_eq_zero_of_not_summable hf

/-- The {name}`tsum` of a family vanishing outside a {name}`Finset` equals the finite sum over that
{name}`Finset`. -/
theorem tsum_eq_sum {f : ι → E₁ →P[𝕜] E₂} {s : Finset ι} (hf : ∀ i ∉ s, f i = 0) :
    tsum f = ∑ i ∈ s, f i := by
  refine toContinuousLinearMap_injective ?_
  rw [toContinuousLinearMap_tsum, _root_.tsum_eq_sum fun i hi => by simp [hf i hi]]
  exact (map_sum (AddMonoidHom.mk' (fun g : E₁ →P[𝕜] E₂ => (g : E₁ →L[𝕜] E₂))
    PositiveContinuousLinearMap.toContinuousLinearMap_add) f s).symm

/-- The {name}`tsum` of the sum of two summable families is the sum of their {name}`tsum`s. -/
theorem tsum_add {f g : ι → E₁ →P[𝕜] E₂}
    (hf : Summable fun i => (f i : E₁ →L[𝕜] E₂))
    (hg : Summable fun i => (g i : E₁ →L[𝕜] E₂)) :
    tsum (fun i => f i + g i) = tsum f + tsum g :=
  toContinuousLinearMap_injective <| by
    simpa [toContinuousLinearMap_tsum] using hf.tsum_add hg

/-- A summable family of positive continuous linear maps evaluates pointwise by summing its
values. -/
theorem hasSum_tsum_apply {f : ι → E₁ →P[𝕜] E₂} (hf : Summable fun i => (f i : E₁ →L[𝕜] E₂))
    (a : E₁) :
    HasSum (fun i => f i a) (tsum f a) :=
  hasSum_apply hf.hasSum a

/-- A summable family of positive continuous linear maps evaluates pointwise as the {name}`tsum` of
its values. -/
theorem tsum_apply {f : ι → E₁ →P[𝕜] E₂} (hf : Summable fun i => (f i : E₁ →L[𝕜] E₂)) (a : E₁) :
    tsum f a = ∑' i, f i a :=
  (hasSum_tsum_apply hf a).tsum_eq.symm

/-- On a nonnegative element, every summand of a summable positive series is bounded above by the
sum. -/
theorem le_tsum_apply {f : ι → E₁ →P[𝕜] E₂} (hf : Summable fun i => (f i : E₁ →L[𝕜] E₂))
    {a : E₁} (ha : 0 ≤ a) (i : ι) :
    f i a ≤ tsum f a :=
  le_hasSum (hasSum_tsum_apply hf a) i fun j _ => (f j).map_nonneg ha

/-- A summable series of positive continuous linear maps vanishes on a nonnegative element if and
only if every summand vanishes on it. -/
theorem tsum_apply_eq_zero_iff {f : ι → E₁ →P[𝕜] E₂} (hf : Summable fun i => (f i : E₁ →L[𝕜] E₂))
    {a : E₁} (ha : 0 ≤ a) :
    tsum f a = 0 ↔ ∀ i, f i a = 0 := by
  have h := hasSum_tsum_apply hf a
  have h0 : HasSum (fun i => f i a) 0 ↔ ∀ i, f i a = 0 := by
    rw [hasSum_zero_iff_of_nonneg fun i => (f i).map_nonneg ha]
    exact ⟨fun hf0 => congrFun hf0, fun hf0 => funext hf0⟩
  exact ⟨fun ha0 => h0.1 (ha0 ▸ h), fun ha0 => h.unique (h0.2 ha0)⟩

end

section Comp

variable {ι 𝕜 E₁ E₂ E₃ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [PartialOrder E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [PartialOrder E₂]
  [SeminormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] [PartialOrder E₃]
  [IsOrderedAddMonoid E₃] [OrderClosedTopology E₃]

/-- Precomposition with a positive continuous linear map distributes over {name}`tsum` of a summable
family. -/
theorem tsum_comp {g : ι → E₂ →P[𝕜] E₃} (hg : Summable fun i => (g i : E₂ →L[𝕜] E₃))
    (f : E₁ →P[𝕜] E₂) :
    (tsum g).comp f = tsum (fun i => (g i).comp f) := by
  refine toContinuousLinearMap_injective ?_
  have hL := ((ContinuousLinearMap.compL 𝕜 E₁ E₂ E₃).flip (f : E₁ →L[𝕜] E₂)).map_tsum hg
  simpa only [toContinuousLinearMap_comp, toContinuousLinearMap_tsum,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using hL

/-- Postcomposition with a positive continuous linear map distributes over {name}`tsum` of a
summable family. -/
theorem comp_tsum [IsOrderedAddMonoid E₂] [OrderClosedTopology E₂]
    (g : E₂ →P[𝕜] E₃) {f : ι → E₁ →P[𝕜] E₂}
    (hf : Summable fun i => (f i : E₁ →L[𝕜] E₂)) :
    g.comp (tsum f) = tsum (fun i => g.comp (f i)) := by
  refine toContinuousLinearMap_injective ?_
  have hL := (ContinuousLinearMap.compL 𝕜 E₁ E₂ E₃ (g : E₂ →L[𝕜] E₃)).map_tsum hf
  simpa only [toContinuousLinearMap_comp, toContinuousLinearMap_tsum,
    ContinuousLinearMap.compL_apply] using hL

end Comp

end PositiveContinuousLinearMap
