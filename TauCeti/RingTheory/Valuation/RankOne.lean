/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Valued.NormedValued
public import TauCeti.RingTheory.Valuation.NormNormalization
public import TauCeti.RingTheory.Valuation.RealEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The real additive valuation of a rank-one valuation

A valuation $`v : \operatorname{Valuation}(R, \Gamma_0)` of rank at most one
({name}`Valuation.RankLeOne`) comes with a strictly monotone embedding $`\operatorname{hom'}(v)` of
its value group into $`\mathbb{R}\ge0`, and so with the real-valued function {name}`Valuation.norm`
of $`v` at $`x`, the image of $`v(x)` under this embedding. This file attaches to it the real
additive valuation

  $`\operatorname{realAddVal}(v, x) = -\log(\operatorname{norm}(v, x))`, with $`x \mapsto \top` when
  $`v(x) = 0`,

which is the form in which valuations enter the Newton polygon and other additive constructions. It
reverses the order of $`v` ({forward}`Valuation.realAddVal_le_realAddVal_iff`), so its
multiplicative form is equivalent to $`v` ({forward}`Valuation.isEquiv_toValuation_realAddVal`), and
it recovers the norm from its finite values: for $`t : \mathbb{R}`,
$`\operatorname{realAddVal}(v, x) = t \iff \operatorname{norm}(v, x) = \exp(-t)`
({forward}`Valuation.realAddVal_eq_coe_iff`), while $`\operatorname{realAddVal}(v, x) = \top`
exactly when $`v(x) = 0` ({forward}`Valuation.realAddVal_eq_top_iff`). On a normed ring whose norm
is {name}`Valuation.norm` of $`v` it is the base-$`e` valuation {name}`AddValuation.ofNorm` of the
norm ({forward}`Valuation.realAddVal_eq_ofNorm`); this applies to the normed field
{name}`Valued.toNormedField` that a rank-one valued field carries
({forward}`Valued.realAddVal_eq_ofNorm`) and to the valuation {name}`NormedField.valuation` of an
ultrametric normed field ({forward}`NormedField.realAddVal_valuation`).

The embedding into $`\mathbb{R}\ge0` is part of the rank-one structure, and it fixes the scale of
{forward}`Valuation.realAddVal`: the real additive valuations inducing the same order as $`v` are
exactly the positive real multiples of $`\operatorname{realAddVal}(v)`
({forward}`Valuation.isEquiv_toValuation_iff_exists_map_mul_realAddVal_eq`).

## Main definitions

* {forward}`Valuation.realAddVal`: the real additive valuation $`-\log(\operatorname{norm}(v, x))`
  of a valuation of rank at most one.

## Main results

* {forward}`Valuation.realAddVal_eq_top_iff`, {forward}`Valuation.realAddVal_of_ne_zero` and
  {forward}`Valuation.untop₀_realAddVal`: the values of {forward}`Valuation.realAddVal`.
* {forward}`Valuation.realAddVal_eq_coe_iff`: norm recovery from finite values,
  $`\operatorname{realAddVal}(v, x) = t \iff \operatorname{norm}(v, x) = \exp(-t)` for
  $`t : \mathbb{R}`.
* {forward}`Valuation.realAddVal_le_realAddVal_iff` and
  {forward}`Valuation.isEquiv_toValuation_realAddVal`: {forward}`Valuation.realAddVal` of $`v`
  induces the order of $`v`.
* {forward}`Valuation.realAddVal_eq_ofNorm`, {forward}`Valued.realAddVal_eq_ofNorm` and
  {forward}`NormedField.realAddVal_valuation`: comparison with {name}`AddValuation.ofNorm` applied
  to {lean}`Real.exp 1`.
* {forward}`Valuation.isEquiv_toValuation_iff_exists_map_mul_realAddVal_eq`: the real additive
  valuations equivalent to $`v` are the positive multiples of $`\operatorname{realAddVal}(v)`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter II, §§3–4.
-/

public section

open scoped NNReal

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]

section RankLeOne

variable (v : Valuation R Γ₀) [RankLeOne v]

open scoped Classical in
/-- The function $`x \mapsto -\log(\operatorname{norm}(v, x))`, with $`\top` where {lean}`v`
vanishes, underlying {forward}`Valuation.realAddVal`. -/
private noncomputable def negLogNorm (x : R) : WithTop ℝ :=
  if v x = 0 then ⊤ else ((-Real.log (v.norm x) : ℝ) : WithTop ℝ)

private theorem negLogNorm_of_eq_zero {x : R} (hx : v x = 0) : negLogNorm v x = ⊤ := by
  simp [negLogNorm, hx]

private theorem negLogNorm_of_ne_zero {x : R} (hx : v x ≠ 0) :
    negLogNorm v x = ((-Real.log (v.norm x) : ℝ) : WithTop ℝ) := by
  simp [negLogNorm, hx]

private theorem negLogNorm_antitone {x y : R} (h : v x ≤ v y) :
    negLogNorm v y ≤ negLogNorm v x := by
  by_cases hx : v x = 0
  · rw [negLogNorm_of_eq_zero v hx]
    exact le_top
  have hy : v y ≠ 0 := fun hy ↦ hx (le_antisymm (hy ▸ h) zero_le)
  rw [negLogNorm_of_ne_zero v hx, negLogNorm_of_ne_zero v hy, WithTop.coe_le_coe, neg_le_neg_iff]
  exact Real.log_le_log ((v.norm_pos_iff).2 hx) ((v.norm_le_norm_iff).2 h)

private theorem negLogNorm_mul (x y : R) :
    negLogNorm v (x * y) = negLogNorm v x + negLogNorm v y := by
  by_cases hx : v x = 0
  · rw [negLogNorm_of_eq_zero v hx, WithTop.top_add,
      negLogNorm_of_eq_zero v (by rw [v.map_mul, hx, zero_mul])]
  by_cases hy : v y = 0
  · rw [negLogNorm_of_eq_zero v hy, WithTop.add_top,
      negLogNorm_of_eq_zero v (by rw [v.map_mul, hy, mul_zero])]
  rw [negLogNorm_of_ne_zero v hx, negLogNorm_of_ne_zero v hy,
    negLogNorm_of_ne_zero v (by rw [v.map_mul]; exact mul_ne_zero hx hy), norm_mul,
    Real.log_mul ((v.norm_pos_iff).2 hx).ne' ((v.norm_pos_iff).2 hy).ne', neg_add,
    WithTop.coe_add]

/-- The *real additive valuation* of a valuation {lean}`v` of rank at most one: it sends $`x` to
$`-\log(\operatorname{norm}(v, x))`, the negated natural logarithm of the image of $`v(x)` under the
embedding {lean}`RankLeOne.hom' v` of the value group into $`\mathbb{R}\ge0`, and sends the elements
with $`v(x) = 0` to $`\top`. -/
noncomputable def realAddVal : AddValuation R (WithTop ℝ) :=
  AddValuation.of (negLogNorm v) (negLogNorm_of_eq_zero v v.map_zero)
    (by rw [negLogNorm_of_ne_zero v (by simp), norm_one, Real.log_one, neg_zero,
      WithTop.coe_zero])
    (fun x y ↦ (le_max_iff.1 (v.map_add x y)).elim
      (fun h ↦ min_le_of_left_le (negLogNorm_antitone v h))
      (fun h ↦ min_le_of_right_le (negLogNorm_antitone v h)))
    (negLogNorm_mul v)

/-- {name}`Valuation.realAddVal` is $`\top` exactly where the valuation vanishes. -/
@[simp]
theorem realAddVal_eq_top_iff {x : R} : v.realAddVal x = ⊤ ↔ v x = 0 := by
  by_cases hx : v x = 0
  · simp only [realAddVal, AddValuation.of_apply, negLogNorm_of_eq_zero v hx, hx]
  · simp only [realAddVal, AddValuation.of_apply, negLogNorm_of_ne_zero v hx, hx,
      WithTop.coe_ne_top]

/-- Where the valuation does not vanish, {name}`Valuation.realAddVal` is
{lean}`-Real.log (v.norm x)`. -/
theorem realAddVal_of_ne_zero {x : R} (hx : v x ≠ 0) :
    v.realAddVal x = ((-Real.log (v.norm x) : ℝ) : WithTop ℝ) :=
  negLogNorm_of_ne_zero v hx

/-- {name}`WithTop.untop₀` of {name}`Valuation.realAddVal` is {lean}`-Real.log (v.norm x)` for every
{lean}`x`, including the elements where {lean}`v` vanishes and both sides are zero. -/
@[simp]
theorem untop₀_realAddVal (x : R) : (v.realAddVal x).untop₀ = -Real.log (v.norm x) := by
  by_cases hx : v x = 0
  · rw [(v.realAddVal_eq_top_iff).2 hx, (v.norm_eq_zero_iff).2 hx, Real.log_zero, neg_zero,
      WithTop.untop₀_top]
  · rw [v.realAddVal_of_ne_zero hx, WithTop.untop₀_coe]

/-- *Norm recovery*: {lean}`Valuation.realAddVal v x` is the finite value {lean}`t` exactly when
{lean}`v.norm x = Real.exp (-t)`. -/
theorem realAddVal_eq_coe_iff {x : R} {t : ℝ} :
    v.realAddVal x = t ↔ v.norm x = Real.exp (-t) := by
  by_cases hx : v x = 0
  · rw [(v.realAddVal_eq_top_iff).2 hx, (v.norm_eq_zero_iff).2 hx]
    exact iff_of_false WithTop.top_ne_coe (Real.exp_pos _).ne
  rw [v.realAddVal_of_ne_zero hx, WithTop.coe_eq_coe, neg_eq_iff_eq_neg]
  constructor
  · intro h
    rw [← h, Real.exp_log ((v.norm_pos_iff).2 hx)]
  · intro h
    rw [h, Real.log_exp]

/-- {lean}`Valuation.realAddVal v` reverses the order of {lean}`v`. -/
@[simp]
theorem realAddVal_le_realAddVal_iff {x y : R} :
    v.realAddVal x ≤ v.realAddVal y ↔ v y ≤ v x := by
  refine ⟨fun h ↦ ?_, negLogNorm_antitone v⟩
  by_contra hlt
  rw [not_le] at hlt
  have hy : v y ≠ 0 := pos_iff_ne_zero.1 (zero_le.trans_lt hlt)
  by_cases hx : v x = 0
  · rw [(v.realAddVal_eq_top_iff).2 hx, top_le_iff, v.realAddVal_eq_top_iff] at h
    exact hy h
  rw [v.realAddVal_of_ne_zero hx, v.realAddVal_of_ne_zero hy, WithTop.coe_le_coe,
    neg_le_neg_iff, Real.log_le_log_iff ((v.norm_pos_iff).2 hy) ((v.norm_pos_iff).2 hx),
    v.norm_le_norm_iff] at h
  exact hlt.not_ge h

/-- The multiplicative form of {lean}`Valuation.realAddVal v` is equivalent to {lean}`v`. -/
theorem isEquiv_toValuation_realAddVal :
    (AddValuation.toValuation v.realAddVal).IsEquiv v := fun x y ↦ by
  rw [AddValuation.toValuation_le_toValuation_iff, realAddVal_le_realAddVal_iff]

/-- *Class and scale for rank-one valuations.* The real additive valuations whose multiplicative
forms are equivalent to {lean}`v` are exactly the positive real multiples of
{lean}`Valuation.realAddVal v`. -/
theorem isEquiv_toValuation_iff_exists_map_mul_realAddVal_eq (w : AddValuation R (WithTop ℝ)) :
    (AddValuation.toValuation w).IsEquiv v ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x, WithTop.map (c * ·) (v.realAddVal x) = w x := by
  rw [← AddValuation.isEquiv_iff_exists_map_mul_eq, AddValuation.isEquiv_iff_val_le_val]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [realAddVal_le_realAddVal_iff, ← h y x, AddValuation.toValuation_le_toValuation_iff]
  · rw [AddValuation.toValuation_le_toValuation_iff, ← h, realAddVal_le_realAddVal_iff]

end RankLeOne

section Norm

variable {S : Type*} [SeminormedRing S] [IsUltrametricDist S] [NormMulClass S] [NormOneClass S]

/-- If a valuation {lean}`v` of rank at most one on a normed ring has {lean}`Valuation.norm v` as
its norm, then {lean}`Valuation.realAddVal v` is the base-$`e` valuation
{name}`AddValuation.ofNorm` applied to {lean}`Real.exp 1` of the norm. -/
theorem realAddVal_eq_ofNorm (v : Valuation S Γ₀) [RankLeOne v] (hv : ∀ x, v.norm x = ‖x‖) :
    v.realAddVal = AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 one_pos) := by
  ext x
  by_cases hx : v x = 0
  · rw [(v.realAddVal_eq_top_iff).2 hx, eq_comm, AddValuation.ofNorm_eq_top_iff, ← hv,
      v.norm_eq_zero_iff]
    exact hx
  rw [v.realAddVal_of_ne_zero hx, hv,
    AddValuation.ofNorm_exp_one_of_norm_ne_zero (hv x ▸ (v.norm_pos_iff.2 hx).ne')]

end Norm

end Valuation

namespace Valued

open scoped Valued

/-- On a field with a rank-one valuation, the real additive valuation {name}`Valuation.realAddVal`
of the valuation is $`-\log \lVert x \rVert` for the norm {name}`Valued.toNormedField` that the
rank-one structure defines. -/
theorem realAddVal_eq_ofNorm {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]
    [Valued L Γ₀] [Valuation.RankOne (Valued.v : Valuation L Γ₀)] :
    (Valued.v : Valuation L Γ₀).realAddVal =
      AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 one_pos) :=
  Valuation.realAddVal_eq_ofNorm _ fun _ ↦ by
    rw [Valuation.norm_def, Valued.toNormedField.norm_def]

end Valued

namespace NormedField

/-- On an ultrametric normed field, the real additive valuation of the valuation
{name}`NormedField.valuation` is the base-$`e` valuation {name}`AddValuation.ofNorm` applied to
{lean}`Real.exp 1` of the norm. -/
theorem realAddVal_valuation {K : Type*} [NormedField K] [IsUltrametricDist K] :
    (valuation : Valuation K ℝ≥0).realAddVal =
      AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 one_pos) :=
  Valuation.realAddVal_eq_ofNorm _ fun x ↦ by
    rw [Valuation.norm_def, ← coe_nnNorm, ← valuation_apply]
    -- The rank-one embedding of `NormedField.valuation` is `ValueGroup₀.embedding`.
    exact congrArg ((↑) : ℝ≥0 → ℝ) (valuation.embedding_restrict x)

end NormedField
