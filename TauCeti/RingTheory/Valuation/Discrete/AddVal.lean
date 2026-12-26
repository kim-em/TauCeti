/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import TauCeti.RingTheory.Valuation.ToAdditive
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalized $`\mathbb{Z}^{m0}`-valued, $`\mathbb{Z}`-valued, and $`\mathbb{R}`-valued valuations of
a discrete valuation

For a rank-one discrete valuation $`v` (a {name}`Valuation` on $`R` with values in $`\Gamma`) with
value-group generator $`\gamma`, given by
{name}`Valuation.IsRankOneDiscrete.generator` of $`v`, with $`\gamma < 1`, transporting
{name}`Valuation.restrict` of $`v` along
{name}`Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt` applied to $`v` gives a
$`\mathbb{Z}^{m0}`-valued valuation {forward}`Valuation.discreteNormalization` of $`v` equivalent to
$`v`, sending $`\gamma^m` to {forward_lean}`WithZero.exp (-m)`. Passing to additive notation yields
{forward}`Valuation.intAddVal` of $`v`, an {name}`AddValuation` on $`R` with values in
{lean}`WithTop ℤ` (value $`1` on uniformizers) and {forward}`Valuation.normalizedRealAddVal` of
$`v`, an {name}`AddValuation` on $`R` with values in {lean}`WithTop ℝ`. Unlike the
$`-\log(\operatorname{norm}_v(x))` valuation
{name (scope := "TauCeti.RingTheory.Valuation.RankOne")}`Valuation.realAddVal` attached to a choice
of {name}`Valuation.RankLeOne` for $`v`, the latter is normalized by giving uniformizers the value
$`1`.

## Main definitions

* {forward}`Valuation.discreteNormalization`: the canonical $`\mathbb{Z}^{m0}`-valued normalization
  attached to $`v`.
* {forward}`Valuation.intAddVal`: the normalized additive valuation {name}`AddValuation` on $`R`
  with values in {lean}`WithTop ℤ`.
* {forward}`Valuation.normalizedRealAddVal`: the normalized real additive valuation
  {name}`AddValuation` on $`R` with values in {lean}`WithTop ℝ`.

## Main results

* {forward}`Valuation.isRankOneDiscrete_discreteNormalization`,
  {forward}`Valuation.compatible_discreteNormalization`, and
  {forward}`Valuation.IsEquiv.valueGroup₀_equiv_withZeroMulInt_orderMonoidIso₀`,
  {forward}`Valuation.IsEquiv.discreteNormalization_eq`, {forward}`Valuation.IsEquiv.intAddVal_eq`,
  {forward}`Valuation.IsEquiv.normalizedRealAddVal_eq`: discreteness, {name}`ValuativeRel`
  compatibility, and equivalence invariance on any ring.
* {forward}`Valuation.discreteNormalization_eq_exp_neg_iff`,
  {forward}`Valuation.intAddVal_eq_coe_iff`,
  {forward}`Valuation.normalizedRealAddVal_eq_intCast_iff`,
  {forward}`Valuation.isUniformizer_iff_intAddVal_eq_one`, and
  {forward}`Valuation.isUniformizer_iff_normalizedRealAddVal_eq_one`: characterizations by generator
  powers and uniformizers.
* {forward}`Valuation.discreteNormalization_surjective` and
  {forward}`Valuation.intAddVal_surjective`: surjectivity on division rings.
* {forward}`Valuation.Integers.intAddVal_algebraMap_eq_map_addVal` and
  {forward}`Valuation.intAddVal_coe_valuationSubring`: compatibility with
  {name}`IsDiscreteValuationRing.addVal`.
* {forward}`AddValuation.exists_int_of_algebraMap_eq_map_addVal`: a real additive valuation on the
  fraction field of a discrete valuation ring $`R` that restricts to
  {name}`IsDiscreteValuationRing.addVal` of $`R` takes integer values away from $`0`.

## References

* J.-P. Serre, _Local Fields_, GTM 67, Springer, 1979, Chapter I, §1.
* J. Neukirch, _Algebraic Number Theory_, Grundlehren 322, Springer, 1999, Chapter II, §3.
-/

public section

open scoped WithZero
open MonoidWithZeroHom

namespace Valuation

section Ring

variable {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) [hv : v.IsRankOneDiscrete]

/-- The canonical $`\mathbb{Z}^{m0}`-valued normalization attached to a rank-one discrete valuation
{lean}`v`: it sends an element of value $`\operatorname{generator}(v)^m` to
{forward_lean}`WithZero.exp (-m)`. -/
noncomputable def discreteNormalization : Valuation R ℤᵐ⁰ :=
  v.restrict.map (.ofClass (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v))

/-- The normalized integer additive valuation attached to {lean}`v`, with value $`1` on
uniformizers. -/
noncomputable def intAddVal : AddValuation R (WithTop ℤ) := v.discreteNormalization.addVal

/-- The normalized real additive valuation attached to {lean}`v`, obtained by casting
{lean}`v.intAddVal`. -/
noncomputable def normalizedRealAddVal : AddValuation R (WithTop ℝ) :=
  v.intAddVal.map
    { (Int.castAddHom ℝ).withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h }
    rfl

/-- The defining formula of {name}`Valuation.discreteNormalization`. -/
theorem discreteNormalization_def :
    v.discreteNormalization =
      v.restrict.map (.ofClass (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v)) := (rfl)

/-- Pointwise evaluation of {name}`Valuation.discreteNormalization`. -/
theorem discreteNormalization_apply (x : R) :
    v.discreteNormalization x =
      IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v (v.restrict x) := (rfl)

/-- The defining formula of {name}`Valuation.intAddVal`. -/
theorem intAddVal_def : v.intAddVal = v.discreteNormalization.addVal := (rfl)

/-- Pointwise evaluation of {name}`Valuation.intAddVal` as the negative logarithm of
{lean}`v.discreteNormalization`. -/
theorem intAddVal_apply (x : R) : v.intAddVal x = WithZero.negLog (v.discreteNormalization x) :=
  v.discreteNormalization.addVal_apply x

/-- The defining formula of {name}`Valuation.normalizedRealAddVal`. -/
theorem normalizedRealAddVal_def :
    v.normalizedRealAddVal =
      v.intAddVal.map
        { (Int.castAddHom ℝ).withTopMap with
          monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦ Int.cast_le.mpr h }
        rfl := (rfl)

/-- {lean}`v.normalizedRealAddVal` agrees pointwise with {lean}`v.intAddVal` cast from $`\mathbb{Z}`
to $`\mathbb{R}`. -/
theorem normalizedRealAddVal_eq_map (x : R) : v.normalizedRealAddVal x =
    (v.intAddVal x).map ((↑) : ℤ → ℝ) := (rfl)

/-- The discrete normalization of {lean}`v` is equivalent to {lean}`v`. -/
theorem isEquiv_discreteNormalization : v.discreteNormalization.IsEquiv v :=
  (isEquiv_map_self_of_strictMono _
    (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono v).injective).trans
    v.isEquiv_restrict.symm

/-- {lean}`v.discreteNormalization` is rank-one discrete. -/
instance isRankOneDiscrete_discreteNormalization : v.discreteNormalization.IsRankOneDiscrete :=
  .of_isEquiv v.isEquiv_discreteNormalization.symm

/-- Compatibility with {lean}`ValuativeRel R` passes from {lean}`v` to
{lean}`v.discreteNormalization`. -/
instance compatible_discreteNormalization [ValuativeRel R] [v.Compatible] :
    v.discreteNormalization.Compatible :=
  v.isEquiv_discreteNormalization.symm.compatible

/-- {lean}`v.discreteNormalization` vanishes on the same elements as {lean}`v`. -/
@[simp]
theorem discreteNormalization_eq_zero_iff {x : R} : v.discreteNormalization x = 0 ↔ v x = 0 :=
  v.isEquiv_discreteNormalization.eq_zero

/-- {lean}`v.discreteNormalization` induces the same preorder as {lean}`v`. -/
theorem discreteNormalization_le_discreteNormalization_iff {x y : R} :
    v.discreteNormalization x ≤ v.discreteNormalization y ↔ v x ≤ v y :=
  v.isEquiv_discreteNormalization x y

/-- {lean}`v.discreteNormalization` induces the same strict order as {lean}`v`. -/
theorem discreteNormalization_lt_discreteNormalization_iff {x y : R} :
    v.discreteNormalization x < v.discreteNormalization y ↔ v x < v y :=
  v.isEquiv_discreteNormalization.lt_iff_lt

/-- {lean}`v.discreteNormalization x ≤ 1` is equivalent to {lean}`v x ≤ 1`. -/
@[simp]
theorem discreteNormalization_le_one_iff {x : R} : v.discreteNormalization x ≤ 1 ↔ v x ≤ 1 :=
  v.isEquiv_discreteNormalization.le_one_iff_le_one

/-- {lean}`v.discreteNormalization x < 1` is equivalent to {lean}`v x < 1`. -/
@[simp]
theorem discreteNormalization_lt_one_iff {x : R} : v.discreteNormalization x < 1 ↔ v x < 1 :=
  v.isEquiv_discreteNormalization.lt_one_iff_lt_one

/-- {lean}`v.discreteNormalization x = 1` is equivalent to {lean}`v x = 1`. -/
@[simp]
theorem discreteNormalization_eq_one_iff {x : R} : v.discreteNormalization x = 1 ↔ v x = 1 :=
  v.isEquiv_discreteNormalization.eq_one_iff_eq_one

/-- {lean}`v.discreteNormalization` takes the value {lean}`WithZero.exp (-m)` exactly on the
elements of value $`\gamma^m`, where $`\gamma < 1` generates {lean}`v.valueGroup`. -/
theorem discreteNormalization_eq_exp_neg_iff {x : R} {m : ℤ} :
    v.discreteNormalization x = WithZero.exp (-m) ↔ v x = (hv.generator : Γ) ^ m := by
  rw [discreteNormalization_apply,
    ← IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply_zpow v m,
    (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono v).injective.eq_iff,
    ← ValueGroup₀.embedding_inj, v.embedding_restrict, map_zpow₀,
    IsRankOneDiscrete.embedding_generator']

/-- Outside the valuation support, {lean}`ord v.discreteNormalization x = m` means
$`v x = \gamma^m`. -/
theorem ord_discreteNormalization_eq_iff {x : R} (hx : v x ≠ 0) {m : ℤ} :
    ord v.discreteNormalization x = m ↔ v x = (hv.generator : Γ) ^ m := by
  rw [ord_eq_iff_valuation_eq_exp_neg v.discreteNormalization
      (v.discreteNormalization_eq_zero_iff.not.mpr hx),
    discreteNormalization_eq_exp_neg_iff]

/-- {lean}`v.intAddVal` takes the value $`\top` exactly on the valuation support of {lean}`v`. -/
@[simp]
theorem intAddVal_eq_top_iff {x : R} : v.intAddVal x = ⊤ ↔ v x = 0 := by
  rw [intAddVal_apply, WithZero.negLog_eq_top, discreteNormalization_eq_zero_iff]

/-- *Characteristic equation of {lean}`v.intAddVal`*: {lean}`v.intAddVal x = m` if and only if
$`v x = \gamma^m`, where $`\gamma < 1` generates {lean}`v.valueGroup`. -/
theorem intAddVal_eq_coe_iff {x : R} {m : ℤ} :
    v.intAddVal x = (m : WithTop ℤ) ↔ v x = (hv.generator : Γ) ^ m := by
  rw [intAddVal_def, addVal_eq_coe, discreteNormalization_eq_exp_neg_iff]

/-- Outside the valuation support, {lean}`v.intAddVal x` is {lean}`ord v.discreteNormalization x`.
-/
theorem intAddVal_of_map_ne_zero {x : R} (hx : v x ≠ 0) :
    v.intAddVal x = (ord v.discreteNormalization x : WithTop ℤ) :=
  v.intAddVal_eq_coe_iff.mpr ((v.ord_discreteNormalization_eq_iff hx).mp rfl)

/-- Outside the valuation support, {lean}`v.intAddVal` takes an integer value. -/
theorem exists_int_intAddVal {x : R} (hx : v x ≠ 0) :
    ∃ m : ℤ, v.intAddVal x = (m : WithTop ℤ) :=
  ⟨ord v.discreteNormalization x, v.intAddVal_of_map_ne_zero hx⟩

/-- {lean}`v.intAddVal` reverses the preorder of {lean}`v`. -/
theorem intAddVal_le_intAddVal_iff {x y : R} : v.intAddVal x ≤ v.intAddVal y ↔ v y ≤ v x := by
  rw [intAddVal_apply, intAddVal_apply, WithZero.negLog_le_negLog,
    discreteNormalization_le_discreteNormalization_iff]

/-- {lean}`v.intAddVal` reverses the strict order of {lean}`v`. -/
theorem intAddVal_lt_intAddVal_iff {x y : R} : v.intAddVal x < v.intAddVal y ↔ v y < v x := by
  rw [← not_le, intAddVal_le_intAddVal_iff, not_le]

/-- {lean}`v.intAddVal` vanishes exactly on the elements of valuation $`1`. -/
@[simp]
theorem intAddVal_eq_zero_iff {x : R} : v.intAddVal x = 0 ↔ v x = 1 := by
  simpa using v.intAddVal_eq_coe_iff (x := x) (m := 0)

/-- {lean}`v.intAddVal x` is nonnegative exactly when {lean}`v x ≤ 1`. -/
@[simp]
theorem intAddVal_nonneg_iff {x : R} : 0 ≤ v.intAddVal x ↔ v x ≤ 1 := by
  rw [← AddValuation.map_one v.intAddVal, intAddVal_le_intAddVal_iff, v.map_one]

/-- {lean}`v.intAddVal x` is positive exactly when {lean}`v x < 1`. -/
@[simp]
theorem intAddVal_pos_iff {x : R} : 0 < v.intAddVal x ↔ v x < 1 := by
  rw [← AddValuation.map_one v.intAddVal, intAddVal_lt_intAddVal_iff, v.map_one]

/-- {lean}`v.normalizedRealAddVal` takes the value $`\top` exactly on the valuation support of
{lean}`v`. -/
@[simp]
theorem normalizedRealAddVal_eq_top_iff {x : R} : v.normalizedRealAddVal x = ⊤ ↔ v x = 0 := by
  rw [normalizedRealAddVal_eq_map, WithTop.map_eq_top_iff, intAddVal_eq_top_iff]

/-- *Characteristic equation of {lean}`v.normalizedRealAddVal`* on integer values. -/
theorem normalizedRealAddVal_eq_intCast_iff {x : R} {m : ℤ} :
    v.normalizedRealAddVal x = ((m : ℝ) : WithTop ℝ) ↔ v x = (hv.generator : Γ) ^ m := by
  rw [normalizedRealAddVal_eq_map, ← v.intAddVal_eq_coe_iff]
  cases v.intAddVal x <;> simp

/-- Outside the valuation support, {lean}`v.normalizedRealAddVal x` is
{lean}`(ord v.discreteNormalization x : ℝ)`. -/
theorem normalizedRealAddVal_of_map_ne_zero {x : R} (hx : v x ≠ 0) :
    v.normalizedRealAddVal x = ((ord v.discreteNormalization x : ℝ) : WithTop ℝ) := by
  rw [normalizedRealAddVal_eq_map, v.intAddVal_of_map_ne_zero hx, WithTop.map_coe]

/-- Outside the valuation support, {lean}`v.normalizedRealAddVal` takes an integer value. -/
theorem exists_int_normalizedRealAddVal {x : R} (hx : v x ≠ 0) :
    ∃ m : ℤ, v.normalizedRealAddVal x = ((m : ℝ) : WithTop ℝ) :=
  ⟨ord v.discreteNormalization x, v.normalizedRealAddVal_of_map_ne_zero hx⟩

/-- {lean}`v.normalizedRealAddVal` reverses the preorder of {lean}`v`. -/
theorem normalizedRealAddVal_le_normalizedRealAddVal_iff
    {x y : R} : v.normalizedRealAddVal x ≤ v.normalizedRealAddVal y ↔ v y ≤ v x := by
  rw [normalizedRealAddVal_eq_map, normalizedRealAddVal_eq_map,
    (Int.cast_strictMono (R := ℝ)).withTop_map.le_iff_le, intAddVal_le_intAddVal_iff]

/-- {lean}`v.normalizedRealAddVal` reverses the strict order of {lean}`v`. -/
theorem normalizedRealAddVal_lt_normalizedRealAddVal_iff
    {x y : R} : v.normalizedRealAddVal x < v.normalizedRealAddVal y ↔ v y < v x := by
  rw [← not_le, normalizedRealAddVal_le_normalizedRealAddVal_iff, not_le]

/-- {lean}`v.normalizedRealAddVal` vanishes exactly on the elements of valuation $`1`. -/
@[simp]
theorem normalizedRealAddVal_eq_zero_iff {x : R} : v.normalizedRealAddVal x = 0 ↔ v x = 1 := by
  simpa using v.normalizedRealAddVal_eq_intCast_iff (x := x) (m := 0)

/-- {lean}`v.normalizedRealAddVal x` is nonnegative exactly when {lean}`v x ≤ 1`. -/
@[simp]
theorem normalizedRealAddVal_nonneg_iff {x : R} : 0 ≤ v.normalizedRealAddVal x ↔ v x ≤ 1 := by
  rw [← AddValuation.map_one v.normalizedRealAddVal,
    normalizedRealAddVal_le_normalizedRealAddVal_iff, v.map_one]

/-- {lean}`v.normalizedRealAddVal x` is positive exactly when {lean}`v x < 1`. -/
@[simp]
theorem normalizedRealAddVal_pos_iff {x : R} : 0 < v.normalizedRealAddVal x ↔ v x < 1 := by
  rw [← AddValuation.map_one v.normalizedRealAddVal,
    normalizedRealAddVal_lt_normalizedRealAddVal_iff, v.map_one]

section Uniformizer

variable {v} {π : R}

/-- Uniformizers of {lean}`v` are precisely the elements of {lean}`v.discreteNormalization` value
{lean}`WithZero.exp (-1)`. -/
theorem isUniformizer_iff_discreteNormalization_eq_exp_neg_one :
    v.IsUniformizer π ↔ v.discreteNormalization π = WithZero.exp (-1) := by
  rw [IsUniformizer.iff, v.discreteNormalization_eq_exp_neg_iff, zpow_one]

/-- A uniformizer of {lean}`v` has {lean}`v.discreteNormalization` value {lean}`WithZero.exp (-1)`.
-/
@[simp]
theorem IsUniformizer.discreteNormalization_eq_exp_neg_one (hπ : v.IsUniformizer π) :
    v.discreteNormalization π = WithZero.exp (-1) :=
  isUniformizer_iff_discreteNormalization_eq_exp_neg_one.mp hπ

/-- A uniformizer of {lean}`v` has order $`1` for {lean}`v.discreteNormalization`. -/
@[simp]
theorem IsUniformizer.ord_discreteNormalization (hπ : v.IsUniformizer π) :
    ord v.discreteNormalization π = 1 := by
  rw [ord_def, hπ.discreteNormalization_eq_exp_neg_one, WithZero.log_exp, neg_neg]

/-- Uniformizers of {lean}`v` are precisely the elements of normalized integer additive valuation
$`1`. -/
theorem isUniformizer_iff_intAddVal_eq_one : v.IsUniformizer π ↔ v.intAddVal π = 1 := by
  simpa [IsUniformizer.iff] using (v.intAddVal_eq_coe_iff (x := π) (m := 1)).symm

/-- A uniformizer of {lean}`v` has normalized integer additive valuation $`1`. -/
@[simp]
theorem IsUniformizer.intAddVal_eq_one (hπ : v.IsUniformizer π) : v.intAddVal π = 1 :=
  isUniformizer_iff_intAddVal_eq_one.mp hπ

/-- Measured against a uniformizer {lean}`π`, {lean}`v.intAddVal x = m` means {lean}`v x = v π ^ m`.
-/
theorem IsUniformizer.intAddVal_eq_coe_iff (hπ : v.IsUniformizer π) {x : R} {m : ℤ} :
    v.intAddVal x = (m : WithTop ℤ) ↔ v x = v π ^ m := by
  rw [v.intAddVal_eq_coe_iff, hπ.val]

/-- Uniformizers of {lean}`v` are precisely the elements of normalized real additive valuation $`1`.
-/
theorem isUniformizer_iff_normalizedRealAddVal_eq_one : v.IsUniformizer π ↔
    v.normalizedRealAddVal π = 1 := by
  simpa [IsUniformizer.iff] using (v.normalizedRealAddVal_eq_intCast_iff (x := π) (m := 1)).symm

/-- A uniformizer of {lean}`v` has normalized real additive valuation $`1`. -/
@[simp]
theorem IsUniformizer.normalizedRealAddVal_eq_one
    (hπ : v.IsUniformizer π) : v.normalizedRealAddVal π = 1 :=
  isUniformizer_iff_normalizedRealAddVal_eq_one.mp hπ

end Uniformizer

section IsEquiv

variable {Γ₁ Γ₂ : Type*}
  [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]

/-- *Equivalent rank-one discrete valuations identify their {name}`ValueGroup₀` isomorphisms with
$`\mathbb{Z}^{m0}`* along {name}`IsEquiv.orderMonoidIso₀`. -/
theorem IsEquiv.valueGroup₀_equiv_withZeroMulInt_orderMonoidIso₀
    {v₁ : Valuation R Γ₁} {v₂ : Valuation R Γ₂}
    [hv₁ : v₁.IsRankOneDiscrete] [hv₂ : v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂)
    (g : v₁.ValueGroup₀) :
    IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v₂ (h.orderMonoidIso₀ g) =
      IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v₁ g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hg
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hv₁.generator'_zpowers_eq_top.ge (Subgroup.mem_top u))
  have hgen : h.orderMonoidIso hv₁.generator' = hv₂.generator' := by
    rw [LinearOrderedCommGroup.genLTOne_unique _ hv₁.generator'_lt_one
      hv₁.generator'_zpowers_eq_top, LinearOrderedCommGroup.genLTOne_unique _
      hv₂.generator'_lt_one hv₂.generator'_zpowers_eq_top]
    exact h.orderMonoidIso.map_genLTOne'
  rw [← hk, WithZero.coe_zpow, map_zpow₀, h.orderMonoidIso₀_coe, hgen,
    IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply_zpow,
    IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply_zpow]

/-- *Equivalent rank-one discrete valuations on a ring have equal {name}`discreteNormalization`.* -/
theorem IsEquiv.discreteNormalization_eq {v₁ : Valuation R Γ₁} {v₂ : Valuation R Γ₂}
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂) :
    v₁.discreteNormalization = v₂.discreteNormalization := by
  ext x
  rw [discreteNormalization_apply, discreteNormalization_apply, ← h.orderMonoidIso₀_spec x,
    h.valueGroup₀_equiv_withZeroMulInt_orderMonoidIso₀]

/-- *Equivalent rank-one discrete valuations on a ring have equal {name}`intAddVal`.* -/
theorem IsEquiv.intAddVal_eq {v₁ : Valuation R Γ₁} {v₂ : Valuation R Γ₂}
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂) :
    v₁.intAddVal = v₂.intAddVal := by
  rw [intAddVal_def, intAddVal_def, h.discreteNormalization_eq]

/-- *Equivalent rank-one discrete valuations on a ring have equal {name}`normalizedRealAddVal`.* -/
theorem IsEquiv.normalizedRealAddVal_eq {v₁ : Valuation R Γ₁} {v₂ : Valuation R Γ₂}
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂) :
    v₁.normalizedRealAddVal = v₂.normalizedRealAddVal := by
  rw [normalizedRealAddVal_def, normalizedRealAddVal_def, h.intAddVal_eq]

end IsEquiv

section SurjectiveWithZeroMulInt

/-- A surjective $`\mathbb{Z}^{m0}`-valued discrete valuation equals its own
{name}`discreteNormalization`. -/
@[simp]
theorem discreteNormalization_eq_self_of_surjective {u : Valuation R ℤᵐ⁰} [u.IsRankOneDiscrete]
    (hu : Function.Surjective u) : u.discreteNormalization = u :=
  Valuation.ext fun x ↦
    IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hu x

/-- The normalized integer additive valuation of a surjective $`\mathbb{Z}^{m0}`-valued valuation is
{lean}`u.addVal`.
-/
@[simp]
theorem intAddVal_eq_addVal_of_surjective {u : Valuation R ℤᵐ⁰} [u.IsRankOneDiscrete]
    (hu : Function.Surjective u) : u.intAddVal = u.addVal := by
  rw [intAddVal_def, discreteNormalization_eq_self_of_surjective hu]

end SurjectiveWithZeroMulInt

end Ring

section DivisionRing

variable {F Γ : Type*} [DivisionRing F] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation F Γ) [v.IsRankOneDiscrete]

/-- On a division ring, {lean}`v.discreteNormalization` is surjective onto $`\mathbb{Z}^{m0}`. -/
theorem discreteNormalization_surjective : Function.Surjective v.discreteNormalization :=
  (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v).surjective.comp
    (ValueGroup₀.restrict₀_surjective (f := (v : F →*₀ Γ)))

/-- On a division ring, {lean}`v.intAddVal` is surjective onto {lean}`WithTop ℤ`. -/
theorem intAddVal_surjective : Function.Surjective v.intAddVal := by
  have hcomp : (v.intAddVal : F → WithTop ℤ) =
      WithZero.orderAddIsoWithTop ℤ ∘ OrderDual.toDual ∘ Additive.ofMul ∘ v.discreteNormalization :=
    funext fun x ↦ (v.intAddVal_apply x).trans (WithZero.orderAddIsoWithTop_apply _).symm
  rw [hcomp]
  exact (WithZero.orderAddIsoWithTop ℤ).surjective.comp <|
    OrderDual.toDual.surjective.comp <|
      Additive.ofMul.surjective.comp v.discreteNormalization_surjective

/-- On a division ring, {lean}`v.intAddVal x` equals {lean}`ord v.discreteNormalization x` for every
nonzero {lean}`x`. -/
theorem intAddVal_of_ne_zero {x : F} (hx : x ≠ 0) :
    v.intAddVal x = (ord v.discreteNormalization x : WithTop ℤ) :=
  v.intAddVal_of_map_ne_zero (v.ne_zero_iff.mpr hx)

/-- On a division ring, {lean}`v.normalizedRealAddVal x` equals
{lean}`(ord v.discreteNormalization x : ℝ)` for $`x \ne 0`.
-/
theorem normalizedRealAddVal_of_ne_zero {x : F} (hx : x ≠ 0) :
    v.normalizedRealAddVal x = ((ord v.discreteNormalization x : ℝ) : WithTop ℝ) :=
  v.normalizedRealAddVal_of_map_ne_zero (v.ne_zero_iff.mpr hx)

end DivisionRing

section Field

variable {K R Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) [hv : v.IsRankOneDiscrete]

/-- {lean}`v.discreteNormalization` has the same valuation subring as {lean}`v`. -/
@[simp]
theorem valuationSubring_discreteNormalization :
    v.discreteNormalization.valuationSubring = v.valuationSubring :=
  (isEquiv_iff_valuationSubring _ _).mp v.isEquiv_discreteNormalization

/-- If {lean}`R` is a discrete valuation ring of integers for {lean}`v`, every irreducible element
of {lean}`R` maps to a uniformizer of {lean}`v` in {lean}`K`. -/
theorem Integers.isUniformizer_algebraMap_of_irreducible [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] {v : Valuation K Γ} [v.IsRankOneDiscrete]
    (hvR : v.Integers R) {ϖ : R} (hϖ : Irreducible ϖ) :
    v.IsUniformizer (algebraMap R K ϖ) := by
  refine isUniformizer_of_maximalIdeal_eq_span v (r := ⟨algebraMap R K ϖ, hvR.map_le_one ϖ⟩) ?_
  ext x
  obtain ⟨r, hr⟩ := hvR.exists_of_le_one x.property
  rw [Valuation.mem_maximalIdeal_iff, Ideal.mem_span_singleton,
    (Valuation.valuationSubring.integers v).dvd_iff_le,
    ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, ← hr]
  refine ⟨fun hlt ↦ hvR.dvd_iff_le.mp ?_,
    fun hle ↦ hle.trans_lt (hvR.valuation_irreducible_lt_one hϖ)⟩
  rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq, IsLocalRing.mem_maximalIdeal]
  exact fun hu ↦ hlt.ne (hvR.one_of_isUnit hu)

/-- *Compatibility with {name}`IsDiscreteValuationRing.addVal`.* For any discrete valuation ring
{lean}`R` of integers for {lean}`v` on {lean}`K`, {lean}`v.intAddVal` on {lean}`algebraMap R K r`
agrees with {lean}`IsDiscreteValuationRing.addVal R r` cast from $`\mathbb{N}` to $`\mathbb{Z}`. -/
theorem Integers.intAddVal_algebraMap_eq_map_addVal [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] {v : Valuation K Γ} [v.IsRankOneDiscrete]
    (hvR : v.Integers R) (r : R) :
    v.intAddVal (algebraMap R K r) = (IsDiscreteValuationRing.addVal R r).map ((↑) : ℕ → ℤ) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  simp [IsDiscreteValuationRing.addVal_def' u hϖ n,
    (hvR.isUniformizer_algebraMap_of_irreducible hϖ).intAddVal_eq_one, hvR.one_of_isUnit u.isUnit]

/-- *Compatibility with {name}`IsDiscreteValuationRing.addVal`.* For any discrete valuation ring
{lean}`R` of integers for {lean}`v` on {lean}`K`, {lean}`v.normalizedRealAddVal` on
{lean}`algebraMap R K r` agrees with {lean}`IsDiscreteValuationRing.addVal R r` cast from
$`\mathbb{N}` to $`\mathbb{R}`. -/
theorem Integers.normalizedRealAddVal_algebraMap_eq_map_addVal [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] {v : Valuation K Γ} [v.IsRankOneDiscrete]
    (hvR : v.Integers R) (r : R) :
    v.normalizedRealAddVal (algebraMap R K r) =
      (IsDiscreteValuationRing.addVal R r).map ((↑) : ℕ → ℝ) := by
  rw [normalizedRealAddVal_eq_map, hvR.intAddVal_algebraMap_eq_map_addVal]
  exact (WithTop.map_map ((↑) : ℤ → ℝ) ((↑) : ℕ → ℤ) _).trans
    (congrArg (WithTop.map · _) (funext Int.cast_natCast))

/-- On {lean}`v.valuationSubring`, {lean}`v.intAddVal` is {name}`IsDiscreteValuationRing.addVal`
cast to $`\mathbb{Z}`. -/
theorem intAddVal_coe_valuationSubring (x : v.valuationSubring) :
    v.intAddVal (x : K) =
      (IsDiscreteValuationRing.addVal v.valuationSubring x).map ((↑) : ℕ → ℤ) :=
  (Valuation.valuationSubring.integers v).intAddVal_algebraMap_eq_map_addVal x

/-- On {lean}`v.valuationSubring`, {lean}`v.normalizedRealAddVal` is
{name}`IsDiscreteValuationRing.addVal` cast to $`\mathbb{R}`. -/
theorem normalizedRealAddVal_coe_valuationSubring (x : v.valuationSubring) :
    v.normalizedRealAddVal (x : K) =
      (IsDiscreteValuationRing.addVal v.valuationSubring x).map ((↑) : ℕ → ℝ) :=
  (Valuation.valuationSubring.integers v).normalizedRealAddVal_algebraMap_eq_map_addVal x

end Field

end Valuation

namespace AddValuation

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- A real additive valuation {lean}`w` on the fraction field {lean}`K` of a discrete valuation ring
{lean}`R` that restricts to {lean}`IsDiscreteValuationRing.addVal R` takes integer values away from
$`0`: writing $`x = a / b`, {lean}`w x` is the difference of the natural numbers $`w(a)` and
$`w(b)`. -/
theorem exists_int_of_algebraMap_eq_map_addVal {w : AddValuation K (WithTop ℝ)}
    (hw : ∀ r : R, w (algebraMap R K r) = (IsDiscreteValuationRing.addVal R r).map ((↑) : ℕ → ℝ))
    {x : K} (hx : x ≠ 0) : ∃ n : ℤ, w x = ((n : ℝ) : WithTop ℝ) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
    (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr ha0)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (nonZeroDivisors.ne_zero hb))
  have hsum : w (algebraMap R K a) = w (algebraMap R K a / algebraMap R K b) +
      w (algebraMap R K b) := by
    rw [← AddValuation.map_mul, div_mul_cancel₀ _ hb0]
  rw [hw, hw, ← hm, ← hk, ENat.map_natCast, ENat.map_natCast] at hsum
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
    (w.ne_top_iff.mpr hx : w (algebraMap R K a / algebraMap R K b) ≠ ⊤)
  rw [← ht, ← WithTop.coe_add, WithTop.coe_eq_coe] at hsum
  refine ⟨m - k, ?_⟩
  rw [← ht, WithTop.coe_eq_coe]
  push_cast
  linarith

end AddValuation
