/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.AbsoluteValue.Rpow
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import Mathlib.Analysis.Normed.Field.Ultra
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.NumberField.PlacesOver.Place
import scripts.DocRoles

set_option doc.verso true

/-!
# Archimedean absolute values as powers of infinite places

Let $`v` be an archimedean real absolute value on a field $`K`, that is, one with
$`\neg \operatorname{IsNonarchimedean}(v)`. By Ostrowski's theorem it is a power $`v = v_0^t` of an
infinite place $`v_0` of $`K` ({forward}`AbsoluteValue.exists_infinitePlace_rpow_eq`). The place
$`v_0` is unique ({forward}`AbsoluteValue.infinitePlace`, characterized by
{forward}`AbsoluteValue.infinitePlace_eq_iff`), and since every infinite place takes the value $`2`
at $`2`, the exponent is $`t = \log_2 (v 2)` ({forward}`AbsoluteValue.apply_eq_infinitePlace_rpow`).
The triangle inequality at $`1 + 1` forces $`0 < t \le 1`.

For a field extension $`L / K`, raising an infinite place $`w` of $`L` above $`v_0` to the same
power $`t` gives an absolute value {forward}`AbsoluteValue.archExtension` applied to hv and $`w` of
$`L` above $`v`. These are all the absolute values of $`L` above $`v`
({forward}`AbsoluteValue.exists_archExtension_eq`), each obtained from exactly one $`w`
({forward}`AbsoluteValue.archExtension_injective`). When $`L / K` is finite, raising the norm
formula at the infinite place $`v_0`
({name}`NumberField.InfinitePlace.prod_placesOver_pow_mult_eq_apply_norm`) to the power $`t` gives
the norm formula at $`v`:

$`\prod_{w \mid v_0} \operatorname{archExtension}(hv, w, y)^{m_w} = v(N_{L/K}(y))^{m_{v_0}}`

({forward}`AbsoluteValue.prod_archExtension_pow_mult`), where $`m` is the multiplicity of an
infinite place. This is the archimedean counterpart of
{name (scope := "TauCeti.Analysis.AbsoluteValue.Extension")}`AbsoluteValue.prod_extension_pow_finrank`,
for families of absolute values such as those of a generalized global field, whose archimedean
members are only required to be archimedean absolute values, not infinite places.

## Main definitions

* {forward}`AbsoluteValue.infinitePlace` applied to hv: the infinite place of which $`v` is a power.
* {forward}`AbsoluteValue.archExtension` applied to hv and $`w`: the power $`w^{\log_2 (v(2))}` of
  an infinite place $`w` of an extension field.

## Main results

* {forward}`AbsoluteValue.exists_infinitePlace_rpow_eq`,
  {forward}`AbsoluteValue.apply_eq_infinitePlace_rpow`: $`v` is a power of an infinite place, with
  exponent $`\log_2 (v 2) \in (0, 1]`.
* {forward}`AbsoluteValue.exists_archExtension_eq`,
  {forward}`AbsoluteValue.archExtension_injective`: the absolute values of $`L` above $`v` are the
  {forward}`AbsoluteValue.archExtension` applied to hv and $`w` with $`w` above
  {forward}`AbsoluteValue.infinitePlace` of $`v` applied to hv, each obtained once.
* {forward}`AbsoluteValue.prod_archExtension_pow_mult`: the norm formula at $`v`.

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press, 2006,
  §1.2 (Theorem 1.2.4, Ostrowski's theorem) and §1.3.
* B. Conrad, _Chow's K/k-image and K/k-trace, and the Lang–Néron theorem_, Enseign. Math. 52
  (2006), §8, pp. 28–29.
-/

public section

open NumberField

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

/-- *Ostrowski's theorem for archimedean absolute values.* An archimedean real absolute value of
a field is a positive real power of an infinite place. -/
theorem exists_infinitePlace_rpow_eq (hv : ¬ IsNonarchimedean v) :
    ∃ (v₀ : InfinitePlace K) (t : ℝ), 0 < t ∧ ∀ x, v x = v₀ x ^ t := by
  have : CharZero K := charZero_of_not_isNonarchimedean hv
  -- `v` is bounded on the integers unless its restriction to `ℚ` is nontrivial.
  have hnt : (v.under ℚ).IsNontrivial := by
    by_contra h
    refine hv (AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one.mpr fun n ↦ ?_)
    rcases eq_or_ne (n : ℚ) 0 with hn | hn
    · simp [show (n : K) = 0 by exact_mod_cast hn]
    · have := (v.under ℚ).not_isNontrivial_iff.mp h _ hn
      rw [under_apply, map_natCast] at this
      exact this.le
  have hp : ¬ IsNonarchimedean (v.toPlace hnt).val :=
    fun h ↦ hv ((isEquiv_toPlace hnt).isNonarchimedean_iff.mpr h)
  obtain ⟨t, ht, h⟩ := isEquiv_iff_exists_rpow_eq.mp (isEquiv_toPlace hnt).symm
  exact ⟨Place.infinitePlaceEquiv K ⟨_, hp⟩, t, ht, fun x ↦ by
    rw [← congrFun h x, Place.infinitePlaceEquiv_apply, Place.coe_apply]⟩

/-- The infinite place of which an archimedean absolute value {lean}`v` is a positive real power. -/
noncomputable def infinitePlace (hv : ¬ IsNonarchimedean v) : InfinitePlace K :=
  (exists_infinitePlace_rpow_eq hv).choose

/-- An archimedean absolute value {lean}`v` is the power $`v_0^{\log_2 (v(2))}` of its infinite
place $`v_0`. -/
theorem apply_eq_infinitePlace_rpow (hv : ¬ IsNonarchimedean v) (x : K) :
    v x = v.infinitePlace hv x ^ Real.logb 2 (v 2) := by
  obtain ⟨t, -, ht⟩ := (exists_infinitePlace_rpow_eq hv).choose_spec
  rw [ht 2, InfinitePlace.map_ofNat, Real.logb_rpow two_pos (by norm_num)]
  exact ht x

/-- The exponent $`\log_2 (v 2)` of an archimedean absolute value {lean}`v` is positive. -/
theorem logb_two_apply_two_pos (hv : ¬ IsNonarchimedean v) : 0 < Real.logb 2 (v 2) := by
  obtain ⟨t, ht, h⟩ := (exists_infinitePlace_rpow_eq hv).choose_spec
  rwa [h 2, InfinitePlace.map_ofNat, Real.logb_rpow two_pos (by norm_num)]

/-- An archimedean absolute value is equivalent to its infinite place. -/
theorem isEquiv_infinitePlace (hv : ¬ IsNonarchimedean v) : v.IsEquiv (v.infinitePlace hv).val :=
  (isEquiv_iff_exists_rpow_eq.mpr ⟨Real.logb 2 (v 2), logb_two_apply_two_pos hv,
    funext fun x ↦ (apply_eq_infinitePlace_rpow hv x).symm⟩).symm

/-- The infinite place of an archimedean absolute value {lean}`v` is the unique infinite place
equivalent to {lean}`v`. -/
theorem infinitePlace_eq_iff (hv : ¬ IsNonarchimedean v) {w : InfinitePlace K} :
    v.infinitePlace hv = w ↔ v.IsEquiv w.val := by
  refine ⟨fun h ↦ h ▸ isEquiv_infinitePlace hv, fun h ↦ ?_⟩
  exact InfinitePlace.eq_iff_isEquiv.mpr ((isEquiv_infinitePlace hv).symm.trans h)

/-- The infinite place of an infinite place, seen as an archimedean absolute value, is itself. -/
@[simp]
theorem infinitePlace_val (w : InfinitePlace K) : w.val.infinitePlace w.not_isNonarchimedean = w :=
  (infinitePlace_eq_iff _).mpr .rfl

/-! ### Extensions to a field extension -/

variable {L : Type*} [Field L]

/-- For an archimedean absolute value {lean}`v` of {lean}`K` and an infinite place {lean}`w` of a
field {lean}`L`, the absolute value $`w^{\log_2 (v(2))}` of {lean}`L`. When {lean}`w` lies over
{lean}`v.infinitePlace hv` it lies over {lean}`v` ({forward}`AbsoluteValue.liesOver_archExtension`),
and every absolute value of {lean}`L` over {lean}`v` is of this form
({forward}`AbsoluteValue.exists_archExtension_eq`). -/
noncomputable def archExtension (hv : ¬ IsNonarchimedean v) (w : InfinitePlace L) :
    AbsoluteValue L ℝ :=
  w.val.rpow (logb_two_apply_two_pos hv)
    (w.val.rpow_add_le_of_le_one (logb_two_apply_two_pos hv).le logb_two_apply_two_le_one)

@[simp]
theorem archExtension_apply (hv : ¬ IsNonarchimedean v) (w : InfinitePlace L) (y : L) :
    archExtension hv w y = w y ^ Real.logb 2 (v 2) :=
  w.val.rpow_apply _ _ y

/-- Different infinite places give different absolute values {forward}`AbsoluteValue.archExtension`
applied to hv and $`w`. -/
theorem archExtension_injective (hv : ¬ IsNonarchimedean v) :
    Function.Injective (archExtension (L := L) hv) := fun w w' h ↦
  InfinitePlace.ext _ _ fun y ↦ Real.rpow_left_injOn (logb_two_apply_two_pos hv).ne'
    (w.val.nonneg y) (w'.val.nonneg y) (by
      have := congrArg (· y) h
      simp only [archExtension_apply] at this
      exact this)

@[simp]
theorem archExtension_inj (hv : ¬ IsNonarchimedean v) {w w' : InfinitePlace L} :
    archExtension hv w = archExtension hv w' ↔ w = w' :=
  (archExtension_injective hv).eq_iff

variable [Algebra K L]

/-- {lean}`AbsoluteValue.archExtension hv w` lies over {lean}`v` when {lean}`w` lies over the
infinite place of {lean}`v`. -/
instance liesOver_archExtension (hv : ¬ IsNonarchimedean v) (w : InfinitePlace L)
    [w.LiesOver (v.infinitePlace hv)] : (archExtension hv w).LiesOver v :=
  ⟨AbsoluteValue.ext fun a ↦ by
    rw [under_apply, archExtension_apply, InfinitePlace.coe_apply,
      LiesOver.apply_algebraMap (v.infinitePlace hv).val, ← InfinitePlace.coe_apply,
      ← apply_eq_infinitePlace_rpow]⟩

/-- Every absolute value {lean}`u` of {lean}`L` lying over an archimedean absolute value {lean}`v`
of {lean}`K` is {forward}`AbsoluteValue.archExtension` applied to hv and $`w` for an infinite place
$`w` of {lean}`L` over the infinite place of {lean}`v`. -/
theorem exists_archExtension_eq (hv : ¬ IsNonarchimedean v) (u : AbsoluteValue L ℝ)
    [u.LiesOver v] :
    ∃ w : InfinitePlace L, w.LiesOver (v.infinitePlace hv) ∧ archExtension hv w = u := by
  have hu : ¬ IsNonarchimedean u := (isNonarchimedean_iff_of_liesOver u v).not.mpr hv
  -- `u` and `v` agree at `2`, so they have the same exponent.
  have h2 : u 2 = v 2 := by
    rw [← map_ofNat (algebraMap K L) 2]
    exact LiesOver.apply_algebraMap v 2
  have ht := logb_two_apply_two_pos hv
  refine ⟨u.infinitePlace hu, ⟨AbsoluteValue.ext fun a ↦ ?_⟩, AbsoluteValue.ext fun y ↦ ?_⟩
  · have h := (apply_eq_infinitePlace_rpow hu (algebraMap K L a)).symm.trans
      ((LiesOver.apply_algebraMap v a).trans (apply_eq_infinitePlace_rpow hv a))
    rw [h2] at h
    rw [under_apply]
    exact Real.rpow_left_injOn ht.ne' ((u.infinitePlace hu).val.nonneg _)
      ((v.infinitePlace hv).val.nonneg a) h
  · rw [archExtension_apply, ← h2, ← apply_eq_infinitePlace_rpow]

variable [FiniteDimensional K L]

/-- *The norm formula at an archimedean absolute value.* For a finite extension $`L / K`, an
archimedean absolute value {lean}`v` of {lean}`K` with infinite place $`v_0` and $`y \in L`, the
product over the infinite places $`w \mid v_0` of {lean}`L` of
$`\operatorname{archExtension}(hv, w, y)^{m_w}` is $`v (N_{L/K} y)^m_{v_0}`, where $`m` denotes the
multiplicity of an infinite place. -/
theorem prod_archExtension_pow_mult (hv : ¬ IsNonarchimedean v)
    [Fintype ((v.infinitePlace hv).placesOver L)] (y : L) :
    ∏ w ∈ ((v.infinitePlace hv).placesOver L).toFinset, archExtension hv w y ^ w.mult =
      v (Algebra.norm K y) ^ (v.infinitePlace hv).mult := by
  have h : ∀ w ∈ ((v.infinitePlace hv).placesOver L).toFinset,
      archExtension hv w y ^ w.mult = (w y ^ w.mult) ^ Real.logb 2 (v 2) := fun w _ ↦ by
    rw [archExtension_apply]
    exact Real.rpow_pow_comm (w.val.nonneg y) _ _
  rw [Finset.prod_congr rfl h, Real.finsetProd_rpow _ _ fun w _ ↦ pow_nonneg (w.val.nonneg y) _,
    InfinitePlace.prod_placesOver_pow_mult_eq_apply_norm,
    apply_eq_infinitePlace_rpow hv (Algebra.norm K y)]
  exact (Real.rpow_pow_comm ((v.infinitePlace hv).val.nonneg _) _ _).symm

end AbsoluteValue
