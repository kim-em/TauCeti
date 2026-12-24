/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.RingTheory.Valuation.ToAdditive
import scripts.DocRoles

set_option doc.verso true

/-!
# Places from additive order functions

Order functions met in analysis are usually additive: the order of vanishing
$`\operatorname{ord}_x f` of a meromorphic function at a point is an additive valuation
{forward_lean}`F → WithTop ℤ`, with $`\operatorname{ord}_x 0 = \top`. A place of $`F / k`
({name}`TauCeti.Place`) is stored multiplicatively, as a normalized valuation
$`F \to \mathbb{Z}^{m0}`. This file converts the first into the second: a surjective additive
valuation {forward_lean}`v : F → WithTop ℤ` vanishing on the nonzero constants of $`k` is the place
whose valuation is $`f \mapsto \exp(-v(f))`, sending $`\top` to $`0` ({name}`AddValuation.expNeg`).

## Main definitions

* {forward}`TauCeti.Place.ofAddValuation`: the place of $`F / k` with additive order function $`v`.

## Main results

* {forward}`TauCeti.Place.ord_ofAddValuation`: the order function of
  {name (full := TauCeti.Place.ofAddValuation)}`ofAddValuation` $`v` is $`v`, read in $`\mathbb{Z}`
  with the junk value $`0` at $`f = 0`.
* {forward}`TauCeti.Place.ofAddValuation_inj`: two additive valuations give the same place exactly
  when they are equal.
-/

public section

open scoped WithZero

namespace TauCeti

namespace Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- *The place of an additive order function.* A surjective additive valuation
{lean}`v : F → WithTop ℤ` that vanishes on the nonzero constants is a place of $`F / k`, whose
valuation is $`f \mapsto \exp(-v(f))`. Its order function is {lean}`v`
({forward}`TauCeti.Place.ord_ofAddValuation`). -/
noncomputable def ofAddValuation (v : AddValuation F (WithTop ℤ)) (hv : Function.Surjective v)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 0) : Place k F where
  valuation := v.expNeg
  valuation_surjective γ := by
    induction γ using WithZero.expRecOn with
    | zero => exact ⟨0, by rw [map_zero]⟩
    | exp n =>
      obtain ⟨f, hf⟩ := hv (-n : ℤ)
      exact ⟨f, by rw [← neg_neg n, AddValuation.expNeg_eq_exp_iff, hf]⟩
  isTrivialOn := ⟨fun c hc ↦ AddValuation.expNeg_eq_one_iff.mpr (hk c hc)⟩

variable {v : AddValuation F (WithTop ℤ)} {hv : Function.Surjective v}
  {hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 0}

/-- The valuation of {name (full := TauCeti.Place.ofAddValuation)}`ofAddValuation` $`v` is
$`f \mapsto \exp(-v(f))`. -/
@[simp]
theorem valuation_ofAddValuation : (ofAddValuation v hv hk).valuation = v.expNeg :=
  (rfl)

/-- The valuation of {name (full := TauCeti.Place.ofAddValuation)}`ofAddValuation` $`v` at a
function of finite order {lean}`n` is $`\exp (-n)`. -/
theorem valuation_ofAddValuation_of_eq_coe {f : F} {n : ℤ} (hf : v f = n) :
    (ofAddValuation v hv hk).valuation f = WithZero.exp (-n) :=
  AddValuation.expNeg_eq_exp_iff.mpr hf

/-- *The order function of {name (full := TauCeti.Place.ofAddValuation)}`ofAddValuation` $`v` is
{lean}`v`*, read in $`\mathbb{Z}`: the value $`\top`, taken only at $`0`, becomes the junk value
$`\operatorname{ord}_P 0 = 0`. -/
@[simp]
theorem ord_ofAddValuation (f : F) : (ofAddValuation v hv hk).ord f = (v f).untopD 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hf)
  rw [ord_def, valuation_ofAddValuation_of_eq_coe hn.symm, WithZero.log_exp, neg_neg, ← hn,
    WithTop.untopD_coe]

/-- For $`f \ne 0`, the order of {lean}`f` at
{name (full := TauCeti.Place.ofAddValuation)}`ofAddValuation` $`v` is {lean}`v f`. -/
theorem coe_ord_ofAddValuation {f : F} (hf : f ≠ 0) :
    ((ofAddValuation v hv hk).ord f : WithTop ℤ) = v f := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hf)
  rw [ord_ofAddValuation, ← hn, WithTop.untopD_coe]

/-- A function is integral at {name (full := TauCeti.Place.ofAddValuation)}`ofAddValuation` $`v`
exactly when its additive order is nonnegative. -/
theorem mem_integers_ofAddValuation_iff {f : F} :
    f ∈ (ofAddValuation v hv hk).integers ↔ 0 ≤ v f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [mem_integers_iff_ord_nonneg, ← WithTop.coe_le_coe, coe_ord_ofAddValuation hf,
    WithTop.coe_zero]

/-- *Two additive valuations give the same place exactly when they are equal.* -/
@[simp]
theorem ofAddValuation_inj {w : AddValuation F (WithTop ℤ)} {hw : Function.Surjective w}
    {hk' : ∀ c : k, c ≠ 0 → w (algebraMap k F c) = 0} :
    ofAddValuation v hv hk = ofAddValuation w hw hk' ↔ v = w := by
  refine ⟨fun h ↦ AddValuation.ext fun f ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [← coe_ord_ofAddValuation (hv := hv) (hk := hk) hf,
    ← coe_ord_ofAddValuation (hv := hw) (hk := hk') hf, h]

end Place

end TauCeti
