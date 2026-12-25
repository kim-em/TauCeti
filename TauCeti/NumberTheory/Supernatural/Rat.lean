/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Rat.Lemmas
public import TauCeti.NumberTheory.Supernatural
import TauCeti.Data.Rat.NumDenDvd
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational subgroup of a supernatural number

For a supernatural number $`\nu`, let $`Q_{\nu}` be the set of rationals $`a / b` with
$`a \in \mathbb{Z}`, $`b \in \mathbb{N}+` and $`b \mid \nu`, that is
{forward_lean (ns := TauCeti.Supernatural)}`ofNat b ≤ ν`. Equivalently, $`Q_{\nu}` consists of the
rationals whose reduced denominator divides $`\nu`. It is an additive subgroup of $`\mathbb{Q}`,
since the denominator of a sum divides the lcm of the denominators; it contains $`\mathbb{Z} = Q_1`,
grows with $`\nu`, and determines $`\nu`: $`Q_{\nu} \le Q_{\mu}` exactly when $`\nu \le \mu`.

For a UHF algebra with supernatural invariant $`\nu`, the ordered $`K_0`-group with its unit is
$`(Q_{\nu}, Q_{\nu} \cap \mathbb{Q}\ge0, 1)` (Glimm's classification). This file records the
number-theoretic side.

## Main definitions

* {forward_lean}`TauCeti.Supernatural.ratSubgroup ν`: the additive subgroup $`Q_{\nu}` of
  $`\mathbb{Q}`.

## Main statements

* {forward}`TauCeti.Supernatural.mem_ratSubgroup_iff_exists`: $`Q_{\nu}` consists of the $`a / b`
  with {forward_lean (ns := TauCeti.Supernatural)}`ofNat b ≤ ν`.
* {forward}`TauCeti.Supernatural.ratSubgroup_le_ratSubgroup_iff`:
  $`Q_{\nu} \le Q_{\mu} \leftrightarrow \nu \le \mu`; in particular
  {forward (full := TauCeti.Supernatural.ratSubgroup)}`ratSubgroup` is injective
  ({forward (full := TauCeti.Supernatural.ratSubgroup_injective)}`ratSubgroup_injective`).
* {forward}`TauCeti.Supernatural.mem_ratSubgroup_one_iff`,
  {forward (full := TauCeti.Supernatural.ratSubgroup_top)}`ratSubgroup_top`,
  {forward (full := TauCeti.Supernatural.mem_ratSubgroup_ofNat_iff)}`mem_ratSubgroup_ofNat_iff`,
  {forward (full := TauCeti.Supernatural.mem_ratSubgroup_primePower_top_iff)}`mem_ratSubgroup_primePower_top_iff`:
  $`Q_1 = \mathbb{Z}`, $`Q_{\top} = \mathbb{Q}`,
  $`Q_{\operatorname{ofNat}(n)} = \frac{1}{n} \mathbb{Z}` and $`Q_{p^{\infty}} = \mathbb{Z}[1/p]`.

## References

* J. G. Glimm, _On a certain class of operator algebras_, Trans. Amer. Math. Soc. 95 (1960),
  318–340.
-/

public section

namespace TauCeti

namespace Supernatural

/-- The additive subgroup $`Q_{\nu}` of $`\mathbb{Q}` attached to a supernatural number {lean}`ν`:
the rationals whose reduced denominator $`b` satisfies {forward_lean}`ofNat b ≤ ν`, that is,
$`b \mid \nu`. -/
def ratSubgroup (ν : Supernatural) : AddSubgroup ℚ where
  carrier := {x | ofNat x.pnatDen ≤ ν}
  zero_mem' := by simp [Rat.pnatDen_zero, one_eq_bot]
  add_mem' {x y} hx hy := by
    have h : (x + y).pnatDen ∣ PNat.lcm x.pnatDen y.pnatDen := by
      rw [PNat.dvd_iff, PNat.lcm_coe, Rat.coe_pnatDen, Rat.coe_pnatDen, Rat.coe_pnatDen]
      exact Rat.add_den_dvd_lcm x y
    exact (ofNat_le_ofNat_iff.2 h).trans (by rw [ofNat_lcm]; exact sup_le hx hy)
  neg_mem' {x} hx := by
    have h : (-x).pnatDen = x.pnatDen := PNat.coe_injective (by simp [Rat.coe_pnatDen])
    simpa [h] using hx

variable {ν μ : Supernatural}

/-- A rational lies in $`Q_{\nu}` exactly when its reduced denominator divides {lean}`ν`. -/
@[simp]
theorem mem_ratSubgroup_iff {x : ℚ} : x ∈ ratSubgroup ν ↔ ofNat x.pnatDen ≤ ν :=
  Iff.rfl

/-- $`Q_{\nu}` grows with $`\nu`. -/
theorem ratSubgroup_mono : Monotone ratSubgroup :=
  fun _ _ h _ hx ↦ (mem_ratSubgroup_iff.1 hx).trans h

/-- *Check.* $`Q_{\operatorname{ofNat}(n)} = \frac{1}{n} \mathbb{Z}`: a rational lies in it exactly
when {lean}`(n : ℚ) * x` is an integer. -/
theorem mem_ratSubgroup_ofNat_iff (n : ℕ+) {x : ℚ} :
    x ∈ ratSubgroup (ofNat n) ↔ ∃ a : ℤ, x = a / n := by
  rw [mem_ratSubgroup_iff, ofNat_le_ofNat_iff, PNat.dvd_iff, Rat.coe_pnatDen,
    Rat.den_dvd_iff_exists_eq_intCast_div n.ne_zero]

/-- $`Q_{\nu}` consists of the rationals $`a / b` with $`a \in \mathbb{Z}`, $`b \in \mathbb{N}+` and
{forward_lean}`ofNat b ≤ ν`. -/
theorem mem_ratSubgroup_iff_exists {x : ℚ} :
    x ∈ ratSubgroup ν ↔ ∃ (a : ℤ) (b : ℕ+), ofNat b ≤ ν ∧ x = a / b := by
  refine ⟨fun hx ↦ ⟨x.num, x.pnatDen, hx, ?_⟩, ?_⟩
  · rw [Rat.coe_pnatDen, Rat.num_div_den]
  · rintro ⟨a, b, hb, rfl⟩
    exact ratSubgroup_mono hb ((mem_ratSubgroup_ofNat_iff b).2 ⟨a, rfl⟩)

/-- $`1 / b` lies in $`Q_{\nu}` exactly when {lean}`ofNat b ≤ ν`. -/
theorem inv_mem_ratSubgroup_iff (b : ℕ+) : ((b : ℚ))⁻¹ ∈ ratSubgroup ν ↔ ofNat b ≤ ν := by
  have h : ((b : ℚ))⁻¹.pnatDen = b := by
    rw [Rat.pnatDen_eq_iff_den_eq, Rat.inv_natCast_den]
    simp
  rw [mem_ratSubgroup_iff, h]

/-- *$`Q_{\nu}` determines {lean}`ν`.* $`Q_{\nu} \le Q_{\mu}` exactly when $`\nu \le \mu`. -/
@[simp]
theorem ratSubgroup_le_ratSubgroup_iff : ratSubgroup ν ≤ ratSubgroup μ ↔ ν ≤ μ := by
  refine ⟨fun h ↦ le_iff.2 fun p ↦ ?_, fun h ↦ ratSubgroup_mono h⟩
  by_contra hlt
  rw [not_le] at hlt
  -- `μ p = k` is finite and `p ^ (k + 1) ∣ ν`, but `p ^ (k + 1) ∤ μ`.
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (hlt.trans_le le_top).ne
  have hν : ofNat ((p : ℕ+) ^ (k + 1)) ≤ ν := by
    rw [ofNat_prime_pow_le_iff, Nat.cast_add, Nat.cast_one, hk]
    exact Order.add_one_le_of_lt (hk ▸ hlt)
  have hμ := (inv_mem_ratSubgroup_iff _).1 (h ((inv_mem_ratSubgroup_iff _).2 hν))
  rw [ofNat_prime_pow_le_iff, ← hk, Nat.cast_le] at hμ
  omega

/-- {name}`ratSubgroup` is injective: $`Q_{\nu}` determines $`\nu`. -/
theorem ratSubgroup_injective : Function.Injective ratSubgroup := fun _ _ h ↦
  le_antisymm (ratSubgroup_le_ratSubgroup_iff.1 h.le) (ratSubgroup_le_ratSubgroup_iff.1 h.ge)

/-- $`Q_{\nu} = Q_{\mu}` exactly when $`\nu = \mu`. -/
@[simp]
theorem ratSubgroup_inj : ratSubgroup ν = ratSubgroup μ ↔ ν = μ :=
  ratSubgroup_injective.eq_iff

/-- $`Q_1 = \mathbb{Z}`. -/
theorem mem_ratSubgroup_one_iff {x : ℚ} : x ∈ ratSubgroup 1 ↔ ∃ a : ℤ, x = a := by
  simpa [-mem_ratSubgroup_iff] using mem_ratSubgroup_ofNat_iff 1 (x := x)

/-- Every integer lies in $`Q_{\nu}`; in particular the unit $`1` of the $`K_0`-group does. -/
theorem intCast_mem_ratSubgroup (a : ℤ) : (a : ℚ) ∈ ratSubgroup ν :=
  ratSubgroup_mono (one_eq_bot ▸ bot_le) (mem_ratSubgroup_one_iff.2 ⟨a, rfl⟩)

/-- *Check.* $`Q_{\top} = \mathbb{Q}`. -/
@[simp]
theorem ratSubgroup_top : ratSubgroup ⊤ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_ratSubgroup_iff.2 le_top

/-- *Check.* $`Q_{p^{\infty}} = \mathbb{Z}[1/p]`: a rational lies in it exactly when it is
$`a / p^k`. -/
theorem mem_ratSubgroup_primePower_top_iff (p : Nat.Primes) {x : ℚ} :
    x ∈ ratSubgroup (primePower p ⊤) ↔ ∃ (a : ℤ) (k : ℕ), x = a / (p : ℕ) ^ k := by
  rw [mem_ratSubgroup_iff_exists]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    obtain ⟨k, hk⟩ := ofNat_le_primePower_top_iff.1 hb
    exact ⟨a, k, by rw [hk, Nat.cast_pow]⟩
  · rintro ⟨a, k, rfl⟩
    exact ⟨a, (p : ℕ+) ^ k, ofNat_le_primePower_top_iff.2
      ⟨k, by rw [PNat.pow_coe, Nat.Primes.coe_pnat_nat]⟩,
      by simp [Nat.Primes.coe_pnat_nat]⟩

end Supernatural

end TauCeti
