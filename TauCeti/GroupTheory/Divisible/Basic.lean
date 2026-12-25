/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.Divisible

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.Nat.GCD.Basic
import TauCeti.GroupTheory.Divisible.FactorialRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisible subgroups and compatible root families

{forward}`AddSubgroup.IsDivisible` expresses divisibility of a subgroup without choosing division
operations.

An $`\mathbb{N}`-rootable monoid $`G` becomes an $`\mathbb{N}`-divisible additive monoid under
{forward_lean}`Additive G`: {forward}`Additive.instIsDivisibleByNat` transfers
{forward_lean}`IsRootableBy G ℕ` to {forward_lean}`IsDivisibleBy (Additive G) ℕ`. Conversely,
{forward}`Multiplicative.instIsRootableByNat` makes {forward_lean}`Multiplicative A`
$`\mathbb{N}`-rootable for an $`\mathbb{N}`-divisible additive monoid $`A`.

In an $`\mathbb{N}`-rootable monoid $`G`, the successive roots {name}`TauCeti.factorialRoots` of
$`x` yield a compatible family $`y : \mathbb{N}+ \to G` with $`y(1) = x` and
$`y(n \cdot d)^{d} = y(n)` for all $`n d : \mathbb{N}+`. Passing to {name}`Multiplicative` gives the
additive counterpart for $`\mathbb{N}`-divisible additive monoids, and handling zero separately
extends this to groups with zero $`M_0` whose unit group $`M_0^x` is $`\mathbb{N}`-rootable. For a
$`\mathbb{Z}`-divisible additive commutative group $`A` and an element $`d` of an additive
commutative group $`L` with no nonzero integer multiple in an additive subgroup $`S`, Baer's
criterion extends $`1 \mapsto c` along $`\mathbb{Z} \hookrightarrow L / S` to an additive
homomorphism $`L \to A` (an {name}`AddMonoidHom`) vanishing on $`S` and sending $`d` to $`c`.

## Main definitions

* {forward}`AddSubgroup.IsDivisible`: a subgroup in which multiplication by every $`n \ne 0` is
  surjective.
* {forward}`Additive.instIsDivisibleByNat`: transfers {forward_lean}`IsRootableBy G ℕ` on a monoid
  $`G` to {forward_lean}`IsDivisibleBy (Additive G) ℕ`.
* {forward}`Multiplicative.instIsRootableByNat`: transfers {forward_lean}`IsDivisibleBy A ℕ` on an
  additive monoid $`A` to {forward_lean}`IsRootableBy (Multiplicative A) ℕ`.

## Main results

* {forward}`AddSubgroup.exists_addMonoidHom_eq_zero_and_apply_eq`,
  {forward}`TauCeti.exists_addMonoidHom_apply_eq_zero_and_apply_eq`: additive homomorphisms
  $`L \to A` (an {name}`AddMonoidHom`) into a $`\mathbb{Z}`-divisible group vanishing on a subgroup
  $`S` (or on $`a`) and taking a prescribed value at an element $`d` with no nonzero integer
  multiple in $`S` (or in $`\mathbb{Z} \cdot a`).
* {forward}`TauCeti.exists_apply_one_eq_and_forall_nsmul_eq`: compatible $`\mathbb{N}+`-indexed
  multiples in an $`\mathbb{N}`-divisible additive monoid.
* {forward}`TauCeti.exists_apply_one_eq_and_forall_pow_eq`: compatible $`\mathbb{N}+`-indexed roots
  in an $`\mathbb{N}`-rootable monoid.
* {forward}`TauCeti.exists_apply_one_eq_and_forall_pow_eq_of_isRootableBy_units`: compatible
  $`\mathbb{N}+`-indexed roots in a group with zero whose unit group is $`\mathbb{N}`-rootable.
-/

public section

open Function

namespace AddSubgroup

section AddGroup

variable {A B : Type*} [AddGroup A] [AddGroup B]

/-- An additive subgroup {lean}`D` is *divisible* if every element of {lean}`D` is an $`n`-fold
multiple of an element of {lean}`D` for every $`n \ne 0`. -/
def IsDivisible (D : AddSubgroup A) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ x ∈ D, ∃ y ∈ D, n • y = x

theorem isDivisible_def {D : AddSubgroup A} :
    D.IsDivisible ↔ ∀ n : ℕ, n ≠ 0 → ∀ x ∈ D, ∃ y ∈ D, n • y = x :=
  Iff.rfl

/-- A subgroup is divisible exactly when multiplication by every $`n \ne 0` is surjective on it. -/
theorem isDivisible_iff_surjective_nsmul {D : AddSubgroup A} :
    D.IsDivisible ↔ ∀ n : ℕ, n ≠ 0 → Surjective fun y : D ↦ n • y := by
  refine ⟨fun hD n hn x ↦ ?_, fun hD n hn x hx ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hD n hn x x.property
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  · obtain ⟨y, hy⟩ := hD n hn ⟨x, hx⟩
    exact ⟨y, y.property, congrArg Subtype.val hy⟩

/-- A subgroup is divisible exactly when it is $`\mathbb{N}`-divisible in the sense of Mathlib's
{name}`IsDivisibleBy`. -/
theorem isDivisible_iff_isDivisibleBy {D : AddSubgroup A} :
    D.IsDivisible ↔ IsDivisibleBy D ℕ := by
  rw [isDivisible_iff_surjective_nsmul, isDivisibleBy_iff_smul_surjective]

/-- The whole group is divisible exactly when multiplication by every $`n \ne 0` is surjective. -/
theorem isDivisible_top_iff :
    (⊤ : AddSubgroup A).IsDivisible ↔ ∀ n : ℕ, n ≠ 0 → Surjective fun x : A ↦ n • x :=
  ⟨fun h n hn x ↦ (h n hn x trivial).imp fun _ hy ↦ hy.2,
    fun h n hn x _ ↦ (h n hn x).imp fun _ hy ↦ ⟨trivial, hy⟩⟩

@[simp]
theorem isDivisible_bot : (⊥ : AddSubgroup A).IsDivisible := fun _ _ x hx ↦
  ⟨0, zero_mem _, by rw [(mem_bot).1 hx, smul_zero]⟩

namespace IsDivisible

/-- The image of a divisible subgroup under an additive homomorphism is divisible. -/
theorem map {D : AddSubgroup A} (hD : D.IsDivisible) (f : A →+ B) : (D.map f).IsDivisible := by
  rintro n hn _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hD n hn x hx
  exact ⟨f y, mem_map_of_mem f hy, (map_nsmul f n y).symm⟩

end IsDivisible

end AddGroup

end AddSubgroup

namespace Additive

/-- An $`\mathbb{N}`-rootable monoid becomes $`\mathbb{N}`-divisible when viewed additively via
{name}`Additive`. -/
instance instIsDivisibleByNat {G : Type*} [Monoid G] [IsRootableBy G ℕ] :
    IsDivisibleBy (Additive G) ℕ where
  exists_div a _ hn :=
    (IsRootableBy.exists_root a.toMul hn).imp fun _ h ↦ congrArg Additive.ofMul h

end Additive

namespace Multiplicative

/-- An $`\mathbb{N}`-divisible additive monoid becomes $`\mathbb{N}`-rootable when viewed
multiplicatively via {name}`Multiplicative`: an $`n`-th root of {forward_lean}`ofAdd a` is
{forward_lean}`ofAdd m` for any $`m` with $`n \cdot m = a`. -/
instance instIsRootableByNat {A : Type*} [AddMonoid A] [IsDivisibleBy A ℕ] :
    IsRootableBy (Multiplicative A) ℕ where
  exists_root a _ hn :=
    (IsDivisibleBy.exists_div a.toAdd hn).imp fun _ h ↦ congrArg Multiplicative.ofAdd h

end Multiplicative

namespace AddSubgroup

/-- If no nonzero integer multiple of {lean}`d` lies in the additive subgroup {lean}`S`, then any
element {lean}`c` of a $`\mathbb{Z}`-divisible additive commutative group {lean}`A` is the value at
{lean}`d` of an additive homomorphism {lean}`L →+ A` vanishing on {lean}`S` (constructed via Baer's
criterion on $`L / S`). -/
theorem exists_addMonoidHom_eq_zero_and_apply_eq {L A : Type*} [AddCommGroup L] [AddCommGroup A]
    [IsDivisibleBy A ℤ] (S : AddSubgroup L) {d : L} (hd : ∀ n : ℤ, n ≠ 0 → n • d ∉ S) (c : A) :
    ∃ w : L →+ A, (∀ s ∈ S, w s = 0) ∧ w d = c := by
  have := AddGroup.isDivisibleBy_int_iff_isDivisibleBy_nat.1 ‹IsDivisibleBy A ℤ›
  let π : L →+ L ⧸ S := QuotientAddGroup.mk' S
  let f : ℤ →+ L ⧸ S := zmultiplesHom (L ⧸ S) (π d)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun n hn ↦
    by_contra fun hn0 ↦ hd n hn0 <| (QuotientAddGroup.eq_zero_iff (n • d)).mp <| by
      simpa [f, π, map_zsmul] using hn
  obtain ⟨φ, hφ⟩ :=
    (Module.Baer.of_isDivisibleBy A).extension_property_addMonoidHom f hf (zmultiplesHom A c)
  refine ⟨φ.comp π, fun s hs ↦ ?_, ?_⟩
  · simp [π, (QuotientAddGroup.eq_zero_iff s).mpr hs]
  · simpa [f, π] using DFunLike.congr_fun hφ 1

end AddSubgroup

namespace TauCeti

/-- If no nonzero integer multiple of {lean}`d` lies in $`\mathbb{Z} \cdot a`, then any element
{lean}`c` of a $`\mathbb{Z}`-divisible additive commutative group {lean}`A` is the value at
{lean}`d` of an additive homomorphism {lean}`L →+ A` sending {lean}`a` to $`0`. -/
theorem exists_addMonoidHom_apply_eq_zero_and_apply_eq {L A : Type*} [AddCommGroup L]
    [AddCommGroup A] [IsDivisibleBy A ℤ] {a d : L}
    (hd : ∀ (n k : ℤ), n ≠ 0 → n • d ≠ k • a) (c : A) :
    ∃ w : L →+ A, w a = 0 ∧ w d = c := by
  obtain ⟨w, hwS, hwd⟩ := (AddSubgroup.zmultiples a).exists_addMonoidHom_eq_zero_and_apply_eq
    (fun n hn hmem ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      exact hd n k hn hk.symm) c
  exact ⟨w, hwS a (AddSubgroup.mem_zmultiples a), hwd⟩

/-- Every element of an $`\mathbb{N}`-rootable monoid admits a compatible $`\mathbb{N}+`-indexed
family of roots: $`y(1) = x` and $`y(n \cdot d)^{d} = y(n)` for all $`n d : \mathbb{N}+`. -/
theorem exists_apply_one_eq_and_forall_pow_eq {G : Type*} [Monoid G] [IsRootableBy G ℕ] (x : G) :
    ∃ y : ℕ+ → G, y 1 = x ∧ ∀ n d : ℕ+, y (n * d) ^ (d : ℕ) = y n := by
  -- `y n = z n ^ (n! / n)` for the factorial roots `z` of `x`: an `n`-th root of `z 0 = x`.
  refine ⟨fun n ↦ factorialRoots x n ^ (Nat.factorial n / n),
    by simpa using factorialRoots_succ_pow x 0, fun n d ↦ ?_⟩
  have hle : (n : ℕ) ≤ n * d := Nat.le_mul_of_pos_right _ d.pos
  have hN : (n : ℕ) * d ∣ Nat.factorial (n * d) :=
    Nat.dvd_factorial (Nat.mul_pos n.pos d.pos) le_rfl
  -- Both sides are `z (n * d) ^ ((n * d)! / n)`: the two exponents agree.
  have hexp : Nat.factorial ((n : ℕ) * d) / ((n : ℕ) * d) * d =
      Nat.factorial ((n : ℕ) * d) / Nat.factorial n * (Nat.factorial n / n) := by
    rw [Nat.div_mul_div (Nat.factorial_dvd_factorial hle) (Nat.dvd_factorial n.pos le_rfl),
      ← Nat.div_div_eq_div_mul, Nat.div_mul_cancel (Nat.dvd_div_of_mul_dvd hN)]
  -- Unfold the `fun n ↦ …` applications of the family.
  beta_reduce
  rw [PNat.mul_coe, ← pow_factorial_div_factorial_eq (factorialRoots_succ_pow x) hle, ← pow_mul,
    ← pow_mul, hexp]

/-- Every element of an $`\mathbb{N}`-divisible additive monoid admits a compatible
$`\mathbb{N}+`-indexed family of divisions: $`y(1) = x` and $`d \cdot y(n \cdot d) = y(n)` for all
$`n d : \mathbb{N}+`. -/
theorem exists_apply_one_eq_and_forall_nsmul_eq {A : Type*} [AddMonoid A] [IsDivisibleBy A ℕ]
    (x : A) :
    ∃ y : ℕ+ → A, y 1 = x ∧ ∀ n d : ℕ+, (d : ℕ) • y (n * d) = y n := by
  -- `Multiplicative A` is `ℕ`-rootable; apply `exists_apply_one_eq_and_forall_pow_eq` there.
  obtain ⟨y, hy1, hyd⟩ := exists_apply_one_eq_and_forall_pow_eq (Multiplicative.ofAdd x)
  exact ⟨fun n ↦ (y n).toAdd, congrArg Multiplicative.toAdd hy1,
    fun n d ↦ by simpa only [toAdd_pow] using congrArg Multiplicative.toAdd (hyd n d)⟩

/-- Every element of a group with zero whose unit group is $`\mathbb{N}`-rootable admits a
compatible $`\mathbb{N}+`-indexed family of roots: $`y(1) = x` and $`y(n \cdot d)^{d} = y(n)` for
all $`n d : \mathbb{N}+`. -/
theorem exists_apply_one_eq_and_forall_pow_eq_of_isRootableBy_units {M₀ : Type*}
    [GroupWithZero M₀] [IsRootableBy M₀ˣ ℕ] (x : M₀) :
    ∃ y : ℕ+ → M₀, y 1 = x ∧ ∀ n d : ℕ+, y (n * d) ^ (d : ℕ) = y n := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, rfl, fun _ d ↦ zero_pow d.ne_zero⟩
  obtain ⟨y, hy1, hyd⟩ := exists_apply_one_eq_and_forall_pow_eq (Units.mk0 x hx)
  exact ⟨fun n ↦ (y n : M₀), by simpa using congrArg Units.val hy1,
    fun n d ↦ by simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val (hyd n d)⟩

end TauCeti
