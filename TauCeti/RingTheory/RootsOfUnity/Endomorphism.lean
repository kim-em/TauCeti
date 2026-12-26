/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.Group.End
import scripts.DocRoles

set_option doc.verso true

/-!
# Monoid endomorphisms on roots of unity

In a domain the $`n`-th roots of unity are exactly the powers of a primitive one, so a monoid
endomorphism is pinned down on all of them by its value on a single primitive $`n`-th root: if it
raises that root to the $`j`-th power, it raises every $`n`-th root of unity to the $`j`-th power.

If a monoid endomorphism raises an element $`z` to the $`a`-th power, then its $`k`-th iterate
raises each power of $`z` to the $`a^k`-th power. For $`0 < m` and a primitive $`m`-th root of unity
$`z`, the $`k`-th iterate therefore fixes $`z` exactly when {forward_lean}`a ^ k ≡ 1 [MOD m]`.

## Main results

* {forward}`IsPrimitiveRoot.map_eq_pow`: a monoid endomorphism sending a primitive $`n`-th root of
  unity $`\zeta` to $`\zeta^j` sends every $`n`-th root of unity $`\mu` to $`\mu^j`.
* {forward}`IsPrimitiveRoot.iterate_map_eq_self_iff_modEq`: if $`f z = z^a` for a primitive $`m`-th
  root of unity $`z` with $`0 < m`, then $`f^k` fixes $`z` exactly when
  {forward_lean}`a ^ k ≡ 1 [MOD m]`.
-/

public section

/-- A monoid endomorphism that raises one primitive {lean}`n`-th root of unity to the {lean}`j`-th
power raises every {lean}`n`-th root of unity to the {lean}`j`-th power, since the {lean}`n`-th
roots of unity are exactly the powers of a primitive one. -/
theorem IsPrimitiveRoot.map_eq_pow {R : Type*} [CommRing R] [IsDomain R] {F : Type*}
    [FunLike F R R] [MonoidHomClass F R R] {n j : ℕ} [NeZero n] {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (σ : F) (hσ : σ ζ = ζ ^ j) {μ : R} (hμ : μ ^ n = 1) :
    σ μ = μ ^ j := by
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
  rw [map_pow, hσ, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- If $`0 < m` and a monoid endomorphism {lean}`f` sends a primitive {lean}`m`-th root of unity
{lean}`z` to $`z^a`, then its {lean}`k`-th iterate fixes {lean}`z` exactly when
{lean}`a ^ k ≡ 1 [MOD m]`. -/
theorem IsPrimitiveRoot.iterate_map_eq_self_iff_modEq {M F : Type*} [CommMonoid M] [FunLike F M M]
    [MonoidHomClass F M M] (f : F) {z : M} {a m : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (hfz : f z = z ^ a) (k : ℕ) : f^[k] z = z ↔ a ^ k ≡ 1 [MOD m] := by
  rw [(hz.isOfFinOrder hm.ne').iterate_map_eq_self_iff_modEq f hfz k, ← hz.eq_orderOf]
