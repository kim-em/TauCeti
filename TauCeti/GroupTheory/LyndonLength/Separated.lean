/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LyndonLength.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Separated elements for a Lyndon length function

Let $`l` be a Lyndon length function on a group $`G`. The Gromov product $`c((u^m)^{-1}, v^n)`
measures the cancellation in the product $`u^m v^n`. Two elements $`u`, $`v` are _separated_ when
this cancellation does not depend on $`m` and $`n` once they are large: there is $`r` such that for
all $`m, n \ge r` the cancellation in $`u^m v^n` is the cancellation in $`u^r v^r`. Myasnikov,
Remeslennikov and Serbin introduce this notion for groups of infinite words; any two elements of a
free group that do not commute are separated for the word length
({name (scope := "TauCeti.GroupTheory.LyndonLength.FreeGroup")}`TauCeti.LyndonLength.isSeparated_freeGroupNorm_of_not_commute`).

The paper states the definition through the cyclic decompositions $`u = c^{-1} \circ u_1 \circ c`,
$`v = d^{-1} \circ v_1 \circ d`, asking for cancellation less than $`\max (|c|, |d|)` around
$`u^r v^r`. Read literally, no two cyclically reduced elements would be separated; its proofs use
the definition as the stabilization of the cancellation, which is the form given here.

## Main definitions

* {forward}`TauCeti.LyndonLength.IsSeparated`: separated pairs of elements.

## Main results

* {forward}`TauCeti.LyndonLength.isSeparated_iff_map_mul`: separation in terms of lengths of
  products.
* {forward}`TauCeti.LyndonLength.isSeparated_comap_iff`: separation for the restriction of a length
  function along a homomorphism.
* {forward}`TauCeti.LyndonLength.isSeparated_inv_inv_iff`,
  {forward}`TauCeti.LyndonLength.IsSeparated.pow_left`,
  {forward}`TauCeti.LyndonLength.IsSeparated.pow_right`: separation under inverses and powers.
* {forward}`TauCeti.LyndonLength.IsFree.isSeparated_self_inv_iff`,
  {forward}`TauCeti.LyndonLength.IsFree.isSeparated_inv_self_iff`: for a free Lyndon length
  function, an element and its inverse are separated only when the element is the identity.

## References

* A. Myasnikov, V. Remeslennikov, D. Serbin, *Regular free length functions on Lyndon's free
  $`\mathbb{Z}[t]`-group $`F^{\mathbb{Z}[t]}`*, Contemp. Math. 378 (2005), 37–77, Definition 6.2.
-/

public section

namespace TauCeti.LyndonLength

variable {G H Λ : Type*} [Group G] [Group H] [AddCommGroup Λ] [LinearOrder Λ]

/-- Two elements {lean}`u`, {lean}`v` are _separated_ for a Lyndon length function when the
cancellation in $`u^m v^n`, measured by the Gromov product $`c((u^m)^{-1}, v^n)`, is the same for
all large $`m` and $`n`. -/
def IsSeparated (l : LyndonLength G Λ) (u v : G) : Prop :=
  ∃ r : ℕ, ∀ m n : ℕ, r ≤ m → r ≤ n →
    l.gromovProduct (u ^ m)⁻¹ (v ^ n) = l.gromovProduct (u ^ r)⁻¹ (v ^ r)

/-- The defining property of separated elements. -/
theorem isSeparated_iff {l : LyndonLength G Λ} {u v : G} : l.IsSeparated u v ↔
    ∃ r : ℕ, ∀ m n : ℕ, r ≤ m → r ≤ n →
      l.gromovProduct (u ^ m)⁻¹ (v ^ n) = l.gromovProduct (u ^ r)⁻¹ (v ^ r) := Iff.rfl

variable [IsOrderedAddMonoid Λ]

/-- For the zero length function, any two elements are separated. -/
@[simp]
theorem isSeparated_zero (u v : G) : (0 : LyndonLength G Λ).IsSeparated u v :=
  ⟨0, fun _ _ _ _ => by rw [gromovProduct_eq_gromovProduct_iff]; simp⟩

/-- In terms of lengths: {lean}`u`, {lean}`v` are separated when
$`l(u^m v^n) + l(u^r) + l(v^r) = l(u^r v^r) + l(u^m) + l(v^n)` for all large $`m`, $`n`. -/
theorem isSeparated_iff_map_mul {l : LyndonLength G Λ} {u v : G} :
    l.IsSeparated u v ↔ ∃ r : ℕ, ∀ m n : ℕ, r ≤ m → r ≤ n →
      l (u ^ m * v ^ n) + l (u ^ r) + l (v ^ r) =
        l (u ^ r * v ^ r) + l (u ^ m) + l (v ^ n) := by
  refine exists_congr fun r => forall₄_congr fun m n _ _ => ?_
  simp only [gromovProduct_eq_gromovProduct_iff, map_inv_eq_map, inv_inv]
  grind

/-- The identity is separated from every element. -/
@[simp]
theorem isSeparated_one_left (l : LyndonLength G Λ) (v : G) : l.IsSeparated 1 v :=
  ⟨0, fun _ _ _ _ => by simp⟩

/-- Every element is separated from the identity. -/
@[simp]
theorem isSeparated_one_right (l : LyndonLength G Λ) (u : G) : l.IsSeparated u 1 :=
  ⟨0, fun _ _ _ _ => by simp⟩

/-- Separation for the restriction of a length function along a homomorphism {lean}`φ` is separation
of the images under {lean}`φ`. -/
@[simp]
theorem isSeparated_comap_iff {l : LyndonLength G Λ} {φ : H →* G} {u v : H} :
    (l.comap φ).IsSeparated u v ↔ l.IsSeparated (φ u) (φ v) := by
  simp [isSeparated_iff]

/-- $`u^{-1}` and $`v^{-1}` are separated exactly when {lean}`v` and {lean}`u` are. -/
@[simp]
theorem isSeparated_inv_inv_iff {l : LyndonLength G Λ} {u v : G} :
    l.IsSeparated u⁻¹ v⁻¹ ↔ l.IsSeparated v u := by
  simp only [isSeparated_iff, inv_pow, inv_inv]
  refine exists_congr fun r => ⟨fun h m n hm hn => ?_, fun h m n hm hn => ?_⟩ <;>
    rw [gromovProduct_comm, h n m hn hm, gromovProduct_comm]

/-- If {lean}`u` and {lean}`v` are separated, then so are $`v^{-1}` and $`u^{-1}`. -/
theorem IsSeparated.inv_inv {l : LyndonLength G Λ} {u v : G} (h : l.IsSeparated u v) :
    l.IsSeparated v⁻¹ u⁻¹ :=
  isSeparated_inv_inv_iff.2 h

/-- If {lean}`u` and {lean}`v` are separated, then so are $`u^k` and {lean}`v`. -/
theorem IsSeparated.pow_left {l : LyndonLength G Λ} {u v : G} (h : l.IsSeparated u v) (k : ℕ) :
    l.IsSeparated (u ^ k) v := by
  obtain _ | k := k
  · simp
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun m n hm hn => ?_⟩
  rw [← pow_mul, ← pow_mul, hr _ n (hm.trans (Nat.le_mul_of_pos_left m k.succ_pos)) hn,
    hr _ r (Nat.le_mul_of_pos_left r k.succ_pos) le_rfl]

/-- If {lean}`u` and {lean}`v` are separated, then so are {lean}`u` and $`v^k`. -/
theorem IsSeparated.pow_right {l : LyndonLength G Λ} {u v : G} (h : l.IsSeparated u v) (k : ℕ) :
    l.IsSeparated u (v ^ k) := by
  simpa using (h.inv_inv.pow_left k).inv_inv

/-- For a free Lyndon length function, an element is separated from its inverse only when it is
the identity. -/
@[simp]
theorem IsFree.isSeparated_self_inv_iff {l : LyndonLength G Λ} (hl : l.IsFree) {u : G} :
    l.IsSeparated u u⁻¹ ↔ u = 1 := by
  refine ⟨fun ⟨r, hr⟩ => by_contra fun hu => ?_, fun h => h ▸ isSeparated_one_left l _⟩
  -- At `m = n`, the cancellation in `uᵐ u⁻ᵐ` is `l (uᵐ)`, which would be constant for `m ≥ r`.
  have hconst (m : ℕ) (hm : r ≤ m) : l (u ^ m) = l (u ^ r) := by
    simpa using hr m m hm hm
  -- If `uʳ = 1` then `l u = l (uʳ⁺¹) = l (uʳ) = 0`; otherwise `l (u²ʳ) > l (uʳ)` by (L5).
  rcases eq_or_ne (u ^ r) 1 with h1 | h1
  · exact hu (hl.eq_one_of_map_eq_zero (by simpa [h1, pow_succ] using hconst (r + 1) r.le_succ))
  · exact (hl.lt_map_sq _ h1).ne' (by rw [← pow_mul, hconst _ (Nat.le_mul_of_pos_right r two_pos)])

/-- For a free Lyndon length function, the inverse of an element is separated from the element
only when the element is the identity. -/
@[simp]
theorem IsFree.isSeparated_inv_self_iff {l : LyndonLength G Λ} (hl : l.IsFree) {u : G} :
    l.IsSeparated u⁻¹ u ↔ u = 1 := by
  simpa using hl.isSeparated_self_inv_iff (u := u⁻¹)

end TauCeti.LyndonLength
