/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.AddCircle.Fract
public import TauCeti.Data.ZMod.FinEquiv
public import Mathlib.Algebra.Order.Floor.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# The integer parts $`m_c` on $`\mathbb{Q}/\mathbb{Z}` and their distribution relation

For an integer $`c` and a point $`x` of {name}`AddCircle` with period $`1` in $`\mathbb{k}`, with
representative $`\langle x\rangle \in [0, 1)`, {forward}`AddCircle.floorDiff` applied to $`c`
and $`x` is the integer
$`m_c(x) = \lfloor c\langle x\rangle\rfloor - \lfloor c\langle-x\rangle\rfloor`. Over
$`\mathbb{k} = \mathbb{Q}` these are the exponents of the Stickelberger-type elements built from
quotients of Gauss sums.

Hermite's identity for representatives says that the representatives of the $`r` translates of
$`x \in \mathbb{Q}/\mathbb{Z}` by the points $`v b / r`, for a unit $`v` mod $`r`, add up to
$`\langle r x\rangle + \sum_{b < r} b / r`. For $`c` prime to $`r` it gives the distribution
relation $`\sum_{b \bmod r} m_c(x + v b / r) = m_c(r x)`.

## Main declarations

* {forward}`AddCircle.floorDiff`: the integer
  $`m_c(x) = \lfloor c\langle x\rangle\rfloor - \lfloor c\langle-x\rangle\rfloor`.
* {forward}`AddCircle.floorDiff_coe`: $`m_c` of the class of $`a` is
  {forward_lean}`⌊c * Int.fract a⌋ - ⌊c * Int.fract (-a)⌋`.
* {forward}`AddCircle.floorDiff_neg`: $`m_c(-x) = -m_c(x)`.
* {forward}`AddCircle.intCast_floorDiff`:
  $`m_c(x) = (c\langle x\rangle - \langle c x\rangle) - (c\langle-x\rangle - \langle-c x\rangle)`.
* {forward}`AddCircle.sum_equivIco_add_toRatAddCircle`: Hermite's identity for the representatives
  of the translates $`x + v b / r` in $`\mathbb{Q}/\mathbb{Z}`.
* {forward}`AddCircle.sum_floorDiff_add_toRatAddCircle`: the distribution relation
  $`\sum_{b \bmod r} m_c(x + v b / r) = m_c(r x)` for $`c` prime to $`r`.
* {forward}`AddCircle.sum_range_floorDiff_add_nsmul`: the same relation along the multiples $`b y`,
  $`b < r`, of any $`y` of order $`r`.

## References

Ported from the source's definition [New.OddPart.floorDiff][Stickelberger-62] and the source's
lemma [New.OddPart.sum\_floorDiff][Stickelberger-80] in the file
[src/Lib/Cyclotomic/Stickelberger.lean][Stickelberger] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The source works with its own model of
$`\mathbb{Q}/\mathbb{Z}` and natural $`c`; here $`\mathbb{Q}/\mathbb{Z}` is
{lean}`AddCircle (1 : ℚ)`, the points $`b / r` come from {name}`ZMod.toRatAddCircle`, and $`c` is
any integer.

[Stickelberger]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Cyclotomic/Stickelberger.lean
[Stickelberger-62]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Cyclotomic/Stickelberger.lean#L62
[Stickelberger-80]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Cyclotomic/Stickelberger.lean#L80
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Finset

namespace AddCircle

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The integer $`m_c(x) = \lfloor c\langle x\rangle\rfloor - \lfloor c\langle-x\rangle\rfloor`,
where $`\langle y\rangle \in [0, 1)` is the representative of $`y` in {lean}`AddCircle (1 : 𝕜)`. -/
noncomputable def floorDiff (c : ℤ) (x : AddCircle (1 : 𝕜)) : ℤ :=
  ⌊c * (equivIco 1 0 x : 𝕜)⌋ - ⌊c * (equivIco 1 0 (-x) : 𝕜)⌋

/-- $`m_c(x) = \lfloor c\langle x\rangle\rfloor - \lfloor c\langle-x\rangle\rfloor`, where
$`\langle y\rangle` is the representative of $`y` in $`[0, 1)`. -/
theorem floorDiff_def (c : ℤ) (x : AddCircle (1 : 𝕜)) :
    floorDiff c x = ⌊c * (equivIco 1 0 x : 𝕜)⌋ - ⌊c * (equivIco 1 0 (-x) : 𝕜)⌋ :=
  (rfl)

/-- $`m_c` of the class of {lean}`a` is {lean}`⌊c * Int.fract a⌋ - ⌊c * Int.fract (-a)⌋`. -/
@[simp]
theorem floorDiff_coe (c : ℤ) (a : 𝕜) :
    floorDiff c (a : AddCircle (1 : 𝕜)) = ⌊c * Int.fract a⌋ - ⌊c * Int.fract (-a)⌋ := by
  rw [floorDiff_def, ← coe_neg, coe_equivIco_one_apply_coe, coe_equivIco_one_apply_coe]

/-- $`m_c` is odd: $`m_c(-x) = -m_c(x)`. -/
@[simp]
theorem floorDiff_neg (c : ℤ) (x : AddCircle (1 : 𝕜)) : floorDiff c (-x) = -floorDiff c x := by
  rw [floorDiff_def, floorDiff_def, neg_neg, neg_sub]

/-- $`m_c(x) = (c\langle x\rangle - \langle c x\rangle) - (c\langle-x\rangle - \langle-c x\rangle)`,
where $`\langle y\rangle` is the representative of $`y` in $`[0, 1)`. -/
theorem intCast_floorDiff (c : ℤ) (x : AddCircle (1 : 𝕜)) :
    (floorDiff c x : 𝕜) = c * equivIco 1 0 x - equivIco 1 0 (c • x) -
      (c * equivIco 1 0 (-x) - equivIco 1 0 (-(c • x))) := by
  rw [floorDiff_def, Int.cast_sub, ← smul_neg, ← fract_intCast_mul_equivIco,
    ← fract_intCast_mul_equivIco, Int.self_sub_fract, Int.self_sub_fract]

/-- *Hermite's identity* in $`\mathbb{Q}/\mathbb{Z}`: for a unit {lean}`v` modulo $`r \ne 0`, the
representatives in $`[0, 1)` of the translates $`x + v b / r`, $`b \in \mathbb{Z}/r`, add up to
$`\sum_{b < r} b / r` plus the representative of {lean}`r • x`. -/
theorem sum_equivIco_add_toRatAddCircle {r : ℕ} [NeZero r] (x : AddCircle (1 : ℚ)) {v : ZMod r}
    (hv : IsUnit v) :
    ∑ b : ZMod r, (equivIco 1 0 (x + ZMod.toRatAddCircle r (v * b)) : ℚ) =
      ∑ b : ZMod r, (b.val : ℚ) / r + equivIco 1 0 (r • x) := by
  -- Reindex by `b ↦ v b`, write `x = a`, and each representative as `y - ⌊y⌋`.
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [Fintype.sum_equiv hv.unit.mulLeft (fun b ↦ (equivIco 1 0 ((a : AddCircle (1 : ℚ)) +
    ZMod.toRatAddCircle r (v * b)) : ℚ)) (fun b ↦ (equivIco 1 0 ((a : AddCircle (1 : ℚ)) +
    ZMod.toRatAddCircle r b) : ℚ)) fun _ ↦ by simp]
  simp only [ZMod.toRatAddCircle_apply, ← coe_add, ← coe_nsmul, coe_equivIco_one_apply_coe,
    Int.fract, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  -- The floors add up to `⌊r a⌋` by Mathlib's Hermite identity.
  rw [← Int.cast_sum, ZMod.sum_val_eq_sum_range fun i ↦ ⌊a + (i : ℚ) / r⌋,
    Int.sum_floor_add_div]
  ring

/-- *Distribution relation* for $`m_c`: for $`r \ne 0`, an integer {lean}`c` prime to {lean}`r` and
a unit {lean}`v` modulo {lean}`r`, $`\sum_{b \in \mathbb{Z}/r} m_c(x + v b / r) = m_c(r x)` for
every $`x \in \mathbb{Q}/\mathbb{Z}`. -/
theorem sum_floorDiff_add_toRatAddCircle {r : ℕ} [NeZero r] {c : ℤ} (hc : IsUnit (c : ZMod r))
    (x : AddCircle (1 : ℚ)) {v : ZMod r} (hv : IsUnit v) :
    ∑ b : ZMod r, floorDiff c (x + ZMod.toRatAddCircle r (v * b)) = floorDiff c (r • x) := by
  have h1 (b : ZMod r) : c • (x + ZMod.toRatAddCircle r (v * b)) =
      c • x + ZMod.toRatAddCircle r (c * v * b) := by
    rw [smul_add, ← map_zsmul, zsmul_eq_mul, mul_assoc]
  have h2 (y : AddCircle (1 : ℚ)) (w b : ZMod r) :
      -(y + ZMod.toRatAddCircle r (w * b)) = -y + ZMod.toRatAddCircle r (-w * b) := by
    rw [neg_add, ← map_neg, neg_mul]
  -- Expand each `m_c` through `intCast_floorDiff` and apply Hermite's identity with the units
  -- `v`, `-v`, `c v` and `-(c v)`; the sums `∑ b / r` cancel.
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum, intCast_floorDiff, h1, h2, sum_sub_distrib, ← mul_sum,
    sum_equivIco_add_toRatAddCircle _ hv, sum_equivIco_add_toRatAddCircle _ hv.neg,
    sum_equivIco_add_toRatAddCircle _ (hc.mul hv),
    sum_equivIco_add_toRatAddCircle _ (hc.mul hv).neg, smul_neg, smul_comm r c x]
  ring

/-- *Distribution relation along a cyclic subgroup.* If $`y \in \mathbb{Q}/\mathbb{Z}` has additive
order {lean}`r` and the integer {lean}`c` is prime to {lean}`r`, then
$`\sum_{b < r} m_c(x + b y) = m_c(r x)` for every $`x \in \mathbb{Q}/\mathbb{Z}`: the points
$`x + b y`, $`b < r`, are the translates of {lean}`x` by the {lean}`r`-torsion of
$`\mathbb{Q}/\mathbb{Z}`. -/
theorem sum_range_floorDiff_add_nsmul {r : ℕ} {c : ℤ} (hc : IsUnit (c : ZMod r))
    (x : AddCircle (1 : ℚ)) {y : AddCircle (1 : ℚ)} (hy : addOrderOf y = r) :
    ∑ b ∈ range r, floorDiff c (x + b • y) = floorDiff c (r • x) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [floorDiff_def]
  have : NeZero r := ⟨hr⟩
  -- `y` is the image `v / r` of a residue `v` modulo `r`, which has order `r`, so is a unit.
  obtain ⟨v, rfl⟩ :=
    ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero r (hy ▸ addOrderOf_nsmul_eq_zero _)
  have hv : IsUnit v := by
    rw [addOrderOf_injective _ (ZMod.toRatAddCircle_injective r), ← ZMod.natCast_zmod_val v,
      ZMod.addOrderOf_coe _ hr] at hy
    rw [← ZMod.natCast_zmod_val v, ZMod.isUnit_iff_coprime, Nat.coprime_comm]
    exact (Nat.div_eq_self.mp hy).resolve_left hr
  rw [← sum_floorDiff_add_toRatAddCircle hc x hv, ← ZMod.sum_val_eq_sum_range]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← map_nsmul, nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val]

end AddCircle
