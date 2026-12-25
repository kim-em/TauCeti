/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import TauCeti.GroupTheory.FreeGroup.ConjugateBasis
import TauCeti.GroupTheory.FreeGroup.PingPong
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import scripts.DocRoles

set_option doc.verso true

/-!
# Free groups of countable rank are linear over $`\mathbb{Z}`

The matrices $`A = [[1, 2], [0, 1]]` and $`B = [[1, 0], [2, 1]]` freely generate a free subgroup of
rank two of $`\operatorname{SL}(2, \mathbb{Z})` (Sanov). The proof is ping-pong on $`\mathbb{Z}^2`:
every nonzero power of $`A` maps the cone $`\{|x| < |y|\}` into the cone $`\{|y| < |x|\}`, and every
nonzero power of $`B` does the reverse. In Mathlib's vocabulary, $`A` and $`B` are the transvections
{name}`Matrix.SpecialLinearGroup.transvection` with parameter $`2` at the positions $`(0, 1)` and
$`(1, 0)`.

The conjugates $`B^k A B^{-k}`, for an indexed family of exponents $`k : \iota \to \mathbb{Z}`,
freely generate a free subgroup (meaning their {name}`FreeGroup.lift` is injective) if and only if
$`k` is injective. Hence every free group of countable rank embeds in
$`\operatorname{SL}(2, \mathbb{Z})`.

Linearity over the Noetherian ring $`\mathbb{Z}` is the input from which equational Noetherianity of
free groups of finite rank follows, through the Hilbert basis theorem.

## Main results

* {forward}`TauCeti.injective_freeGroup_lift_transvection_of_two_le_abs`: Sanov's theorem, in the
  general form over a linearly ordered commutative ring: the transvections with parameters $`c`,
  $`d`, $`2 \le |c|`, $`2 \le |d|`, freely generate a free subgroup of $`\operatorname{SL}(2, R)`.
* {forward}`TauCeti.injective_freeGroup_lift_conj_transvection_iff_of_two_le_abs`: the conjugates
  $`B^{k(i)} A B^{-k(i)}` freely generate a free subgroup of $`\operatorname{SL}(2, R)` (have
  injective {name}`FreeGroup.lift`) if and only if $`k` is injective.
* {forward}`TauCeti.injective_freeGroup_lift_transvection_two`: Sanov's theorem, $`A` and $`B`
  freely generate a free subgroup of $`\operatorname{SL}(2, \mathbb{Z})`.
* {forward}`TauCeti.injective_freeGroup_lift_conj_transvection_two_iff`: the conjugates
  $`B^{k(i)} A B^{-k(i)}` freely generate a free subgroup of $`\operatorname{SL}(2, \mathbb{Z})` if
  and only if $`k` is injective.
* {forward}`TauCeti.exists_injective_freeGroup_SL`: every free group of countable rank embeds in
  $`\operatorname{SL}(2, \mathbb{Z})`.

## References

* I. N. Sanov, _A property of a representation of a free group_, Doklady Akad. Nauk SSSR 57
  (1947), 657–659.
* P. de la Harpe, _Topics in geometric group theory_, University of Chicago Press, 2000,
  §II.B.
* G. Baumslag, A. Myasnikov, V. Remeslennikov, *Algebraic geometry over groups I. Algebraic sets
  and ideal theory*, J. Algebra 219 (1999), §2.2 (free groups are linear, hence equationally
  Noetherian).
-/

public section

open scoped Pointwise MatrixGroups

open Matrix.SpecialLinearGroup

namespace TauCeti

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A nonzero power of the transvection with parameter {lean}`c`, $`2 \le |c|`, at $`(i, j)` maps
the cone {lean}`{v : Fin 2 → R | |v i| < |v j|}` of $`R^2` into the opposite cone
{lean}`{v : Fin 2 → R | |v j| < |v i|}`. -/
private lemma transvection_zpow_smul_subset {i j : Fin 2} (hij : i ≠ j) {c : R} (hc : 2 ≤ |c|)
    {n : ℤ} (hn : n ≠ 0) :
    transvection hij c ^ n • {v : Fin 2 → R | |v i| < |v j|} ⊆
      {v : Fin 2 → R | |v j| < |v i|} := by
  rintro _ ⟨v, hv, rfl⟩
  simp only [Set.mem_ofPred_eq] at hv ⊢
  -- The `n`-th power is the transvection with parameter `n * c`, which adds `n * c * v j` to
  -- the `i`-th coordinate and leaves the `j`-th coordinate unchanged.
  rw [transvection_zpow, transvection_smul_apply_self, transvection_smul_apply_of_ne _ _ _ hij.symm,
    zsmul_eq_mul]
  have hn' : (1 : R) ≤ |(n : R)| := by exact_mod_cast Int.one_le_abs hn
  have h2 : 2 * |v j| ≤ |n * c * v j| := by
    rw [abs_mul, abs_mul]
    have h4 : 2 ≤ |(n : R)| * |c| := by nlinarith [abs_nonneg c]
    nlinarith [abs_nonneg (v j)]
  have h3 : |n * c * v j| ≤ |v i + n * c * v j| + |-v i| := by
    simpa using abs_add_le (v i + n * c * v j) (-v i)
  rw [abs_neg] at h3
  linarith

variable (R) in
omit [IsStrictOrderedRing R] in
/-- The cone {lean}`{v : Fin 2 → R | |v 1| < |v 0|}` of $`R^2` meets the opposite cone in no point.
-/
private lemma disjoint_cones :
    Disjoint {v : Fin 2 → R | |v 1| < |v 0|} {v : Fin 2 → R | |v 0| < |v 1|} :=
  Set.disjoint_left.mpr fun _ h h' => by
    simp only [Set.mem_ofPred_eq] at h h'
    exact lt_asymm h h'

/-- *Sanov's theorem*, in the general form over a linearly ordered commutative ring {lean}`R`: for
$`c, d : R` with $`2 \le |c|` and $`2 \le |d|`, the matrices $`[[1, c], [0, 1]]` and
$`[[1, 0], [d, 1]]` freely generate a free subgroup of rank two of $`\operatorname{SL}(2, R)`. -/
theorem injective_freeGroup_lift_transvection_of_two_le_abs {c d : R} (hc : 2 ≤ |c|)
    (hd : 2 ≤ |d|) :
    Function.Injective (FreeGroup.lift ![transvection (zero_ne_one : (0 : Fin 2) ≠ 1) c,
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) d]) :=
  FreeGroup.injective_lift_of_ping_pong_pair ⟨![1, 0], by simp⟩ (disjoint_cones R)
    (fun _ hn => transvection_zpow_smul_subset _ hc hn)
    (fun _ hn => transvection_zpow_smul_subset _ hd hn)

/-- For a family of exponents $`k : \iota \to \mathbb{Z}`, the conjugates $`B^{k(i)} A B^{-k(i)}` of
$`A = [[1, c], [0, 1]]` by powers of $`B = [[1, 0], [d, 1]]`, with $`2 \le |c|` and $`2 \le |d|`,
freely generate a free subgroup of $`\operatorname{SL}(2, R)` (that is, their {name}`FreeGroup.lift`
is injective) if and only if {lean}`k` is injective. -/
theorem injective_freeGroup_lift_conj_transvection_iff_of_two_le_abs {ι : Type*} {k : ι → ℤ}
    {c d : R} (hc : 2 ≤ |c|) (hd : 2 ≤ |d|) :
    Function.Injective (FreeGroup.lift fun i =>
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) d ^ k i *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) c *
          (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) d ^ k i)⁻¹) ↔
      Function.Injective k :=
  injective_freeGroup_lift_conj_zpow_iff
    (injective_freeGroup_lift_transvection_of_two_le_abs hc hd)

/-- *Sanov's theorem.* The matrices $`[[1, 2], [0, 1]]` and $`[[1, 0], [2, 1]]` freely generate a
free subgroup of rank two of $`\operatorname{SL}(2, \mathbb{Z})`. This is the case
$`R = \mathbb{Z}`, $`c = d = 2` of {name}`injective_freeGroup_lift_transvection_of_two_le_abs`. -/
theorem injective_freeGroup_lift_transvection_two :
    Function.Injective (FreeGroup.lift ![transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ),
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)]) :=
  injective_freeGroup_lift_transvection_of_two_le_abs (by norm_num) (by norm_num)

/-- For a family of exponents $`k : \iota \to \mathbb{Z}`, the conjugates $`B^{k(i)} A B^{-k(i)}` of
$`A = [[1, 2], [0, 1]]` by powers of $`B = [[1, 0], [2, 1]]` freely generate a free subgroup of
$`\operatorname{SL}(2, \mathbb{Z})` (that is, their {name}`FreeGroup.lift` is injective) if and only
if {lean}`k` is injective. This is the case $`R = \mathbb{Z}`, $`c = d = 2` of
{name}`injective_freeGroup_lift_conj_transvection_iff_of_two_le_abs`. -/
theorem injective_freeGroup_lift_conj_transvection_two_iff {ι : Type*} {k : ι → ℤ} :
    Function.Injective (FreeGroup.lift fun i =>
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ) ^ k i *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ) *
          (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ) ^ k i)⁻¹) ↔
      Function.Injective k :=
  injective_freeGroup_lift_conj_transvection_iff_of_two_le_abs (by norm_num) (by norm_num)

/-- *Free groups of countable rank are linear over $`\mathbb{Z}`.* Every free group on a countable
basis embeds in $`\operatorname{SL}(2, \mathbb{Z})`. -/
theorem exists_injective_freeGroup_SL (ι : Type*) [Countable ι] :
    ∃ f : FreeGroup ι →* SL(2, ℤ), Function.Injective f := by
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat ι
  exact ⟨_, injective_freeGroup_lift_conj_transvection_two_iff.2 (Nat.cast_injective.comp hk)⟩

end TauCeti
