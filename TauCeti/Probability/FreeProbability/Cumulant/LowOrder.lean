/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Cumulant.Series
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.NoncrossingPartition.Catalan
import scripts.DocRoles

set_option doc.verso true

/-!
# Free cumulants of order three and four

Let $`\varphi : A \to R` be a function on a monoid (in free probability, a linear functional on an
algebra). The free cumulants of order one and two are the mean and the covariance
({name}`TauCeti.freeCumulant_singleton`, {name}`TauCeti.freeCumulant_pair`). This file gives the
closed forms of the cumulants of order three and four in terms of the moments of $`\varphi`, for
distinct arguments and for a single repeated argument, together with the inverse formulas expressing
the third and fourth moments of an element through its cumulants. These are the expansions
$`\kappa_n = \sum_{\pi \in \operatorname{NC}(n)} \mu(\pi, 1_n) \varphi_\pi` of
{name}`TauCeti.freeCumulant_eq_sum_mu_mul_partitionMoment` made explicit for $`n = 3` and $`n = 4`.

For three arguments every partition is noncrossing, and the formula has the shape of the classical
third joint cumulant. For four arguments the crossing partition $`\{1, 3\}\{2, 4\}` is missing from
$`\operatorname{NC}(4)`, so no term $`\varphi(a_1a_3)\varphi(a_2a_4)` occurs, and the coefficients
are the values $`\mu(\pi, 1_4)` of the Möbius function of $`\operatorname{NC}(4)`: $`1` for the
partition into one part, $`-1` for the four partitions with a part of size three and for
$`\{1, 2\}\{3, 4\}` and $`\{1, 4\}\{2, 3\}`, $`2` for the four partitions into a pair of cyclically
adjacent positions and two singletons, $`1` for the two partitions into $`\{1, 3\}` or $`\{2, 4\}`
and two singletons, and $`-5` for the partition into singletons. For a single centred element this
gives $`\kappa_4 = m_4 - 2m_2^2`, against the classical fourth cumulant $`m_4 - 3m_2^2`.

## Main results

* {forward}`TauCeti.freeCumulant_triple`, {forward}`TauCeti.freeCumulant_quadruple` — the free
  cumulants of three and four letters at positions $`i < j < k` and $`i < j < k < l`, in terms of
  moments.
* {forward}`TauCeti.freeCumulant_const_of_card_eq_three`,
  {forward}`TauCeti.freeCumulant_const_of_card_eq_four` — for a constant word,
  $`\kappa_3 = m_3 - 3m_2m_1 + 2m_1^3` and
  $`\kappa_4 = m_4 - 4m_3m_1 - 2m_2^2 + 10m_2m_1^2 - 5m_1^4` with $`m_k = \varphi (x^k)`.
* {forward}`TauCeti.coeff_three_freeCumulantSeries`,
  {forward}`TauCeti.coeff_four_freeCumulantSeries` — the same formulas for the coefficients of the
  free cumulant series.
* {forward}`TauCeti.apply_pow_three_eq_coeff_freeCumulantSeries`,
  {forward}`TauCeti.apply_pow_four_eq_coeff_freeCumulantSeries` — conversely,
  $`m_3 = \kappa_3 + 3\kappa_2\kappa_1 + \kappa_1^3` and
  $`m_4 = \kappa_4 + 4\kappa_3\kappa_1 + 2\kappa_2^2 + 6\kappa_2\kappa_1^2 + \kappa_1^4`.

## Implementation notes

$`\operatorname{NC}(3)` and $`\operatorname{NC}(4)` are listed explicitly (five and fourteen
partitions, a complete list since $`|\operatorname{NC}(n)| = \operatorname{catalan}(n)`), and the
moment–cumulant formula is solved for the cumulant of the partition into one part. The general
positions are reduced to {lean}`Fin 3` and {lean}`Fin 4` by
{name}`TauCeti.freeCumulant_comp_of_strictMonoOn`.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lecture 11.
-/

public section

open Finset PowerSeries

namespace TauCeti

variable {R A α : Type*} [CommRing R] [Monoid A] [LinearOrder α] (φ : A → R)

/-- The five noncrossing partitions of three positions. -/
private def nc3 : Fin 5 → NoncrossingPartition (univ : Finset (Fin 3)) :=
  ![⟨⟨{{0}, {1}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 2}, {1}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1, 2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{univ}, by decide, by decide, by decide⟩, by decide⟩]

/-- The list {name}`nc3` is all of $`\operatorname{NC}(3)`: its five entries are distinct and
$`|\operatorname{NC}(3)| = \operatorname{catalan}(3) = 5`.
-/
private theorem nc3_bijective : Function.Bijective nc3 :=
  (Fintype.bijective_iff_injective_and_card nc3).2
    ⟨by decide, by rw [NoncrossingPartition.card_fin_eq_catalan, catalan_three, Fintype.card_fin]⟩

/-- The fourteen noncrossing partitions of four positions: all partitions of four positions except
the crossing pairing $`\{0, 2\}\{1, 3\}`. -/
private def nc4 : Fin 14 → NoncrossingPartition (univ : Finset (Fin 4)) :=
  ![⟨⟨{{0}, {1}, {2}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1}, {2}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 2}, {1}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 3}, {1}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1, 2}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1, 3}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1}, {2, 3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1}, {2, 3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 3}, {1, 2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1, 2}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1, 3}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 2, 3}, {1}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1, 2, 3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{univ}, by decide, by decide, by decide⟩, by decide⟩]

/-- The list {name}`nc4` is all of $`\operatorname{NC}(4)`: its fourteen entries are distinct and
$`|\operatorname{NC}(4)| = \operatorname{catalan}(4) = 14`. -/
private theorem nc4_bijective : Function.Bijective nc4 :=
  (Fintype.bijective_iff_injective_and_card nc4).2
    ⟨by decide, by
      rw [NoncrossingPartition.card_fin_eq_catalan, Nat.catalan_four, Fintype.card_fin]⟩

/-- The third free cumulant $`\kappa_3(a_0, a_1, a_2)` of a word indexed by {lean}`Fin 3`. -/
private theorem freeCumulant_univ_fin_three (a : Fin 3 → A) :
    freeCumulant φ a univ = φ (a 0 * a 1 * a 2) - φ (a 0 * a 1) * φ (a 2) -
      φ (a 0 * a 2) * φ (a 1) - φ (a 0) * φ (a 1 * a 2) + 2 * φ (a 0) * φ (a 1) * φ (a 2) := by
  -- Expand the moment–cumulant formula over the five partitions of `nc3` and solve for the term
  -- of the partition into one part.
  have h := apply_prod_ofFn_eq_sum_prod_freeCumulant φ (n := 3) (by norm_num) a
  rw [← Fintype.sum_bijective nc3 nc3_bijective _ _ fun _ => rfl] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, nc3, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Fin.reduceSucc] at h
  simp (disch := decide) only [prod_insert, prod_singleton] at h
  simp only [freeCumulant_singleton,
    freeCumulant_pair φ a (by decide : (0 : Fin 3) < 1),
    freeCumulant_pair φ a (by decide : (0 : Fin 3) < 2),
    freeCumulant_pair φ a (by decide : (1 : Fin 3) < 2)] at h
  -- Reassociate the products inside `φ` so that both sides use the same atoms.
  simp only [mul_assoc] at h ⊢
  linear_combination -h

/-- The third free cumulant: for positions $`i < j < k`,
$`\kappa_3(a_i, a_j, a_k) = \varphi(a_i a_j a_k) - \varphi(a_i a_j)\varphi(a_k) - \varphi(a_i a_k)\varphi(a_j) - \varphi(a_i)\varphi(a_j a_k) + 2\varphi(a_i)\varphi(a_j)\varphi(a_k)`.
-/
theorem freeCumulant_triple (a : α → A) {i j k : α} (hij : i < j) (hjk : j < k) :
    freeCumulant φ a {i, j, k} = φ (a i * a j * a k) - φ (a i * a j) * φ (a k) -
      φ (a i * a k) * φ (a j) - φ (a i) * φ (a j * a k) + 2 * φ (a i) * φ (a j) * φ (a k) := by
  have he : StrictMono ![i, j, k] := by
    simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hij, hjk]
  have himg : (univ : Finset (Fin 3)).image ![i, j, k] = {i, j, k} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  rw [← himg, ← freeCumulant_comp_of_strictMonoOn φ (he.strictMonoOn _),
    freeCumulant_univ_fin_three]
  simp only [Function.comp_apply, Matrix.cons_val]

/-- The fourth free cumulant $`\kappa_4(a_0, a_1, a_2, a_3)` of a word indexed by {lean}`Fin 4`. -/
private theorem freeCumulant_univ_fin_four (a : Fin 4 → A) :
    freeCumulant φ a univ = φ (a 0 * a 1 * a 2 * a 3)
      - φ (a 0 * a 1 * a 2) * φ (a 3) - φ (a 0 * a 1 * a 3) * φ (a 2)
      - φ (a 0 * a 2 * a 3) * φ (a 1) - φ (a 0) * φ (a 1 * a 2 * a 3)
      - φ (a 0 * a 1) * φ (a 2 * a 3) - φ (a 0 * a 3) * φ (a 1 * a 2)
      + 2 * φ (a 0 * a 1) * φ (a 2) * φ (a 3) + 2 * φ (a 0) * φ (a 1 * a 2) * φ (a 3)
      + 2 * φ (a 0) * φ (a 1) * φ (a 2 * a 3) + 2 * φ (a 0 * a 3) * φ (a 1) * φ (a 2)
      + φ (a 0 * a 2) * φ (a 1) * φ (a 3) + φ (a 0) * φ (a 1 * a 3) * φ (a 2)
      - 5 * φ (a 0) * φ (a 1) * φ (a 2) * φ (a 3) := by
  -- Expand the moment–cumulant formula over the fourteen partitions of `nc4`, write the cumulants
  -- of the proper parts through moments, and solve for the term of the partition into one part.
  have h := apply_prod_ofFn_eq_sum_prod_freeCumulant φ (n := 4) (by norm_num) a
  rw [← Fintype.sum_bijective nc4 nc4_bijective _ _ fun _ => rfl] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, nc4, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Fin.reduceSucc] at h
  simp (disch := decide) only [prod_insert, prod_singleton] at h
  simp only [freeCumulant_singleton,
    freeCumulant_pair φ a (by decide : (0 : Fin 4) < 1),
    freeCumulant_pair φ a (by decide : (0 : Fin 4) < 2),
    freeCumulant_pair φ a (by decide : (0 : Fin 4) < 3),
    freeCumulant_pair φ a (by decide : (1 : Fin 4) < 2),
    freeCumulant_pair φ a (by decide : (1 : Fin 4) < 3),
    freeCumulant_pair φ a (by decide : (2 : Fin 4) < 3),
    freeCumulant_triple φ a (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2),
    freeCumulant_triple φ a (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3),
    freeCumulant_triple φ a (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    freeCumulant_triple φ a (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)] at h
  -- Reassociate the products inside `φ` so that both sides use the same atoms.
  simp only [mul_assoc] at h ⊢
  linear_combination -h

/-- The fourth free cumulant: for positions $`i < j < k < l`, $`\kappa_4(a_i, a_j, a_k, a_l)` is the
explicit form of $`\sum_{\pi \in \operatorname{NC}(4)} \mu(\pi, 1_4) \varphi_\pi`. The partition
into one part has coefficient $`1`; the four partitions with a part of size three and the pairings
$`\{i, j\}\{k, l\}` and $`\{i, l\}\{j, k\}` have coefficient $`-1`; a pair of cyclically adjacent
positions with two singletons has coefficient $`2`; the pairs $`\{i, k\}` and $`\{j, l\}` with two
singletons have coefficient $`1`; the partition into singletons has coefficient $`-5`. The crossing
pairing $`\{i, k\}\{j, l\}` does not occur. -/
theorem freeCumulant_quadruple (a : α → A) {i j k l : α} (hij : i < j) (hjk : j < k)
    (hkl : k < l) :
    freeCumulant φ a {i, j, k, l} = φ (a i * a j * a k * a l)
      - φ (a i * a j * a k) * φ (a l) - φ (a i * a j * a l) * φ (a k)
      - φ (a i * a k * a l) * φ (a j) - φ (a i) * φ (a j * a k * a l)
      - φ (a i * a j) * φ (a k * a l) - φ (a i * a l) * φ (a j * a k)
      + 2 * φ (a i * a j) * φ (a k) * φ (a l) + 2 * φ (a i) * φ (a j * a k) * φ (a l)
      + 2 * φ (a i) * φ (a j) * φ (a k * a l) + 2 * φ (a i * a l) * φ (a j) * φ (a k)
      + φ (a i * a k) * φ (a j) * φ (a l) + φ (a i) * φ (a j * a l) * φ (a k)
      - 5 * φ (a i) * φ (a j) * φ (a k) * φ (a l) := by
  have he : StrictMono ![i, j, k, l] := by
    simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hij, hjk, hkl]
  have himg : (univ : Finset (Fin 4)).image ![i, j, k, l] = {i, j, k, l} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  rw [← himg, ← freeCumulant_comp_of_strictMonoOn φ (he.strictMonoOn _),
    freeCumulant_univ_fin_four]
  simp only [Function.comp_apply, Matrix.cons_val]

/-- The third coefficient of the free cumulant series is
$`\kappa_3(a, a, a) = \varphi (a^3) - 3 \varphi (a^2) \varphi a + 2 (\varphi a)^3`. -/
theorem coeff_three_freeCumulantSeries (a : A) :
    coeff 3 (freeCumulantSeries φ a) = φ (a ^ 3) - 3 * φ (a ^ 2) * φ a + 2 * φ a ^ 3 := by
  rw [coeff_freeCumulantSeries, freeCumulant_univ_fin_three]
  simp only [pow_succ, pow_zero, one_mul]
  ring

/-- The fourth coefficient of the free cumulant series is
$`\kappa_4(a, a, a, a) = \varphi(a^4) - 4\varphi(a^3)\varphi(a) - 2\varphi(a^2)^2 + 10\varphi(a^2)\varphi(a)^2 - 5\varphi(a)^4`.
-/
theorem coeff_four_freeCumulantSeries (a : A) :
    coeff 4 (freeCumulantSeries φ a) = φ (a ^ 4) - 4 * φ (a ^ 3) * φ a - 2 * φ (a ^ 2) ^ 2 +
      10 * φ (a ^ 2) * φ a ^ 2 - 5 * φ a ^ 4 := by
  rw [coeff_freeCumulantSeries, freeCumulant_univ_fin_four]
  simp only [pow_succ, pow_zero, one_mul]
  ring

/-- The third free cumulant of a constant word is
$`\kappa_3(x, x, x) = \varphi (x^3) - 3 \varphi (x^2) \varphi x + 2 (\varphi x)^3`. -/
theorem freeCumulant_const_of_card_eq_three (x : A) {B : Finset α} (hB : #B = 3) :
    freeCumulant φ (fun _ => x) B = φ (x ^ 3) - 3 * φ (x ^ 2) * φ x + 2 * φ x ^ 3 := by
  rw [freeCumulant_const_eq_coeff_freeCumulantSeries, hB, coeff_three_freeCumulantSeries]

/-- The fourth free cumulant of a constant word is
$`\kappa_4(x, x, x, x) = \varphi(x^4) - 4\varphi(x^3)\varphi(x) - 2\varphi(x^2)^2 + 10\varphi(x^2)\varphi(x)^2 - 5\varphi(x)^4`.
-/
theorem freeCumulant_const_of_card_eq_four (x : A) {B : Finset α} (hB : #B = 4) :
    freeCumulant φ (fun _ => x) B = φ (x ^ 4) - 4 * φ (x ^ 3) * φ x - 2 * φ (x ^ 2) ^ 2 +
      10 * φ (x ^ 2) * φ x ^ 2 - 5 * φ x ^ 4 := by
  rw [freeCumulant_const_eq_coeff_freeCumulantSeries, hB, coeff_four_freeCumulantSeries]

/-- The third moment through the free cumulants $`\kappa_n`, the $`n`-th coefficient of
{lean}`freeCumulantSeries φ a`: $`\varphi (a^3) = \kappa_3 + 3 \kappa_2 \kappa_1 + \kappa_1^3`. -/
theorem apply_pow_three_eq_coeff_freeCumulantSeries (a : A) :
    φ (a ^ 3) = coeff 3 (freeCumulantSeries φ a) +
      3 * coeff 2 (freeCumulantSeries φ a) * coeff 1 (freeCumulantSeries φ a) +
        coeff 1 (freeCumulantSeries φ a) ^ 3 := by
  rw [coeff_three_freeCumulantSeries, coeff_two_freeCumulantSeries,
    coeff_one_freeCumulantSeries]
  ring

/-- The fourth moment through the free cumulants $`\kappa_n`, the $`n`-th coefficient of
{lean}`freeCumulantSeries φ a`:
$`\varphi (a^4) = \kappa_4 + 4 \kappa_3 \kappa_1 + 2 \kappa_2^2 + 6 \kappa_2 \kappa_1^2 + \kappa_1^4`.
-/
theorem apply_pow_four_eq_coeff_freeCumulantSeries (a : A) :
    φ (a ^ 4) = coeff 4 (freeCumulantSeries φ a) +
      4 * coeff 3 (freeCumulantSeries φ a) * coeff 1 (freeCumulantSeries φ a) +
        2 * coeff 2 (freeCumulantSeries φ a) ^ 2 +
          6 * coeff 2 (freeCumulantSeries φ a) * coeff 1 (freeCumulantSeries φ a) ^ 2 +
            coeff 1 (freeCumulantSeries φ a) ^ 4 := by
  rw [coeff_four_freeCumulantSeries, coeff_three_freeCumulantSeries,
    coeff_two_freeCumulantSeries, coeff_one_freeCumulantSeries]
  ring

end TauCeti
