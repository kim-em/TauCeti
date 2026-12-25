/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Combinatorics.NoncrossingPartition.Interval
public import TauCeti.Data.Finset.Sort
import TauCeti.Algebra.BigOperators.Group.List
import scripts.DocRoles

set_option doc.verso true

/-!
# Free cumulants

Let $`\varphi : A \to R` be a function on a monoid $`A` (in free probability, a linear functional on
an algebra $`A`, used through its coercion to a function), and let $`a : \alpha \to A` assign an
element of $`A` to each position of a linear order $`\alpha`. For a finite set $`s` of positions and
a finite partition $`P` of $`s`, the _block moment_ $`\varphi_P(a)` is the product over the parts
$`B` of $`P` of the moments $`\varphi(a_{b_1} \cdot \cdots \cdot a_{b_k})`, where
$`b_1 < \cdots < b_k` lists $`B` in increasing order.

The _free cumulants_ are obtained from the block moments by Möbius inversion on the lattice
$`\operatorname{NC}(s)` of noncrossing partitions of $`s`: for $`\pi \in \operatorname{NC}(s)`,
$`\kappa_{\pi}(a) = \sum_{\sigma \le \pi} \mu(\sigma, \pi) \varphi_{\sigma}(a)`, where $`\mu` is the
Möbius function of $`\operatorname{NC}(s)`, and the free cumulant of the word $`(a_i)_{i \in s}` is
$`\kappa_s(a) = \kappa_{1_s}(a)` for the partition $`1_s` of $`s` into one part. Equivalently, the
cumulants are the unique family satisfying the moment–cumulant formula
$`\varphi_{\pi}(a) = \sum_{\sigma \le \pi} \kappa_{\sigma}(a)`; in particular, for nonempty $`s`,
$`\varphi(a_{i_1} \cdots a_{i_n}) = \sum_{\pi \in \operatorname{NC}(s)} \kappa_{\pi}(a)` where
$`i_1 < \cdots < i_n` lists $`s`. Taking $`s` equal to {name}`Finset.univ` of type
$`\operatorname{Finset}(\operatorname{Fin}(n))` gives the cumulants $`\kappa_n(a_1, \ldots, a_n)` of
free probability.

The cumulant of a noncrossing partition is the product of the cumulants of the words read along its
parts, $`\kappa_{\pi}(a) = \prod_{B \in \pi} \kappa_B(a)`. This follows by induction from the
factorisation of the lower interval $`[0_s, \pi]` of $`\operatorname{NC}(s)` as the product of the
lattices $`\operatorname{NC}(B)` over the parts $`B` of $`\pi`, and turns the moment–cumulant
formula into its usual multiplicative form
$`\varphi(a_{i_1} \cdots a_{i_n}) = \sum_{\pi \in \operatorname{NC}(s)} \prod_{B \in \pi} \kappa_B(a)`.

When $`\varphi 1 = 1`, a free cumulant of order at least two vanishes as soon as one of its
arguments is the unit. In the moment–cumulant formula for such a word, the partitions in which the
unit forms a part on its own reproduce the moment of the word with the unit deleted, and in every
remaining partition other than $`1_s` the part through the unit gives a shorter cumulant with a unit
argument.

Apart from that vanishing result, no normalisation $`\varphi 1 = 1` is assumed; positivity and
traciality are never assumed. For $`s = \emptyset` the cumulant $`\kappa_{\emptyset}(a)` is the
empty product $`1`; it carries no meaning, since free cumulants are indexed by $`n \ge 1`.

## Main definitions

* {forward}`TauCeti.partitionMoment` applied to φ, a and P — the block moment $`\varphi_P(a)` of a
  finite partition $`P`.
* {forward}`TauCeti.partitionCumulant` applied to φ, a and π — the free cumulant $`\kappa_{\pi}(a)`
  of a noncrossing partition $`\pi`, defined by Möbius inversion on $`\operatorname{NC}(s)`.
* {forward}`TauCeti.freeCumulant` applied to φ, a and s — the free cumulant $`\kappa_s(a)` of the
  word $`(a_i)_{i \in s}`.

## Main results

* {forward}`TauCeti.sum_Iic_partitionCumulant` — the moment–cumulant formula
  $`\sum_{\sigma \le \pi} \kappa_{\sigma}(a) = \varphi_{\pi}(a)`, and
  {forward}`TauCeti.eq_partitionCumulant_of_forall_sum_Iic` — the cumulants are the only family
  satisfying it.
* {forward}`TauCeti.apply_prod_eq_sum_partitionCumulant` and
  {forward}`TauCeti.apply_prod_ofFn_eq_sum_partitionCumulant` — a moment is the sum of the cumulants
  over all noncrossing partitions.
* {forward}`TauCeti.freeCumulant_eq_sum_mu_mul_partitionMoment` — the cumulant is the sum of the
  block moments weighted by $`\mu(\pi, 1_s)`.
* {forward}`TauCeti.partitionCumulant_eq_of_orderIso` and
  {forward}`TauCeti.freeCumulant_eq_of_orderIso` — free cumulants transport along order isomorphisms
  of noncrossing partition lattices that match block moments.
* {forward}`TauCeti.partitionCumulant_eq_prod_freeCumulant` — the cumulants are multiplicative,
  $`\kappa_{\pi}(a) = \prod_{B \in \pi} \kappa_B(a)`; hence
  {forward}`TauCeti.apply_prod_eq_sum_prod_freeCumulant` and
  {forward}`TauCeti.apply_prod_ofFn_eq_sum_prod_freeCumulant` — a moment is the sum over all
  noncrossing partitions of the products of the cumulants along their parts.
* {forward}`TauCeti.apply_pow_card_eq_sum_prod_freeCumulant` — the same for the powers of one
  element, and {forward}`TauCeti.freeCumulant_const_eq_of_forall_apply_pow` — conversely, a sequence
  $`c` that produces the moments of an element through this formula is its sequence of free
  cumulants.
* {forward}`TauCeti.freeCumulant_eq_of_forall_apply_prod_eq_sum_prod` — more generally, a function
  on the subsets of $`s` that satisfies this multiplicative formula for every nonempty subset is the
  family of free cumulants.
* {forward}`TauCeti.freeCumulant_singleton` and {forward}`TauCeti.freeCumulant_pair` — the first two
  cumulants are the mean $`\varphi a_i` and the covariance
  $`\varphi(a_i \cdot a_j) - \varphi(a_i) \cdot \varphi(a_j)`.
* {forward}`TauCeti.freeCumulant_const_of_card_eq_two` — the second free cumulant of a constant word
  is the variance $`\varphi (x^2) - \varphi x^2`.
* {forward}`TauCeti.freeCumulant_eq_zero_of_apply_eq_one` — if $`\varphi 1 = 1`, the free cumulant
  of a word of length at least two with a unit argument vanishes.
* {forward}`TauCeti.sum_prod_freeCumulant_mul_eq_sum_erase_of_apply_eq_one` — a unit letter can be
  deleted from the multiplicative moment–cumulant sum, weighted by a function of the number of
  parts.
* {forward}`TauCeti.partitionMoment_const` — the block moment of a constant word $`(x, \ldots, x)`
  is the product of the moments $`\varphi(x^{\# B})` over the parts $`B`.
* {forward}`TauCeti.partitionMoment_congr`, {forward}`TauCeti.partitionCumulant_congr` and
  {forward}`TauCeti.freeCumulant_congr` — block moments and cumulants depend only on the letters at
  the positions of $`s`.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lectures 10 and 11
  (Proposition 11.15 for the vanishing of cumulants with a unit argument).
* R. Speicher, *Multiplicative functions on the lattice of non-crossing partitions and free
  convolution*, Math. Ann. 298 (1994), 611–628.
-/

public section

open Finset IncidenceAlgebra

namespace TauCeti

variable {R A α : Type*} [LinearOrder α] {s : Finset α}

section Moment

variable [CommMonoid R] [Monoid A]

/-- The _block moment_ $`\varphi_P(a)` of a finite partition {lean}`P` of a set {lean}`s` of
positions: the product over the parts $`B` of {lean}`P` of
$`\varphi(a_{b_1} \cdot \cdots \cdot a_{b_k})`, where $`b_1 < \cdots < b_k` lists $`B` in increasing
order. -/
def partitionMoment (φ : A → R) (a : α → A) (P : Finpartition s) : R :=
  ∏ B ∈ P.parts, φ ((B.sort.map a).prod)

/-- Unfolding of the block moment. -/
theorem partitionMoment_def (φ : A → R) (a : α → A) (P : Finpartition s) :
    partitionMoment φ a P = ∏ B ∈ P.parts, φ ((B.sort.map a).prod) := by
  rw [partitionMoment]

/-- The block moment $`\varphi_P(a)` depends only on the letters of {lean}`a` at the positions of
{lean}`s`. -/
theorem partitionMoment_congr (φ : A → R) {a b : α → A} (h : Set.EqOn a b s) (P : Finpartition s) :
    partitionMoment φ a P = partitionMoment φ b P := by
  rw [partitionMoment_def, partitionMoment_def]
  refine prod_congr rfl fun B hB => ?_
  rw [List.map_congr_left fun x hx => h (P.le hB ((mem_sort _).1 hx))]

/-- The block moment of a constant word $`(x, \ldots, x)` is the product over the parts $`B` of the
moments $`\varphi(x^{\# B})`. -/
@[simp]
theorem partitionMoment_const (φ : A → R) (x : A) (P : Finpartition s) :
    partitionMoment φ (fun _ => x) P = ∏ B ∈ P.parts, φ (x ^ #B) := by
  simp [partitionMoment_def, List.map_const', List.prod_replicate]

/-- The block moment of the partition into singletons is the product of the individual
moments. -/
@[simp]
theorem partitionMoment_bot (φ : A → R) (a : α → A) :
    partitionMoment φ a (⊥ : Finpartition s) = ∏ i ∈ s, φ (a i) := by
  simp [partitionMoment_def]

/-- The block moment of the partition of a nonempty set into one part is the moment of the whole
word, read in increasing order. -/
@[simp]
theorem partitionMoment_top (φ : A → R) (a : α → A) (hs : s.Nonempty) :
    partitionMoment φ a (⊤ : Finpartition s) = φ ((s.sort.map a).prod) := by
  rw [partitionMoment_def, Finpartition.parts_top hs.ne_empty, prod_singleton]

end Moment

section Cumulant

variable [CommRing R] [Monoid A]

/-- The _free cumulant_ $`\kappa_{\pi}(a)` of a noncrossing partition {lean}`π` of {lean}`s`,
defined by Möbius inversion of the block moments on the lattice of noncrossing partitions:
$`\kappa_{\pi}(a) = \sum_{\sigma \le \pi} \mu(\sigma, \pi) \varphi_{\sigma}(a)`. -/
def partitionCumulant (φ : A → R) (a : α → A) (π : NoncrossingPartition s) : R :=
  ∑ σ ∈ Iic π, mu R σ π * partitionMoment φ a σ.val

/-- Unfolding of the free cumulant of a noncrossing partition. -/
theorem partitionCumulant_def (φ : A → R) (a : α → A) (π : NoncrossingPartition s) :
    partitionCumulant φ a π = ∑ σ ∈ Iic π, mu R σ π * partitionMoment φ a σ.val := by
  rw [partitionCumulant]

/-- The _free cumulant_ $`\kappa_s(a)` of the word $`(a_i)_{i \in s}`: the cumulant of the partition
of {lean}`s` into one part. For $`s` equal to {name}`Finset.univ` of type
$`\operatorname{Finset}(\operatorname{Fin}(n))` with $`n \ge 1` this is the $`n`-th free cumulant
$`\kappa_n(a_1, \ldots, a_n)`; for $`s = \emptyset` it is the meaningless value $`1`. -/
def freeCumulant (φ : A → R) (a : α → A) (s : Finset α) : R :=
  partitionCumulant φ a (⊤ : NoncrossingPartition s)

/-- Unfolding of the free cumulant of a word. -/
theorem freeCumulant_def (φ : A → R) (a : α → A) (s : Finset α) :
    freeCumulant φ a s = partitionCumulant φ a (⊤ : NoncrossingPartition s) := by
  rw [freeCumulant]

/-- The free cumulant $`\kappa_{\pi}(a)` depends only on the letters of {lean}`a` at the positions
of {lean}`s`. -/
theorem partitionCumulant_congr (φ : A → R) {a b : α → A} (h : Set.EqOn a b s)
    (π : NoncrossingPartition s) : partitionCumulant φ a π = partitionCumulant φ b π := by
  simp_rw [partitionCumulant_def, partitionMoment_congr φ h]

/-- The free cumulant $`\kappa_s(a)` depends only on the letters of {lean}`a` at the positions of
{lean}`s`. -/
theorem freeCumulant_congr (φ : A → R) {a b : α → A} (h : Set.EqOn a b s) :
    freeCumulant φ a s = freeCumulant φ b s := by
  rw [freeCumulant_def, freeCumulant_def, partitionCumulant_congr φ h]

variable (φ : A → R) (a : α → A)

/-- The _moment–cumulant formula_: the block moment of a noncrossing partition {lean}`π` is the sum
of the free cumulants of the noncrossing partitions refining {lean}`π`. -/
theorem sum_Iic_partitionCumulant (π : NoncrossingPartition s) :
    ∑ σ ∈ Iic π, partitionCumulant φ a σ = partitionMoment φ a π.val := by
  simp_rw [partitionCumulant_def]
  exact sum_Iic_sum_Iic_mu_mul (fun σ : NoncrossingPartition s => partitionMoment φ a σ.val) π

/-- The free cumulants are the only family satisfying the moment–cumulant formula
$`\sum_{\sigma \le \pi} c_{\sigma} = \varphi_{\pi}(a)`. -/
theorem eq_partitionCumulant_of_forall_sum_Iic (c : NoncrossingPartition s → R)
    (hc : ∀ π, ∑ σ ∈ Iic π, c σ = partitionMoment φ a π.val) : c = partitionCumulant φ a := by
  funext π
  rw [moebius_inversion_bot c (fun σ => partitionMoment φ a σ.val) (fun σ => (hc σ).symm) π,
    partitionCumulant_def]

/-- The free cumulant of the partition into singletons is the product of the individual
moments. -/
@[simp]
theorem partitionCumulant_bot :
    partitionCumulant φ a (⊥ : NoncrossingPartition s) = ∏ i ∈ s, φ (a i) := by
  simp [partitionCumulant_def]

/-- The free cumulant of a word is the sum over the noncrossing partitions $`\pi` of its block
moments weighted by the Möbius function,
$`\kappa_s(a) = \sum_{\pi \in \operatorname{NC}(s)} \mu(\pi, 1_s) \varphi_{\pi}(a)`. -/
theorem freeCumulant_eq_sum_mu_mul_partitionMoment (s : Finset α) :
    freeCumulant φ a s =
      ∑ π : NoncrossingPartition s, mu R π ⊤ * partitionMoment φ a π.val := by
  rw [freeCumulant_def, partitionCumulant_def, Iic_top]

/-- Elements with the same scalar moments have the same free cumulants on constant words. -/
theorem freeCumulant_const_eq_of_apply_pow_eq {x y : A}
    (h : ∀ k, φ (x ^ k) = φ (y ^ k)) (s : Finset α) :
    freeCumulant φ (fun _ : α => x) s = freeCumulant φ (fun _ => y) s := by
  classical
  simp only [freeCumulant_eq_sum_mu_mul_partitionMoment, partitionMoment_def]
  congr 1
  ext π
  congr 1
  apply prod_congr rfl
  intro B _
  simpa using h #B

/-- The _moment–cumulant formula_ for a word: a moment of a nonempty word is the sum of its free
cumulants over all noncrossing partitions,
$`\varphi(a_{i_1} \cdots a_{i_n}) = \sum_{\pi \in \operatorname{NC}(s)} \kappa_{\pi}(a)` for
$`s = \{i_1 < \cdots < i_n\}`. -/
theorem apply_prod_eq_sum_partitionCumulant (hs : s.Nonempty) :
    φ ((s.sort.map a).prod) = ∑ π : NoncrossingPartition s, partitionCumulant φ a π := by
  rw [← partitionMoment_top φ a hs, ← NoncrossingPartition.coe_top, ← Iic_top,
    sum_Iic_partitionCumulant]

/-- The moment–cumulant formula for a word $`a_1, \ldots, a_n` with $`n \ge 1`:
$`\varphi(a_1 \cdots a_n) = \sum_{\pi \in \operatorname{NC}(n)} \kappa_{\pi}(a_1, \ldots, a_n)`. -/
theorem apply_prod_ofFn_eq_sum_partitionCumulant {n : ℕ} (hn : n ≠ 0) (a : Fin n → A) :
    φ (List.ofFn a).prod =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)), partitionCumulant φ a π := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [← apply_prod_eq_sum_partitionCumulant φ a univ_nonempty, Fin.sort_univ, List.ofFn_eq_map]

/-- The free cumulant of the empty word is the empty product $`1`. -/
@[simp]
theorem freeCumulant_empty : freeCumulant φ a ∅ = 1 := by
  rw [freeCumulant_def, Subsingleton.elim (⊤ : NoncrossingPartition (∅ : Finset α)) ⊥,
    partitionCumulant_bot, prod_empty]

/-- The first free cumulant is the mean, $`\kappa_1(a_i) = \varphi a_i`. -/
@[simp]
theorem freeCumulant_singleton (i : α) : freeCumulant φ a {i} = φ (a i) := by
  rw [freeCumulant_def, Subsingleton.elim (⊤ : NoncrossingPartition ({i} : Finset α)) ⊥,
    partitionCumulant_bot, prod_singleton]

/-- The second free cumulant is the covariance,
$`\kappa_2(a_i, a_j) = \varphi(a_i \cdot a_j) - \varphi(a_i) \cdot \varphi(a_j)` for positions
$`i < j`. -/
theorem freeCumulant_pair {i j : α} (hij : i < j) :
    freeCumulant φ a {i, j} = φ (a i * a j) - φ (a i) * φ (a j) := by
  have := apply_prod_eq_sum_partitionCumulant φ a (insert_nonempty i {j})
  rw [NoncrossingPartition.univ_eq_bot_top_of_card_le_two card_le_two, sum_pair
      (NoncrossingPartition.bot_ne_top_of_one_lt_card (by rw [card_pair hij.ne]; omega)),
    partitionCumulant_bot, prod_pair hij.ne, sort_pair _ hij.le hij.ne] at this
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  rw [freeCumulant_def, this, add_sub_cancel_left]

/-- The second free cumulant of a constant word is the variance of its letter,
$`\kappa_2(x, x) = \varphi (x^2) - \varphi x^2`. -/
theorem freeCumulant_const_of_card_eq_two (x : A) {B : Finset α} (hB : #B = 2) :
    freeCumulant φ (fun _ => x) B = φ (x ^ 2) - φ x ^ 2 := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hB
  rcases hij.lt_or_gt with h | h
  · rw [freeCumulant_pair _ _ h, sq, sq]
  · rw [pair_comm, freeCumulant_pair _ _ h, sq, sq]

/-- The free cumulants are _multiplicative_: the free cumulant of a noncrossing partition is the
product of the free cumulants of the words read along its parts,
$`\kappa_{\pi}(a) = \prod_{B \in \pi} \kappa_B(a)`. -/
theorem partitionCumulant_eq_prod_freeCumulant (π : NoncrossingPartition s) :
    partitionCumulant φ a π = ∏ B ∈ π.val.parts, freeCumulant φ a B := by
  -- Strong induction on `#s`, and for fixed `s` well-founded induction on `π ∈ NC(s)`.
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  induction π using WellFoundedLT.induction with | _ π ihπ =>
  by_cases hlt : ∀ B ∈ π.val.parts, #B < n
  · -- Every part `B` of `π` is smaller than `s`, so by induction the moment of the word along
    -- `B` is the sum over `NC(B)` of products of free cumulants; factoring over the parts of `π`
    -- turns the block moment of `π` into the sum over `σ ≤ π` of the products for `σ`. Comparing
    -- with the moment–cumulant formula, whose terms for `σ < π` agree by induction, leaves the
    -- term `σ = π`.
    have h : partitionMoment φ a π.val = ∑ σ ∈ Iic π, ∏ B ∈ σ.val.parts, freeCumulant φ a B := by
      rw [NoncrossingPartition.sum_Iic_prod_parts_eq_prod_sum, partitionMoment_def]
      refine prod_congr rfl fun B hB => ?_
      rw [apply_prod_eq_sum_partitionCumulant φ a (π.val.nonempty_of_mem_parts hB)]
      exact sum_congr rfl fun τ _ => ih #B (hlt B hB) τ rfl
    rw [← sum_Iic_partitionCumulant, Iic_eq_cons_Iio, sum_cons, sum_cons,
      sum_congr rfl fun σ hσ => ihπ σ (mem_Iio.1 hσ)] at h
    exact add_right_cancel h
  · -- Otherwise some part of `π` is all of `s`, so `π` is the partition into one part.
    obtain ⟨B, hB, hnB⟩ : ∃ B ∈ π.val.parts, n ≤ #B := by simpa using hlt
    have hBs : B = s := eq_of_subset_of_card_le (π.val.le hB) (hn ▸ hnB)
    subst hBs
    have hπ : π = ⊤ :=
      Subtype.ext <| (π.val.eq_top_of_mem_parts hB).trans NoncrossingPartition.coe_top.symm
    rw [hπ, NoncrossingPartition.coe_top,
      Finpartition.parts_top (π.val.nonempty_of_mem_parts hB).ne_empty, prod_singleton,
      freeCumulant_def]

/-- The _moment–cumulant formula_ in multiplicative form: the block moment of a noncrossing
partition {lean}`π` is the sum, over the noncrossing partitions $`\sigma` refining {lean}`π`, of the
products of the free cumulants along the parts of $`\sigma`. -/
theorem partitionMoment_eq_sum_prod_freeCumulant (π : NoncrossingPartition s) :
    partitionMoment φ a π.val = ∑ σ ∈ Iic π, ∏ B ∈ σ.val.parts, freeCumulant φ a B := by
  simp_rw [← sum_Iic_partitionCumulant, partitionCumulant_eq_prod_freeCumulant]

/-- The _moment–cumulant formula_ for a nonempty word in multiplicative form:
$`\varphi(a_{i_1} \cdots a_{i_n}) = \sum_{\pi \in \operatorname{NC}(s)} \prod_{B \in \pi} \kappa_B(a)`
for $`s = \{i_1 < \cdots < i_n\}`. -/
theorem apply_prod_eq_sum_prod_freeCumulant (hs : s.Nonempty) :
    φ ((s.sort.map a).prod) =
      ∑ π : NoncrossingPartition s, ∏ B ∈ π.val.parts, freeCumulant φ a B := by
  simp_rw [apply_prod_eq_sum_partitionCumulant φ a hs, partitionCumulant_eq_prod_freeCumulant]

/-- The _moment–cumulant formula_ for a word $`a_1, \ldots, a_n` with $`n \ge 1` in multiplicative
form:
$`\varphi(a_1 \cdots a_n) = \sum_{\pi \in \operatorname{NC}(n)} \prod_{B \in \pi} \kappa_B(a_1, \ldots, a_n)`.
-/
theorem apply_prod_ofFn_eq_sum_prod_freeCumulant {n : ℕ} (hn : n ≠ 0) (a : Fin n → A) :
    φ (List.ofFn a).prod =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)), ∏ B ∈ π.val.parts, freeCumulant φ a B
          := by
  simp_rw [apply_prod_ofFn_eq_sum_partitionCumulant φ hn a, partitionCumulant_eq_prod_freeCumulant]

/-- The _moment–cumulant formula_ for the powers of a single element: for nonempty {lean}`s`,
$`\varphi(x^{\# s}) = \sum_{\pi \in \operatorname{NC}(s)} \prod_{B \in \pi} \kappa_B(x, \ldots, x)`.
-/
theorem apply_pow_card_eq_sum_prod_freeCumulant (x : A) (hs : s.Nonempty) :
    φ (x ^ #s) = ∑ π : NoncrossingPartition s, ∏ B ∈ π.val.parts, freeCumulant φ (fun _ => x) B
        := by
  simpa [List.map_const', List.prod_replicate] using
    apply_prod_eq_sum_prod_freeCumulant φ (fun _ => x) hs

/-- The free cumulants of a single element are determined by its moments: if the moments of
{lean}`x` are given by the moment–cumulant formula for a sequence {lean}`c`, that is
$`\varphi(x^{\# t}) = \sum_{\pi \in \operatorname{NC}(t)} \prod_{B \in \pi} c(\# B)` for every
nonempty $`t \subseteq s`, then $`\kappa_s(x, \ldots, x) = c(\# s)`. -/
theorem freeCumulant_const_eq_of_forall_apply_pow {x : A} (c : ℕ → R) (hs : s.Nonempty)
    (h : ∀ t ⊆ s, t.Nonempty →
      φ (x ^ #t) = ∑ π : NoncrossingPartition t, ∏ B ∈ π.val.parts, c #B) :
    freeCumulant φ (fun _ => x) s = c #s := by
  -- The multiplicative family `π ↦ ∏_{B ∈ π} c #B` satisfies the moment–cumulant formula, so it
  -- is the family of free cumulants.
  have hc := eq_partitionCumulant_of_forall_sum_Iic φ (fun _ => x)
    (fun π : NoncrossingPartition s => ∏ B ∈ π.val.parts, c #B) fun π => by
      rw [NoncrossingPartition.sum_Iic_prod_parts_eq_prod_sum, partitionMoment_const]
      exact prod_congr rfl fun B hB => (h B (π.val.le hB) (π.val.nonempty_of_mem_parts hB)).symm
  rw [freeCumulant_def, ← congrFun hc ⊤, NoncrossingPartition.coe_top,
    Finpartition.parts_top hs.ne_empty, prod_singleton]

/-- The free cumulants are determined by the multiplicative moment–cumulant formula: if a function
{lean}`f` on the subsets of {lean}`s` satisfies
$`\varphi(a_{i_1} \cdots a_{i_k}) = \sum_{\pi \in \operatorname{NC}(X)} \prod_{C \in \pi} f(C)` for
every nonempty $`X = \{i_1 < \cdots < i_k\} \subseteq s`, then $`\kappa_s(a) = f s` for nonempty
{lean}`s`. -/
theorem freeCumulant_eq_of_forall_apply_prod_eq_sum_prod (f : Finset α → R)
    (hf : ∀ X ⊆ s, X.Nonempty →
      φ ((X.sort.map a).prod) = ∑ π : NoncrossingPartition X, ∏ C ∈ π.val.parts, f C)
    (hs : s.Nonempty) : freeCumulant φ a s = f s := by
  -- The multiplicative family `π ↦ ∏_{C ∈ π} f C` satisfies the moment–cumulant formula, since
  -- each lower interval of `NC(s)` factors over the parts.
  have h := eq_partitionCumulant_of_forall_sum_Iic φ a (fun π => ∏ C ∈ π.val.parts, f C)
    fun π => by
      rw [NoncrossingPartition.sum_Iic_prod_parts_eq_prod_sum, partitionMoment_def]
      exact prod_congr rfl fun C hC =>
        (hf C (π.val.le hC) (π.val.nonempty_of_mem_parts hC)).symm
  rw [freeCumulant_def, ← h]
  dsimp only
  rw [NoncrossingPartition.coe_top, Finpartition.parts_top hs.ne_empty, prod_singleton]

/-- In the multiplicative moment–cumulant formula for {lean}`s`, weighted by a function {lean}`w` of
the number of parts, the noncrossing partitions having {lean}`({i} : Finset α)` as a part contribute
the formula for {lean}`s.erase i` with the weight shifted by one, when {lean}`φ 1 = 1` and the
letter at {lean}`i` is the unit. -/
private theorem sum_filter_singleton_mem_parts_prod_freeCumulant_mul (h1 : φ 1 = 1) {i : α}
    (hai : a i = 1) (hi : i ∈ s) (w : ℕ → R) :
    ∑ π ∈ univ.filter fun π : NoncrossingPartition s => {i} ∈ π.val.parts,
      (∏ B ∈ π.val.parts, freeCumulant φ a B) * w #π.val.parts =
        ∑ τ : NoncrossingPartition (s.erase i),
          (∏ B ∈ τ.val.parts, freeCumulant φ a B) * w (#τ.val.parts + 1) := by
  rw [sum_subtype _ fun π => by rw [mem_filter, and_iff_right (mem_univ π)]]
  refine Fintype.sum_equiv (NoncrossingPartition.singletonPartEquiv hi) _ _ fun π => ?_
  rw [NoncrossingPartition.parts_singletonPartEquiv_apply, ← mul_prod_erase _ _ π.property,
    freeCumulant_singleton, hai, h1, one_mul,
    card_erase_add_one π.property]

/-- In the multiplicative moment–cumulant formula for a set {lean}`s` of at least two positions, the
noncrossing partitions not having {lean}`({i} : Finset α)` as a part contribute only $`\kappa_s(a)`,
provided every cumulant $`\kappa_t(a)` with $`i \in t \subset s` and {forward_lean}`1 < #t`
vanishes. -/
private theorem sum_filter_singleton_notMem_parts_prod_freeCumulant {i : α} (hi : i ∈ s)
    (hs : 1 < #s) (hvan : ∀ t ⊂ s, i ∈ t → 1 < #t → freeCumulant φ a t = 0) :
    ∑ π ∈ univ.filter fun π : NoncrossingPartition s => {i} ∉ π.val.parts,
      ∏ B ∈ π.val.parts, freeCumulant φ a B = freeCumulant φ a s := by
  have htop : (⊤ : NoncrossingPartition s).val.parts = {s} := by
    rw [NoncrossingPartition.coe_top, Finpartition.parts_top (card_pos.1 (by omega)).ne_empty]
  refine (sum_eq_single_of_mem ⊤ (mem_filter.2 ⟨mem_univ _, fun h => ?_⟩)
    fun π hπ hπtop => ?_).trans (by rw [htop, prod_singleton])
  · rw [htop, mem_singleton] at h
    rw [← h, card_singleton] at hs
    exact lt_irrefl 1 hs
  · have hpart := π.val.part_mem.2 hi
    have hipart := π.val.mem_part_self.2 hi
    refine prod_eq_zero hpart (hvan _ ?_ hipart ?_)
    · refine ssubset_of_subset_of_ne (π.val.le hpart) fun hps => hπtop ?_
      exact Subtype.ext <| (Finpartition.eq_top_of_mem_parts (by rwa [hps] at hpart)).trans
        NoncrossingPartition.coe_top.symm
    · obtain ⟨x, hx⟩ | hnt := Finset.Nonempty.exists_eq_singleton_or_nontrivial ⟨i, hipart⟩
      · rw [hx, mem_singleton] at hipart
        rw [hx, ← hipart] at hpart
        exact absurd hpart (mem_filter.1 hπ).2
      · exact one_lt_card_iff_nontrivial.2 hnt

/-- A free cumulant of order at least two vanishes as soon as one of its arguments is the unit, for
a normalised {lean}`φ`: if {lean}`φ 1 = 1`, $`i \in s`, {lean}`a i = 1` and {lean}`s` has at least
two elements, then $`\kappa_s(a) = 0`. -/
theorem freeCumulant_eq_zero_of_apply_eq_one (h1 : φ 1 = 1) {i : α} (hai : a i = 1)
    (hi : i ∈ s) (hs : 1 < #s) : freeCumulant φ a s = 0 := by
  induction hn : #s using Nat.strong_induction_on generalizing s with | _ n ih =>
  have hs' : (s.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem hi]
    omega
  -- Split the moment–cumulant formula for `s` according to whether `{i}` is a part. The partitions
  -- with the part `{i}` contribute the moment–cumulant formula for `s.erase i`, the partition `⊤`
  -- contributes `κ_s(a)`, and every other partition has a part through `i` of size between `2`
  -- and `#s - 1`, whose cumulant vanishes by induction.
  have h : φ (((s.erase i).sort.map a).prod) = φ ((s.sort.map a).prod) := by
    rw [sort_erase, List.prod_map_erase_of_eq_one _ _ hai]
  have hone := sum_filter_singleton_mem_parts_prod_freeCumulant_mul φ a h1 hai hi fun _ => 1
  simp only [mul_one] at hone
  rw [apply_prod_eq_sum_prod_freeCumulant φ a hs',
    apply_prod_eq_sum_prod_freeCumulant φ a (hs'.mono (erase_subset i s)),
    ← sum_filter_add_sum_filter_not univ fun π : NoncrossingPartition s => {i} ∈ π.val.parts,
    hone,
    sum_filter_singleton_notMem_parts_prod_freeCumulant φ a hi hs
      fun t ht hit hlt => ih _ (hn ▸ card_lt_card ht) hit hlt rfl] at h
  exact add_eq_left.1 h.symm

/-- A unit letter can be deleted from the multiplicative moment–cumulant sum weighted by a function
{lean}`w` of the number of parts: if {lean}`φ 1 = 1`, $`i \in s` and {lean}`a i = 1`, then
$`\sum_{\pi \in \operatorname{NC}(s)} \kappa_{\pi}(a) w(\#\pi) = \sum_{\tau \in \operatorname{NC}(s \setminus \{i\})} \kappa_{\tau}(a) w(\#\tau + 1)`.
-/
theorem sum_prod_freeCumulant_mul_eq_sum_erase_of_apply_eq_one (h1 : φ 1 = 1) {i : α}
    (hai : a i = 1) (hi : i ∈ s) (w : ℕ → R) :
    ∑ π : NoncrossingPartition s, (∏ B ∈ π.val.parts, freeCumulant φ a B) * w #π.val.parts =
      ∑ τ : NoncrossingPartition (s.erase i),
        (∏ B ∈ τ.val.parts, freeCumulant φ a B) * w (#τ.val.parts + 1) := by
  rw [← sum_filter_add_sum_filter_not univ fun π : NoncrossingPartition s => {i} ∈ π.val.parts,
    sum_filter_singleton_mem_parts_prod_freeCumulant_mul φ a h1 hai hi w, add_eq_left]
  -- A partition in which `i` is not a part of its own has a cumulant of order at least two through
  -- the unit letter, which vanishes.
  refine sum_eq_zero fun π hπ => ?_
  have hipart := π.val.mem_part_self.2 hi
  have hne : π.val.part i ≠ {i} := fun he => (mem_filter.1 hπ).2 (he ▸ π.val.part_mem.2 hi)
  rw [prod_eq_zero (π.val.part_mem.2 hi) (freeCumulant_eq_zero_of_apply_eq_one φ a h1 hai hipart
    (one_lt_card_iff_nontrivial.2 ((nontrivial_iff_ne_singleton hipart).2 hne))), zero_mul]

end Cumulant

section OrderIso

variable [CommRing R] [Monoid A] (φ : A → R) {β : Type*} [LinearOrder β] {t : Finset β}
  {a : α → A} {b : β → A}

/-- Free cumulants transport along an order isomorphism
$`e \colon \operatorname{NC}(s) \simeq_o \operatorname{NC}(t)` that matches the block moments of two
words: if $`\varphi_{\pi}(a) = \varphi_{e \pi}(b)` for every {lean}`π`, then
$`\kappa_{\pi}(a) = \kappa_{e \pi}(b)`. -/
theorem partitionCumulant_eq_of_orderIso (e : NoncrossingPartition s ≃o NoncrossingPartition t)
    (h : ∀ π, partitionMoment φ a π.val = partitionMoment φ b (e π).val)
    (π : NoncrossingPartition s) : partitionCumulant φ a π = partitionCumulant φ b (e π) := by
  refine (congrFun (eq_partitionCumulant_of_forall_sum_Iic φ a
    (fun π => partitionCumulant φ b (e π)) fun π => ?_) π).symm
  rw [h, ← sum_Iic_partitionCumulant φ b (e π)]
  exact Finset.sum_equiv e.toEquiv (fun σ => by simp) fun _ _ => rfl

/-- Free cumulants of two words agree when an order isomorphism
$`\operatorname{NC}(s) \simeq_o \operatorname{NC}(t)` matches their block moments. -/
theorem freeCumulant_eq_of_orderIso (e : NoncrossingPartition s ≃o NoncrossingPartition t)
    (h : ∀ π, partitionMoment φ a π.val = partitionMoment φ b (e π).val) :
    freeCumulant φ a s = freeCumulant φ b t := by
  rw [freeCumulant_def, partitionCumulant_eq_of_orderIso φ e h, e.map_top, freeCumulant_def]

end OrderIso

end TauCeti
