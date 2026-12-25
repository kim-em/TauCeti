/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.NoncrossingPartition.Narayana
public import TauCeti.Probability.FreeProbability.Cumulant.Series
public import TauCeti.Probability.FreeProbability.Semicircular.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Free Poisson elements

Let $`\varphi`, an $`R`-linear map from $`A` to $`R`, be a linear functional on an algebra $`A` over
a commutative ring $`R`. An element $`a : A` is _free Poisson of rate $`r` and jump size $`c`_ for
$`\varphi` when it has the moments

$`\varphi(a^n) = c^n \sum_{\pi \in \operatorname{NC}(n)} r^{|\pi|}`,

where $`|\pi|` is the number of parts of the noncrossing partition $`\pi`. By the moment–cumulant
formula these are exactly the moments of an element whose free cumulants are
$`\kappa_n(a, \ldots, a) = r \cdot c^n` for every $`n \ge 1`: each part $`B` of $`\pi` contributes
$`r \cdot c^{|B|}`, and the sizes of the parts add up to $`n`. For real $`r \ge 0` and $`c` these
are the moments of the free Poisson law (Marchenko–Pastur law) of rate $`r` and jump size $`c`; for
$`c = 1` the polynomial $`\sum_{\pi \in \operatorname{NC}(n)} r^{|\pi|}` is the Narayana polynomial
of $`n`. The case $`n = 0` forces $`\varphi 1 = 1`.

The free cumulants characterize free Poisson elements, which makes their algebra transparent:
rescaling by $`d` multiplies the jump size by $`d`, the zero element is free Poisson exactly when
$`r \cdot c = 0`, and since free cumulants are additive on free elements, a sum of free elements
that are free Poisson with a common jump size $`c` is free Poisson of jump size $`c`, with the sum
of the rates. This is the algebraic form of the identity
$`\pi_{r, c} \boxplus \pi_{r', c} = \pi_{r + r', c}` for the free additive convolution of free
Poisson laws. The square of a semicircular element of variance $`v` is free Poisson of rate $`1` and
jump size $`v`, since both have the moments {forward_lean}`v ^ n * catalan n`.

No positivity or traciality of $`\varphi` is assumed. The free Poisson limit theorem, which realizes
these moments as limits of sums of many free elements with small Bernoulli moments, is in
{module -checked}`TauCeti.Probability.FreeProbability.PoissonLimit`.

## Main definitions

* {forward}`TauCeti.IsFreePoisson` $`\varphi\ a\ r\ c` — $`a` is free Poisson of rate $`r` and
  jump size $`c` for $`\varphi`.

## Main results

* {forward}`TauCeti.IsFreePoisson.freeCumulant_const` — the free cumulant of $`(a, \ldots, a)` along
  a nonempty set $`s` of positions is $`r \cdot c^{\#s}`.
* {forward}`TauCeti.isFreePoisson_iff_freeCumulant_const` — for a normalised $`\varphi`, this
  characterizes free Poisson elements.
* {forward}`TauCeti.IsFreePoisson.smul` and {forward}`TauCeti.isFreePoisson_zero_iff` — rescaling,
  and the degenerate laws.
* {forward}`TauCeti.IsFreelyIndependentElements.isFreePoisson_add` and
  {forward}`TauCeti.IsFreelyIndependentElements.isFreePoisson_sum` — sums of free free Poisson
  elements with a common jump size are free Poisson, with the sum of the rates.
* {forward}`TauCeti.IsSemicircular.isFreePoisson_sq` — the square of a semicircular element of
  variance $`v` is free Poisson of rate $`1` and jump size $`v`.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lecture 12 for free
  Poisson elements and their free cumulants.
-/

public section

open Finset

namespace TauCeti

variable {R A ι : Type*} [CommRing R] [Semiring A] [Algebra R A] {φ : A →ₗ[R] R} {a : A}
  {r c : R}

/-- An element {lean}`a` is _free Poisson of rate {lean}`r` and jump size {lean}`c`_ for the
functional {lean}`φ` if it has the moments of the free Poisson law of rate {lean}`r` and jump size
{lean}`c`: $`\varphi(a^n) = c^n \sum_{\pi \in \operatorname{NC}(n)} r^{|\pi|}`, where $`|\pi|` is
the number of parts of $`\pi`. -/
structure IsFreePoisson (φ : A →ₗ[R] R) (a : A) (r c : R) : Prop where
  /-- The {lean}`n`-th moment is $`c^n \sum_{\pi \in \operatorname{NC}(n)} r^{|\pi|}`. -/
  apply_pow (n : ℕ) :
    φ (a ^ n) = c ^ n * ∑ π : NoncrossingPartition (univ : Finset (Fin n)), r ^ #π.val.parts

/-- An element is free Poisson of rate {lean}`r` and jump size {lean}`c` exactly when it has the
moments $`\varphi(a^n) = c^n \sum_{\pi \in \operatorname{NC}(n)} r^{|\pi|}`. -/
theorem isFreePoisson_iff_apply_pow :
    IsFreePoisson φ a r c ↔ ∀ n : ℕ,
      φ (a ^ n) = c ^ n * ∑ π : NoncrossingPartition (univ : Finset (Fin n)), r ^ #π.val.parts :=
  ⟨fun h => h.apply_pow, fun h => ⟨h⟩⟩

namespace IsFreePoisson

/-- A functional with a free Poisson element is normalised. -/
theorem apply_one (h : IsFreePoisson φ a r c) : φ 1 = 1 := by
  have h0 := h.apply_pow 0
  rwa [pow_zero, pow_zero, NoncrossingPartition.sum_comp_card_parts_of_card_eq_zero (by simp)
    fun k => r ^ k, pow_zero, one_mul] at h0

/-- _The free cumulants of a free Poisson element_: the free cumulant of the constant word
$`(a, \ldots, a)` along a nonempty set {lean}`s` of positions is {lean}`r * c ^ #s`. -/
theorem freeCumulant_const (h : IsFreePoisson φ a r c) {α : Type*} [LinearOrder α]
    {s : Finset α} (hs : s.Nonempty) :
    freeCumulant φ (fun _ => a) s = r * c ^ #s :=
  freeCumulant_const_eq_of_forall_apply_pow φ (fun n => r * c ^ n) hs
    fun t _ _ => by rw [h.apply_pow, NoncrossingPartition.sum_prod_mul_pow_card]

/-- A free Poisson element of rate {lean}`r` and jump size {lean}`c` has mean $`r \cdot c`. -/
theorem apply_self (h : IsFreePoisson φ a r c) : φ a = r * c := by
  simpa using h.freeCumulant_const (singleton_nonempty 0)

/-- A free Poisson element of rate {lean}`r` and jump size {lean}`c` has second moment
$`r \cdot c^2 + (r \cdot c)^2`, so its variance $`\kappa_2(a, a)` is $`r \cdot c^2`. -/
theorem apply_pow_two (h : IsFreePoisson φ a r c) : φ (a ^ 2) = r * c ^ 2 + (r * c) ^ 2 := by
  have := h.freeCumulant_const (insert_nonempty 0 {1})
  rw [freeCumulant_pair φ _ zero_lt_one, h.apply_self, card_pair zero_ne_one] at this
  rw [sq a, ← this]
  ring

/-- Rescaling a free Poisson element of rate {lean}`r` and jump size {lean}`c` by {lean}`d` gives a
free Poisson element of rate {lean}`r` and jump size $`d \cdot c`. -/
theorem smul (h : IsFreePoisson φ a r c) (d : R) : IsFreePoisson φ (d • a) r (d * c) where
  apply_pow n := by rw [smul_pow, map_smul, h.apply_pow, smul_eq_mul, mul_pow, mul_assoc]

end IsFreePoisson

/-- _Free Poisson elements are characterized by their free cumulants_: for a normalised {lean}`φ`,
an element {lean}`a` is free Poisson of rate {lean}`r` and jump size {lean}`c` exactly when its free
cumulants are $`\kappa_n(a, \ldots, a) = r \cdot c^n` for every $`n \ge 1`. -/
theorem isFreePoisson_iff_freeCumulant_const (hφ : φ 1 = 1) :
    IsFreePoisson φ a r c ↔
      ∀ n : ℕ, n ≠ 0 → freeCumulant φ (fun _ : Fin n => a) univ = r * c ^ n := by
  refine ⟨fun h n hn => ?_, fun h => ⟨fun n => ?_⟩⟩
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    simpa using h.freeCumulant_const (univ_nonempty (α := Fin n))
  -- By the moment–cumulant formula, each part `B` contributes the cumulant `r * c ^ #B`.
  have hm := apply_pow_eq_sum_prod_coeff_freeCumulantSeries a hφ (univ : Finset (Fin n))
  have hc := NoncrossingPartition.sum_prod_mul_pow_card (univ : Finset (Fin n)) r c
  rw [card_univ, Fintype.card_fin] at hm hc
  rw [hm, ← hc]
  exact sum_congr rfl fun π _ => prod_congr rfl fun B hB => by
    rw [coeff_freeCumulantSeries, h _ (π.val.nonempty_of_mem_parts hB).card_pos.ne']

/-- For a normalised {lean}`φ`, the zero element is free Poisson of rate {lean}`r` and jump size
{lean}`c` exactly when $`r \cdot c = 0`: its moments are those of the Dirac mass at $`0`, which is
the free Poisson law whenever the rate or the jump size vanishes. -/
theorem isFreePoisson_zero_iff (hφ : φ 1 = 1) : IsFreePoisson φ (0 : A) r c ↔ r * c = 0 := by
  refine ⟨fun h => by simpa using h.apply_self.symm, fun hrc => ?_⟩
  refine (isFreePoisson_iff_freeCumulant_const hφ).2 fun n hn => ?_
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rw [pow_succ, ← mul_assoc, mul_right_comm, hrc, zero_mul, ← freeCumulantMultilinear_apply]
  exact (freeCumulantMultilinear φ).map_zero

namespace IsFreelyIndependentElements

variable {x : ι → A}

/-- _The sum of free free Poisson elements is free Poisson_: if the elements $`x(k)` are freely
independent for a normalised {lean}`φ`, and $`x(k)` is free Poisson of rate $`r(k)` and jump size
{lean}`c` for $`k \in T`, then {lean}`∑ k ∈ T, x k` is free Poisson of rate {lean}`∑ k ∈ T, r k` and
jump size {lean}`c`. -/
theorem isFreePoisson_sum (h : IsFreelyIndependentElements φ x) (hφ : φ 1 = 1) (T : Finset ι)
    {r : ι → R} (hx : ∀ k ∈ T, IsFreePoisson φ (x k) (r k) c) :
    IsFreePoisson φ (∑ k ∈ T, x k) (∑ k ∈ T, r k) c := by
  refine (isFreePoisson_iff_freeCumulant_const hφ).2 fun n hn => ?_
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [h.freeCumulant_sum hφ T univ_nonempty, sum_congr rfl fun k hk =>
    (isFreePoisson_iff_freeCumulant_const hφ).1 (hx k hk) n hn, sum_mul]

/-- _The sum of two free free Poisson elements is free Poisson_: if {lean}`x i` and {lean}`x j`, for
$`i \ne j`, belong to a freely independent family and are free Poisson of rates {lean}`r` and
{lean}`r'` with a common jump size {lean}`c`, then {lean}`x i + x j` is free Poisson of rate
$`r + r'` and jump size {lean}`c`. -/
theorem isFreePoisson_add (h : IsFreelyIndependentElements φ x) {i j : ι} (hij : i ≠ j)
    {r' : R} (hi : IsFreePoisson φ (x i) r c) (hj : IsFreePoisson φ (x j) r' c) :
    IsFreePoisson φ (x i + x j) (r + r') c := by
  classical
  simpa [sum_pair hij, hij.symm] using h.isFreePoisson_sum hi.apply_one {i, j}
    (r := fun k => if k = i then r else r') (by simpa [hij.symm] using ⟨hi, hj⟩)

end IsFreelyIndependentElements

/-- _The square of a semicircular element is free Poisson_: if {lean}`a` is semicircular of variance
{lean}`v`, then $`a^2` is free Poisson of rate $`1` and jump size {lean}`v`. Both have the moments
{forward_lean}`v ^ n * catalan n`. -/
theorem IsSemicircular.isFreePoisson_sq {v : R} (h : IsSemicircular φ a v) :
    IsFreePoisson φ (a ^ 2) 1 v where
  apply_pow n := by
    simp [← pow_mul, h.apply_pow_two_mul, NoncrossingPartition.card_fin_eq_catalan]

end TauCeti
