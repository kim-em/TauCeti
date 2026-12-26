/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.Group.LabuteComm
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.MinimalPresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The relator words of the Demushkin normal forms

Labute's classification of Demushkin groups puts every finite-rank Demushkin group in one of three
normal forms, each a pro-$`p` group presented on $`n` generators $`x_1, \ldots, x_n` by a single
relator word. This file presents these forms by the words

* $`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)`, for $`q \ne 2` and $`n` even;
* $`x_1^2 x_2^{2^f} (x_2, x_3)(x_4, x_5) \cdots (x_{n-1}, x_n)`, for $`q = 2` and $`n` odd;
* $`x_1^{2+\alpha} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)`, for $`q = 2` and $`n`
  even,

where $`(x, y) = x^{-1}y^{-1}xy` is Labute's commutator. In the two $`q = 2` forms Labute also
allows $`f = \infty`, meaning that the factor $`x_2^{2^f}`, resp. $`x_3^{2^f}`, is absent. The first
word above takes a natural number $`q`, and the two $`q = 2` words take a natural-number level $`f`;
two $`f = \infty` forms have words of their own, with no level: the odd form
$`x_1^2 (x_2, x_3)(x_4, x_5) \cdots (x_{n-1}, x_n)` is
{forward (full := TauCeti.demushkinWordTwoOddTop)}`demushkinWordTwoOddTop`, and the even form of
rank two, $`x_1^{2+\alpha} (x_1, x_2)`, where $`x_3 = 1` makes the even word read the same for every
$`f`, is {forward (full := TauCeti.demushkinWordTwoRankTwo)}`demushkinWordTwoRankTwo`. The even
$`f = \infty` form of rank at least four is not presented here. This file defines the five words on
an arbitrary tuple $`x : \mathbb{N} \to H` of group elements, so that the same word can be read in a
free pro-$`p` group and in any group that receives it. Read on the $`\mathbb{N}`-indexed generators
{name}`TauCeti.freeProPGen` and {name}`TauCeti.presentedProPGen`, which are $`1` out of range, the
words carry no index-bound side conditions.

Under the conditions $`p \mid q` for the first word, $`0 < f` for the second, $`2 \mid a` together
with $`0 < f` for the third, $`2 \mid a` for the rank-two word, and no condition for the odd word at
$`f = \infty`, each word is a product of $`p`-th powers and commutators, so it lies in the pro-$`p`
Frattini subgroup of every topological group, in particular of the free pro-$`p` group. Hence, under
the same conditions, the presentation of a normal form on $`n` generators is minimal: the presented
group has topological generator rank exactly $`n`.

## Main definitions

* {forward}`TauCeti.demushkinWordNeTwo`, {forward}`TauCeti.demushkinWordTwoOdd`,
  {forward}`TauCeti.demushkinWordTwoEven`: the three normal-form relator words, on an arbitrary
  tuple; {forward}`TauCeti.demushkinWordTwoOddTop`: the odd word at level $`f = \infty`,
  $`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)`; {forward}`TauCeti.demushkinWordTwoRankTwo`: the even
  word of rank two, $`x_1^{2+\alpha} (x_1, x_2)`, with no level;
  {forward}`TauCeti.demushkinWordTwoOdd_eq_demushkinWordTwoOddTop` reads the odd word as the odd
  word at $`f = \infty` when $`x_2^{2^f} = 1`, {forward}`TauCeti.demushkinWordTwoEven_two` reads the
  even word at rank two as the rank-two word,
  {forward}`TauCeti.demushkinWordTwoRankTwo_eq_demushkinWordNeTwo` reads the rank-two word as the
  $`q \ne 2` word at $`q = 2 + \alpha`, and {forward}`TauCeti.demushkinWordTwoOdd_one` and
  {forward}`TauCeti.demushkinWordTwoOddTop_one` read the two odd words at rank one as $`x_1^2`.

## Main results

* {forward}`TauCeti.demushkinWordNeTwo_presentedProPGen_eq_one` and its four companions: the
  generators of the normal-form presentation satisfy its defining relation.
* {forward}`TauCeti.demushkinWordNeTwo_mem_proPFrattini`,
  {forward}`TauCeti.demushkinWordTwoOdd_mem_proPFrattini`,
  {forward}`TauCeti.demushkinWordTwoEven_mem_proPFrattini`,
  {forward}`TauCeti.demushkinWordTwoRankTwo_mem_proPFrattini`,
  {forward}`TauCeti.demushkinWordTwoOddTop_mem_proPFrattini`: each word lies in the pro-$`p`
  Frattini subgroup, for $`p \mid q`, resp. $`0 < f`, resp. $`2 \mid a` and $`0 < f`, resp.
  $`2 \mid a`, resp. always.
* {forward}`TauCeti.topologicalGeneratorRankNat_presentedProP_demushkinWordNeTwo` and its four
  companions: under the same conditions, the normal-form presentation on $`n` generators, resp. on
  two generators, is minimal.
* {forward}`TauCeti.map_demushkinWordNeTwo_eq_one` and its four companions: a character into a
  commutative group kills the word as soon as its values on the generators carrying a power have
  trivial power: $`\chi(x_1)^q = 1`, resp. $`\chi(x_1)^2 = 1` and $`\chi(x_2)^{2^f} = 1`, resp.
  $`\chi(x_1)^{2+a} = 1` and $`\chi(x_3)^{2^f} = 1`, resp. $`\chi(x_1)^{2+a} = 1`, resp.
  $`\chi(x_1)^2 = 1`.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132,
  Theorems 1–4.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Theorem 3.9.19.
-/

public section

namespace TauCeti

open scoped commutatorElement

/-! ### Labute's commutator -/

section LabuteComm

variable {H : Type*} [Group H]

/-- Labute's commutator lies in the pro-{lean}`p` Frattini subgroup of a topological group. -/
theorem labuteComm_mem_proPFrattini [TopologicalSpace H] {p : ℕ} (hp : p.Prime) (x y : H) :
    labuteComm x y ∈ proPFrattini p H :=
  commutator_le_proPFrattini hp (labuteComm_mem_commutator x y)

end LabuteComm

/-! ### The three normal-form words -/

section Words

variable {H : Type*} [Group H]

/-- The $`q \ne 2` normal-form word $`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)`, on an
arbitrary tuple $`x : \mathbb{N} \to H`, with {lean}`x 0` playing the role of $`x_1`. The
classification uses it for {lean}`n` even; the word has $`n / 2` commutator factors. -/
def demushkinWordNeTwo (q n : ℕ) (x : ℕ → H) : H :=
  x 0 ^ q * ((List.range (n / 2)).map fun i ↦ labuteComm (x (2 * i)) (x (2 * i + 1))).prod

/-- The defining equation of {name}`TauCeti.demushkinWordNeTwo`. -/
theorem demushkinWordNeTwo_def (q n : ℕ) (x : ℕ → H) :
    demushkinWordNeTwo q n x =
      x 0 ^ q * ((List.range (n / 2)).map fun i ↦ labuteComm (x (2 * i)) (x (2 * i + 1))).prod :=
  (rfl)

/-- At rank zero the $`q \ne 2` word is $`x_1^q`: the commutator product is empty. -/
@[simp]
theorem demushkinWordNeTwo_zero (q : ℕ) (x : ℕ → H) :
    demushkinWordNeTwo q 0 x = x 0 ^ q := by
  simp [demushkinWordNeTwo_def]

/-- At $`q = 0` and rank two the word is the single commutator $`(x_1, x_2)`, the surface relation
of $`\mathbb{Z}_p \times \mathbb{Z}_p`. -/
@[simp]
theorem demushkinWordNeTwo_zero_two (x : ℕ → H) :
    demushkinWordNeTwo 0 2 x = labuteComm (x 0) (x 1) := by
  simp [demushkinWordNeTwo_def]

/-- For $`n \ge 2` the $`q \ne 2` word splits off its first commutator factor: it is
$`x_1^q (x_1, x_2)` times the $`q = 0` word $`(x_3, x_4) \cdots (x_{n-1}, x_n)` on $`n - 2` letters,
read on the tuple shifted by two. This is the shape of Labute's intermediate form for the dyadic
relators of even rank, whose tail relator is a word in $`x_3, \ldots, x_n`. -/
theorem demushkinWordNeTwo_eq_pow_mul_labuteComm_mul (q : ℕ) {n : ℕ} (hn : 2 ≤ n) (x : ℕ → H) :
    demushkinWordNeTwo q n x =
      x 0 ^ q * labuteComm (x 0) (x 1) * demushkinWordNeTwo 0 (n - 2) (fun i ↦ x (i + 2)) := by
  obtain ⟨k, hk⟩ : ∃ k, n / 2 = k + 1 := ⟨n / 2 - 1, by omega⟩
  have hk' : (n - 2) / 2 = k := by omega
  have h0 : labuteComm (x (2 * 0)) (x (2 * 0 + 1)) = labuteComm (x 0) (x 1) := by norm_num
  have hmap : (List.range k).map ((fun i ↦ labuteComm (x (2 * i)) (x (2 * i + 1))) ∘ Nat.succ) =
      (List.range k).map fun i ↦ labuteComm (x (2 * i + 2)) (x (2 * i + 3)) :=
    List.map_congr_left fun i _ ↦ by
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring_nf
  rw [demushkinWordNeTwo_def, demushkinWordNeTwo_def, hk, hk', pow_zero, one_mul,
    List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, h0, hmap, mul_assoc]

/-- The $`q = 2`, {lean}`n` odd normal-form word
$`x_1^2 x_2^{2^f} (x_2, x_3)(x_4, x_5) \cdots (x_{n-1}, x_n)`, on an arbitrary tuple
$`x : \mathbb{N} \to H`, with {lean}`x 0` playing the role of $`x_1`. The parameter {lean}`f` is
finite; the word has $`n / 2` commutator factors. -/
def demushkinWordTwoOdd (f n : ℕ) (x : ℕ → H) : H :=
  x 0 ^ 2 * x 1 ^ 2 ^ f *
    ((List.range (n / 2)).map fun i ↦ labuteComm (x (2 * i + 1)) (x (2 * i + 2))).prod

/-- The defining equation of {name}`TauCeti.demushkinWordTwoOdd`. -/
theorem demushkinWordTwoOdd_def (f n : ℕ) (x : ℕ → H) :
    demushkinWordTwoOdd f n x =
      x 0 ^ 2 * x 1 ^ 2 ^ f *
        ((List.range (n / 2)).map fun i ↦ labuteComm (x (2 * i + 1)) (x (2 * i + 2))).prod :=
  (rfl)

/-- At rank one the odd word is $`x_1^2`, whatever the level {lean}`f`: the factor $`x_2^{2^f}` is
$`1` because the second generator is out of range, and the commutator product is empty. -/
@[simp]
theorem demushkinWordTwoOdd_one (f : ℕ) (x : ℕ → H) (hx : x 1 = 1) :
    demushkinWordTwoOdd f 1 x = x 0 ^ 2 := by
  simp [demushkinWordTwoOdd_def, hx]

/-- The $`q = 2`, {lean}`n` odd normal-form word at Labute's level $`f = \infty`,
$`x_1^2 (x_2, x_3)(x_4, x_5) \cdots (x_{n-1}, x_n)`, on an arbitrary tuple $`x : \mathbb{N} \to H`,
with {lean}`x 0` playing the role of $`x_1`: the odd word with the factor $`x_2^{2^f}` absent. It
carries no level, and the word has $`n / 2` commutator factors. On a tuple with $`x_2^{2^f} = 1` it
agrees with {name}`TauCeti.demushkinWordTwoOdd` applied to $`f`, {lean}`n` and {lean}`x`
({forward}`TauCeti.demushkinWordTwoOdd_eq_demushkinWordTwoOddTop`). -/
def demushkinWordTwoOddTop (n : ℕ) (x : ℕ → H) : H :=
  x 0 ^ 2 * ((List.range (n / 2)).map fun i ↦ labuteComm (x (2 * i + 1)) (x (2 * i + 2))).prod

/-- The defining equation of {name}`TauCeti.demushkinWordTwoOddTop`. -/
theorem demushkinWordTwoOddTop_def (n : ℕ) (x : ℕ → H) :
    demushkinWordTwoOddTop n x =
      x 0 ^ 2 *
        ((List.range (n / 2)).map fun i ↦ labuteComm (x (2 * i + 1)) (x (2 * i + 2))).prod :=
  (rfl)

/-- The odd word at a finite level {lean}`f` is the odd word at level $`f = \infty` on every tuple
whose second entry has trivial $`2^f`-th power, in particular when the second generator is out of
range. -/
theorem demushkinWordTwoOdd_eq_demushkinWordTwoOddTop (f n : ℕ) {x : ℕ → H}
    (hx : x 1 ^ 2 ^ f = 1) : demushkinWordTwoOdd f n x = demushkinWordTwoOddTop n x := by
  rw [demushkinWordTwoOdd_def, demushkinWordTwoOddTop_def, hx, mul_one]

/-- At rank one the odd word at level $`f = \infty` is $`x_1^2`: the commutator product is empty. -/
@[simp]
theorem demushkinWordTwoOddTop_one (x : ℕ → H) : demushkinWordTwoOddTop 1 x = x 0 ^ 2 := by
  simp [demushkinWordTwoOddTop_def]

/-- At rank zero the odd word at level $`f = \infty` is $`x_1^2`: the commutator product is empty.
-/
@[simp]
theorem demushkinWordTwoOddTop_zero (x : ℕ → H) : demushkinWordTwoOddTop 0 x = x 0 ^ 2 := by
  simp [demushkinWordTwoOddTop_def]

/-- The odd word $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{2m}, x_{2m+1})` on $`2m + 1` letters is
$`x_1^2` times the $`q \ne 2` word $`x_2^{2^f} (x_2, x_3) \cdots (x_{2m}, x_{2m+1})` on the $`2m`
letters $`x_2, \ldots, x_{2m+1}`, read on the tuple shifted by one. -/
theorem demushkinWordTwoOdd_eq_sq_mul_demushkinWordNeTwo (f m : ℕ) (x : ℕ → H) :
    demushkinWordTwoOdd f (2 * m + 1) x =
      x 0 ^ 2 * demushkinWordNeTwo (2 ^ f) (2 * m) fun i ↦ x (i + 1) := by
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : 2 * m / 2 = m := by omega
  rw [demushkinWordTwoOdd_def, demushkinWordNeTwo_def, h1, h2, mul_assoc]

/-- The odd word at level $`f = \infty`, $`x_1^2 (x_2, x_3) \cdots (x_{2m}, x_{2m+1})` on $`2m + 1`
letters, is $`x_1^2` times the $`q \ne 2` word at $`q = 0`, $`(x_2, x_3) \cdots (x_{2m}, x_{2m+1})`,
on the $`2m` letters $`x_2, \ldots, x_{2m+1}`, read on the tuple shifted by one. -/
theorem demushkinWordTwoOddTop_eq_sq_mul_demushkinWordNeTwo (m : ℕ) (x : ℕ → H) :
    demushkinWordTwoOddTop (2 * m + 1) x =
      x 0 ^ 2 * demushkinWordNeTwo 0 (2 * m) fun i ↦ x (i + 1) := by
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : 2 * m / 2 = m := by omega
  rw [demushkinWordTwoOddTop_def, demushkinWordNeTwo_def, h1, h2, pow_zero, one_mul]

/-- The $`q = 2`, {lean}`n` even normal-form word
$`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)`, on an arbitrary tuple
$`x : \mathbb{N} \to H`, with {lean}`x 0` playing the role of $`x_1`. The exponent $`2 + a` is a
natural number standing for Labute's $`2 + \alpha`, $`\alpha \in 4\mathbb{Z}_2`: on an arbitrary
group only natural powers make sense, and no normal form is lost, because the presented pro-$`2`
group is determined up to isomorphism by {lean}`n` and the image of its orientation (Labute, Theorem
2), which depends on $`\alpha` only through $`v_2(\alpha)`: it is $`\{\pm 1\} \times U^{(f)}` for
$`v_2(\alpha) \ge f` and $`U^{[v_2(\alpha)]}` otherwise (corollary to Labute's Theorem 4), so
$`a = 0` and $`a = 2^g` with $`2 \le g < f` already realize every class. The word has $`n / 2 - 1`
commutator factors after $`(x_1, x_2)`. -/
def demushkinWordTwoEven (a f n : ℕ) (x : ℕ → H) : H :=
  x 0 ^ (2 + a) * labuteComm (x 0) (x 1) * x 2 ^ 2 ^ f *
    ((List.range (n / 2 - 1)).map fun i ↦ labuteComm (x (2 * i + 2)) (x (2 * i + 3))).prod

/-- The defining equation of {name}`TauCeti.demushkinWordTwoEven`. -/
theorem demushkinWordTwoEven_def (a f n : ℕ) (x : ℕ → H) :
    demushkinWordTwoEven a f n x =
      x 0 ^ (2 + a) * labuteComm (x 0) (x 1) * x 2 ^ 2 ^ f *
        ((List.range (n / 2 - 1)).map fun i ↦
          labuteComm (x (2 * i + 2)) (x (2 * i + 3))).prod :=
  (rfl)

/-- The $`q = 2` normal-form word of rank two, $`x_1^{2+a} (x_1, x_2)`, on an arbitrary tuple
$`x : \mathbb{N} \to H`, with {lean}`x 0` playing the role of $`x_1`. It is the $`n = 2` member of
the even family with the factor $`x_3^{2^f}` absent, Labute's level $`f = \infty`, so it carries no
level: on a tuple with {lean}`x 2 = 1` it agrees with {name}`TauCeti.demushkinWordTwoEven` applied
to {lean}`a`, $`f`, $`2` and {lean}`x` for every $`f` ({forward}`TauCeti.demushkinWordTwoEven_two`).
-/
def demushkinWordTwoRankTwo (a : ℕ) (x : ℕ → H) : H :=
  x 0 ^ (2 + a) * labuteComm (x 0) (x 1)

/-- The defining equation of {name}`TauCeti.demushkinWordTwoRankTwo`. -/
theorem demushkinWordTwoRankTwo_def (a : ℕ) (x : ℕ → H) :
    demushkinWordTwoRankTwo a x = x 0 ^ (2 + a) * labuteComm (x 0) (x 1) :=
  (rfl)

/-- At rank $`2` the even word is the rank-two word: the factor $`x_3^{2^f}` is $`1` because the
third generator is out of range, and the commutator product beyond $`(x_1, x_2)` is empty. -/
@[simp]
theorem demushkinWordTwoEven_two (a f : ℕ) (x : ℕ → H) (hx : x 2 = 1) :
    demushkinWordTwoEven a f 2 x = demushkinWordTwoRankTwo a x := by
  simp [demushkinWordTwoEven_def, demushkinWordTwoRankTwo_def, hx]

/-- The rank-two word $`x_1^{2+a} (x_1, x_2)` is the $`q \ne 2` word at $`q = 2 + a` on two
generators, where that word has the single commutator factor $`(x_1, x_2)`: Labute's level
$`f = \infty` of the even family at rank two is the $`q \ne 2` form with $`q = 2 + \alpha`. -/
theorem demushkinWordTwoRankTwo_eq_demushkinWordNeTwo (a : ℕ) (x : ℕ → H) :
    demushkinWordTwoRankTwo a x = demushkinWordNeTwo (2 + a) 2 x := by
  simp [demushkinWordTwoRankTwo_def, demushkinWordNeTwo_def]

/-- The $`q \ne 2` word lies in a normal subgroup {lean}`N` as soon as its power factor $`x_1^q` and
the left entries $`x_1, x_3, \ldots, x_{2m-1}` of its $`m = n / 2` commutator factors do: a
commutator with left entry in {lean}`N` lies in {lean}`N`. -/
theorem demushkinWordNeTwo_mem {N : Subgroup H} [N.Normal] (q n : ℕ) {x : ℕ → H}
    (h₀ : x 0 ^ q ∈ N) (hx : ∀ i < n / 2, x (2 * i) ∈ N) : demushkinWordNeTwo q n x ∈ N :=
  mul_mem h₀ <| Subgroup.list_prod_mem _ <| by
    simpa only [List.forall_mem_map, List.mem_range] using
      fun i hi ↦ labuteComm_mem_of_mem_left (hx i hi) _

/-- The $`q = 2`, {lean}`n` odd word lies in a normal subgroup {lean}`N` as soon as its power
factors $`x_1^2`, $`x_2^{2^f}` and the left entries $`x_2, x_4, \ldots, x_{2m}` of its $`m = n / 2`
commutator factors do: a commutator with left entry in {lean}`N` lies in {lean}`N`. -/
theorem demushkinWordTwoOdd_mem {N : Subgroup H} [N.Normal] (f n : ℕ) {x : ℕ → H}
    (h₀ : x 0 ^ 2 ∈ N) (h₁ : x 1 ^ 2 ^ f ∈ N) (hx : ∀ i < n / 2, x (2 * i + 1) ∈ N) :
    demushkinWordTwoOdd f n x ∈ N :=
  mul_mem (mul_mem h₀ h₁) <| Subgroup.list_prod_mem _ <| by
    simpa only [List.forall_mem_map, List.mem_range] using
      fun i hi ↦ labuteComm_mem_of_mem_left (hx i hi) _

/-- The $`q = 2`, {lean}`n` odd word at level $`f = \infty` lies in a normal subgroup {lean}`N` as
soon as its power factor $`x_1^2` and the left entries $`x_2, x_4, \ldots, x_{2m}` of its
$`m = n / 2` commutator factors do: a commutator with left entry in {lean}`N` lies in {lean}`N`. -/
theorem demushkinWordTwoOddTop_mem {N : Subgroup H} [N.Normal] (n : ℕ) {x : ℕ → H}
    (h₀ : x 0 ^ 2 ∈ N) (hx : ∀ i < n / 2, x (2 * i + 1) ∈ N) : demushkinWordTwoOddTop n x ∈ N :=
  mul_mem h₀ <| Subgroup.list_prod_mem _ <| by
    simpa only [List.forall_mem_map, List.mem_range] using
      fun i hi ↦ labuteComm_mem_of_mem_left (hx i hi) _

/-- The $`q = 2`, {lean}`n` even word lies in a normal subgroup {lean}`N` as soon as $`x_1`, the
left entry of its first commutator $`(x_1, x_2)`, its power factor $`x_3^{2^f}` and the left entries
$`x_3, x_5, \ldots, x_{2m-1}` of its $`m - 1 = n / 2 - 1` further commutator factors do: a
commutator with left entry in {lean}`N` lies in {lean}`N`. For $`n \le 3` there is no further
commutator, and the last hypothesis is vacuous. -/
theorem demushkinWordTwoEven_mem {N : Subgroup H} [N.Normal] (a f n : ℕ) {x : ℕ → H}
    (h₀ : x 0 ∈ N) (h₂ : x 2 ^ 2 ^ f ∈ N) (hx : ∀ i < n / 2 - 1, x (2 * i + 2) ∈ N) :
    demushkinWordTwoEven a f n x ∈ N :=
  mul_mem (mul_mem (mul_mem (pow_mem h₀ _) (labuteComm_mem_of_mem_left h₀ _)) h₂) <|
    Subgroup.list_prod_mem _ <| by
      simpa only [List.forall_mem_map, List.mem_range] using
        fun i hi ↦ labuteComm_mem_of_mem_left (hx i hi) _

/-- The rank-two $`q = 2` word lies in a normal subgroup {lean}`N` as soon as $`x_1`, the left entry
of its commutator $`(x_1, x_2)`, does. -/
theorem demushkinWordTwoRankTwo_mem {N : Subgroup H} [N.Normal] (a : ℕ) {x : ℕ → H}
    (h₀ : x 0 ∈ N) : demushkinWordTwoRankTwo a x ∈ N :=
  mul_mem (pow_mem h₀ _) (labuteComm_mem_of_mem_left h₀ _)

variable {K F : Type*} [Group K] [FunLike F H K] [MonoidHomClass F H K] (φ : F)

/-- A homomorphism reads the $`q \ne 2` word on the image tuple. -/
@[simp]
theorem map_demushkinWordNeTwo (q n : ℕ) (x : ℕ → H) :
    φ (demushkinWordNeTwo q n x) = demushkinWordNeTwo q n (φ ∘ x) := by
  simp only [demushkinWordNeTwo_def, map_mul, map_pow, map_list_prod, List.map_map,
    Function.comp_def, map_labuteComm]

/-- A homomorphism reads the $`q = 2`, {lean}`n` odd word on the image tuple. -/
@[simp]
theorem map_demushkinWordTwoOdd (f n : ℕ) (x : ℕ → H) :
    φ (demushkinWordTwoOdd f n x) = demushkinWordTwoOdd f n (φ ∘ x) := by
  simp only [demushkinWordTwoOdd_def, map_mul, map_pow, map_list_prod, List.map_map,
    Function.comp_def, map_labuteComm]

/-- A homomorphism reads the $`q = 2`, {lean}`n` odd word at level $`f = \infty` on the image tuple.
-/
@[simp]
theorem map_demushkinWordTwoOddTop (n : ℕ) (x : ℕ → H) :
    φ (demushkinWordTwoOddTop n x) = demushkinWordTwoOddTop n (φ ∘ x) := by
  simp only [demushkinWordTwoOddTop_def, map_mul, map_pow, map_list_prod, List.map_map,
    Function.comp_def, map_labuteComm]

/-- A homomorphism reads the $`q = 2`, {lean}`n` even word on the image tuple. -/
@[simp]
theorem map_demushkinWordTwoEven (a f n : ℕ) (x : ℕ → H) :
    φ (demushkinWordTwoEven a f n x) = demushkinWordTwoEven a f n (φ ∘ x) := by
  simp only [demushkinWordTwoEven_def, map_mul, map_pow, map_list_prod, List.map_map,
    Function.comp_def, map_labuteComm]

/-- A homomorphism reads the rank-two $`q = 2` word on the image tuple. -/
@[simp]
theorem map_demushkinWordTwoRankTwo (a : ℕ) (x : ℕ → H) :
    φ (demushkinWordTwoRankTwo a x) = demushkinWordTwoRankTwo a (φ ∘ x) := by
  simp only [demushkinWordTwoRankTwo_def, map_mul, map_pow, Function.comp_apply, map_labuteComm]

variable {A : Type*} [CommGroup A]

/-- In a commutative group the $`q \ne 2` word is $`x_1^q`. -/
@[simp]
theorem demushkinWordNeTwo_eq_of_commGroup (q n : ℕ) (x : ℕ → A) :
    demushkinWordNeTwo q n x = x 0 ^ q := by
  simp [demushkinWordNeTwo_def]

/-- In a commutative group the $`q = 2`, {lean}`n` odd word is $`x_1^2 x_2^{2^f}`. -/
@[simp]
theorem demushkinWordTwoOdd_eq_of_commGroup (f n : ℕ) (x : ℕ → A) :
    demushkinWordTwoOdd f n x = x 0 ^ 2 * x 1 ^ 2 ^ f := by
  simp [demushkinWordTwoOdd_def]

/-- In a commutative group the $`q = 2`, {lean}`n` odd word at level $`f = \infty` is $`x_1^2`. -/
@[simp]
theorem demushkinWordTwoOddTop_eq_of_commGroup (n : ℕ) (x : ℕ → A) :
    demushkinWordTwoOddTop n x = x 0 ^ 2 := by
  simp [demushkinWordTwoOddTop_def]

/-- In a commutative group the $`q = 2`, {lean}`n` even word is $`x_1^{2+a} x_3^{2^f}`. -/
@[simp]
theorem demushkinWordTwoEven_eq_of_commGroup (a f n : ℕ) (x : ℕ → A) :
    demushkinWordTwoEven a f n x = x 0 ^ (2 + a) * x 2 ^ 2 ^ f := by
  simp [demushkinWordTwoEven_def]

/-- In a commutative group the rank-two $`q = 2` word is $`x_1^{2+a}`. -/
@[simp]
theorem demushkinWordTwoRankTwo_eq_of_commGroup (a : ℕ) (x : ℕ → A) :
    demushkinWordTwoRankTwo a x = x 0 ^ (2 + a) := by
  simp [demushkinWordTwoRankTwo_def]

variable {G : Type*} [Group G] {F' : Type*} [FunLike F' G A] [MonoidHomClass F' G A] (χ : F')

/-- A character into a commutative group whose value on $`x_1` has trivial {lean}`q`-th power kills
the $`q \ne 2` word. -/
theorem map_demushkinWordNeTwo_eq_one (q n : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ q = 1) :
    χ (demushkinWordNeTwo q n x) = 1 := by
  rw [map_demushkinWordNeTwo, demushkinWordNeTwo_eq_of_commGroup, Function.comp_apply, h₀]

/-- A character into a commutative group whose value on $`x_1` squares to $`1` and whose value on
$`x_2` has trivial $`2^f`-th power kills the $`q = 2`, {lean}`n` odd word. -/
theorem map_demushkinWordTwoOdd_eq_one (f n : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ 2 = 1)
    (h₁ : χ (x 1) ^ 2 ^ f = 1) : χ (demushkinWordTwoOdd f n x) = 1 := by
  rw [map_demushkinWordTwoOdd, demushkinWordTwoOdd_eq_of_commGroup, Function.comp_apply,
    Function.comp_apply, h₀, h₁, one_mul]

/-- A character into a commutative group whose value on $`x_1` squares to $`1` kills the $`q = 2`,
{lean}`n` odd word at level $`f = \infty`. -/
theorem map_demushkinWordTwoOddTop_eq_one (n : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ 2 = 1) :
    χ (demushkinWordTwoOddTop n x) = 1 := by
  rw [map_demushkinWordTwoOddTop, demushkinWordTwoOddTop_eq_of_commGroup, Function.comp_apply, h₀]

/-- A character into a commutative group whose value on $`x_1` has trivial $`(2 + a)`-th power and
whose value on $`x_3` has trivial $`2^f`-th power kills the $`q = 2`, {lean}`n` even word. -/
theorem map_demushkinWordTwoEven_eq_one (a f n : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ (2 + a) = 1)
    (h₂ : χ (x 2) ^ 2 ^ f = 1) : χ (demushkinWordTwoEven a f n x) = 1 := by
  rw [map_demushkinWordTwoEven, demushkinWordTwoEven_eq_of_commGroup, Function.comp_apply,
    Function.comp_apply, h₀, h₂, one_mul]

/-- A character into a commutative group whose value on $`x_1` has trivial $`(2 + a)`-th power kills
the rank-two $`q = 2` word. -/
theorem map_demushkinWordTwoRankTwo_eq_one (a : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ (2 + a) = 1) :
    χ (demushkinWordTwoRankTwo a x) = 1 := by
  rw [map_demushkinWordTwoRankTwo, demushkinWordTwoRankTwo_eq_of_commGroup, Function.comp_apply,
    h₀]

/-- The $`q \ne 2` word lies in the kernel of a character into a commutative group whose value on
$`x_1` has trivial {lean}`q`-th power. -/
theorem demushkinWordNeTwo_mem_ker (q n : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ q = 1) :
    demushkinWordNeTwo q n x ∈ MonoidHom.ker (χ : G →* A) :=
  MonoidHom.mem_ker.mpr (map_demushkinWordNeTwo_eq_one χ q n h₀)

/-- The $`q = 2`, {lean}`n` odd word lies in the kernel of a character into a commutative group
whose value on $`x_1` squares to $`1` and whose value on $`x_2` has trivial $`2^f`-th power. -/
theorem demushkinWordTwoOdd_mem_ker (f n : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ 2 = 1)
    (h₁ : χ (x 1) ^ 2 ^ f = 1) : demushkinWordTwoOdd f n x ∈ MonoidHom.ker (χ : G →* A) :=
  MonoidHom.mem_ker.mpr (map_demushkinWordTwoOdd_eq_one χ f n h₀ h₁)

/-- The $`q = 2`, {lean}`n` odd word at level $`f = \infty` lies in the kernel of a character into a
commutative group whose value on $`x_1` squares to $`1`. -/
theorem demushkinWordTwoOddTop_mem_ker (n : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ 2 = 1) :
    demushkinWordTwoOddTop n x ∈ MonoidHom.ker (χ : G →* A) :=
  MonoidHom.mem_ker.mpr (map_demushkinWordTwoOddTop_eq_one χ n h₀)

/-- The $`q = 2`, {lean}`n` even word lies in the kernel of a character into a commutative group
whose value on $`x_1` has trivial $`(2 + a)`-th power and whose value on $`x_3` has trivial
$`2^f`-th power. -/
theorem demushkinWordTwoEven_mem_ker (a f n : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ (2 + a) = 1)
    (h₂ : χ (x 2) ^ 2 ^ f = 1) : demushkinWordTwoEven a f n x ∈ MonoidHom.ker (χ : G →* A) :=
  MonoidHom.mem_ker.mpr (map_demushkinWordTwoEven_eq_one χ a f n h₀ h₂)

/-- The rank-two $`q = 2` word lies in the kernel of a character into a commutative group whose
value on $`x_1` has trivial $`(2 + a)`-th power. -/
theorem demushkinWordTwoRankTwo_mem_ker (a : ℕ) {x : ℕ → G} (h₀ : χ (x 0) ^ (2 + a) = 1) :
    demushkinWordTwoRankTwo a x ∈ MonoidHom.ker (χ : G →* A) :=
  MonoidHom.mem_ker.mpr (map_demushkinWordTwoRankTwo_eq_one χ a h₀)

end Words

/-! ### The generators of a normal-form presentation satisfy the relation -/

section Relation

variable (p : ℕ)

/-- The $`\mathbb{N}`-indexed generators of the $`q \ne 2` normal-form presentation satisfy its
defining relation $`x_1^q (x_1, x_2) \cdots (x_{n-1}, x_n) = 1`. -/
@[simp]
theorem demushkinWordNeTwo_presentedProPGen_eq_one (q n : ℕ) :
    demushkinWordNeTwo q n (presentedProPGen p n {demushkinWordNeTwo q n (freeProPGen p n)}) =
      1 := by
  rw [← presentedProP.mk_comp_freeProPGen, ← map_demushkinWordNeTwo]
  exact presentedProP.mk_relator _ (Set.mem_singleton _)

/-- The $`\mathbb{N}`-indexed generators of the $`q = 2`, {lean}`n` odd normal-form presentation
satisfy its defining relation $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n) = 1`. -/
@[simp]
theorem demushkinWordTwoOdd_presentedProPGen_eq_one (f n : ℕ) :
    demushkinWordTwoOdd f n (presentedProPGen p n {demushkinWordTwoOdd f n (freeProPGen p n)}) =
      1 := by
  rw [← presentedProP.mk_comp_freeProPGen, ← map_demushkinWordTwoOdd]
  exact presentedProP.mk_relator _ (Set.mem_singleton _)

/-- The $`\mathbb{N}`-indexed generators of the $`q = 2`, {lean}`n` odd normal-form presentation at
level $`f = \infty` satisfy its defining relation $`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n) = 1`. -/
@[simp]
theorem demushkinWordTwoOddTop_presentedProPGen_eq_one (n : ℕ) :
    demushkinWordTwoOddTop n (presentedProPGen p n {demushkinWordTwoOddTop n (freeProPGen p n)}) =
      1 := by
  rw [← presentedProP.mk_comp_freeProPGen, ← map_demushkinWordTwoOddTop]
  exact presentedProP.mk_relator _ (Set.mem_singleton _)

/-- The $`\mathbb{N}`-indexed generators of the $`q = 2`, {lean}`n` even normal-form presentation
satisfy its defining relation
$`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n) = 1`. -/
@[simp]
theorem demushkinWordTwoEven_presentedProPGen_eq_one (a f n : ℕ) :
    demushkinWordTwoEven a f n
      (presentedProPGen p n {demushkinWordTwoEven a f n (freeProPGen p n)}) = 1 := by
  rw [← presentedProP.mk_comp_freeProPGen, ← map_demushkinWordTwoEven]
  exact presentedProP.mk_relator _ (Set.mem_singleton _)

/-- The $`\mathbb{N}`-indexed generators of the rank-two $`q = 2` normal-form presentation satisfy
its defining relation $`x_1^{2+a} (x_1, x_2) = 1`. -/
@[simp]
theorem demushkinWordTwoRankTwo_presentedProPGen_eq_one (a : ℕ) :
    demushkinWordTwoRankTwo a
      (presentedProPGen p 2 {demushkinWordTwoRankTwo a (freeProPGen p 2)}) = 1 := by
  rw [← presentedProP.mk_comp_freeProPGen, ← map_demushkinWordTwoRankTwo]
  exact presentedProP.mk_relator _ (Set.mem_singleton _)

end Relation

/-! ### The words lie in the Frattini subgroup -/

section Frattini

variable {H : Type*} [Group H] [TopologicalSpace H]

/-- For $`p \mid q`, the $`q \ne 2` word lies in the pro-{lean}`p` Frattini subgroup: $`x_1^q` is a
{lean}`p`-th power and the remaining factors are commutators. This covers $`q = 0`. -/
theorem demushkinWordNeTwo_mem_proPFrattini {p q : ℕ} (hp : p.Prime) (hq : p ∣ q) (n : ℕ)
    (x : ℕ → H) : demushkinWordNeTwo q n x ∈ proPFrattini p H := by
  refine mul_mem (pow_mem_proPFrattini_of_dvd hq _) (Subgroup.list_prod_mem _ ?_)
  simpa only [List.forall_mem_map] using fun i _ ↦ labuteComm_mem_proPFrattini hp _ _

/-- For $`f \ge 1`, the $`q = 2`, {lean}`n` odd word lies in the pro-$`2` Frattini subgroup:
$`x_1^2` and $`x_2^{2^f}` are squares and the remaining factors are commutators. -/
theorem demushkinWordTwoOdd_mem_proPFrattini {f : ℕ} (hf : 0 < f) (n : ℕ) (x : ℕ → H) :
    demushkinWordTwoOdd f n x ∈ proPFrattini 2 H := by
  refine mul_mem (mul_mem (pow_mem_proPFrattini _)
    (pow_mem_proPFrattini_of_dvd (dvd_pow_self 2 hf.ne') _)) (Subgroup.list_prod_mem _ ?_)
  simpa only [List.forall_mem_map] using fun i _ ↦ labuteComm_mem_proPFrattini Nat.prime_two _ _

/-- The $`q = 2`, {lean}`n` odd word at level $`f = \infty` lies in the pro-$`2` Frattini subgroup:
$`x_1^2` is a square and the remaining factors are commutators. -/
theorem demushkinWordTwoOddTop_mem_proPFrattini (n : ℕ) (x : ℕ → H) :
    demushkinWordTwoOddTop n x ∈ proPFrattini 2 H := by
  refine mul_mem (pow_mem_proPFrattini _) (Subgroup.list_prod_mem _ ?_)
  simpa only [List.forall_mem_map] using fun i _ ↦ labuteComm_mem_proPFrattini Nat.prime_two _ _

/-- For {lean}`a` even and $`f \ge 1`, the $`q = 2`, {lean}`n` even word lies in the pro-$`2`
Frattini subgroup: $`x_1^{2+a}` and $`x_3^{2^f}` are squares and the remaining factors are
commutators. -/
theorem demushkinWordTwoEven_mem_proPFrattini {a f : ℕ} (ha : 2 ∣ a) (hf : 0 < f) (n : ℕ)
    (x : ℕ → H) : demushkinWordTwoEven a f n x ∈ proPFrattini 2 H := by
  refine mul_mem (mul_mem (mul_mem (pow_mem_proPFrattini_of_dvd (dvd_add (dvd_refl 2) ha) _)
    (labuteComm_mem_proPFrattini Nat.prime_two _ _))
    (pow_mem_proPFrattini_of_dvd (dvd_pow_self 2 hf.ne') _)) (Subgroup.list_prod_mem _ ?_)
  simpa only [List.forall_mem_map] using fun i _ ↦ labuteComm_mem_proPFrattini Nat.prime_two _ _

/-- For {lean}`a` even, the rank-two $`q = 2` word lies in the pro-$`2` Frattini subgroup:
$`x_1^{2+a}` is a square and $`(x_1, x_2)` is a commutator. -/
theorem demushkinWordTwoRankTwo_mem_proPFrattini {a : ℕ} (ha : 2 ∣ a) (x : ℕ → H) :
    demushkinWordTwoRankTwo a x ∈ proPFrattini 2 H :=
  mul_mem (pow_mem_proPFrattini_of_dvd (dvd_add (dvd_refl 2) ha) _)
    (labuteComm_mem_proPFrattini Nat.prime_two _ _)

end Frattini

/-! ### The normal-form presentations are minimal -/

section Minimal

variable {p : ℕ} [Fact p.Prime]

/-- *The $`q \ne 2` normal-form presentation is minimal*: for $`p \mid q`, the pro-{lean}`p` group
presented on {lean}`n` generators by $`x_1^q (x_1, x_2) \cdots (x_{n-1}, x_n)` has topological
generator rank {lean}`n`. -/
theorem topologicalGeneratorRankNat_presentedProP_demushkinWordNeTwo {q : ℕ} (hq : p ∣ q)
    (n : ℕ) :
    topologicalGeneratorRankNat
      (presentedProP p (Fin n) {demushkinWordNeTwo q n (freeProPGen p n)})
      presentedProP.isTopologicallyFinitelyGenerated = n := by
  simpa using (presentedProP.topologicalGeneratorRankNat_eq_card_iff
    {demushkinWordNeTwo q n (freeProPGen p n)}).mpr
    (Set.singleton_subset_iff.mpr (demushkinWordNeTwo_mem_proPFrattini Fact.out hq n _))

/-- *The $`q = 2`, {lean}`n` odd normal-form presentation is minimal*: for $`f \ge 1`, the pro-$`2`
group presented on {lean}`n` generators by $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` has
topological generator rank {lean}`n`. -/
theorem topologicalGeneratorRankNat_presentedProP_demushkinWordTwoOdd {f : ℕ} (hf : 0 < f)
    (n : ℕ) :
    topologicalGeneratorRankNat
      (presentedProP 2 (Fin n) {demushkinWordTwoOdd f n (freeProPGen 2 n)})
      presentedProP.isTopologicallyFinitelyGenerated = n := by
  simpa using (presentedProP.topologicalGeneratorRankNat_eq_card_iff
    {demushkinWordTwoOdd f n (freeProPGen 2 n)}).mpr
    (Set.singleton_subset_iff.mpr (demushkinWordTwoOdd_mem_proPFrattini hf n _))

/-- *The $`q = 2`, {lean}`n` odd normal-form presentation at level $`f = \infty` is minimal*: the
pro-$`2` group presented on {lean}`n` generators by $`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)` has
topological generator rank {lean}`n`. -/
theorem topologicalGeneratorRankNat_presentedProP_demushkinWordTwoOddTop (n : ℕ) :
    topologicalGeneratorRankNat
      (presentedProP 2 (Fin n) {demushkinWordTwoOddTop n (freeProPGen 2 n)})
      presentedProP.isTopologicallyFinitelyGenerated = n := by
  simpa using (presentedProP.topologicalGeneratorRankNat_eq_card_iff
    {demushkinWordTwoOddTop n (freeProPGen 2 n)}).mpr
    (Set.singleton_subset_iff.mpr (demushkinWordTwoOddTop_mem_proPFrattini n _))

/-- *The $`q = 2`, {lean}`n` even normal-form presentation is minimal*: for {lean}`a` even and
$`f \ge 1`, the pro-$`2` group presented on {lean}`n` generators by
$`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)` has topological generator rank
{lean}`n`. -/
theorem topologicalGeneratorRankNat_presentedProP_demushkinWordTwoEven {a f : ℕ} (ha : 2 ∣ a)
    (hf : 0 < f) (n : ℕ) :
    topologicalGeneratorRankNat
      (presentedProP 2 (Fin n) {demushkinWordTwoEven a f n (freeProPGen 2 n)})
      presentedProP.isTopologicallyFinitelyGenerated = n := by
  simpa using (presentedProP.topologicalGeneratorRankNat_eq_card_iff
    {demushkinWordTwoEven a f n (freeProPGen 2 n)}).mpr
    (Set.singleton_subset_iff.mpr (demushkinWordTwoEven_mem_proPFrattini ha hf n _))

/-- *The rank-two $`q = 2` normal-form presentation is minimal*: for {lean}`a` even, the pro-$`2`
group presented on two generators by $`x_1^{2+a} (x_1, x_2)` has topological generator rank $`2`. -/
theorem topologicalGeneratorRankNat_presentedProP_demushkinWordTwoRankTwo {a : ℕ} (ha : 2 ∣ a) :
    topologicalGeneratorRankNat
      (presentedProP 2 (Fin 2) {demushkinWordTwoRankTwo a (freeProPGen 2 2)})
      presentedProP.isTopologicallyFinitelyGenerated = 2 := by
  simpa using (presentedProP.topologicalGeneratorRankNat_eq_card_iff
    {demushkinWordTwoRankTwo a (freeProPGen 2 2)}).mpr
    (Set.singleton_subset_iff.mpr (demushkinWordTwoRankTwo_mem_proPFrattini ha _))

end Minimal

end TauCeti
