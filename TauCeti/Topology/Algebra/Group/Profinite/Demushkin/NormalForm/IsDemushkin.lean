/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Criterion
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal-form presentations define Demushkin groups

Let {forward_lean (ns := TauCeti)}`F = freeProP p (Fin n)` be the free pro-$`p` group on $`n`
generators $`x_1, \ldots, x_n`. The three families of one-relator pro-$`p` groups presented by
Labute's normal-form words,

* $`\langle x_1, \ldots, x_n \mid x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)\rangle` for
  $`p \mid q` and $`n \ge 2` even;
* $`\langle x_1, \ldots, x_n \mid x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)\rangle` for
  $`p = 2`, $`f \ge 1` and $`n` odd;
* $`\langle x_1, \ldots, x_n \mid x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)\rangle`
  for $`p = 2`, $`a` even, $`f \ge 1` and $`n \ge 2` even,

together with the odd form at level $`f = \infty`,
$`\langle x_1, \ldots, x_n \mid x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)\rangle` for $`p = 2` and $`n`
odd, are Demushkin groups of rank $`n`. Labute's classification lists the dyadic normal forms only
for $`f \ge 2` and $`4 \mid a`; the groups presented by the words with $`f = 1` or
$`a \equiv 2 \pmod 4` are Demushkin groups all the same (they are isomorphic to groups of the list),
and the theorems here need only the hypotheses that put the relator in the Frattini subgroup. This
is the realization step of the existence theorem of the classification of Demushkin groups: each
normal-form presentation is an actual Demushkin group of the expected rank; which closed subgroup of
$`\mathbb{Z}_p^x` its canonical character has as image is a separate statement about the
orientations of the normal forms. The proof is Labute's criterion,
{name}`TauCeti.isDemushkin_of_nondegenerate_degreeOneForm`: a one-relator pro-$`p` group
$`\langle X \mid r\rangle` with $`r \in \Phi(F)` and $`X` nonempty is Demushkin as soon as the
degree-one form of the class of $`r` in $`gr_1(F)` is nondegenerate, and the degree-one forms of the
three normal-form words are nondegenerate by direct computation
({name}`TauCeti.freeProP.nondegenerate_degreeOneForm_demushkinWordNeTwo`,
{name}`TauCeti.freeProP.nondegenerate_degreeOneForm_demushkinWordTwoOdd`,
{name}`TauCeti.freeProP.nondegenerate_degreeOneForm_demushkinWordTwoOddTop`,
{name}`TauCeti.freeProP.nondegenerate_degreeOneForm_demushkinWordTwoEven`). The rank is $`n` because
the normal-form presentations are minimal.

## Main results

* {forward}`TauCeti.isDemushkin_presentedProP_demushkinWordNeTwo`,
  {forward}`TauCeti.isDemushkin_presentedProP_demushkinWordTwoOdd`,
  {forward}`TauCeti.isDemushkin_presentedProP_demushkinWordTwoOddTop`,
  {forward}`TauCeti.isDemushkin_presentedProP_demushkinWordTwoEven`,
  {forward}`TauCeti.isDemushkin_presentedProP_demushkinWordTwoRankTwo`: *the normal-form presented
  groups are Demushkin groups*, the third one being the odd form at level $`f = \infty` and the last
  one the rank-two even form $`x_1^{2+a} (x_1, x_2)`.
* {forward}`TauCeti.demushkinRank_presentedProP_demushkinWordNeTwo`,
  {forward}`TauCeti.demushkinRank_presentedProP_demushkinWordTwoOdd`,
  {forward}`TauCeti.demushkinRank_presentedProP_demushkinWordTwoOddTop`,
  {forward}`TauCeti.demushkinRank_presentedProP_demushkinWordTwoEven`,
  {forward}`TauCeti.demushkinRank_presentedProP_demushkinWordTwoRankTwo`: the rank of any of these
  Demushkin groups is the number $`n` of generators.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §3,
  Proposition 3 and Theorem 3.
* J.-P. Serre, _Galois Cohomology_, Chapter I, §4.5.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter III, §9.
-/

public section

namespace TauCeti

open freeProP

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- *The normal form $`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)` defines a Demushkin group.*
For $`p \mid q` and $`n \ge 2` even, the pro-{lean}`p` group presented on {lean}`n` generators by
this word is a Demushkin group. This covers $`q = 0`, where the relator is
$`(x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)`, and at $`p = 2` also $`q \equiv 2 \pmod 4`, where the
degree-one form is not alternating. -/
theorem isDemushkin_presentedProP_demushkinWordNeTwo (hn : Even n) (hn0 : n ≠ 0) {q : ℕ}
    (hq : p ∣ q) :
    IsDemushkin p (presentedProP p (Fin n) {demushkinWordNeTwo q n (freeProPGen p n)}) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  isDemushkin_of_nondegenerate_degreeOneForm
    (demushkinWordNeTwo_mem_proPFrattini Fact.out hq n _) (ContinuousMulEquiv.refl _)
    (nondegenerate_degreeOneForm_demushkinWordNeTwo hn hq)

/-- *The normal form $`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)` on {lean}`n` generators has
rank {lean}`n`*, for $`p \mid q`, whenever it is a Demushkin group. -/
@[simp]
theorem demushkinRank_presentedProP_demushkinWordNeTwo {q : ℕ} (hq : p ∣ q)
    (hG : IsDemushkin p (presentedProP p (Fin n) {demushkinWordNeTwo q n (freeProPGen p n)})) :
    demushkinRank hG = n := by
  rw [demushkinRank_def]
  exact topologicalGeneratorRankNat_presentedProP_demushkinWordNeTwo hq n

/-- *The dyadic odd-rank normal form defines a Demushkin group.* For $`f \ge 1` and {lean}`n` odd,
the pro-$`2` group presented on {lean}`n` generators by
$`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` is a Demushkin group. At $`n = 1` the word is
$`x_1^2` and the group is $`\mathbb{Z}/2`. -/
theorem isDemushkin_presentedProP_demushkinWordTwoOdd (hn : Odd n) {f : ℕ} (hf : 0 < f) :
    IsDemushkin 2 (presentedProP 2 (Fin n) {demushkinWordTwoOdd f n (freeProPGen 2 n)}) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩
  isDemushkin_of_nondegenerate_degreeOneForm (demushkinWordTwoOdd_mem_proPFrattini hf n _)
    (ContinuousMulEquiv.refl _) (nondegenerate_degreeOneForm_demushkinWordTwoOdd hn hf)

/-- *The dyadic odd-rank normal form on {lean}`n` generators has rank {lean}`n`*, for $`f \ge 1`,
whenever it is a Demushkin group. -/
@[simp]
theorem demushkinRank_presentedProP_demushkinWordTwoOdd {f : ℕ} (hf : 0 < f)
    (hG : IsDemushkin 2 (presentedProP 2 (Fin n) {demushkinWordTwoOdd f n (freeProPGen 2 n)})) :
    demushkinRank hG = n := by
  rw [demushkinRank_def]
  exact topologicalGeneratorRankNat_presentedProP_demushkinWordTwoOdd hf n

/-- *The dyadic odd-rank normal form at level $`f = \infty` defines a Demushkin group.* For
{lean}`n` odd, the pro-$`2` group presented on {lean}`n` generators by
$`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)` is a Demushkin group. At $`n = 1` the word is $`x_1^2` and
the group is $`\mathbb{Z}/2`. -/
theorem isDemushkin_presentedProP_demushkinWordTwoOddTop (hn : Odd n) :
    IsDemushkin 2 (presentedProP 2 (Fin n) {demushkinWordTwoOddTop n (freeProPGen 2 n)}) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩
  isDemushkin_of_nondegenerate_degreeOneForm (demushkinWordTwoOddTop_mem_proPFrattini n _)
    (ContinuousMulEquiv.refl _) (nondegenerate_degreeOneForm_demushkinWordTwoOddTop hn)

/-- *The dyadic odd-rank normal form at level $`f = \infty` on {lean}`n` generators has rank
{lean}`n`*, whenever it is a Demushkin group. -/
@[simp]
theorem demushkinRank_presentedProP_demushkinWordTwoOddTop
    (hG : IsDemushkin 2 (presentedProP 2 (Fin n) {demushkinWordTwoOddTop n (freeProPGen 2 n)})) :
    demushkinRank hG = n := by
  rw [demushkinRank_def]
  exact topologicalGeneratorRankNat_presentedProP_demushkinWordTwoOddTop n

/-- *The dyadic even-rank normal form defines a Demushkin group.* For {lean}`a` even, $`f \ge 1` and
$`n \ge 2` even, the pro-$`2` group presented on {lean}`n` generators by
$`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)` is a Demushkin group. -/
theorem isDemushkin_presentedProP_demushkinWordTwoEven (hn : Even n) (hn0 : n ≠ 0) {a f : ℕ}
    (ha : 2 ∣ a) (hf : 0 < f) :
    IsDemushkin 2 (presentedProP 2 (Fin n) {demushkinWordTwoEven a f n (freeProPGen 2 n)}) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  isDemushkin_of_nondegenerate_degreeOneForm (demushkinWordTwoEven_mem_proPFrattini ha hf n _)
    (ContinuousMulEquiv.refl _) (nondegenerate_degreeOneForm_demushkinWordTwoEven hn ha hf)

/-- *The dyadic even-rank normal form on {lean}`n` generators has rank {lean}`n`*, for {lean}`a`
even and $`f \ge 1`, whenever it is a Demushkin group. -/
@[simp]
theorem demushkinRank_presentedProP_demushkinWordTwoEven {a f : ℕ} (ha : 2 ∣ a) (hf : 0 < f)
    (hG : IsDemushkin 2
      (presentedProP 2 (Fin n) {demushkinWordTwoEven a f n (freeProPGen 2 n)})) :
    demushkinRank hG = n := by
  rw [demushkinRank_def]
  exact topologicalGeneratorRankNat_presentedProP_demushkinWordTwoEven ha hf n

/-- *The rank-two dyadic normal form defines a Demushkin group.* For {lean}`a` even, the pro-$`2`
group presented on two generators by $`x_1^{2+a} (x_1, x_2)` is a Demushkin group: it is the even
form on two generators, where the factor $`x_3^{2^f}` is absent. -/
theorem isDemushkin_presentedProP_demushkinWordTwoRankTwo {a : ℕ} (ha : 2 ∣ a) :
    IsDemushkin 2 (presentedProP 2 (Fin 2) {demushkinWordTwoRankTwo a (freeProPGen 2 2)}) := by
  rw [← demushkinWordTwoEven_two a 1 _ (freeProPGen_eq_one_of_le 2 le_rfl)]
  exact isDemushkin_presentedProP_demushkinWordTwoEven even_two two_ne_zero ha one_pos

/-- *The rank-two dyadic normal form has rank $`2`*, for {lean}`a` even, whenever it is a Demushkin
group. -/
@[simp]
theorem demushkinRank_presentedProP_demushkinWordTwoRankTwo {a : ℕ} (ha : 2 ∣ a)
    (hG : IsDemushkin 2 (presentedProP 2 (Fin 2) {demushkinWordTwoRankTwo a (freeProPGen 2 2)})) :
    demushkinRank hG = 2 := by
  rw [demushkinRank_def]
  exact topologicalGeneratorRankNat_presentedProP_demushkinWordTwoRankTwo ha

end TauCeti
