/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Character
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Two.Odd.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The orientation image pins the odd dyadic normal form

Labute's normal form for a Demushkin group $`G` at $`p = 2` of odd rank $`n` says that $`G` is
presented on $`n` generators by $`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)`, the level $`f = \infty`,
or by $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` for some finite level $`f \ge 2`
({module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Two.Odd.Exact`). The level
is not a free parameter: the canonical character of the presented group at level $`f` has image
$`\{\pm 1\} \times U^{(f)}`, at level $`f = \infty` it has image $`\{\pm 1\}`, and these closed
subgroups of $`\mathbb{Z}_2^x` are pairwise distinct ({name}`TauCeti.unitsPlusMinus_inj`,
{name}`TauCeti.unitsPlusMinus_ne_zpowers_neg_one`). Since the image of the canonical character is an
isomorphism invariant, the image of $`G` determines the level of its normal form. This file draws
the two consequences.

First, the *image pins the normal form*: a Demushkin group of odd rank $`n` whose canonical
character has image $`\{\pm 1\} \times U^{(f)}` is presented by the level-$`f` word, and one whose
canonical character has image $`\{\pm 1\}` is presented by the level-$`\infty` word; in relator
form, an automorphism of the free pro-$`2` group carries any relator presenting such a group to that
word. At rank one the image is $`\{\pm 1\}` whatever the level, the word $`x_1^2 x_2^{2^f}` reading
$`x_1^2` when the second generator is out of range, so a finite-level image excludes rank one.

Second, the *necessity half of the existence theorem for odd rank* (Labute, Theorem 1 with Remark 2;
Serre, Theorem 3.2): the image of the canonical character of a Demushkin group of odd rank is
$`\{\pm 1\}`, or the rank is at least $`3` and the image is $`\{\pm 1\} \times U^{(f)}` for some
$`f \ge 2`. With the realization half of
{module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Existence`, the existence
theorem for odd rank becomes an equivalence: a subgroup $`A \le \mathbb{Z}_2^x` is the image of the
canonical character of a Demushkin group of odd rank $`n` exactly when $`A = \{\pm 1\}`, or
$`n \ge 3` and $`A = \{\pm 1\} \times U^{(f)}` for some $`f \ge 2`. The uniqueness and marked forms
of the odd-rank classification are drawn from the pinned normal form in
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Uniqueness` and
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Marked`.

## Main results

* {forward}`TauCeti.freeProP.range_demushkinCharacter_eq_zpowers_neg_one_or_unitsPlusMinus_of_odd`
  and its intrinsic form
  {forward (full := TauCeti.IsDemushkin.range_demushkinCharacter_eq_zpowers_neg_one_or_unitsPlusMinus_of_odd_demushkinRank)}`IsDemushkin.range_demushkinCharacter_eq_zpowers_neg_one_or_unitsPlusMinus_of_odd_demushkinRank`:
  *the necessity half of the existence theorem for odd rank*, the image of the canonical character
  of a Demushkin group of odd rank is $`\{\pm 1\}`, or the rank is at least $`3` and the image is
  $`\{\pm 1\} \times U^{(f)}` for some $`f \ge 2`.
* {forward}`TauCeti.freeProP.exists_continuousMulEquiv_apply_eq_demushkinWordTwoOdd_of_range_eq`,
  {forward}`TauCeti.freeProP.exists_continuousMulEquiv_apply_eq_demushkinWordTwoOddTop_of_range_eq`:
  *the image pins the normal form, relator form*: an automorphism of the free pro-$`2` group on an
  odd number of generators carries a relator presenting a Demushkin group with image
  $`\{\pm 1\} \times U^{(f)}`, respectively $`\{\pm 1\}`, to the odd word at level $`f`,
  respectively at level $`\infty`.
* {forward}`TauCeti.IsDemushkin.nonempty_continuousMulEquiv_presentedProP_demushkinWordTwoOdd_of_range_eq`
  and
  {forward (full := TauCeti.IsDemushkin.nonempty_continuousMulEquiv_presentedProP_demushkinWordTwoOddTop_of_range_eq)}`IsDemushkin.nonempty_continuousMulEquiv_presentedProP_demushkinWordTwoOddTop_of_range_eq`:
  *the image pins the normal form, intrinsic form*.
* {forward}`TauCeti.exists_isDemushkin_range_demushkinCharacter_eq_iff_of_odd`: *the existence
  theorem of the classification for odd rank, as an equivalence*.

## References

* J. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §3,
  Theorems 1, 3 and 4 and their corollaries, and Remark 2.
* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 252
  (1962/63), Theorem 3.2.
* J.-P. Serre, _Galois Cohomology_, Chapter I, §4.5.
-/

public section

namespace TauCeti

open Subgroup

universe u

section Intrinsic

namespace IsDemushkin

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (hG : IsDemushkin 2 G)
include hG

/-- *The image $`\{\pm 1\}` pins the odd normal form at level $`f = \infty`.* A Demushkin group at
$`p = 2` of odd rank $`n` whose canonical character has image $`\{\pm 1\}` is topologically
isomorphic to $`\langle x_1, \ldots, x_n \mid x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)\rangle`; at
rank one this is $`\mathbb{Z}/2 = \langle x_1 \mid x_1^2\rangle`. -/
theorem nonempty_continuousMulEquiv_presentedProP_demushkinWordTwoOddTop_of_range_eq
    (hn : Odd (demushkinRank hG))
    (hrange : (demushkinCharacter hG).toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ)) :
    Nonempty (G ≃ₜ* presentedProP 2 (Fin (demushkinRank hG))
      {demushkinWordTwoOddTop (demushkinRank hG) (freeProPGen 2 (demushkinRank hG))}) := by
  rcases hG.exists_continuousMulEquiv_presentedProP_demushkinWordTwoOdd_of_odd_demushkinRank hn with
    h | ⟨f, hf, ⟨e⟩⟩
  · exact h
  rcases le_or_gt (demushkinRank hG) 1 with hn₁ | hn₁
  · -- At rank one the level-`f` word is `x₁²`, the level-`∞` word.
    rw [demushkinWordTwoOdd_eq_demushkinWordTwoOddTop f _
      (by rw [freeProPGen_eq_one_of_le 2 hn₁, one_pow])] at e
    exact ⟨e⟩
  · have hn₂ : 2 < demushkinRank hG := by
      obtain ⟨k, hk⟩ := hn
      omega
    exact absurd (hrange.symm.trans
      (range_demushkinCharacter_eq_unitsPlusMinus_of_equiv_demushkinWordTwoOdd hG hf hn hn₂ e)).symm
      (unitsPlusMinus_ne_zpowers_neg_one f)

/-- *The necessity half of the existence theorem for odd rank* (Labute, Theorem 1 and Remark 2;
Serre, Theorem 3.2). The image of the canonical character of a Demushkin group of odd rank is
$`\{\pm 1\}`, or the rank is at least $`3` and the image is $`\{\pm 1\} \times U^{(f)}` for some
$`f \ge 2`. -/
theorem range_demushkinCharacter_eq_zpowers_neg_one_or_unitsPlusMinus_of_odd_demushkinRank
    (hn : Odd (demushkinRank hG)) :
    (demushkinCharacter hG).toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ) ∨
      3 ≤ demushkinRank hG ∧
        ∃ f, 2 ≤ f ∧ (demushkinCharacter hG).toMonoidHom.range = unitsPlusMinus f := by
  rcases hG.exists_continuousMulEquiv_presentedProP_demushkinWordTwoOdd_of_odd_demushkinRank hn with
    h | ⟨f, hf, ⟨e⟩⟩
  · obtain ⟨e⟩ := h
    exact Or.inl
      (range_demushkinCharacter_eq_zpowers_neg_one_of_equiv_demushkinWordTwoOddTop hG hn e)
  rcases le_or_gt (demushkinRank hG) 1 with hn₁ | hn₁
  · -- At rank one the level-`f` word is `x₁²`, the level-`∞` word.
    rw [demushkinWordTwoOdd_eq_demushkinWordTwoOddTop f _
      (by rw [freeProPGen_eq_one_of_le 2 hn₁, one_pow])] at e
    exact Or.inl
      (range_demushkinCharacter_eq_zpowers_neg_one_of_equiv_demushkinWordTwoOddTop hG hn e)
  · have hn₂ : 2 < demushkinRank hG := by
      obtain ⟨k, hk⟩ := hn
      omega
    exact Or.inr ⟨hn₂, f, hf,
      range_demushkinCharacter_eq_unitsPlusMinus_of_equiv_demushkinWordTwoOdd hG hf hn hn₂ e⟩

/-- *The image $`\{\pm 1\} \times U^{(f)}` pins the odd normal form at level {lean}`f`.* A Demushkin
group at $`p = 2` of odd rank $`n` whose canonical character has image $`\{\pm 1\} \times U^{(f)}`,
with $`f \ge 2`, is topologically isomorphic to
$`\langle x_1, \ldots, x_n \mid x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)\rangle`. -/
theorem nonempty_continuousMulEquiv_presentedProP_demushkinWordTwoOdd_of_range_eq
    (hn : Odd (demushkinRank hG)) {f : ℕ} (hf : 2 ≤ f)
    (hrange : (demushkinCharacter hG).toMonoidHom.range = unitsPlusMinus f) :
    Nonempty (G ≃ₜ* presentedProP 2 (Fin (demushkinRank hG))
      {demushkinWordTwoOdd f (demushkinRank hG) (freeProPGen 2 (demushkinRank hG))}) := by
  have hn₃ := (hG.range_demushkinCharacter_eq_zpowers_neg_one_or_unitsPlusMinus_of_odd_demushkinRank
    hn).resolve_left (fun h => unitsPlusMinus_ne_zpowers_neg_one f (hrange.symm.trans h)) |>.1
  rcases hG.exists_continuousMulEquiv_presentedProP_demushkinWordTwoOdd_of_odd_demushkinRank hn with
    h | ⟨f', hf', ⟨e⟩⟩
  · obtain ⟨e⟩ := h
    exact absurd (hrange.symm.trans
      (range_demushkinCharacter_eq_zpowers_neg_one_of_equiv_demushkinWordTwoOddTop hG hn e))
      (unitsPlusMinus_ne_zpowers_neg_one f)
  · obtain rfl := (unitsPlusMinus_inj hf hf').1 <| hrange.symm.trans <|
      range_demushkinCharacter_eq_unitsPlusMinus_of_equiv_demushkinWordTwoOdd hG hf' hn (by omega) e
    exact ⟨e⟩

end IsDemushkin

end Intrinsic

section Relator

variable {n : ℕ}

namespace freeProP

/-- *The necessity half of the existence theorem for odd rank, relator form* (Labute, Theorem 1 and
Remark 2). Let {lean}`r` be a relator of the free pro-$`2` group on an odd number {lean}`n` of
generators presenting a Demushkin group, so that $`r \in \Phi(F)`. Then the image of the canonical
character of $`\langle X \mid r\rangle` is $`\{\pm 1\}`, or $`n \ge 3` and the image is
$`\{\pm 1\} \times U^{(f)}` for some $`f \ge 2`. At rank one the image is $`\{\pm 1\}`, the odd word
at every level reading $`x_1^2` there. -/
theorem range_demushkinCharacter_eq_zpowers_neg_one_or_unitsPlusMinus_of_odd (hn : Odd n)
    {r : freeProP 2 (Fin n)} (hG : IsDemushkin 2 (presentedProP 2 (Fin n) {r})) :
    (demushkinCharacter hG).toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ) ∨
      3 ≤ n ∧ ∃ f, 2 ≤ f ∧ (demushkinCharacter hG).toMonoidHom.range = unitsPlusMinus f := by
  have hrank : demushkinRank hG = n := by
    rw [demushkinRank_presentedProP
      (Set.singleton_subset_iff.2 hG.mem_proPFrattini_of_presentedProP_singleton) hG, Nat.card_fin]
  rcases hG.range_demushkinCharacter_eq_zpowers_neg_one_or_unitsPlusMinus_of_odd_demushkinRank
    (by rwa [hrank]) with h | ⟨hn₃, hf⟩
  · exact Or.inl h
  · exact Or.inr ⟨by omega, hf⟩

/-- *The image $`\{\pm 1\} \times U^{(f)}` pins the odd normal form at level {lean}`f`, relator
form.* Let {lean}`r` be a relator of the free pro-$`2` group on an odd number {lean}`n` of
generators presenting a Demushkin group (so that $`r \in \Phi(F)`) whose canonical character has
image $`\{\pm 1\} \times U^{(f)}`, with $`f \ge 2`. Then a continuous automorphism of $`F` carries
{lean}`r` to $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)`. -/
theorem exists_continuousMulEquiv_apply_eq_demushkinWordTwoOdd_of_range_eq (hn : Odd n)
    {r : freeProP 2 (Fin n)} (hG : IsDemushkin 2 (presentedProP 2 (Fin n) {r})) {f : ℕ} (hf : 2 ≤ f)
    (hrange : (demushkinCharacter hG).toMonoidHom.range = unitsPlusMinus f) :
    ∃ e : freeProP 2 (Fin n) ≃ₜ* freeProP 2 (Fin n),
      e r = demushkinWordTwoOdd f n (freeProPGen 2 n) := by
  have hn₃ := ((range_demushkinCharacter_eq_zpowers_neg_one_or_unitsPlusMinus_of_odd hn
    hG).resolve_left fun h => unitsPlusMinus_ne_zpowers_neg_one f (hrange.symm.trans h)).1
  obtain ⟨e, he | ⟨f', hf', he⟩⟩ :=
    exists_continuousMulEquiv_apply_eq_demushkinWordTwoOdd_of_odd hn
      hG.mem_proPFrattini_of_presentedProP_singleton hG
  · exact absurd (hrange.symm.trans
      (range_demushkinCharacter_eq_zpowers_neg_one_of_equiv_demushkinWordTwoOddTop hG hn
        (presentedProP.congrSingleton e he))) (unitsPlusMinus_ne_zpowers_neg_one f)
  · obtain rfl := (unitsPlusMinus_inj hf hf').1 <| hrange.symm.trans <|
      range_demushkinCharacter_eq_unitsPlusMinus_of_equiv_demushkinWordTwoOdd hG hf' hn (by omega)
        (presentedProP.congrSingleton e he)
    exact ⟨e, he⟩

/-- *The image $`\{\pm 1\}` pins the odd normal form at level $`f = \infty`, relator form.* Let
{lean}`r` be a relator of the free pro-$`2` group on an odd number {lean}`n` of generators
presenting a Demushkin group (so that $`r \in \Phi(F)`) whose canonical character has image
$`\{\pm 1\}`. Then a continuous automorphism of $`F` carries {lean}`r` to
$`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)`. At rank one this is the relator $`x_1^2` of
$`\mathbb{Z}/2`. -/
theorem exists_continuousMulEquiv_apply_eq_demushkinWordTwoOddTop_of_range_eq (hn : Odd n)
    {r : freeProP 2 (Fin n)} (hG : IsDemushkin 2 (presentedProP 2 (Fin n) {r}))
    (hrange : (demushkinCharacter hG).toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ)) :
    ∃ e : freeProP 2 (Fin n) ≃ₜ* freeProP 2 (Fin n),
      e r = demushkinWordTwoOddTop n (freeProPGen 2 n) := by
  obtain ⟨e, he | ⟨f, hf, he⟩⟩ :=
    exists_continuousMulEquiv_apply_eq_demushkinWordTwoOdd_of_odd hn
      hG.mem_proPFrattini_of_presentedProP_singleton hG
  · exact ⟨e, he⟩
  rcases le_or_gt n 1 with hn₁ | hn₁
  · -- At rank one the level-`f` word is `x₁²`, the level-`∞` word.
    exact ⟨e, he.trans (demushkinWordTwoOdd_eq_demushkinWordTwoOddTop f n
      (by rw [freeProPGen_eq_one_of_le 2 hn₁, one_pow]))⟩
  · have hn₂ : 2 < n := by
      obtain ⟨k, hk⟩ := hn
      omega
    exact absurd (hrange.symm.trans
      (range_demushkinCharacter_eq_unitsPlusMinus_of_equiv_demushkinWordTwoOdd hG hf hn hn₂
        (presentedProP.congrSingleton e he))).symm (unitsPlusMinus_ne_zpowers_neg_one f)

end freeProP

end Relator

/-- *The existence theorem of the classification for odd rank, as an equivalence* (Labute, Theorem 1
and Remark 2; Serre, Theorem 3.2). Let {lean}`n` be odd and let $`A \le \mathbb{Z}_2^x` be a
subgroup. Then $`(n, A)` is the pair of invariants of a Demushkin group, presented on {lean}`n`
generators by one relator, exactly when $`A = \{\pm 1\}`, or $`n \ge 3` and
$`A = \{\pm 1\} \times U^{(f)}` for some $`f \ge 2`. At $`n = 1` the only admissible image is
$`\{\pm 1\}`, the image of the canonical character of $`\mathbb{Z}/2`. Every such {lean}`A` is
closed and pro-$`2`, so no hypothesis on {lean}`A` is needed. -/
theorem exists_isDemushkin_range_demushkinCharacter_eq_iff_of_odd {n : ℕ} (hn : Odd n)
    {A : Subgroup ℤ_[2]ˣ} :
    (∃ r : freeProP 2 (Fin n), ∃ hG : IsDemushkin 2 (presentedProP 2 (Fin n) {r}),
        demushkinRank hG = n ∧ (demushkinCharacter hG).toMonoidHom.range = A) ↔
      A = zpowers (-1 : ℤ_[2]ˣ) ∨ 3 ≤ n ∧ ∃ f, 2 ≤ f ∧ A = unitsPlusMinus f := by
  constructor
  · rintro ⟨r, hG, hrank, rfl⟩
    rcases hG.range_demushkinCharacter_eq_zpowers_neg_one_or_unitsPlusMinus_of_odd_demushkinRank
      (by rwa [hrank]) with h | ⟨hn₃, hf⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, hf⟩
  · rintro (rfl | ⟨hn₃, f, -, rfl⟩)
    · obtain ⟨r, hG, hrank, -, hrange⟩ := exists_isDemushkin_range_eq_zpowers_neg_one_of_odd hn
      exact ⟨r, hG, hrank, hrange _ (hasPrescriptionProperty_demushkinCharacter hG)⟩
    · obtain ⟨r, hG, hrank, -, hrange⟩ :=
        exists_isDemushkin_range_eq_unitsPlusMinus_of_odd hn hn₃
      exact ⟨r, hG, hrank, hrange _ (hasPrescriptionProperty_demushkinCharacter hG)⟩

end TauCeti
