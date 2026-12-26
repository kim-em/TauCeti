/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Character.Image
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Two.Even.Exact
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Two.Even.PadicExponent.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# Labute's normal form for the dyadic Demushkin groups of even rank with image $`\{\pm 1\}`

Let $`G` be a Demushkin group at $`p = 2` of even rank $`n` whose canonical character has image
$`\{\pm 1\}`. This is the endpoint $`f = \infty` of the even-rank dyadic family of Labute's
classification: $`G` is presented on $`n` generators by the single relator

  $`x_1^2 (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)`,

the normal-form word {name}`TauCeti.demushkinWordNeTwo` applied to $`2` and $`n`; in particular two
such groups of the same rank are topologically isomorphic. This file proves it.

Since $`-1` is a value of the canonical character and $`-1 \notin 1 + 4\mathbb{Z}_2`, the
$`q`-invariant of $`G` is $`2`
({name}`TauCeti.demushkinQ_eq_two_of_neg_one_mem_range_demushkinCharacter`), so Labute's Theorem 3
for $`q = 2` and even rank,
{name (full := TauCeti.IsDemushkin.exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul_demushkinWordNeTwo)}`IsDemushkin.exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul_demushkinWordNeTwo`,
carries a relator $`r` of $`G` to
$`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)` with $`\alpha \in 4\mathbb{Z}_2`
and $`q \in \{0\} \cup \{2^f : f \ge 2\}`. The character table of that word
({name}`TauCeti.IsDemushkin.eq_zero_and_eq_zero_of_range_demushkinCharacter_eq_zpowers_neg_one`)
shows that the image $`\{\pm 1\}` forces $`\alpha = 0`, and $`q = 0` as soon as the factor $`x_3^q`
is present, which leaves exactly the endpoint word.

## Main results

* {forward (full := TauCeti.freeProP.exists_continuousMulEquiv_apply_eq_demushkinWordNeTwo_of_range_eq_zpowers_neg_one)}`freeProP.exists_continuousMulEquiv_apply_eq_demushkinWordNeTwo_of_range_eq_zpowers_neg_one`:
  a relator of the free pro-$`2` group on an even number of generators presenting a Demushkin group
  with image $`\{\pm 1\}` is carried to $`x_1^2 (x_1, x_2) \cdots (x_{n-1}, x_n)` by a continuous
  automorphism of $`F`.
* {forward}`TauCeti.freeProP.exists_continuousMulEquiv_apply_eq_of_range_eq_zpowers_neg_one`:
  *Labute's Theorem 2 at the endpoint*, two such relators are carried to each other by a continuous
  automorphism of $`F`.
* {forward (full := TauCeti.IsDemushkin.nonempty_continuousMulEquiv_presentedProP_demushkinWordNeTwo_of_range_eq_zpowers_neg_one)}`nonempty_continuousMulEquiv_presentedProP_demushkinWordNeTwo_of_range_eq_zpowers_neg_one`,
  in the namespace {name}`TauCeti.IsDemushkin`: the intrinsic form, such a Demushkin group is
  topologically isomorphic to
  $`\langle x_1, \ldots, x_n \mid x_1^2 (x_1, x_2) \cdots (x_{n-1}, x_n)\rangle` on $`n` equal to
  {name}`TauCeti.demushkinRank` of $`hG` generators.
* {forward (full := TauCeti.IsDemushkin.nonempty_continuousMulEquiv_of_even_demushkinRank_of_range_eq_zpowers_neg_one)}`IsDemushkin.nonempty_continuousMulEquiv_of_even_demushkinRank_of_range_eq_zpowers_neg_one`:
  *uniqueness*, two Demushkin groups at $`p = 2` of the same even rank whose canonical characters
  have image $`\{\pm 1\}` are topologically isomorphic.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §3,
  Theorems 2, 3 and 4 and the corollary to Theorem 4.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (3.9.19).
-/

public section

namespace TauCeti

open Subgroup

universe u v

variable {n : ℕ}

/-- At $`\alpha = 0`, the even dyadic word on the generators of the free pro-$`2` group on
$`n \ge 2` generators is the endpoint word $`x_1^2 (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)` as
soon as $`q = 0` whenever the factor $`x_3^q` is present; at $`n = 2` that factor is $`1`. -/
private theorem demushkinWordTwoEvenPadic_zero_freeProPGen (hn : 2 ≤ n) {q : ℕ}
    (hq : 2 < n → q = 0) :
    demushkinWordTwoEvenPadic (isProP_freeProP 2 (Fin n)) 0 q n (freeProPGen 2 n) =
      demushkinWordNeTwo 2 n (freeProPGen 2 n) := by
  rcases hn.lt_or_eq with hn₂ | rfl
  · rw [hq hn₂, demushkinWordTwoEvenPadic_zero_zero _ _ _ hn]
  · have hx : freeProPGen 2 2 2 = 1 := freeProPGen_eq_one_of_le 2 le_rfl
    rw [demushkinWordTwoEvenPadic_two _ _ _ _ hx, ← demushkinWordTwoEvenPadic_two _ 0 0 _ hx,
      demushkinWordTwoEvenPadic_zero_zero _ _ _ le_rfl]

namespace freeProP

/-- *Labute's normal form for the dyadic Demushkin groups of even rank with image $`\{\pm 1\}`*
(Labute, Theorem 3 and the corollary to Theorem 4). Let {lean}`r` be a relator of the free pro-$`2`
group on an even number {lean}`n` of generators presenting a Demushkin group
$`G = \langle x_1, \ldots, x_n \mid r\rangle` whose canonical character has image $`\{\pm 1\}`. Then
a continuous automorphism of $`F` carries {lean}`r` to
$`x_1^2 (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)`. -/
theorem exists_continuousMulEquiv_apply_eq_demushkinWordNeTwo_of_range_eq_zpowers_neg_one
    (hn : Even n) {r : freeProP 2 (Fin n)}
    (hG : IsDemushkin 2 (presentedProP 2 (Fin n) {r}))
    (hA : (demushkinCharacter hG).toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ)) :
    ∃ e : freeProP 2 (Fin n) ≃ₜ* freeProP 2 (Fin n),
      e r = demushkinWordNeTwo 2 n (freeProPGen 2 n) := by
  have hn0 : 0 < n := by simpa using hG.card_pos_presentedProP
  have hn2 : 2 ≤ n := by
    obtain ⟨m, hm⟩ := hn
    omega
  obtain ⟨e, α, q, hα, hq, he⟩ :=
    IsDemushkin.exists_continuousMulEquiv_apply_eq_padicPow_mul_labuteComm_mul_demushkinWordNeTwo
      hn hG
      (demushkinQ_eq_two_of_neg_one_mem_range_demushkinCharacter hG (hA ▸ mem_zpowers _))
  rw [← demushkinWordTwoEvenPadic_eq_padicPow_mul_labuteComm_mul _ _ _ _ _] at he
  -- The image `{±1}` pins `α = 0`, and `q = 0` when the factor `x₃^q` is present.
  obtain ⟨rfl, hq₀⟩ := hG.eq_zero_and_eq_zero_of_range_demushkinCharacter_eq_zpowers_neg_one hα
    (fun _ ↦ hq) hn (by omega) (presentedProP.congrSingleton e he) hA
  exact ⟨e, he.trans (demushkinWordTwoEvenPadic_zero_freeProPGen hn2 hq₀)⟩

/-- *Labute's Theorem 2 at the even-rank dyadic endpoint.* Let $`r, r'` be relators of the free
pro-$`2` group on an even number {lean}`n` of generators presenting Demushkin groups whose canonical
characters both have image $`\{\pm 1\}`. Then a continuous automorphism of $`F` carries {lean}`r` to
{lean}`r'`; in particular the closed normal closures of {lean}`r` and {lean}`r'` are carried to each
other. -/
theorem exists_continuousMulEquiv_apply_eq_of_range_eq_zpowers_neg_one (hn : Even n)
    {r r' : freeProP 2 (Fin n)}
    (hG : IsDemushkin 2 (presentedProP 2 (Fin n) {r}))
    (hG' : IsDemushkin 2 (presentedProP 2 (Fin n) {r'}))
    (hA : (demushkinCharacter hG).toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ))
    (hA' : (demushkinCharacter hG').toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ)) :
    ∃ e : freeProP 2 (Fin n) ≃ₜ* freeProP 2 (Fin n), e r = r' := by
  obtain ⟨e, he⟩ :=
    exists_continuousMulEquiv_apply_eq_demushkinWordNeTwo_of_range_eq_zpowers_neg_one hn hG hA
  obtain ⟨e', he'⟩ :=
    exists_continuousMulEquiv_apply_eq_demushkinWordNeTwo_of_range_eq_zpowers_neg_one hn hG' hA'
  exact ⟨e.trans e'.symm, by rw [ContinuousMulEquiv.trans_apply, he, ← he', e'.symm_apply_apply]⟩

end freeProP

namespace IsDemushkin

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- *Labute's normal form for a dyadic Demushkin group of even rank with image $`\{\pm 1\}`,
intrinsic form.* A Demushkin group {lean}`G` at $`p = 2` of even rank whose canonical character has
image $`\{\pm 1\}` is topologically isomorphic to
$`\langle x_1, \ldots, x_n \mid x_1^2 (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)\rangle` on $`n`
equal to {name}`TauCeti.demushkinRank` of $`hG` generators. -/
theorem nonempty_continuousMulEquiv_presentedProP_demushkinWordNeTwo_of_range_eq_zpowers_neg_one
    (hG : IsDemushkin 2 G) (hn : Even (demushkinRank hG))
    (hA : (demushkinCharacter hG).toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ)) :
    Nonempty (G ≃ₜ* presentedProP 2 (Fin (demushkinRank hG))
      {demushkinWordNeTwo 2 (demushkinRank hG) (freeProPGen 2 (demushkinRank hG))}) := by
  obtain ⟨r, hr, ⟨e⟩⟩ := hG.exists_mem_proPFrattini_continuousMulEquiv_presentedProP_fin
  have : Nonempty (Fin (demushkinRank hG)) := ⟨⟨0, hG.demushkinRank_pos⟩⟩
  have hG' : IsDemushkin 2 (presentedProP 2 (Fin (demushkinRank hG)) {r}) :=
    isDemushkin_of_nondegenerate_degreeOneForm hr (ContinuousMulEquiv.refl _)
      (hG.nondegenerate_degreeOneForm hr e)
  have hA' : (demushkinCharacter hG').toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ) := by
    rw [range_demushkinCharacter_of_equiv hG hG' e.symm, hA]
  obtain ⟨e', he'⟩ :=
    freeProP.exists_continuousMulEquiv_apply_eq_demushkinWordNeTwo_of_range_eq_zpowers_neg_one hn
      hG' hA'
  exact ⟨e.symm.trans (presentedProP.congrSingleton e' he')⟩

/-- *Uniqueness of the dyadic Demushkin groups of even rank with image $`\{\pm 1\}`* (Labute,
Theorems 2 and 3). Two Demushkin groups at $`p = 2` of the same even rank whose canonical
characters both have image $`\{\pm 1\}` are topologically isomorphic. -/
theorem nonempty_continuousMulEquiv_of_even_demushkinRank_of_range_eq_zpowers_neg_one
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (hG : IsDemushkin 2 G) (hH : IsDemushkin 2 H)
    (hn : demushkinRank hG = demushkinRank hH) (heven : Even (demushkinRank hG))
    (hA : (demushkinCharacter hG).toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ))
    (hB : (demushkinCharacter hH).toMonoidHom.range = zpowers (-1 : ℤ_[2]ˣ)) :
    Nonempty (G ≃ₜ* H) := by
  obtain ⟨e⟩ :=
    hG.nonempty_continuousMulEquiv_presentedProP_demushkinWordNeTwo_of_range_eq_zpowers_neg_one
      heven hA
  obtain ⟨e'⟩ :=
    hH.nonempty_continuousMulEquiv_presentedProP_demushkinWordNeTwo_of_range_eq_zpowers_neg_one
      (hn ▸ heven) hB
  rw [hn] at e
  exact ⟨e.trans e'.symm⟩

end IsDemushkin

end TauCeti
