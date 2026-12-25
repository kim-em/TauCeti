/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.BraidWord.SeifertMatrix.Basic
public import TauCeti.KnotTheory.Markov.TristramLevine
import scripts.DocRoles

set_option doc.verso true

/-!
# The Seifert matrix of a connected sum of closed braids

As in {module}`TauCeti.KnotTheory.BraidWord.SeifertMatrix.Basic`, the elementary braids are numbered
from $`1` in the prose: $`\sigma_i` is {name}`TauCeti.BraidGroup.sigma` applied to $`i - 1`, the
letter of level $`i - 1`.

For braid words $`w_1` on $`n + 1` strands and $`w_2` on $`m + 1` strands, the word
{forward_lean}`TauCeti.BraidWord.connectedSum w₁ w₂` on $`n + m + 1` strands is $`w_1` on the
strands $`0, \ldots, n` followed by $`w_2` moved up onto the strands $`n, \ldots, n + m`. The two
braids share the strand $`n`, so the closure of the word is a connected sum of the closures of
$`w_1` and $`w_2`, made along the components through that strand: a $`2`-sphere enclosing the
letters of $`w_1` together with the strands $`0, \ldots, n - 1` and their closing arcs meets the
closure in two points of the shared strand, and cuts it into the two summands (Birman, Chapter 2).
For knots this is the connected sum $`K_1 \# K_2` of oriented knots.

The canonical Seifert surface of Seifert's algorithm, whose Seifert matrix is
{name}`TauCeti.BraidWord.seifertMatrix`, is the union of those of $`w_1` and $`w_2` along a common
disc, a boundary connected sum: the discs $`D_0, \ldots, D_n` with the bands of $`w_1`, and the
discs $`D_n, \ldots, D_{n+m}` with the bands of $`w_2`, glued along the shared disc $`D_n`. A basis
loop runs between two consecutive bands of one level, so each loop belongs to one of the summands
({forward}`TauCeti.BraidWord.seifertLoopsConnectedSumEquiv`). Two loops from different summands do
not link: they could only meet on the shared disc, between a loop on level $`n - 1` and one on level
$`n`, and that requires their bands to interleave along the word, which they do not, since all bands
of $`w_1` come before all bands of $`w_2`. So the Seifert matrix of the connected sum is block
diagonal, with the Seifert matrices of $`w_1` and $`w_2` as its blocks
({forward}`TauCeti.BraidWord.submatrix_seifertMatrix_connectedSum`).

Consequently the Tristram–Levine signatures are additive and the Alexander polynomial is
multiplicative under this connected sum
({forward}`TauCeti.BraidWord.tristramLevineSignature_seifertMatrix_connectedSum`,
{forward}`TauCeti.BraidWord.alexander_seifertMatrix_connectedSum`). For $`\omega` on the unit circle
that is a root of no Alexander polynomial of a knot (for instance $`\omega = -1`, or any root of
unity of prime-power order), $`\sigma_{\omega}` is a concordance invariant of knots, and additivity
under connected sum makes it a homomorphism on the knot concordance group, whose group operation is
the connected sum. At a root of the Alexander polynomial the signature as defined here can fail to
be a concordance invariant; a homomorphism for every $`\omega` uses instead the averaged signature,
the mean of the two one-sided limits of $`\sigma` at $`\omega` along the circle (Livingston).

As an application, the granny knot (the connected sum of two right-handed trefoils, the closure of
$`\sigma_1^3 \sigma_2^3`) has signature $`-4` while the square knot (a right-handed trefoil plus a
left-handed one, the closure of $`\sigma_1^3 \sigma_2^{-3}`) has signature $`0`, although the two
have the same Alexander polynomial $`(t - 1 + t^{-1})^2`. So the two braids are not Markov
equivalent ({forward}`TauCeti.not_markovEquiv_granny_square`).

The word {name}`TauCeti.BraidWord.connectedSum` itself, with the levels and signs of its letters and
the braid {name}`TauCeti.BraidWord.toBraid_connectedSum` it represents, is in
{module}`TauCeti.GroupTheory.SpecificGroups.Braid.Word`.

## Main definitions

* {forward}`TauCeti.BraidWord.seifertLoopsConnectedSumEquiv`: the basis loops of the connected sum
  are those of the two summands.

## Main results

* {forward}`TauCeti.BraidWord.submatrix_seifertMatrix_connectedSum`: the Seifert matrix of the
  connected sum is the block diagonal matrix of the Seifert matrices of the summands.
* {forward}`TauCeti.BraidWord.tristramLevineSignature_seifertMatrix_connectedSum` and
  {forward}`TauCeti.MarkovBraid.tristramLevineSignature_mk_castAdd_mul_natAdd`: the Tristram–Levine
  signature of the connected sum is the sum of the signatures of the summands.
* {forward}`TauCeti.BraidWord.alexander_seifertMatrix_connectedSum`: when the Seifert surface of the
  first summand has even rank, the Alexander polynomial of the connected sum is the product of those
  of the summands.
* {forward}`TauCeti.not_markovEquiv_granny_square`: the braids $`\sigma_1^3 \sigma_2^3` and
  $`\sigma_1^3 \sigma_2^{-3}` of the granny knot and the square knot are not Markov equivalent.

## References

* W. B. R. Lickorish, _An Introduction to Knot Theory_, Springer GTM 175 (1997), Chapter 6
  (Seifert matrices of connected sums) and Chapter 8 (additivity of the signature).
* J. Birman, _Braids, Links, and Mapping Class Groups_, Annals of Mathematics Studies 82 (1974),
  Chapter 2 (braids and closed braids).
* C. Livingston, _A survey of classical knot concordance_, in _Handbook of Knot Theory_ (2005),
  Section 2 (the signature homomorphism on the concordance group).
-/

public section

namespace TauCeti

namespace BraidWord

open KnotTheory LaurentPolynomial

variable {n m : ℕ} (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1))

/-! ### The loops of a connected sum -/

/-- The letters at positions at least {lean}`w₁.length` come from {lean}`w₂`, on levels at least
{lean}`n`. -/
private theorem levelAt_connectedSum_ne_of_lt_of_le {j k : ℕ} (hj : j < w₁.length)
    (hk : w₁.length ≤ k) : (w₁.connectedSum w₂).levelAt k ≠ (w₁.connectedSum w₂).levelAt j := by
  obtain ⟨l, hl, hjl⟩ := exists_levelAt_eq_some_lt w₁ hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [levelAt_connectedSum_of_lt w₁ w₂ hj, hjl, levelAt_connectedSum_add]
  cases w₂.levelAt k <;> simp
  omega

/-- A loop of the connected sum starting in {lean}`w₁` is a loop of {lean}`w₁`. -/
theorem isSeifertLoop_connectedSum_iff_of_lt {p : ℕ × ℕ} (hp : p.1 < w₁.length) :
    (w₁.connectedSum w₂).IsSeifertLoop p ↔ w₁.IsSeifertLoop p := by
  have hlen : List.length (w₁.connectedSum w₂) = w₁.length + w₂.length :=
    length_connectedSum w₁ w₂
  simp only [isSeifertLoop_iff, hlen]
  constructor
  · rintro ⟨h12, -, hl, hbetween⟩
    have h2 : p.2 < w₁.length := by
      by_contra h
      exact levelAt_connectedSum_ne_of_lt_of_le w₁ w₂ hp (not_lt.1 h) hl
    rw [levelAt_connectedSum_of_lt w₁ w₂ h2, levelAt_connectedSum_of_lt w₁ w₂ hp] at hl
    refine ⟨h12, h2, hl, fun k hk hk' ↦ ?_⟩
    have := hbetween k hk hk'
    rwa [levelAt_connectedSum_of_lt w₁ w₂ (hk.trans h2),
      levelAt_connectedSum_of_lt w₁ w₂ hp] at this
  · rintro ⟨h12, h2, hl, hbetween⟩
    refine ⟨h12, by omega, ?_, fun k hk hk' ↦ ?_⟩
    · rwa [levelAt_connectedSum_of_lt w₁ w₂ h2, levelAt_connectedSum_of_lt w₁ w₂ hp]
    · rw [levelAt_connectedSum_of_lt w₁ w₂ (hk.trans h2), levelAt_connectedSum_of_lt w₁ w₂ hp]
      exact hbetween k hk hk'

/-- The loops of the connected sum starting in {lean}`w₂` are the loops of {lean}`w₂`, moved past
{lean}`w₁`. -/
theorem isSeifertLoop_connectedSum_add_iff (p : ℕ × ℕ) :
    (w₁.connectedSum w₂).IsSeifertLoop (w₁.length + p.1, w₁.length + p.2) ↔
      w₂.IsSeifertLoop p := by
  have hinj : Function.Injective (Option.map (n + ·)) :=
    Option.map_injective (add_right_injective n)
  have hlen : List.length (w₁.connectedSum w₂) = w₁.length + w₂.length :=
    length_connectedSum w₁ w₂
  simp only [isSeifertLoop_iff, levelAt_connectedSum_add, hinj.eq_iff, hlen, add_lt_add_iff_left]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h k hk hk'
    have := h (w₁.length + k) (by omega) (by omega)
    rwa [levelAt_connectedSum_add, hinj.ne_iff] at this
  · intro h k hk hk'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : w₁.length ≤ k)
    rw [levelAt_connectedSum_add, hinj.ne_iff]
    exact h _ (by omega) (by omega)

/-- *The basis loops of a connected sum* are those of the two summands: a loop of {lean}`w₁` is a
loop of the connected sum as it stands, and a loop of {lean}`w₂` is moved past the letters of
{lean}`w₁`. -/
def seifertLoopsConnectedSumEquiv :
    w₁.seifertLoops ⊕ w₂.seifertLoops ≃ (w₁.connectedSum w₂).seifertLoops where
  toFun := Sum.elim
    (fun a ↦ ⟨a.val, (mem_seifertLoops _).2 <|
      (isSeifertLoop_connectedSum_iff_of_lt w₁ w₂
        ((mem_seifertLoops _).1 a.property).fst_lt_length).2 ((mem_seifertLoops _).1 a.property)⟩)
    (fun b ↦ ⟨(w₁.length + b.val.1, w₁.length + b.val.2), (mem_seifertLoops _).2 <|
      (isSeifertLoop_connectedSum_add_iff w₁ w₂ b.val).2 ((mem_seifertLoops _).1 b.property)⟩)
  invFun p :=
    if h : (p : ℕ × ℕ).1 < w₁.length then
      .inl ⟨p, (mem_seifertLoops _).2 <|
        (isSeifertLoop_connectedSum_iff_of_lt w₁ w₂ h).1 ((mem_seifertLoops _).1 p.property)⟩
    else
      .inr ⟨((p : ℕ × ℕ).1 - w₁.length, (p : ℕ × ℕ).2 - w₁.length), (mem_seifertLoops _).2 <| by
        have hp := (mem_seifertLoops _).1 p.property
        have h12 : (p : ℕ × ℕ).1 < (p : ℕ × ℕ).2 := hp.fst_lt_snd
        have e : (w₁.length + ((p : ℕ × ℕ).1 - w₁.length),
            w₁.length + ((p : ℕ × ℕ).2 - w₁.length)) = (p : ℕ × ℕ) :=
          Prod.ext (by dsimp only; omega) (by dsimp only; omega)
        rw [← isSeifertLoop_connectedSum_add_iff w₁ w₂]
        dsimp only
        rwa [e]⟩
  left_inv x := by
    rcases x with a | b
    · simp [((mem_seifertLoops _).1 a.property).fst_lt_length]
    · simp
  right_inv := by
    rintro ⟨⟨a, b⟩, hp⟩
    by_cases h : a < w₁.length
    · simp [h]
    · have h12 : a < b := ((mem_seifertLoops _).1 hp).fst_lt_snd
      simp only [h, dite_false, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq]
      omega

/-- A loop of {lean}`w₁` is the same pair of positions in the connected sum. -/
@[simp]
theorem seifertLoopsConnectedSumEquiv_inl (a : w₁.seifertLoops) :
    (seifertLoopsConnectedSumEquiv w₁ w₂ (.inl a) : ℕ × ℕ) = a :=
  (rfl)

/-- A loop of {lean}`w₂` is moved past the letters of {lean}`w₁` in the connected sum. -/
@[simp]
theorem seifertLoopsConnectedSumEquiv_inr (b : w₂.seifertLoops) :
    (seifertLoopsConnectedSumEquiv w₁ w₂ (.inr b) : ℕ × ℕ) =
      (w₁.length + b.val.1, w₁.length + b.val.2) :=
  (rfl)

/-! ### The Seifert matrix of a connected sum -/

/-- A loop of {lean}`w₁` does not link a loop of {lean}`w₂` in the connected sum: it lies below
every loop of {lean}`w₂`. -/
private theorem seifertMatrix_connectedSum_inl_inr (a : w₁.seifertLoops) (b : w₂.seifertLoops) :
    (w₁.connectedSum w₂).seifertMatrix (seifertLoopsConnectedSumEquiv w₁ w₂ (.inl a))
      (seifertLoopsConnectedSumEquiv w₁ w₂ (.inr b)) = 0 := by
  obtain ⟨ha₁, -⟩ : a.val.1 < w₁.length ∧ a.val.2 < w₁.length :=
    ⟨((mem_seifertLoops _).1 a.property).fst_lt_length,
        ((mem_seifertLoops _).1 a.property).snd_lt_length⟩
  obtain ⟨l, hl, hal⟩ := exists_levelAt_eq_some_lt w₁ ha₁
  obtain ⟨l', hbl⟩ : ∃ l, w₂.levelAt b.val.1 = some l :=
    ⟨_, w₂.levelAt_of_lt ((mem_seifertLoops _).1 b.property).fst_lt_length⟩
  have hab : ¬ (a : ℕ × ℕ) = (w₁.length + b.val.1, w₁.length + b.val.2) := fun h ↦ by
    have := congrArg Prod.fst h
    dsimp only at this
    omega
  have h₁ : ¬ l = n + l' := by omega
  have h₂ : ¬ l = n + l' + 1 := by omega
  simp only [seifertMatrix_apply, Subtype.ext_iff, seifertLoopsConnectedSumEquiv_inl,
    seifertLoopsConnectedSumEquiv_inr, levelAt_connectedSum_of_lt w₁ w₂ ha₁,
    levelAt_connectedSum_add, hal, hbl, hab, h₁, h₂, Option.map_some, Option.some_inj,
    ite_false]

/-- A loop of {lean}`w₂` does not link a loop of {lean}`w₁` in the connected sum: the bands of
{lean}`w₁` all come first. -/
private theorem seifertMatrix_connectedSum_inr_inl (a : w₂.seifertLoops) (b : w₁.seifertLoops) :
    (w₁.connectedSum w₂).seifertMatrix (seifertLoopsConnectedSumEquiv w₁ w₂ (.inr a))
      (seifertLoopsConnectedSumEquiv w₁ w₂ (.inl b)) = 0 := by
  obtain ⟨hb₁, hb₂⟩ : b.val.1 < w₁.length ∧ b.val.2 < w₁.length :=
    ⟨((mem_seifertLoops _).1 b.property).fst_lt_length,
        ((mem_seifertLoops _).1 b.property).snd_lt_length⟩
  obtain ⟨l, hl, hbl⟩ := exists_levelAt_eq_some_lt w₁ hb₁
  obtain ⟨l', hal⟩ : ∃ l, w₂.levelAt a.val.1 = some l :=
    ⟨_, w₂.levelAt_of_lt ((mem_seifertLoops _).1 a.property).fst_lt_length⟩
  have hab : ¬ (w₁.length + a.val.1, w₁.length + a.val.2) = (b : ℕ × ℕ) := fun h ↦ by
    have := congrArg Prod.fst h
    dsimp only at this
    omega
  have h₁ : ¬ n + l' = l := by omega
  have h₂ : ¬ w₁.length + a.val.1 < b.val.2 := by omega
  have h₃ : ¬ w₁.length + a.val.1 < b.val.1 := by omega
  simp only [seifertMatrix_apply, Subtype.ext_iff, seifertLoopsConnectedSumEquiv_inl,
    seifertLoopsConnectedSumEquiv_inr, levelAt_connectedSum_of_lt w₁ w₂ hb₁,
    levelAt_connectedSum_add, hal, hbl, hab, h₁, h₂, h₃, Option.map_some, Option.some_inj,
    ite_false, false_and, and_false, ite_self]

/-- *The Seifert matrix of a connected sum of closed braids is block diagonal*: in the basis of
loops of the two summands, it is the block diagonal matrix of their Seifert matrices. Loops from
different summands do not link, since their bands do not interleave along the word. -/
theorem submatrix_seifertMatrix_connectedSum :
    (w₁.connectedSum w₂).seifertMatrix.submatrix (seifertLoopsConnectedSumEquiv w₁ w₂)
        (seifertLoopsConnectedSumEquiv w₁ w₂) =
      Matrix.fromBlocks w₁.seifertMatrix 0 0 w₂.seifertMatrix := by
  have hinj : Function.Injective (Option.map (n + ·)) :=
    Option.map_injective (add_right_injective n)
  have hsucc (y : Option ℕ) :
      Option.map (· + 1) (Option.map (n + ·) y) = Option.map (n + ·) (Option.map (· + 1) y) := by
    cases y <;> simp [Nat.add_assoc]
  have hlt₁ (a : w₁.seifertLoops) : a.val.1 < w₁.length ∧ a.val.2 < w₁.length :=
    ⟨((mem_seifertLoops _).1 a.property).fst_lt_length,
        ((mem_seifertLoops _).1 a.property).snd_lt_length⟩
  ext (a | a) (b | b)
  · -- two loops of `w₁` keep their letters
    obtain ⟨ha₁, ha₂⟩ := hlt₁ a
    obtain ⟨hb₁, _⟩ := hlt₁ b
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, seifertMatrix_apply,
      Subtype.ext_iff, seifertLoopsConnectedSumEquiv_inl, levelAt_connectedSum_of_lt w₁ w₂ ha₁,
      levelAt_connectedSum_of_lt w₁ w₂ hb₁, signAt_connectedSum_of_lt w₁ w₂ ha₁,
      signAt_connectedSum_of_lt w₁ w₂ ha₂]
  · -- a loop of `w₁` lies below every loop of `w₂`
    simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using
      seifertMatrix_connectedSum_inl_inr w₁ w₂ a b
  · -- a loop of `w₂` meets no loop of `w₁`, whose bands all come first
    simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using
      seifertMatrix_connectedSum_inr_inl w₁ w₂ a b
  · -- two loops of `w₂` are moved together
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, seifertMatrix_apply,
      Subtype.ext_iff, seifertLoopsConnectedSumEquiv_inr, levelAt_connectedSum_add,
      signAt_connectedSum_add, hinj.eq_iff, hsucc, Prod.ext_iff, add_right_inj,
      add_lt_add_iff_left]

/-- *The Tristram–Levine signature is additive under connected sum of closed braids.* -/
theorem tristramLevineSignature_seifertMatrix_connectedSum (ω : ℂ) :
    tristramLevineSignature ((w₁.connectedSum w₂).seifertMatrix.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineSignature (w₁.seifertMatrix.map ((↑) : ℤ → ℝ)) ω +
        tristramLevineSignature (w₂.seifertMatrix.map ((↑) : ℤ → ℝ)) ω := by
  rw [← tristramLevineSignature_submatrix_equiv_self (seifertLoopsConnectedSumEquiv w₁ w₂).symm,
    Equiv.symm_symm, Matrix.submatrix_map, submatrix_seifertMatrix_connectedSum,
    Matrix.fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero,
    tristramLevineSignature_fromBlocks_zero]

/-- *The Alexander polynomial is multiplicative under connected sum of closed braids*, when the
canonical Seifert surface of the first summand has even rank $`2 \cdot g_1`, as for a knot. -/
theorem alexander_seifertMatrix_connectedSum {g₁ : ℕ} (h₁ : w₁.seifertLoops.card = 2 * g₁) :
    alexander (w₁.connectedSum w₂).seifertMatrix =
      alexander w₁.seifertMatrix * alexander w₂.seifertMatrix := by
  rw [← Matrix.alexander_submatrix_equiv_self _ (seifertLoopsConnectedSumEquiv w₁ w₂),
    submatrix_seifertMatrix_connectedSum, alexander_fromBlocks_zero _ _ (by simpa using h₁)]

end BraidWord

namespace MarkovBraid

open BraidGroup BraidWord

/-- *The Tristram–Levine signature is additive under connected sum of braids*: the braid
{lean}`castAdd m b₁ * natAdd n b₂`, which is {lean}`b₁` on the bottom strands followed by {lean}`b₂`
on the top ones, sharing one strand, closes to a connected sum of the closures of {lean}`b₁` and
{lean}`b₂`, and its signature is the sum of theirs. -/
theorem tristramLevineSignature_mk_castAdd_mul_natAdd {n m : ℕ} (b₁ : BraidGroup (n + 1))
    (b₂ : BraidGroup (m + 1)) (ω : ℂ) :
    tristramLevineSignature ⟨n + m, castAdd m b₁ * natAdd n b₂⟩ ω =
      tristramLevineSignature ⟨n, b₁⟩ ω + tristramLevineSignature ⟨m, b₂⟩ ω := by
  obtain ⟨w₁, rfl⟩ := toBraid_surjective b₁
  obtain ⟨w₂, rfl⟩ := toBraid_surjective b₂
  rw [← toBraid_connectedSum]
  simp only [tristramLevineSignature_mk, tristramLevineSignature_seifertMatrix_connectedSum]

end MarkovBraid

/-! ### The granny knot and the square knot -/

namespace BraidWord

open KnotTheory LaurentPolynomial

/-- The canonical Seifert surface of the closure of $`\sigma_1^3` has two basis loops. -/
private theorem card_seifertLoops_trefoil :
    (seifertLoops (n := 2) [(0, 1), (0, 1), (0, 1)]).card = 2 * 1 := by
  obtain ⟨e, -⟩ := seifertMatrix_trefoil
  simpa using (Fintype.card_congr e).symm

/-- The granny knot, the closure of $`\sigma_1^3 \sigma_2^3`, has Alexander polynomial
$`(t - 1 + t^{-1})^2`. -/
theorem alexander_seifertMatrix_granny :
    alexander (connectedSum (n := 1) (m := 1) [(0, 1), (0, 1), (0, 1)]
      [(0, 1), (0, 1), (0, 1)]).seifertMatrix = (T 1 - 1 + T (-1)) ^ 2 := by
  rw [alexander_seifertMatrix_connectedSum (g₁ := 1) _ _ card_seifertLoops_trefoil,
    alexander_seifertMatrix_trefoil, sq]

/-- The square knot, the closure of $`\sigma_1^3 \sigma_2^{-3}`, has the same Alexander polynomial
$`(t - 1 + t^{-1})^2` as the granny knot. -/
theorem alexander_seifertMatrix_square :
    alexander (connectedSum (n := 1) (m := 1) [(0, 1), (0, 1), (0, 1)]
      [(0, -1), (0, -1), (0, -1)]).seifertMatrix = (T 1 - 1 + T (-1)) ^ 2 := by
  rw [alexander_seifertMatrix_connectedSum (g₁ := 1) _ _ card_seifertLoops_trefoil,
    alexander_seifertMatrix_trefoil, alexander_seifertMatrix_mirrorTrefoil, sq]

end BraidWord

open BraidGroup BraidWord KnotTheory in
/-- *The granny knot and the square knot are not Markov equivalent.* The braid
$`\sigma_1^3 \sigma_2^3` ($`\operatorname{sigma}(0)^3 \cdot \operatorname{sigma}(1)^3`) closes to
the granny knot, the connected sum of two right-handed trefoils, and $`\sigma_1^3 \sigma_2^{-3}` to
the square knot, the connected sum of a right-handed and a left-handed trefoil. By additivity their
Tristram–Levine signatures at $`\omega = -1` are $`-2 - 2 = -4` and $`-2 + 2 = 0`, whereas their
Alexander polynomials agree, both being $`(t - 1 + t^{-1})^2`
({name}`TauCeti.BraidWord.alexander_seifertMatrix_granny`,
{name}`TauCeti.BraidWord.alexander_seifertMatrix_square`). -/
theorem not_markovEquiv_granny_square :
    ¬ MarkovEquiv ⟨2, sigma 0 ^ 3 * sigma 1 ^ 3⟩ ⟨2, sigma 0 ^ 3 * (sigma 1)⁻¹ ^ 3⟩ := fun h ↦ by
  let r : BraidWord 2 := [(0, 1), (0, 1), (0, 1)]
  let l : BraidWord 2 := [(0, -1), (0, -1), (0, -1)]
  have hr₁ : r.toBraid = sigma 0 ^ 3 := by
    simp only [r, toBraid_cons, toBraid_nil, Units.val_one, zpow_one, mul_one, pow_three]
  have hl₁ : l.toBraid = (sigma 0)⁻¹ ^ 3 := by
    simp only [l, toBraid_cons, toBraid_nil, Units.val_neg, Units.val_one, zpow_neg, zpow_one,
      mul_one, pow_three]
  -- The indices `Fin.castAdd 1 0` and `Fin.natAdd 1 0` are `0` and `1` by definition.
  have hgranny : castAdd 1 r.toBraid * natAdd 1 r.toBraid = sigma 0 ^ 3 * sigma 1 ^ 3 := by
    rw [hr₁, map_pow, map_pow, castAdd_sigma, natAdd_sigma]
    rfl
  have hsquare : castAdd 1 r.toBraid * natAdd 1 l.toBraid = sigma 0 ^ 3 * (sigma 1)⁻¹ ^ 3 := by
    rw [hr₁, hl₁, map_pow, map_pow, map_inv, castAdd_sigma, natAdd_sigma]
    rfl
  rw [← hgranny, ← hsquare] at h
  have := ((MarkovBraid.tristramLevineSignature_mk_castAdd_mul_natAdd r.toBraid r.toBraid
    (-1)).symm.trans (h.tristramLevineSignature_eq (-1))).trans
      (MarkovBraid.tristramLevineSignature_mk_castAdd_mul_natAdd r.toBraid l.toBraid (-1))
  have hr : MarkovBraid.tristramLevineSignature ⟨1, r.toBraid⟩ (-1) = -2 := by
    rw [MarkovBraid.tristramLevineSignature_mk, tristramLevineSignature_neg_one,
      signature_seifertMatrix_trefoil]
  have hl : MarkovBraid.tristramLevineSignature ⟨1, l.toBraid⟩ (-1) = 2 := by
    rw [MarkovBraid.tristramLevineSignature_mk, tristramLevineSignature_neg_one,
      signature_seifertMatrix_mirrorTrefoil]
  rw [hr, hl] at this
  omega

end TauCeti
