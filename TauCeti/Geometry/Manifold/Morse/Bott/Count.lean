/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.Bott.Family
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count
import TauCeti.Geometry.Manifold.Morse.Bott.Index.Basic
import TauCeti.Geometry.Manifold.Morse.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The indices of the pieces of a Morse–Bott function and the Morse–Bott count

Let a family of embeddings $`i a : S a \to M` exhibit $`f` as a Morse–Bott function
({name}`TauCeti.IsMorseBottFamily`). The Morse index of $`f` is locally constant along each piece
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.isLocallyConstant_manifoldMorseIndex)}`IsNondegenerateCriticalSubmanifold.isLocallyConstant_manifoldMorseIndex`,
in the namespace {name}`TauCeti.SmoothEmbedding`) and each piece is connected, so $`f` has the same
Morse index $`\lambda_a` at every point of the piece $`S(a)`: the *index of the piece*
({forward}`TauCeti.IsMorseBottFamily.index`,
{forward}`TauCeti.IsMorseBottFamily.manifoldMorseIndex_eq_index`). It is the rank of the negative
normal bundle of the piece. The index of the piece for $`-f` is its coindex, and index, coindex and
the dimension of the piece add up to the dimension of $`M`
({forward}`TauCeti.IsMorseBottFamily.index_add_index_neg_add_finrank`).

The *Morse–Bott count* in degree $`j` with coefficients in a ring $`k` is

$`c_j = \sum_a b_{j - \lambda_a}(S(a); k)`,

the sum over the pieces of index at most $`j` of the Betti numbers of the pieces, shifted by their
indices ({forward}`TauCeti.IsMorseBottFamily.morseBottCount`). It is the coefficient of $`t^j` in
$`\sum_a t^{\lambda_a} P_{S a}(t)`, where $`P_{S a}` is the Poincaré polynomial of $`S(a)`. This is
the left side of Bott's inequalities: crossing a critical level attaches the negative disc bundles
of the pieces on that level, whose Thom isomorphism shifts the homology of each piece by its index.
With coefficients in $`\mathbb{F}_2`, or when the negative normal bundles are orientable, the
Morse–Bott inequalities compare the counts $`c_j` with the Betti numbers of $`M`; in general the
Betti numbers of $`S(a)` must be twisted by the orientation system of its negative normal bundle.
The count takes values in {lean}`ℕ∞`, as the critical count {name}`TauCeti.criticalCount` does, so
that infinitely many contributing pieces give {lean}`(⊤ : ℕ∞)`; with finitely many pieces, as on a
compact manifold ({name}`TauCeti.IsMorseBottFamily.finite`), it is a finite sum
({forward}`TauCeti.IsMorseBottFamily.morseBottCount_eq_sum`).

For a Morse function every piece is a point, of index the Morse index of $`f` there, and a point has
Betti numbers $`1, 0, 0, \ldots`. So each piece contributes $`t^{\lambda_a}` and the Morse–Bott
count is the number of critical points of index $`j`
({forward}`TauCeti.IsMorseBottFamily.morseBottCount_eq_criticalCount`), for every Morse–Bott family
exhibiting the Morse function and over every ring with the strong rank condition. On a compact
manifold the Morse–Bott count therefore satisfies the Morse polynomial identity
$`\sum c_j t^j = \sum b_j t^j + (1 + t) Q(t)`
({forward}`TauCeti.IsMorseBottFamily.exists_morseBottCount_eq_bettiNumber_add_coeff_of_isMorse`):
the Morse–Bott count of a Morse function recovers the ordinary Morse formula.

## Main definitions

* {forward}`TauCeti.IsMorseBottFamily.index`: the Morse index of a piece of a Morse–Bott family.
* {forward}`TauCeti.IsMorseBottFamily.morseBottCount`: the Morse–Bott count
  $`\sum_a b_{j - \lambda_a}(S(a); k)`.

## Main results

* {forward}`TauCeti.IsMorseBottFamily.manifoldMorseIndex_eq_index`: the Morse index of $`f` at every
  point of a piece is the index of the piece.
* {forward}`TauCeti.IsMorseBottFamily.index_add_index_neg_add_finrank`: index plus coindex plus the
  dimension of a piece is the dimension of $`M`.
* {forward}`TauCeti.IsMorseBottFamily.morseBottCount_eq_sum`: with finitely many pieces the
  Morse–Bott count is a finite sum of shifted Betti numbers.
* {forward}`TauCeti.IsMorseBottFamily.morseBottCount_eq_criticalCount`: for a Morse function the
  Morse–Bott count is the critical count.
* {forward}`TauCeti.IsMorseBottFamily.index_const` and
  {forward}`TauCeti.IsMorseBottFamily.morseBottCount_const`: for a constant function every piece has
  index $`0` and the Morse–Bott count is the sum of the Betti numbers of the pieces.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse theory: lecture notes_, 2006,
  Theorems 15.6 and 15.7.
-/

public section

noncomputable section

open Function Module Set
open Polynomial (X)
open scoped ContDiff Manifold Polynomial

universe u

namespace TauCeti

namespace IsMorseBottFamily

section Index

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {E' : ι → Type*} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  {H' : ι → Type*} [∀ a, TopologicalSpace (H' a)] {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)}
  {S : ι → Type*} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (H' a) (S a)]
  {n : ℕ∞ω} {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {f : M → ℝ}
  (h : IsMorseBottFamily i f)
include h

/-- The *index of a piece* of a Morse–Bott family: the Morse index of {lean}`f` at a point of the
piece. It does not depend on the point
({forward}`TauCeti.IsMorseBottFamily.manifoldMorseIndex_eq_index`), and it is the rank of the
negative normal bundle of the piece. -/
def index (a : ι) : ℕ :=
  manifoldMorseIndex I f (i a (h.nonempty a).some)

theorem index_def (a : ι) : h.index a = manifoldMorseIndex I f (i a (h.nonempty a).some) :=
  (rfl)

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I 2 M] (hn : n ≠ 0)
include hn

/-- *The Morse index is constant on each piece.* At every point of a piece of a Morse–Bott family,
the Morse index of {lean}`f` is the index of the piece: it is locally constant along the piece,
which is connected. -/
theorem manifoldMorseIndex_eq_index (a : ι) (s : S a) :
    manifoldMorseIndex I f (i a s) = h.index a := by
  have := h.preconnectedSpace a
  exact ((h.isNondegenerateCriticalSubmanifold a).isLocallyConstant_manifoldMorseIndex
    hn).apply_eq_of_preconnectedSpace s _

/-- *Index plus coindex is the codimension.* For each piece of a Morse–Bott family modelled on
{lean}`E' a`, its indices for {lean}`f` and for $`-f` and its dimension add up to the dimension of
{lean}`M`. -/
theorem index_add_index_neg_add_finrank (a : ι) :
    h.index a + h.neg.index a + finrank ℝ (E' a) = finrank ℝ E :=
  (h.isNondegenerateCriticalSubmanifold a).manifoldMorseIndex_add_manifoldMorseIndex_neg_add_finrank
    hn _

end Index

section Count

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {E' : ι → Type*} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  {H' : ι → Type*} [∀ a, TopologicalSpace (H' a)] {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)}
  {S : ι → Type u} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (H' a) (S a)]
  {n : ℕ∞ω} {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {f : M → ℝ}
  (h : IsMorseBottFamily i f) (k : Type u) [Ring k]
include h

/-- The *Morse–Bott count* of a Morse–Bott family in degree {lean}`j`, with coefficients in
{lean}`k`: the sum $`\sum_a b_{j - \lambda_a}(S(a); k)` over the pieces $`S(a)` of index
$`\lambda_a \le j` of their Betti numbers shifted by their indices, that is, the coefficient of
$`t^j` in $`\sum_a t^{\lambda_a} P_{S a}(t)`. It is the cardinality of the disjoint union of
$`b_{j - \lambda_a}(S(a); k)` points over these pieces, so that it is {lean}`(⊤ : ℕ∞)` when
infinitely many pieces contribute. For a Morse function it is the number of critical points of index
{lean}`j` ({forward}`TauCeti.IsMorseBottFamily.morseBottCount_eq_criticalCount`). -/
def morseBottCount (j : ℕ) : ℕ∞ :=
  ENat.card (Σ a : {a // h.index a ≤ j}, Fin (bettiNumber k (S a) (j - h.index a)))

theorem morseBottCount_def (j : ℕ) :
    h.morseBottCount k j =
      ENat.card (Σ a : {a // h.index a ≤ j}, Fin (bettiNumber k (S a) (j - h.index a))) :=
  (rfl)

/-- With finitely many pieces, for instance on a compact manifold, the Morse–Bott count is the
finite sum $`\sum_a b_{j - \lambda_a}(S(a); k)` over the pieces of index at most {lean}`j`. -/
theorem morseBottCount_eq_sum [Fintype ι] (j : ℕ) :
    h.morseBottCount k j = ∑ a with h.index a ≤ j, bettiNumber k (S a) (j - h.index a) := by
  classical
  rw [morseBottCount_def, ENat.card_eq_coe_natCard, Nat.card_sigma,
    ← Finset.sum_subtype (Finset.univ.filter fun a ↦ h.index a ≤ j) (fun _ ↦ by simp)
      fun a ↦ Nat.card (Fin (bettiNumber k (S a) (j - h.index a)))]
  simp

variable [StrongRankCondition k] [IsManifold I 1 M]

/-- *The Morse–Bott count of a Morse function is its critical count.* For any Morse–Bott family
exhibiting a Morse function {lean}`f`, the Morse–Bott count in degree {lean}`j` is the number of
critical points of {lean}`f` of index {lean}`j`, over every ring with the strong rank condition:
each piece is a point of index $`\lambda_a` and contributes $`t^{\lambda_a}`. -/
theorem morseBottCount_eq_criticalCount (hf : IsMorse I f) (j : ℕ) :
    h.morseBottCount k j = criticalCount I f j := by
  have hb (a : ι) (ha : h.index a ≤ j) :
      bettiNumber k (S a) (j - h.index a) = if h.index a = j then 1 else 0 := by
    have := h.subsingleton_of_isMorse hf a
    have := h.nonempty a
    rw [bettiNumber_of_contractibleSpace]
    exact if_congr (by omega) rfl rfl
  -- A summand of the disjoint union is nonempty exactly for a piece of index `j`, and then it is a
  -- single point.
  let φ : (Σ a : {a // h.index a ≤ j}, Fin (bettiNumber k (S a) (j - h.index a))) →
      {a // h.index a = j} := fun x ↦
    ⟨x.1, by
      have hx := x.2.pos
      rw [hb x.1 x.1.property] at hx
      by_contra hne
      simp [hne] at hx⟩
  have hφ : Bijective φ := by
    refine ⟨fun ⟨⟨a, ha⟩, x⟩ ⟨⟨b, hb'⟩, y⟩ hxy ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · obtain rfl : a = b := congrArg Subtype.val hxy
      have hsub : Subsingleton (Fin (bettiNumber k (S a) (j - h.index a))) := by
        rw [Fin.subsingleton_iff_le_one, hb a ha]
        split_ifs <;> simp
      rw [Subsingleton.elim x y]
    · have hpos : 0 < bettiNumber k (S a) (j - h.index a) := by
        rw [hb a ha.le]
        simp [ha]
      exact ⟨⟨⟨a, ha.le⟩, ⟨0, hpos⟩⟩, rfl⟩
  -- A piece of index `j` is a critical point of index `j`, and every such point is one piece.
  let g : {a // h.index a = j} → M := fun a ↦ i a (h.nonempty a).some
  have hg : Injective g := fun a b hab ↦ Subtype.ext <| by
    by_contra hne
    exact disjoint_left.1 (h.pairwise_disjoint_range hne) (mem_range_self _) ⟨_, hab.symm⟩
  have hrange : range g = {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j} := by
    ext x
    refine ⟨?_, fun ⟨hx, hxj⟩ ↦ ?_⟩
    · rintro ⟨a, rfl⟩
      exact ⟨h.range_subset_criticalPoints a (mem_range_self _), a.property⟩
    · obtain ⟨a, s, rfl⟩ := h.mem_criticalPoints_iff.1 hx
      obtain rfl : s = (h.nonempty a).some := (h.subsingleton_of_isMorse hf a).elim _ _
      exact ⟨⟨a, hxj⟩, rfl⟩
  rw [morseBottCount_def, criticalCount_def, ← hrange, hg.encard_range]
  exact ENat.card_congr (Equiv.ofBijective φ hφ)

end Count

section Const

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {E' : ι → Type*} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  {H' : ι → Type*} [∀ a, TopologicalSpace (H' a)] {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)}
  {S : ι → Type u} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (H' a) (S a)]
  {n : ℕ∞ω} {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {c : ℝ}
  (h : IsMorseBottFamily i fun _ : M ↦ c)
include h

/-- *The pieces of a constant function have index $`0`.* The Hessian of a constant function
vanishes, so its Morse index is $`0` at every point. -/
@[simp]
theorem index_const (a : ι) : h.index a = 0 :=
  manifoldMorseIndex_const c _

/-- *The Morse–Bott count of a constant function.* For a Morse–Bott family with finitely many pieces
exhibiting a constant function, every piece has index $`0`, so the Morse–Bott count in degree
{lean}`j` is the sum $`\sum_a b_j(S(a); k)` of the Betti numbers of the pieces: each piece
contributes its Poincaré polynomial, unshifted. -/
theorem morseBottCount_const [Fintype ι] (k : Type u) [Ring k] (j : ℕ) :
    h.morseBottCount k j = ∑ a, (bettiNumber k (S a) j : ℕ∞) := by
  simp [h.morseBottCount_eq_sum]

end Const

section Polynomial

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {ι : Type*} {E' : ι → Type*} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  {H' : ι → Type*} [∀ a, TopologicalSpace (H' a)] {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)}
  {S : ι → Type u} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (H' a) (S a)]
  {n : ℕ∞ω} {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {f : M → ℝ}

/-- *The Morse–Bott count of a Morse function satisfies the Morse polynomial identity.* For a
Morse–Bott family exhibiting a Morse function {lean}`f` on a compact boundaryless manifold {lean}`M`
of dimension $`m`, and a noetherian ring {lean}`k` with rank–nullity (for instance a division ring,
or $`\mathbb{Z}`), the Morse–Bott counts $`c_j` and the Betti numbers $`b_j` of {lean}`M` (ranks of
singular homology) satisfy $`\sum c_j t^j = \sum b_j t^j + (1 + t) Q(t)` for a polynomial $`Q` with
natural number coefficients and degree below $`m`. -/
theorem exists_morseBottCount_eq_bettiNumber_add_coeff_of_isMorse (h : IsMorseBottFamily i f)
    (hf : IsMorse I f) (k : Type u) [Ring k] [IsNoetherianRing k] [HasRankNullity.{u} k] :
    ∃ Q : ℕ[X], Q.degree < finrank ℝ E ∧
      ∀ j, h.morseBottCount k j = (bettiNumber k M j + ((1 + X) * Q).coeff j : ℕ) := by
  simpa only [← h.morseBottCount_eq_criticalCount k hf] using
    (morse_inequalities hf k).imp fun _ ↦ And.symm

end Polynomial

end IsMorseBottFamily

end TauCeti
