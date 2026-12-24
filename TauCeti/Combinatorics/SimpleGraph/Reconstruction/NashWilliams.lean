/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Moebius
public import TauCeti.Combinatorics.SimpleGraph.Reconstruction.Edge
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Counting
import scripts.DocRoles

set_option doc.verso true

/-!
# Arrow counts and Nash-Williams' lemma

For graphs $`G`, $`H` and $`F` on a finite vertex type $`V`, the _arrow count_
{forward_lean (ns := SimpleGraph.IsEdgeHypomorphic)}`arrowCount G H F` is the number $`|G \to H|_F`
of permutations $`\sigma` of $`V` that carry exactly the edges of $`F` of the graph $`G` onto edges
of $`H`: the edges $`uv` of $`G` with $`\sigma u \sigma v` an edge of $`H` are exactly the edges of
$`F`, that is, $`G \sqcap \operatorname{comap}(\sigma, H) = F`. It vanishes unless $`F \le G`.

For $`F \le G`, every permutation $`\sigma` with $`F \le \operatorname{comap}(\sigma, H)` is counted
by exactly one arrow count {forward_lean (ns := SimpleGraph.IsEdgeHypomorphic)}`arrowCount G H X`
with $`F \le X \le G`, namely at $`X = G \sqcap \operatorname{comap}(\sigma, H)`. Since the labelled
copies of $`F` in $`H` are these permutations, the labelled copy count
{name}`SimpleGraph.labelledCopyCount` of $`H` and $`F` is the sum of the arrow counts
{forward_lean (ns := SimpleGraph.IsEdgeHypomorphic)}`arrowCount G H X` over the interval
$`F \le X \le G`. Möbius inversion in the Boolean lattice of graphs on $`V`
({name}`SimpleGraph.sum_neg_one_pow_ncard_edgeSet_sub_left`) inverts this:
{forward_lean (ns := SimpleGraph.IsEdgeHypomorphic)}`arrowCount G H F` is the signed sum of the
labelled copy counts {name}`SimpleGraph.labelledCopyCount` of $`H` and $`X` over the same interval,
with sign $`(-1)^{e(X) - e(F)}`.

_Nash-Williams' lemma_ compares these expansions for $`H` and for $`G` itself. If $`G` and $`H` are
edge-hypomorphic, Kelly's lemma for edges
({name}`SimpleGraph.IsEdgeHypomorphic.labelledCopyCount_eq`) makes the labelled copy counts of every
$`X < G` in $`G` and in $`H` equal, so only the term $`X = G` survives. There $`G` has
$`\operatorname{aut}(G)` labelled copies of itself, while $`H` has none unless $`G` and $`H` are
isomorphic, since $`H` has as many edges as $`G`. Hence, when $`G` and $`H` are not isomorphic,
$`\operatorname{arrowCount}(G, G, F) - \operatorname{arrowCount}(G, H, F) = (-1)^{e(G) - e(F)} \cdot \operatorname{aut}(G)`
for every $`F \le G`.

Nash-Williams' criteria follow. Fix $`F \le G`. If
{forward_lean (ns := SimpleGraph.IsEdgeHypomorphic)}`arrowCount G H F` is the same for every $`H`
edge-hypomorphic to $`G`, the difference above vanishes, so no such $`H` is non-isomorphic to $`G`.
Otherwise, for a non-isomorphic $`H`, the lemma applied to every $`F \le X \le G` with
$`e(G) - e(X)` even gives $`\operatorname{arrowCount}(G, G, X) \ge \operatorname{aut}(G)`; these are
half of the $`2^{e(G) - e(F)}` graphs of the interval when $`F \ne G`, and the arrow counts over the
interval sum to {name}`SimpleGraph.labelledCopyCount` of $`G` and $`F`. So
$`2 \cdot \operatorname{labelledCopyCount}(G, F) < 2^{e(G) - e(F)} \cdot \operatorname{aut}(G)` also
forces $`G` to be edge-reconstructible. These criteria are the route to the theorems of Lovász and
Müller on graphs with many edges.

## Main definitions

* {forward_lean}`SimpleGraph.arrowCount G H F`: the number of permutations $`\sigma` of the vertices
  with $`G \sqcap \operatorname{comap}(\sigma, H) = F`.

## Main results

* {forward}`SimpleGraph.arrowCount_eq_zero_iff` and {forward}`SimpleGraph.arrowCount_pos_iff`:
  {forward_lean (ns := SimpleGraph.IsEdgeHypomorphic)}`arrowCount G H F` vanishes exactly when no
  permutation $`\sigma` has $`G \sqcap \operatorname{comap}(\sigma, H) = F`.
* {forward}`SimpleGraph.arrowCount_eq_zero_of_lt`:
  {forward_lean (ns := SimpleGraph.IsEdgeHypomorphic)}`arrowCount G H F = 0` when the sum of the
  edge counts of $`G` and $`H` exceeds $`\binom{n}{2} + e(F)`.
* {forward}`SimpleGraph.sum_arrowCount_eq_labelledCopyCount`: for $`F \le G`, the arrow counts
  {forward_lean (ns := SimpleGraph.IsEdgeHypomorphic)}`arrowCount G H X` over $`F \le X \le G` sum
  to {name}`SimpleGraph.labelledCopyCount` of $`H` and $`F`.
* {forward}`SimpleGraph.arrowCount_eq_sum_labelledCopyCount`: the inverse expansion of
  {forward_lean (ns := SimpleGraph.IsEdgeHypomorphic)}`arrowCount G H F` as a signed sum of labelled
  copy counts.
* {forward}`SimpleGraph.arrowCount_eq_labelledCopyCount` and {forward}`SimpleGraph.arrowCount_self`:
  $`\operatorname{arrowCount}(G, H, G) = \operatorname{labelledCopyCount}(H, G)` and
  $`\operatorname{arrowCount}(G, G, G) = \operatorname{aut}(G)`.
* {forward}`SimpleGraph.IsEdgeHypomorphic.arrowCount_sub_arrowCount`: *Nash-Williams' lemma*.
* {forward}`SimpleGraph.isEdgeReconstructible_of_forall_arrowCount_eq` and
  {forward}`SimpleGraph.isEdgeReconstructible_of_two_mul_labelledCopyCount_lt`: *Nash-Williams'
  criteria* for edge reconstruction.

## References

* C. St. J. A. Nash-Williams, _The reconstruction problem_, in L. W. Beineke, R. J. Wilson (eds.),
  _Selected Topics in Graph Theory_, Academic Press, 1978, 205–236.
* J. A. Bondy, U. S. R. Murty, _Graph Theory_, Graduate Texts in Mathematics 244, Springer, 2008,
  §2.7, Lemma 2.26 and Theorem 2.27.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- The _arrow count_ $`|G \to H|_F`: the number of permutations $`\sigma` of the vertices that
carry exactly the edges of {lean}`F` of the graph {lean}`G` onto edges of {lean}`H`, that is, with
$`G \sqcap \operatorname{comap}(\sigma, H) = F`. It vanishes unless $`F \le G`. -/
noncomputable def arrowCount (G H F : SimpleGraph V) : ℕ :=
  Nat.card {σ : Equiv.Perm V // G ⊓ H.comap σ = F}

/-- The arrow count {lean}`arrowCount G H F` is the number of permutations $`\sigma` with
$`G \sqcap \operatorname{comap}(\sigma, H) = F`. -/
theorem arrowCount_def (G H F : SimpleGraph V) :
    arrowCount G H F = Nat.card {σ : Equiv.Perm V // G ⊓ H.comap σ = F} :=
  (rfl)

/-- The arrow count {lean}`arrowCount G H F` vanishes unless $`F \le G`. -/
@[simp]
theorem arrowCount_eq_zero_of_not_le {G H F : SimpleGraph V} (h : ¬F ≤ G) :
    arrowCount G H F = 0 := by
  rw [arrowCount_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun σ => h (σ.property ▸ inf_le_left)⟩

/-- On a finite vertex type, the arrow count {lean}`arrowCount G H F` vanishes exactly when no
permutation $`\sigma` of the vertices has $`G \sqcap \operatorname{comap}(\sigma, H) = F`. -/
theorem arrowCount_eq_zero_iff [Finite V] {G H F : SimpleGraph V} :
    arrowCount G H F = 0 ↔ ∀ σ : Equiv.Perm V, G ⊓ H.comap σ ≠ F := by
  rw [arrowCount_def, Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.2 inferInstance),
    isEmpty_subtype]

/-- On a finite vertex type, the arrow count {lean}`arrowCount G H F` is positive exactly when some
permutation $`\sigma` of the vertices has $`G \sqcap \operatorname{comap}(\sigma, H) = F`. -/
theorem arrowCount_pos_iff [Finite V] {G H F : SimpleGraph V} :
    0 < arrowCount G H F ↔ ∃ σ : Equiv.Perm V, G ⊓ H.comap σ = F := by
  rw [arrowCount_def, Nat.card_pos_iff, and_iff_left (Finite.of_injective _ Subtype.val_injective),
    nonempty_subtype]

/-- On $`n` vertices, the arrow count {lean}`arrowCount G H F` vanishes if the sum of the edge
counts of {lean}`G` and {lean}`H`, with shared edges counted twice, exceeds $`\binom{n}{2} + e(F)`:
for every permutation $`\sigma`, the union of {lean}`G` and $`\operatorname{comap}(\sigma, H)` has
at most $`\binom{n}{2}` edges, so $`G \sqcap \operatorname{comap}(\sigma, H)` has more than $`e(F)`
edges. -/
theorem arrowCount_eq_zero_of_lt [Finite V] {G H F : SimpleGraph V}
    (h : (Nat.card V).choose 2 + F.edgeSet.ncard < G.edgeSet.ncard + H.edgeSet.ncard) :
    arrowCount G H F = 0 := by
  classical
  have := Fintype.ofFinite V
  refine arrowCount_eq_zero_iff.2 fun σ hσ => ?_
  have hX : (H.comap σ).edgeSet.ncard = H.edgeSet.ncard := by
    simpa only [← Set.ncard_coe_finset, coe_edgeFinset] using (Iso.comap σ H).card_edgeFinset_eq
  have hsup : (G.edgeSet ∪ (H.comap σ).edgeSet).ncard ≤ (Nat.card V).choose 2 := by
    simpa only [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_sup, Nat.card_eq_fintype_card]
      using (G ⊔ H.comap σ).card_edgeFinset_le_card_choose_two
  have hunion := Set.ncard_union_add_ncard_inter G.edgeSet (H.comap σ).edgeSet
  rw [← edgeSet_inf, hσ, hX] at hunion
  omega

variable [Fintype V]

/-- The permutations $`\sigma` with $`G \sqcap \operatorname{comap}(\sigma, H) = G` are those with
$`G \le \operatorname{comap}(\sigma, H)`, so {lean}`arrowCount G H G` is the number of labelled
copies of {lean}`G` in {lean}`H`. -/
@[simp]
theorem arrowCount_eq_labelledCopyCount (G H : SimpleGraph V) :
    arrowCount G H G = H.labelledCopyCount G := by
  simp_rw [arrowCount_def, labelledCopyCount_eq_natCard_perm, inf_eq_left]

omit [Fintype V] in
/-- The arrow count {lean}`arrowCount G G G` is the number of automorphisms of {lean}`G`. -/
theorem arrowCount_self [Finite V] (G : SimpleGraph V) : arrowCount G G G = Nat.card (G ≃g G) := by
  have := Fintype.ofFinite V
  rw [arrowCount_eq_labelledCopyCount, labelledCopyCount_self]

variable [DecidableEq V]

/-- For $`F \le G`, the labelled copies of {lean}`F` in {lean}`H` are counted by the arrow counts
{forward_lean}`arrowCount G H X` over the interval $`F \le X \le G`: a permutation $`\sigma` with
$`F \le \operatorname{comap}(\sigma, H)` is counted exactly at
$`X = G \sqcap \operatorname{comap}(\sigma, H)`. -/
theorem sum_arrowCount_eq_labelledCopyCount {F G : SimpleGraph V} (H : SimpleGraph V) (hF : F ≤ G)
    [DecidablePred fun X : SimpleGraph V => F ≤ X ∧ X ≤ G] :
    ∑ X with F ≤ X ∧ X ≤ G, arrowCount G H X = H.labelledCopyCount F := by
  classical
  simp_rw [arrowCount_def, labelledCopyCount_eq_natCard_perm, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm V => G ⊓ H.comap σ)
    (t := {X | F ≤ X ∧ X ≤ G}) fun σ hσ => by
      rw [mem_coe, mem_filter] at *
      exact ⟨mem_univ _, le_inf hF hσ.2, inf_le_left⟩]
  refine sum_congr (filter_congr fun _ _ => Iff.rfl) fun X hX => ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun σ _ => ⟨fun h => ⟨?_, h⟩, And.right⟩)
  exact (mem_filter.1 hX).2.1.trans (h ▸ inf_le_right)

/-- *Möbius inversion for arrow counts.* The arrow count {lean}`arrowCount G H F` is the signed sum
of the labelled copy counts {name}`SimpleGraph.labelledCopyCount` of $`H` and $`X` over the interval
$`F \le X \le G`, with sign $`(-1)^{e(X) - e(F)}`. -/
theorem arrowCount_eq_sum_labelledCopyCount {R : Type*} [Ring R] (G H F : SimpleGraph V)
    [DecidablePred fun X : SimpleGraph V => F ≤ X ∧ X ≤ G] :
    (arrowCount G H F : R) = ∑ X with F ≤ X ∧ X ≤ G,
      (-1) ^ (X.edgeSet.ncard - F.edgeSet.ncard) * (H.labelledCopyCount X : R) := by
  classical
  -- Expand each labelled copy count as a sum of arrow counts and exchange the two sums.
  calc (arrowCount G H F : R)
      = ∑ Y with F ≤ Y ∧ Y ≤ G, (arrowCount G H Y : R) *
          ∑ X with F ≤ X ∧ X ≤ Y, (-1) ^ (X.edgeSet.ncard - F.edgeSet.ncard) := by
        simp_rw [sum_neg_one_pow_ncard_edgeSet_sub_left, mul_ite, mul_one, mul_zero]
        by_cases hF : F ≤ G
        · rw [sum_ite_eq]
          simp [hF]
        · rw [arrowCount_eq_zero_of_not_le hF, Nat.cast_zero]
          refine (sum_eq_zero fun Y hY => ite_eq_right_iff.2 fun h => ?_).symm
          exact absurd (h ▸ (mem_filter.1 hY).2.2) hF
    _ = ∑ X with F ≤ X ∧ X ≤ G, ∑ Y with X ≤ Y ∧ Y ≤ G,
          (arrowCount G H Y : R) * (-1) ^ (X.edgeSet.ncard - F.edgeSet.ncard) := by
        simp_rw [mul_sum]
        refine sum_comm' fun Y X => ?_
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨⟨_, h₂⟩, h₃, h₄⟩ => ⟨⟨h₄, h₂⟩, h₃, h₄.trans h₂⟩,
          fun ⟨⟨h₁, h₂⟩, h₃, _⟩ => ⟨⟨h₃.trans h₁, h₂⟩, h₃, h₁⟩⟩
    _ = _ := by
        refine sum_congr rfl fun X hX => ?_
        rw [← sum_mul, ← Nat.cast_sum, sum_arrowCount_eq_labelledCopyCount H (mem_filter.1 hX).2.2]
        exact ((Commute.neg_one_left _).pow_left _).eq.symm

omit [Fintype V] [DecidableEq V] in
/-- *Nash-Williams' lemma.* If {lean}`H` is edge-hypomorphic but not isomorphic to {lean}`G`, then
for every spanning subgraph {lean}`F` of {lean}`G`, the arrow counts satisfy
$`|G \to G|_F - |G \to H|_F = (-1)^{e(G) - e(F)} \cdot \operatorname{aut}(G)`. -/
theorem IsEdgeHypomorphic.arrowCount_sub_arrowCount [Finite V] {G H F : SimpleGraph V}
    (h : G.IsEdgeHypomorphic H) (hGH : IsEmpty (G ≃g H)) (hF : F ≤ G) :
    (arrowCount G G F : ℤ) - arrowCount G H F =
      (-1) ^ (G.edgeSet.ncard - F.edgeSet.ncard) * Nat.card (G ≃g G) := by
  classical
  have := Fintype.ofFinite V
  rw [arrowCount_eq_sum_labelledCopyCount, arrowCount_eq_sum_labelledCopyCount, ← sum_sub_distrib,
    sum_eq_single_of_mem G (by simp [hF])]
  · -- At `X = G`, the graph `H` has as many edges as `G` and no labelled copy of it.
    rw [labelledCopyCount_self, labelledCopyCount_eq_natCard_iso h.ncard_edgeSet_eq.ge,
      Nat.card_of_isEmpty (α := G ≃g H), Nat.cast_zero, mul_zero, sub_zero]
  · -- At `X < G`, Kelly's lemma for edges makes the two labelled copy counts equal.
    intro X hX hXG
    have hlt : X.edgeSet.ncard < G.edgeSet.ncard :=
      Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.2 ((mem_filter.1 hX).2.2.lt_of_ne hXG))
    rw [h.labelledCopyCount_eq X hlt, sub_self]

/-! ### Nash-Williams' criteria -/

omit [Fintype V] [DecidableEq V] in
/-- *Nash-Williams' first criterion.* If, for some spanning subgraph {lean}`F` of {lean}`G`, every
graph {lean}`H` edge-hypomorphic to {lean}`G` has the arrow count {lean}`arrowCount G H F` of
{lean}`G` itself, then {lean}`G` is edge-reconstructible. -/
theorem isEdgeReconstructible_of_forall_arrowCount_eq [Finite V] {G F : SimpleGraph V} (hF : F ≤ G)
    (h : ∀ H, G.IsEdgeHypomorphic H → arrowCount G H F = arrowCount G G F) :
    G.IsEdgeReconstructible := by
  refine isEdgeReconstructible_iff.2 fun H hH => not_isEmpty_iff.1 fun hGH => ?_
  have hNW := hH.arrowCount_sub_arrowCount hGH hF
  rw [h H hH, sub_self] at hNW
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (Nat.cast_ne_zero.2 (natCard_iso_self_pos G).ne') hNW.symm

omit [DecidableEq V] in
/-- If {lean}`H` is edge-hypomorphic but not isomorphic to {lean}`G`, then for every spanning
subgraph {lean}`F` of {lean}`G` with $`k = e(G) - e(F)`,
$`2^k \cdot \operatorname{aut}(G) \le 2 \cdot |F \to G|`. By Nash-Williams' lemma,
$`\operatorname{arrowCount}(G, G, X) \ge \operatorname{aut}(G)` for each of the $`2^{k - 1}` graphs
$`F \le X \le G` with $`e(G) - e(X)` even, and the arrow counts over $`F \le X \le G` sum to
{lean}`G.labelledCopyCount F`. -/
private theorem IsEdgeHypomorphic.two_pow_mul_le {G H F : SimpleGraph V}
    (hH : G.IsEdgeHypomorphic H) (hGH : IsEmpty (G ≃g H)) (hF : F ≤ G) (hFG : F ≠ G) :
    (2 ^ (G.edgeSet.ncard - F.edgeSet.ncard) * Nat.card (G ≃g G) : ℤ) ≤
      2 * G.labelledCopyCount F := by
  classical
  -- There are `2 ^ k` graphs `F ≤ X ≤ G`, and their signs `(-1) ^ (e(G) - e(X))` cancel.
  have hcard : ∑ X with F ≤ X ∧ X ≤ G, (1 : ℤ) = 2 ^ (G.edgeSet.ncard - F.edgeSet.ncard) := by
    rw [sum_filter_le_le_eq_sum_Icc_edgeFinset F G fun _ => (1 : ℤ), sum_const, nsmul_one,
      card_Icc_finset (edgeFinset_mono hF), ← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
      coe_edgeFinset, coe_edgeFinset, Nat.cast_pow, Nat.cast_ofNat]
  have hsign : ∑ X with F ≤ X ∧ X ≤ G, (-1 : ℤ) ^ (G.edgeSet.ncard - X.edgeSet.ncard) = 0 := by
    rw [sum_neg_one_pow_ncard_edgeSet_sub_right]
    exact ite_eq_right_iff.2 fun h => absurd h hFG
  calc (2 ^ (G.edgeSet.ncard - F.edgeSet.ncard) * Nat.card (G ≃g G) : ℤ)
      = ∑ X with F ≤ X ∧ X ≤ G,
          (1 + (-1) ^ (G.edgeSet.ncard - X.edgeSet.ncard)) * (Nat.card (G ≃g G) : ℤ) := by
        rw [← sum_mul, sum_add_distrib, hcard, hsign, add_zero]
    _ ≤ ∑ X with F ≤ X ∧ X ≤ G, 2 * (arrowCount G G X : ℤ) := by
        refine sum_le_sum fun X hX => ?_
        have hNW := hH.arrowCount_sub_arrowCount hGH (mem_filter.1 hX).2.2
        rcases neg_one_pow_eq_or ℤ (G.edgeSet.ncard - X.edgeSet.ncard) with hs | hs <;>
          rw [hs] at hNW ⊢ <;> omega
    _ = 2 * G.labelledCopyCount F := by
        rw [← mul_sum, ← Nat.cast_sum, sum_arrowCount_eq_labelledCopyCount G hF]

omit [DecidableEq V] in
/-- *Nash-Williams' second criterion.* If, for some spanning subgraph {lean}`F` of {lean}`G`, the
labelled copy count $`|F \to G|` satisfies
$`2 \cdot |F \to G| < 2^{e(G) - e(F)} \cdot \operatorname{aut}(G)`, then {lean}`G` is
edge-reconstructible. -/
theorem isEdgeReconstructible_of_two_mul_labelledCopyCount_lt {G F : SimpleGraph V} (hF : F ≤ G)
    (h : 2 * G.labelledCopyCount F < 2 ^ (G.edgeSet.ncard - F.edgeSet.ncard) * Nat.card (G ≃g G)) :
    G.IsEdgeReconstructible := by
  classical
  refine isEdgeReconstructible_iff.2 fun H hH => not_isEmpty_iff.1 fun hGH => ?_
  obtain rfl | hFG := eq_or_ne F G
  · rw [Nat.sub_self, pow_zero, one_mul, labelledCopyCount_self] at h
    omega
  · have := hH.two_pow_mul_le hGH hF hFG
    exact_mod_cast this.not_gt (by exact_mod_cast h)

end SimpleGraph
