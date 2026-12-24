/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
public import TauCeti.Combinatorics.Enumerative.Descent
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.SuccPred.Nat
import TauCeti.Data.Fintype.Sort
import scripts.DocRoles

set_option doc.verso true

/-!
# P-partitions

Let $`P` be a partially ordered set with a labelling $`\gamma : P \to L` in a linear order. A
_$`(P, \gamma)`-partition_ with values in a preorder $`\sigma` is a function $`f : P \to \sigma`
with $`f s \le f t` whenever $`s < t` in $`P`, and $`f s < f t` whenever moreover
$`\gamma t < \gamma s` ({forward}`TauCeti.IsPPartition`). Stanley's labelled posets have an
injective labelling $`\gamma : P \to \mathbb{N}`; the definition only compares labels, so here
$`\gamma` takes values in any linear order.

For a finite $`P`, a _linear extension_ is a bijection
$`w : \operatorname{Fin}(\operatorname{card} P) \simeq P` such that $`w i < w j` in $`P` only if
$`i < j`, that is, such that {name}`Equiv.symm` of $`w` is strictly monotone. Composing with $`w`
turns a function $`f : P \to \sigma` into a word $`f \circ w`, and $`f` is a partition of the chain
$`w 0 < w 1 < \cdots` labelled by $`\gamma` exactly when $`f \circ w` is a
$`(\operatorname{Fin} n, \gamma \circ w)`-partition.

The *fundamental theorem of P-partitions* ({forward}`TauCeti.existsUnique_isPPartition_comp`) says
that, for an injective labelling and values in a linear order, every $`(P, \gamma)`-partition $`f`
is a partition of the chain of exactly one linear extension $`w`: the one listing $`P` in increasing
order of the pairs $`(f s, \gamma s)`, compared lexicographically. Conversely every partition of the
chain of a linear extension is a $`(P, \gamma)`-partition. So the $`(P, \gamma)`-partitions are the
disjoint union, over the linear extensions $`w`, of the partitions of the chain of $`w`
({forward}`TauCeti.setOf_isPPartition_eq_iUnion` and
{forward}`TauCeti.pairwise_disjoint_setOf_isPPartition_comp`). This is the combinatorial core of the
expansion of the P-partition enumerator in fundamental quasisymmetric functions.

Two further facts:

* on a locally finite poset, the strictness conditions need only be imposed on covering pairs
  $`s \lessdot t`, so the $`(P, \gamma)`-partitions depend on $`\gamma` only through the covering
  pairs it labels decreasingly ({forward}`TauCeti.isPPartition_iff_covBy`,
  {forward}`TauCeti.isPPartition_congr_label`); for a chain {forward_lean}`Fin (n + 1)` these are
  the adjacent pairs ({forward}`TauCeti.isPPartition_fin_iff`), so the partitions of the chain
  {forward_lean}`Fin n` labelled by a word $`u` are the monotone maps that increase strictly from
  $`i` to $`i + 1` at each descent $`i` of $`u`, a position with $`u(i + 1) < u(i)`
  ({name}`TauCeti.descentSet`, {forward}`TauCeti.isPPartition_fin_iff_monotone_descentSet`);
* on a disjoint union of posets, with no relations between the two parts, a function is a
  partition exactly when its two restrictions are ({forward}`TauCeti.isPPartition_sumElim_iff`).

## Main definitions

* {forward}`TauCeti.IsPPartition` applied to γ and f: $`f` is a $`(P, \gamma)`-partition.

## Main results

* {forward}`TauCeti.isPPartition_iff_monotone_toLex`: $`f` is a $`(P, \gamma)`-partition exactly
  when $`s \mapsto (f s, \gamma s)` is monotone for the lexicographic order; for an injective
  labelling, strictly monotone ({forward}`TauCeti.isPPartition_iff_strictMono_toLex`).
* {forward}`TauCeti.existsUnique_isPPartition_comp`: the fundamental theorem of P-partitions.
* {forward}`TauCeti.setOf_isPPartition_eq_iUnion`,
  {forward}`TauCeti.pairwise_disjoint_setOf_isPPartition_comp`: the decomposition of the set of
  $`(P, \gamma)`-partitions over the linear extensions, and
  {forward}`TauCeti.sum_filter_isPPartition_eq_sum_comp`, the resulting splitting of finite sums.
* {forward}`TauCeti.isPPartition_orderDual_iff`: the P-partitions of the dual poset.
* {forward}`TauCeti.isPPartition_iff_covBy`, {forward}`TauCeti.isPPartition_congr_label`: only
  covering pairs matter.
* {forward}`TauCeti.isPPartition_fin_iff`: the P-partitions of a labelled chain
  {forward_lean}`Fin (n + 1)`.
* {forward}`TauCeti.isPPartition_fin_iff_monotone_descentSet`: the P-partitions of the chain
  {forward_lean}`Fin n` labelled by a word, through the descent set of the word.

## References

* R. P. Stanley, _Ordered structures and partitions_, Memoirs of the AMS 119 (1972).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 1, §3.15, and Volume 2, §7.19.
* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984), Theorem 1.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, §5.2.
-/

public section

namespace TauCeti

open Function

variable {P L σ : Type*} [PartialOrder P]

/-- A *$`(P, \gamma)`-partition* for a labelling $`\gamma : P \to L` is a function
$`f : P \to \sigma` with $`f s \le f t` whenever $`s < t`, and $`f s < f t` whenever moreover
$`\gamma t < \gamma s`. -/
structure IsPPartition [LT L] [Preorder σ] (γ : P → L) (f : P → σ) : Prop where
  /-- A P-partition is monotone. -/
  monotone : Monotone f
  /-- A P-partition increases strictly along each pair $`s < t` that {lean}`γ` labels decreasingly.
-/
  lt : ∀ ⦃s t⦄, s < t → γ t < γ s → f s < f t

section Basic

variable [LT L] [Preorder σ] {γ : P → L} {f : P → σ}

/-- *Pulling back P-partitions along a strictly monotone map*: if {lean}`f` is a
$`(P, \gamma)`-partition and $`g : Q \to P` is strictly monotone, then $`f \circ g` is a
$`(Q, \gamma \circ g)`-partition. -/
theorem IsPPartition.comp {Q : Type*} [PartialOrder Q] {g : Q → P} (h : IsPPartition γ f)
    (hg : StrictMono g) : IsPPartition (γ ∘ g) (f ∘ g) :=
  ⟨h.monotone.comp hg.monotone, fun _ _ hst hγ => h.lt (hg hst) hγ⟩

/-- *Partitions of a chain give P-partitions*: if $`w : Q \simeq P` is a bijection with
{lean}`w.symm` strictly monotone (for {forward_lean}`Q = Fin n`, a linear extension of {lean}`P`)
and $`f \circ w` is a $`(Q, \gamma \circ w)`-partition, then {lean}`f` is a
$`(P, \gamma)`-partition. -/
theorem IsPPartition.of_comp {Q : Type*} [PartialOrder Q] {w : Q ≃ P} (hw : StrictMono w.symm)
    (h : IsPPartition (γ ∘ w) (f ∘ w)) : IsPPartition γ f := by
  simpa only [comp_assoc, Equiv.self_comp_symm, comp_id] using h.comp hw

/-- *Changing the alphabet along an order embedding*: for an order embedding
$`e : \tau \hookrightarrow o \sigma`, $`e \circ g` is a $`(P, \gamma)`-partition exactly when
{lean}`g` is. -/
theorem isPPartition_comp_iff {τ : Type*} [Preorder τ] (e : τ ↪o σ) {g : P → τ} :
    IsPPartition γ (e ∘ g) ↔ IsPPartition γ g :=
  ⟨fun h => ⟨fun _ _ hst => e.le_iff_le.mp (h.monotone hst),
      fun _ _ hst hγ => e.lt_iff_lt.mp (h.lt hst hγ)⟩,
    fun h => ⟨e.monotone.comp h.monotone, fun _ _ hst hγ => e.strictMono (h.lt hst hγ)⟩⟩

/-- *P-partitions of the dual poset*: reversing the orders of the poset, of the labels and of the
values preserves the P-partitions. So the partitions of the dual poset $`P^{od}`, with the labels
compared in the reversed order, are the order-reversing functions on {lean}`P` that strictly
decrease along the pairs $`s < t` with $`\gamma t < \gamma s`. -/
@[simp]
theorem isPPartition_orderDual_iff :
    IsPPartition (OrderDual.toDual ∘ γ ∘ OrderDual.ofDual : Pᵒᵈ → Lᵒᵈ)
        (OrderDual.toDual ∘ f ∘ OrderDual.ofDual : Pᵒᵈ → σᵒᵈ) ↔
      IsPPartition γ f := by
  have hmono : Monotone (OrderDual.toDual ∘ f ∘ OrderDual.ofDual : Pᵒᵈ → σᵒᵈ) ↔ Monotone f := by
    rw [monotone_toDual_comp_iff, antitone_comp_ofDual_iff]
  refine ⟨fun h => ⟨hmono.mp h.monotone, fun s t hst hγ => ?_⟩,
    fun h => ⟨hmono.mpr h.monotone, fun s t hst hγ => ?_⟩⟩
  · exact OrderDual.toDual_lt_toDual.mp
      (h.lt (OrderDual.toDual_lt_toDual.mpr hst) (OrderDual.toDual_lt_toDual.mpr hγ))
  · exact OrderDual.toDual_lt_toDual.mpr
      (h.lt (OrderDual.ofDual_lt_ofDual.mpr hst) (OrderDual.toDual_lt_toDual.mp hγ))

/-- *P-partitions of a disjoint union*: on the disjoint union $`P \oplus Q` of two posets, with no
relations between the two parts, {lean}`f` is a partition for the labelling {lean}`Sum.elim γ δ`
exactly when its restrictions {lean}`f ∘ Sum.inl` and {lean}`f ∘ Sum.inr` are partitions for
{lean}`γ` and {lean}`δ`. -/
@[simp]
theorem isPPartition_sumElim_iff {Q : Type*} [PartialOrder Q] {δ : Q → L} {f : P ⊕ Q → σ} :
    IsPPartition (Sum.elim γ δ) f ↔
      IsPPartition γ (f ∘ Sum.inl) ∧ IsPPartition δ (f ∘ Sum.inr) := by
  refine ⟨fun h => ⟨h.comp Sum.inl_strictMono, h.comp Sum.inr_strictMono⟩,
    fun ⟨hl, hr⟩ => ⟨?_, ?_⟩⟩
  · rintro (s | s) (t | t) hst
    · exact hl.monotone (Sum.inl_le_inl_iff.mp hst)
    · exact absurd hst Sum.not_inl_le_inr
    · exact absurd hst Sum.not_inr_le_inl
    · exact hr.monotone (Sum.inr_le_inr_iff.mp hst)
  · rintro (s | s) (t | t) hst hγ
    · exact hl.lt (Sum.inl_lt_inl_iff.mp hst) hγ
    · exact absurd hst Sum.not_inl_lt_inr
    · exact absurd hst Sum.not_inr_lt_inl
    · exact hr.lt (Sum.inr_lt_inr_iff.mp hst) hγ

end Basic

section Covering

variable [LinearOrder L] [Preorder σ] {γ : P → L} {f : P → σ}

/-- For a monotone {lean}`f`, the strictness condition of a P-partition propagates along chains of
covering pairs. -/
private theorem lt_of_reflTransGen [LocallyFiniteOrder P] (hf : Monotone f)
    (h : ∀ ⦃s t⦄, s ⋖ t → γ t < γ s → f s < f t) {s t : P}
    (hst : Relation.ReflTransGen (· ⋖ ·) s t) (hγ : γ t < γ s) : f s < f t := by
  induction hst with
  | refl => exact absurd hγ (lt_irrefl _)
  | @tail u t hsu hut ih =>
    rcases lt_or_ge (γ t) (γ u) with htu | hut'
    · exact (hf (le_iff_reflTransGen_covBy.mpr hsu)).trans_lt (h hut htu)
    · exact (ih (hut'.trans_lt hγ)).trans_le (hf hut.le)

/-- *Only covering pairs matter*: on a locally finite poset, {lean}`f` is a $`(P, \gamma)`-partition
exactly when $`f s \le f t` for every covering pair $`s \lessdot t`, with $`f s < f t` when moreover
$`\gamma t < \gamma s`. -/
theorem isPPartition_iff_covBy [LocallyFiniteOrder P] :
    IsPPartition γ f ↔ ∀ ⦃s t⦄, s ⋖ t → f s ≤ f t ∧ (γ t < γ s → f s < f t) :=
  ⟨fun hf _ _ hst => ⟨hf.monotone hst.le, hf.lt hst.lt⟩, fun h =>
    have hmono : Monotone f := (monotone_iff_forall_covBy f).mpr fun _ _ hst => (h hst).1
    ⟨hmono, fun _ _ hst => lt_of_reflTransGen hmono (fun _ _ h' => (h h').2)
      (le_iff_reflTransGen_covBy.mp hst.le)⟩⟩

/-- *The P-partitions depend on the labelling only through its descents along covering pairs*: on a
locally finite poset, if two labellings {lean}`γ` and {lean}`γ'` label the same covering pairs
$`s \lessdot t` decreasingly, then they have the same P-partitions. -/
theorem isPPartition_congr_label [LocallyFiniteOrder P] {L' : Type*} [LinearOrder L']
    {γ' : P → L'} (h : ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s)) :
    IsPPartition γ f ↔ IsPPartition γ' f := by
  simp only [isPPartition_iff_covBy]
  exact forall₂_congr fun s t => forall_congr' fun hst => and_congr_right' (imp_congr_left (h hst))

/-- *P-partitions of a labelled chain through its descent set*: on the chain {lean}`Fin n`,
{lean}`f` is a {lean}`(Fin n, u)`-partition exactly when it is monotone and increases strictly from
$`i` to $`i + 1` at every descent $`i` of the word {lean}`u`. -/
theorem isPPartition_fin_iff_monotone_descentSet {n : ℕ} {u : Fin n → L} {f : Fin n → σ} :
    IsPPartition u f ↔
      Monotone f ∧ ∀ i j : Fin n, (i : ℕ) ∈ descentSet u → (j : ℕ) = i + 1 → f i < f j := by
  refine ⟨fun h => ⟨h.monotone, fun i j hi hij =>
    h.lt (Fin.lt_def.mpr (by omega)) ((mem_descentSet_iff_lt hij).mp hi)⟩, fun ⟨hm, hs⟩ =>
    isPPartition_iff_covBy.mpr fun s t hst => ⟨hm hst.le, fun hγ => ?_⟩⟩
  -- a covering pair of `Fin n` is an adjacent pair `s, s + 1`
  have hst' : (t : ℕ) = s + 1 := (Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hst)).symm
  exact hs s t ((mem_descentSet_iff_lt hst').mpr hγ) hst'

/-- *P-partitions of a labelled chain*: on the chain {lean}`Fin (n + 1)`, {lean}`f` is a
{lean}`(Fin (n + 1), γ)`-partition exactly when
$`f(\operatorname{castSucc}(i)) \le f(\operatorname{succ}(i))` for every
$`i : \operatorname{Fin} n`, with $`f(\operatorname{castSucc}(i)) < f(\operatorname{succ}(i))` when
moreover $`\gamma(\operatorname{succ}(i)) < \gamma(\operatorname{castSucc}(i))`. -/
theorem isPPartition_fin_iff {n : ℕ} {γ : Fin (n + 1) → L} {f : Fin (n + 1) → σ} :
    IsPPartition γ f ↔
      ∀ i : Fin n,
        f i.castSucc ≤ f i.succ ∧ (γ i.succ < γ i.castSucc → f i.castSucc < f i.succ) := by
  rw [isPPartition_fin_iff_monotone_descentSet, Fin.monotone_iff_le_succ]
  have hsucc (k : Fin n) : (k.succ : ℕ) = k.castSucc + 1 := by simp
  refine ⟨fun ⟨hm, hs⟩ k => ⟨hm k, fun hγ => hs _ _ ((mem_descentSet_iff_lt (hsucc k)).mpr hγ)
    (hsucc k)⟩, fun h => ⟨fun k => (h k).1, fun i j hi hij => ?_⟩⟩
  -- an adjacent pair of `Fin (n + 1)` is a pair `k.castSucc, k.succ`
  obtain ⟨k, rfl⟩ : ∃ k : Fin n, k.castSucc = i := ⟨⟨i, by have := j.isLt; omega⟩, rfl⟩
  obtain rfl : k.succ = j := Fin.ext (by rw [hij, hsucc])
  exact (h k).2 ((mem_descentSet_iff_lt (hsucc k)).mp hi)

end Covering

section Fundamental

variable [LinearOrder L] {γ : P → L}

/-- *P-partitions as lexicographically monotone maps*: for values in a partial order, {lean}`f` is a
$`(P, \gamma)`-partition exactly when $`s \mapsto (f s, \gamma s)` is monotone for the lexicographic
order. -/
theorem isPPartition_iff_monotone_toLex [PartialOrder σ] {f : P → σ} :
    IsPPartition γ f ↔ Monotone fun s => toLex (f s, γ s) := by
  simp only [monotone_iff_forall_lt (α := P), Prod.Lex.toLex_le_toLex']
  refine ⟨fun hf s t hst => ⟨hf.monotone hst.le, fun heq => not_lt.mp fun hγ =>
      (hf.lt hst hγ).ne heq⟩,
    fun h => ⟨monotone_iff_forall_lt.mpr fun s t hst => (h hst).1, fun s t hst hγ =>
      (h hst).1.lt_of_ne fun heq => ((h hst).2 heq).not_gt hγ⟩⟩

/-- *P-partitions as lexicographically increasing maps*: for an injective labelling {lean}`γ` and
values in a partial order, {lean}`f` is a $`(P, \gamma)`-partition exactly when
$`s \mapsto (f s, \gamma s)` is strictly monotone for the lexicographic order. -/
theorem isPPartition_iff_strictMono_toLex [PartialOrder σ] (hγ : Injective γ) {f : P → σ} :
    IsPPartition γ f ↔ StrictMono fun s => toLex (f s, γ s) :=
  isPPartition_iff_monotone_toLex.trans ⟨fun h => h.strictMono_of_injective fun _ _ hst =>
    hγ (congrArg (fun x => (ofLex x).2) hst), StrictMono.monotone⟩

variable [Fintype P] [LinearOrder σ]

/-- *The fundamental theorem of P-partitions*: for an injective labelling {lean}`γ` and values in a
linear order, a $`(P, \gamma)`-partition {lean}`f` is a partition of the chain of exactly one linear
extension $`w` of {lean}`P`, that is, $`f \circ w` is a
$`(\operatorname{Fin} n, \gamma \circ w)`-partition for exactly one bijection
$`w : \operatorname{Fin} n \simeq P` with {name}`Equiv.symm` of $`w` strictly monotone, where $`n`
is {lean}`Fintype.card P`. -/
theorem existsUnique_isPPartition_comp (hγ : Injective γ) {f : P → σ} (hf : IsPPartition γ f) :
    ∃! w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm},
      IsPPartition (γ ∘ w.val) (f ∘ w.val) := by
  classical
  -- `f ∘ w` is a partition of the chain of `w` exactly when `w` lists `P` in increasing order
  -- of the injective key `s ↦ (f s, γ s)`; there is exactly one such listing, obtained by
  -- sorting the key along a fixed bijection `b : Fin n ≃ P`.
  let key : P → σ ×ₗ L := fun s => toLex (f s, γ s)
  have hkey : Injective key := fun s t h => hγ (congrArg (fun x => (ofLex x).2) h)
  -- `StrictMono (key ∘ w)` unfolds to the right side of `isPPartition_iff_strictMono_toLex` for
  -- the chain `Fin n` labelled by `γ ∘ w`.
  have hcomp (w : Fin (Fintype.card P) ≃ P) :
      IsPPartition (γ ∘ w) (f ∘ w) ↔ StrictMono (key ∘ w) :=
    isPPartition_iff_strictMono_toLex (hγ.comp w.injective)
  let b := (Fintype.equivFin P).symm
  obtain ⟨p, hp, hpu⟩ := Equiv.Perm.existsUnique_strictMono_comp (hkey.comp b.injective)
  have hw₀ : StrictMono (key ∘ p.trans b) := by
    simpa only [Equiv.coe_trans, comp_assoc] using hp
  refine ⟨⟨p.trans b, fun s t hst => hw₀.lt_iff_lt.mp ?_⟩, (hcomp _).mpr hw₀, fun w hw => ?_⟩
  · simpa only [comp_apply, Equiv.apply_symm_apply] using
      (isPPartition_iff_strictMono_toLex hγ).mp hf |>.imp hst
  · have hq : w.val.trans b.symm = p := hpu _ <| by
      simpa only [Equiv.coe_trans, comp_assoc, ← comp_assoc b, Equiv.self_comp_symm, id_comp]
        using (hcomp w.val).mp hw
    exact Subtype.ext <| by
      simp only [← hq, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]

/-- *The $`(P, \gamma)`-partitions are the union of the partitions of the chains of the linear
extensions*: for an injective labelling and values in a linear order, $`f` is a
$`(P, \gamma)`-partition exactly when $`f \circ w` is a
$`(\operatorname{Fin} n, \gamma \circ w)`-partition for some linear extension $`w`. The union is
disjoint, by {forward}`TauCeti.pairwise_disjoint_setOf_isPPartition_comp`. -/
theorem setOf_isPPartition_eq_iUnion (hγ : Injective γ) :
    {f : P → σ | IsPPartition γ f} =
      ⋃ w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm},
        {f : P → σ | IsPPartition (γ ∘ w.val) (f ∘ w.val)} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun hf => (existsUnique_isPPartition_comp hγ hf).exists,
    fun ⟨w, hw⟩ => hw.of_comp w.property⟩

/-- *The partitions of the chains of distinct linear extensions are disjoint*: for an injective
labelling and values in a linear order, no function is a partition of the chains of two distinct
linear extensions. -/
theorem pairwise_disjoint_setOf_isPPartition_comp (hγ : Injective γ) :
    Pairwise (Disjoint on fun w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm} =>
      {f : P → σ | IsPPartition (γ ∘ w.val) (f ∘ w.val)}) :=
  fun w _ hne => Set.disjoint_left.mpr fun _ hw hw' =>
    hne ((existsUnique_isPPartition_comp hγ (IsPPartition.of_comp w.property hw)).unique hw hw')

open Classical in
/-- *Splitting a sum over P-partitions by linear extension*: for an injective labelling and values
in a linear order, a sum over the $`(P, \gamma)`-partitions in a finite set {lean}`s` of functions
is the sum, over the linear extensions $`w` of {lean}`P`, of the sums over the functions $`f \in s`
with $`f \circ w` a $`(\operatorname{Fin} n, \gamma \circ w)`-partition. -/
theorem sum_filter_isPPartition_eq_sum_comp {M : Type*} [AddCommMonoid M] (hγ : Injective γ)
    (s : Finset (P → σ)) (g : (P → σ) → M) :
    ∑ f ∈ s with IsPPartition γ f, g f =
      ∑ w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm},
        ∑ f ∈ s with IsPPartition (γ ∘ w.val) (f ∘ w.val), g f := by
  have hdisj : ((Finset.univ : Finset {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm}) :
      Set _).PairwiseDisjoint fun w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm} =>
        {f ∈ s | IsPPartition (γ ∘ w.val) (f ∘ w.val)} :=
    fun w _ w' _ hne => Finset.disjoint_left.mpr fun f hf hf' =>
      Set.disjoint_left.mp (pairwise_disjoint_setOf_isPPartition_comp (σ := σ) hγ hne)
        (Set.mem_ofPred.mpr (Finset.mem_filter.mp hf).2)
        (Set.mem_ofPred.mpr (Finset.mem_filter.mp hf').2)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  have := Set.ext_iff.mp (setOf_isPPartition_eq_iUnion (σ := σ) hγ) f
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at this
  simp [this]

end Fundamental

end TauCeti
