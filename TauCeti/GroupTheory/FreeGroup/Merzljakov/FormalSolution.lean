/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.GroupTheory.FreeGroup.Merzljakov.Basic
public import TauCeti.GroupTheory.FreeGroup.Merzljakov.Block.Insertion
public import TauCeti.Logic.ForallExistsAlt
import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.GroupTheory.FreeGroup.Merzljakov.Block.InsertAll
import scripts.DocRoles

set_option doc.verso true

/-!
# Merzljakov's theorem for a single equation over a free group

Let $`w` be an element of {forward_lean}`FreeGroup ((Fin k ⊕ Fin k) ⊕ A)`, viewed as the left-hand
side of an equation $`w(x_0, \ldots, x_{k-1}, y_0, \ldots, y_{k-1}) = 1` with constants in
{forward_lean}`FreeGroup A`, universally quantified variables $`x_i` given by
{forward_lean}`(Sum.inl (Sum.inl i) : (Fin k ⊕ Fin k) ⊕ A)`, and existentially quantified variables
$`y_i` given by {forward_lean}`(Sum.inl (Sum.inr i) : (Fin k ⊕ Fin k) ⊕ A)`. A _formal solution_
assigns to each $`y_i` an element of the subgroup of {forward_lean}`FreeGroup (Fin k ⊕ A)` generated
by the constants $`A` and the variables $`x_0, \ldots, x_i` such that substituting $`y_i` for the
existential variables makes $`w` trivial in {forward_lean}`FreeGroup (Fin k ⊕ A)`.

*Merzljakov's theorem* states that over an alphabet $`A` with at least two distinct letters, the
positive sentence $`\forall x_0 \exists y_0 \ldots \forall x_{k-1} \exists y_{k-1}\, (w(x, y) = 1)`
holds in {forward_lean}`FreeGroup A` if and only if the equation has a formal solution.

## Proof outline

Suppose $`f` is a tuple of Skolem functions for the sentence over {forward_lean}`FreeGroup A` and
$`a \ne b` are distinct letters of $`A`. Representing $`w` by a word $`W` of length $`L`, choose a
Merzljakov tuple of exponent lists $`\operatorname{ms}(i)` of length $`L^2 + 1` with respect to $`f`
({name}`FreeGroup.exists_isMerzljakovTuple`). Substituting the Merzljakov words $`g(i)` for $`x_i`
and the reduced words of the witnesses $`h(j) = f(g)(j)` for $`y_j` turns $`W` into $`L` reduced
words whose product is trivial in {forward_lean}`FreeGroup A`. By
{name}`TauCeti.exists_cancellationPieces`, these $`L` words factor into cancellation pieces so that
each factorisation has length at most $`L - 1`. Across all $`L` factorisations there are fewer than
$`L^2 + 1` cut points, so {name}`FreeGroup.exists_mem_forall_isUnsplit_merzljakovBlock` selects an
exponent $`m i \in ms i` for each $`i` whose block $`b a^{m i} b` and inverse block are unsplit in
every factorisation.

Inserting every $`x_i` into the blocks $`b a^{m i} b` ({name}`FreeGroup.blockInsertAll`) commutes
with concatenation along the cancellation pieces, so the resulting words still multiply to $`1` in
{forward_lean}`FreeGroup (Fin k ⊕ A)` ({name}`FreeGroup.exists_lift_mk_blockInsertAll_eq_one`). On
$`g(i)` only the insertion of $`x_i` acts, decomposing the result as $`u_i x_i v_i` with
$`u_i, v_i \in \operatorname{FreeGroup}(A)`; in $`h(j)` the blocks of the variables $`x_t` with
$`t > j` do not occur by the Merzljakov tuple condition, so only $`x_0, \ldots, x_j` are inserted.
Applying the endomorphism sending $`x_i` to $`u_i^{-1} x_i v_i^{-1}` and fixing $`A` produces the
required formal solution ({name}`FreeGroup.lift_eq_one_of_translate`). These steps, shared with the
form of the theorem for one block of quantifiers, are in
{module}`TauCeti.GroupTheory.FreeGroup.Merzljakov.Block.InsertAll`.

Compared with Kharlampovich–Myasnikov (§4.4), which selects "marked" occurrences of blocks via a
solution table over a finite alphabet, this proof replaces all occurrences of an unsplit block using
{name}`List.IsUnsplit` and {name}`TauCeti.CancellationPieces`, and requires no finiteness hypothesis
on $`A`. The group-independent formulation for
{name (scope := "TauCeti.GroupTheory.GroupAlgGeom.FormalSolution")}`TauCeti.GroupAlgGeom.IsFormalSolution`
over an arbitrary nonabelian free group $`G` (for finite systems, and for arbitrary systems when
$`G` is equationally Noetherian over itself—in particular when $`G` is countable) is proved in
{module -checked}`TauCeti.GroupTheory.GroupAlgGeom.FormalSolution`.

## Main results

* {forward}`FreeGroup.forallExistsAlt_of_formalSolution`: a formal solution witnesses the sentence
  in every group receiving the generators $`A`.
* {forward}`FreeGroup.exists_formalSolution_of_skolem`: Merzljakov's theorem from explicit Skolem
  functions and two distinct letters $`a \ne b` of $`A`.
* {forward}`FreeGroup.exists_formalSolution_of_forallExistsAlt`,
  {forward}`FreeGroup.forallExistsAlt_lift_eq_one_iff`: Merzljakov's equivalence over a nontrivial
  alphabet {forward_lean}`[Nontrivial A]`.
* {forward}`FreeGroup.forallExistsAlt_and_not_exists_formalSolution_of_isEmpty`,
  {forward}`FreeGroup.forallExistsAlt_and_not_exists_formalSolution_commutator_of_subsingleton`:
  sharpness of {forward_lean}`[Nontrivial A]` in ranks $`0` and $`1`.

## References

* Yu. I. Merzljakov, _Positive formulae on free groups_, Algebra i Logika 5 (1966), 25–42.
* G. S. Makanin, _Decidability of the universal and positive theories of a free group_,
  Math. USSR Izv. 25 (1985), §4, Lemma 5.
* O. Kharlampovich, A. Myasnikov, _Implicit function theorem over free groups_, J. Algebra 290
  (2005), 1–203, §4.4, Merzljakov's Theorem.
-/

public section

namespace FreeGroup

open List

section Sufficiency

variable {A H : Type*} [Group H] {k : ℕ}

/-- A formal solution of $`w(x, y) = 1` over {lean}`FreeGroup A` makes the positive sentence
$`\forall x_0 \exists y_0 \ldots \forall x_{k-1} \exists y_{k-1}\, (w(x, y) = 1)` hold in every
group {lean}`H` under any interpretation $`c : A \to H` of the constants. -/
theorem forallExistsAlt_of_formalSolution (c : A → H) (w : FreeGroup ((Fin k ⊕ Fin k) ⊕ A))
    {y : Fin k → FreeGroup (Fin k ⊕ A)}
    (hy : ∀ i, y i ∈ Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic i))
    (hw : lift (Sum.elim (Sum.elim (of ∘ Sum.inl) y) (of ∘ Sum.inr)) w = 1) :
    TauCeti.ForallExistsAlt k fun x z : Fin k → H ↦
      lift (Sum.elim (Sum.elim x z) c) w = 1 := by
  let f : (Fin k → H) → Fin k → H := fun x i ↦ lift (Sum.elim x c) (y i)
  refine TauCeti.forallExistsAlt_of_skolem f (fun i x x' hxx' ↦ ?_) (fun x ↦ ?_)
  · refine MonoidHom.eqOn_closure ?_ (hy i)
    rintro _ (⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
    · simp
    · simp [hxx' j hj]
  · have hcomp : (lift (Sum.elim x c)).comp
        (lift (Sum.elim (Sum.elim (of ∘ Sum.inl) y) (of ∘ Sum.inr))) =
        lift (Sum.elim (Sum.elim x (f x)) c) := by
      ext z
      rcases z with (i | j) | a <;> simp [f]
    rw [← hcomp, MonoidHom.comp_apply, hw, _root_.map_one]

end Sufficiency

section MerzljakovTuple

variable {A : Type*} [DecidableEq A] {k : ℕ} {a b : A} {m : Fin k → ℕ}

/-- After the insertion of all the variables, the reduced word of the witness {lean}`h j` of a
Merzljakov tuple involves only the variables $`x_0, \ldots, x_j`: the blocks of the later variables
do not occur in it. -/
private theorem mk_blockInsertAll_toWord_mem_closure {ms : Fin k → List ℕ}
    {h : Fin k → FreeGroup A} (hms : IsMerzljakovTuple a b ms h) (hm : ∀ i, m i ∈ ms i)
    (j : Fin k) :
    mk (blockInsertAll a b m (finRange k) (((h j).toWord).map (Prod.map Sum.inr id))) ∈
      Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic j) := by
  rw [← blockInsertAll_filter_map (· ≤ j) fun t _ ht ↦ by
    have hjt : j < t := by simpa using ht
    exact ⟨hms.not_isInfix_toWord hjt (hm t), hms.not_invRev_isInfix_toWord hjt (hm t)⟩]
  have himg : of '' (Set.range (Sum.inr : A → Fin k ⊕ A) ∪ Sum.inl '' Set.Iic j) =
      Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic j := by
    simp [Set.image_union, Set.image_image, Set.range_comp]
  rw [← lift_of_apply (mk _), ← himg]
  refine lift_mk_mem_closure_image of fun c hc ↦ ?_
  rcases mem_or_exists_of_mem_blockInsertAll hc with hc | ⟨t, ht, htc⟩
  · obtain ⟨e, -, rfl⟩ := mem_map.1 hc
    exact .inl ⟨e.1, rfl⟩
  · exact .inr ⟨t, by simpa using (mem_filter.1 ht).2, htc.symm⟩

end MerzljakovTuple

/-- Given a solution $`(x_0, y_0)` of $`w(x, y) = 1` in {lean}`FreeGroup (Fin k ⊕ A)` where each
$`x_0 i` is a two-sided translate $`u(i) \cdot x_i \cdot v(i)` of $`x_i` by constants in
{lean}`FreeGroup A` and each $`y_0 j` lies in the subgroup generated by the constants and
$`x_0, \ldots, x_j`, the endomorphism $`x_i \mapsto u(i)^{-1} \cdot x_i \cdot v(i)^{-1}` produces a
formal solution. -/
private theorem exists_formalSolution_of_mul_of_mul {A : Type*} {k : ℕ}
    (w : FreeGroup ((Fin k ⊕ Fin k) ⊕ A)) {y₀ : Fin k → FreeGroup (Fin k ⊕ A)}
    {u v : Fin k → FreeGroup A}
    (hy₀ : ∀ j, y₀ j ∈ Subgroup.closure
      (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic j))
    (hw : lift (Sum.elim (Sum.elim (fun i ↦ map Sum.inr (u i) * of (Sum.inl i) * map Sum.inr (v i))
      y₀) (of ∘ Sum.inr)) w = 1) :
    ∃ y : Fin k → FreeGroup (Fin k ⊕ A),
      (∀ i, y i ∈ Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic i)) ∧
      lift (Sum.elim (Sum.elim (of ∘ Sum.inl) y) (of ∘ Sum.inr)) w = 1 := by
  let K (j : Fin k) : Subgroup (FreeGroup (Fin k ⊕ A)) :=
    Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic j)
  let ψ : FreeGroup (Fin k ⊕ A) →* FreeGroup (Fin k ⊕ A) :=
    lift (Sum.elim (fun i ↦ (map Sum.inr (u i))⁻¹ * of (Sum.inl i) * (map Sum.inr (v i))⁻¹)
      (of ∘ Sum.inr))
  have hinr_mem (j : Fin k) (q : FreeGroup A) : map Sum.inr q ∈ K j := by
    rw [map_eq_lift]
    exact range_lift_le
      (Set.range_subset_iff.2 fun c ↦ Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)) ⟨q, rfl⟩
  refine ⟨fun j ↦ ψ (y₀ j), fun j ↦ ?_, lift_eq_one_of_translate w hw⟩
  refine (Subgroup.closure_le (K := (K j).comap ψ)).2 ?_ (hy₀ j)
  rintro _ (⟨c, rfl⟩ | ⟨t, htj, rfl⟩)
  · simp only [SetLike.mem_coe, Subgroup.mem_comap, Function.comp_apply, ψ, lift_apply_of,
      Sum.elim_inr]
    exact Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)
  · simp only [SetLike.mem_coe, Subgroup.mem_comap, Function.comp_apply, ψ, lift_apply_of,
      Sum.elim_inl]
    exact mul_mem (mul_mem (inv_mem (hinr_mem j (u t)))
      (Subgroup.subset_closure (Or.inr ⟨t, htj, rfl⟩))) (inv_mem (hinr_mem j (v t)))

/-- *Merzljakov's theorem* (Skolem-function form): if $`a \ne b` are two distinct letters of
{lean}`A` and {lean}`f` is a tuple of Skolem functions respecting the order of the quantifiers such
that $`w(x, f(x)) = 1` holds in {lean}`FreeGroup A` for all $`x`, then $`w(x, y) = 1` has a formal
solution in {lean}`FreeGroup (Fin k ⊕ A)`. -/
theorem exists_formalSolution_of_skolem {A : Type*} {k : ℕ} {a b : A} (hab : a ≠ b)
    (w : FreeGroup ((Fin k ⊕ Fin k) ⊕ A))
    (f : (Fin k → FreeGroup A) → Fin k → FreeGroup A)
    (hf : ∀ i x x', (∀ j ≤ i, x j = x' j) → f x i = f x' i)
    (hw : ∀ x, lift (Sum.elim (Sum.elim x (f x)) of) w = 1) :
    ∃ y : Fin k → FreeGroup (Fin k ⊕ A),
      (∀ i, y i ∈ Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic i)) ∧
      lift (Sum.elim (Sum.elim (of ∘ Sum.inl) y) (of ∘ Sum.inr)) w = 1 := by
  classical
  obtain ⟨W, rfl⟩ : ∃ W, mk W = w := ⟨w.toWord, mk_toWord⟩
  obtain ⟨ms, hlen, hms⟩ := exists_isMerzljakovTuple a b (W.length * W.length + 1) f hf
  -- substitute the Merzljakov words `g i` and the witnesses `f g`, and insert the variables
  let g (i : Fin k) : FreeGroup A := mk (merzljakovWord a b (ms i))
  let U : (Fin k ⊕ Fin k) ⊕ A → List (A × Bool) :=
    Sum.elim (Sum.elim (fun i ↦ merzljakovWord a b (ms i)) fun j ↦ (f g j).toWord)
      fun c ↦ [(c, true)]
  have hU : (fun z ↦ mk (U z)) = Sum.elim (Sum.elim g (f g)) of := by
    ext ((i | j) | c) <;> simp [U, g, of, mk_toWord]
  obtain ⟨m, hm, hU'⟩ := exists_lift_mk_blockInsertAll_eq_one hab (U := U)
    (fun ⟨z, _⟩ _ ↦ by
      rcases z with (i | j) | c <;> simp [U, isReduced_merzljakovWord, isReduced_toWord])
    (hU ▸ hw g) hms.nodup (fun i ↦ by rw [hlen i]; lia) (finRange k)
  -- the inserted Merzljakov word of `x_i` is `u i * x_i * v i`
  choose u v _ huv using exists_mk_blockInsertAll_merzljakovWord hab hms.nodup hm
    fun i _ i' _ _ hn hn' ↦ by_contra fun hne ↦ hms.disjoint_of_ne hne hn hn'
  have hU'_eq : (fun z ↦ mk (blockInsertAll a b m (finRange k) ((U z).map (Prod.map Sum.inr id))))
      = Sum.elim (Sum.elim (fun i ↦ map Sum.inr (u i) * of (Sum.inl i) * map Sum.inr (v i))
        fun j ↦ mk (blockInsertAll a b m (finRange k) ((U (Sum.inl (Sum.inr j))).map
          (Prod.map Sum.inr id)))) (of ∘ Sum.inr) := by
    ext ((i | j) | c)
    · exact huv i (mem_finRange i)
    · rfl
    · simp [U, of]
  exact exists_formalSolution_of_mul_of_mul (mk W) (mk_blockInsertAll_toWord_mem_closure hms hm)
    (hU'_eq ▸ hU')

/-- *Merzljakov's theorem*: over an alphabet {lean}`A` with at least two letters, if the positive
sentence $`\forall x_0 \exists y_0 \ldots \forall x_{k-1} \exists y_{k-1}\, (w(x, y) = 1)` holds in
{lean}`FreeGroup A`, then the equation has a formal solution in {lean}`FreeGroup (Fin k ⊕ A)`. -/
theorem exists_formalSolution_of_forallExistsAlt {A : Type*} [Nontrivial A] {k : ℕ}
    (w : FreeGroup ((Fin k ⊕ Fin k) ⊕ A))
    (h : TauCeti.ForallExistsAlt k fun x y : Fin k → FreeGroup A ↦
      lift (Sum.elim (Sum.elim x y) of) w = 1) :
    ∃ y : Fin k → FreeGroup (Fin k ⊕ A),
      (∀ i, y i ∈ Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic i)) ∧
      lift (Sum.elim (Sum.elim (of ∘ Sum.inl) y) (of ∘ Sum.inr)) w = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  obtain ⟨f, hf, hw⟩ := h.exists_skolem
  exact exists_formalSolution_of_skolem hab w f hf hw

/-- *Merzljakov's theorem* (equivalence): over an alphabet {lean}`A` with at least two letters, the
positive sentence $`\forall x_0 \exists y_0 \ldots \forall x_{k-1} \exists y_{k-1}\, (w(x, y) = 1)`
holds in {lean}`FreeGroup A` if and only if the equation has a formal solution in
{lean}`FreeGroup (Fin k ⊕ A)`. -/
theorem forallExistsAlt_lift_eq_one_iff {A : Type*} [Nontrivial A] {k : ℕ}
    (w : FreeGroup ((Fin k ⊕ Fin k) ⊕ A)) :
    (TauCeti.ForallExistsAlt k fun x y : Fin k → FreeGroup A ↦
        lift (Sum.elim (Sum.elim x y) of) w = 1) ↔
      ∃ y : Fin k → FreeGroup (Fin k ⊕ A),
        (∀ i, y i ∈ Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic i)) ∧
        lift (Sum.elim (Sum.elim (of ∘ Sum.inl) y) (of ∘ Sum.inr)) w = 1 :=
  ⟨exists_formalSolution_of_forallExistsAlt w,
    fun ⟨_, hy, hw⟩ ↦ forallExistsAlt_of_formalSolution of w hy hw⟩

section BoundaryAndExamples

open scoped commutatorElement

/-- Over an empty alphabet (rank $`0`), Merzljakov's theorem fails:
$`\forall x_0 \exists y_0\, (x_0 = 1)` holds in the trivial group {lean}`FreeGroup A`, yet
$`x_0 = 1` has no formal solution in {lean}`FreeGroup (Fin 1 ⊕ A)`. -/
theorem forallExistsAlt_and_not_exists_formalSolution_of_isEmpty {A : Type*} [IsEmpty A] :
    (TauCeti.ForallExistsAlt 1 fun x y : Fin 1 → FreeGroup A ↦
        lift (Sum.elim (Sum.elim x y) of) (of (Sum.inl (Sum.inl (0 : Fin 1)))) = 1) ∧
      ¬ ∃ y : Fin 1 → FreeGroup (Fin 1 ⊕ A),
        (∀ i, y i ∈ Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic i)) ∧
        lift (Sum.elim (Sum.elim (of ∘ Sum.inl) y) (of ∘ Sum.inr))
          (of (Sum.inl (Sum.inl (0 : Fin 1)))) = 1 := by
  refine ⟨TauCeti.forallExistsAlt_one.2 fun _ ↦ ⟨1, Subsingleton.elim _ _⟩, fun ⟨_, _, hw⟩ ↦ ?_⟩
  simp at hw

/-- Over a one-letter alphabet (rank $`1`), Merzljakov's theorem fails: {lean}`FreeGroup A` is
cyclic and therefore commutative, so $`\forall x_0 \exists y_0\, ([x_0, a] = 1)` holds in
{lean}`FreeGroup A`, yet $`[x_0, a] = 1` has no formal solution in {lean}`FreeGroup (Fin 1 ⊕ A)`. -/
theorem forallExistsAlt_and_not_exists_formalSolution_commutator_of_subsingleton {A : Type*}
    [Subsingleton A] (a : A) :
    (TauCeti.ForallExistsAlt 1 fun x y : Fin 1 → FreeGroup A ↦
        lift (Sum.elim (Sum.elim x y) of)
          ⁅(of (Sum.inl (Sum.inl 0)) : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ A)), of (Sum.inr a)⁆ = 1) ∧
      ¬ ∃ y : Fin 1 → FreeGroup (Fin 1 ⊕ A),
        (∀ i, y i ∈ Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic i)) ∧
        lift (Sum.elim (Sum.elim (of ∘ Sum.inl) y) (of ∘ Sum.inr))
          ⁅(of (Sum.inl (Sum.inl 0)) : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ A)), of (Sum.inr a)⁆ = 1 := by
  have hcommA := isMulCommutative_iff.1 (isMulCommutative_iff_subsingleton.2 ‹Subsingleton A›)
  refine ⟨TauCeti.forallExistsAlt_one.2 fun x ↦ ⟨1, ?_⟩, fun ⟨_, _, hw⟩ ↦ ?_⟩
  · simp [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, hcommA]
  · exact Sum.inl_ne_inr <| eq_of_commute_of_of <|
      commutatorElement_eq_one_iff_commute.1 (by simpa [map_commutatorElement] using hw)

/-- Over a finite alphabet `Fin n` of rank `n ≥ 2`, Skolem functions for a single equation yield a
formal solution in `FreeGroup (Fin k ⊕ Fin n)`. -/
example {n k : ℕ} (hn : 2 ≤ n) (w : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin n))
    (f : (Fin k → FreeGroup (Fin n)) → Fin k → FreeGroup (Fin n))
    (hf : ∀ i x x', (∀ j ≤ i, x j = x' j) → f x i = f x' i)
    (hw : ∀ x, lift (Sum.elim (Sum.elim x (f x)) of) w = 1) :
    ∃ y : Fin k → FreeGroup (Fin k ⊕ Fin n),
      (∀ i, y i ∈ Subgroup.closure (Set.range (of ∘ Sum.inr) ∪ (of ∘ Sum.inl) '' Set.Iic i)) ∧
      lift (Sum.elim (Sum.elim (of ∘ Sum.inl) y) (of ∘ Sum.inr)) w = 1 :=
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  exists_formalSolution_of_skolem hab w f hf hw

end BoundaryAndExamples

end FreeGroup
