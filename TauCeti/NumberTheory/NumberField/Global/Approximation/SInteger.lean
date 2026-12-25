/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Simultaneous approximation by $`S`-integers

Let $`K` be a number field and $`S` a finite set of finite places of $`K`. Given an element
$`\gamma v` of $`K` for each place $`v` in $`S` and for each infinite place, some $`\xi \in K` is
integral at every finite place outside $`S`, satisfies $`|\xi + \gamma v|_v \le 1` at every
$`v \in S`, and satisfies $`|\xi + \gamma v|_v \le A` at every infinite place, where $`A` depends on
$`K` alone and not on $`S` or on the $`\gamma v`
({forward}`NumberField.exists_forall_apply_add_le`). Thus $`-\gamma` is approximated by a single
$`S`-integer at the places of $`S` and at the infinite places at once, with a uniform loss at the
infinite places.

This is the approximation step in the proof of Evertse's lemma (Bombieri–Gubler, Lemma 7.5.29),
where a basis is corrected by $`S`-integral multiples of earlier vectors; the constant is uniform
in $`S` and in the targets because the lemma is applied to forms which change with a parameter.

The proof has two halves.
* At the finite places, {forward}`NumberField.exists_forall_finitePlace_apply_add_le_one` is strong
  approximation for the finite adeles,
  {name}`IsDedekindDomain.FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers`,
  applied to the finite adele with component $`-\gamma v` at the places of $`S` and $`0` elsewhere.
* At the infinite places, {forward}`NumberField.exists_integer_forall_infinitePlace_add_le`
  translates by an algebraic integer $`\omega`, which changes no finite condition, so that the
  vector of the $`\omega + \gamma v` lands in the fundamental domain of the Minkowski lattice of
  $`\mathcal{O} K`. The constant is the sum of the norms of the embedded integral basis
  {name}`NumberField.mixedEmbedding.latticeBasis` $`K`.

## Main results

* {forward}`NumberField.exists_forall_finitePlace_apply_add_le_one`: an element of $`K` integral
  outside $`S` and within $`1` of $`-\gamma v` at every place of $`S`.
* {forward}`NumberField.exists_integer_forall_infinitePlace_add_le`: an algebraic integer within
  $`\sum_i \|b_i\|`, where $`b` is {name}`NumberField.mixedEmbedding.latticeBasis` $`K`, of
  $`-\gamma v` at every infinite place.
* {forward}`NumberField.exists_forall_apply_add_le`: the two combined, with a constant chosen before
  $`S` and the targets.

## References

* J.-H. Evertse, _An improvement of the quantitative Subspace theorem_, Compositio Math. 101
  (1996), 225–311.
* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press, 2006,
  Lemma 7.5.29.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- *Approximation at finitely many finite places by an element integral elsewhere.* For a finite
set {lean}`S` of finite places and targets $`\gamma v \in K`, some $`\xi \in K` is integral at every
finite place outside {lean}`S` and satisfies $`|\xi + \gamma v|_v \le 1` at every place $`v` of
{lean}`S`. -/
theorem exists_forall_finitePlace_apply_add_le_one (S : Finset (FinitePlace K))
    (γ : FinitePlace K → K) :
    ∃ ξ : K, (∀ v : FinitePlace K, v ∉ S → v ξ ≤ 1) ∧ ∀ v ∈ S, v (ξ + γ v) ≤ 1 := by
  classical
  have hfin : {w : HeightOneSpectrum (𝓞 K) | FinitePlace.mk w ∈ S}.Finite :=
    S.finite_toSet.preimage fun _ _ _ _ h ↦ FinitePlace.mk_eq_iff.mp h
  -- The finite adele with component `-γ v` at the places of `S` and `0` elsewhere.
  let a : FiniteAdeleRing (𝓞 K) K := RestrictedProduct.mk
    (fun w ↦ if FinitePlace.mk w ∈ S then
      algebraMap K (w.adicCompletion K) (-γ (FinitePlace.mk w)) else 0)
    (by
      filter_upwards [hfin.compl_mem_cofinite] with w hw
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hw
      simp only [hw, ite_false]
      exact zero_mem _)
  have ha (w : HeightOneSpectrum (𝓞 K)) : a w = if FinitePlace.mk w ∈ S then
      algebraMap K (w.adicCompletion K) (-γ (FinitePlace.mk w)) else 0 :=
    RestrictedProduct.mk_apply (i := w) ..
  obtain ⟨x, hx⟩ := FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers a
  refine ⟨x, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  -- Negating `a v - x ∈ 𝒪_v` gives `x - a v ∈ 𝒪_v`, which reads `x` outside `S` and
  -- `x + γ v` on `S`.
  all_goals
    rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply_le_one_iff_algebraMap_mem]
    simpa [ha, hv] using neg_mem (hx v.maximalIdeal)

open scoped Classical in
/-- *Approximation at the infinite places by an algebraic integer.* For targets $`\gamma v \in K` at
the infinite places, some $`\omega \in \mathcal{O} K` satisfies $`|\omega + \gamma v|_v \le A` at
every infinite place $`v`, where $`A` = {lean}`∑ i, ‖mixedEmbedding.latticeBasis K i‖` is the sum of
the norms of the embedded integral basis. -/
theorem exists_integer_forall_infinitePlace_add_le (γ : InfinitePlace K → K) :
    ∃ ω : 𝓞 K, ∀ v : InfinitePlace K,
      v (ω + γ v) ≤ ∑ i, ‖mixedEmbedding.latticeBasis K i‖ := by
  -- The point of the mixed space whose component at each infinite place `w` is `c w`, embedded
  -- by `w`, and its norm at `v`.
  let p : (InfinitePlace K → K) → mixedSpace K := fun c ↦
    (fun w ↦ embedding_of_isReal w.property (c w.val), fun w ↦ w.val.embedding (c w.val))
  have hp (c : InfinitePlace K → K) (v : InfinitePlace K) : normAtPlace v (p c) = v (c v) := by
    by_cases hv : IsReal v
    · rw [normAtPlace_apply_of_isReal hv]
      exact norm_embedding_of_isReal hv (c v)
    · rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp hv)]
      exact norm_embedding_eq v (c v)
  let b := mixedEmbedding.latticeBasis K
  let z := p γ
  -- The integral part of `z` with respect to `b` is the image of an algebraic integer `y`.
  have hfloor : ((ZSpan.floor b z : Submodule.span ℤ (Set.range b)) : mixedSpace K) ∈
      mixedEmbedding.integerLattice K := by
    rw [← mixedEmbedding.span_latticeBasis K]
    exact (ZSpan.floor b z).property
  obtain ⟨y, hy⟩ := hfloor
  replace hy : mixedEmbedding K (y : K) = ZSpan.floor b z := by simpa using hy
  refine ⟨-y, fun v ↦ ?_⟩
  have hfract : ZSpan.fract b z = p fun w ↦ ((-y : 𝓞 K) : K) + γ w := by
    rw [ZSpan.fract_apply, ← hy]
    ext w <;> simp [z, p, sub_eq_neg_add]
  calc v (((-y : 𝓞 K) : K) + γ v) = normAtPlace v (ZSpan.fract b z) := by
        rw [hfract]
        exact (hp (fun w ↦ ((-y : 𝓞 K) : K) + γ w) v).symm
    _ ≤ ‖ZSpan.fract b z‖ := by
        rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
        exact Finset.le_sup' (fun w ↦ normAtPlace w (ZSpan.fract b z)) (Finset.mem_univ v)
    _ ≤ ∑ i, ‖b i‖ := ZSpan.norm_fract_le b z

/-- *Simultaneous approximation by $`S`-integers* (the approximation step of Evertse's lemma,
Bombieri–Gubler, Lemma 7.5.29). There is a constant $`A`, depending only on {lean}`K`, such that for
every finite set $`S` of finite places and all targets $`\gamma`, some $`\xi \in K` is integral at
every finite place outside $`S`, satisfies $`|\xi + \gamma v|_v \le 1` at every $`v \in S` and
$`|\xi + \gamma v|_v \le A` at every infinite place. The targets are indexed by the underlying
absolute values of the places, so that one family serves both kinds of place; its values elsewhere
are irrelevant. -/
theorem exists_forall_apply_add_le :
    ∃ A : ℝ, ∀ (S : Finset (FinitePlace K)) (γ : AbsoluteValue K ℝ → K), ∃ ξ : K,
      (∀ v : FinitePlace K, v ∉ S → v ξ ≤ 1) ∧ (∀ v ∈ S, v (ξ + γ v.val) ≤ 1) ∧
        ∀ v : InfinitePlace K, v (ξ + γ v.val) ≤ A := by
  classical
  refine ⟨∑ i, ‖mixedEmbedding.latticeBasis K i‖, fun S γ ↦ ?_⟩
  obtain ⟨ξ, hξS, hξ⟩ := exists_forall_finitePlace_apply_add_le_one S fun v ↦ γ v.val
  obtain ⟨ω, hω⟩ := exists_integer_forall_infinitePlace_add_le fun v ↦ ξ + γ v.val
  refine ⟨ξ + ω, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · exact (v.add_le _ _).trans (max_le (hξS v hv) (v.apply_le_one ω))
  · rw [add_right_comm]
    exact (v.add_le _ _).trans (max_le (hξ v hv) (v.apply_le_one ω))
  · rw [add_comm ξ, add_assoc]
    exact hω v

end NumberField
