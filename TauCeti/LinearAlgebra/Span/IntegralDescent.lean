/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Descending a span from an algebra to its ring of scalars

Let $`A` be an algebra over a commutative ring $`R`, let $`b` be a family in an $`A`-module $`M`
that is linearly independent over $`A`, let $`L` be the $`R`-span of $`b`, and let $`V \le L` be an
$`R`-submodule. Enlarging the coefficients of $`V` from $`R` to $`A` can only add elements outside
$`L`, provided $`R \cdot 1` is a direct summand of $`A`, that is, provided some $`R`-linear map
$`t : A \to R` has $`t(1) = 1`: $`\operatorname{span}_A(V) \cap L = V`
({forward}`TauCeti.mem_of_mem_span_of_mem_span_range`).

The map $`t` is applied to coordinates: on the $`A`-span of $`b` it sends $`\sum a_i b_i` to
$`\sum t(a_i) b_i`; this fixes $`L` pointwise and carries $`a \cdot v` to $`t(a) \cdot v` for
$`v \in L`. Without such a retraction the conclusion fails, as $`R = \mathbb{Z}`,
$`A = \mathbb{Z}[1/2]`, $`V = 2L` shows.

The standard source of a retraction is a power basis: the coordinate along
$`\operatorname{gen}^0 = 1` is one
({name (scope := "TauCeti.RingTheory.PowerBasis")}`PowerBasis.exists_linearMap_apply_one`). In
particular it applies to $`R = \mathbb{Z}` and $`A = \mathbb{Z}[\zeta]` for a root of unity $`\zeta`
in a field of characteristic zero, through
{name (scope := "Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed")}`Algebra.adjoin.powerBasis'`. This
is the descent step in Brauer's induction theorem, where a virtual character is first written as a
combination of induced characters with coefficients in $`\mathbb{Z}[\zeta]`.

Over a field $`R`, a retraction always exists. Applied pointwise to a finite linear combination in
$`\iota \to A`, this shows that a vector with coordinates in $`R` lying in the $`A`-span of vectors
with coordinates in $`R` lies in their $`R`-span
({forward}`TauCeti.mem_span_of_mem_span_of_forall_apply_mem_range`). For $`R` the algebraic numbers
and $`A = \mathbb{C}`, applied to the first $`q`-expansion coefficients, it writes a modular form
with algebraic coefficients in the span of forms with algebraic coefficients as an algebraic
combination of them.

## Main statements

* {forward}`TauCeti.mem_of_mem_span_of_mem_span_range`: an $`R`-combination of $`b` that is an
  $`A`-combination of elements of $`V` is already in $`V`.
* {forward}`TauCeti.mem_span_of_mem_span_of_forall_apply_mem_range`: over a field of scalars, a
  vector with coordinates in the scalars is in the span over the scalars of any set of such vectors
  whose span over the algebra contains it.
* {forward}`TauCeti.mem_span_range_of_mem_span_range_of_relation_transfer`: descent of membership
  from $`\operatorname{span}_A(\operatorname{range}(n))` to
  $`\operatorname{span}_S(\operatorname{range}(n))` via an additive map $`f` from $`A` to $`S` with
  $`f(1) = 1` that transfers $`A`-linear relations to $`S`-linear relations.

## Provenance

{forward}`TauCeti.mem_span_range_of_mem_span_range_of_relation_transfer` is adapted and generalized
from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/FrameTheorem.lean][FrameTheorem].

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Springer GTM 42 (1977), Chapter 10, in the
  proof of Theorem 18, where the case $`R = \mathbb{Z}`, $`A = \mathbb{Z}[\zeta]` is argued with a
  $`\mathbb{Z}`-basis of $`A` containing $`1`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FrameTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean
-/

public section

namespace TauCeti

variable {ι R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M] {b : ι → M}

/-- *Descent of a span from {lean}`A` to {lean}`R`.* Let {lean}`b` be linearly independent over the
{lean}`R`-algebra {lean}`A`, and let $`t : A \to R` be {lean}`R`-linear with {lean}`t 1 = 1`. If
{lean}`V` is an {lean}`R`-submodule of the {lean}`R`-span of {lean}`b`, then an element of the
{lean}`R`-span of {lean}`b` lying in the {lean}`A`-span of {lean}`V` already lies in {lean}`V`. -/
theorem mem_of_mem_span_of_mem_span_range (hb : LinearIndependent A b) (t : A →ₗ[R] R)
    (ht : t 1 = 1) {V : Submodule R M} (hV : V ≤ Submodule.span R (Set.range b)) {f : M}
    (hf : f ∈ Submodule.span R (Set.range b)) (hfA : f ∈ Submodule.span A (V : Set M)) :
    f ∈ V := by
  have ht_alg (r : R) : t (algebraMap R A r) = r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ht, smul_eq_mul, mul_one]
  -- An element of the `R`-span of `b` has `A`-coordinates in the image of `R`.
  have hL {v : M} (hv : v ∈ Submodule.span R (Set.range b)) : ∃ n : ι →₀ R,
      Finsupp.linearCombination A b (n.mapRange (algebraMap R A) (map_zero _)) = v := by
    obtain ⟨n, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    exact ⟨n, Finsupp.linearCombination_mapRange_algebraMap b n⟩
  -- `P x`: up to an element of `V`, `x` is a combination of `b` whose coefficients `t` kills.
  let P : M → Prop := fun x => ∃ w ∈ V, ∃ c : ι →₀ A,
    (∀ i, t (c i) = 0) ∧ x = w + Finsupp.linearCombination A b c
  have hP_add {x y : M} (hx : P x) (hy : P y) : P (x + y) := by
    obtain ⟨w, hw, c, hc, rfl⟩ := hx
    obtain ⟨w', hw', c', hc', rfl⟩ := hy
    refine ⟨w + w', V.add_mem hw hw', c + c', fun i => by simp [hc, hc'], ?_⟩
    rw [map_add, add_add_add_comm]
  -- For `v ∈ V` with coordinates `n` in `R`, `a • v = t(a) • v + ∑ (a - t(a)) nᵢ bᵢ`.
  have hP_smul (a : A) {v : M} (hv : v ∈ V) : P (a • v) := by
    obtain ⟨n, hn⟩ := hL (hV hv)
    refine ⟨t a • v, V.smul_mem _ hv,
      (a - algebraMap R A (t a)) • n.mapRange (algebraMap R A) (map_zero _), fun i => ?_, ?_⟩
    · simp [← Algebra.commutes, ← Algebra.smul_def, ht_alg]
    · rw [map_smul, hn, sub_smul, algebraMap_smul, add_sub_cancel]
  have hP : ∀ x ∈ Submodule.span A (V : Set M), ∀ a : A, P (a • x) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact fun a => hP_smul a hx
    | zero => exact fun _ => ⟨0, V.zero_mem, 0, fun _ => by simp, by simp⟩
    | add x y _ _ hx hy => exact fun a => by rw [smul_add]; exact hP_add (hx a) (hy a)
    | smul r x _ hx => exact fun a => by rw [smul_smul]; exact hx (a * r)
  obtain ⟨w, hw, c, hc, hfw⟩ := one_smul A f ▸ hP f hfA 1
  -- `f - w` has coordinates `n` in `R`, which must be the coordinates `c`, killed by `t`.
  obtain ⟨n, hn⟩ := hL (sub_mem hf (hV hw))
  have hcn : n.mapRange (algebraMap R A) (map_zero _) = c :=
    hb.finsuppLinearCombination_injective (by rw [hn, hfw, add_sub_cancel_left])
  have hn0 : n = 0 := by
    ext i
    simpa [← hcn, ht_alg] using hc i
  rw [hfw, ← hcn, hn0, Finsupp.mapRange_zero, map_zero, add_zero]
  exact hw

/-- *Descent of a span of coordinate vectors from an algebra to its field of scalars.* Let {lean}`K`
be a field and {lean}`L` a nontrivial {lean}`K`-algebra, and consider vectors $`\iota \to L`. If a
vector whose coordinates all lie in the image of {lean}`K` is in the {lean}`L`-span of a set of
vectors with the same property, then it is in their {lean}`K`-span. -/
theorem mem_span_of_mem_span_of_forall_apply_mem_range {K L : Type*} [Field K] [Ring L]
    [Nontrivial L] [Algebra K L] {s : Set (ι → L)}
    (hs : ∀ w ∈ s, ∀ i, w i ∈ (algebraMap K L).range) {v : ι → L}
    (hv : ∀ i, v i ∈ (algebraMap K L).range) (h : v ∈ Submodule.span L s) :
    v ∈ Submodule.span K s := by
  classical
  -- over a field, the scalars `K · 1` are a direct summand of `L`
  obtain ⟨t, ht⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective K L))
  have ht_alg (a : K) : t (algebraMap K L a) = a := LinearMap.congr_fun ht a
  have ht_mul (a : L) (b : K) : t (a * algebraMap K L b) = t a * b := by
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  -- retract the coefficients of a finite linear combination, coordinate by coordinate
  obtain ⟨n, c, w, hw⟩ := Submodule.mem_span_set'.mp h
  refine Submodule.mem_span_set'.mpr ⟨n, t ∘ c, w, ?_⟩
  ext i
  obtain ⟨a, ha⟩ := hv i
  choose b hb using fun j ↦ hs (w j) (w j).property i
  have hi := congrArg t (congrFun hw i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hb, ← ha, map_sum, ht_mul,
    ht_alg] at hi
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, ← hb, Algebra.smul_def,
    ← map_mul, ← map_sum, hi, ha]

/-- Descending membership from {lean}`Submodule.span A (Set.range n)` to the {lean}`S`-span
{lean}`Submodule.span S (Set.range n)` when an additive map {lean}`f : A →+ S` with {lean}`f 1 = 1`
turns {lean}`A`-linear relations among elements of {lean}`V` into {lean}`S`-linear relations. -/
theorem mem_span_range_of_mem_span_range_of_relation_transfer {S A X ι : Type*} [Ring S] [Ring A]
    [AddCommGroup X] [Module S X] [Module A X] [Fintype ι]
    {V : Set X} {n : ι → X} (hn : ∀ i, n i ∈ V) {f : A →+ S} (hf1 : f 1 = 1)
    (htransfer : ∀ (w : Option ι → X) (c : Option ι → A),
      (∀ o, w o ∈ V) → ∑ o, c o • w o = 0 → ∑ o, f (c o) • w o = 0)
    {x : X} (hxV : x ∈ V) (hx : x ∈ Submodule.span A (Set.range n)) :
    x ∈ Submodule.span S (Set.range n) := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hx
  have hrel := htransfer (Option.elim · (∑ i, t i • n i) n) (Option.elim · (-1) t)
    (fun o ↦ match o with | none => hxV | some i => hn i) (by simp [Fintype.sum_option])
  refine (Submodule.mem_span_range_iff_exists_fun S).mpr ⟨fun i ↦ f (t i), ?_⟩
  rw [Fintype.sum_option] at hrel; simpa [map_neg, hf1, add_eq_zero_iff_eq_neg'] using hrel

end TauCeti
