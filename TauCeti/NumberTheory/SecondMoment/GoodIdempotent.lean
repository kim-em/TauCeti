/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.GoodTuple
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Hyperplane
import scripts.DocRoles

set_option doc.verso true

/-!
# The good idempotent

Let $`k_w`, for $`w` in a finite set $`\iota`, be finite fields grouped by a map
$`\pi : \iota \to J` (typically $`\iota` indexes places of a number field and $`\pi` sends each
place to the prime below it), let $`n` be a finite type with $`r` elements and let
$`M : \mathbb{N}`. A tuple $`c = (c_w)` of polynomials of degree $`r` is _good_ if for every place
$`w` the $`c_v` with $`\pi v = \pi w` form a good tuple ({name}`TauCeti.SecondMoment.IsGoodTuple`
for $`M`: all are labels allowed for $`M` and one is primitive). The _good idempotent_ $`e_0` is the
sum of the tuple elements $`\bigotimes_w e_{c_w}` ({name}`TauCeti.HallAlgebra.tupleIdempotent`) in
$`\mathbb{C}[\prod_w \operatorname{GL} n (k_w)]` over the finitely many good tuples.

The element $`e_0` is central for every choice of characters $`T(w)`, a {name}`MulChar` on $`K(w)`
with values in $`\mathbb{C}`. When each $`K(w)` is algebraically closed and each $`T(w)` is
injective on the relevant roots of unity, the tuple elements are orthogonal idempotents, so $`e_0`
is idempotent; under the same hypotheses at one place $`w`, a pure tensor whose factor at $`w` is a
hyperplane character sum $`\sum_h \chi^{-1}(\det h) h` with $`\chi^M = 1` kills $`e_0`, since the
label $`c_w` of a good tuple is allowed for $`M`.

## Main definitions

* {forward}`TauCeti.SecondMoment.goodIdempotent`: the good idempotent
  $`e_0 \in \mathbb{C}[\prod_w \operatorname{GL} n (k_w)]`.

## Main results

* {forward}`TauCeti.SecondMoment.finite_setOf_natDegree_eq_and_forall_isGoodTuple_fiber`: there are
  only finitely many good tuples of degree $`r`.
* {forward}`TauCeti.SecondMoment.goodIdempotent_mem_center`: $`e_0` is central.
* {forward}`TauCeti.SecondMoment.isIdempotentElem_goodIdempotent`: $`e_0` is idempotent.
* {forward}`TauCeti.SecondMoment.piTensor_mul_goodIdempotent_eq_zero`: a pure tensor with a
  hyperplane character sum, $`\chi^M = 1`, as one factor multiplies $`e_0` to zero.

## References

* Adapted from [src/New/UpperBound/Objects/LabelsAndIndexTypes.lean][LabelsAndIndexTypes] (the
  source's primitivity predicate for polynomials, the source's set of good tuples, the source's
  families of good tuples, the source's good idempotent, the source's lemma that the good idempotent
  is a central projection, the source's lemma that hyperplane sums kill the good idempotent) in
  grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC).

[LabelsAndIndexTypes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LabelsAndIndexTypes.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Polynomial TauCeti.HallAlgebra TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti.SecondMoment

variable {ι J : Type*} {k K : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]

variable [Finite ι] in
/-- There are only finitely many tuples $`c` of degree {lean}`r` such that, for every $`w`, the
$`c(v)` with $`\pi v = \pi w` form a good tuple for {lean}`M`. -/
theorem finite_setOf_natDegree_eq_and_forall_isGoodTuple_fiber (π : ι → J) (M r : ℕ) :
    {c : ∀ w, (k w)[X] | (∀ w, (c w).natDegree = r) ∧
      ∀ w, IsGoodTuple M fun v : {v // π v = π w} ↦ c v}.Finite :=
  (Set.Finite.pi' fun w ↦ finite_setOf_monic_natDegree_eq (k w) r).subset fun _ hc w ↦
    ⟨((isGoodTuple_iff.mp (hc.2 w)).1 ⟨w, rfl⟩).monic, hc.1 w⟩

variable [Fintype ι] [∀ w, Field (K w)] [∀ w, Algebra (k w) (K w)]

/-- The _good idempotent_ $`e_0 = \sum_c \bigotimes_w e_{c_w}` in
$`\mathbb{C}[\prod_w \operatorname{GL}(n, k(w))]`: the sum of
$`\operatorname{tupleIdempotent}(T, n, c)` over the tuples $`c` of degree $`|n|` such that, for
every $`w`, the $`c(v)` with $`\pi v = \pi w` form a good tuple for {lean}`M` (all allowed for
{lean}`M`, one primitive). It is idempotent under the hypotheses of
{name}`TauCeti.HallAlgebra.orthogonalIdempotents_tupleIdempotent`. -/
noncomputable def goodIdempotent (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n]
    [DecidableEq n] (π : ι → J) (M : ℕ) : MonoidAlgebra ℂ (∀ w, GL n (k w)) :=
  ∑ c ∈ (finite_setOf_natDegree_eq_and_forall_isGoodTuple_fiber π M (Fintype.card n)).toFinset,
    tupleIdempotent T n c

/-- Unfolding lemma for {name}`goodIdempotent`. -/
theorem goodIdempotent_def (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (π : ι → J) (M : ℕ) :
    goodIdempotent (k := k) T n π M =
      ∑ c ∈ (finite_setOf_natDegree_eq_and_forall_isGoodTuple_fiber π M (Fintype.card n)).toFinset,
        tupleIdempotent T n c :=
  (rfl)

/-- The good idempotent lies in the center of $`\mathbb{C}[\prod_w \operatorname{GL}(n, k(w))]`. -/
theorem goodIdempotent_mem_center (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n]
    [DecidableEq n] (π : ι → J) (M : ℕ) :
    goodIdempotent T n π M ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (∀ w, GL n (k w))) :=
  Subalgebra.sum_mem _ fun c _ ↦ tupleIdempotent_mem_center T n c

/-- When each $`K(w)` is algebraically closed and each $`T(w)` is injective on the
$`(|k(w)|^{\deg P} - 1)`-th roots of unity for irreducible $`P` of degree at most $`|n|`, the good
idempotent is idempotent. -/
theorem isIdempotentElem_goodIdempotent [∀ w, IsAlgClosed (K w)] (T : ∀ w, MulChar (K w) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ w (P : (k w)[X]), Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1}) (π : ι → J) (M : ℕ) :
    IsIdempotentElem (goodIdempotent (k := k) T n π M) :=
  (orthogonalIdempotents_tupleIdempotent T hT).isIdempotentElem_sum

/-- *Hyperplane sums kill the good idempotent.* Let {lean}`K w` be algebraically closed and let
{lean}`T w` be injective on the $`(|k(w)|^{\deg P} - 1)`-th roots of unity for irreducible
$`P \in (k w)[X]` of degree at most $`|n|`, at one place {lean}`w`. If the factor {lean}`x w` of a
pure tensor $`\bigotimes_v x(v)` is the sum of $`\chi^{-1}(\det h)\, h` over
$`h \in \operatorname{hyperplaneFixingSubgroup}(l)` (the invertible $`1 + u l^T`), with $`l \ne 0`
and $`\chi^M = 1`, then $`(\bigotimes_v x(v)) \cdot e_0 = 0`. -/
theorem piTensor_mul_goodIdempotent_eq_zero (T : ∀ w, MulChar (K w) ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {w : ι} [IsAlgClosed (K w)]
    (hT : ∀ P : (k w)[X], Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1})
    (π : ι → J) {M : ℕ} {χ : MulChar (k w) ℂ} (hχ : χ ^ M = 1) {l : n → k w} (hl : l ≠ 0)
    [Fintype (hyperplaneFixingSubgroup l)] {x : ∀ v, MonoidAlgebra ℂ (GL n (k v))}
    (hx : x w = subgroupCharSum ((χ⁻¹ : MulChar (k w) ℂ).toMonoidHom.comp
        ((Units.coeHom (k w)).comp _root_.Matrix.GeneralLinearGroup.det))
        (hyperplaneFixingSubgroup l)) :
    MonoidAlgebra.piTensor x * goodIdempotent T n π M = 0 := by
  rw [goodIdempotent_def, Finset.mul_sum]
  refine Finset.sum_eq_zero fun c hc ↦ piTensor_mul_tupleIdempotent_eq_zero T hT ?_ hχ hl hx
  exact (isAllowedLabel_iff.mp
    ((isGoodTuple_iff.mp (((Set.Finite.mem_toFinset _).mp hc).2 w)).1 ⟨w, rfl⟩)).2

end TauCeti.SecondMoment
