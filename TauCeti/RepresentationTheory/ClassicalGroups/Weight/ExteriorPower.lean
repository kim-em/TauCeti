/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The exterior-power representation of `GL n k` and the basis of `⋀[k]^d (Fin n → k)`.
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
-- The weight spaces of a representation with a basis of weight vectors.
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The weights of an exterior power of the standard representation

The standard representation of $`\operatorname{GL}(n, k)` is the internal direct sum of its weight
spaces, the coordinate lines, with the $`i`-th line carrying the weight
$`\operatorname{Pi.single}(i, 1)` (see {name}`Pi.single` and
{name}`TauCeti.isInternal_weightSpace_stdRep`). This file computes the weight spaces of its
exterior powers, the representations $`\bigwedge^d(k^n)`.

A wedge $`e_{i_1} \land \cdots \land e_{i_d}` of standard basis vectors is again a weight vector: a
diagonal matrix scales it by the product $`t_{i_1} \cdots t_{i_d}` of the corresponding entries. Its
weight is therefore the $`0`/$`1` indicator of the $`d`-element subset $`\{i_1, \ldots, i_d\}`,
which is {forward}`TauCeti.weightOfSubset` below. Those wedges are Mathlib's basis
{name}`Module.Basis.exteriorPower` of $`\bigwedge^d(k^n)`, indexed by
{forward_lean}`Set.powersetCard (Fin n) d`, and distinct subsets carry distinct weights, so — once
distinct weights give distinct characters of the torus — the weight spaces are the coordinate lines
of that basis: the weight-$`l` space is the line spanned by the wedge of $`s` if $`l` is the
indicator of $`s`, and is zero otherwise. In particular every weight of $`\bigwedge^d(k^n)` has
multiplicity one, and there are $`\binom{n}{d}` of them.

So the weights of $`\bigwedge^d(k^n)` are exactly the sums
$`\operatorname{Pi.single}(i_1, 1) + \cdots + \operatorname{Pi.single}(i_d, 1)` of $`d` distinct
weights of the standard representation, each occurring once. For $`d = 0` the only weight is $`0`,
and for $`d > n` there is no weight at all, the exterior power being zero. For
$`1 \le d \le n` the largest weight in the dominance order is $`(1, \ldots, 1, 0, \ldots, 0)` with
$`d` ones, the $`d`-th fundamental weight of $`\operatorname{GL} n`; identifying it as the _highest_
weight of $`\bigwedge^d(k^n)` needs the highest-weight classification and is not done here.

## Main definitions

* {forward}`TauCeti.weightOfSubset`: the weight of a subset of {forward_lean}`Fin n`, its $`0`/$`1`
  indicator.

## Main results

* {forward}`TauCeti.extPowerRep_diagGL_apply_basis`: *a wedge of standard basis vectors is an
  eigenvector of every diagonal matrix*, with eigenvalue the product of the entries it selects.
* {forward}`TauCeti.basis_mem_weightSpace_extPowerRep`: that wedge lies in the weight space of the
  indicator weight of its index set.
* {forward}`TauCeti.iSup_weightSpace_extPowerRep_eq_top` and
  {forward}`TauCeti.isInternal_weightSpace_extPowerRep`: *the exterior power is the internal direct
  sum of its weight spaces.*
* {forward}`TauCeti.weightSpace_extPowerRep_eq_span`: *the weight spaces are the coordinate lines of
  the wedge basis*, with {forward}`TauCeti.weightSpace_extPowerRep_eq_bot` for the weights that are
  not indicators.
* {forward}`TauCeti.finrank_weightSpace_extPowerRep`: every weight of $`\bigwedge^d(k^n)` has
  multiplicity one, and {forward}`TauCeti.weightSpace_extPowerRep_ne_bot_iff` says the weights are
  exactly the indicators.

## Implementation notes

Everything past the eigenvector computation is an instance of
{module}`TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basis`, which reads the weight spaces
of a representation off a basis of weight vectors; what is specific to the exterior power is the
wedge basis, the subset labelling, and the injectivity of that labelling.

The subset weight is packaged as {forward}`TauCeti.weightOfSubset`, taking a bare
{forward_lean}`Finset (Fin n)` rather than an element of {forward_lean}`Set.powersetCard (Fin n) d`:
nothing in the definition or in its injectivity uses the cardinality, and the consumers below apply
it to the underlying finset of a basis index. The cardinality reappears only in
{forward}`TauCeti.sum_weightOfSubset`, which records that a weight of $`\bigwedge^d(k^n)` has total
degree $`d`.

As in {module}`TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic`, the statements that pin a
weight space down, rather than merely exhibiting vectors in it, assume that the coefficients
separate weights, in the sense that $`l \mapsto \operatorname{weightChar}(k, l)` is injective;
{name}`TauCeti.weightChar_injective` supplies that over an infinite field. Without it the statements
are false: over $`\mathbb{F}_2` the diagonal torus of $`\operatorname{GL} n \mathbb{F}_2` is
trivial, so every weight space of every representation is everything.

The eigenvector computation itself is {name}`Module.Basis.map_exteriorPower_of_apply`, the
exterior-power analogue of
{name (scope := "TauCeti.LinearAlgebra.SymmetricPower.Basis")}`Module.Basis.map_symmetricPower_of_apply`;
it is what {name}`TauCeti.char_extPowerRep_diagonal` sums to get the elementary symmetric
polynomial, and the weight-space statements here refine that character identity to the decomposition
behind it.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
-/

public section

open Matrix

universe u

namespace TauCeti

/-! ### The weight of a subset -/

/-- The *weight of a subset* $`s \subseteq \operatorname{Fin} n`: its $`0`/$`1` indicator. This is
the weight carried by the wedge of the standard basis vectors indexed by {lean}`s`. -/
def weightOfSubset {n : ℕ} (s : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ s then 1 else 0

/-- The defining formula for {name}`TauCeti.weightOfSubset`. -/
@[simp]
theorem weightOfSubset_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    weightOfSubset s i = if i ∈ s then 1 else 0 :=
  (rfl)

/-- *A subset is recovered from its weight*, the support of the indicator being the subset. -/
theorem weightOfSubset_injective {n : ℕ} : Function.Injective (weightOfSubset (n := n)) := by
  intro s t h
  ext i
  have hi := congrFun h i
  rw [weightOfSubset_apply, weightOfSubset_apply] at hi
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

/-- The weight of a subset has total degree its cardinality: the weights of $`\bigwedge^d(k^n)` all
lie in degree $`d`. -/
theorem sum_weightOfSubset {n : ℕ} (s : Finset (Fin n)) : ∑ i, weightOfSubset s i = s.card := by
  simp [Finset.sum_ite_mem]

section CommRing

variable {k : Type u} [CommRing k] {n d : ℕ}

/-- *The torus character of a subset weight* is the product of the entries it selects. -/
@[simp]
theorem weightChar_weightOfSubset (s : Finset (Fin n)) (t : Fin n → kˣ) :
    weightChar k (weightOfSubset s) t = ∏ i ∈ s, t i := by
  rw [weightChar_apply, torusCharacter_def]
  rw [Finset.prod_congr rfl fun i _ => ?_, Finset.prod_ite_mem, Finset.univ_inter]
  rw [weightOfSubset_apply]
  by_cases hi : i ∈ s <;> simp [hi]

/-! ### The wedges of standard basis vectors are weight vectors -/

/-- *A wedge of standard basis vectors is an eigenvector of every diagonal matrix*, with
eigenvalue the product of the entries it selects.

This is deliberately not a {tactic}`simp` lemma: {name}`Representation.exteriorPower_apply` already
rewrites the left-hand side to
{lean}`exteriorPower.map d (stdRep k n (GeneralLinearGroup.diagonal t))`, so it is not in
{tactic}`simp` normal form. -/
theorem extPowerRep_diagGL_apply_basis (t : Fin n → kˣ) (s : Set.powersetCard (Fin n) d) :
    extPowerRep k n d (GeneralLinearGroup.diagonal t) ((Pi.basisFun k (Fin n)).exteriorPower d s) =
      (∏ i ∈ (s : Finset (Fin n)), (t i : k)) • (Pi.basisFun k (Fin n)).exteriorPower d s := by
  rw [Representation.exteriorPower_apply,
    (Pi.basisFun k (Fin n)).map_exteriorPower_of_apply
      (stdRep k n (GeneralLinearGroup.diagonal t)) (fun i =>
          (t i : k)) (stdRep_diagGL_apply_basisFun t) d s]

/-- The wedge of the standard basis vectors indexed by {lean}`s` has weight the indicator of
{lean}`s`. -/
theorem basis_mem_weightSpace_extPowerRep (s : Set.powersetCard (Fin n) d) :
    (Pi.basisFun k (Fin n)).exteriorPower d s ∈
      weightSpace (extPowerRep k n d) (weightOfSubset (s : Finset (Fin n))) := by
  rw [mem_weightSpace_iff]
  intro t
  rw [extPowerRep_diagGL_apply_basis, weightChar_weightOfSubset, Units.coe_prod]

/-- *The weight spaces of an exterior power of the standard representation span it*: the wedge
basis consists of weight vectors. -/
theorem iSup_weightSpace_extPowerRep_eq_top :
    ⨆ l : Fin n → ℤ, weightSpace (extPowerRep k n d) l = ⊤ :=
  ((Pi.basisFun k (Fin n)).exteriorPower d).iSup_weightSpace_eq_top
    basis_mem_weightSpace_extPowerRep

end CommRing

/-! ### The weight spaces are the lines of the wedge basis

Here the coefficients must separate weights, in the sense that
$`l \mapsto \operatorname{weightChar}(k, l)` is injective; {name}`TauCeti.weightChar_injective`
supplies that over an infinite field. -/

section IsCancelMulZero

variable {k : Type u} [CommRing k] [IsCancelMulZero k] {n d : ℕ}

/-- *The weight spaces of an exterior power of the standard representation are the coordinate lines
of the wedge basis*: the weight-$`l` space of $`\bigwedge^d(k^n)`, for $`l` the indicator of a
{lean}`d`-element subset {lean}`s`, is the line spanned by the wedge of the standard basis vectors
indexed by {lean}`s`. -/
theorem weightSpace_extPowerRep_eq_span
    (hchar : Function.Injective (weightChar k (κ := Fin n)))
    (s : Set.powersetCard (Fin n) d) :
    weightSpace (extPowerRep k n d) (weightOfSubset (s : Finset (Fin n))) =
      Submodule.span k {(Pi.basisFun k (Fin n)).exteriorPower d s} :=
  ((Pi.basisFun k (Fin n)).exteriorPower d).weightSpace_eq_span
    basis_mem_weightSpace_extPowerRep hchar
    (fun _ _ h => Subtype.val_injective (weightOfSubset_injective h)) s

/-- *Only the indicators are weights* of an exterior power of the standard representation. -/
theorem weightSpace_extPowerRep_eq_bot
    (hchar : Function.Injective (weightChar k (κ := Fin n))) {l : Fin n → ℤ}
    (hl : ∀ s : Set.powersetCard (Fin n) d, l ≠ weightOfSubset (s : Finset (Fin n))) :
    weightSpace (extPowerRep k n d) l = ⊥ :=
  ((Pi.basisFun k (Fin n)).exteriorPower d).weightSpace_eq_bot
    basis_mem_weightSpace_extPowerRep hchar hl

/-- *The weights of $`\bigwedge^d(k^n)` are exactly the indicators of the {lean}`d`-element subsets
of {lean}`Fin n`*, of which there are {lean}`n.choose d`. -/
theorem weightSpace_extPowerRep_ne_bot_iff [Nontrivial k]
    (hchar : Function.Injective (weightChar k (κ := Fin n))) (l : Fin n → ℤ) :
    weightSpace (extPowerRep k n d) l ≠ ⊥ ↔
      ∃ s : Set.powersetCard (Fin n) d, l = weightOfSubset (s : Finset (Fin n)) :=
  ((Pi.basisFun k (Fin n)).exteriorPower d).weightSpace_ne_bot_iff
    basis_mem_weightSpace_extPowerRep hchar l

end IsCancelMulZero

section Field

variable {k : Type u} [Field k] {n d : ℕ}

/-- *An exterior power of the standard representation is the internal direct sum of its weight
spaces.* -/
theorem isInternal_weightSpace_extPowerRep
    (hchar : Function.Injective (weightChar k (κ := Fin n))) :
    DirectSum.IsInternal fun l : Fin n → ℤ => weightSpace (extPowerRep k n d) l :=
  ((Pi.basisFun k (Fin n)).exteriorPower d).isInternal_weightSpace
    basis_mem_weightSpace_extPowerRep hchar

/-- *Every weight of $`\bigwedge^d(k^n)` has multiplicity one.* -/
theorem finrank_weightSpace_extPowerRep
    (hchar : Function.Injective (weightChar k (κ := Fin n)))
    (s : Set.powersetCard (Fin n) d) :
    Module.finrank k (weightSpace (extPowerRep k n d)
      (weightOfSubset (s : Finset (Fin n)))) = 1 :=
  ((Pi.basisFun k (Fin n)).exteriorPower d).finrank_weightSpace_eq_one
    basis_mem_weightSpace_extPowerRep hchar
    (fun _ _ h => Subtype.val_injective (weightOfSubset_injective h)) s

end Field

end TauCeti
