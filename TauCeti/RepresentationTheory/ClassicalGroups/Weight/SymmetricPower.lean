/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The symmetric-power representation of `GL n k` and the basis of `Sym[k]^d(Fin n → k)`.
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
-- The weight spaces of a representation with a basis of weight vectors.
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basis
-- The multiplicity vector `TauCeti.weightOfMultiset` of a multiset, and its torus character.
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Combinatorics
import scripts.DocRoles

set_option doc.verso true

/-!
# The weights of a symmetric power of the standard representation

The standard representation of $`\operatorname{GL}(n, k)` is the internal direct sum of its weight
spaces, the coordinate lines, with the $`i`-th line carrying the weight
{forward_lean}`(Pi.single i 1 : Fin n → ℤ)` ({name}`TauCeti.isInternal_weightSpace_stdRep`). This
file computes the weight spaces of its symmetric powers, the representations
$`\operatorname{Sym}^d(k^n)`.

A product $`e_{i_1} \cdots e_{i_d}` of standard basis vectors is again a weight vector: a diagonal
matrix scales it by the product $`t_{i_1} \cdots t_{i_d}` of the corresponding entries, repetitions
included. Its weight is therefore the *multiplicity vector* of the unordered tuple
$`\{i_1, \ldots, i_d\}`, which is {name}`TauCeti.weightOfMultiset`. Those products are the basis
{name}`Module.Basis.symmetricPower` of $`\operatorname{Sym}[k]^d(\operatorname{Fin}(n) \to k)`,
indexed by {forward_lean}`Sym (Fin n) d`, and a multiset over {forward_lean}`Fin n` is recovered
from its multiplicity vector, so the general machinery of
{module}`TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basis` applies verbatim: the
weight-$`l` space is the line spanned by the product indexed by $`s` when $`l` is the multiplicity
vector of $`s`, and is zero otherwise.

This is the exact counterpart of the exterior-power computation of
{module -checked}`TauCeti.RepresentationTheory.ClassicalGroups.Weight.ExteriorPower`, and the
difference between the two is precisely the difference between a subset and a multiset. In
$`\bigwedge^d(k^n)` the weights are the $`0`/$`1` indicators of the $`d`-element subsets; in
$`\operatorname{Sym}^d(k^n)` the multiplicities are unconstrained, so the weights are _all_ the
nonnegative integer vectors of total degree $`d` —
{name}`TauCeti.exists_sym_weightOfMultiset_eq_iff` characterizes them that way, and
{forward}`TauCeti.weightSpace_symPowerRep_ne_bot_iff_nonneg_sum_eq` reads that off as the
description of the weights of $`\operatorname{Sym}^d(k^n)`: *the exponent vectors of the degree-$`d`
monomials in $`n` variables*, each of multiplicity one. That is the weight-space refinement of
{name}`TauCeti.char_symPowerRep_diagonal`, which sums those same monomials into the complete
homogeneous symmetric polynomial $`h_d`.

For $`d = 0` the only weight is $`0`, and for $`n = 0` and $`d > 0` there is no weight at all, the
symmetric power being zero. For $`0 < n` the largest weight in the dominance order is
$`(d, 0, \ldots, 0)`; identifying it as the _highest_ weight of $`\operatorname{Sym}^d(k^n)` needs
the highest-weight classification and is not done here.

## Main results

* {forward}`TauCeti.symPowerRep_diagGL_apply_basis`: *a product of standard basis vectors is an
  eigenvector of every diagonal matrix*, with eigenvalue the product of the entries it lists.
* {forward}`TauCeti.basis_mem_weightSpace_symPowerRep`: that product lies in the weight space of the
  multiplicity vector of its index.
* {forward}`TauCeti.iSup_weightSpace_symPowerRep_eq_top` and
  {forward}`TauCeti.isInternal_weightSpace_symPowerRep`: *the symmetric power is the internal direct
  sum of its weight spaces.*
* {forward}`TauCeti.weightSpace_symPowerRep_eq_span`: *the weight spaces are the coordinate lines of
  the symmetric-power basis*, with {forward}`TauCeti.weightSpace_symPowerRep_eq_bot` for the weights
  that are not multiplicity vectors.
* {forward}`TauCeti.finrank_weightSpace_symPowerRep`: every weight of $`\operatorname{Sym}^d(k^n)`
  has multiplicity one, while {forward}`TauCeti.weightSpace_symPowerRep_ne_bot_iff` and
  {forward}`TauCeti.weightSpace_symPowerRep_ne_bot_iff_nonneg_sum_eq` say the weights are exactly
  the multiplicity vectors, that is, exactly the nonnegative vectors of total degree $`d`.

## Implementation notes

Everything past the eigenvector computation is an instance of
{module}`TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basis`, which reads the weight spaces
of a representation off a basis of weight vectors; what is specific to the symmetric power is the
product basis, the multiset labelling, and the injectivity of that labelling. The multiplicity
vector itself and the combinatorics of which vectors arise are
{module}`TauCeti.RepresentationTheory.ClassicalGroups.Weight.Combinatorics`, which mentions no
representation.

The coefficients are pinned to $`k` in {lean}`Type` rather than a general universe, as everywhere in
the symmetric-power API: the symmetric-power construction is built on {name}`PiTensorProduct` at
that altitude. The exterior-power counterpart carries a universe variable for that reason alone.

As in {module}`TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic`, the statements that pin a
weight space down, rather than merely exhibiting vectors in it, assume that the coefficients
separate weights, in the sense that {name}`TauCeti.weightChar` as a function of $`l` with $`k` fixed
is injective; {name}`TauCeti.weightChar_injective` supplies that over an infinite field. Without it
the statements are false: over $`\mathbb{F}_2` the diagonal torus of
$`\operatorname{GL} n \mathbb{F}_2` is trivial, so every weight space of every representation is
everything.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti

section CommRing

variable {k : Type} [CommRing k] {n d : ℕ}

/-! ### The products of standard basis vectors are weight vectors -/

/-- *A product of standard basis vectors is an eigenvector of every diagonal matrix*, with
eigenvalue the product of the entries it lists, repetitions included.

This is deliberately not a {tactic}`simp` lemma: {name}`Representation.symmetricPower_apply` already
rewrites the left-hand side to
{lean}`SymmetricPower.map (stdRep k n (GeneralLinearGroup.diagonal t))`, so it is not in
{tactic}`simp` normal form. -/
theorem symPowerRep_diagGL_apply_basis (t : Fin n → kˣ) (s : Sym (Fin n) d) :
    symPowerRep k n d (GeneralLinearGroup.diagonal t) ((Pi.basisFun k (Fin n)).symmetricPower d s) =
      ((s : Multiset (Fin n)).map fun i => (t i : k)).prod •
        (Pi.basisFun k (Fin n)).symmetricPower d s := by
  rw [Representation.symmetricPower_apply,
    Module.Basis.map_symmetricPower_of_apply (Pi.basisFun k (Fin n))
      (stdRep k n (GeneralLinearGroup.diagonal t)) (fun i =>
          (t i : k)) (stdRep_diagGL_apply_basisFun t) s]

/-- The product of the standard basis vectors listed by {lean}`s` has weight the multiplicity vector
of {lean}`s`. -/
theorem basis_mem_weightSpace_symPowerRep (s : Sym (Fin n) d) :
    (Pi.basisFun k (Fin n)).symmetricPower d s ∈
      weightSpace (symPowerRep k n d) (weightOfMultiset (s : Multiset (Fin n))) := by
  rw [mem_weightSpace_iff]
  intro t
  rw [symPowerRep_diagGL_apply_basis, weightChar_weightOfMultiset]
  congr 1
  exact Multiset.prod_hom' (s : Multiset (Fin n)) (Units.coeHom k) t

/-- *The weight spaces of a symmetric power of the standard representation span it*: the
symmetric-power basis consists of weight vectors. -/
theorem iSup_weightSpace_symPowerRep_eq_top :
    ⨆ l : Fin n → ℤ, weightSpace (symPowerRep k n d) l = ⊤ :=
  ((Pi.basisFun k (Fin n)).symmetricPower d).iSup_weightSpace_eq_top
    basis_mem_weightSpace_symPowerRep

end CommRing

/-! ### The weight spaces are the lines of the symmetric-power basis

Here the coefficients must separate weights, in the sense that {name}`TauCeti.weightChar` as a
function of $`l` with $`k` fixed is injective; {name}`TauCeti.weightChar_injective` supplies that
over an infinite field. -/

section IsCancelMulZero

variable {k : Type} [CommRing k] [IsCancelMulZero k] {n d : ℕ}

/-- *The weight spaces of a symmetric power of the standard representation are the coordinate lines
of the symmetric-power basis*: the weight-$`l` space of $`\operatorname{Sym}^d(k^n)`, for $`l` the
multiplicity vector of an unordered {lean}`d`-tuple {lean}`s`, is the line spanned by the product of
the standard basis vectors listed by {lean}`s`. -/
theorem weightSpace_symPowerRep_eq_span
    (hchar : Function.Injective (weightChar k (κ := Fin n))) (s : Sym (Fin n) d) :
    weightSpace (symPowerRep k n d) (weightOfMultiset (s : Multiset (Fin n))) =
      Submodule.span k {(Pi.basisFun k (Fin n)).symmetricPower d s} :=
  ((Pi.basisFun k (Fin n)).symmetricPower d).weightSpace_eq_span
    basis_mem_weightSpace_symPowerRep hchar
    (fun _ _ h => Subtype.val_injective (weightOfMultiset_injective h)) s

/-- *Only the multiplicity vectors are weights* of a symmetric power of the standard
representation. -/
theorem weightSpace_symPowerRep_eq_bot
    (hchar : Function.Injective (weightChar k (κ := Fin n))) {l : Fin n → ℤ}
    (hl : ∀ s : Sym (Fin n) d, l ≠ weightOfMultiset (s : Multiset (Fin n))) :
    weightSpace (symPowerRep k n d) l = ⊥ :=
  ((Pi.basisFun k (Fin n)).symmetricPower d).weightSpace_eq_bot
    basis_mem_weightSpace_symPowerRep hchar hl

/-- *The weights of $`\operatorname{Sym}^d(k^n)` are exactly the multiplicity vectors of the
unordered {lean}`d`-tuples over {lean}`Fin n`.* -/
theorem weightSpace_symPowerRep_ne_bot_iff [Nontrivial k]
    (hchar : Function.Injective (weightChar k (κ := Fin n))) (l : Fin n → ℤ) :
    weightSpace (symPowerRep k n d) l ≠ ⊥ ↔
      ∃ s : Sym (Fin n) d, l = weightOfMultiset (s : Multiset (Fin n)) :=
  ((Pi.basisFun k (Fin n)).symmetricPower d).weightSpace_ne_bot_iff
    basis_mem_weightSpace_symPowerRep hchar l

/-- *The weights of $`\operatorname{Sym}^d(k^n)` are the exponent vectors of the degree-{lean}`d`
monomials in {lean}`n` variables*: the nonnegative integer vectors of total degree {lean}`d`. This
is the weight-space refinement of {name}`TauCeti.char_symPowerRep_diagonal`, which sums those
monomials into the complete homogeneous symmetric polynomial. -/
theorem weightSpace_symPowerRep_ne_bot_iff_nonneg_sum_eq [Nontrivial k]
    (hchar : Function.Injective (weightChar k (κ := Fin n))) (l : Fin n → ℤ) :
    weightSpace (symPowerRep k n d) l ≠ ⊥ ↔ (∀ i, 0 ≤ l i) ∧ ∑ i, l i = d := by
  rw [weightSpace_symPowerRep_ne_bot_iff hchar l, ← exists_sym_weightOfMultiset_eq_iff l]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩

end IsCancelMulZero

section Field

variable {k : Type} [Field k] {n d : ℕ}

/-- *A symmetric power of the standard representation is the internal direct sum of its weight
spaces.* -/
theorem isInternal_weightSpace_symPowerRep
    (hchar : Function.Injective (weightChar k (κ := Fin n))) :
    DirectSum.IsInternal fun l : Fin n → ℤ => weightSpace (symPowerRep k n d) l :=
  ((Pi.basisFun k (Fin n)).symmetricPower d).isInternal_weightSpace
    basis_mem_weightSpace_symPowerRep hchar

/-- *Every weight of $`\operatorname{Sym}^d(k^n)` has multiplicity one.* -/
theorem finrank_weightSpace_symPowerRep
    (hchar : Function.Injective (weightChar k (κ := Fin n))) (s : Sym (Fin n) d) :
    Module.finrank k (weightSpace (symPowerRep k n d)
      (weightOfMultiset (s : Multiset (Fin n)))) = 1 :=
  ((Pi.basisFun k (Fin n)).symmetricPower d).finrank_weightSpace_eq_one
    basis_mem_weightSpace_symPowerRep hchar
    (fun _ _ h => Subtype.val_injective (weightOfMultiset_injective h)) s

end Field

end TauCeti
