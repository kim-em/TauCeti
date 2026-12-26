/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Sign
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import TauCeti.LinearAlgebra.PiTensorProduct.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The character of a permutation of tensor factors

A permutation $`\sigma` of a finite type $`\iota` acts on the tensor power
$`M^{\otimes\iota} = \bigotimes_{k,\, \_ : \iota} M` of a free module over a commutative ring $`k`
by permuting the tensor factors, {name}`PiTensorProduct.reindexRepresentation`. By
{name}`PiTensorProduct.trace_reindex`, its character is

$`\chi(\sigma) = N^c(\sigma)`,

where $`N = \operatorname{finrank}(k, M)` and $`c(\sigma)`, the cardinality ({name}`Multiset.card`)
of the full cycle type ({name}`Equiv.Perm.fullCycleType`) of $`\sigma`, counts all cycles of
$`\sigma`, fixed points included. In infinite rank the character is zero for nonempty $`\iota`. For
empty $`\iota` it is $`1`, even when $`M` is zero.

Twisting by a linear character $`\chi`, such as the sign character
({name}`PiTensorProduct.signReindexRepresentation`) or one of its powers, multiplies the character
by $`\chi(\sigma)` by {name}`Representation.char_charTwist`.

For the character averages, let $`k` be a field in which $`(\#\iota)!` is nonzero and $`M` and $`W`
finite-dimensional, with $`W` a representation of the symmetric group. Mathlib's identification of
the character average with the dimension of the invariants gives a formula for the invariants of
$`W \otimes M^{\otimes\iota} \otimes \chi` and for the dimension of the space of
$`S_{\iota}`-equivariant maps from $`M^{\otimes\iota} \otimes \chi` to $`W`:

$`\dim (W \otimes M^{\otimes\iota} \otimes \chi)^{S_{\iota}} = \frac{1}{(\#\iota)!} \sum_{\sigma} \chi_W(\sigma) \cdot \chi(\sigma) \cdot N^{c(\sigma)}`.

These are the character averages through which Browning and Sawin express the multiplicities of
$`M^{\otimes m} \otimes \operatorname{sgn}^{\varepsilon}` in the cohomology of the ordered
configuration spaces of the plane, before comparing them with the coefficients of a product of Euler
factors (\[BS\], proof of Lemma 7.4).

## Main results

* {forward}`PiTensorProduct.char_reindexRepresentation` and
  {forward}`PiTensorProduct.char_signReindexRepresentation`: the characters of the permutation
  action and of its sign twist.
* {forward}`PiTensorProduct.finrank_invariants_tprod_charTwist_reindexRepresentation`: *the
  dimension of the invariants of $`W \otimes M^{\otimes\iota} \otimes \chi`*, for a linear character
  $`\chi`, as a character average.
* {forward}`PiTensorProduct.finrank_intertwiningMap_charTwist_reindexRepresentation`: the dimension
  of the space of $`S_{\iota}`-equivariant maps from $`M^{\otimes\iota} \otimes \chi` to $`W`, as a
  character average.

## References

* \[BS\] T. Browning and W. Sawin, _A geometric version of the circle method_, Ann. of Math. 191
  (2020), 893–948, proof of Lemma 7.4.
* W. Fulton and J. Harris, _Representation Theory: A First Course_, Lecture 2.
-/

public section

open Module TauCeti
open scoped TensorProduct Nat

namespace PiTensorProduct

section CommRing

variable {k M ι : Type*} [CommRing k] [AddCommGroup M] [Module k M] [Module.Free k M]
  [Fintype ι] [DecidableEq ι]

/-- *The character of the permutation action on a tensor power*: a permutation {lean}`σ` of the
factors of the tensor power of a free module {lean}`M` has character $`N^c(\sigma)`, where
$`N = \operatorname{finrank}(k, M)` and $`c(\sigma)` is the number of cycles of {lean}`σ`, fixed
points included. -/
@[simp]
theorem char_reindexRepresentation (σ : Equiv.Perm ι) :
    (reindexRepresentation k M ι).character σ =
      (finrank k M : k) ^ Multiset.card σ.fullCycleType := by
  rw [Representation.character, reindexRepresentation_apply, trace_reindex]

/-- *The character of the sign-twisted permutation action on a tensor power* is the sign times
$`N^c(\sigma)`, where $`N = \operatorname{finrank}(k, M)` and $`c(\sigma)` counts all cycles of
{lean}`σ`, including fixed points. -/
@[simp]
theorem char_signReindexRepresentation (σ : Equiv.Perm ι) :
    (signReindexRepresentation k M ι).character σ =
      ((Equiv.Perm.sign σ : ℤ) : k) * (finrank k M : k) ^ Multiset.card σ.fullCycleType := by
  rw [Representation.character, signReindexRepresentation_apply, map_smul, trace_reindex,
    smul_eq_mul]

end CommRing

section Field

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
  [Fintype ι] [DecidableEq ι]
variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- *The invariants of $`W \otimes M^{\otimes\iota} \otimes \chi`.* Let {lean}`W` be a
finite-dimensional representation of the symmetric group of {lean}`ι` over a field in which
$`(\#\iota)!` is nonzero, {lean}`M` a space of dimension $`N`, and {lean}`χ` a linear character,
such as a power of the sign character. Then the invariants of
$`W \otimes M^{\otimes\iota} \otimes \chi` have dimension the character average
$`\frac{1}{(\#\iota)!} \sum_{\sigma} \chi_W(\sigma) \cdot \chi(\sigma) \cdot N^{c(\sigma)}`, where
$`c(\sigma)` is the number of cycles of $`\sigma`, fixed points included. -/
theorem finrank_invariants_tprod_charTwist_reindexRepresentation
    (h : ((Fintype.card ι)! : k) ≠ 0) (ρ : Representation k (Equiv.Perm ι) W)
    (χ : Equiv.Perm ι →* kˣ) :
    (finrank k (ρ.tprod ((reindexRepresentation k M ι).charTwist χ)).invariants : k) =
      ((Fintype.card ι)! : k)⁻¹ * ∑ σ : Equiv.Perm ι,
        ρ.character σ * ((χ σ : k) * (finrank k M : k) ^ Multiset.card σ.fullCycleType) := by
  have hG : (Nat.card (Equiv.Perm ι) : k) = ((Fintype.card ι)! : k) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  have : Invertible (Nat.card (Equiv.Perm ι) : k) := invertibleOfNonzero (hG ▸ h)
  rw [← Representation.card_inv_mul_sum_char_eq_finrank, hG]
  simp only [Representation.char_tensor, Pi.mul_apply, Representation.char_charTwist,
    char_reindexRepresentation]

/-- *The equivariant maps from $`M^{\otimes\iota} \otimes \chi` to a representation {lean}`W`.* Let
{lean}`W` be a finite-dimensional representation of the symmetric group of {lean}`ι` over a field in
which $`(\#\iota)!` is nonzero, {lean}`M` a space of dimension $`N`, and {lean}`χ` a linear
character. Then the equivariant maps from $`M^{\otimes\iota} \otimes \chi` to {lean}`W` form a space
of dimension
$`\frac{1}{(\#\iota)!} \sum_{\sigma} \chi_W(\sigma) \cdot \chi(\sigma^{-1}) \cdot N^{c(\sigma)}`,
where $`c(\sigma)` is the number of cycles of $`\sigma`, fixed points included; $`\sigma` and
$`\sigma^{-1}` have the same cycles. For a power of the sign character,
$`\chi(\sigma^{-1}) = \chi(\sigma)`, and the average agrees with that of
{name}`PiTensorProduct.finrank_invariants_tprod_charTwist_reindexRepresentation`. -/
theorem finrank_intertwiningMap_charTwist_reindexRepresentation
    (h : ((Fintype.card ι)! : k) ≠ 0) (ρ : Representation k (Equiv.Perm ι) W)
    (χ : Equiv.Perm ι →* kˣ) :
    (finrank k (Representation.IntertwiningMap
        ((reindexRepresentation k M ι).charTwist χ) ρ) : k) =
      ((Fintype.card ι)! : k)⁻¹ * ∑ σ : Equiv.Perm ι,
        ρ.character σ * ((χ σ⁻¹ : k) * (finrank k M : k) ^ Multiset.card σ.fullCycleType) := by
  have hG : (Nat.card (Equiv.Perm ι) : k) = ((Fintype.card ι)! : k) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  have : Invertible (Nat.card (Equiv.Perm ι) : k) := invertibleOfNonzero (hG ▸ h)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank, hG]
  simp only [Representation.char_charTwist, char_reindexRepresentation,
    Equiv.Perm.fullCycleType_inv]

end Field

end PiTensorProduct
