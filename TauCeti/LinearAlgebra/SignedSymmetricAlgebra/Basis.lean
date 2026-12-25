/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Parity.Decomposition
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Data.Multiset.Sort
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal-ordered monomial basis of the signed symmetric algebra

Let $`G` be an internal $`\mathbb{Z}`-grading of an $`R`-module $`V`, with $`2` invertible in $`R`.
Given a basis $`b_0` of the even part and a basis $`b_1` of the odd part of $`V`, with $`b_1`
indexed by a linearly ordered type, the free supercommutative algebra {name}`TauCeti.SignedSym` $`G`
has the basis {forward}`TauCeti.SignedSym.monomialBasis` (applied to $`G`, $`b_0`, $`b_1`) of
_normal-ordered monomials_

$`x^J \theta_s = \left(\prod_i x_i^{J(i)}\right) \cdot \theta_{i_1} \cdots \theta_{i_k}`, for
{forward_lean}`(J : ι₀ →₀ ℕ)` and $`s = \{i_1 < \cdots < i_k\}`,

where $`x_i` and $`\theta_i` are the generators of $`b_0 i` and $`b_1 i`. Even generators occur with
arbitrary exponents and, being central, in any order; odd generators occur at most once each, in
increasing order ({forward}`TauCeti.SignedSym.monomialBasis_apply`). Every element of the orbit
algebra therefore has a unique finite expansion in these monomials, its coordinates being given
by the basis's {name}`Module.Basis.repr`. The product of two monomials is again a monomial up to a
Koszul sign: it vanishes when their odd parts share a generator, and otherwise it is the monomial
with added even exponents and united odd parts, multiplied by the sign of the permutation that
sorts the concatenated odd parts
({forward}`TauCeti.SignedSym.monomialBasis_mul_monomialBasis_of_disjoint`).

The basis is transported from Mathlib's monomial basis {name}`Module.Basis.symmetricAlgebra` of the
symmetric algebra on the even part and its basis {name}`Module.Basis.ExteriorAlgebra` of the
exterior algebra on the odd part, along the comparison
{name}`TauCeti.SignedSym.symTensorExteriorEquiv`, the $`R`-algebra isomorphism
$`\operatorname{SignedSym}(G) \simeq \operatorname{Sym}(V_{\mathrm{even}}) \otimes
\Lambda(V_{\mathrm{odd}})`. The signed product rule is Mathlib's
{name}`ExteriorAlgebra.basis_mul_of_disjoint` on the odd factor. Each monomial is homogeneous for
every grading of the algebra in which the generators are homogeneous
({forward}`TauCeti.SignedSym.monomialBasis_mem_graded`), in particular for word length, for parity
and for an integer grading in which the basis vectors are homogeneous.

When $`V` is spanned by the orientation lines of the good Reeb orbits of a contact form, these are
the monomials in the orbit variables in which the contact differential is written.

## Main definitions

* {forward}`TauCeti.SignedSym.monomialBasis` (applied to $`G`, $`b_0`, $`b_1`): the basis of
  {name (full := TauCeti.SignedSym)}`SignedSym` $`G` indexed by
  {forward_lean}`(ι₀ →₀ ℕ) × Finset ι₁`.

## Main results

* {forward}`TauCeti.SignedSym.monomialBasis_apply`: the basis vector at $`(J, s)` is the
  normal-ordered product of generators.
* {forward}`TauCeti.SignedSym.monomialBasis_mul_monomialBasis_of_not_disjoint`,
  {forward}`TauCeti.SignedSym.monomialBasis_mul_monomialBasis_of_disjoint`: the signed product of
  basis vectors.
* {forward}`TauCeti.SignedSym.monomialBasis_mem_graded`,
  {forward}`TauCeti.SignedSym.monomialBasis_mem_lengthPiece`,
  {forward}`TauCeti.SignedSym.monomialBasis_mem_parityGrading`,
  {forward}`TauCeti.SignedSym.monomialBasis_mem_signedSymPiece`: the basis vectors are homogeneous.

## References

* J. Pardon, _Contact homology and virtual fundamental cycles_, J. Amer. Math. Soc. 32 (2019),
  equation (1.1).
-/

public section

open Module
open scoped Finset TensorProduct

namespace TauCeti.SignedSym

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {V : Type*} [AddCommGroup V] [Module R V]
  (G : InternalGrading R V ℤ) {ι₀ ι₁ : Type*} [LinearOrder ι₁]
  (b₀ : Basis ι₀ R (parityGrading G.piece 0)) (b₁ : Basis ι₁ R (parityGrading G.piece 1))

/-- The basis of normal-ordered monomials of the signed symmetric algebra, induced by a basis
{lean}`b₀` of the even part and a basis {lean}`b₁` of the odd part of {lean}`V`. The vector at
$`(J, s)` is the product of the powers $`x_i^J i` of the even generators with the odd generators
$`\theta_i`, $`i \in s`, in increasing order ({forward}`TauCeti.SignedSym.monomialBasis_apply`). -/
noncomputable def monomialBasis : Basis ((ι₀ →₀ ℕ) × Finset ι₁) R (SignedSym G) :=
  (b₀.symmetricAlgebra.tensorProduct b₁.ExteriorAlgebra).map
    (symTensorExteriorEquiv G).symm.toLinearEquiv

/-- The basis vector of {name}`monomialBasis` at $`(J, s)` corresponds, under the comparison
{name}`symTensorExteriorEquiv`, to the pure tensor of the symmetric-algebra basis vector at
{lean}`J` and the exterior-algebra basis vector at {lean}`s`. -/
theorem monomialBasis_eq_symm_tmul (J : ι₀ →₀ ℕ) (s : Finset ι₁) :
    monomialBasis G b₀ b₁ (J, s) =
      (symTensorExteriorEquiv G).symm (b₀.symmetricAlgebra J ⊗ₜ[R] b₁.ExteriorAlgebra s) := by
  simp [monomialBasis]

/-- The comparison {name}`toSymTensorExterior`, the underlying map of {name}`symTensorExteriorEquiv`
and the simp-normal form of its applications, sends the basis vector of {name}`monomialBasis` at
$`(J, s)` to the pure tensor of the symmetric-algebra basis vector at {lean}`J` and the
exterior-algebra basis vector at {lean}`s`. -/
@[simp]
theorem toSymTensorExterior_monomialBasis (J : ι₀ →₀ ℕ) (s : Finset ι₁) :
    toSymTensorExterior G (monomialBasis G b₀ b₁ (J, s)) =
      b₀.symmetricAlgebra J ⊗ₜ[R] b₁.ExteriorAlgebra s := by
  rw [← symTensorExteriorEquiv_apply, monomialBasis_eq_symm_tmul, AlgEquiv.apply_symm_apply]

/-- The coordinates of an element in {name}`monomialBasis` are the coordinates of its image under
{name}`symTensorExteriorEquiv` in the tensor product of the symmetric-algebra and exterior-algebra
bases. -/
theorem monomialBasis_repr (a : SignedSym G) :
    (monomialBasis G b₀ b₁).repr a =
      (b₀.symmetricAlgebra.tensorProduct b₁.ExteriorAlgebra).repr (symTensorExteriorEquiv G a) := by
  simp [monomialBasis]

/-- *The normal-ordered monomials.* The basis vector of {name}`monomialBasis` at $`(J, s)` is the
product of the powers $`x_i^J i` of the even generators, $`i` in the support of {lean}`J`, followed
by the odd generators $`\theta_i`, $`i \in s`, in increasing order. The even generators are central,
so the linear order on {lean}`ι₀` only fixes how this product is written down. -/
theorem monomialBasis_apply [LinearOrder ι₀] (J : ι₀ →₀ ℕ) (s : Finset ι₁) :
    monomialBasis G b₀ b₁ (J, s) =
      (J.support.sort.map fun i => generator G (b₀ i) ^ J i).prod *
        (s.sort.map fun i => generator G (b₁ i)).prod := by
  simp [monomialBasis, b₀.symmetricAlgebra_eq_prod, Finsupp.prod, Finset.prod_eq_multiset_prod,
    ← Multiset.prod_map_sort (· ≤ ·), b₁.exteriorAlgebra_eq_prod_map_sort, map_list_prod,
    Function.comp_def]

/-! The statements below do not involve an order on $`\iota_0`; their proofs choose an auxiliary
one, the well-ordering {name}`WellOrderingRel`, only to write the even factor through
{forward}`monomialBasis_apply`. -/

/-- The empty monomial is $`1`. -/
@[simp]
theorem monomialBasis_zero_empty : monomialBasis G b₀ b₁ (0, ∅) = 1 := by
  let _ : LinearOrder ι₀ := IsWellOrder.linearOrder WellOrderingRel
  simp [monomialBasis_apply]

/-- The monomial of a single even generator is that generator. -/
@[simp]
theorem monomialBasis_single_empty (i : ι₀) :
    monomialBasis G b₀ b₁ (Finsupp.single i 1, ∅) = generator G (b₀ i) := by
  let _ : LinearOrder ι₀ := IsWellOrder.linearOrder WellOrderingRel
  simp [monomialBasis_apply]

/-- The monomial of a single odd generator is that generator. -/
@[simp]
theorem monomialBasis_zero_singleton (i : ι₁) :
    monomialBasis G b₀ b₁ (0, {i}) = generator G (b₁ i) := by
  let _ : LinearOrder ι₀ := IsWellOrder.linearOrder WellOrderingRel
  simp [monomialBasis_apply]

/-- Two monomials whose odd parts share a generator multiply to zero, since odd generators square
to zero. -/
theorem monomialBasis_mul_monomialBasis_of_not_disjoint (J K : ι₀ →₀ ℕ) {s t : Finset ι₁}
    (h : ¬Disjoint s t) :
    monomialBasis G b₀ b₁ (J, s) * monomialBasis G b₀ b₁ (K, t) = 0 := by
  have h' := ExteriorAlgebra.basis_mul_of_not_disjoint b₁ (Set.powersetCard.ofCard (s := s) rfl)
    (Set.powersetCard.ofCard (s := t) rfl) h
  simp only [Set.powersetCard.val_ofCard] at h'
  rw [monomialBasis_eq_symm_tmul, monomialBasis_eq_symm_tmul, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul]
  simp [h']

/-- *The signed product of monomials.* For monomials whose odd parts {lean}`s` and {lean}`t` are
disjoint, the product is the monomial with added even exponents and odd part $`s \cup t`, multiplied
by the sign of the permutation {name}`Set.powersetCard.permOfDisjoint` (of {lean}`s` and {lean}`t`
as elements of {name}`Set.powersetCard`) that sorts the concatenation of the increasing enumerations
of {lean}`s` and {lean}`t`. -/
theorem monomialBasis_mul_monomialBasis_of_disjoint (J K : ι₀ →₀ ℕ) {s t : Finset ι₁}
    (h : Disjoint s t) :
    monomialBasis G b₀ b₁ (J, s) * monomialBasis G b₀ b₁ (K, t) =
      (Set.powersetCard.permOfDisjoint (s := Set.powersetCard.ofCard (s := s) rfl)
        (t := Set.powersetCard.ofCard (s := t) rfl) h).sign •
        monomialBasis G b₀ b₁ (J + K, s ∪ t) := by
  have h' :
      b₁.ExteriorAlgebra s * b₁.ExteriorAlgebra t = _ • b₁.ExteriorAlgebra (s.disjUnion t h) :=
    ExteriorAlgebra.basis_mul_of_disjoint b₁ (Set.powersetCard.ofCard (s := s) rfl)
      (Set.powersetCard.ofCard (s := t) rfl) h
  rw [Finset.disjUnion_eq_union] at h'
  rw [monomialBasis_eq_symm_tmul, monomialBasis_eq_symm_tmul, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, h', ← b₀.symmetricAlgebra_add]
  simp only [monomialBasis_eq_symm_tmul, Units.smul_def, TensorProduct.tmul_smul, map_zsmul]

/-- *Homogeneity of the monomials.* For any grading {lean}`𝒜` of {lean}`SignedSym G` by a
commutative monoid in which the generator of each $`b_0 i` has degree $`d_0 i` and the generator of
each $`b_1 i` has degree $`d_1 i`, the monomial at $`(J, s)` has degree
$`\sum_i J(i) \bullet d_0(i) + \sum_{i \in s} d_1(i)`. -/
theorem monomialBasis_mem_graded {M : Type*} [AddCommMonoid M] {S : Type*}
    [SetLike S (SignedSym G)] (𝒜 : M → S)
    [SetLike.GradedMonoid 𝒜] (d₀ : ι₀ → M) (d₁ : ι₁ → M)
    (h₀ : ∀ i, generator G (b₀ i) ∈ 𝒜 (d₀ i)) (h₁ : ∀ i, generator G (b₁ i) ∈ 𝒜 (d₁ i))
    (J : ι₀ →₀ ℕ) (s : Finset ι₁) :
    monomialBasis G b₀ b₁ (J, s) ∈ 𝒜 (Finsupp.weight d₀ J + ∑ i ∈ s, d₁ i) := by
  let _ : LinearOrder ι₀ := IsWellOrder.linearOrder WellOrderingRel
  rw [monomialBasis_apply]
  refine SetLike.mul_mem_graded ?_ ?_
  · rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_multiset_sum,
      ← Multiset.sum_map_sort (· ≤ ·)]
    exact SetLike.list_prod_map_mem_graded _ _ _ fun i _ => SetLike.pow_mem_graded (J i) (h₀ i)
  · rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_sort (· ≤ ·)]
    exact SetLike.list_prod_map_mem_graded _ _ _ fun i _ => h₁ i

/-- The monomial at $`(J, s)` has word length {lean}`J.degree + #s`. -/
theorem monomialBasis_mem_lengthPiece (J : ι₀ →₀ ℕ) (s : Finset ι₁) :
    monomialBasis G b₀ b₁ (J, s) ∈ lengthPiece G (J.degree + #s) := by
  convert monomialBasis_mem_graded G b₀ b₁ (lengthPiece G) (fun _ => 1) (fun _ => 1)
    (fun i => generator_mem_lengthPiece G _) (fun i => generator_mem_lengthPiece G _) J s
  · rw [Finsupp.degree_eq_weight_one]
  · simp

/-- The monomial at $`(J, s)` has the parity of the number {lean}`#s` of its odd generators. -/
theorem monomialBasis_mem_parityGrading (J : ι₀ →₀ ℕ) (s : Finset ι₁) :
    monomialBasis G b₀ b₁ (J, s) ∈ parityGrading (signedSymPiece G) (#s : ZMod 2) := by
  convert monomialBasis_mem_graded G b₀ b₁ (parityGrading (signedSymPiece G)) (fun _ => 0)
    (fun _ => 1) (fun i => generator_mem_parityGrading G (b₀ i).property)
    (fun i => generator_mem_parityGrading G (b₁ i).property) J s
  simp [Finsupp.weight_apply]

/-- If the basis vectors $`b_0 i` and $`b_1 i` are homogeneous for {lean}`G`, of degrees $`d_0 i`
and $`d_1 i`, then the monomial at $`(J, s)` lies in the degree
$`\sum_i J(i) \bullet d_0(i) + \sum_{i \in s} d_1(i)` piece of {lean}`SignedSym G`. -/
theorem monomialBasis_mem_signedSymPiece (d₀ : ι₀ → ℤ) (d₁ : ι₁ → ℤ)
    (h₀ : ∀ i, (b₀ i : V) ∈ G.piece (d₀ i)) (h₁ : ∀ i, (b₁ i : V) ∈ G.piece (d₁ i))
    (J : ι₀ →₀ ℕ) (s : Finset ι₁) :
    monomialBasis G b₀ b₁ (J, s) ∈ signedSymPiece G (Finsupp.weight d₀ J + ∑ i ∈ s, d₁ i) :=
  monomialBasis_mem_graded G b₀ b₁ (signedSymPiece G) d₀ d₁
    (fun i => generator_mem_signedSymPiece G (h₀ i))
    (fun i => generator_mem_signedSymPiece G (h₁ i)) J s

end TauCeti.SignedSym
