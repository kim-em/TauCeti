/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.CentralSimple.TensorProduct` is imported publicly: its instances
-- `Algebra.IsCentral.tensorProduct_of_field` and `IsSimpleRing.tensorProduct` are two of the
-- three things that make `TauCeti.CSA.tensorProduct` well defined. It re-exports
-- `Mathlib.RingTheory.TensorProduct.Basic` (hence the `⊗[K]` notation),
-- `Mathlib.Algebra.Central.Basic` and `Mathlib.RingTheory.SimpleRing.Basic`, which is why none of
-- those is imported again here.
public import TauCeti.Algebra.CentralSimple.TensorProduct
-- The third is finite-dimensionality of `A ⊗[K] B`, Mathlib's `Module.Finite.tensorProduct`.
public import Mathlib.RingTheory.TensorProduct.Finite
-- `CSA`, `IsBrauerEquivalent` and `BrauerGroup` occur in the statements below. This also
-- re-exports `Mathlib.LinearAlgebra.Matrix.Reindex`, hence the reindexing `Matrix.reindexAlgEquiv`
-- used below, which is why that is not imported again here.
public import Mathlib.Algebra.BrauerGroup.Defs
-- The two matrix instances appear in the statements below, through `TauCeti.CSA.matrix`: they are
-- what bundles `Mₙ(A)` as a term of `CSA K`.
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.RingTheory.SimpleRing.Matrix
-- The finite-index Kronecker equivalence used by the Brauer constructions below. It re-exports
-- `Mathlib.RingTheory.MatrixAlgebra`, hence `Matrix.compAlgEquiv` and
-- `Algebra.TensorProduct.congr` are also available here.
public import TauCeti.LinearAlgebra.Matrix.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Brauer equivalence: bundling central simple algebras, matrices, and the tensor product

Two finite-dimensional central simple $`K`-algebras are *Brauer equivalent* when they become
isomorphic after passing to matrix algebras over them: {name}`IsBrauerEquivalent` of $`A` and $`B`
is Mathlib's $`\exists\, n, m \neq 0,\; M_n(A) \simeq_{K\text{-alg}} M_m(B)`. Mathlib defines this
relation, checks that it is an equivalence relation, and forms the quotient {name}`BrauerGroup` $`K`
-- but the quotient carries no algebraic structure yet, and nothing is on record for the relation to
be fed: {name}`CSA` $`K` is a structure over {name}`AlgCat` $`K`, so its constructor takes a bundled
object rather than an algebra, and Mathlib names no member of it -- not even $`M_n(A)`.

This file supplies the working API. It builds the constructors that the theory needs
({forward}`TauCeti.CSA.of`, and on top of it {forward}`TauCeti.CSA.base`,
{forward}`TauCeti.CSA.matrix` and {forward}`TauCeti.CSA.tensorProduct`), records the two moves that
leave a Brauer class unchanged -- an isomorphism of algebras, and passage to matrices over the
algebra -- and proves that the tensor product respects Brauer equivalence, so that it descends to
{name}`BrauerGroup` $`K`.

The group law itself is deliberately not installed here. Multiplication, commutativity,
associativity and the identity are all available from the statements below, but the inverse is not:
it rests on the separate opposite isomorphism
$`A \otimes_K A^{\mathrm{op}} \simeq_{K\text{-alg}} M_{\operatorname{finrank}_K(A)}(K)`, which
belongs to the theory of the Azumaya map rather than to the Brauer-equivalence bookkeeping done
here. So {name}`BrauerGroup` $`K` is left as Mathlib's bare quotient here, and the group structure
is installed in {module -checked}`TauCeti.Algebra.BrauerGroup.Group`. Which algebras are in the
identity class is the subject of {module -checked}`TauCeti.Algebra.BrauerGroup.Trivial`, which
builds on this file.

## Matrix absorption

The one genuine computation is
$`M_m(A) \otimes_K M_n(B) \simeq_{K\text{-alg}} M_{mn}(A \otimes_K B)`. It is not proved here: it is
Mathlib's Kronecker product of matrix algebras, {name}`Matrix.kroneckerTMulAlgEquiv`, whose target
is indexed by {forward_lean}`Fin m × Fin n`, transported along {name}`finProdFinEquiv` to the
{forward_lean}`Fin (m * n)` indexing that {name}`IsBrauerEquivalent` is stated in. Since neither
central simplicity nor positivity of the sizes enters, it is stated in that generality first, as
{name}`Matrix.kroneckerTMulFinAlgEquiv`, over any commutative semiring and any two algebras over it;
{forward}`TauCeti.CSA.tensorProductMatrixAlgEquiv` is the bundled {name}`CSA` reading that Brauer
equivalence consumes. Everything about the tensor product below is a consequence of it and of the
transport {name}`Algebra.TensorProduct.congr`.

## Universes

{name}`CSA`, at universes $`u` and $`v` over $`K`, places the algebra in a universe $`v` of its own,
and {name}`IsBrauerEquivalent` compares two algebras in the _same_ $`v`. The general lemmas below
are therefore stated for an arbitrary $`v`, but every statement mentioning the base field --
{forward}`TauCeti.CSA.base`, and so {forward}`TauCeti.isBrauerEquivalent_tensorProduct_base` --
needs $`v = u`, since the universe $`u` of $`K` cannot be moved. This is not a restriction in
practice: {name}`BrauerGroup` $`K` is the interesting object at $`v = u`.

## Main definitions

* {forward}`TauCeti.CSA.of`: an algebra with the three central-simple instances, as a term of
  {name}`CSA` $`K`; {forward}`TauCeti.CSA.base` $`K` is $`K` itself.
* {forward}`TauCeti.CSA.matrix` $`A` $`n` and {forward}`TauCeti.CSA.tensorProduct` $`A` $`B`:
  $`M_n(A)` and $`A \otimes_{K} B` as terms of {name}`CSA` $`K`.
  The underlying type of each is the expected one by definition.
* {name}`Matrix.kroneckerTMulFinAlgEquiv`: matrix absorption
  $`M_m(A) \otimes_R M_n(B) \simeq_{R\text{-alg}} M_{mn}(A \otimes_R B)` for arbitrary algebras and
  sizes, and {forward}`TauCeti.CSA.tensorProductMatrixAlgEquiv`, its bundled {name}`CSA` reading.

## Main results

* {forward}`TauCeti.IsBrauerEquivalent.of_algEquiv` and
  {forward}`TauCeti.isBrauerEquivalent_matrix`: the two moves that leave a Brauer class unchanged --
  an isomorphism of algebras, and passage to matrices over the algebra. The second is the reason
  {name}`IsBrauerEquivalent` is coarser than isomorphism, and it is what makes the Brauer class of a
  split algebra the identity.
* {forward}`TauCeti.isBrauerEquivalent_tensorProduct_congr`: *the tensor product respects Brauer
  equivalence*, so it descends to {name}`BrauerGroup` $`K`. With
  {forward}`TauCeti.isBrauerEquivalent_tensorProduct_comm`,
  {forward}`TauCeti.isBrauerEquivalent_tensorProduct_assoc` and
  {forward}`TauCeti.isBrauerEquivalent_tensorProduct_base` this is the commutative-monoid half of
  the group law.

## References

* P. Gille, T. Szamuely, _Central Simple Algebras and Galois Cohomology_, CUP (2006), §2.4.
* R. S. Pierce, _Associative Algebras_, Springer GTM 88 (1982), Chapter 12.
-/

public section

open scoped TensorProduct

universe u v

namespace TauCeti

variable (K : Type u) [Field K]

/-! ### Constructing central simple algebras -/

namespace CSA

/-- A finite-dimensional central simple {lean}`K`-algebra, bundled as a term of Mathlib's
{lean}`CSA K`.

Mathlib's {lean}`CSA K` carries its algebra as an {lean}`AlgCat K` together with three instance
fields; this is the constructor turning the unbundled hypotheses used everywhere else into that
bundling. It is an {name (full := Lean.Parser.Command.abbrev)}`abbrev` so that the carrier of
{lean}`TauCeti.CSA.of K A` is reducibly {lean}`A`, and instances stated for {lean}`A` are found for
it. -/
abbrev of (A : Type v) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] : CSA.{u, v} K where
  toAlgCat := AlgCat.of K A

theorem coe_of (A : Type v) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] : (of K A : Type v) = A :=
  rfl

/-- The base field as a central simple algebra over itself. This is the Brauer class of the split
algebras, and the intended identity of {lean}`BrauerGroup K`. -/
abbrev base : CSA.{u, u} K := of K K

variable {K}

/-- The $`n \times n` matrices over a central simple {lean}`K`-algebra, again a central simple
{lean}`K`-algebra. Brauer equivalence is exactly the relation that identifies this with {lean}`A`
({forward}`TauCeti.isBrauerEquivalent_matrix`). -/
abbrev matrix (A : CSA.{u, v} K) (n : ℕ) [NeZero n] : CSA.{u, v} K :=
  of K (Matrix (Fin n) (Fin n) A)

/-- The tensor product of two central simple {lean}`K`-algebras, again a central simple
{lean}`K`-algebra by {name}`Algebra.IsCentral.tensorProduct_of_field` and
{name}`IsSimpleRing.tensorProduct`. This is the operation that descends to the group law on
{lean}`BrauerGroup K` ({forward}`TauCeti.isBrauerEquivalent_tensorProduct_congr`). -/
abbrev tensorProduct (A B : CSA.{u, v} K) : CSA.{u, v} K :=
  of K (A ⊗[K] B)

end CSA

/-! ### The two moves that preserve a Brauer class -/

/-- *An isomorphism of algebras is a Brauer equivalence*: take one-by-one matrices on both
sides. -/
theorem IsBrauerEquivalent.of_algEquiv {A B : CSA.{u, v} K} (e : A ≃ₐ[K] B) :
    IsBrauerEquivalent A B :=
  ⟨1, 1, one_ne_zero, one_ne_zero, ⟨e.mapMatrix (m := Fin 1)⟩⟩

/-- *Passing to matrices does not change the Brauer class.* This is the move making Brauer
equivalence strictly coarser than isomorphism -- $`M_n(A)` and {lean}`A` are almost never
isomorphic, their dimensions differing by a factor of $`n^2` -- and it is why $`M_n(K)` will be the
identity class: it is $`M_n` of the identity algebra.

The witness is the smallest one available, $`M_1(M_n(A)) \simeq_{\mathrm{alg}} M_n(A)`, which is
{name}`Matrix.compAlgEquiv` followed by the reindexing {lean}`Fin 1 × Fin n ≃ Fin n`. -/
theorem isBrauerEquivalent_matrix (A : CSA.{u, v} K) (n : ℕ) [NeZero n] :
    IsBrauerEquivalent (CSA.matrix A n) A :=
  ⟨1, n, one_ne_zero, NeZero.ne n,
    ⟨(Matrix.compAlgEquiv (Fin 1) (Fin n) A K).trans
      (Matrix.reindexAlgEquiv K A (finProdFinEquiv.trans (finCongr (one_mul n))))⟩⟩

/-- Matrix algebras over Brauer equivalent algebras are Brauer equivalent, in any two sizes. -/
theorem isBrauerEquivalent_matrix_congr {A B : CSA.{u, v} K} (h : IsBrauerEquivalent A B)
    (m n : ℕ) [NeZero m] [NeZero n] :
    IsBrauerEquivalent (CSA.matrix A m) (CSA.matrix B n) :=
  ((isBrauerEquivalent_matrix K A m).trans h).trans (isBrauerEquivalent_matrix K B n).symm

/-! ### Matrix absorption -/

variable {K}

/-- *Matrix absorption* for central simple algebras:
$`M_m(A) \otimes_K M_n(B) \simeq_{K\text{-alg}} M_{mn}(A \otimes_K B)` as an isomorphism of terms of
{lean}`CSA K`. This is {name}`Matrix.kroneckerTMulFinAlgEquiv`, read through the constructors
{name}`TauCeti.CSA.matrix` and {name}`TauCeti.CSA.tensorProduct`, whose underlying types are the
expected ones by definition. -/
def CSA.tensorProductMatrixAlgEquiv (A B : CSA.{u, v} K) (m n : ℕ) [NeZero m] [NeZero n] :
    CSA.tensorProduct (CSA.matrix A m) (CSA.matrix B n) ≃ₐ[K]
      CSA.matrix (CSA.tensorProduct A B) (m * n) :=
  Matrix.kroneckerTMulFinAlgEquiv m n K A B

variable (K)

/-! ### The tensor product of Brauer classes -/

/-- *The tensor product respects Brauer equivalence*, so it descends to a binary operation on
{lean}`BrauerGroup K`. -/
theorem isBrauerEquivalent_tensorProduct_congr {A A' B B' : CSA.{u, v} K}
    (hA : IsBrauerEquivalent A A') (hB : IsBrauerEquivalent B B') :
    IsBrauerEquivalent (CSA.tensorProduct A B) (CSA.tensorProduct A' B') := by
  obtain ⟨m, m', hm, hm', ⟨eA⟩⟩ := hA
  obtain ⟨n, n', hn, hn', ⟨eB⟩⟩ := hB
  have : NeZero m := ⟨hm⟩
  have : NeZero m' := ⟨hm'⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero n' := ⟨hn'⟩
  exact ⟨m * n, m' * n', Nat.mul_ne_zero hm hn, Nat.mul_ne_zero hm' hn',
    ⟨(CSA.tensorProductMatrixAlgEquiv A B m n).symm.trans
      ((Algebra.TensorProduct.congr eA eB).trans
        (CSA.tensorProductMatrixAlgEquiv A' B' m' n'))⟩⟩

/-- The tensor product of central simple algebras is commutative up to Brauer equivalence -- indeed
up to isomorphism, by {name}`Algebra.TensorProduct.comm`. -/
theorem isBrauerEquivalent_tensorProduct_comm (A B : CSA.{u, v} K) :
    IsBrauerEquivalent (CSA.tensorProduct A B) (CSA.tensorProduct B A) :=
  IsBrauerEquivalent.of_algEquiv K (Algebra.TensorProduct.comm K A B)

/-- The tensor product of central simple algebras is associative up to Brauer equivalence -- indeed
up to isomorphism, by {name}`Algebra.TensorProduct.assoc`. -/
theorem isBrauerEquivalent_tensorProduct_assoc (A B C : CSA.{u, v} K) :
    IsBrauerEquivalent (CSA.tensorProduct (CSA.tensorProduct A B) C)
      (CSA.tensorProduct A (CSA.tensorProduct B C)) :=
  IsBrauerEquivalent.of_algEquiv K (Algebra.TensorProduct.assoc K K K A B C)

/-- The base field is the identity for the tensor product, up to Brauer equivalence -- indeed up to
isomorphism, by {name}`Algebra.TensorProduct.rid`. -/
theorem isBrauerEquivalent_tensorProduct_base (A : CSA.{u, u} K) :
    IsBrauerEquivalent (CSA.tensorProduct A (CSA.base K)) A :=
  IsBrauerEquivalent.of_algEquiv K (Algebra.TensorProduct.rid K K A)

end TauCeti
