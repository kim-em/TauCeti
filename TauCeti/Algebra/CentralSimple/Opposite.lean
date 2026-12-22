/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.CentralSimple.Degree` is imported publicly: it supplies the dimension count
-- `TauCeti.Algebra.finrank_tensorProduct_mulOpposite` that the surjectivity proof below runs on,
-- and it re-exports `TauCeti.Algebra.CentralSimple.TensorProduct`, and with it the simplicity
-- instance `IsSimpleRing.tensorProduct` that makes `A ⊗[K] Aᵐᵒᵖ` simple -- the fact the
-- whole file rests on -- as well as `Mathlib.RingTheory.TensorProduct.Basic` (the `⊗[K]` notation
-- and the algebra structure on `A ⊗[K] Aᵐᵒᵖ`, both of which occur in the statements below) and
-- `Mathlib.Algebra.Central.Basic`, which is why none of those is imported again here.
public import TauCeti.Algebra.CentralSimple.Degree
-- `AlgHom.mulLeftRight` and `IsAzumaya` appear in the statements below.
public import Mathlib.Algebra.Azumaya.Defs
-- `TauCeti.LinearAlgebra.Matrix.ToLin` is imported publicly for the matrix half of the opposite
-- isomorphism, `TauCeti.Algebra.endAlgEquivMatrix`; it re-exports
-- `Mathlib.LinearAlgebra.Matrix.ToLin` and with it the `Matrix` occurring in the statements below.
public import TauCeti.LinearAlgebra.Matrix.ToLin
-- Non-public: the dimension count for a space of linear maps and the rank-nullity consequence that
-- an injective linear map between equidimensional spaces is surjective are used only inside proofs,
-- so downstream importers do not pay for them.
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.TensorProduct.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The opposite isomorphism $`A \otimes_{K} A^{mop} \simeq_{K\text{-alg}} M_n(K)`

Let $`A` be a finite-dimensional central simple algebra over a field $`K`, of dimension $`n` over
$`K`. This file proves that the *Azumaya map*

{name}`AlgHom.mulLeftRight` $`K\ A`, of type
$`A \otimes_{K} A^{mop} \to_{K\text{-alg}} \operatorname{End}_K(A)`,
$`a \otimes b \mapsto (x \mapsto a \cdot x \cdot \operatorname{unop}(b))`,

is an isomorphism, and combines it with a choice of $`K`-basis of $`A` to write

$`A \otimes_{K} A^{mop} \simeq_{K\text{-alg}} \operatorname{Matrix}(\operatorname{Fin}(n), \operatorname{Fin}(n), K)`.

This is the fact that makes the class of $`A^{mop}` the inverse of the class of $`A` in the Brauer
group: the tensor product of $`A` with its opposite is a full matrix algebra, hence Brauer-trivial.

The matrix size is $`n = \operatorname{finrank}_K(A)`, *not* the degree: for a central simple
algebra of degree $`d` one has $`\operatorname{finrank}_K(A) = d^2`, so this is
{forward_lean}`Matrix (Fin (d ^ 2)) (Fin (d ^ 2)) K`. The dimension and degree counts this rests on
are general facts about $`A \otimes_{K} A^{mop}` and live with the rest of the degree API, as
{name}`TauCeti.Algebra.finrank_tensorProduct_mulOpposite` and
{name}`TauCeti.Algebra.deg_tensorProduct_mulOpposite`.

## The proof

Both halves of bijectivity are cheap once the right facts are in place, and neither is a
computation with the map.

_Injectivity_ is simplicity: $`A^{mop}` is simple because $`A` is, so $`A \otimes_{K} A^{mop}` is
simple by {name}`IsSimpleRing.tensorProduct` (this is where centrality of $`A` enters), and a ring
homomorphism out of a simple ring into a nontrivial ring is injective ({name}`RingHom.injective`).
No finite-dimensionality is used here, and the half is stated on its own as
{forward}`IsSimpleRing.mulLeftRight_injective`.

_Surjectivity_ is a dimension count: $`A \otimes_{K} A^{mop}` and $`\operatorname{End}_K(A)` both
have dimension $`n^2` over $`K`, so an injective $`K`-linear map between them is surjective. This is
the only place finite-dimensionality is needed, and it is essential: for an infinite-dimensional
central simple algebra the Azumaya map is injective but need not be surjective.

Centrality enters only through the first half, and it cannot be dropped there. Take
$`A = \mathbb{C}` over $`K = \mathbb{R}`, which is simple and finite-dimensional but not central.
Then $`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C}^{mop}` is not simple: multiplication
$`a \otimes b \mapsto a \cdot b` is an $`\mathbb{R}`-algebra map onto $`\mathbb{C}` whose kernel
contains the nonzero element $`i \otimes 1 - 1 \otimes i`. Injectivity genuinely fails, and so does
the conclusion: because $`\mathbb{C}` is commutative the Azumaya map has image the scalar
multiplications, a $`2`-dimensional subalgebra of the $`4`-dimensional {lean}`Module.End ℝ ℂ`.

## Main results

* {forward}`IsSimpleRing.mulLeftRight_injective`: *the Azumaya map of a central simple algebra is
  injective*, with no finiteness hypothesis, and
  {forward}`IsSimpleRing.mulLeftRight_bijective`: *for a finite-dimensional one it is bijective*,
  with its packaging {forward}`IsSimpleRing.isAzumaya`: such an algebra is an Azumaya algebra over
  its base field.
* {forward}`TauCeti.Algebra.tensorOpAlgEquivEnd`: the resulting isomorphism
  $`A \otimes_{K} A^{mop} \simeq_{K\text{-alg}} \operatorname{End}_K(A)`.
* {forward}`TauCeti.Algebra.tensorOpAlgEquivMatrix`: *the opposite isomorphism*
  $`A \otimes_{K} A^{mop} \simeq_{K\text{-alg}} \operatorname{Matrix}(\operatorname{Fin}(n), \operatorname{Fin}(n), K)`
  for any $`n` with $`\operatorname{finrank}_K(A) = n`.

The last two are stated for an {name}`IsAzumaya` instance on $`K` and $`A`, which is all their
construction uses: bijectivity of the Azumaya map is the field {name}`IsAzumaya.bij`, and the
finiteness the matrix half needs is the {name}`Module.Finite` hypothesis on $`K` and $`A` that
{name}`IsAzumaya` extends. Over a field this
is not a wider class -- an Azumaya $`K`-algebra is exactly a finite-dimensional central simple one
-- but it is the hypothesis the construction actually reads, and the one already carried by an
algebra known to be Azumaya for some other reason (Mathlib's
{name (scope := "Mathlib.Algebra.Azumaya.Matrix")}`IsAzumaya.matrix`,
{name (scope := "Mathlib.Algebra.Azumaya.Basic")}`IsAzumaya.of_AlgEquiv`). For a central simple $`A`
the way in is {forward}`IsSimpleRing.isAzumaya`, installed with {tactic}`haveI`.

{forward}`TauCeti.Algebra.tensorOpAlgEquivEnd` uses nothing else, so it is stated over the
commutative semiring $`K` and semiring $`A` that {name}`IsAzumaya` itself is defined over. Only the
matrix half needs a field, to read the isomorphism off a basis.

The real quaternions run all of this concretely in
{module -checked}`TauCeti.Algebra.CentralSimple.Quaternion`.

## Implementation notes

{forward}`IsSimpleRing.isAzumaya` is deliberately *not* an instance. Mathlib's
{name (scope := "Mathlib.Algebra.Azumaya.Basic")}`Algebra.IsCentral.instIsAzumaya` goes the other
way, deducing {name}`Algebra.IsCentral` (for $`K` and $`A`) from {name}`IsAzumaya` (for $`K` and
$`A`); registering the converse as an instance would let typeclass search cycle between the two.
Apply it with {tactic}`haveI` where an {name}`IsAzumaya` hypothesis is wanted, as the worked example
at the end of this file does: it installs {forward}`IsSimpleRing.isAzumaya` with {tactic}`haveI`,
then applies {forward}`TauCeti.Algebra.tensorOpAlgEquivMatrix` to $`K`, $`A` and the hypothesis
$`\operatorname{finrank}_K(A) = n`.

{forward}`TauCeti.Algebra.tensorOpAlgEquivMatrix` takes the matrix size as a parameter $`n` together
with a proof $`\operatorname{finrank}_K(A) = n`, rather than using $`\operatorname{finrank}_K(A)`
itself. Instantiating $`n` at $`\operatorname{finrank}_K(A)` and the hypothesis hn at {name}`rfl`
recovers the unparametrized form, while the parametrized one is what makes the quaternion example
(where the dimension is $`4` on the nose) come out without reindexing. Its second half is
{name}`TauCeti.Algebra.endAlgEquivMatrix`, which involves neither an algebra structure nor central
simplicity and so lives with the linear algebra, in {module}`TauCeti.LinearAlgebra.Matrix.ToLin`;
nothing downstream should depend on which basis it chooses.

## References

See P. Gille, T. Szamuely, _Central Simple Algebras and Galois Cohomology_, Section 2.4, and
R. S. Pierce, _Associative Algebras_, GTM 88, Chapter 12.
-/

public section

open scoped TensorProduct

/-! ### The Azumaya map is bijective -/

namespace IsSimpleRing

variable (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A]

/-- *The Azumaya map of a central simple algebra is injective*: $`A \otimes_{K} A^{mop}` is a simple
ring ({name}`IsSimpleRing.tensorProduct`, which is where centrality of {lean}`A` enters), and a ring
homomorphism out of a simple ring into a nontrivial ring is injective.

No finite-dimensionality is used, and none should be added: this half of
{forward}`IsSimpleRing.mulLeftRight_bijective` holds for an infinite-dimensional central simple
algebra too, where the Azumaya map is injective but need not be surjective. -/
theorem mulLeftRight_injective : Function.Injective (AlgHom.mulLeftRight K A) :=
  RingHom.injective (AlgHom.mulLeftRight K A : (A ⊗[K] Aᵐᵒᵖ) →+* Module.End K A)

variable [FiniteDimensional K A]

/-- *The Azumaya map of a finite-dimensional central simple algebra is bijective*: for {lean}`A`
central simple and finite-dimensional over a field {lean}`K`, the map

{lean}`AlgHom.mulLeftRight K A : A ⊗[K] Aᵐᵒᵖ →ₐ[K] Module.End K A`,
$`a \otimes b \mapsto (x \mapsto a \cdot x \cdot \operatorname{unop}(b))`,

is a bijection.

Injectivity is {name}`IsSimpleRing.mulLeftRight_injective`, which holds for any central simple
{lean}`A`, finite-dimensional or not. Finite-dimensionality is used only for surjectivity, where it
makes the two sides equidimensional {lean}`K`-vector spaces. -/
theorem mulLeftRight_bijective : Function.Bijective (AlgHom.mulLeftRight K A) := by
  have hdim : Module.finrank K (A ⊗[K] Aᵐᵒᵖ) = Module.finrank K (Module.End K A) := by
    rw [TauCeti.Algebra.finrank_tensorProduct_mulOpposite, Module.finrank_linearMap, sq]
  exact ⟨mulLeftRight_injective K A, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (AlgHom.mulLeftRight K A).toLinearMap)).mp (mulLeftRight_injective K A)⟩

/-- *A finite-dimensional central simple algebra is an Azumaya algebra* over its base field.

This is not an instance. Mathlib's
{name (scope := "Mathlib.Algebra.Azumaya.Basic")}`Algebra.IsCentral.instIsAzumaya` deduces
{lean}`Algebra.IsCentral K A` from {lean}`IsAzumaya K A`, so making the converse an instance would
let typeclass search cycle between the two; use {tactic}`haveI := IsSimpleRing.isAzumaya K A` where
an {name}`IsAzumaya` hypothesis is wanted. -/
theorem isAzumaya : IsAzumaya K A where
  bij := mulLeftRight_bijective K A

end IsSimpleRing

namespace TauCeti

/-! ### The opposite isomorphism -/

namespace Algebra

section Azumaya

variable (K : Type*) [CommSemiring K] (A : Type*) [Semiring A] [Algebra K A] [IsAzumaya K A]

/-- The Azumaya map of an Azumaya algebra, promoted to an isomorphism
{lean}`A ⊗[K] Aᵐᵒᵖ ≃ₐ[K] Module.End K A`. Its value on a pure tensor is
{forward}`TauCeti.Algebra.tensorOpAlgEquivEnd_tmul_apply`.

Bijectivity is the field {name}`IsAzumaya.bij`, so this needs no hypothesis beyond
{lean}`IsAzumaya K A`, and in particular no field and no finiteness: it is stated over the
commutative semiring {lean}`K` that {name}`IsAzumaya` itself is defined over. For a
finite-dimensional central simple {lean}`A` over a field the hypothesis is
{name}`IsSimpleRing.isAzumaya` applied to $`K` and $`A`, which is not an instance and has to be
installed by hand: {tactic}`haveI := IsSimpleRing.isAzumaya K A`. -/
noncomputable def tensorOpAlgEquivEnd : A ⊗[K] Aᵐᵒᵖ ≃ₐ[K] Module.End K A :=
  AlgEquiv.ofBijective (AlgHom.mulLeftRight K A) IsAzumaya.bij

/-- The Azumaya isomorphism {name}`TauCeti.Algebra.tensorOpAlgEquivEnd` sends a pure tensor
{lean}`a ⊗ₜ[K] b` to the endomorphism $`x \mapsto a \cdot x \cdot \operatorname{unop}(b)`, since it
is {name}`AlgHom.mulLeftRight` underneath. Pure tensors span $`A \otimes_{K} A^{mop}`, so this
determines the isomorphism, and it is the only computation rule it needs. -/
@[simp]
theorem tensorOpAlgEquivEnd_tmul_apply (a : A) (b : Aᵐᵒᵖ) (x : A) :
    tensorOpAlgEquivEnd K A (a ⊗ₜ[K] b) x = a * x * b.unop :=
  AlgHom.mulLeftRight_apply K A a b x

end Azumaya

variable (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A] [IsAzumaya K A]

/-- *The opposite isomorphism.* An Azumaya {lean}`K`-algebra {lean}`A` of dimension {lean}`n` --
over a field, a finite-dimensional central simple algebra -- satisfies
{lean}`A ⊗[K] Aᵐᵒᵖ ≃ₐ[K] Matrix (Fin n) (Fin n) K`: the tensor product of a central simple algebra
with its opposite is a full matrix algebra, which is what makes the Brauer class of $`A^{mop}` the
inverse of that of {lean}`A`. The finiteness needed to read a matrix off is the
{lean}`Module.Finite K A` that {name}`IsAzumaya` extends; for a central simple {lean}`A`, install
the hypothesis with {tactic}`haveI := IsSimpleRing.isAzumaya K A`.

The size is the *dimension* {lean}`n = Module.finrank K A`, not the degree
{lean}`TauCeti.Algebra.deg K A`; the two are related by {name}`TauCeti.Algebra.deg_sq`, and the
resulting degree count is {name}`TauCeti.Algebra.deg_tensorProduct_mulOpposite`. The dimension is
taken as a parameter so that a caller who already knows it as a numeral, as in
{name (scope := "TauCeti.Algebra.CentralSimple.Quaternion")}`TauCeti.Quaternion.tensorSelfAlgEquivMatrix`,
gets that numeral back with no reindexing.

This is {name}`TauCeti.Algebra.tensorOpAlgEquivEnd` followed by
{name}`TauCeti.Algebra.endAlgEquivMatrix`, as recorded by
{forward}`TauCeti.Algebra.tensorOpAlgEquivMatrix_apply`. -/
noncomputable def tensorOpAlgEquivMatrix {n : ℕ} (hn : Module.finrank K A = n) :
    A ⊗[K] Aᵐᵒᵖ ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
  (tensorOpAlgEquivEnd K A).trans (endAlgEquivMatrix K A hn)

/-- The opposite isomorphism is the Azumaya isomorphism {name}`TauCeti.Algebra.tensorOpAlgEquivEnd`
followed by {name}`TauCeti.Algebra.endAlgEquivMatrix`. This is the only handle on it: which basis
{name}`TauCeti.Algebra.endAlgEquivMatrix` chooses is deliberately opaque, so there is no lemma
computing matrix entries. Together with {name}`TauCeti.Algebra.tensorOpAlgEquivEnd_tmul_apply` it
identifies the image of a pure tensor as the matrix of
$`x \mapsto a \cdot x \cdot \operatorname{unop}(b)`. -/
@[simp]
theorem tensorOpAlgEquivMatrix_apply {n : ℕ} (hn : Module.finrank K A = n) (x : A ⊗[K] Aᵐᵒᵖ) :
    tensorOpAlgEquivMatrix K A hn x = endAlgEquivMatrix K A hn (tensorOpAlgEquivEnd K A x) :=
  AlgEquiv.trans_apply _ _ x

end Algebra

/-! ### Worked example: the base field -/

section Examples

variable (K : Type*) [Field K]

/-- The base field itself: `K ⊗[K] Kᵐᵒᵖ` is `1 × 1` matrices over `K`. This is also how a central
simple algebra reaches `TauCeti.Algebra.tensorOpAlgEquivMatrix` in general -- by installing
`IsSimpleRing.isAzumaya`, which is not an instance. -/
noncomputable example : K ⊗[K] Kᵐᵒᵖ ≃ₐ[K] Matrix (Fin 1) (Fin 1) K :=
  haveI := IsSimpleRing.isAzumaya K K
  Algebra.tensorOpAlgEquivMatrix K K (Module.finrank_self K)

end Examples

end TauCeti
