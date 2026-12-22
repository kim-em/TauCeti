/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.BrauerGroup.Basic` is imported publicly: the bundling `TauCeti.CSA.of` and the
-- base field `TauCeti.CSA.base` occur in the statements below, and the two moves that leave a
-- Brauer class unchanged, `TauCeti.IsBrauerEquivalent.of_algEquiv` and
-- `TauCeti.isBrauerEquivalent_matrix`, are what the triviality proofs run on. It re-exports
-- `Mathlib.Algebra.BrauerGroup.Defs` (hence `CSA`, `IsBrauerEquivalent` and `BrauerGroup`), the two
-- halves of the central simple structure on a full matrix algebra, which is what bundles `Mₙ(K)`
-- as a term of `CSA K`, and `Mathlib.Data.Matrix.Composition`, hence the matrix identity
-- `Mₚ(Mᵩ(R)) ≃ₐ Mₚ˟ᵩ(R)` used in a proof below; that is why none of those is imported again here.
public import TauCeti.Algebra.BrauerGroup.Basic
-- `TauCeti.Algebra.CentralSimple.End` is imported publicly: its simplicity instance
-- `IsSimpleRing.moduleEnd_of_field`, together with the centrality instance it re-exports
-- from `Mathlib.Algebra.Central.End`, is what bundles `End_K V` as a term of `CSA K` in the
-- statements below.
public import TauCeti.Algebra.CentralSimple.End
-- `TauCeti.Algebra.CentralSimple.Opposite` is imported publicly: `A ⊗[K] Aᵐᵒᵖ` occurs in a
-- statement below, and this module supplies the central simple structure making it a `CSA`, as
-- well as the isomorphism `TauCeti.Algebra.tensorOpAlgEquivMatrix` that splits it.
-- It also re-exports `TauCeti.LinearAlgebra.Matrix.ToLin`, and with it
-- `TauCeti.Algebra.endAlgEquivMatrix`.
public import TauCeti.Algebra.CentralSimple.Opposite
-- `TauCeti.Algebra.IsSplittingField` occurs in the statements below.
public import TauCeti.Algebra.CentralSimple.Splitting
-- Non-public: the prime field of the worked example is used only inside a proof, so downstream
-- importers do not pay for it.
import Mathlib.Algebra.Field.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Brauer triviality

Two finite-dimensional central simple $`K`-algebras are *Brauer equivalent* when they become
isomorphic after passing to matrix algebras over them (Mathlib's {name}`IsBrauerEquivalent`), and
{name}`BrauerGroup` of $`K` is the quotient of {forward_lean}`CSA K` by that relation. Mathlib
stops there: the quotient carries no group structure yet, and
{module}`TauCeti.Algebra.BrauerGroup.Basic` supplies the constructors and the two moves that leave
a Brauer class unchanged. This file builds the part of the theory the identity element of that
group will rest on -- which algebras are *Brauer trivial*, that is, equivalent to $`K` itself --
and reads off the first two computations of a Brauer group.

The engine is a single observation. An algebra *split by $`K`*, in the sense of
{name}`TauCeti.Algebra.IsSplittingField`, is a matrix algebra $`M_p(K)`, and any two matrix algebras
over $`K` become isomorphic after one more round of matrices: $`M_q(M_p(K))` and $`M_p(M_q(K))` are
both the matrix algebra over $`K` indexed by a product of {forward_lean}`Fin p` and
{forward_lean}`Fin q`, in the two orders, and transposing the two factors matches them up. So the
algebras split by $`K` form a _single_ Brauer class, and each of the three named Brauer-trivial
algebras is trivial because it is already known to be a matrix algebra over $`K`: a full matrix
algebra $`M_n(K)` by definition, the endomorphism algebra $`\operatorname{End}_K V` of a nonzero
finite-dimensional vector space by a choice of basis ({name}`TauCeti.Algebra.endAlgEquivMatrix`),
and $`A \otimes_{K} A^{mop}` for a finite-dimensional central simple $`A` by the Azumaya isomorphism
({name}`TauCeti.Algebra.tensorOpAlgEquivMatrix`).

The last of these is why the Brauer group will have inverses: it says the class of $`A^{mop}` is
inverse to the class of $`A`, once the multiplication induced by $`\otimes_{K}` is known to descend
to classes.

## Main definitions

* {forward}`TauCeti.IsBrauerTrivial`: Brauer equivalence to the base field.

## Main results

* {forward}`TauCeti.isBrauerEquivalent_of_isSplittingField`: *two algebras split by $`K` are Brauer
  equivalent*, with {forward}`TauCeti.isBrauerTrivial_of_isSplittingField` the form having the base
  field on one side.
* {forward}`TauCeti.isBrauerTrivial_matrix`, {forward}`TauCeti.isBrauerTrivial_end` and
  {forward}`TauCeti.isBrauerTrivial_tensorOp`: the three Brauer-trivial algebras named above.
* {forward}`TauCeti.subsingleton_brauerGroup_of_forall_isSplittingField`: *a field splitting every
  central simple algebra over it has trivial Brauer group*, from which
  {forward}`TauCeti.subsingleton_brauerGroup_of_isAlgClosed` and
  {forward}`TauCeti.subsingleton_brauerGroup_of_finite`: *the Brauer group of an algebraically
  closed field, and of a finite field, is trivial.*

## Implementation notes

{forward}`TauCeti.IsBrauerTrivial` compares an algebra with {name}`TauCeti.CSA.base` of $`K`, so it
is stated for a {forward_lean}`CSA.{u, u} K`, an algebra in the universe of its own base field.
That is not a restriction on the mathematics -- a finite-dimensional $`K`-algebra has a model in
{forward_lean}`Type u` -- but Mathlib's {name}`IsBrauerEquivalent` relates two algebras in one
universe, and $`K` lives in {forward_lean}`Type u`. The statements that do not mention $`K` itself
as an algebra, including the two Brauer-group computations, stay at the full generality of
{forward_lean}`BrauerGroup.{u, v}`.

The two splitting facts {forward}`TauCeti.Algebra.isSplittingField_end` and
{forward}`TauCeti.Algebra.isSplittingField_tensorOp` are proved here rather than with the rest of
the splitting API, because they consume the simplicity of an endomorphism algebra and the Azumaya
isomorphism, which sit above {module}`TauCeti.Algebra.CentralSimple.Splitting` in the import order.

The converse of {forward}`TauCeti.isBrauerTrivial_of_isSplittingField` -- that a Brauer-trivial
algebra is split -- is *not* proved here, and is not a formal consequence of these lemmas: it needs
the uniqueness of the Wedderburn data, which sits above this file in the import order. It is
{name (scope := "TauCeti.Algebra.BrauerGroup.Splitting")}`TauCeti.Algebra.isSplittingField_self_of_isBrauerTrivial`,
in {module -checked}`TauCeti.Algebra.BrauerGroup.Splitting`. Nothing below uses it, and in
particular the two Brauer-group computations go through the splitting side only.

## References

See P. Gille, T. Szamuely, _Central Simple Algebras and Galois Cohomology_, Section 2.4, and
R. S. Pierce, _Associative Algebras_, GTM 88, Chapter 12.
-/

public section

namespace TauCeti

open scoped TensorProduct

universe u v

variable (K : Type u) [Field K]

/-- A finite-dimensional central simple {lean}`K`-algebra is *Brauer trivial* when it is Brauer
equivalent to the base field, that is, when its Brauer class is the one that will be the identity
of {lean}`BrauerGroup K`.

Every algebra split by {lean}`K` is Brauer trivial
({forward}`TauCeti.isBrauerTrivial_of_isSplittingField`); the converse needs the uniqueness of the
Wedderburn data and is
{name (scope := "TauCeti.Algebra.BrauerGroup.Splitting")}`TauCeti.Algebra.isSplittingField_self_of_isBrauerTrivial`,
proved in {module -checked}`TauCeti.Algebra.BrauerGroup.Splitting`. -/
abbrev IsBrauerTrivial {K : Type u} [Field K] (A : CSA.{u, u} K) : Prop :=
  IsBrauerEquivalent A (CSA.base K)

/-! ### The algebras split by the base field form one Brauer class -/

/-- The size of a matrix presentation of a nontrivial algebra is nonzero, because a $`0 \times 0`
matrix algebra is the zero ring. -/
theorem ne_zero_of_algEquiv_matrix {A : Type v} [Ring A] [Algebra K A] [Nontrivial A] {p : ℕ}
    (e : A ≃ₐ[K] Matrix (Fin p) (Fin p) K) : p ≠ 0 := by
  rintro rfl
  exact not_subsingleton A e.toEquiv.subsingleton

/-- *Two central simple algebras split by their own base field are Brauer equivalent.*

Writing $`A \simeq_{a} M_p(K)` and $`B \simeq_{a} M_q(K)`, both $`M_q(A)` and $`M_p(B)` are the
matrix algebra over {lean}`K` indexed by a product of {forward_lean}`Fin p` and
{forward_lean}`Fin q`, in the two orders, and transposing the two factors matches them up. -/
theorem isBrauerEquivalent_of_isSplittingField {A B : CSA.{u, v} K}
    (hA : Algebra.IsSplittingField K A K) (hB : Algebra.IsSplittingField K B K) :
    IsBrauerEquivalent A B := by
  obtain ⟨p, ⟨eA⟩⟩ := (Algebra.isSplittingField_self_iff K A).1 hA
  obtain ⟨q, ⟨eB⟩⟩ := (Algebra.isSplittingField_self_iff K B).1 hB
  refine ⟨q, p, ne_zero_of_algEquiv_matrix K eB, ne_zero_of_algEquiv_matrix K eA, ⟨?_⟩⟩
  exact eA.mapMatrix.trans <| (Matrix.compAlgEquiv (Fin q) (Fin p) K K).trans <|
    (Matrix.reindexAlgEquiv K K (Equiv.prodComm (Fin q) (Fin p))).trans <|
      (Matrix.compAlgEquiv (Fin p) (Fin q) K K).symm.trans eB.symm.mapMatrix

/-! ### The Brauer-trivial algebras -/

/-- *A full matrix algebra over {lean}`K` is Brauer trivial.* It is $`M_n` of the base field, so
this is the matrix move {name}`TauCeti.isBrauerEquivalent_matrix` applied to the class of {lean}`K`
itself. -/
theorem isBrauerTrivial_matrix (n : ℕ) [NeZero n] :
    IsBrauerTrivial (CSA.of K (Matrix (Fin n) (Fin n) K)) :=
  isBrauerEquivalent_matrix K (CSA.base K) n

/-- *An algebra split by its own base field is Brauer trivial*: it is isomorphic to a full matrix
algebra over {lean}`K`, so the two class-preserving moves compose to a Brauer equivalence with
{lean}`K`.

Over an algebra in the universe of {lean}`K` this is the statement wanted downstream; the version
for two algebras in an arbitrary universe, which cannot pass through {lean}`TauCeti.CSA.base K`
because {lean}`K` lives in {lean}`Type u`, is
{name}`TauCeti.isBrauerEquivalent_of_isSplittingField`. -/
theorem isBrauerTrivial_of_isSplittingField {A : Type u} [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hA : Algebra.IsSplittingField K A K) : IsBrauerTrivial (CSA.of K A) := by
  obtain ⟨p, ⟨e⟩⟩ := (Algebra.isSplittingField_self_iff K A).1 hA
  have : NeZero p := ⟨ne_zero_of_algEquiv_matrix K e⟩
  exact (IsBrauerEquivalent.of_algEquiv K (A := CSA.of K A)
    (B := CSA.of K (Matrix (Fin p) (Fin p) K)) e).trans (isBrauerTrivial_matrix K p)

section End

variable (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- *$`\operatorname{End}_K V` is split by {lean}`K`*: a choice of basis of {lean}`V` presents it as
the matrix algebra of size {lean}`Module.finrank K V`. -/
theorem Algebra.isSplittingField_end : Algebra.IsSplittingField K (Module.End K V) K :=
  (Algebra.isSplittingField_self_iff K _).2 ⟨_, ⟨Algebra.endAlgEquivMatrix K V rfl⟩⟩

variable [Nontrivial V]

/-- *The endomorphism algebra of a nonzero finite-dimensional vector space is Brauer trivial.*

This is the form in which triviality gets used downstream: the identity Brauer class is not only the
class of the abstract matrix algebras but the class of every $`\operatorname{End}_K V`, and
$`\operatorname{End}_K A` is what $`A \otimes_{K} A^{mop}` is isomorphic to. -/
theorem isBrauerTrivial_end : IsBrauerTrivial (CSA.of K (Module.End K V)) :=
  isBrauerTrivial_of_isSplittingField K (Algebra.isSplittingField_end K V)

end End

section Opposite

variable (A : Type u) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- *$`A \otimes_{K} A^{mop}` is split by {lean}`K`*: it is the matrix algebra of size
{lean}`Module.finrank K A`, by the Azumaya isomorphism
{name}`TauCeti.Algebra.tensorOpAlgEquivMatrix`. -/
theorem Algebra.isSplittingField_tensorOp : Algebra.IsSplittingField K (A ⊗[K] Aᵐᵒᵖ) K := by
  have := IsSimpleRing.isAzumaya K A
  exact (Algebra.isSplittingField_self_iff K _).2
    ⟨_, ⟨Algebra.tensorOpAlgEquivMatrix K A rfl⟩⟩

/-- *$`A \otimes_{K} A^{mop}` is Brauer trivial.*

This is what will make the class of $`A^{mop}` inverse to the class of {lean}`A`: once the tensor
product is known to descend to a multiplication of Brauer classes, this says the product of those
two classes is the identity. -/
theorem isBrauerTrivial_tensorOp : IsBrauerTrivial (CSA.of K (A ⊗[K] Aᵐᵒᵖ)) :=
  isBrauerTrivial_of_isSplittingField K (Algebra.isSplittingField_tensorOp K A)

end Opposite

/-! ### Fields with trivial Brauer group -/

/-- *A field that splits every central simple algebra over it has trivial Brauer group.*

Any two such algebras are Brauer equivalent by
{name}`TauCeti.isBrauerEquivalent_of_isSplittingField`, so there is only one Brauer class. This is
the common content of the two triviality criteria below; each supplies the splitting hypothesis from
a different property of {lean}`K`. -/
theorem subsingleton_brauerGroup_of_forall_isSplittingField
    (h : ∀ A : CSA.{u, v} K, Algebra.IsSplittingField K A K) :
    Subsingleton (BrauerGroup.{u, v} K) :=
  ⟨fun x y ↦ Quotient.inductionOn₂ x y fun A B ↦ Quotient.sound <|
    isBrauerEquivalent_of_isSplittingField K (h A) (h B)⟩

/-- *The Brauer group of an algebraically closed field is trivial.* Every finite-dimensional central
simple algebra over an algebraically closed field is a matrix algebra over it
({name}`TauCeti.Algebra.isSplittingField_of_isSepClosed`, with the extension taken to be the base
field itself), so there is only one Brauer class. -/
theorem subsingleton_brauerGroup_of_isAlgClosed [IsAlgClosed K] :
    Subsingleton (BrauerGroup.{u, v} K) :=
  subsingleton_brauerGroup_of_forall_isSplittingField K fun A ↦
    Algebra.isSplittingField_of_isSepClosed K A K

/-- *The Brauer group of a finite field is trivial.* A finite division ring is a field (little
Wedderburn), so the Wedderburn presentation of a central simple algebra over a finite field is
already a matrix algebra over that field ({name}`TauCeti.Algebra.isSplittingField_self_of_finite`);
again there is only one Brauer class. -/
theorem subsingleton_brauerGroup_of_finite [Finite K] : Subsingleton (BrauerGroup.{u, v} K) :=
  subsingleton_brauerGroup_of_forall_isSplittingField K fun A ↦
    Algebra.isSplittingField_self_of_finite K A

/-! ### Worked example -/

section Examples

/-- The Brauer group of a prime field is trivial: over `ZMod p` there is no central division
algebra other than `ZMod p` itself. -/
example (p : ℕ) [Fact p.Prime] : Subsingleton (BrauerGroup (ZMod p)) :=
  subsingleton_brauerGroup_of_finite (ZMod p)

end Examples

end TauCeti
