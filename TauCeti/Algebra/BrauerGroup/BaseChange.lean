/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.BrauerGroup.Group` is imported publicly: `BrauerGroup`, its `CommGroup`
-- structure, the class map `TauCeti.BrauerGroup.mk` and the constructor `TauCeti.CSA.op` all occur
-- in the statements below. It re-exports `TauCeti.Algebra.BrauerGroup.Trivial` and, through it,
-- `TauCeti.Algebra.BrauerGroup.Basic`, `TauCeti.IsBrauerTrivial`, `TauCeti.CSA.of`,
-- `TauCeti.CSA.base`, `TauCeti.CSA.tensorProduct` and `TauCeti.Algebra.IsSplittingField`, which is
-- why none of those is imported again here.
public import TauCeti.Algebra.BrauerGroup.Group
-- `TauCeti.Algebra.CentralSimple.BaseChange` is imported publicly: it is what makes `L ⊗[K] A`
-- visible to instance search as a central simple `L`-algebra, so that `TauCeti.CSA.baseChange`
-- below typechecks, and it re-exports the two compatibilities of scalar extension used in the
-- proofs, `TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv` and `baseChangeTowerAlgEquiv`.
public import TauCeti.Algebra.CentralSimple.BaseChange
-- Non-public: `TauCeti.isBrauerTrivial_iff_isSplittingField` is used only to identify the kernel,
-- and `TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv` only in the proof that base change respects
-- Brauer equivalence; neither occurs in the type of an exported declaration.
import TauCeti.Algebra.BrauerGroup.Splitting
import TauCeti.Algebra.Matrix.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change is a homomorphism of Brauer groups

Let $`L / K` be an extension of fields. Scalar extension sends a finite-dimensional central simple
$`K`-algebra $`A` to the finite-dimensional central simple $`L`-algebra $`L \otimes_{K} A`
({module}`TauCeti.Algebra.CentralSimple.BaseChange`), and this file shows that the assignment
descends to a group homomorphism

{forward}`TauCeti.BrauerGroup.baseChange` $`K` $`L`, a monoid homomorphism from
{forward}`TauCeti.BrauerGroup` $`K` to {forward}`TauCeti.BrauerGroup` $`L`.

Three things have to be checked, and each is an isomorphism of algebras that is already on record.
Well-definedness on classes is {name}`TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv`, base change
commuting with forming a matrix algebra: it turns a witness $`M_n(A) \simeq_{K\text{-alg}} M_m(B)`
of a Brauer equivalence into a witness
$`M_n(L \otimes_{K} A) \simeq_{L\text{-alg}} M_m(L \otimes_{K} B)` in the same two sizes.
Multiplicativity is {name}`TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv`, distributivity
of scalar extension over $`\otimes`. That the identity goes to the identity is
{name}`Algebra.TensorProduct.rid`, $`L \otimes_{K} K \simeq_{L\text{-alg}} L`.

Two compatibilities come with it, and both are equalities of homomorphisms rather than merely
isomorphisms: base change along $`K = K` is the identity homomorphism
({forward}`TauCeti.BrauerGroup.baseChange_self`), and base change composes along a tower
$`K \to L \to M` ({forward}`TauCeti.BrauerGroup.baseChange_comp`), the latter by
{name}`TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`. They are the identity and composition
laws for scalar extension along the {name}`Algebra` instances in scope; no bundled functor on a
category of fields, and no homomorphism induced by an arbitrary map of fields, is constructed here.

## The kernel

A class dies under {forward}`TauCeti.BrauerGroup.baseChange` $`K` $`L` exactly when its algebras
become Brauer trivial over $`L` ({forward}`TauCeti.BrauerGroup.mk_mem_ker_baseChange_iff`). The
Wedderburn-uniqueness consequence {name}`TauCeti.isBrauerTrivial_iff_isSplittingField` upgrades this
to the standard description: a class lies in the kernel exactly when $`L` *splits* any algebra
representing it, meaning that $`L \otimes_{K} A` is a full matrix algebra over $`L`. This is
{forward}`TauCeti.BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField`.

What is available unconditionally is the extreme case: over an algebraically closed $`L` the whole
of {forward}`TauCeti.BrauerGroup` $`L` is trivial, so {forward}`TauCeti.BrauerGroup.baseChange` $`K`
$`L` is the trivial homomorphism ({forward}`TauCeti.BrauerGroup.baseChange_eq_one_of_isAlgClosed`)
and every class of {forward}`TauCeti.BrauerGroup` $`K` is killed by some extension.

## References

See P. Gille, T. Szamuely, _Central Simple Algebras and Galois Cohomology_, CUP (2006), §2.2 and
§2.4, and R. S. Pierce, _Associative Algebras_, Springer GTM 88 (1982), Chapter 12.
-/

public section

universe u v w

namespace TauCeti

open scoped TensorProduct

/-! ### The scalar extension of a central simple algebra -/

section ScalarExtension

variable {K : Type u} [Field K] (L : Type w) [Field L] [Algebra K L]

/-- *The scalar extension of a central simple algebra*, bundled as a term of {lean}`CSA L`.

That $`L \otimes_{K} A` really is a finite-dimensional central simple {lean}`L`-algebra is
{module}`TauCeti.Algebra.CentralSimple.BaseChange`: centrality is
{name}`Algebra.IsCentral.baseChange` and simplicity is
{name}`IsSimpleRing.tensorProduct_of_isCentral_right` with {lean}`L` as the simple factor, both
instances, so there is no glue here.

The three universes are independent: the base field, the algebra and the extension field are
unrelated, and the scalar extension lands in {lean}`Type (max w v)` because that is where
$`L \otimes_{K} A` lives. It is {forward}`TauCeti.BrauerGroup.baseChange` that has to pin them
together, because the identity of {lean}`BrauerGroup K` is the class of {lean}`K` itself. -/
abbrev CSA.baseChange (A : CSA.{u, v} K) : CSA.{w, max w v} L := CSA.of L (L ⊗[K] A)

/-- *Base change respects Brauer equivalence*, so it descends to a map of Brauer classes.

The witness is the one of the hypothesis, in the same two sizes: base change commutes with forming
a matrix algebra ({name}`TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv`), so extending
$`M_n(A) \simeq_{K\text{-alg}} M_m(B)` to {lean}`L` and moving the matrices outside gives
$`M_n(L \otimes_{K} A) \simeq_{L\text{-alg}} M_m(L \otimes_{K} B)`. -/
theorem isBrauerEquivalent_baseChange_congr {A B : CSA.{u, v} K} (h : IsBrauerEquivalent A B) :
    IsBrauerEquivalent (CSA.baseChange L A) (CSA.baseChange L B) := by
  obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := h
  refine ⟨n, m, hn, hm, ⟨?_⟩⟩
  exact (Algebra.matrixCoeffBaseChangeAlgEquiv K L (Fin n) (A : Type v)).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := L)) e).trans
      (Algebra.matrixCoeffBaseChangeAlgEquiv K L (Fin m) (B : Type v)))

end ScalarExtension

namespace BrauerGroup

variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L]

/-! ### The homomorphism -/

/-- *Base change of Brauer classes*: the group homomorphism
{lean}`BrauerGroup K →* BrauerGroup L` induced by $`A \mapsto L \otimes_{K} A`.

It is well defined by {name}`TauCeti.isBrauerEquivalent_baseChange_congr`, multiplicative by
{name}`TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv`, and unital by
{name}`Algebra.TensorProduct.rid`.

The {name}`Quotient.liftOn` is an implementation detail, kept unexposed: the interface is
{forward}`TauCeti.BrauerGroup.baseChange_mk`, and every statement below is phrased and proved
through that. -/
def baseChange : BrauerGroup.{u, u} K →* BrauerGroup.{u, u} L where
  toFun x := Quotient.liftOn x (fun A ↦ mk (CSA.baseChange L A))
    fun _ _ h ↦ Quotient.sound (isBrauerEquivalent_baseChange_congr L h)
  map_one' := mk_eq_mk_of_algEquiv (Algebra.TensorProduct.rid K L L)
  map_mul' x y := Quotient.inductionOn₂ x y fun A B ↦
    mk_eq_mk_of_algEquiv (Algebra.TensorProduct.baseChangeTensorAlgEquiv K L A B)

/-- *The class of the scalar extension is the base change of the class*: the defining property of
{name}`TauCeti.BrauerGroup.baseChange`, and the only place the {name}`Quotient.liftOn` above is
unfolded. Everything below is stated and proved through this lemma, so downstream code is coupled to
it rather than to the quotient implementation. -/
@[simp]
theorem baseChange_mk (A : CSA.{u, u} K) : baseChange K L (mk A) = mk (CSA.baseChange L A) :=
  -- The parentheses around `rfl` are load-bearing: the bare `theorem ... := rfl` form is elaborated
  -- by the dedicated `rfl` elaborator, which refuses to unfold a definition of the current module
  -- that is not exposed. Wrapping it defers to ordinary term elaboration, which sees the body, so
  -- `baseChange` needs no `@[expose]`.
  (rfl)

/-! ### Functoriality -/

/-- *Base change along the identity is the identity*: $`K \otimes_{K} A \simeq_{K\text{-alg}} A`. -/
@[simp]
theorem baseChange_self : baseChange K K = MonoidHom.id (BrauerGroup.{u, u} K) := by
  ext x
  induction x using BrauerGroup.inductionOn with
  | h A => exact mk_eq_mk_of_algEquiv (Algebra.TensorProduct.lid K A)

variable (M : Type u) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- *Base change composes along a tower* $`K \to L \to M`, by
{name}`TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`: extending to {lean}`L` and then to
{lean}`M` is extending to {lean}`M` in one step. With {name}`TauCeti.BrauerGroup.baseChange_self`
this is the composition law a functor from fields to abelian groups would need; the functor itself,
with its action on an arbitrary map of fields, is not constructed here. -/
@[simp]
theorem baseChange_comp : (baseChange L M).comp (baseChange K L) = baseChange K M := by
  ext x
  induction x using BrauerGroup.inductionOn with
  | h A => exact mk_eq_mk_of_algEquiv (Algebra.TensorProduct.baseChangeTowerAlgEquiv K L A M)

/-! ### The kernel -/

/-- *A class lies in the kernel of base change to {lean}`L` exactly when its algebras become Brauer
trivial over {lean}`L`.* -/
theorem mk_mem_ker_baseChange_iff (A : CSA.{u, u} K) :
    mk A ∈ (baseChange K L).ker ↔ IsBrauerTrivial (CSA.baseChange L A) :=
  MonoidHom.mem_ker.trans mk_eq_one_iff

variable {A : Type u} [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- *The kernel of Brauer-group base change consists exactly of the classes split by the
extension field.*

The forward implication is the substantive one: membership says that the scalar extension
$`L \otimes_{K} A` is Brauer trivial, and Wedderburn uniqueness identifies Brauer triviality with
being a matrix algebra over {lean}`L`. -/
theorem mk_mem_ker_baseChange_iff_isSplittingField :
    mk (CSA.of K A) ∈ (baseChange K L).ker ↔ Algebra.IsSplittingField K A L := by
  rw [mk_mem_ker_baseChange_iff, isBrauerTrivial_iff_isSplittingField,
    Algebra.isSplittingField_baseChange_self_iff]

/-- *Every Brauer class dies over an algebraically closed extension*, so base change to one is
the trivial homomorphism: an algebraically closed field has trivial Brauer group
({name}`TauCeti.subsingleton_brauerGroup_of_isAlgClosed`), and there is nowhere else for a class to
go. -/
theorem baseChange_eq_one_of_isAlgClosed [IsAlgClosed L] : baseChange K L = 1 := by
  have := subsingleton_brauerGroup_of_isAlgClosed.{u, u} (K := L)
  ext x
  exact Subsingleton.elim _ _

end BrauerGroup

end TauCeti
