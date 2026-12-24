/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Monoidal
public import TauCeti.CategoryTheory.Semisimple.DualBasis
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# The Deligne tensor product of finite semisimple categories

Let $`k` be an algebraically closed field and $`C`, $`D` finite semisimple abelian $`k`-linear
categories whose simple objects have finite-dimensional endomorphism spaces. By Schur's lemma the
representatives of the simple classes of $`C` and of $`D` are split simple families, so the pairs
$`S \boxtimes T` of representatives form a split simple family in the Deligne tensor product
{forward_lean}`TauCeti.DeligneProduct k C D`
({forward}`TauCeti.DeligneProduct.isSplitSimpleFamily_simpleClasses`).

Consequently $`C \boxtimes D` is an abelian category, with the addition of morphisms of the matrix
category, and it is finite semisimple, with finite-dimensional morphism spaces. Its simple objects
are the $`S \boxtimes T`: the simple classes of $`C \boxtimes D` are the pairs of simple classes of
$`C` and $`D` ({forward}`TauCeti.DeligneProduct.simpleClassesEquiv`), so $`C \boxtimes D` has
finitely many simple classes when $`C` and $`D` do. For monoidal $`C` and $`D` with simple units,
the unit $`𝟙 \boxtimes 𝟙` of $`C \boxtimes D` is simple. Together with the rigidity of
$`C \boxtimes D` ({module -checked}`TauCeti.CategoryTheory.Linear.DeligneProduct.Rigid`), this makes
the Deligne tensor product of two fusion categories a fusion category.

For split simple families over a field that is not algebraically closed, the same conclusions hold
through {name}`TauCeti.IsSplitSimpleFamily.deligneProduct` and
{name}`TauCeti.IsSplitSimpleFamily.abelian`.

Algebraic closedness cannot be dropped: over $`\mathbb{R}`, the category $`C = D` of
finite-dimensional complex vector spaces has the simple object $`\mathbb{C}` with endomorphisms
$`\mathbb{C}`, and in $`C \boxtimes D` the object $`\mathbb{C} \boxtimes \mathbb{C}` has
endomorphism ring $`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C} \cong \mathbb{C} \times \mathbb{C}`,
whose nontrivial idempotents do not split, so the Deligne product is not abelian.

## Main declarations

* {forward}`TauCeti.DeligneProduct.isSplitSimpleFamily_simpleClasses`: the pairs of simple
  representatives form a split simple family;
* the instances {name}`CategoryTheory.Abelian` for $`\operatorname{DeligneProduct}(k, C, D)` and
  {name}`TauCeti.IsFiniteSemisimpleCategory`
  ({forward}`TauCeti.DeligneProduct.instIsFiniteSemisimpleCategory`), with finite-dimensional
  morphism spaces;
* {forward}`TauCeti.DeligneProduct.simpleClassesEquiv`: the bijection
  $`\operatorname{SimpleClasses}(C) \times \operatorname{SimpleClasses}(D) \simeq \operatorname{SimpleClasses}(\operatorname{DeligneProduct}(k, C, D))`,
  sending $`(S, T)` to the class of $`S \boxtimes T`
  ({forward}`TauCeti.DeligneProduct.simpleClassesEquiv_apply`,
  {forward}`TauCeti.DeligneProduct.nonempty_iso_simpleClassesEquiv_repr`);
* the instance {forward}`TauCeti.DeligneProduct.instSimpleTensorUnit`: for monoidal $`C` and $`D`
  with simple units, the unit $`𝟙 \boxtimes 𝟙` of $`C \boxtimes D` is simple.

## References

* {cite "deligne1990"}[P. Deligne, _Catégories tannakiennes_], §5
* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], Definition
  1.11.1 and Proposition 1.11.2
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

namespace TauCeti.DeligneProduct

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u₁) [Category.{v₁} C] [Abelian C] [HasFiniteBiproducts C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
  (D : Type u₂) [Category.{v₂} D] [Abelian D] [HasFiniteBiproducts D] [Linear k D]
  [IsFiniteSemisimpleCategory D] [∀ T : SimpleClasses D, FiniteDimensional k (T.repr ⟶ T.repr)]

/-- The objects $`S \boxtimes T` for representatives $`S` and $`T` of the simple classes of
{lean}`C` and {lean}`D` form a split simple family in $`C \boxtimes D`. -/
theorem isSplitSimpleFamily_simpleClasses :
    IsSplitSimpleFamily k (fun p : SimpleClasses C × SimpleClasses D ↦
      ((bifunctor k C D).obj p.1.repr).obj p.2.repr) :=
  (TauCeti.isSplitSimpleFamily_simpleClasses k).deligneProduct
    (TauCeti.isSplitSimpleFamily_simpleClasses k)

/-- *The Deligne tensor product of finite semisimple categories is abelian*, with the addition
of morphisms of the matrix category. -/
instance : Abelian (DeligneProduct k C D) :=
  (isSplitSimpleFamily_simpleClasses k C D).abelian

/-- *The Deligne tensor product of finite semisimple categories is finite semisimple.* -/
instance : IsFiniteSemisimpleCategory (DeligneProduct k C D) :=
  (isSplitSimpleFamily_simpleClasses k C D).isFiniteSemisimpleCategory

/-- The morphism spaces of the Deligne tensor product of finite semisimple categories are
finite-dimensional. -/
instance (X Y : DeligneProduct k C D) : FiniteDimensional k (X ⟶ Y) :=
  (isSplitSimpleFamily_simpleClasses k C D).moduleFinite_hom X Y

/-- The simple classes of $`C \boxtimes D` are the pairs of simple classes of {lean}`C` and of
{lean}`D`: the pair $`(S, T)` goes to the class of $`S \boxtimes T`. -/
def simpleClassesEquiv :
    SimpleClasses C × SimpleClasses D ≃ SimpleClasses (DeligneProduct k C D) :=
  (isSplitSimpleFamily_simpleClasses k C D).simpleClassesEquiv

variable {k C D} in
/-- The simple class of $`C \boxtimes D` indexed by $`(S, T)` is the class of $`S \boxtimes T`. -/
@[simp]
theorem simpleClassesEquiv_apply (p : SimpleClasses C × SimpleClasses D) :
    simpleClassesEquiv k C D p =
      (have := (isSplitSimpleFamily_simpleClasses k C D).simple p
       SimpleClasses.classOf (((bifunctor k C D).obj p.1.repr).obj p.2.repr)) :=
  (isSplitSimpleFamily_simpleClasses k C D).simpleClassesEquiv_apply p

variable {k C D} in
/-- The representative of the simple class of $`C \boxtimes D` indexed by $`(S, T)` is isomorphic to
$`S \boxtimes T`. -/
theorem nonempty_iso_simpleClassesEquiv_repr (p : SimpleClasses C × SimpleClasses D) :
    Nonempty ((simpleClassesEquiv k C D p).repr ≅ ((bifunctor k C D).obj p.1.repr).obj p.2.repr) :=
  ⟨((isSplitSimpleFamily_simpleClasses k C D).nonempty_iso_simpleClassesEquiv p).some.symm⟩

/-- The Deligne tensor product of finite semisimple categories with finitely many simple classes
has finitely many simple classes. -/
instance [Finite (SimpleClasses C)] [Finite (SimpleClasses D)] :
    Finite (SimpleClasses (DeligneProduct k C D)) :=
  .of_equiv _ (simpleClassesEquiv k C D)

section Monoidal

open MonoidalCategory

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The unit $`𝟙 \boxtimes 𝟙` of the Deligne tensor product of finite semisimple monoidal categories
with simple units is simple. -/
instance [Simple (𝟙_ C)] [Simple (𝟙_ D)] : Simple (𝟙_ (DeligneProduct k C D)) :=
  have := (isSplitSimpleFamily_simpleClasses k C D).simple
    (SimpleClasses.classOf (𝟙_ C), SimpleClasses.classOf (𝟙_ D))
  .of_iso <| Functor.Monoidal.εIso (Functor.uncurry.obj (bifunctor k C D)) ≪≫
    ((bifunctor k C D).mapIso (SimpleClasses.classOfReprIso (𝟙_ C)).symm).app (𝟙_ D) ≪≫
      ((bifunctor k C D).obj _).mapIso (SimpleClasses.classOfReprIso (𝟙_ D)).symm

end Monoidal

end TauCeti.DeligneProduct
