/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.LinearAlgebra.Trace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-dimensional representations

This file records how the forgetful functor
$`\operatorname{FDRep}(R, G) \to \operatorname{Rep}(R, G)` preserves module-finiteness, finrank and
characters. These facts let results proved for representation carriers transfer back to
{name}`FDRep`, in particular in
{module -checked}`TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic`. In the same
spirit it records that rebundling the representation an object carries returns that object, which is
the identification a construction phrased through {name}`FDRep.of` needs in order to be read as a
statement about the object it started from.

{forward}`FDRep.forget₂Rep` supplies the canonical forgetful functor over any ring, extending
Mathlib's commutative-ring instance with the same underlying construction. It preserves addition of
intertwiners over any ring, by {forward}`FDRep.forget₂_additive`.

It also records the character of a trivial representation on a free module of any rank, the
constant {name}`Module.finrank`, and its {name}`FDRep.of` specialization to a line over a field.

An object of $`\operatorname{FDRep}(k, G)` carries a module in the universe of $`k`, so
{name}`FDRep.of` accepts a representation only when its carrier already lies there. A module-finite
carrier is however always _equivalent_ to one that does, because it is spanned by finitely many
vectors over $`k`; {forward}`FDRep.ofShrink` performs that transport, and the lemmas beside it say
that the transport changes neither the dimension nor the character. Only the character transfer
needs $`k` to be a field, $`k` being a commutative ring throughout otherwise.

Finally it records the structural properties of the character that Mathlib's
{module}`Mathlib.RepresentationTheory.Character` leaves out beside {name}`FDRep.char_iso` and
{name}`FDRep.char_tensor`: the character is *additive on biproducts* (and, over a commutative ring,
on products and complementary subrepresentations with finite free summands), the character of the
*tensor unit* is the constant function $`1`, and the character is *constant on the cosets of its
kernel*. The first two are what is still missing before the character can be read as a ring
homomorphism out of the representation ring,
{name (scope := "TauCeti.RepresentationTheory.RepresentationRing.Basic")}`TauCeti.repRingCharacter`;
the last is the elementary half of the kernel API whose analytic half, over $`\mathbb{C}`, is
{module -checked}`TauCeti.RepresentationTheory.CharacterTable.Kernel`. Beside it, and needing no
characters at all, the *common kernel of a family* of representations is registered as a normal
subgroup.

It also records the constructor {forward}`LinearEquiv.toFDRepIso`, which turns an equivariant linear
equivalence into an isomorphism of $`\operatorname{FDRep}(R, G)`: the {name}`FDRep` counterpart of
Mathlib's {name}`Rep.mkIso`, with the equivariance condition read pointwise on the underlying linear
maps rather than as an equation of morphisms of $`\operatorname{FGModuleCat}(R)`, and its converse
{forward}`FDRep.isoToEquiv`, which reads an isomorphism of $`\operatorname{FDRep}(R, G)` as an
equivalence of the carried representations, so that invariants of {name}`Representation.Equiv` apply
to isomorphic objects.

## Main definitions

* {forward}`FDRep.ofShrink`: a module-finite representation on a carrier in an arbitrary universe,
  as an object of $`\operatorname{FDRep}(k, G)`.
* {forward}`LinearEquiv.toFDRepIso`: an isomorphism in $`\operatorname{FDRep}(R, G)` from an
  equivariant linear equivalence.
* {forward}`Representation.Equiv.toFDRepIso`: an isomorphism in $`\operatorname{FDRep}(R, G)` from
  an equivalence of representations.
* {forward}`FDRep.isoToEquiv`: the equivalence of representations underlying an isomorphism in
  $`\operatorname{FDRep}(R, G)`.

## Main statements

* {forward}`Representation.char_trivial`: the character of a trivial representation on a free module
  is its {name}`Module.finrank`, whence {forward}`FDRep.character_of_trivial` for the trivial
  representation on $`k` itself.
* {forward}`Representation.char_prod`: additivity on products of representations with finite free
  carriers, the unbundled counterpart of {forward}`FDRep.char_biprod`.
* {forward}`Subrepresentation.char_add_eq_of_isCompl`: additivity on complementary
  subrepresentations with finite free carriers.
* {forward}`FDRep.character_eq_zero_of_finrank_intertwiningMap_eq_zero`: a representation without
  nonzero equivariant endomorphisms has character zero (such a representation is the zero
  representation, because the identity is a nonzero equivariant endomorphism of any nonzero one).
* {forward}`FDRep.forget₂Rep`: forgetting finite generation over any coefficient ring.
* {forward}`FDRep.moduleFinite_forget₂_obj`: the forgotten carrier is module-finite.
* {forward}`FDRep.finrank_forget₂_obj`: forgetting does not change finrank.
* {forward}`FDRep.character_forget₂_obj`: forgetting does not change the character.
* {forward}`FDRep.forget₂_map_hom_apply`: forgetting finite generation evaluates a morphism on the
  underlying vectors.
* {forward}`MonoidHom.forget₂_map_actionRes`: restriction of intertwiners commutes with forgetting
  finite-dimensionality.
* {forward}`FDRep.character_actionRes`: restricting an action along a monoid homomorphism pulls back
  its character.
* {forward}`FDRep.character_of`: bundling a representation with {name}`FDRep.of` does not change its
  character.
* {forward}`FDRep.character_ρ`: the character of the carried representation is the character of the
  object.
* {forward}`FDRep.forget₂_additive`: forgetting is an additive functor, and
  {forward}`FDRep.forget₂_obj_tensor`: it takes a tensor product to the tensor product of the
  forgotten objects, on the nose.
* {forward}`FDRep.hom_hom_hom_comm`: a morphism intertwines the actions, read on the underlying
  linear maps.
* {forward}`FDRep.comp_hom_hom_hom_apply`: a composite of finite-representation morphisms evaluates
  by successive application on the underlying vectors.
* {forward}`FDRep.op_smul_apply`: the opposite-endomorphism action is precomposition on underlying
  vectors.
* {forward}`FDRep.tensorUnit_ρ`, {forward}`FDRep.tensor_ρ`, and {forward}`FDRep.tprodEquiv`: the
  actions on the tensor unit and on a tensor product, read on the underlying linear maps and as a
  {name}`Representation.Equiv` with {name}`Representation.tprod`.
* {forward}`FDRep.of_ρ_eq_self`: rebundling the representation carried by an object returns that
  object.
* {forward}`FDRep.ofShrinkEquiv`: {forward}`FDRep.ofShrink` applied to $`\rho` carries a
  representation equivalent to $`\rho`,
  whence {forward}`FDRep.finrank_ofShrink` and {forward}`FDRep.character_ofShrink`.
* {forward}`FDRep.biprod_total_hom_hom_hom`: the identity of $`X \boxplus Y` splits as the sum of
  the two biproduct idempotents, read on the underlying linear maps.
* {forward}`FDRep.char_biprod`: the character is additive on biproducts.
* {forward}`FDRep.char_tensorUnit`: the character of the tensor unit is the constant function $`1`.
* {forward}`FDRep.char_mul_of_mem_ker_left`: the character is constant on the cosets of its kernel.
* {forward}`FDRep.normal_iInf_ker`: the common kernel of a family of representations is a normal
  subgroup.
* {forward}`TauCeti.exists_character_eq_zero`: the zero function is the character of a
  representation.
* {forward}`TauCeti.exists_character_eq_sum_nsmul`: by {forward}`FDRep.char_biprod`, a combination
  of characters with natural-number coefficients is a character.
-/

public section

universe u v w

namespace Representation

/-- *The character of a trivial representation on a free module is its {name}`Module.finrank`*:
every monoid element acts as the identity, whose trace is zero in infinite rank. -/
@[simp]
theorem char_trivial {k : Type u} {G : Type v} {V : Type w} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Free k V] (g : G) :
    (trivial k G V).character g = Module.finrank k V := by
  rw [character, isTrivial_def, LinearMap.trace_id_eq_finrank]

/-- *The character of a product is the sum of the two characters* when both modules are finite free.
This is the unbundled counterpart of {forward}`FDRep.char_biprod`. Without a finite basis the trace
is zero, so additivity can fail for a line times an infinite-dimensional space. -/
@[simp]
theorem char_prod {k : Type u} {G : Type v} {V W : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Free k W] [Module.Finite k W]
    (ρ : Representation k G V) (σ : Representation k G W) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g := by
  simp only [character, prod_apply, LinearMap.trace_prodMap']

end Representation

namespace Subrepresentation

/-- *The characters of complementary subrepresentations on finite free modules add up to the
ambient character.* This is {name}`Representation.char_prod` transported along
{name}`Subrepresentation.equivProdOfIsCompl`. -/
@[simp]
theorem char_add_eq_of_isCompl {k : Type u} {G : Type v} {V : Type w} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} {ρ₁ ρ₂ : Subrepresentation ρ}
    [Module.Free k ρ₁.toSubmodule] [Module.Finite k ρ₁.toSubmodule]
    [Module.Free k ρ₂.toSubmodule] [Module.Finite k ρ₂.toSubmodule] (h : IsCompl ρ₁ ρ₂) :
    ρ₁.toRepresentation.character + ρ₂.toRepresentation.character = ρ.character := by
  funext g
  rw [Pi.add_apply, ← Representation.char_prod, Representation.char_iso (equivProdOfIsCompl h)]

end Subrepresentation

namespace FDRep

open CategoryTheory

/-- Forgetting finite generation of a representation over any ring.

This uses the same construction as Mathlib's {name}`FDRep` forgetful instance, whose coefficient
assumption is currently {name}`CommRing`. The lower priority keeps that instance selected over
commutative rings; the two functors agree definitionally. -/
instance (priority := 100) forget₂Rep {R : Type u} [Ring R] {G : Type v} [Monoid G] :
    HasForget₂ (FDRep R G) (Rep R G) where
  forget₂ := (forget₂ (FGModuleCat R) (ModuleCat R)).mapAction G ⋙ Rep.ActionToRep R G

/-- The forward forgetful Hom equivalence preserves evaluations. -/
@[simp]
theorem forget₂HomLinearEquiv_apply {R : Type u} [CommRing R] {G : Type v} [Monoid G]
    (X Y : FDRep R G)
    (f : (forget₂ (FDRep R G) (Rep R G)).obj X ⟶
      (forget₂ (FDRep R G) (Rep R G)).obj Y) (x : X) :
    forget₂HomLinearEquiv X Y f x = f.hom x :=
  rfl

/-- *The character of the trivial one-dimensional representation is constantly $`1`*, that
dimension being $`1`. This is the form in which the trivial character enters a pairing or a
Frobenius reciprocity computation, both of which are phrased for objects of {lean}`FDRep k G`. -/
@[simp]
theorem character_of_trivial {k : Type u} {G : Type v} [Field k] [Monoid G] (g : G) :
    (FDRep.of (Representation.trivial k G k)).character g = 1 := by
  rw [FDRep.character, FDRep.of_ρ']
  -- the carrier of `FDRep.of ρ` is the module that `ρ` acts on, here `k` itself
  exact (Representation.char_trivial g).trans (by simp)

/-- The character of a representation restricted along a monoid homomorphism is the pullback of
its character along that homomorphism. -/
@[simp]
theorem character_actionRes {k : Type u} {G : Type v} {H : Type w} [Field k] [Monoid G]
    [Monoid H] (V : FDRep k G) (phi : H →* G) (h : H) :
    FDRep.character ((Action.res (FGModuleCat k) phi).obj V) h = V.character (phi h) :=
  (rfl)

/-- Restriction of an intertwiner commutes with forgetting finite generation. -/
theorem _root_.MonoidHom.forget₂_map_actionRes {k : Type u} [Ring k]
    {H : Type v} {K : Type w} [Monoid H] [Monoid K]
    (f : H →* K) {A B : FDRep k K} (g : A ⟶ B) :
    (forget₂ (FDRep k H) (Rep k H)).map ((Action.res (FGModuleCat k) f).map g) =
      (Rep.resFunctor f).map ((forget₂ (FDRep k K) (Rep k K)).map g) :=
  rfl

/-- The inverse of the forgetful Hom equivalence is the forgetful functor on morphisms. -/
@[simp]
theorem forget₂HomLinearEquiv_symm_apply {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    (X Y : FDRep R G) (f : X ⟶ Y) :
    (forget₂HomLinearEquiv X Y).symm f =
      (forget₂ (FDRep R G) (Rep R G)).map f :=
  (rfl)

/-- Forgetting after applying the Hom equivalence recovers the original intertwiner. -/
@[simp]
theorem forget₂_map_forget₂HomLinearEquiv {R : Type u} {G : Type v}
    [CommRing R] [Monoid G] (X Y : FDRep R G)
    (f : (forget₂ (FDRep R G) (Rep R G)).obj X ⟶
      (forget₂ (FDRep R G) (Rep R G)).obj Y) :
    (forget₂ (FDRep R G) (Rep R G)).map (forget₂HomLinearEquiv X Y f) = f :=
  (forget₂HomLinearEquiv X Y).symm_apply_apply f

/-- *Forgetting finite generation evaluates a morphism on the underlying vectors*: the
morphism obtained by forgetting finite generation acts on a vector by the underlying linear
map of the original morphism, with its layers of bundling by morphisms of {lean}`FGModuleCat R`
and of {lean}`ModuleCat R` stripped away. This is the evaluation form in which consumers of the
forgetful functor, such as the dualisation constructions of
{module -checked}`TauCeti.RepresentationTheory.FDRep.Dual`, meet it. -/
@[simp]
theorem forget₂_map_hom_apply {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    {X Y : FDRep R G} (h : X ⟶ Y) (v : X) :
    ((forget₂ (FDRep R G) (Rep R G)).map h).hom v = h.hom.hom.hom v :=
  (rfl)

/-- Forgetting finite generation keeps the finite-generation instance on the carrier. -/
instance moduleFinite_forget₂_obj {R : Type u} {G : Type v} [Ring R] [Monoid G]
    (A : FDRep R G) : Module.Finite R ((forget₂ (FDRep R G) (Rep R G)).obj A) :=
  inferInstanceAs (Module.Finite R A.V)

/-- Forgetting finite-dimensionality does not change the dimension of the carrier. -/
@[simp]
theorem finrank_forget₂_obj {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    (A : FDRep R G) :
    Module.finrank R ((forget₂ (FDRep R G) (Rep R G)).obj A) = Module.finrank R A :=
  rfl

/-- Forgetting finite-dimensionality does not change the character of the carrier. -/
@[simp]
theorem character_forget₂_obj {k : Type u} {G : Type v} [Field k] [Monoid G] (A : FDRep k G)
    (g : G) : ((forget₂ (FDRep k G) (Rep k G)).obj A).ρ.character g = A.character g := by
  rw [FDRep.character, Representation.character, FDRep.forget₂_ρ]
  -- The remaining `rfl` only identifies the two names of the single underlying module, the same
  -- definitional identification that lets `FDRep.forget₂_ρ` be stated at all.
  rfl

/-- The character of the representation carried by an object of {lean}`FDRep k G` is the character
of that object. -/
@[simp]
theorem character_ρ {k : Type u} {G : Type v} [Field k] [Monoid G] (A : FDRep k G) (g : G) :
    Representation.character A.ρ g = A.character g :=
  rfl

/-- Bundling a finite-dimensional representation with {name}`FDRep.of` does not change its
character. -/
@[simp]
theorem character_of {k : Type u} {G : Type v} {V : Type u} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (rho : Representation k G V) :
    (FDRep.of rho).character = rho.character :=
  rfl

/-- Rebundling the representation carried by an object of {lean}`FDRep R G` returns that object. -/
@[simp]
theorem of_ρ_eq_self {R : Type u} {G : Type v} [CommRing R] [Monoid G] (A : FDRep R G) :
    FDRep.of A.ρ = A := (rfl)

/-- *Forgetting finite generation is an additive functor*: {lean}`forget₂ (FDRep R G) (Rep R G)`
preserves sums of intertwiners over any ring. It lets additive constructions on {lean}`Rep R G`,
such as induction in
{module -checked}`TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic`, be recognized
through the forgetful functor. -/
instance forget₂_additive {R : Type u} {G : Type v} [Ring R] [Monoid G] :
    (forget₂ (FDRep R G) (Rep R G)).Additive where
  -- The composite of `mapAction` and `Rep.ActionToRep` keeps the underlying linear maps, so
  -- preservation of addition is definitional.
  map_add := by intros; rfl

/-- Forgetting finite generation preserves scalar multiplication of intertwiners. -/
instance forget₂_linear {R : Type u} {G : Type v} [CommRing R] [Monoid G] :
    CategoryTheory.Functor.Linear R (forget₂ (FDRep R G) (Rep R G)) where
  -- As for additivity, the forgetful functor keeps the underlying linear map.
  map_smul := by intros; rfl

open MonoidalCategory in
/-- *Forgetting finite-dimensionality preserves the tensor product on the nose.* The monoidal
structure of {lean}`FDRep R G` is that of {lean}`FGModuleCat R` with the diagonal action, and the
monoidal structure of {lean}`FGModuleCat R` is that of {lean}`ModuleCat R` on a carrier that happens
to be finite, so the two sides are the same object rather than isomorphic ones.

Deliberately not a {tactic}`simp` lemma: it is an equation between _objects_ of {lean}`Rep R G`,
which has no business in the global {tactic}`simp` set. It is used through
{name}`CategoryTheory.eqToIso`, where the definitional equality it records is too deep for the
unifier to find on its own. -/
theorem forget₂_obj_tensor {R : Type u} {G : Type v} [CommRing R] [Monoid G] (X Y : FDRep R G) :
    (forget₂ (FDRep R G) (Rep R G)).obj (X ⊗ Y) =
      (forget₂ (FDRep R G) (Rep R G)).obj X ⊗ (forget₂ (FDRep R G) (Rep R G)).obj Y := (rfl)

/-- Forgetting finite generation gives the object bundled from the carried representation. This
object equality is used through {name}`eqToIso` to bridge categorical endpoints. Over a commutative
ring the carried action on the right is {name}`FDRep.ρ` of $`V`; the formula also applies over
noncommutative rings. -/
theorem forget₂_obj {R : Type u} {G : Type v} [Ring R] [Monoid G] (V : FDRep R G) :
    (forget₂ (FDRep R G) (Rep R G)).obj V =
      Rep.of ((ModuleCat.endRingEquiv V.V.obj).toMonoidHom.comp
        (InducedCategory.endEquiv.toMonoidHom.comp (Action.ρ V))) := (rfl)

open CategoryTheory.Limits in
/-- Forgetting finite generation preserves binary biproducts. -/
instance preservesBinaryBiproducts_forget₂ {R : Type u} {G : Type v} [Ring R] [Monoid G] :
    PreservesBinaryBiproducts (forget₂ (FDRep R G) (Rep R G)) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

/-- Under the named object comparisons, forgetting finite generation preserves the evaluation
of a morphism on vectors. Use this equation at the categorical boundary, before evaluating
the composite; both endpoints are transported to their carried representations. -/
theorem eqToIso_inv_forget₂_map_hom_apply {R : Type u} {G : Type v} [Ring R] [Monoid G]
    {X Y : FDRep R G} (f : X ⟶ Y) (x : X.V) :
    ((eqToIso (forget₂_obj X)).inv ≫ (forget₂ (FDRep R G) (Rep R G)).map f ≫
      (eqToIso (forget₂_obj Y)).hom).hom x = f.hom.hom.hom x := (rfl)

/-- A composite of finite-representation morphisms evaluates by successive application on
the underlying vectors. -/
@[simp]
theorem comp_hom_hom_hom_apply {R : Type u} {G : Type v} [Ring R] [Monoid G]
    {X Y Z : FDRep R G} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.V) :
    (f ≫ g).hom.hom.hom x = g.hom.hom.hom (f.hom.hom.hom x) := by
  simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]

/-- *A morphism of {lean}`FDRep R G` intertwines the two actions*, read on the underlying linear
maps: {name (scope := "Mathlib.CategoryTheory.Action.Basic")}`CategoryTheory.Action.Hom.comm` with
the two layers of bundling, by morphisms of {lean}`FGModuleCat R` and of {lean}`ModuleCat R`,
stripped away. -/
theorem hom_hom_hom_comm {R : Type u} {G : Type v} [CommRing R] [Monoid G] {X Y : FDRep R G}
    (φ : X ⟶ Y) (g : G) : φ.hom.hom.hom ∘ₗ X.ρ g = Y.ρ g ∘ₗ φ.hom.hom.hom := by
  simpa using congrArg (fun t : X.V ⟶ Y.V => t.hom.hom) (φ.comm g)

/-- The native opposite-endomorphism action is precomposition on underlying vectors. -/
-- Evaluate the scalar action before unfolding the opposite-representation wrapper.
@[simp↓]
theorem op_smul_apply {R : Type u} {G : Type v} [CommRing R] [Monoid G] (A : FDRep R G)
    {B : FDRep R G} (d : End A) (f : A ⟶ B) (x : A) :
    (MulOpposite.op d • f).hom.hom.hom x = f.hom.hom.hom (d.asHom.hom.hom.hom x) := by
  simp [End.smul_left]

open MonoidalCategory in
/-- *The tensor unit of {lean}`FDRep R G` carries the trivial action*, read on the underlying linear
maps: this is
{name (scope := "Mathlib.CategoryTheory.Action.Monoidal")}`CategoryTheory.Action.tensorUnit_ρ`
stated for {name}`FDRep.ρ` rather than for {name}`Action.ρ`, the {name}`FDRep` counterpart of
Mathlib's {name}`Rep.tensorUnit_ρ`. -/
theorem tensorUnit_ρ {R : Type u} {G : Type v} [CommRing R] [Monoid G] (g : G) :
    (𝟙_ (FDRep R G)).ρ g = LinearMap.id := (rfl)

open MonoidalCategory in
/-- *{lean}`G` acts diagonally on a tensor product in {lean}`FDRep R G`*, read on the underlying
linear maps: this is
{name (scope := "Mathlib.CategoryTheory.Action.Monoidal")}`CategoryTheory.Action.tensor_ρ` stated
for {name}`FDRep.ρ` rather than for {name}`Action.ρ`, the {name}`FDRep` counterpart of Mathlib's
{name}`Rep.tensor_ρ`. -/
theorem tensor_ρ {R : Type u} {G : Type v} [CommRing R] [Monoid G] (X Y : FDRep R G) (g : G) :
    (X ⊗ Y).ρ g = TensorProduct.map (X.ρ g) (Y.ρ g) := (rfl)

open MonoidalCategory in
/-- *Unbundled tensor-product identification for {name}`FDRep.ρ` on $`X \otimes Y`*: the monoidal
product in $`\operatorname{FDRep}(R, G) = \operatorname{Action}(\operatorname{FGModuleCat}(R), G)`
carries the carrier $`X \otimes_R Y` definitionally, so {name}`LinearEquiv.refl` intertwines
{lean}`(X ⊗ Y).ρ` with {lean}`Representation.tprod X.ρ Y.ρ`.
-/
noncomputable def tprodEquiv {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    (X Y : FDRep R G) : Representation.Equiv (X ⊗ Y).ρ (Representation.tprod X.ρ Y.ρ) :=
  .mk (LinearEquiv.refl R ↥(X ⊗ Y)) fun g => by
    simpa [Representation.tprod_apply] using tensor_ρ X Y g

open MonoidalCategory in
/-- The linear equivalence underlying {name}`FDRep.tprodEquiv` is the identity. -/
@[simp]
theorem toLinearEquiv_tprodEquiv {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    (X Y : FDRep R G) :
    (tprodEquiv X Y).toLinearEquiv = LinearEquiv.refl R ↥(X ⊗ Y) :=
  (rfl)

open MonoidalCategory in
/-- Applying {name}`FDRep.tprodEquiv` is the identity on underlying tensors. -/
theorem tprodEquiv_apply {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    (X Y : FDRep R G) (z : ↥(X ⊗ Y)) :
    tprodEquiv X Y z = z :=
  (rfl)

open MonoidalCategory in
/-- Applying {lean}`(FDRep.tprodEquiv X Y).symm` is the identity on underlying tensors. -/
theorem tprodEquiv_symm_apply {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    (X Y : FDRep R G) (z : ↥(X ⊗ Y)) :
    (tprodEquiv X Y).symm z = z :=
  (rfl)

section Shrink

variable {k : Type u} {G : Type v} {V : Type w} [CommRing k] [Monoid G] [AddCommGroup V]
  [Module k V] [Module.Finite k V] (ρ : Representation k G V)

/-- *A module-finite representation as an object of {lean}`FDRep k G`*, whatever universe its
carrier lives in. A module-finite {lean}`k`-module is {lean}`Small.{u}` for {lean}`k : Type u`, so
the carrier may be replaced by {lean}`Shrink V` and the action conjugated across;
{forward}`FDRep.ofShrinkEquiv` compares the result with {name}`ρ`. -/
noncomputable def ofShrink : FDRep k G :=
  have : Small.{u} V := Module.Finite.small k V
  FDRep.of ((Shrink.linearEquiv k V).symm.conjRingEquiv.toMonoidHom.comp ρ)

/-- The representation carried by {lean}`FDRep.ofShrink ρ` is equivalent to {name}`ρ`: shrinking the
carrier loses nothing. -/
noncomputable def ofShrinkEquiv : Representation.Equiv (ofShrink ρ).ρ ρ := by
  have : Small.{u} V := Module.Finite.small k V
  apply Representation.Equiv.mk (Shrink.linearEquiv k V)
  intro g
  ext x
  simp [ofShrink]

/-- Shrinking the carrier does not change the dimension. -/
@[simp]
theorem finrank_ofShrink : Module.finrank k (ofShrink ρ) = Module.finrank k V := by
  have : Small.{u} V := Module.Finite.small k V
  exact LinearEquiv.finrank_eq (Shrink.linearEquiv k V)

end Shrink

section ShrinkCharacter

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [Monoid G] [AddCommGroup V]
  [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)

/-- Shrinking the carrier does not change the character: the shrunk representation is equivalent
to the original one, by {name}`FDRep.ofShrinkEquiv`. -/
@[simp]
theorem character_ofShrink (g : G) : (ofShrink ρ).character g = ρ.character g :=
  congrFun (Representation.char_iso (ofShrinkEquiv ρ)) g

end ShrinkCharacter

section Biproduct

open CategoryTheory Limits

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- The trace of $`\rho g` cut down to a retract: if $`p \circ i` is the identity of {lean}`X`, then
the trace of $`\rho g` composed with the idempotent $`i \circ p` is the character of {lean}`X`.

This is the one computation behind {forward}`FDRep.char_biprod`: cyclicity of the trace moves
{lean}`p` past $`\rho g \circ i`, equivariance of {lean}`i` moves $`\rho g` past it in the other
direction, and what is left is $`p \circ i = 𝟙` applied to {lean}`X.ρ g`. -/
private theorem trace_comp_of_retraction {X B : FDRep k G} (i : X ⟶ B) (p : B ⟶ X)
    (h : i ≫ p = 𝟙 X) (g : G) :
    LinearMap.trace k B ((B.ρ g ∘ₗ i.hom.hom.hom) ∘ₗ p.hom.hom.hom) = X.character g := by
  -- the retraction `h`, read through the two layers of bundling the way `FDRep.hom_hom_hom_comm`
  -- reads the equivariance of `i`; here `simp` also rewrites the underlying map of `𝟙 X`
  have hpi : p.hom.hom.hom ∘ₗ i.hom.hom.hom = LinearMap.id := by
    simpa using congrArg (fun t : X ⟶ X => t.hom.hom.hom) h
  rw [LinearMap.trace_comp_comm', ← hom_hom_hom_comm i g, ← LinearMap.comp_assoc, hpi]
  simp [FDRep.character]

/-- On underlying linear maps, the identity of {lean}`X ⊞ Y` is the sum of the two idempotents
{name}`biprod.inl` ∘ {name}`biprod.fst` and {name}`biprod.inr` ∘ {name}`biprod.snd`: this is
{name}`CategoryTheory.Limits.biprod.total` read through the bundling of {name}`FDRep`, the way
{name}`FDRep.hom_hom_hom_comm` reads equivariance. -/
theorem biprod_total_hom_hom_hom (X Y : FDRep k G) :
    (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom ∘ₗ (biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom
      + (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom ∘ₗ (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom
      = LinearMap.id := by
  have h := congrArg (fun t : (X ⊞ Y) ⟶ (X ⊞ Y) => t.hom.hom.hom)
    (biprod.total (X := X) (Y := Y))
  simp only [Action.id_hom] at h
  exact h

/-- *The character is additive on biproducts.* Together with {name}`FDRep.char_iso` and
{name}`FDRep.char_tensor` this is what makes the character a ring homomorphism out of the
representation ring; see
{name (scope := "TauCeti.RepresentationTheory.RepresentationRing.Basic")}`TauCeti.repRingCharacter`.

The proof splits the identity of {lean}`X ⊞ Y` as the sum of the two idempotents {name}`biprod.inl`
∘ {name}`biprod.fst` and {name}`biprod.inr` ∘ {name}`biprod.snd`
({name}`FDRep.biprod_total_hom_hom_hom`) and evaluates the trace of $`\rho g` against each summand
with {name}`FDRep.trace_comp_of_retraction`.
-/
@[simp]
theorem char_biprod (X Y : FDRep k G) : (X ⊞ Y).character = X.character + Y.character := by
  ext g
  have hsplit : (X ⊞ Y).ρ g
      = ((X ⊞ Y).ρ g ∘ₗ (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom)
          ∘ₗ (biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom
        + ((X ⊞ Y).ρ g ∘ₗ (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom)
          ∘ₗ (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom := by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add,
      biprod_total_hom_hom_hom, LinearMap.comp_id]
  rw [FDRep.character, hsplit, map_add,
    trace_comp_of_retraction biprod.inl biprod.fst biprod.inl_fst,
    trace_comp_of_retraction biprod.inr biprod.snd biprod.inr_snd, Pi.add_apply]

end Biproduct

section TensorUnit

open CategoryTheory MonoidalCategory

/-- *The character of the tensor unit of {lean}`FDRep k G` is the constant function $`1`*, the unit
being the trivial representation on {lean}`k` itself. Beside {name}`FDRep.char_tensor` this is what
makes the character multiplicative out of the representation ring, see
{name (scope := "TauCeti.RepresentationTheory.RepresentationRing.Basic")}`TauCeti.repRingCharacter`.
-/
@[simp]
theorem char_tensorUnit (k : Type u) (G : Type v) [Field k] [Monoid G] :
    (𝟙_ (FDRep k G)).character = 1 := by
  ext g
  -- the two sides are the same object, not merely isomorphic ones: `Action.instMonoidalCategory`
  -- takes the unit of `Action V G` to be the unit of `V` with the trivial action, and the unit of
  -- `FGModuleCat k` is `k` itself, which is what `FDRep.of` bundles here
  have hunit : 𝟙_ (FDRep k G) = FDRep.of (Representation.trivial k G k) := rfl
  rw [hunit, Pi.one_apply, character_of_trivial]

end TensorUnit

section Kernel

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- *A character is constant on the cosets of its kernel*: an element acting as the identity may
be deleted from a character value. This is an algebraic identity, so it holds over any field. The
right-handed form is this one composed with {name}`FDRep.char_mul_comm`. -/
@[simp]
theorem char_mul_of_mem_ker_left (V : FDRep k G) {g : G} (hg : g ∈ V.ρ.ker) (h : G) :
    V.character (g * h) = V.character h := by
  simp only [character, map_mul, MonoidHom.mem_ker.1 hg, one_mul]

end Kernel

section Zero

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

open _root_.Representation in
/-- A representation of dimension zero, recognised by its zero-dimensional space of equivariant
endomorphisms, has character zero.

The hypothesis already forces the carrier to be zero, since the identity is a nonzero equivariant
endomorphism of any nonzero representation: this lemma says that the zero representation has
character zero. -/
theorem character_eq_zero_of_finrank_intertwiningMap_eq_zero (C : FDRep k G)
    (hC : Module.finrank k (IntertwiningMap C.ρ C.ρ) = 0) : C.character = 0 := by
  have : Subsingleton C := by
    by_contra hC'
    rw [not_subsingleton_iff_nontrivial] at hC'
    obtain ⟨v, hv⟩ := exists_ne (0 : C)
    have hid : IntertwiningMap.id C.ρ ≠ 0 := fun h0 =>
      hv (by simpa using congrArg (fun φ : IntertwiningMap C.ρ C.ρ => φ v) h0)
    exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hid⟩).ne' hC
  funext g
  rw [← FDRep.character_ρ, Representation.character, Subsingleton.elim (C.ρ g) 0, map_zero,
    Pi.zero_apply]

end Zero

section CommonKernel

variable {ι : Type*} {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- *The common kernel of a family of representations is a normal subgroup.* Each kernel is normal,
and Mathlib's {name}`Subgroup.normal_iInf_normal` passes that to the infimum; what is added here is
the registration as an instance, that lemma taking its hypothesis as an explicit argument, so that
the normality of a common kernel is available to instance search. Nothing here is analytic or
character-theoretic; over $`\mathbb{C}` the common kernel is a locus of character equations by
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.Kernel")}`FDRep.coe_iInf_ker`
({module -checked}`TauCeti.RepresentationTheory.CharacterTable.Kernel`). -/
instance normal_iInf_ker (W : ι → FDRep k G) : (⨅ i, (W i).ρ.ker).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

end CommonKernel

section IsoToEquiv

variable {R : Type u} {G : Type v} [CommRing R] [Monoid G]

/-- *The equivalence of representations underlying an isomorphism in {lean}`FDRep R G`*: the linear
equivalence {name}`FDRep.isoToLinearEquiv` intertwines the two actions, by {name}`FDRep.Iso.conj_ρ`.
This is the {name}`FDRep` counterpart of {name}`Representation.equivOfIso` for {name}`Rep`, and the
converse of {forward}`LinearEquiv.toFDRepIso`. -/
noncomputable def isoToEquiv {V W : FDRep R G} (i : V ≅ W) : Representation.Equiv V.ρ W.ρ :=
  .mk (isoToLinearEquiv i) fun g => LinearMap.ext fun v => by
    simp [Iso.conj_ρ i g, LinearEquiv.conj_apply]

/-- The linear equivalence underlying {lean}`FDRep.isoToEquiv i` is
{lean}`FDRep.isoToLinearEquiv i`. -/
@[simp]
theorem toLinearEquiv_isoToEquiv {V W : FDRep R G} (i : V ≅ W) :
    (isoToEquiv i).toLinearEquiv = isoToLinearEquiv i :=
  (rfl)

/-- The linear equivalence underlying an isomorphism in {lean}`FDRep R G` evaluates as the
underlying morphism on vectors. -/
-- Not `@[simp]`: as a simp lemma it rewrites inside downstream `simp` calls
-- and changes their normal forms (it breaks `CharacterTable.TensorGeneration`);
-- cite it explicitly where needed.
theorem isoToLinearEquiv_apply {V W : FDRep R G} (i : V ≅ W) (v : V) :
    isoToLinearEquiv i v = i.hom.hom.hom v :=
  (rfl)

/-- The equivalence of representations underlying an isomorphism in {lean}`FDRep R G`
evaluates as the underlying linear equivalence on vectors. -/
@[simp]
theorem isoToEquiv_apply {V W : FDRep R G} (i : V ≅ W) (v : V) :
    isoToEquiv i v = isoToLinearEquiv i v :=
  (rfl)

/-- Reading a morphism of {lean}`FDRep R G` through {name}`ConcreteCategory.hom` at the
{name}`FGModuleCat` layer evaluates as the underlying morphism on vectors. -/
-- Not `@[simp]`: as a simp lemma it changes the normal form produced by
-- downstream `simp` calls, leaving explicitly passed simp arguments unused
-- (it breaks `Induction.Clifford.Extension.Commutant`); cite it explicitly
-- where needed.
theorem concreteCategory_hom_hom_apply {V W : FDRep R G} (f : V ⟶ W) (v : V) :
    (ConcreteCategory.hom f.hom.hom) v = f.hom.hom.hom v :=
  (rfl)

/-- The linear equivalence underlying the identity isomorphism is the identity. -/
@[simp]
theorem isoToLinearEquiv_refl (V : FDRep R G) :
    isoToLinearEquiv (Iso.refl V) = LinearEquiv.refl R V :=
  (rfl)

/-- The linear equivalence underlying the inverse isomorphism is the inverse linear
equivalence. -/
@[simp]
theorem isoToLinearEquiv_symm {V W : FDRep R G} (i : V ≅ W) :
    isoToLinearEquiv i.symm = (isoToLinearEquiv i).symm :=
  (rfl)

/-- The linear equivalence underlying a composite isomorphism is the composite of the
underlying linear equivalences. -/
@[simp]
theorem isoToLinearEquiv_trans {V W X : FDRep R G} (i : V ≅ W) (j : W ≅ X) :
    isoToLinearEquiv (i ≪≫ j) = (isoToLinearEquiv i).trans (isoToLinearEquiv j) :=
  (rfl)

/-- Conjugating an endomorphism by an isomorphism of representations conjugates its underlying
linear map by {name}`FDRep.isoToLinearEquiv`. -/
theorem Iso.conj_apply_asHom_apply {V W : FDRep R G} (i : V ≅ W) (f : End V) (w : W) :
    (i.conj f).asHom.hom.hom.hom w =
      isoToLinearEquiv i (f.asHom.hom.hom.hom ((isoToLinearEquiv i).symm w)) :=
  (rfl)

end IsoToEquiv

end FDRep

namespace TauCeti

open CategoryTheory

/-- *An isomorphism in {lean}`FDRep R G` from an equivariant linear equivalence.* This is
{name (scope := "Mathlib.CategoryTheory.Action.Basic")}`CategoryTheory.Action.mkIso` for
{lean}`FDRep R G`, with the commutation condition stated pointwise on the underlying linear maps
instead of as an equation of morphisms of {lean}`FGModuleCat R`. -/
noncomputable def _root_.LinearEquiv.toFDRepIso {R : Type u} {G : Type v} [CommRing R] [Monoid G]
    {X Y : FDRep R G} (e : X ≃ₗ[R] Y)
    (he : ∀ (g : G) (x : X), e (X.ρ g x) = Y.ρ g (e x)) : X ≅ Y :=
  Action.mkIso e.toFGModuleCatIso fun g =>
    FGModuleCat.hom_ext (by simpa using LinearMap.ext (he g))

/-- The isomorphism {lean}`LinearEquiv.toFDRepIso e he` evaluates as {lean}`e` on underlying
vectors. -/
@[simp]
theorem _root_.LinearEquiv.toFDRepIso_hom_hom_hom {R : Type u} {G : Type v} [CommRing R]
    [Monoid G] {X Y : FDRep R G} (e : X ≃ₗ[R] Y)
    (he : ∀ (g : G) (x : X), e (X.ρ g x) = Y.ρ g (e x)) (x : X) :
    (e.toFDRepIso he).hom.hom.hom x = e x := by
  simp only [LinearEquiv.toFDRepIso, Action.mkIso_hom_hom, LinearEquiv.toFGModuleCatIso_hom]
  rfl

/-- A representation equivalence {lean}`e : Representation.Equiv ρV ρW`, as an isomorphism
{lean}`FDRep.of ρV ≅ FDRep.of ρW` of finite-dimensional representations. -/
noncomputable def _root_.Representation.Equiv.toFDRepIso {R : Type u} {G : Type v}
    [CommRing R] [Monoid G] {V W : Type u}
    [AddCommGroup V] [Module R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Finite R W]
    {ρV : _root_.Representation R G V} {ρW : _root_.Representation R G W}
    (e : _root_.Representation.Equiv ρV ρW) : FDRep.of ρV ≅ FDRep.of ρW :=
  e.toLinearEquiv.toFDRepIso fun g x ↦
    _root_.Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x

/-- The isomorphism {lean}`Representation.Equiv.toFDRepIso e` evaluates as {lean}`e` on underlying
vectors. -/
@[simp]
theorem _root_.Representation.Equiv.toFDRepIso_hom_hom_hom {R : Type u} {G : Type v}
    [CommRing R] [Monoid G] {V W : Type u}
    [AddCommGroup V] [Module R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Finite R W]
    {ρV : _root_.Representation R G V} {ρW : _root_.Representation R G W}
    (e : _root_.Representation.Equiv ρV ρW) (x : V) :
    e.toFDRepIso.hom.hom.hom x = e x :=
  _root_.LinearEquiv.toFDRepIso_hom_hom_hom _ _ _

section CharacterSum

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- *The zero function is a character*: it is the character of the zero representation, the
trivial representation on the zero space. -/
theorem exists_character_eq_zero : ∃ W : FDRep k G, W.character = 0 :=
  ⟨FDRep.of (Representation.trivial k G (Fin 0 → k)), funext fun g => by
    simp [FDRep.character_of]⟩

open Limits in
/-- *A combination of characters with natural-number coefficients is a character*: it is the
character of a biproduct of the corresponding numbers of copies, by {name}`FDRep.char_biprod`. -/
theorem exists_character_eq_sum_nsmul {ι : Type*} (s : Finset ι) (U : ι → FDRep k G)
    (a : ι → ℕ) : ∃ W : FDRep k G, W.character = ∑ i ∈ s, a i • (U i).character := by
  -- The characters form an additive submonoid of `G → k`.
  let M : AddSubmonoid (G → k) :=
    { carrier := Set.range FDRep.character
      add_mem' := by
        rintro - - ⟨X, rfl⟩ ⟨Y, rfl⟩
        exact ⟨X ⊞ Y, FDRep.char_biprod X Y⟩
      zero_mem' := exists_character_eq_zero }
  exact AddSubmonoid.sum_mem M fun i _ => AddSubmonoid.nsmul_mem M ⟨U i, rfl⟩ (a i)

end CharacterSum

end TauCeti
