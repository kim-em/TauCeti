/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.Induction.Permutation
public import TauCeti.RepresentationTheory.Rep.OfMulAction
import TauCeti.Algebra.MonoidAlgebra.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Induction and coinduction from the trivial subgroup

For a group $`G` and a $`k`-module $`X`, the representation coinduced from the trivial subgroup,
$`\operatorname{coindBot}(k, G, X) = \operatorname{Coind}_\bot^G X`, is the module of functions
$`G \to X` with $`G` acting by right translation, $`(g \cdot f)(h) = f(h \cdot g)`, and the
representation induced from the trivial subgroup,
$`\operatorname{indBot}(k, G, X) = \operatorname{Ind}_\bot^G X`, is $`k[G] \otimes X`, which is the
module of finitely supported functions $`G \to_0 X` with the same right-translation action
({forward}`Rep.indBotEquivFinsupp`). Every representation $`A` embeds into
$`\operatorname{coindBot}(k, G, A)` (on the underlying module of $`A`) (by
$`a \mapsto (g \mapsto g \cdot a)`) and is a quotient of $`\operatorname{indBot}(k, G, A)`; these
are the two maps used for dimension shifting. For a finite group the two constructions agree
({forward}`Rep.indBotIsoCoindBot`), and for any group $`k[G]` is induced from the trivial subgroup
({forward}`Rep.indBotIsoLeftRegular`).

Both constructions are stable under restriction to a subgroup $`S`: writing $`G` as
$`S \times G / S` through $`(s, y) \mapsto \operatorname{out}(y) \cdot s` (Mathlib's
{name}`Subgroup.groupEquivQuotientProdSubgroup`), the restriction of
$`\operatorname{Coind}_\bot^G X` to $`S` is $`\operatorname{Coind}_\bot^S (G / S \to X)`
({forward}`Rep.resCoindBotIso`), and the restriction of $`\operatorname{Ind}_\bot^G X` to $`S` is
$`\operatorname{Ind}_\bot^S (G / S \to_0 X)` ({forward}`Rep.resIndBotIso`).

The constructions follow
[ClassFieldTheory/Cohomology/IndCoind/Finite.lean](https://github.com/kbuzzard/ClassFieldTheory/blob/ccc3323c6750abca25b49b35106f54eb3a398509/ClassFieldTheory/Cohomology/IndCoind/Finite.lean)
and
[IndCoind/TrivialCohomology.lean](https://github.com/kbuzzard/ClassFieldTheory/blob/ccc3323c6750abca25b49b35106f54eb3a398509/ClassFieldTheory/Cohomology/IndCoind/TrivialCohomology.lean)
in [kbuzzard/ClassFieldTheory](https://github.com/kbuzzard/ClassFieldTheory), commit
[ccc3323](https://github.com/kbuzzard/ClassFieldTheory/commit/ccc3323c6750abca25b49b35106f54eb3a398509), adapted to Mathlib's {name}`Rep.coind` and
{name}`Rep.ind`.

## Main definitions

* {forward}`Rep.resBotIsoTrivial`: the restriction of a representation to the trivial subgroup is
  the trivial representation on its underlying module.
* {forward}`Rep.coindBot`, {forward}`Rep.coindBotFunctor`: coinduction from the trivial subgroup.
* {forward}`Rep.coindBotRepFunctor`, {forward}`Rep.indBotRepFunctor`: coinduction and induction on
  the underlying module, as endofunctors of representations.
* {forward}`Rep.coindBotUnitNatTrans`, {forward}`Rep.indBotCounitNatTrans`: the canonical embedding
  into coinduction and projection from induction, as natural transformations.
* {forward}`Rep.coindBotMap`, {forward}`Rep.indBotMap`: maps induced by morphisms of
  representations.
* {forward}`Rep.coindBotUnit`: the monomorphism
  $`A \longrightarrow \operatorname{coindBot}(k, G, A)`.
* {forward}`Rep.toCoindBot`: the morphism $`B \longrightarrow \operatorname{coindBot}(k, G, X)`,
  $`b \mapsto (g \mapsto r (g \cdot b))`, attached to a $`k`-linear map $`r : B \to X`.
* {forward}`Rep.indBot`, {forward}`Rep.indBotFunctor`: induction from the trivial subgroup.
* {forward}`Rep.indBotCounit`: the epimorphism $`\operatorname{indBot}(k, G, A) \longrightarrow A`.
* {forward}`Rep.fromIndBot`: the morphism $`\operatorname{indBot}(k, G, X) \longrightarrow B`,
  $`[g \otimes x] \mapsto g^{-1} \cdot s(x)`, attached to a $`k`-linear map $`s : X \to B`.
* {forward}`Rep.coindV_bot_eq_top`: every function $`G \to X` lies in the module coinduced from the
  trivial subgroup.
* {forward}`Rep.coindBotEquivPi`, {forward}`Rep.indBotEquivFinsupp`: the underlying modules as
  functions $`G \to X` and finitely supported functions $`G \to_0 X`.
* {forward}`Rep.indBotIsoCoindBot`: for a finite group,
  $`\operatorname{indBot}(k, G, X) \cong \operatorname{coindBot}(k, G, X)`.
* {forward}`Rep.indBotIsoLeftRegular`: $`\operatorname{indBot}(k, G, k) \cong k[G]`.
* {forward}`Rep.leftRegularIsoCoindBot`: for a finite group,
  $`k[G] \cong \operatorname{coindBot}(k, G, k)`.
* {forward}`Rep.resCoindBotIso`, {forward}`Rep.resIndBotIso`: restrictions to a subgroup, again
  coinduced, respectively induced, from the trivial subgroup.
* {forward}`Rep.quotientToInvariantsCoindBotIso`: the invariants under a normal subgroup $`S` of a
  representation coinduced from the trivial subgroup, coinduced from the trivial subgroup of
  $`G / S`.
* {forward}`Rep.quotientToCoinvariantsIndBotIso`: dually, the coinvariants under a normal subgroup
  $`S` of $`\operatorname{Ind}_\bot^G X` are $`\operatorname{Ind}_\bot^{G / S} X`.

## References

* J. S. Milne, _Class Field Theory_, Chapter II, §1.
* K. S. Brown, _Cohomology of Groups_, Chapter III, §5.
-/

public noncomputable section

universe u

open CategoryTheory Representation

namespace Rep

variable {k G : Type u} [Group G]

section Semiring

variable [Semiring k]

/-- The restriction of a representation to the trivial subgroup is the trivial representation on
its underlying module. -/
def resBotIsoTrivial (A : Rep k G) :
    res (⊥ : Subgroup G).subtype A ≅ trivial k (⊥ : Subgroup G) A.V :=
  mkIso <| .mk (LinearEquiv.refl k A.V) fun s ↦ by
    obtain rfl : s = 1 := Subsingleton.elim s 1
    ext
    simp

-- `simp` reduces the carriers of the `abbrev`s `coindBot`, `indBot`, `Rep.trivial`,
-- `Rep.leftRegular` and `Rep.res` in implicit type arguments before it looks a term up, so the
-- `simp` lemmas evaluating this file's maps state their left-hand sides through `dsimp% only`,
-- as in #8315.
/-- The identification of the restriction to the trivial subgroup with the trivial representation
does not move elements. -/
@[simp]
theorem resBotIsoTrivial_hom_hom_apply (A : Rep k G) (x : A.V) :
    (dsimp% only ((resBotIsoTrivial A).hom.hom x)) = x :=
  (rfl)

/-- The inverse identification of the trivial representation with the restriction to the trivial
subgroup does not move elements. -/
@[simp]
theorem resBotIsoTrivial_inv_hom_apply (A : Rep k G) (x : A.V) :
    (dsimp% only ((resBotIsoTrivial A).inv.hom x)) = x :=
  (rfl)

end Semiring

variable [CommRing k]

section Coinduction

variable (k G) in
/-- The representation of {lean}`G` coinduced from the trivial subgroup on a {lean}`k`-module
{lean}`X`: the functions $`G \to X`, with {lean}`G` acting by right translation,
$`(g \cdot f)(h) = f(h \cdot g)`. -/
abbrev coindBot (X : Type u) [AddCommGroup X] [Module k X] : Rep k G :=
  coind (⊥ : Subgroup G).subtype (trivial k (⊥ : Subgroup G) X)

variable (k G) in
/-- Coinduction from the trivial subgroup, as a functor {lean}`ModuleCat k ⥤ Rep k G`. -/
-- The body is exposed because the object and map characterizations below mention `coindBot`
-- elements of `(coindBotFunctor k G).obj X`; with an opaque body those statements do not
-- typecheck in the public view of this module.
@[expose] def coindBotFunctor : ModuleCat.{u} k ⥤ Rep k G :=
  trivialFunctor k (⊥ : Subgroup G) ⋙ coindFunctor k (⊥ : Subgroup G).subtype

/-- Evaluating the coinduction functor from the trivial subgroup gives {name}`coindBot`. -/
@[simp]
theorem coindBotFunctor_obj (X : ModuleCat.{u} k) : (coindBotFunctor k G).obj X = coindBot k G X :=
  (rfl)

/-- The coinduction functor from the trivial subgroup acts on a morphism by postcomposition. -/
@[simp]
theorem coindBotFunctor_map_hom_apply_coe {X Y : ModuleCat.{u} k} (f : X ⟶ Y)
    (x : coindBot k G X) (g : G) :
    (((coindBotFunctor k G).map f).hom x).val g = f.hom (x.val g) :=
  (rfl)

/-- The canonical embedding of a representation {lean}`A` into the representation coinduced from the
trivial subgroup on its underlying module, {lean}`fun (a : A) (g : G) ↦ A.ρ g a`. -/
def coindBotUnit (A : Rep k G) : A ⟶ coindBot k G A.V :=
  resCoindToHom (⊥ : Subgroup G).subtype A (trivial k (⊥ : Subgroup G) A.V)
    (resBotIsoTrivial A).hom

/-- The embedding into the coinduced representation sends {lean}`a` to the function
{lean}`fun g ↦ A.ρ g a`.
-/
@[simp]
theorem coindBotUnit_hom_apply_coe (A : Rep k G) (a : A) (g : G) :
    (dsimp% only (((coindBotUnit A).hom a).val g)) = A.ρ g a :=
  (rfl)

/-- The embedding into the coinduced representation is a monomorphism. -/
instance coindBotUnit_mono (A : Rep k G) : Mono (coindBotUnit A) :=
  (mono_iff_injective _).2 fun x y h ↦ by
    have h1 : A.ρ 1 x = A.ρ 1 y := by
      rw [← coindBotUnit_hom_apply_coe, ← coindBotUnit_hom_apply_coe, h]
    simpa using h1

/-- Coinduction on the underlying module, viewed as an endofunctor of representations. -/
@[expose] def coindBotRepFunctor : Rep k G ⥤ Rep k G :=
  (forget₂ (Rep k G) (ModuleCat k)) ⋙ coindBotFunctor k G

/-- The map of coinduced representations associated to a morphism of representations. -/
def coindBotMap {A B : Rep k G} (f : A ⟶ B) :
    coindBot k G A.V ⟶ coindBot k G B.V :=
  (coindBotFunctor k G).map ((forget₂ (Rep k G) (ModuleCat k)).map f)

variable {A B : Rep k G}

/-- The coinduction endofunctor acts on objects by coinduction of underlying modules. -/
@[simp] theorem coindBotRepFunctor_obj (A : Rep k G) :
    (coindBotRepFunctor (k := k) (G := G)).obj A = coindBot k G A.V := rfl

/-- The coinduction endofunctor acts on morphisms by {name}`coindBotMap`. -/
@[simp] theorem coindBotRepFunctor_map (f : A ⟶ B) :
    (coindBotRepFunctor (k := k) (G := G)).map f = coindBotMap f := by
  simp [coindBotRepFunctor, coindBotMap]

/-- The map induced by an identity morphism is the identity. -/
@[simp]
theorem coindBotMap_id (A : Rep k G) : coindBotMap (𝟙 A) = 𝟙 _ := by
  simpa only [coindBotRepFunctor_map, coindBotRepFunctor_obj] using
    (coindBotRepFunctor (k := k) (G := G)).map_id A

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem coindBotMap_comp {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) :
    coindBotMap (f ≫ g) = coindBotMap f ≫ coindBotMap g := by
  simpa only [coindBotRepFunctor_map, coindBotRepFunctor_obj] using
    (coindBotRepFunctor (k := k) (G := G)).map_comp f g

/-- The coinduced map acts pointwise by the underlying map. -/
@[simp]
theorem coindBotMap_hom_apply_coe {A B : Rep k G} (f : A ⟶ B)
    (x : coindBot k G A.V) (g : G) :
    (dsimp% only (((coindBotMap f).hom x).val g)) = f.hom (x.val g) :=
  coindBotFunctor_map_hom_apply_coe ((forget₂ (Rep k G) (ModuleCat k)).map f) x g

/-- The embedding into a coinduced representation is natural in the representation. -/
@[reassoc]
theorem coindBotUnit_naturality {A B : Rep k G} (f : A ⟶ B) :
    f ≫ coindBotUnit B = coindBotUnit A ≫ coindBotMap f := by
  apply hom_ext
  apply Representation.IntertwiningMap.ext
  ext a g
  -- Evaluate the two composites as maps into the coinduced function space.
  change ((coindBotUnit B).hom (f.hom a)).val g =
    ((coindBotMap f).hom ((coindBotUnit A).hom a)).val g
  rw [coindBotUnit_hom_apply_coe, coindBotMap_hom_apply_coe,
    coindBotUnit_hom_apply_coe]
  exact (hom_comm_apply f g a).symm

/-- The canonical embedding into coinduction, as a natural transformation. -/
@[expose] def coindBotUnitNatTrans : 𝟭 (Rep k G) ⟶ coindBotRepFunctor (k := k) (G := G) where
  app A := coindBotUnit A
  naturality := by
    intro A B f
    -- Unfold the identity and coinduction functor maps to the existing naturality square.
    change f ≫ coindBotUnit B = coindBotUnit A ≫ coindBotMap f
    exact coindBotUnit_naturality f

/-- The component of the coinduction unit at {lean}`A` is its canonical embedding. -/
@[simp] theorem coindBotUnitNatTrans_app (A : Rep k G) :
    (coindBotUnitNatTrans (k := k) (G := G)).app A = coindBotUnit A := rfl

variable (k) in
/-- Every function $`G \to X` lies in the module coinduced from the trivial subgroup: the
compatibility condition only involves the identity of {lean}`G`. -/
private theorem mem_coindV_bot {X : Type u} [AddCommGroup X] [Module k X] (f : G → X) :
    f ∈ coindV (⊥ : Subgroup G).subtype (trivial k (⊥ : Subgroup G) X).ρ := fun g _ ↦ by
  obtain rfl : g = 1 := Subsingleton.elim g 1
  simp

variable (k G) in
/-- Every function $`G \to X` is equivariant for the trivial subgroup: the module coinduced from the
trivial subgroup is the whole space of functions. -/
theorem coindV_bot_eq_top (X : Type u) [AddCommGroup X] [Module k X] :
    coindV (⊥ : Subgroup G).subtype (trivial k (⊥ : Subgroup G) X).ρ = ⊤ :=
  eq_top_iff.2 fun f _ ↦ mem_coindV_bot k f

variable (k G) in
/-- The underlying module of the representation coinduced from the trivial subgroup is the module
of all functions $`G \to X`. -/
def coindBotEquivPi (X : Type u) [AddCommGroup X] [Module k X] :
    (coindBot k G X : Type u) ≃ₗ[k] (G → X) :=
  LinearEquiv.ofTop _ (coindV_bot_eq_top k G X)

/-- The identification of the coinduced module with functions is the underlying function. -/
@[simp]
theorem coindBotEquivPi_apply (X : Type u) [AddCommGroup X] [Module k X] (f : coindBot k G X) :
    (dsimp% only (coindBotEquivPi k G X f)) = f.val :=
  (rfl)

/-- The inverse identification of functions with the coinduced module is the underlying
function. -/
@[simp]
theorem coindBotEquivPi_symm_apply_coe (X : Type u) [AddCommGroup X] [Module k X] (f : G → X) :
    (dsimp% only (((coindBotEquivPi k G X).symm f).val)) = f :=
  (rfl)

/-- Evaluation at $`1` is a {lean}`k`-linear retraction of the embedding of a representation into
the representation coinduced from the trivial subgroup. -/
theorem leftInverse_coindBotUnit (A : Rep k G) :
    Function.LeftInverse (LinearMap.proj 1 ∘ₗ (coindBotEquivPi k G A.V).toLinearMap)
      (coindBotUnit A).hom := fun a ↦ by simp

/-- The morphism $`n \mapsto (g \mapsto r (g \cdot n))` from a representation to the representation
coinduced from the trivial subgroup, attached to a {lean}`k`-linear map {lean}`r`. -/
def toCoindBot (A : Rep k G) {X : Type u} [AddCommGroup X] [Module k X]
    (r : A.V →ₗ[k] X) : A ⟶ coindBot k G X :=
  coindBotUnit A ≫ (coindBotFunctor k G).map (ModuleCat.ofHom r)

/-- The morphism attached to {lean}`r` sends {lean}`a` to the function $`g \mapsto r (g \cdot a)`.
-/
@[simp]
theorem toCoindBot_hom_apply_coe (A : Rep k G) {X : Type u} [AddCommGroup X] [Module k X]
    (r : A.V →ₗ[k] X) (a : A) (g : G) :
    (dsimp% only (((toCoindBot A r).hom a).val g)) = r (A.ρ g a) := by
  -- The underlying map of a composite of representations is the composite of the underlying maps;
  -- `Rep.hom_comp` does not fire here because the middle object is `coindBot k G A.V` on one side
  -- and `(coindBotFunctor k G).obj _` on the other.
  change (((coindBotFunctor k G).map (ModuleCat.ofHom r)).hom ((coindBotUnit A).hom a)).val g = _
  rw [coindBotFunctor_map_hom_apply_coe, ModuleCat.hom_ofHom, coindBotUnit_hom_apply_coe]

/-- If {lean}`r` is a retraction of $`f : A \longrightarrow B`, then {lean}`f` followed by
$`n \mapsto (g \mapsto r (g \cdot n))` is the embedding of {lean}`A` into its coinduced
representation. -/
@[reassoc]
theorem comp_toCoindBot_of_leftInverse {A B : Rep k G} (f : A ⟶ B) {r : B.V →ₗ[k] A.V}
    (hr : Function.LeftInverse r f.hom) : f ≫ toCoindBot B r = coindBotUnit A := by
  apply hom_ext
  apply Representation.IntertwiningMap.ext
  ext a : 1
  refine Subtype.ext (funext fun g ↦ ?_)
  -- Evaluate both sides as functions `G → A`.
  change ((toCoindBot B r).hom (f.hom a)).val g = ((coindBotUnit A).hom a).val g
  rw [toCoindBot_hom_apply_coe, coindBotUnit_hom_apply_coe, ← hom_comm_apply, hr]

end Coinduction

section Induction

-- `Finsupp` and the tensor-product identifications of `indBotEquivFinsupp` need decidable
-- equality of the group; nothing in the statements below depends on the choice.
attribute [local instance] Classical.decEq

variable (k G) in
/-- The representation of {lean}`G` induced from the trivial subgroup on a {lean}`k`-module
{lean}`X`, namely $`k[G] \otimes_{k} X`; {forward}`Rep.indBotEquivFinsupp` identifies it with the
finitely supported functions {lean}`G →₀ X` with {lean}`G` acting by right translation,
$`(g \cdot f)(h) = f(h \cdot g)`. -/
abbrev indBot (X : Type u) [AddCommGroup X] [Module k X] : Rep k G :=
  ind (⊥ : Subgroup G).subtype (trivial k (⊥ : Subgroup G) X)

variable (k G) in
/-- Induction from the trivial subgroup, as a functor {lean}`ModuleCat k ⥤ Rep k G`. -/
-- The body is exposed for the same reason as `coindBotFunctor`: `indBotFunctor_map_hom_mk`
-- evaluates the map on generators of `(indBotFunctor k G).obj X`.
@[expose] def indBotFunctor : ModuleCat.{u} k ⥤ Rep k G :=
  trivialFunctor k (⊥ : Subgroup G) ⋙ indFunctor k (⊥ : Subgroup G).subtype

/-- Evaluating the induction functor from the trivial subgroup gives {name}`indBot`. -/
@[simp]
theorem indBotFunctor_obj (X : ModuleCat.{u} k) : (indBotFunctor k G).obj X = indBot k G X :=
  (rfl)

-- The generator-evaluation lemmas below are not `@[simp]`: their `IndV.mk` arguments unfold under
-- simp, so `@[simp]` would violate the `simpNF` linter. `indBotCounit_hom_mk` is a pre-simp lemma
-- (`@[simp↓]`) instead, which fires before the argument unfolds.
/-- The induction functor from the trivial subgroup acts on generators through the morphism:
$`[g \otimes x] \mapsto [g \otimes f(x)]`. -/
theorem indBotFunctor_map_hom_mk {X Y : ModuleCat.{u} k} (f : X ⟶ Y) (g : G) (x : X) :
    ((indBotFunctor k G).map f).hom
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x) =
      IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) Y) g (f.hom x) :=
  (rfl)

/-- Two morphisms out of the representation induced from the trivial subgroup agree once they
agree on the generators $`[1 \otimes x]`: by equivariance, these determine the values on every
$`[g \otimes x]`. -/
theorem indBot_hom_ext {X : Type u} [AddCommGroup X] [Module k X] {B : Rep k G}
    {f f' : indBot k G X ⟶ B}
    (h : ∀ x : X,
      f.hom (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) 1 x) =
        f'.hom
          (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) 1 x)) :
    f = f' :=
  (indResHomEquiv (⊥ : Subgroup G).subtype _ B).injective <| hom_ext <|
    IntertwiningMap.ext <| LinearMap.ext h

/-- The canonical projection from the representation induced from the trivial subgroup on the
underlying module of {lean}`A` onto {lean}`A`, $`[g \otimes a] \mapsto \rho_A(g^{-1})(a)`. -/
def indBotCounit (A : Rep k G) : indBot k G A.V ⟶ A :=
  (indResHomEquiv (⊥ : Subgroup G).subtype (trivial k (⊥ : Subgroup G) A.V) A).symm
    (resBotIsoTrivial A).inv

/-- The projection from the induced representation on generators:
$`[g \otimes a] \mapsto \rho_A(g^{-1})(a)`. -/
@[simp↓]
theorem indBotCounit_hom_mk (A : Rep k G) (g : G) (a : A) :
    (indBotCounit A).hom
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) A.V) g a) =
      A.ρ g⁻¹ a := by
  simp [indBotCounit, resBotIsoTrivial]

/-- The generator map $`a \mapsto [1 \otimes a]` is a {lean}`k`-linear section of the projection
from the representation induced from the trivial subgroup onto a representation. -/
theorem rightInverse_indBotCounit (A : Rep k G) :
    Function.RightInverse
      (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) A.V) 1)
      (indBotCounit A).hom := fun a ↦ by
  rw [indBotCounit_hom_mk, inv_one, map_one, one_apply_eq_self]

/-- The projection from the induced representation is an epimorphism. -/
instance indBotCounit_epi (A : Rep k G) : Epi (indBotCounit A) :=
  (epi_iff_surjective _).2 (rightInverse_indBotCounit A).surjective

/-- The map of induced representations associated to a morphism of representations. -/
def indBotMap {A B : Rep k G} (f : A ⟶ B) :
    indBot k G A.V ⟶ indBot k G B.V :=
  indMap (⊥ : Subgroup G).subtype
    ((trivialFunctor k (⊥ : Subgroup G)).map (ModuleCat.ofHom f.hom.toLinearMap))

/-- The map induced by an identity morphism is the identity. -/
@[simp]
theorem indBotMap_id (A : Rep k G) : indBotMap (𝟙 A) = 𝟙 _ :=
  indBot_hom_ext fun _ ↦ rfl

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem indBotMap_comp {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) :
    indBotMap (f ≫ g) = indBotMap f ≫ indBotMap g :=
  indBot_hom_ext fun _ ↦ rfl

/-- The induced map applies the underlying map to every generator. -/
theorem indBotMap_hom_mk {A B : Rep k G} (f : A ⟶ B) (g : G) (a : A) :
    (indBotMap f).hom
        (Representation.IndV.mk (⊥ : Subgroup G).subtype
          (Representation.trivial k (⊥ : Subgroup G) A.V) g a) =
      Representation.IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) B.V) g
        (f.hom a) :=
  indBotFunctor_map_hom_mk ((forget₂ (Rep k G) (ModuleCat k)).map f) g a

/-- The projection from an induced representation is natural in the representation. -/
@[reassoc]
theorem indBotCounit_naturality {A B : Rep k G} (f : A ⟶ B) :
    indBotMap f ≫ indBotCounit B = indBotCounit A ≫ f :=
  indBot_hom_ext fun a ↦ by
    rw [hom_comp, hom_comp, IntertwiningMap.comp_apply, IntertwiningMap.comp_apply,
      indBotMap_hom_mk, indBotCounit_hom_mk, indBotCounit_hom_mk]
    exact (hom_comm_apply f 1⁻¹ a).symm

/-- The morphism $`[g \otimes x] \mapsto g^{-1} \cdot s(x)` to a representation from the
representation induced from the trivial subgroup, attached to a {lean}`k`-linear map {lean}`s`. -/
def fromIndBot (B : Rep k G) {X : Type u} [AddCommGroup X] [Module k X]
    (s : X →ₗ[k] B.V) : indBot k G X ⟶ B :=
  indMap (⊥ : Subgroup G).subtype ((trivialFunctor k (⊥ : Subgroup G)).map (ModuleCat.ofHom s)) ≫
    indBotCounit B

/-- The morphism attached to {lean}`s` on generators: $`[g \otimes x] \mapsto g^{-1} \cdot s(x)`. -/
-- `indMap` sends the generator `⟦g ⊗ₜ x⟧` to `⟦g ⊗ₜ s x⟧` by definition, so this is
-- `indBotCounit_hom_mk`.
theorem fromIndBot_hom_mk (B : Rep k G) {X : Type u} [AddCommGroup X] [Module k X]
    (s : X →ₗ[k] B.V) (g : G) (x : X) :
    (fromIndBot B s).hom (IndV.mk (⊥ : Subgroup G).subtype
        (Representation.trivial k (⊥ : Subgroup G) X) g x) =
      B.ρ g⁻¹ (s x) :=
  indBotCounit_hom_mk B g (s x)

/-- If {lean}`s` is a section of $`f : B \longrightarrow A`, then
$`[g \otimes a] \mapsto g^{-1} \cdot s(a)` followed by {lean}`f` is the projection of the
representation induced from the trivial subgroup onto {lean}`A`.
-/
@[reassoc]
theorem fromIndBot_comp_of_rightInverse {A B : Rep k G} (f : B ⟶ A)
    {s : A.V →ₗ[k] B.V} (hs : Function.RightInverse s f.hom) :
    fromIndBot B s ≫ f = indBotCounit A :=
  indBot_hom_ext fun a ↦ by
    rw [hom_comp, IntertwiningMap.comp_apply, fromIndBot_hom_mk, indBotCounit_hom_mk,
      hom_comm_apply, hs a]

/-- Induction on the underlying module, viewed as an endofunctor of representations. -/
@[expose] def indBotRepFunctor : Rep k G ⥤ Rep k G :=
  (forget₂ (Rep k G) (ModuleCat k)) ⋙ indBotFunctor k G

/-- The induction endofunctor acts on objects by induction of underlying modules. -/
@[simp] theorem indBotRepFunctor_obj (A : Rep k G) :
    (indBotRepFunctor (k := k) (G := G)).obj A = indBot k G A.V := rfl

/-- The induction endofunctor acts on morphisms by {name}`indBotMap`. -/
@[simp] theorem indBotRepFunctor_map {A B : Rep k G} (f : A ⟶ B) :
    (indBotRepFunctor (k := k) (G := G)).map f = indBotMap f := (rfl)

/-- The canonical projection from induction, as a natural transformation. -/
@[expose] def indBotCounitNatTrans : indBotRepFunctor (k := k) (G := G) ⟶ 𝟭 (Rep k G) where
  app A := indBotCounit A
  naturality := by
    intro A B f
    -- Unfold the induction and identity functor maps to the existing naturality square.
    change indBotMap f ≫ indBotCounit B = indBotCounit A ≫ f
    exact indBotCounit_naturality f

/-- The component of the induction counit at {lean}`A` is its canonical projection. -/
@[simp] theorem indBotCounitNatTrans_app (A : Rep k G) :
    (indBotCounitNatTrans (k := k) (G := G)).app A = indBotCounit A := rfl

variable (k G) in
/-- The underlying module of the representation induced from the trivial subgroup is the module of
finitely supported functions {lean}`G →₀ X`, $`[g \otimes x] \mapsto \operatorname{single}(g, x)`:
the coinvariants of the trivial group are the whole module $`k[G] \otimes X`. -/
def indBotEquivFinsupp (X : Type u) [AddCommGroup X] [Module k X] :
    (indBot k G X : Type u) ≃ₗ[k] (G →₀ X) :=
  (Submodule.quotEquivOfEqBot _ <| Submodule.span_eq_bot.2 fun _ hx ↦ by
    obtain ⟨⟨g, v⟩, rfl⟩ := hx
    obtain rfl : g = 1 := Subsingleton.elim g 1
    simp).trans (TauCeti.MonoidAlgebra.tensorEquivFinsupp k G X)

/-- The underlying module of the induced representation on generators:
$`[g \otimes x] \mapsto \operatorname{single}(g, x)`. -/
theorem indBotEquivFinsupp_mk (X : Type u) [AddCommGroup X] [Module k X] (g : G) (x : X) :
    indBotEquivFinsupp k G X
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x) =
      Finsupp.single g x := by
  -- `quotEquivOfEqBot` is the identity on classes, so on a generator only `tensorEquivFinsupp`
  -- acts.
  change TauCeti.MonoidAlgebra.tensorEquivFinsupp k G X (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] x) = _
  simp

/-- {lean}`G` acts on the finitely supported functions underlying the representation induced from
the trivial subgroup by right translation: $`(g \cdot v)(h) = v(h \cdot g)`. -/
-- Not `@[simp]`: simp first unfolds the action `(indBot k G X).ρ g` through
-- `Representation.ind_apply`, so the left-hand side is not in simp-normal form (`simpNF`).
theorem indBotEquivFinsupp_ρ_apply (X : Type u) [AddCommGroup X] [Module k X] (g : G)
    (v : indBot k G X) (h : G) :
    indBotEquivFinsupp k G X ((indBot k G X).ρ g v) h = indBotEquivFinsupp k G X v (h * g) := by
  refine LinearMap.congr_fun
    (f := FunLike.evalLinearMap k (G →₀ X) h ∘ₗ (indBotEquivFinsupp k G X).toLinearMap ∘ₗ
      (indBot k G X).ρ g)
    (g := FunLike.evalLinearMap k (G →₀ X) (h * g) ∘ₗ (indBotEquivFinsupp k G X).toLinearMap)
    (IndV.hom_ext _ _ fun h' ↦ LinearMap.ext fun x ↦ ?_) v
  -- On the generator `⟦h' ⊗ₜ x⟧` both sides are values of single functions. The goal is restated
  -- with the generator folded: `IndV.mk` is a reducible abbreviation for a composite of linear
  -- maps, so `simp`/`rw [LinearMap.comp_apply]` unfold it into
  -- `Coinvariants.mk (single h' 1 ⊗ₜ x)`, where `Representation.ind_mk` and
  -- `indBotEquivFinsupp_mk` (stated on `IndV.mk`) no longer match.
  change indBotEquivFinsupp k G X (Representation.ind _ _ g
      (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) h' x)) h =
    indBotEquivFinsupp k G X
      (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) h' x) (h * g)
  rw [Representation.ind_mk, indBotEquivFinsupp_mk, indBotEquivFinsupp_mk, Finsupp.single_apply,
    Finsupp.single_apply]
  simp only [eq_mul_inv_iff_mul_eq]

/-- For any group, $`k[G]` is induced from the trivial subgroup:
$`\operatorname{Ind}_\bot^G k \cong k[G / \bot] \cong k[G]`. -/
def indBotIsoLeftRegular : indBot k G k ≅ leftRegular k G :=
  TauCeti.indTrivialIso k (⊥ : Subgroup G) ≪≫ TauCeti.quotientBotIsoLeftRegular k

/-- The isomorphism from induction out of the trivial subgroup to the left regular
representation reads the underlying finitely supported function with inverted indices. -/
@[simp]
theorem indBotIsoLeftRegular_hom_hom_apply_coeff (v : indBot k G k) (g : G) :
    (dsimp% only
        (((indBotIsoLeftRegular : indBot k G k ≅ leftRegular k G).hom.hom v).coeff g)) =
      indBotEquivFinsupp k G k v g⁻¹ := by
  refine LinearMap.congr_fun
    (f := FunLike.evalLinearMap k (G →₀ k) g ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
      (indBotIsoLeftRegular : indBot k G k ≅ leftRegular k G).hom.hom.toLinearMap)
    (g := FunLike.evalLinearMap k (G →₀ k) g⁻¹ ∘ₗ (indBotEquivFinsupp k G k).toLinearMap)
    (IndV.hom_ext _ _ fun h ↦ LinearMap.ext fun a ↦ ?_) v
  -- Keep `IndV.mk` folded while exposing the two composed representation maps: rewriting the
  -- composition directly unfolds this reducible generator, after which the generator lemmas below
  -- no longer match.
  change ((indBotIsoLeftRegular : indBot k G k ≅ leftRegular k G).hom.hom
      (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) k) h a)).coeff
    g = indBotEquivFinsupp k G k
      (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) k) h a) g⁻¹
  simp only [indBotIsoLeftRegular, Iso.trans_hom, hom_comp,
    IntertwiningMap.comp_apply]
  rw [TauCeti.indTrivialIso_hom_hom_apply_mk,
    TauCeti.quotientBotIsoLeftRegular_hom_hom_single_mk,
    indBotEquivFinsupp_mk]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, inv_eq_iff_eq_inv]

/-- The inverse isomorphism, from the left regular representation back to induction out of the
trivial subgroup, likewise reads the underlying finitely supported function with inverted
indices. -/
@[simp]
theorem indBotEquivFinsupp_indBotIsoLeftRegular_inv_hom_apply (v : leftRegular k G) (g : G) :
    (dsimp% only (indBotEquivFinsupp k G k
        ((indBotIsoLeftRegular : indBot k G k ≅ leftRegular k G).inv.hom v) g)) = v.coeff g⁻¹ := by
  have h := indBotIsoLeftRegular_hom_hom_apply_coeff
    ((indBotIsoLeftRegular : indBot k G k ≅ leftRegular k G).inv.hom v) g⁻¹
  rw [hom_inv_apply, inv_inv] at h
  exact h.symm

end Induction

section Finite

variable [Finite G]

-- Mathlib's `indCoindIso` is stated with a decidability hypothesis on the right coset relation;
-- for the trivial subgroup we supply it classically.
attribute [local instance] Classical.decRel

/-- For a finite group, induction and coinduction from the trivial subgroup agree. -/
def indBotIsoCoindBot (X : Type u) [AddCommGroup X] [Module k X] : indBot k G X ≅ coindBot k G X :=
  indCoindIso (trivial k (⊥ : Subgroup G) X)

/-- For a finite group, the left regular representation $`k[G]` is coinduced from the trivial
subgroup. -/
def leftRegularIsoCoindBot : leftRegular k G ≅ coindBot k G k :=
  indBotIsoLeftRegular.symm ≪≫ indBotIsoCoindBot k

end Finite

section Restriction

variable (S : Subgroup G)

/-- The restriction to a subgroup {lean}`S` of a representation coinduced from the trivial subgroup
of {lean}`G` is coinduced from the trivial subgroup of {lean}`S`, on $`[G : S]` copies of the
coefficients: $`f \mapsto (s \mapsto (y \mapsto f(\operatorname{out}(y) \cdot s)))`
({forward}`resCoindBotIso_hom_hom_apply_coe`). -/
def resCoindBotIso (X : Type u) [AddCommGroup X] [Module k X] :
    res S.subtype (coindBot k G X) ≅ coindBot k S (G ⧸ S → X) :=
  mkIso <| .mk (coindBotEquivPi k G X ≪≫ₗ
    LinearEquiv.funCongrLeft k X
      ((Equiv.prodComm S (G ⧸ S)).trans Subgroup.groupEquivQuotientProdSubgroup.symm) ≪≫ₗ
    LinearEquiv.curry k X S (G ⧸ S) ≪≫ₗ (coindBotEquivPi k S (G ⧸ S → X)).symm) fun s ↦ by
    ext f h y
    -- Both sides evaluate `f` at a point of `G`, written through the coset decomposition of `G`.
    -- The goal is restated because the action of `s` on `res S.subtype (coindBot k G X)` is the
    -- `Representation.coind` operator applied through `LinearMap.funLeft`/`restrict`, and the
    -- forward map is a composite of `LinearEquiv.funCongrLeft` and `LinearEquiv.curry`: `simp`
    -- normalizes these into `Function.curry`/`funLeft` forms in which the argument
    -- `groupEquivQuotientProdSubgroup.symm (y, h)` is no longer exposed for its evaluation lemma.
    change f.val (Subgroup.groupEquivQuotientProdSubgroup.symm (y, h) * s) =
      f.val (Subgroup.groupEquivQuotientProdSubgroup.symm (y, h * s))
    rw [Subgroup.groupEquivQuotientProdSubgroup_symm_apply,
      Subgroup.groupEquivQuotientProdSubgroup_symm_apply, Subgroup.coe_mul, mul_assoc]

/-- The restriction of a coinduced representation to {lean}`S`:
$`f \mapsto (s \mapsto (y \mapsto f(\operatorname{out}(y) \cdot s)))`. -/
@[simp]
theorem resCoindBotIso_hom_hom_apply_coe (X : Type u) [AddCommGroup X] [Module k X]
    (f : coindBot k G X) (s : S) (y : G ⧸ S) :
    (dsimp% only ((((resCoindBotIso S X).hom.hom f).val s) y)) = f.val (y.out * s) :=
  -- The forward map evaluates `f` at the point of `G` with coset `y` and subgroup part `s`.
  congrArg f.val (Subgroup.groupEquivQuotientProdSubgroup_symm_apply y s)

/-- The inverse of the restriction of a coinduced representation to {lean}`S`: a function
$`F : S \to (G / S \to X)` goes to $`g \mapsto F(\operatorname{out}([g])^{-1} \cdot g, [g])`, read
through Mathlib's decomposition {name}`Subgroup.groupEquivQuotientProdSubgroup` of {lean}`g`. -/
@[simp]
theorem resCoindBotIso_inv_hom_apply_coe (X : Type u) [AddCommGroup X] [Module k X]
    (F : coindBot k S (G ⧸ S → X)) (g : G) :
    (dsimp% only (((resCoindBotIso S X).inv.hom F).val g)) =
      F.val (Subgroup.groupEquivQuotientProdSubgroup g).2 (g : G ⧸ S) :=
  (rfl)

/-- The restriction to a subgroup {lean}`S` of a representation induced from the trivial subgroup of
{lean}`G` is induced from the trivial subgroup of {lean}`S`, on the finitely supported functions
{lean}`G ⧸ S →₀ X`: a finitely supported function on $`G = S \times G / S` is a finitely supported
function on {lean}`S` with values finitely supported on $`G / S`
({forward}`indBotEquivFinsupp_resIndBotIso_hom_hom_apply`). -/
def resIndBotIso (X : Type u) [AddCommGroup X] [Module k X] :
    res S.subtype (indBot k G X) ≅ indBot k S (G ⧸ S →₀ X) :=
  mkIso <| .mk (indBotEquivFinsupp k G X ≪≫ₗ
    Finsupp.domLCongr (Subgroup.groupEquivQuotientProdSubgroup.trans (Equiv.prodComm (G ⧸ S) S)) ≪≫ₗ
    Finsupp.curryLinearEquiv k ≪≫ₗ (indBotEquivFinsupp k S (G ⧸ S →₀ X)).symm) fun s ↦
    LinearMap.ext fun v ↦ (indBotEquivFinsupp k S (G ⧸ S →₀ X)).injective <|
      Finsupp.ext fun t ↦ Finsupp.ext fun y ↦ by
        -- Both sides evaluate the finitely supported function of `v` at a point of `G`, written
        -- through the coset decomposition of `G`; the action of `s` is right translation.
        rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
          indBotEquivFinsupp_ρ_apply]
        simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
            LinearEquiv.apply_symm_apply,
          Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.curryLinearEquiv_apply,
          Finsupp.curry_apply, Finsupp.equivMapDomain_apply, Equiv.symm_trans_apply,
          Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
          Subgroup.groupEquivQuotientProdSubgroup_symm_apply]
        rw [indBotEquivFinsupp_ρ_apply, Subgroup.coe_mul, mul_assoc]

/-- The restriction of an induced representation to {lean}`S`: the finitely supported function
attached to {lean}`v` sends {lean}`s` to the finitely supported function
$`y \mapsto v(\operatorname{out}(y) \cdot s)`. -/
@[simp]
theorem indBotEquivFinsupp_resIndBotIso_hom_hom_apply (X : Type u) [AddCommGroup X] [Module k X]
    (v : indBot k G X) (s : S) (y : G ⧸ S) :
    (dsimp% only (indBotEquivFinsupp k S (G ⧸ S →₀ X) ((resIndBotIso S X).hom.hom v) s y)) =
      indBotEquivFinsupp k G X v (y.out * s) := by
  simp [resIndBotIso]

/-- The inverse of the restriction of an induced representation to {lean}`S`: the finitely supported
function on {lean}`G` attached to {lean}`W` evaluates {lean}`W` at the decomposition
{lean}`g = ⟦g⟧.out * (⟦g⟧.out⁻¹ * g)` of {lean}`g` into a coset and an element of {lean}`S`. -/
@[simp]
theorem indBotEquivFinsupp_resIndBotIso_inv_hom_apply (X : Type u) [AddCommGroup X] [Module k X]
    (W : indBot k S (G ⧸ S →₀ X)) (g : G) :
    (dsimp% only (indBotEquivFinsupp k G X ((resIndBotIso S X).inv.hom W) g)) =
      indBotEquivFinsupp k S (G ⧸ S →₀ X) W (Subgroup.groupEquivQuotientProdSubgroup g).2
        (g : G ⧸ S) := by
  simp [resIndBotIso, Finsupp.uncurry_apply]

end Restriction

section Invariants

variable (S : Subgroup G) (X : Type u) [AddCommGroup X] [Module k X]

/-- An {lean}`S`-invariant function $`G \to X` in $`\operatorname{Coind}_\bot^G X` is constant on
the cosets of {lean}`S`. -/
private theorem coindBot_apply_eq_of_mem_invariants
    {f : coindBot k G X} (hf : f ∈ Representation.invariants ((coindBot k G X).ρ.comp S.subtype))
    {a b : G} (hab : (a : G ⧸ S) = b) : f.val a = f.val b := by
  obtain ⟨s, rfl⟩ : ∃ s : S, b = a * s := ⟨⟨a⁻¹ * b, QuotientGroup.eq.1 hab⟩, by simp⟩
  exact (congrArg (fun f : coindBot k G X => f.val a) (hf s)).symm

variable [S.Normal]

/-- For a normal subgroup {lean}`S`, the {lean}`S`-invariants of the representation coinduced from
the trivial subgroup of {lean}`G` are coinduced from the trivial subgroup of $`G / S`: an
{lean}`S`-invariant function on {lean}`G` is a function on $`G / S`,
$`f \mapsto (y \mapsto f(\operatorname{out}(y)))`
({forward}`quotientToInvariantsCoindBotIso_hom_hom_apply_coe`). -/
def quotientToInvariantsCoindBotIso :
    (coindBot k G X).quotientToInvariants S ≅ coindBot k (G ⧸ S) X :=
  mkIso <| .mk
    { toFun f := ⟨fun y => f.val.val y.out, mem_coindV_bot k _⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun F := ⟨⟨fun g => F.val g, mem_coindV_bot k _⟩, fun s => by
        ext g
        exact congrArg F.val (QuotientGroup.mk_mul_of_mem g s.property)⟩
      left_inv f := by
        ext g
        exact coindBot_apply_eq_of_mem_invariants S X f.property (QuotientGroup.out_eq' _)
      right_inv F := by
        ext y
        exact congrArg F.val (QuotientGroup.out_eq' y) }
    fun y => by
      induction y using QuotientGroup.induction_on with | H g => ?_
      ext f y
      exact coindBot_apply_eq_of_mem_invariants S X f.property (by simp)

/-- The {lean}`S`-invariants of a coinduced representation, as a function on $`G / S`:
$`f \mapsto (y \mapsto f(\operatorname{out}(y)))`.
-/
@[simp]
theorem quotientToInvariantsCoindBotIso_hom_hom_apply_coe
    (f : (coindBot k G X).quotientToInvariants S) (y : G ⧸ S) :
    (dsimp% only (((quotientToInvariantsCoindBotIso S X).hom.hom f).val y)) = f.val.val y.out :=
  (rfl)

/-- An invariant function has the same value at a representative and at the chosen representative of
its coset. Together with {name}`quotientToInvariantsCoindBotIso_hom_hom_apply_coe`, this evaluates
the forward isomorphism on cosets of representatives. -/
@[simp]
theorem quotientToInvariants_coindBot_apply_out_mk
    (f : (coindBot k G X).quotientToInvariants S) (g : G) :
    f.val.val (QuotientGroup.mk g : G ⧸ S).out = f.val.val g :=
  coindBot_apply_eq_of_mem_invariants S X f.property (QuotientGroup.out_eq' _)

/-- A function on $`G / S`, as an {lean}`S`-invariant function on {lean}`G`:
$`F \mapsto (g \mapsto F([g]))`. -/
@[simp]
theorem quotientToInvariantsCoindBotIso_inv_hom_apply_coe_coe (F : coindBot k (G ⧸ S) X) (g : G) :
    (dsimp% only (((quotientToInvariantsCoindBotIso S X).inv.hom F).val.val g)) = F.val g :=
  (rfl)

end Invariants

section Coinvariants

variable (S : Subgroup G) [S.Normal] (X : Type u) [AddCommGroup X] [Module k X]

/-- The {lean}`G`-equivariant map $`[g \otimes x] \mapsto [g S \otimes x]` from
$`\operatorname{Ind}_\bot^G X` to $`\operatorname{Ind}_\bot^{G / S} X`. -/
private def indBotToIndBotQuotient :
    indBot k G X ⟶ res (QuotientGroup.mk' S) (indBot k (G ⧸ S) X) :=
  fromIndBot _ (IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
    (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) 1)

private theorem indBotToIndBotQuotient_hom_mk (g : G) (x : X) :
    (indBotToIndBotQuotient S X).hom
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x) =
      IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
        (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) (g : G ⧸ S) x := by
  rw [indBotToIndBotQuotient, fromIndBot_hom_mk]
  exact (ind_mk _ _ _ _ x).trans (congrArg (fun q => IndV.mk _ _ q x) (by simp))

/-- The map $`[g S \otimes x] \mapsto [[g \otimes x]]` from $`\operatorname{Ind}_\bot^{G / S} X` to
the {lean}`S`-coinvariants of $`\operatorname{Ind}_\bot^G X`. -/
private def indBotQuotientToCoinvariants :
    indBot k (G ⧸ S) X ⟶ (indBot k G X).quotientToCoinvariants S :=
  fromIndBot _ (Coinvariants.mk _ ∘ₗ IndV.mk (⊥ : Subgroup G).subtype
    (Representation.trivial k (⊥ : Subgroup G) X) 1)

private theorem indBotQuotientToCoinvariants_hom_mk (g : G) (x : X) :
    (indBotQuotientToCoinvariants S X).hom
        (IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
          (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) (g : G ⧸ S) x) =
      Coinvariants.mk _
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x) := by
  rw [indBotQuotientToCoinvariants, fromIndBot_hom_mk]
  exact congrArg (Coinvariants.mk _)
    ((ind_mk _ _ _ _ x).trans (congrArg (fun q => IndV.mk _ _ q x) (by simp)))

/-- For a normal subgroup {lean}`S`, the {lean}`S`-coinvariants of the representation induced from
the trivial subgroup of {lean}`G` are induced from the trivial subgroup of $`G / S`:
$`[[g \otimes x]] \mapsto [g S \otimes x]` ({forward}`quotientToCoinvariantsIndBotIso_hom_hom_mk`).
-/
def quotientToCoinvariantsIndBotIso :
    (indBot k G X).quotientToCoinvariants S ≅ indBot k (G ⧸ S) X where
  hom := ofHom
    { toLinearMap := Coinvariants.lift _ (indBotToIndBotQuotient S X).hom.toLinearMap
        fun s => LinearMap.ext fun a =>
          (hom_comm_apply (indBotToIndBotQuotient S X) (s : G) a).trans
            (by simp only [MonoidHom.coe_comp, QuotientGroup.coe_mk', Function.comp_apply,
              (QuotientGroup.eq_one_iff (s : G)).2 s.property, map_one, one_apply_eq_self,
              IntertwiningMap.toLinearMap_apply])
      isIntertwining' := fun q => by
        induction q using QuotientGroup.induction_on with | H g => ?_
        exact Coinvariants.hom_ext (LinearMap.ext fun a =>
          hom_comm_apply (indBotToIndBotQuotient S X) g a) }
  inv := indBotQuotientToCoinvariants S X
  hom_inv_id := Rep.hom_ext <| IntertwiningMap.ext <| Coinvariants.hom_ext <|
    IndV.hom_ext _ _ fun h => LinearMap.ext fun x =>
      (congrArg (indBotQuotientToCoinvariants S X).hom
        (indBotToIndBotQuotient_hom_mk S X h x)).trans
        (indBotQuotientToCoinvariants_hom_mk S X h x)
  inv_hom_id := indBot_hom_ext fun x => by
    have h₁ := indBotQuotientToCoinvariants_hom_mk (k := k) S X 1 x
    have h₂ := indBotToIndBotQuotient_hom_mk (k := k) S X 1 x
    rw [QuotientGroup.mk_one] at h₁ h₂
    rw [hom_comp, IntertwiningMap.comp_apply, h₁, hom_id, IntertwiningMap.id_apply]
    exact h₂

-- As for `indBotCounit_hom_mk`, the generator-evaluation lemmas below are pre-simp lemmas
-- (`@[simp↓]`): their `IndV.mk` arguments unfold under simp, so `@[simp]` would violate the
-- `simpNF` linter.
/-- {name}`Rep.quotientToCoinvariantsIndBotIso` on generators:
$`[[g \otimes x]] \mapsto [g S \otimes x]`. -/
@[simp↓]
theorem quotientToCoinvariantsIndBotIso_hom_hom_mk (g : G) (x : X) :
    (quotientToCoinvariantsIndBotIso S X).hom.hom (Coinvariants.mk _
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x)) =
      IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
        (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) (g : G ⧸ S) x :=
  indBotToIndBotQuotient_hom_mk S X g x

/-- The inverse of {name}`Rep.quotientToCoinvariantsIndBotIso` on generators:
$`[g S \otimes x] \mapsto [[g \otimes x]]`. -/
@[simp↓]
theorem quotientToCoinvariantsIndBotIso_inv_hom_mk (g : G) (x : X) :
    (quotientToCoinvariantsIndBotIso S X).inv.hom
        (IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
          (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) (g : G ⧸ S) x) =
      Coinvariants.mk _
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x) :=
  indBotQuotientToCoinvariants_hom_mk S X g x

end Coinvariants

end Rep
