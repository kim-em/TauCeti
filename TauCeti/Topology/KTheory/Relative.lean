/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Relative
public import TauCeti.Topology.KTheory.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance
public import Mathlib.Topology.UnitInterval
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative topological $`K^0` group of a pair

For a topological space $`X`, a subset $`Y \subseteq X` and a nontrivially normed field
$`\mathbb{k}`, {forward}`TauCeti.RelativeTopologicalKZero` applied to 𝕜, $`X` and $`Y`, written
$`K(X, Y)`, is the group of relative triples $`(E, F, \sigma)`: two finite-rank bundles $`E` and
$`F` over $`X` together with an isomorphism $`\sigma : E|_Y \cong F|_Y` of their restrictions to
$`Y`. The isomorphism is part of the data. Classes of triples are subject to

* isomorphism invariance, along bundle isomorphisms over $`X` that intertwine the two $`\sigma`;
* the direct-sum relation
  $`[E \oplus E', F \oplus F', \sigma \oplus \sigma'] = [E, F, \sigma] + [E', F', \sigma']`;
* the composition relation $`[E, G, \tau \circ \sigma] = [E, F, \sigma] + [F, G, \tau]`;
* homotopy invariance: $`[E, F, \sigma_0] = [E, F, \sigma_1]` when $`\sigma_0` and $`\sigma_1` are
  joined by a continuous path of isomorphisms over $`Y`
  ({name}`CategoryTheory.Iso.FiniteRankAtlasHomotopic`).

Consequently a degenerate triple, whose isomorphism is the restriction of an isomorphism over all of
$`X`, has class $`0`, so adding a triple $`(G, G, \operatorname{id})` does not change a class, and
$`[F, E, \sigma^{-1}] = -[E, F, \sigma]`. The first three relations present Weibel's relative group
{name}`TauCeti.RelativeK0` of the restriction functor from bundles over $`X` to bundles over $`Y`,
and $`K(X, Y)` is its quotient by homotopy. No compactness or closedness is assumed here; the
identification with the reduced group of the quotient $`X/Y` for a compact Hausdorff $`X` and a
closed $`Y` (Karoubi, II.2.35) is not part of this file.

The difference map $`K(X, Y) \to K^0(X)`, $`[E, F, \sigma] \mapsto [E] - [F]`, is an isomorphism
when $`Y` is empty ({forward}`TauCeti.RelativeTopologicalKZero.toTopologicalKZeroEquivOfIsEmpty`),
and $`K(X, X) = 0`.

A bundle morphism $`f : E \longrightarrow F` over $`X` that is bijective on every fibre over $`Y`
restricts to an isomorphism over $`Y`, and so has a relative class
{forward}`TauCeti.RelativeTopologicalKZero.ofHom` of $`f`. This is how symbols of elliptic
operators, which are invertible off the zero section of the cotangent bundle, define relative
classes. The class of a morphism is unchanged along a homotopy of morphisms over $`X \times [0, 1]`
that stays bijective over $`Y`.

## Main definitions

* {forward}`TauCeti.RelativeTopologicalKZero` applied to 𝕜, $`X` and $`Y`: the relative group
  $`K(X, Y)`, with the class {forward}`TauCeti.RelativeTopologicalKZero.of` of a triple.
* {forward}`TauCeti.RelativeTopologicalKZero.lift`: the universal property, for homotopy-invariant
  additive invariants of triples.
* {forward}`TauCeti.RelativeTopologicalKZero.toTopologicalKZero`: the difference map
  $`K(X, Y) \to K^0(X)`.
* {forward}`TauCeti.RelativeTopologicalKZero.ofHom`: the class of a bundle morphism bijective over
  $`Y`.

## Main results

* {forward}`TauCeti.RelativeTopologicalKZero.of_eq_of_finiteRankAtlasHomotopic`: homotopy invariance
  of classes.
* {forward}`TauCeti.RelativeTopologicalKZero.of_mapIso`: degenerate triples have class $`0`.
* {forward}`TauCeti.RelativeTopologicalKZero.toTopologicalKZeroEquivOfIsEmpty`:
  $`K(X, \emptyset) \simeq K^0(X)`.
* {forward}`TauCeti.RelativeTopologicalKZero.instSubsingletonUniv`: $`K(X, X) = 0`.
* {forward}`TauCeti.RelativeTopologicalKZero.ofHom_comp`,
  {forward}`TauCeti.RelativeTopologicalKZero.ofHom_eq_of_homotopy`: the class of a morphism is
  additive under composition and invariant under homotopy.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. *87* (1968),
  484–530, §2, for $`K(X, Y)` through triples $`(E, F, \sigma)` and the classes of elliptic symbols.
* M. Karoubi, _K-Theory: An Introduction_, Grundlehren *226*, Springer (1978), §II.2, for the
  relative group of a functor with the composition, sum and homotopy relations.
* G. Segal, _Equivariant K-theory_, Publ. Math. IHÉS *34* (1968), 129–151, §3.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback

namespace TauCeti

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

open FiniteRankAtlas

namespace RelativeTopologicalKZero

/-- The homotopy relations $`[E, F, \sigma_0] - [E, F, \sigma_1]` for $`\sigma_0` homotopic to
$`\sigma_1` through isomorphisms over {lean}`Y`, as a subgroup of the relative group of the
restriction functor. -/
noncomputable def homotopySubgroup (Y : Set X) :
    AddSubgroup (RelativeK0.{max u v} (restrictFunctor 𝕜 X Y)) :=
  AddSubgroup.closure {z | ∃ (A D : FiniteRankAtlas 𝕜 X)
    (σ₀ σ₁ : A.pullback (ContinuousMap.subtypeVal Y) ≅ D.pullback (ContinuousMap.subtypeVal Y)),
      σ₀.FiniteRankAtlasHomotopic σ₁ ∧ z = RelativeK0.of ⟨A, D, σ₀⟩ - RelativeK0.of ⟨A, D, σ₁⟩}

end RelativeTopologicalKZero

variable (𝕜 X) in
/-- The relative topological $`K^0` group $`K(X, Y)` of a pair: the abelian group generated by the
triples $`(E, F, \sigma)` of finite-rank bundles over {lean}`X` and an isomorphism
$`\sigma : E|_Y \cong F|_Y`, modulo isomorphism of triples, the direct-sum relation, the composition
relation $`[E, G, \tau \circ \sigma] = [E, F, \sigma] + [F, G, \tau]` and homotopy of $`\sigma`
through isomorphisms over {lean}`Y`. -/
def RelativeTopologicalKZero (Y : Set X) : Type (max u v) :=
  RelativeK0.{max u v} (restrictFunctor 𝕜 X Y) ⧸ RelativeTopologicalKZero.homotopySubgroup Y

namespace RelativeTopologicalKZero

variable {Y : Set X}

noncomputable instance : AddCommGroup (RelativeTopologicalKZero 𝕜 X Y) :=
  inferInstanceAs (AddCommGroup (RelativeK0 (restrictFunctor 𝕜 X Y) ⧸ homotopySubgroup Y))

/-- The quotient map from the relative group of the restriction functor to $`K(X, Y)`. -/
noncomputable def mk :
    RelativeK0.{max u v} (restrictFunctor 𝕜 X Y) →+ RelativeTopologicalKZero 𝕜 X Y :=
  QuotientAddGroup.mk' (homotopySubgroup Y)

theorem mk_surjective : Function.Surjective (mk : RelativeK0 (restrictFunctor 𝕜 X Y) → _) :=
  QuotientAddGroup.mk'_surjective _

/-- The class $`[E, F, \sigma]` of a relative triple, given as an object of the categorical pullback
of the restriction functor along itself. -/
noncomputable def of (x : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) :
    RelativeTopologicalKZero 𝕜 X Y :=
  mk (RelativeK0.of x)

@[simp]
theorem mk_of (x : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) :
    mk (RelativeK0.of x) = of x := (rfl)

/-- Isomorphic triples have the same class. -/
theorem of_congr {x y : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)} (e : x ≅ y) :
    of x = of y := by
  rw [of, of, RelativeK0.of_congr e]

/-- The direct-sum relation. -/
@[simp]
theorem of_tripleBiprod (x y : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) :
    of (RelativeK0.tripleBiprod _ x y) = of x + of y := by
  rw [of, RelativeK0.of_tripleBiprod, map_add, mk_of, mk_of]

/-- The composition relation $`[E, G, \tau \circ \sigma] = [E, F, \sigma] + [F, G, \tau]`. -/
theorem of_trans {A D G : FiniteRankAtlas 𝕜 X}
    (σ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D)
    (τ : (restrictFunctor 𝕜 X Y).obj D ≅ (restrictFunctor 𝕜 X Y).obj G) :
    of ⟨A, G, σ ≪≫ τ⟩ = of ⟨A, D, σ⟩ + of ⟨D, G, τ⟩ := by
  rw [of, RelativeK0.of_trans, map_add, mk_of, mk_of]

/-- The triple $`(E, E, \operatorname{id})` has class $`0`. -/
@[simp]
theorem of_refl (A : FiniteRankAtlas 𝕜 X) :
    of ⟨A, A, Iso.refl _⟩ = (0 : RelativeTopologicalKZero 𝕜 X Y) := by
  rw [of, RelativeK0.of_refl, map_zero]

/-- The inverse triple has the opposite class: $`[F, E, \sigma^{-1}] = -[E, F, \sigma]`. -/
@[simp]
theorem of_symm {A D : FiniteRankAtlas 𝕜 X}
    (σ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D) :
    of ⟨D, A, σ.symm⟩ = -of ⟨A, D, σ⟩ := by
  rw [of, RelativeK0.of_symm, map_neg, mk_of]

/-- A degenerate triple, whose isomorphism over {lean}`Y` is the restriction of an isomorphism over
{lean}`X`, has class $`0`. -/
@[simp]
theorem of_mapIso {A D : FiniteRankAtlas 𝕜 X} (γ : A ≅ D) :
    of ⟨A, D, (restrictFunctor 𝕜 X Y).mapIso γ⟩ = 0 := by
  rw [of, RelativeK0.of_mapIso, map_zero]

/-- *Homotopy invariance.* Triples whose isomorphisms over {lean}`Y` are homotopic through
isomorphisms have the same class. -/
theorem of_eq_of_finiteRankAtlasHomotopic {A D : FiniteRankAtlas 𝕜 X}
    {σ₀ σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D}
    (h : σ₀.FiniteRankAtlasHomotopic σ₁) : of ⟨A, D, σ₀⟩ = of ⟨A, D, σ₁⟩ := by
  rw [of, of, ← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨A, D, σ₀, σ₁, h, rfl⟩)

/-- Induction on $`K(X, Y)` through the classes of triples. -/
@[elab_as_elim]
theorem induction_on {motive : RelativeTopologicalKZero 𝕜 X Y → Prop}
    (z : RelativeTopologicalKZero 𝕜 X Y) (zero : motive 0)
    (of : ∀ x, motive (of x)) (add : ∀ a b, motive a → motive b → motive (a + b))
    (neg : ∀ a, motive a → motive (-a)) : motive z := by
  obtain ⟨z, rfl⟩ := mk_surjective z
  induction z using RelativeK0.induction_on with
  | zero => simpa using zero
  | of x => exact of x
  | add a b ha hb => simpa using add _ _ ha hb
  | neg a ha => simpa using neg _ ha

/-- Every element of $`K(X, Y)` is the class of a single triple. -/
theorem exists_eq_of (z : RelativeTopologicalKZero 𝕜 X Y) : ∃ x, z = of x := by
  obtain ⟨z, rfl⟩ := mk_surjective z
  obtain ⟨x, rfl⟩ := RelativeK0.exists_eq_of z
  exact ⟨x, rfl⟩

/-- Homomorphisms out of $`K(X, Y)` agreeing on classes of triples are equal. -/
theorem hom_ext {G : Type*} [AddMonoid G] {f g : RelativeTopologicalKZero 𝕜 X Y →+ G}
    (h : ∀ x, f (of x) = g (of x)) : f = g := by
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := exists_eq_of z
  exact h x

/-- The universal property: an additive invariant of relative triples that takes the same value
on triples whose isomorphisms are homotopic induces a homomorphism out of $`K(X, Y)`. -/
noncomputable def lift {G : Type*} [AddCommGroup G]
    (a : RelativeK0.AdditiveInvariant (restrictFunctor 𝕜 X Y) G)
    (ha : ∀ (A D : FiniteRankAtlas 𝕜 X)
      (σ₀ σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D),
        σ₀.FiniteRankAtlasHomotopic σ₁ → a.obj ⟨A, D, σ₀⟩ = a.obj ⟨A, D, σ₁⟩) :
    RelativeTopologicalKZero 𝕜 X Y →+ G :=
  QuotientAddGroup.lift _ (RelativeK0.lift a) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨A, D, σ₀, σ₁, h, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, RelativeK0.lift_of, RelativeK0.lift_of,
      ha A D σ₀ σ₁ h, sub_self]

@[simp]
theorem lift_of {G : Type*} [AddCommGroup G]
    (a : RelativeK0.AdditiveInvariant (restrictFunctor 𝕜 X Y) G)
    (ha : ∀ (A D : FiniteRankAtlas 𝕜 X)
      (σ₀ σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D),
        σ₀.FiniteRankAtlasHomotopic σ₁ → a.obj ⟨A, D, σ₀⟩ = a.obj ⟨A, D, σ₁⟩)
    (x : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) : lift a ha (of x) = a.obj x :=
  RelativeK0.lift_of a x

@[simp]
theorem lift_mk {G : Type*} [AddCommGroup G]
    (a : RelativeK0.AdditiveInvariant (restrictFunctor 𝕜 X Y) G)
    (ha : ∀ (A D : FiniteRankAtlas 𝕜 X)
      (σ₀ σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D),
        σ₀.FiniteRankAtlasHomotopic σ₁ → a.obj ⟨A, D, σ₀⟩ = a.obj ⟨A, D, σ₁⟩)
    (z : RelativeK0.{max u v} (restrictFunctor 𝕜 X Y)) : lift a ha (mk z) = RelativeK0.lift a z :=
  (rfl)

/-! ### The difference map to $`K^0(X)` -/

variable (𝕜 X Y) in
/-- The difference map $`K(X, Y) \to K^0(X)`, sending the class of a triple $`(E, F, \sigma)` to
$`[E] - [F]`. -/
noncomputable def toTopologicalKZero : RelativeTopologicalKZero 𝕜 X Y →+ TopologicalKZero 𝕜 X :=
  QuotientAddGroup.lift _ (RelativeK0.toSplitK0 _) <| by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨A, D, σ₀, σ₁, -, rfl⟩
    simp

@[simp]
theorem toTopologicalKZero_of (x : (restrictFunctor 𝕜 X Y) ⊡ (restrictFunctor 𝕜 X Y)) :
    toTopologicalKZero 𝕜 X Y (of x) = SplitK0.of x.fst - SplitK0.of x.snd :=
  RelativeK0.toSplitK0_of x

@[simp]
theorem toTopologicalKZero_mk (z : RelativeK0.{max u v} (restrictFunctor 𝕜 X Y)) :
    toTopologicalKZero 𝕜 X Y (mk z) = RelativeK0.toSplitK0 _ z := (rfl)

/-! ### Empty and full subsets -/

/-- Over the empty subset the difference map $`K(X, \emptyset) \to K^0(X)` is bijective. -/
theorem bijective_toTopologicalKZero_of_isEmpty [IsEmpty Y] :
    Function.Bijective (toTopologicalKZero 𝕜 X Y) := by
  let e : RelativeK0.{max u v} (restrictFunctor 𝕜 X Y) ≃+ TopologicalKZero 𝕜 X :=
    RelativeK0.toSplitK0EquivOfIsZero isZero_of_isEmpty
  have he (z) : toTopologicalKZero 𝕜 X Y (mk z) = e z :=
    (toTopologicalKZero_mk z).trans (RelativeK0.toSplitK0EquivOfIsZero_apply _ z).symm
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ⟨mk (e.symm k), by rw [he, e.apply_symm_apply]⟩⟩
  obtain ⟨a, rfl⟩ := mk_surjective a
  obtain ⟨b, rfl⟩ := mk_surjective b
  rw [he, he] at hab
  rw [e.injective hab]

variable (𝕜 X Y) in
/-- Over the empty subset a triple carries no isomorphism, and the difference map is an
isomorphism $`K(X, \emptyset) \simeq_{+} K^0(X)`. -/
noncomputable def toTopologicalKZeroEquivOfIsEmpty [IsEmpty Y] :
    RelativeTopologicalKZero 𝕜 X Y ≃+ TopologicalKZero 𝕜 X :=
  AddEquiv.ofBijective (toTopologicalKZero 𝕜 X Y) bijective_toTopologicalKZero_of_isEmpty

@[simp]
theorem toTopologicalKZeroEquivOfIsEmpty_apply [IsEmpty Y] (z : RelativeTopologicalKZero 𝕜 X Y) :
    toTopologicalKZeroEquivOfIsEmpty 𝕜 X Y z = toTopologicalKZero 𝕜 X Y z :=
  AddEquiv.ofBijective_apply _ _ z

/-- Over all of {lean}`X` every triple is degenerate, so $`K(X, X) = 0`. -/
instance instSubsingletonUniv : Subsingleton (RelativeTopologicalKZero 𝕜 X Set.univ) := by
  have := RelativeK0.subsingleton_of_fullyFaithful (fullyFaithfulRestrictFunctorUniv 𝕜 X)
  exact (QuotientAddGroup.mk'_surjective _).subsingleton

/-! ### Classes of bundle morphisms bijective over $`Y` -/

/-- The class $`[E, F, f|_Y]` of a bundle morphism $`f : E \longrightarrow F` over {lean}`X` that is
bijective on every fibre over {lean}`Y`, so that its restriction to {lean}`Y` is an isomorphism. -/
noncomputable def ofHom {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D)
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y)) : RelativeTopologicalKZero 𝕜 X Y :=
  of ⟨A, D, pullbackIsoOfBijective _ f fun y ↦ hf y y.property⟩

theorem ofHom_def {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D)
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y)) :
    ofHom f hf = of ⟨A, D, pullbackIsoOfBijective _ f fun y ↦ hf y y.property⟩ := (rfl)

@[simp]
theorem toTopologicalKZero_ofHom {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D)
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y)) :
    toTopologicalKZero 𝕜 X Y (ofHom f hf) = SplitK0.of A - SplitK0.of D :=
  toTopologicalKZero_of _

/-- The class of an isomorphism over {lean}`X` is $`0`. -/
@[simp]
theorem ofHom_eq_zero_of_isIso {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D) [IsIso f]
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y)) : ofHom f hf = 0 := by
  rw [ofHom_def, ← of_mapIso (asIso f)]
  congr 2
  exact Iso.ext (pullbackIsoOfBijective_hom _ _ _)

/-- The class of a composite is the sum of the classes. -/
theorem ofHom_comp {A D G : FiniteRankAtlas 𝕜 X} (f : A ⟶ D) (g : D ⟶ G)
    (hf : ∀ y ∈ Y, Function.Bijective (f.fiberMap y))
    (hg : ∀ y ∈ Y, Function.Bijective (g.fiberMap y)) :
    ofHom (f ≫ g) (fun y hy ↦ (hg y hy).comp (hf y hy)) = ofHom f hf + ofHom g hg := by
  rw [ofHom_def, ofHom_def, ofHom_def]
  refine Eq.trans ?_ (of_trans _ _)
  congr 2
  exact Iso.ext <| (pullbackIsoOfBijective_hom _ _ _).trans <| (pullbackMap_comp _ f g).trans <|
    congrArg₂ (· ≫ ·) (pullbackIsoOfBijective_hom _ _ _).symm
      (pullbackIsoOfBijective_hom _ _ _).symm

/-- *Homotopy invariance of the class of a morphism.* If {lean}`F` is a bundle morphism over
$`X \times [0, 1]` from the pullback of {lean}`A` to that of {lean}`D`, bijective on every fibre
over $`Y \times [0, 1]`, whose ends at $`0` and $`1` are {lean}`f₀` and {lean}`f₁`, then {lean}`f₀`
and {lean}`f₁` have the same class. -/
theorem ofHom_eq_of_homotopy {A D : FiniteRankAtlas 𝕜 X} {f₀ f₁ : A ⟶ D}
    (F : A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ⟶ D.pullback ContinuousMap.fst)
    (hF : ∀ y ∈ Y, ∀ t, Function.Bijective (F.fiberMap (y, t)))
    (h₀ : ∀ x, F.fiberMap (x, 0) = f₀.fiberMap x) (h₁ : ∀ x, F.fiberMap (x, 1) = f₁.fiberMap x)
    (hf₀ : ∀ y ∈ Y, Function.Bijective (f₀.fiberMap y))
    (hf₁ : ∀ y ∈ Y, Function.Bijective (f₁.fiberMap y)) :
    ofHom f₀ hf₀ = ofHom f₁ hf₁ := by
  rw [ofHom_def, ofHom_def]
  -- Pulling `F` back along `Y × [0, 1] → X × [0, 1]` gives an isomorphism between the pullbacks
  -- along `subtypeVal ∘ fst`, which are literally the pullbacks to `Y × [0, 1]` of the
  -- restrictions to `Y` (`pullback_comp`).
  refine of_eq_of_finiteRankAtlasHomotopic ⟨pullbackIsoOfBijective
    ((ContinuousMap.subtypeVal Y).prodMap (ContinuousMap.id unitInterval)) F
      fun p ↦ hF p.1 p.1.property p.2, fun y ↦ ⟨?_, ?_⟩⟩
  · exact (fiberMap_pullbackIsoOfBijective_hom _ F _ (y, 0)).trans <|
      (h₀ y).trans (fiberMap_pullbackIsoOfBijective_hom (.subtypeVal Y) f₀ _ y).symm
  · exact (fiberMap_pullbackIsoOfBijective_hom _ F _ (y, 1)).trans <|
      (h₁ y).trans (fiberMap_pullbackIsoOfBijective_hom (.subtypeVal Y) f₁ _ y).symm

end RelativeTopologicalKZero

end TauCeti
