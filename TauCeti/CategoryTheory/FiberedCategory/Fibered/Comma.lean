/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import TauCeti.CategoryTheory.FiberedCategory.Cleavage
import scripts.DocRoles

set_option doc.verso true

/-!
# Prefibred functors and adjoints of fibre inclusions into comma categories

Let $`p : \mathcal{X} \to \mathcal{S}` be a functor and $`S` an object of $`\mathcal{S}`. The strict
fibre {name (full := CategoryTheory.Functor.Fiber)}`Fiber` of $`p` over $`S` embeds into the comma
category $`S \downarrow p` of arrows $`S \longrightarrow p(b)` by $`a \mapsto (a, 𝟙 S)`, compatibly
with the projections to $`\mathcal{X}`. Quillen calls $`p` _prefibred_ when each of these functors
has a right adjoint. This file shows that this is equivalent to Mathlib's
{name (full := CategoryTheory.Functor.IsPreFibered)}`Functor.IsPreFibered`, the existence of
cartesian lifts in the sense of SGA 1 VI.5.1 and VI.6.1; no closure of cartesian morphisms under
composition ({name (full := CategoryTheory.Functor.IsFibered)}`Functor.IsFibered`) is involved.

The comparison is pointwise. A morphism $`u : (a, 𝟙 S) \longrightarrow (b, f)` of
$`S \downarrow p` is a morphism $`a \longrightarrow b` of $`\mathcal{X}` lying over $`f`, and it
is cartesian exactly when $`u` is a universal arrow from the fibre inclusion to $`(b, f)`, that is,
a terminal object of the costructured arrow category. So a right adjoint exists exactly when every
$`f` has a cartesian lift, and the counit of any right adjoint consists of cartesian morphisms. A
cleavage gives an explicit right adjoint, sending $`(b, f)` to the chosen pullback of $`b` along
$`f`.

Dually, the fibre embeds into $`p \downarrow S` by $`a \mapsto (a, 𝟙 S)`, and these functors all
have left adjoints exactly when {name}`CategoryTheory.Functor.op` of $`p` is prefibred, that is,
when every morphism of $`\mathcal{S}` has cocartesian lifts
({name (scope := "TauCeti.CategoryTheory.FiberedCategory.Opposite")}`CategoryTheory.Functor.IsPreFibered.op_iff`).
This is Quillen's precofibred condition, and it is deduced from the prefibred case for
{name}`CategoryTheory.Functor.op` of $`p` through
{name (full := CategoryTheory.Functor.Fiber.unopFunctor)}`Fiber.unopFunctor`, the inverse of
{name (full := CategoryTheory.Functor.Fiber.opEquivalence)}`Fiber.opEquivalence`, and
{name (full := CategoryTheory.costructuredArrowOpEquivalence)}`costructuredArrowOpEquivalence`.

## Main definitions

* {forward}`CategoryTheory.Functor.Fiber.toStructuredArrow` for $`p` and $`S`: the functor
  $`\operatorname{Fiber}(p, S) \to S \downarrow p`, $`a \mapsto (a, 𝟙 S)`.
* {forward}`CategoryTheory.Functor.Fiber.toStructuredArrowHomEquiv`: morphisms
  $`(a, 𝟙 S) \longrightarrow X` are the morphisms from $`a` to the right object of $`X` lying over
  the structure arrow of $`X`.
* {forward}`CategoryTheory.Functor.Cleavage.structuredArrowCounit` for $`L` and $`X`: the chosen
  cartesian morphism over the structure arrow of $`X`, as a morphism of $`S \downarrow p` into $`X`;
  it is a universal arrow to $`X`.
* {forward}`CategoryTheory.Functor.Cleavage.structuredArrowPullback` for $`L` and $`S`: the right
  adjoint of {forward}`CategoryTheory.Functor.Fiber.toStructuredArrow` for $`p` and $`S` given by a
  cleavage $`L`, with the adjunction
  {forward}`CategoryTheory.Functor.Cleavage.structuredArrowAdjunction` for $`L` and $`S`.
* {forward}`CategoryTheory.Functor.Fiber.toCostructuredArrow` for $`p` and $`S`: the functor
  $`\operatorname{Fiber}(p, S) \to p \downarrow S`, $`a \mapsto (a, 𝟙 S)`.

## Main results

* {forward}`CategoryTheory.Functor.Fiber.isCartesian_iff_nonempty_isTerminal`: the underlying
  morphism of $`u : (a, 𝟙 S) \longrightarrow X` is cartesian over the structure arrow of $`X`
  exactly when $`u` is a terminal object of the category
  {name (full := CategoryTheory.CostructuredArrow)}`CostructuredArrow` of costructured arrows from
  {forward}`CategoryTheory.Functor.Fiber.toStructuredArrow` for $`p` and $`S` to $`X`.
* {forward}`CategoryTheory.Functor.Fiber.isCartesian_counit_app_right`: the counit of any right
  adjoint of {forward}`CategoryTheory.Functor.Fiber.toStructuredArrow` for $`p` and $`S` consists of
  cartesian morphisms.
* {forward}`CategoryTheory.Functor.IsPreFibered.iff_isLeftAdjoint_toStructuredArrow`: $`p` is
  prefibred if and only if every {forward}`CategoryTheory.Functor.Fiber.toStructuredArrow` for $`p`
  and $`S` has a right adjoint.
* {forward}`CategoryTheory.Functor.IsPreFibered.op_iff_isRightAdjoint_toCostructuredArrow`:
  {name}`CategoryTheory.Functor.op` of $`p` is prefibred if and only if every
  {forward}`CategoryTheory.Functor.Fiber.toCostructuredArrow` for $`p` and $`S` has a left adjoint.

## References

* D. Quillen, _Higher algebraic K-theory: I_, Lecture Notes in Math. 341 (1973), §1, p. 93.
* C. Weibel, _The K-book_, Chapter IV, 3.7.3 (p. IV.31).
* [A. Grothendieck, M. Raynaud, _SGA 1_](https://arxiv.org/abs/math/0206203), Exposé VI, 5.1
  and 6.1.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Category Limits Opposite

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

namespace Fiber

/-! ### The fibre inclusion into $`S \downarrow p` -/

variable (p) in
/-- The functor {lean}`Fiber p S ⥤ StructuredArrow S p` sending an object $`a` of the fibre over
{lean}`S` to $`(a, 𝟙 S)`, that is, to the identity of {lean}`S` viewed as a morphism
$`S \longrightarrow p(a)`, and a morphism of the fibre to its underlying morphism in {lean}`𝒳`. -/
-- Exposed: the statements of `toStructuredArrow_obj_hom`, `toStructuredArrow_map_right` and
-- `toStructuredArrowHomEquiv` only typecheck when `toStructuredArrow` unfolds. It is
-- `implicit_reducible`, like `StructuredArrow.mk`, so that implicit arguments such as
-- `((toStructuredArrow p S).obj a).right` and `fiberInclusion.obj a` unify in `simp` and `rw`.
@[expose, implicit_reducible, simps! obj_right obj_hom map_right]
def toStructuredArrow (S : 𝒮) : Fiber p S ⥤ StructuredArrow S p where
  obj a := StructuredArrow.mk
    (eqToHom (IsHomLift.domain_eq p (𝟙 S) (𝟙 (fiberInclusion.obj a))).symm)
  map φ := StructuredArrow.homMk (fiberInclusion.map φ)
    (by simp [IsHomLift.fac' p (𝟙 S) (fiberInclusion.map φ)])

variable {S : 𝒮}

variable (p S) in
/-- The inclusion of the fibre into $`S \downarrow p` followed by the projection
$`S \downarrow p \to \mathcal{X}` is the inclusion of the fibre into {lean}`𝒳`. -/
@[simp]
lemma toStructuredArrow_comp_proj :
    toStructuredArrow p S ⋙ StructuredArrow.proj S p = fiberInclusion :=
  Functor.ext (fun _ ↦ by simp) fun _ _ _ ↦ by simp

/-- The underlying morphism of a morphism $`(a, 𝟙 S) \longrightarrow X` of $`S \downarrow p` lies
over the structure arrow of {lean}`X`. -/
instance isHomLift_hom_right {a : Fiber p S} {X : StructuredArrow S p}
    (u : (toStructuredArrow p S).obj a ⟶ X) : IsHomLift p X.hom u.right := by
  rw [← StructuredArrow.w u]
  simp

/-- Morphisms $`(a, 𝟙 S) \longrightarrow X` of $`S \downarrow p` are the morphisms
{lean}`fiberInclusion.obj a ⟶ X.right` of {lean}`𝒳` lying over the structure arrow of {lean}`X`. -/
def toStructuredArrowHomEquiv (a : Fiber p S) (X : StructuredArrow S p) :
    ((toStructuredArrow p S).obj a ⟶ X) ≃
      { φ : fiberInclusion.obj a ⟶ X.right // IsHomLift p X.hom φ } where
  toFun u := ⟨u.right, isHomLift_hom_right u⟩
  invFun φ := StructuredArrow.homMk φ.val (by
    obtain ⟨φ, hφ⟩ := φ
    dsimp only
    rw [IsHomLift.fac p X.hom φ]
    simp)
  left_inv u := by
    ext
    simp
  right_inv φ := by
    ext
    simp

@[simp]
lemma toStructuredArrowHomEquiv_apply_coe {a : Fiber p S} {X : StructuredArrow S p}
    (u : (toStructuredArrow p S).obj a ⟶ X) :
    (toStructuredArrowHomEquiv a X u).val = u.right := by
  simp [toStructuredArrowHomEquiv]

@[simp]
lemma toStructuredArrowHomEquiv_symm_apply_right {a : Fiber p S} {X : StructuredArrow S p}
    (φ : { φ : fiberInclusion.obj a ⟶ X.right // IsHomLift p X.hom φ }) :
    ((toStructuredArrowHomEquiv a X).symm φ).right = φ.val := by
  simp [toStructuredArrowHomEquiv]

/-- If the underlying morphism of $`u : (a, 𝟙 S) \longrightarrow X` is cartesian over the structure
arrow of {lean}`X`, then {lean}`u` is a universal arrow from {lean}`Fiber.toStructuredArrow p S` to
{lean}`X`, that is, a terminal object of {lean}`CostructuredArrow (Fiber.toStructuredArrow p S) X`.
-/
noncomputable def isTerminalOfIsCartesian {a : Fiber p S} {X : StructuredArrow S p}
    (u : (toStructuredArrow p S).obj a ⟶ X) [IsCartesian p X.hom u.right] :
    IsTerminal (CostructuredArrow.mk u) := by
  have hs (s : CostructuredArrow (toStructuredArrow p S) X) : IsHomLift p X.hom s.hom.right :=
    isHomLift_hom_right s.hom
  have hm (s : CostructuredArrow (toStructuredArrow p S) X) :
      IsHomLift p (𝟙 S) (IsCartesian.map p X.hom u.right s.hom.right) :=
    IsCartesian.map_isHomLift p X.hom u.right s.hom.right
  refine IsTerminal.ofUniqueHom (fun s ↦ CostructuredArrow.homMk
    (homOfLift (IsCartesian.map p X.hom u.right s.hom.right)) ?_) fun s m ↦ ?_
  · ext
    simp
  · ext
    simp only [CostructuredArrow.homMk_left, fiberInclusion_map_homOfLift]
    have : IsHomLift p (𝟙 S) (fiberInclusion.map m.left) := inferInstance
    apply IsCartesian.map_uniq
    simpa using congr_arg CommaMorphism.right (CostructuredArrow.w m)

/-- If $`u : (a, 𝟙 S) \longrightarrow X` is a universal arrow from
{lean}`Fiber.toStructuredArrow p S` to {lean}`X`, then its underlying morphism is cartesian over the
structure arrow of {lean}`X`. -/
lemma isCartesian_of_isTerminal {a : Fiber p S} {X : StructuredArrow S p}
    (u : (toStructuredArrow p S).obj a ⟶ X) (t : IsTerminal (CostructuredArrow.mk u)) :
    IsCartesian p X.hom u.right := by
  refine ⟨fun {a'} φ' hφ' ↦ ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fiber p S, fiberInclusion.obj b = a' :=
    ⟨mk (IsHomLift.domain_eq p X.hom φ'), fiberInclusion_mk _⟩
  let v : (toStructuredArrow p S).obj b ⟶ X := (toStructuredArrowHomEquiv b X).symm ⟨φ', hφ'⟩
  have hv : fiberInclusion.map (t.from (.mk v)).left ≫ u.right = φ' := by
    simpa [v] using congr_arg CommaMorphism.right (CostructuredArrow.w (t.from (.mk v)))
  refine ⟨fiberInclusion.map (t.from (.mk v)).left,
    ⟨(inferInstance : IsHomLift p (𝟙 S) (fiberInclusion.map (t.from (.mk v)).left)), hv⟩, ?_⟩
  rintro χ ⟨hχ, hfac⟩
  let m : CostructuredArrow.mk v ⟶ CostructuredArrow.mk u :=
    CostructuredArrow.homMk (homOfLift (hφ := hχ) χ) (by ext; simpa [v] using hfac)
  simpa [m] using congr_arg (fun n ↦ fiberInclusion.map n.left) (t.hom_ext m (t.from _))

/-- The underlying morphism of $`u : (a, 𝟙 S) \longrightarrow X` is cartesian over the structure
arrow of {lean}`X` if and only if {lean}`u` is a universal arrow from
{lean}`Fiber.toStructuredArrow p S` to {lean}`X`, that is, a terminal object of
{lean}`CostructuredArrow (Fiber.toStructuredArrow p S) X`. -/
theorem isCartesian_iff_nonempty_isTerminal {a : Fiber p S} {X : StructuredArrow S p}
    (u : (toStructuredArrow p S).obj a ⟶ X) :
    IsCartesian p X.hom u.right ↔ Nonempty (IsTerminal (CostructuredArrow.mk u)) :=
  ⟨fun _ ↦ ⟨isTerminalOfIsCartesian u⟩, fun ⟨t⟩ ↦ isCartesian_of_isTerminal u t⟩

/-- The underlying morphisms of the counit of any adjunction {lean}`toStructuredArrow p S ⊣ G` are
cartesian over the structure arrows. -/
theorem isCartesian_counit_app_right {G : StructuredArrow S p ⥤ Fiber p S}
    (adj : toStructuredArrow p S ⊣ G) (X : StructuredArrow S p) :
    IsCartesian p X.hom (adj.counit.app X).right :=
  isCartesian_of_isTerminal _ (mkTerminalOfRightAdjoint G adj X)

end Fiber

/-! ### The right adjoint given by a cleavage -/

namespace Cleavage

open Fiber

variable (L : p.Cleavage) {S : 𝒮}

/-- For a cleavage {lean}`L` and $`X : S \downarrow p`, the morphism
{lean}`(Fiber.toStructuredArrow p S).obj (L.obj X.hom (Fiber.mk rfl)) ⟶ X` of $`S \downarrow p`
given by the chosen cartesian morphism over {lean}`X.hom`, where
{lean}`(Fiber.mk rfl : Fiber p (p.obj X.right))` is {lean}`X.right` as an object of the fibre over
{lean}`p.obj X.right`. It is the counit of {forward}`Cleavage.structuredArrowAdjunction`. -/
noncomputable def structuredArrowCounit (X : StructuredArrow S p) :
    (Fiber.toStructuredArrow p S).obj (L.obj X.hom (Fiber.mk rfl)) ⟶ X :=
  (toStructuredArrowHomEquiv _ X).symm
    ⟨L.hom X.hom (Fiber.mk rfl), (L.isCartesian X.hom (Fiber.mk rfl)).toIsHomLift⟩

/-- The underlying morphism of {lean}`L.structuredArrowCounit X` is the chosen cartesian morphism.
-/
@[simp]
lemma structuredArrowCounit_right (X : StructuredArrow S p) :
    (L.structuredArrowCounit X).right = L.hom X.hom (Fiber.mk rfl) := by
  rw [structuredArrowCounit, toStructuredArrowHomEquiv_symm_apply_right]

/-- The underlying morphism of {lean}`L.structuredArrowCounit X` is cartesian over {lean}`X.hom`. -/
instance isCartesian_structuredArrowCounit_right (X : StructuredArrow S p) :
    IsCartesian p X.hom (L.structuredArrowCounit X).right := by
  rw [structuredArrowCounit_right]
  exact L.isCartesian X.hom (Fiber.mk rfl)

/-- {lean}`L.structuredArrowCounit X` is a universal arrow from {lean}`Fiber.toStructuredArrow p S`
to {lean}`X`. -/
noncomputable def isUniversalStructuredArrowCounit (X : StructuredArrow S p) :
    (CostructuredArrow.mk (L.structuredArrowCounit X)).IsUniversal :=
  isTerminalOfIsCartesian _

/-- Given a cleavage {lean}`L`, morphisms $`(a, 𝟙 S) \longrightarrow X` of $`S \downarrow p`
correspond to morphisms in the fibre from {lean}`a` to the chosen pullback of {lean}`X.right` along
{lean}`X.hom`: such a morphism is a morphism from $`a` to the right object of $`X` over
{lean}`X.hom` ({name}`Fiber.toStructuredArrowHomEquiv`), and these factor uniquely through the
chosen cartesian morphism ({name}`Cleavage.homEquiv`). -/
noncomputable def structuredArrowHomEquiv (a : Fiber p S) (X : StructuredArrow S p) :
    ((Fiber.toStructuredArrow p S).obj a ⟶ X) ≃ (a ⟶ L.obj X.hom (Fiber.mk rfl)) :=
  (Fiber.toStructuredArrowHomEquiv a X).trans (L.homEquiv X.hom (b := Fiber.mk rfl)).symm

/-- The inverse of {lean}`L.structuredArrowHomEquiv a X` composes with
{lean}`L.structuredArrowCounit X`. -/
@[simp]
lemma structuredArrowHomEquiv_symm_apply {a : Fiber p S} {X : StructuredArrow S p}
    (ψ : a ⟶ L.obj X.hom (Fiber.mk rfl)) :
    (L.structuredArrowHomEquiv a X).symm ψ =
      (Fiber.toStructuredArrow p S).map ψ ≫ L.structuredArrowCounit X := by
  ext
  simp only [StructuredArrow.comp_right, Fiber.toStructuredArrow_map_right,
    structuredArrowCounit_right]
  -- The left side is `(Fiber.toStructuredArrowHomEquiv a X).symm (L.homEquiv X.hom ψ)`, by the
  -- definition of `Equiv.trans`. Its two subtypes agree since `fiberInclusion.obj (Fiber.mk rfl)`
  -- is `X.right` by `rfl`, which `rw` does not see through, so the two lemmas are chained here.
  exact (Fiber.toStructuredArrowHomEquiv_symm_apply_right _).trans (L.homEquiv_apply_coe X.hom ψ)

/-- A morphism $`u : (a, 𝟙 S) \longrightarrow X` factors through {lean}`L.structuredArrowCounit X`
via {lean}`L.structuredArrowHomEquiv a X u`. -/
@[reassoc (attr := simp)]
lemma structuredArrowHomEquiv_fac {a : Fiber p S} {X : StructuredArrow S p}
    (u : (Fiber.toStructuredArrow p S).obj a ⟶ X) :
    (Fiber.toStructuredArrow p S).map (L.structuredArrowHomEquiv a X u) ≫
      L.structuredArrowCounit X = u := by
  rw [← structuredArrowHomEquiv_symm_apply, Equiv.symm_apply_apply]

/-- {lean}`L.structuredArrowHomEquiv` is natural in the fibre variable. -/
lemma structuredArrowHomEquiv_naturality {a' a : Fiber p S} {X : StructuredArrow S p}
    (f : a' ⟶ a) (u : (Fiber.toStructuredArrow p S).obj a ⟶ X) :
    L.structuredArrowHomEquiv a' X ((Fiber.toStructuredArrow p S).map f ≫ u) =
      f ≫ L.structuredArrowHomEquiv a X u := by
  rw [← Equiv.eq_symm_apply, structuredArrowHomEquiv_symm_apply, Functor.map_comp, assoc,
    structuredArrowHomEquiv_fac]

variable (S) in
/-- The right adjoint of {lean}`Fiber.toStructuredArrow p S` given by a cleavage {lean}`L`: it sends
$`(b, f : S \longrightarrow p(b))` to the chosen pullback of $`b` along $`f`. -/
-- Exposed: the statement of `structuredArrowAdjunction_counit_app` only typechecks when
-- `structuredArrowPullback` unfolds. It is `implicit_reducible`, like `Cleavage.pullback`, so that
-- `(L.structuredArrowPullback S).obj X` and `L.obj X.hom (Fiber.mk rfl)` unify in `simp`.
@[expose, implicit_reducible, simps! obj]
noncomputable def structuredArrowPullback : StructuredArrow S p ⥤ Fiber p S :=
  Adjunction.rightAdjointOfEquiv L.structuredArrowHomEquiv
    fun _ _ _ f u ↦ L.structuredArrowHomEquiv_naturality f u

variable (S) in
/-- The adjunction {lean}`Fiber.toStructuredArrow p S ⊣ L.structuredArrowPullback S` given by a
cleavage {lean}`L`. Its counit is {lean}`L.structuredArrowCounit`. -/
noncomputable def structuredArrowAdjunction :
    Fiber.toStructuredArrow p S ⊣ L.structuredArrowPullback S :=
  Adjunction.adjunctionOfEquivRight _ _

/-- The counit of {lean}`L.structuredArrowAdjunction S` is {lean}`L.structuredArrowCounit`. -/
@[simp]
lemma structuredArrowAdjunction_counit_app (X : StructuredArrow S p) :
    (L.structuredArrowAdjunction S).counit.app X = L.structuredArrowCounit X := by
  simp [structuredArrowAdjunction]

end Cleavage

/-! ### Quillen's prefibred functors -/

/-- The fibre inclusion {lean}`Fiber.toStructuredArrow p S` of a prefibred functor has a right
adjoint, given by the cleavage {lean}`IsPreFibered.cleavage p`. -/
instance Fiber.isLeftAdjoint_toStructuredArrow [p.IsPreFibered] (S : 𝒮) :
    (Fiber.toStructuredArrow p S).IsLeftAdjoint :=
  ((IsPreFibered.cleavage p).structuredArrowAdjunction S).isLeftAdjoint

/-- *Quillen's prefibred functors are the prefibred functors of SGA 1.* A functor {lean}`p` is
prefibred in the sense of Mathlib's {name}`Functor.IsPreFibered` (every morphism
$`R \longrightarrow p(a)` has a cartesian lift) if and only if, for every $`S`, the inclusion
{forward}`CategoryTheory.Functor.Fiber.toStructuredArrow` for $`p` and $`S` of the fibre over $`S`
into $`S \downarrow p` has a right adjoint (Quillen, Higher algebraic K-theory I, §1). -/
theorem IsPreFibered.iff_isLeftAdjoint_toStructuredArrow :
    p.IsPreFibered ↔ ∀ S : 𝒮, (Fiber.toStructuredArrow p S).IsLeftAdjoint := by
  refine ⟨fun _ S ↦ inferInstance, fun h ↦ ⟨fun {a R} f ↦ ?_⟩⟩
  let adj := Adjunction.ofIsLeftAdjoint (Fiber.toStructuredArrow p R)
  exact ⟨_, _, Fiber.isCartesian_counit_app_right adj (StructuredArrow.mk f)⟩

/-! ### The fibre inclusion into $`p \downarrow S` and precofibred functors -/

namespace Fiber

variable (p) in
/-- The functor {lean}`Fiber p S ⥤ CostructuredArrow p S` sending an object $`a` of the fibre over
{lean}`S` to $`(a, 𝟙 S)`, that is, to the identity of {lean}`S` viewed as a morphism
$`p(a) \longrightarrow S`, and a morphism of the fibre to its underlying morphism in {lean}`𝒳`. -/
-- Exposed: the statements of `toCostructuredArrow_obj_hom` and `toCostructuredArrow_map_left`
-- only typecheck when `toCostructuredArrow` unfolds. It is `implicit_reducible` for the same
-- reason as `toStructuredArrow`.
@[expose, implicit_reducible, simps! obj_left obj_hom map_left]
def toCostructuredArrow (S : 𝒮) : Fiber p S ⥤ CostructuredArrow p S where
  obj a := CostructuredArrow.mk
    (eqToHom (IsHomLift.domain_eq p (𝟙 S) (𝟙 (fiberInclusion.obj a))))
  map φ := CostructuredArrow.homMk (fiberInclusion.map φ)
    (by simp [IsHomLift.fac' p (𝟙 S) (fiberInclusion.map φ)])

variable {S : 𝒮}

variable (p S) in
/-- The inclusion of the fibre into $`p \downarrow S` followed by the projection
$`p \downarrow S \to \mathcal{X}` is the inclusion of the fibre into {lean}`𝒳`. -/
@[simp]
lemma toCostructuredArrow_comp_proj :
    toCostructuredArrow p S ⋙ CostructuredArrow.proj p S = fiberInclusion :=
  Functor.ext (fun _ ↦ by simp) fun _ _ _ ↦ by simp

variable (p S) in
/-- Under {name}`Fiber.unopFunctor` and {name}`costructuredArrowOpEquivalence`, the opposite of
{lean}`toCostructuredArrow p S` is {lean}`toStructuredArrow p.op (op S)`. -/
def toCostructuredArrowOpIso :
    unopFunctor p S ⋙ (toCostructuredArrow p S).op ⋙
        (costructuredArrowOpEquivalence p S).functor ≅
      toStructuredArrow p.op (op S) :=
  NatIso.ofComponents fun a ↦ StructuredArrow.isoMk (Iso.refl _)

variable (p S) in
/-- {lean}`Fiber.toCostructuredArrow p S` has a left adjoint exactly when
{lean}`Fiber.toStructuredArrow p.op (op S)` has a right adjoint. -/
theorem isRightAdjoint_toCostructuredArrow_iff :
    (toCostructuredArrow p S).IsRightAdjoint ↔ (toStructuredArrow p.op (op S)).IsLeftAdjoint := by
  have : (unopFunctor p S).IsEquivalence := by
    rw [← opEquivalence_inverse]
    infer_instance
  constructor
  · intro
    exact isLeftAdjoint_of_iso (toCostructuredArrowOpIso p S)
  · intro
    have h := isLeftAdjoint_of_iso (toCostructuredArrowOpIso p S).symm
    rw [isLeftAdjoint_comp_iff_right, isLeftAdjoint_comp_iff_left] at h
    have : (toCostructuredArrow p S).op.unop.IsRightAdjoint :=
      ⟨_, ⟨(Adjunction.ofIsLeftAdjoint (toCostructuredArrow p S).op).unop⟩⟩
    exact isRightAdjoint_of_iso (toCostructuredArrow p S).opUnopIso

end Fiber

/-- *Quillen's precofibred functors.* For a functor {lean}`p`, the opposite functor {lean}`p.op` is
prefibred, that is, every morphism $`p(a) \longrightarrow S` has a cocartesian lift
({name (scope := "TauCeti.CategoryTheory.FiberedCategory.Opposite")}`CategoryTheory.Functor.IsPreFibered.op_iff`),
if and only if, for every $`S`, the inclusion
{forward}`CategoryTheory.Functor.Fiber.toCostructuredArrow` for $`p` and $`S` of the fibre over $`S`
into $`p \downarrow S` has a left adjoint. -/
theorem IsPreFibered.op_iff_isRightAdjoint_toCostructuredArrow :
    p.op.IsPreFibered ↔ ∀ S : 𝒮, (Fiber.toCostructuredArrow p S).IsRightAdjoint := by
  simp only [Fiber.isRightAdjoint_toCostructuredArrow_iff,
    IsPreFibered.iff_isLeftAdjoint_toStructuredArrow]
  exact ⟨fun h S ↦ h (op S), fun h S ↦ by simpa using h S.unop⟩

/-- The fibre inclusion {lean}`Fiber.toCostructuredArrow p S` has a left adjoint when {lean}`p.op`
is prefibred, that is, when every morphism $`p(a) \longrightarrow S` has a cocartesian lift. -/
instance Fiber.isRightAdjoint_toCostructuredArrow [p.op.IsPreFibered] (S : 𝒮) :
    (Fiber.toCostructuredArrow p S).IsRightAdjoint :=
  IsPreFibered.op_iff_isRightAdjoint_toCostructuredArrow.mp inferInstance S

end CategoryTheory.Functor
