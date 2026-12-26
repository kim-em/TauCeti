/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifts of a residual representation and their strict classes

Let $`G` be a topological monoid (in practice a profinite group, such as a Galois group), $`k` a
field and $`\bar{\rho} : G \to \operatorname{GL}(n, k)` a residual representation (a monoid
homomorphism). For an object $`A` of the Artinian coefficient category $`C_{\Lambda}`, a _lift_
of $`\bar{\rho}` to $`A` is a homomorphism $`\rho : G \to \operatorname{GL}(n, A)` which is
continuous for the discrete topology on $`A` and whose reduction along the augmentation
$`A \to k` is $`\bar{\rho}`. Lifts are framed: they are matrices in a basis reducing to the
standard basis of $`k^n`. Pushing a lift forward along a
morphism $`A \longrightarrow B` of $`C_{\Lambda}` makes lifts a functor
$`C_{\Lambda} \to \mathbf{Type}`, the _framed lifting functor_ of Mazur's deformation theory.

The _strict kernel_ $`\hat{\Gamma}_n(A)`, the kernel of the reduction
$`\operatorname{GL}(n, A) \to \operatorname{GL}(n, k)`, acts on lifts by conjugation, and
pushforward is equivariant. The orbits are the _strict classes_ of lifts, which form the unframed
deformation functor $`\operatorname{Def}_{\bar{\rho}} : C_{\Lambda} \to \mathbf{Type}`. Strict
classes are finer than $`\operatorname{GL}(n, A)`-conjugacy classes: two lifts that are conjugate
only by a matrix not reducing to the identity are in general different deformations.

Since an object of $`C_{\Lambda}` carries no topology, continuity for the discrete topology is
expressed as {name}`IsLocallyConstant`. A residual representation admitting a lift is itself locally
constant, and over the residue field $`k` its only lift is itself; so both functors take a single
value on $`k` exactly when $`\bar{\rho}` is continuous for the discrete topology on $`k`.

## Main definitions

* {forward}`TauCeti.Deformation.ArtinLocalAlg.strictKernel` $`n` $`A`: the kernel
  $`\hat{\Gamma}_n(A)` of the reduction $`\operatorname{GL}(n, A) \to \operatorname{GL}(n, k)`.
* {forward}`TauCeti.Deformation.ArtinLocalAlg.strictKernelMap` $`n` $`f`: the homomorphism of strict
  kernels induced by a morphism $`f` of $`C_{\Lambda}`.
* {forward}`TauCeti.Deformation.Lift` ρbar $`A`: the lifts of $`\bar{\rho}` to $`A`.
* {forward}`TauCeti.Deformation.Lift.map` $`f`: the pushforward of lifts along a morphism $`f` of
  $`C_{\Lambda}`.
* {forward}`TauCeti.Deformation.liftFunctor` $`\Lambda` ρbar: the framed lifting functor
  $`C_{\Lambda} \to \mathbf{Type}`.
* {forward}`TauCeti.Deformation.StrictClass` ρbar $`A`: strict classes of lifts, the orbits of the
  conjugation action of $`\hat{\Gamma}_n(A)`.
* {forward}`TauCeti.Deformation.strictClassFunctor` $`\Lambda` ρbar: the deformation functor
  $`\operatorname{Def}_{\bar{\rho}} : C_{\Lambda} \to \mathbf{Type}` of strict classes, with the
  natural quotient map {forward}`TauCeti.Deformation.toStrictClass` $`\Lambda` ρbar.

## Main results

* {forward}`TauCeti.Deformation.Lift.isLocallyConstant_residual`: a residual representation with a
  lift is locally constant.
* {forward}`TauCeti.Deformation.Lift.nonempty_residue_iff`: $`\bar{\rho}` lifts to $`k` exactly when
  it is locally constant, and the lift is then unique.
* {forward}`TauCeti.Deformation.Lift.not_isSolvable_residue_range`: nonsolvability of the specified
  residual image implies nonsolvability of the image under canonical residue reduction.
* {forward}`TauCeti.Deformation.Lift.map_smul`: pushforward of lifts is equivariant for the
  conjugation actions of the strict kernels.
* {forward}`TauCeti.Deformation.StrictClass.mk_eq_mk_iff`: two lifts have the same strict class
  exactly when they are conjugate by an element of the strict kernel.
* {forward}`TauCeti.Deformation.StrictClass.mk_mem_image_toStrictClass_obj_iff`: for a subfunctor of
  the framed lifting functor stable under strict conjugation, a strict class lies in its image
  exactly when a representative lies in it.

## References

* B. Mazur, _Deforming Galois representations_, in _Galois groups over $`\mathbb{Q}`_, MSRI Publ. 16
  (1989), 385–437, §§1.1–1.2.
* T. Gee, _Modularity lifting theorems_, Essent. Number Theory 1 (2022), §3.1.
* M. Kisin, _Moduli of finite flat group schemes and modularity_, Ann. of Math. 170 (2009),
  §1.1 (lecture notes version: _Lectures on deformations of Galois representations_, Lecture 1).
-/

public section

open CategoryTheory Matrix

universe u v w x

namespace TauCeti.Deformation

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]

namespace ArtinLocalAlg

/-- Reducing a matrix over {lean}`A` to {lean}`k` after pushing it forward along a morphism
$`f : A \longrightarrow B` of $`C_{\Lambda}` is reducing it to {lean}`k`. -/
@[simp]
theorem map_augmentation_map {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (a : GL n A.obj.left) :
    GeneralLinearGroup.map (B.augmentation : B.obj.left →+* k)
        (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a) =
      GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) a :=
  GeneralLinearGroup.ext fun i j ↦ by simp

/-- Reduction to {lean}`k` is the identity on matrices over the residue field. -/
theorem map_augmentation_residue (a : GL n (residue Λ k).obj.left) :
    GeneralLinearGroup.map ((residue Λ k).augmentation : (residue Λ k).obj.left →+* k) a = a := by
  rw [augmentation_residue]
  -- The carrier of `residue Λ k` is `k`, and `AlgHom.id Λ k` is `RingHom.id k` as a ring map.
  exact DFunLike.congr_fun GeneralLinearGroup.map_id a

variable (n) in
/-- The _strict kernel_ $`\hat{\Gamma}_n(A)` of an object {lean}`A` of $`C_{\Lambda}`: the kernel of
the reduction $`\operatorname{GL}(n, A) \to \operatorname{GL}(n, k)` along the augmentation, the
matrices reducing to the identity. -/
def strictKernel (A : ArtinLocalAlg Λ k) : Subgroup (GL n A.obj.left) :=
  (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)).ker

theorem mem_strictKernel_iff {A : ArtinLocalAlg Λ k} {a : GL n A.obj.left} :
    a ∈ A.strictKernel n ↔ GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) a = 1 :=
  MonoidHom.mem_ker

/-- A matrix lies in the strict kernel exactly when each of its entries reduces to the
corresponding entry of the identity matrix. -/
theorem mem_strictKernel_iff_apply {A : ArtinLocalAlg Λ k} {a : GL n A.obj.left} :
    a ∈ A.strictKernel n ↔ ∀ i j, A.augmentation (a i j) = (1 : Matrix n n k) i j := by
  rw [mem_strictKernel_iff, GeneralLinearGroup.ext_iff]
  simp

/-- A morphism of $`C_{\Lambda}` maps the strict kernel of its source into that of its target. -/
theorem map_mem_strictKernel {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) {a : GL n A.obj.left}
    (ha : a ∈ A.strictKernel n) :
    GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a ∈ B.strictKernel n := by
  rw [mem_strictKernel_iff, map_augmentation_map, ← mem_strictKernel_iff]
  exact ha

variable (n) in
/-- The homomorphism $`\hat{\Gamma}_n(A) \to \hat{\Gamma}_n(B)` of strict kernels induced by a
morphism $`f : A \longrightarrow B` of $`C_{\Lambda}`, applying {lean}`f` to the matrix entries. -/
def strictKernelMap {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) : A.strictKernel n →* B.strictKernel n :=
  ((GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)).comp
    (A.strictKernel n).subtype).codRestrict _ fun a ↦ map_mem_strictKernel f a.property

@[simp]
theorem coe_strictKernelMap_apply {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (a : A.strictKernel n) :
    (strictKernelMap n f a : GL n B.obj.left) =
      GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a :=
  (rfl)

@[simp]
theorem strictKernelMap_id {A : ArtinLocalAlg Λ k} (a : A.strictKernel n) :
    strictKernelMap n (𝟙 A) a = a :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

theorem strictKernelMap_comp {A B C : ArtinLocalAlg Λ k} (f : A ⟶ B) (g : B ⟶ C)
    (a : A.strictKernel n) :
    strictKernelMap n (f ≫ g) a = strictKernelMap n g (strictKernelMap n f a) :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

/-- Over the residue field the strict kernel is trivial: reduction to {lean}`k` is the identity. -/
@[simp]
theorem strictKernel_residue : (residue Λ k).strictKernel n = ⊥ :=
  eq_bot_iff.mpr fun a ha ↦ by
    rw [Subgroup.mem_bot, ← map_augmentation_residue a]
    exact mem_strictKernel_iff.mp ha

instance : Subsingleton ((residue Λ k).strictKernel n) := by
  rw [strictKernel_residue]
  infer_instance

end ArtinLocalAlg

open ArtinLocalAlg

variable {G : Type w} [Monoid G] [TopologicalSpace G]

/-- A _lift_ of the residual representation {lean}`ρbar : G →* GL n k` to an object {lean}`A` of
$`C_{\Lambda}`: a homomorphism $`G \to \operatorname{GL}(n, A)`, continuous for the discrete
topology on {lean}`A`, whose reduction along the augmentation $`A \to k` is {lean}`ρbar`. -/
structure Lift (ρbar : G →* GL n k) (A : ArtinLocalAlg Λ k) where
  /-- The underlying homomorphism $`G \to \operatorname{GL}(n, A)`. -/
  toMonoidHom : G →* GL n A.obj.left
  /-- The lift is continuous for the discrete topology on {lean}`A`. -/
  isLocallyConstant' : IsLocallyConstant toMonoidHom
  /-- The lift reduces to {lean}`ρbar`. -/
  map_augmentation_comp' :
    (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)).comp toMonoidHom = ρbar

namespace Lift

variable {ρbar : G →* GL n k} {A B C : ArtinLocalAlg Λ k}

instance : FunLike (Lift ρbar A) G (GL n A.obj.left) where
  coe ρ := ρ.toMonoidHom
  coe_injective ρ ρ' h := by
    cases ρ
    cases ρ'
    congr
    exact DFunLike.coe_injective h

instance : MonoidHomClass (Lift ρbar A) G (GL n A.obj.left) where
  map_mul ρ := ρ.toMonoidHom.map_mul
  map_one ρ := ρ.toMonoidHom.map_one

/-- Lifts are determined by their values. -/
@[ext]
theorem ext {ρ ρ' : Lift ρbar A} (h : ∀ g, ρ g = ρ' g) : ρ = ρ' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toMonoidHom (ρ : Lift ρbar A) : ⇑ρ.toMonoidHom = ρ :=
  (rfl)

@[simp]
theorem coe_mk (ρ : G →* GL n A.obj.left) (h₁ h₂) : ⇑(⟨ρ, h₁, h₂⟩ : Lift ρbar A) = ρ :=
  (rfl)

/-- A lift is continuous for the discrete topology on {lean}`A`. -/
theorem isLocallyConstant (ρ : Lift ρbar A) : IsLocallyConstant ρ :=
  ρ.isLocallyConstant'

/-- A lift reduces to the residual representation. -/
@[simp]
theorem map_augmentation_apply (ρ : Lift ρbar A) (g : G) :
    GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) (ρ g) = ρbar g :=
  DFunLike.congr_fun ρ.map_augmentation_comp' g

/-- A residual representation admitting a lift is continuous for the discrete topology on {lean}`k`.
-/
theorem isLocallyConstant_residual (ρ : Lift ρbar A) : IsLocallyConstant ρbar := by
  have h : ⇑ρbar = GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) ∘ ρ :=
    funext fun g ↦ (ρ.map_augmentation_apply g).symm
  rw [h]
  exact ρ.isLocallyConstant.comp _

section Map

/-- The pushforward $`g \mapsto \operatorname{GL}(n, f)(\rho(g))` of a lift {lean}`ρ` along a
morphism $`f : A \longrightarrow B` of $`C_{\Lambda}`. -/
def map (f : A ⟶ B) (ρ : Lift ρbar A) : Lift ρbar B where
  toMonoidHom :=
    (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)).comp ρ.toMonoidHom
  isLocallyConstant' :=
    ρ.isLocallyConstant.comp (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left))
  map_augmentation_comp' := MonoidHom.ext fun g ↦ by simp

@[simp]
theorem map_apply (f : A ⟶ B) (ρ : Lift ρbar A) (g : G) :
    map f ρ g = GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) (ρ g) :=
  (rfl)

/-- Pushforward along the identity is the identity. -/
@[simp]
theorem map_id (ρ : Lift ρbar A) : map (𝟙 A) ρ = ρ :=
  ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by simp

/-- Pushforward along a composite is the composite of the pushforwards. -/
theorem map_comp (f : A ⟶ B) (f' : B ⟶ C) (ρ : Lift ρbar A) :
    map (f ≫ f') ρ = map f' (map f ρ) :=
  ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by simp

end Map

section Residue

/-- Over the residue field there is at most one lift: it is the residual representation. -/
instance : Subsingleton (Lift ρbar (residue Λ k)) where
  allEq ρ ρ' := ext fun g ↦ by
    rw [← map_augmentation_residue (ρ g), ← map_augmentation_residue (ρ' g),
      map_augmentation_apply, map_augmentation_apply]

/-- The residual representation lifts to {lean}`k` exactly when it is continuous for the discrete
topology on {lean}`k`; the lift is then unique. -/
theorem nonempty_residue_iff : Nonempty (Lift ρbar (residue Λ k)) ↔ IsLocallyConstant ρbar :=
  ⟨fun ⟨ρ⟩ ↦ ρ.isLocallyConstant_residual,
   fun h ↦ ⟨⟨ρbar, h, MonoidHom.ext fun g ↦ map_augmentation_residue (ρbar g)⟩⟩⟩

/-- If the image of the specified residual representation is nonsolvable, then so is the image
of the lift reduced along the canonical residue map. -/
theorem not_isSolvable_residue_range {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {rbar : Γ →* GL n k} (ρ : Lift rbar A)
    (hr : ¬ Group.IsSolvable rbar.range) :
    ¬ Group.IsSolvable
      ((GeneralLinearGroup.map (IsLocalRing.residue A.obj.left)).comp ρ.toMonoidHom).range := by
  intro h
  let : IsLocalHom A.augmentation.toRingHom :=
    IsLocalHom.of_surjective _ A.augmentation_surjective
  let f := IsLocalRing.ResidueField.lift A.augmentation.toRingHom
  let r := (GeneralLinearGroup.map (IsLocalRing.residue A.obj.left)).comp ρ.toMonoidHom
  have hf : f.comp (IsLocalRing.residue A.obj.left) = A.augmentation.toRingHom :=
    IsLocalRing.ResidueField.lift_comp_residue _
  have heq : (GeneralLinearGroup.map f).comp r = rbar := by
    dsimp only [r]
    rw [← MonoidHom.comp_assoc, ← GeneralLinearGroup.map_comp, hf]
    exact ρ.map_augmentation_comp'
  apply hr
  rw [← heq, MonoidHom.range_comp]
  exact Group.isSolvable_of_surjective (MonoidHom.subgroupMap_surjective _ r.range)

end Residue

section Conjugation

/-- The strict kernel $`\hat{\Gamma}_n(A)` acts on lifts to {lean}`A` by conjugation. -/
instance : SMul (A.strictKernel n) (Lift ρbar A) where
  smul a ρ :=
    { toMonoidHom := (MulAut.conj (a : GL n A.obj.left)).toMonoidHom.comp ρ.toMonoidHom
      isLocallyConstant' := ρ.isLocallyConstant.comp (MulAut.conj (a : GL n A.obj.left))
      map_augmentation_comp' := MonoidHom.ext fun g ↦ by simp [mem_strictKernel_iff.mp a.property] }

@[simp]
theorem smul_apply (a : A.strictKernel n) (ρ : Lift ρbar A) (g : G) :
    (a • ρ) g = a * ρ g * (a : GL n A.obj.left)⁻¹ :=
  (rfl)

instance : MulAction (A.strictKernel n) (Lift ρbar A) where
  one_smul ρ := ext fun g ↦ by simp
  mul_smul a b ρ := ext fun g ↦ by simp [mul_assoc]

/-- Pushforward along a morphism {lean}`f` of $`C_{\Lambda}` intertwines conjugation by {lean}`a`
with conjugation by the image of {lean}`a`. -/
theorem map_smul (f : A ⟶ B) (a : A.strictKernel n) (ρ : Lift ρbar A) :
    map f (a • ρ) = strictKernelMap n f a • map f ρ :=
  ext fun g ↦ by simp

end Conjugation

end Lift

variable (ρbar : G →* GL n k)

variable (Λ) in
/-- The _framed lifting functor_ $`C_{\Lambda} \to \mathbf{Type}` of the residual representation
{lean}`ρbar`, sending $`A` to the lifts of {lean}`ρbar` to $`A` and a morphism to pushforward of
lifts. -/
-- Exposed so that `(liftFunctor Λ ρbar).obj A` unfolds to `Lift ρbar A` in statements.
@[expose] def liftFunctor : ArtinLocalAlg Λ k ⥤ Type (max w v x) where
  obj A := Lift ρbar A
  map f := TypeCat.ofHom (Lift.map f)
  map_id A := by
    ext ρ : 3
    exact Lift.map_id ρ
  map_comp f f' := by
    ext ρ : 3
    exact Lift.map_comp f f' ρ

variable (Λ) in
@[simp]
theorem liftFunctor_obj (A : ArtinLocalAlg Λ k) : (liftFunctor Λ ρbar).obj A = Lift ρbar A :=
  (rfl)

variable (Λ) in
@[simp]
theorem liftFunctor_map_apply {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (ρ : Lift ρbar A) :
    (liftFunctor Λ ρbar).map f ρ = Lift.map f ρ :=
  (rfl)

/-- The _strict classes_ of lifts of {lean}`ρbar` to {lean}`A`: lifts up to conjugation by the
strict kernel $`\hat{\Gamma}_n(A)`. These are the values of the deformation functor of {lean}`ρbar`.
-/
-- Exposed as a quotient type: code generation needs its representation in other modules.
@[expose] def StrictClass (A : ArtinLocalAlg Λ k) : Type (max w v x) :=
  MulAction.orbitRel.Quotient (A.strictKernel n) (Lift ρbar A)

namespace StrictClass

variable {ρbar} {A B C : ArtinLocalAlg Λ k}

/-- The strict class of a lift. -/
def mk (ρ : Lift ρbar A) : StrictClass ρbar A :=
  Quotient.mk'' ρ

/-- Every strict class is the class of a lift. -/
theorem mk_surjective : Function.Surjective (mk : Lift ρbar A → StrictClass ρbar A) :=
  Quotient.mk''_surjective

/-- Two lifts have the same strict class exactly when they are conjugate by an element of the
strict kernel. -/
theorem mk_eq_mk_iff {ρ ρ' : Lift ρbar A} :
    mk ρ = mk ρ' ↔ ∃ a : A.strictKernel n, a • ρ = ρ' := by
  refine Quotient.eq''.trans ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]

/-- A function on lifts that is invariant under conjugation by the strict kernel descends to strict
classes. -/
def lift {β : Sort*} (f : Lift ρbar A → β) (hf : ∀ (a : A.strictKernel n) ρ, f (a • ρ) = f ρ) :
    StrictClass ρbar A → β :=
  Quotient.lift f fun ρ ρ' h ↦ by
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact hf a ρ'

@[simp]
theorem lift_mk {β : Sort*} (f : Lift ρbar A → β) (hf : ∀ (a : A.strictKernel n) ρ, f (a • ρ) = f ρ)
    (ρ : Lift ρbar A) : lift f hf (mk ρ) = f ρ :=
  (rfl)

/-- The descent of an invariant function to strict classes is unique. -/
theorem lift_unique {β : Sort*} (f : Lift ρbar A → β)
    (hf : ∀ (a : A.strictKernel n) ρ, f (a • ρ) = f ρ) (g : StrictClass ρbar A → β)
    (hg : ∀ ρ, g (mk ρ) = f ρ) : g = lift f hf :=
  funext fun c ↦ by
    obtain ⟨ρ, rfl⟩ := mk_surjective c
    exact hg ρ

/-- The pushforward of strict classes along a morphism $`f : A \longrightarrow B` of $`C_{\Lambda}`.
-/
def map (f : A ⟶ B) : StrictClass ρbar A → StrictClass ρbar B :=
  Quotient.map' (Lift.map f) fun ρ ρ' h ↦ by
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨_, (Lift.map_smul f a ρ').symm⟩)

@[simp]
theorem map_mk (f : A ⟶ B) (ρ : Lift ρbar A) : map f (mk ρ) = mk (Lift.map f ρ) :=
  (rfl)

/-- Pushforward of strict classes along the identity is the identity. -/
@[simp]
theorem map_id (c : StrictClass ρbar A) : map (𝟙 A) c = c := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp

/-- Pushforward of strict classes along a composite is the composite of the pushforwards. -/
theorem map_comp (f : A ⟶ B) (f' : B ⟶ C) (c : StrictClass ρbar A) :
    map (f ≫ f') c = map f' (map f c) := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp [Lift.map_comp]

/-- Over the residue field there is at most one strict class. -/
instance : Subsingleton (StrictClass ρbar (residue Λ k)) :=
  Quotient.instSubsingletonQuotient _

end StrictClass

variable (Λ) in
/-- The _deformation functor_ $`\operatorname{Def}_{\bar{\rho}} : C_{\Lambda} \to \mathbf{Type}` of
the residual representation {lean}`ρbar`, sending $`A` to the strict classes of lifts of
{lean}`ρbar` to $`A`. -/
-- Exposed so that `(strictClassFunctor Λ ρbar).obj A` unfolds to `StrictClass ρbar A` in
-- statements.
@[expose] def strictClassFunctor : ArtinLocalAlg Λ k ⥤ Type (max w v x) where
  obj A := StrictClass ρbar A
  map f := TypeCat.ofHom (StrictClass.map f)
  map_id A := by
    ext c : 3
    exact StrictClass.map_id c
  map_comp f f' := by
    ext c : 3
    exact StrictClass.map_comp f f' c

variable (Λ) in
@[simp]
theorem strictClassFunctor_obj (A : ArtinLocalAlg Λ k) :
    (strictClassFunctor Λ ρbar).obj A = StrictClass ρbar A :=
  (rfl)

variable (Λ) in
@[simp]
theorem strictClassFunctor_map_apply {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (c : StrictClass ρbar A) : (strictClassFunctor Λ ρbar).map f c = StrictClass.map f c :=
  (rfl)

variable (Λ) in
/-- The natural map from lifts to their strict classes. -/
def toStrictClass : liftFunctor Λ ρbar ⟶ strictClassFunctor Λ ρbar where
  app A := TypeCat.ofHom StrictClass.mk

variable (Λ) in
@[simp]
theorem toStrictClass_app_apply (A : ArtinLocalAlg Λ k) (ρ : Lift ρbar A) :
    (toStrictClass Λ ρbar).app A ρ = StrictClass.mk ρ :=
  (rfl)

variable {ρbar} in
/-- For a subfunctor {lean}`F` of the framed lifting functor whose values are stable under
conjugation by the strict kernel, a strict class lies in the image of {lean}`F` exactly when a
representative lies in {lean}`F`; every representative then does. -/
theorem StrictClass.mk_mem_image_toStrictClass_obj_iff {A : ArtinLocalAlg Λ k}
    {F : Subfunctor (liftFunctor Λ ρbar)}
    (hF : ∀ (a : A.strictKernel n) (ρ : Lift ρbar A), ρ ∈ F.obj A → a • ρ ∈ F.obj A)
    {ρ : Lift ρbar A} :
    StrictClass.mk ρ ∈ (F.image (toStrictClass Λ ρbar)).obj A ↔ ρ ∈ F.obj A := by
  refine ⟨?_, fun hρ ↦ ⟨ρ, hρ, toStrictClass_app_apply Λ ρbar A ρ⟩⟩
  rintro ⟨ρ', hρ', h⟩
  obtain ⟨a, rfl⟩ :=
    StrictClass.mk_eq_mk_iff.mp ((toStrictClass_app_apply Λ ρbar A ρ').symm.trans h)
  exact hF a ρ' hρ'

end TauCeti.Deformation
