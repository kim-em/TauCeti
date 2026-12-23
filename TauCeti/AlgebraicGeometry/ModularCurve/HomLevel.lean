/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
import scripts.DocRoles

set_option doc.verso true

/-!
# Moduli problems of homomorphisms to the group of points

Let $`A` be a group. Many level structures on an elliptic curve $`E` over a scheme $`S` are
homomorphisms $`\varphi` from $`A` into $`E(S)`, to the group of $`S`-points of $`E` satisfying a
condition $`p`: the naive level structures
({name (scope := "TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel")}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevel`)
ask that $`\varphi` be injective on every fibre, and the $`[\Gamma(N)]`-structures
({name (scope := "TauCeti.AlgebraicGeometry.ModularCurve.FullLevel")}`TauCeti.AlgebraicGeometry.ModuliProblem.gamma`)
that $`\varphi` be a Drinfeld basis of $`E[N]`.

An arrow $`(E'/S') \longrightarrow (E/S)` of $`\operatorname{Ell}/B` exhibits $`E'` as the base
change of $`E`, and composing with base change of points
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback)}`EllipticCurveGeom.pointsPullback`)
turns a homomorphism from $`A` to $`E(S)` into a homomorphism from $`A` to $`E'(S')`. When the
condition $`p` is stable under this pull-back, the homomorphisms satisfying it form a moduli problem
over $`\operatorname{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.homLevel)}`ModuliProblem.homLevel`).
Restriction along a homomorphism from $`A'` to $`A` which carries the condition on $`A` to the
condition on $`A'` is a morphism of such moduli problems
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.homLevelMap)}`ModuliProblem.homLevelMap`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.homLevel` applied to $`B`, $`A`, $`p` and
  $`\mathit{hp}`: the moduli problem of homomorphisms from $`A` to $`E(S)` satisfying a condition
  $`p` stable under base change.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.homLevelEquiv`: its level structures on an
  object $`(E/S)` of $`\operatorname{Ell}/B` are the homomorphisms from $`A` to $`E(S)` satisfying
  $`p`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.homLevelMap`: restriction of level structures
  along a homomorphism of groups.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.homLevelAction`: the right action of
  automorphisms of the source group, for a condition invariant under precomposition.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.homLevelEquiv_map`: the pull-back of a level
  structure along an arrow of $`\operatorname{Ell}/B` is its composite with base change of points.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.homLevelEquiv_homLevelMap_app`: restriction
  along $`\psi` composes a level structure with $`\psi`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

namespace ModuliProblem

variable (B) (A : Type) [Group A]

/-- *The moduli problem of homomorphisms from $`A` to $`E(S)` satisfying {lean}`p`* over
$`\operatorname{Ell}/B`, for a condition {lean}`p` stable under base change of points. Its level
structures on an object $`(E/S)` of $`\operatorname{Ell}/B` are the homomorphisms from $`A` to
$`E(S)` satisfying {lean}`p` ({forward}`homLevelEquiv`), and they pull back along an arrow of
$`\operatorname{Ell}/B` by base change of points ({forward}`homLevelEquiv_map`). The group {lean}`A`
lies in {lean}`Type`, as the groups $`(\mathbb{Z}/N\mathbb{Z})^r` of level structures do, so that
the level structures lie in the universe {lean}`Type (u + 1)` of moduli problems. -/
noncomputable def homLevel
    (p : ∀ X : EllObj B, (A →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap)) → Prop)
    (hp : ∀ {X Y : EllObj B} {φ} (f : X ⟶ Y), p Y φ →
      p X ((EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp φ)) :
    ModuliProblem B where
  obj X := ULift.{u + 1}
    {φ : A →* (𝟙_ (Over X.unop.base) ⟶ Over.mk X.unop.curve.structureMap) // p X.unop φ}
  map f := TypeCat.ofHom fun α ↦
    ⟨⟨(EllipticCurveGeom.pointsPullback f.unop.isPullback f.unop.zero_total).comp α.down.val,
      hp f.unop α.down.property⟩⟩
  map_id X := by
    ext α a
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr
      (by simp)).symm
  map_comp f g := by
    ext α a
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr
      (by simp)).symm

variable {B A}
  {p : ∀ X : EllObj B, (A →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap)) → Prop}
  {hp : ∀ {X Y : EllObj B} {φ} (f : X ⟶ Y), p Y φ →
    p X ((EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp φ)}

/-- The level structures of {lean}`homLevel B A p hp` on an object $`(E/S)` of
$`\operatorname{Ell}/B` are the homomorphisms from $`A` to $`E(S)` satisfying {lean}`p`. Unification
cannot recover the proof {lean}`hp` from the type of a level structure, by proof irrelevance, so
instances of {name}`homLevel` pass it by name. -/
noncomputable def homLevelEquiv (X : EllObj B) :
    (homLevel B A p hp).obj (op X) ≃
      {φ : A →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) // p X φ} :=
  Equiv.ulift

/-- The pull-back of a level structure of {lean}`homLevel B A p hp` along an arrow {lean}`f` of
$`\operatorname{Ell}/B` is its composite with base change of points along {lean}`f`. -/
@[simp]
theorem homLevelEquiv_map {X Y : EllObj B} (f : X ⟶ Y) (α : (homLevel B A p hp).obj (op Y)) :
    (homLevelEquiv X ((homLevel B A p hp).map f.op α)).val =
      (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp (homLevelEquiv Y α).val :=
  (rfl)

/-- Two morphisms into {name}`homLevel` agree if their underlying homomorphisms agree on every
level structure. -/
@[ext]
theorem homLevel_hom_ext {P : ModuliProblem B} {f g : P ⟶ homLevel B A p hp}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (homLevelEquiv X (f.app (op X) α)).val = (homLevelEquiv X (g.app (op X) α)).val) :
    f = g := by
  ext X α
  exact (homLevelEquiv X.unop).injective (Subtype.ext (h X.unop α))

section Map

variable {A' : Type} [Group A']
  {p' : ∀ X : EllObj B, (A' →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap)) → Prop}
  {hp' : ∀ {X Y : EllObj B} {φ} (f : X ⟶ Y), p' Y φ →
    p' X ((EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp φ)}

variable (B) in
/-- *Restriction of level structures.* A homomorphism {lean}`ψ : A' →* A` carrying homomorphisms
satisfying {lean}`p` to homomorphisms satisfying {lean}`p'` restricts level structures of
{lean}`homLevel B A p hp` to level structures of {lean}`homLevel B A' p' hp'`,
$`\varphi \mapsto \varphi \circ \psi`. -/
noncomputable def homLevelMap (ψ : A' →* A) (hψ : ∀ X φ, p X φ → p' X (φ.comp ψ)) :
    homLevel B A p hp ⟶ homLevel B A' p' hp' where
  app X := TypeCat.ofHom fun α ↦ ULift.up ⟨α.down.val.comp ψ, hψ _ _ α.down.property⟩

/-- Restriction along {lean}`ψ` composes a level structure with {lean}`ψ`. -/
@[simp]
theorem homLevelEquiv_homLevelMap_app (ψ : A' →* A) (hψ : ∀ X φ, p X φ → p' X (φ.comp ψ))
    (X : EllObj B) (α : (homLevel B A p hp).obj (op X)) :
    (homLevelEquiv X
      ((homLevelMap B ψ hψ : homLevel B A p hp ⟶ homLevel B A' p' hp').app (op X) α)).val =
      (homLevelEquiv X α).val.comp ψ :=
  (rfl)

end Map

section Action

variable (B A)
  (hσ : ∀ (X : EllObj B) φ (σ : MulAut A), p X φ → p X (φ.comp σ.toMonoidHom))

/-- The right action of automorphisms of {lean}`A` on level structures whose condition is invariant
under precomposition. An automorphism $`\sigma` sends a homomorphism $`\varphi` to
$`\varphi \circ \sigma`. -/
noncomputable def homLevelAction : (MulAut A)ᵐᵒᵖ →* Aut (homLevel B A p hp) where
  toFun σ := Aut.of
    { hom := homLevelMap B σ.unop.toMonoidHom fun X φ h ↦ hσ X φ σ.unop h
      inv := homLevelMap B σ.unop.symm.toMonoidHom fun X φ h ↦ hσ X φ σ.unop.symm h
      hom_inv_id := by ext; simp
      inv_hom_id := by ext; simp }
  map_one' := by
    apply Aut.ext
    rw [Aut.one_asIso]
    apply Iso.ext
    refine homLevel_hom_ext fun X α ↦ MonoidHom.ext fun a ↦ ?_
    simp
  map_mul' σ τ := by
    apply Aut.ext
    rw [Aut.mul_asIso]
    apply Iso.ext
    refine homLevel_hom_ext fun X α ↦ MonoidHom.ext fun a ↦ ?_
    simp

variable {B A}

/-- The action of {lean}`σ` precomposes a level structure with {lean}`σ`. -/
@[simp]
theorem homLevelEquiv_homLevelAction_hom_app (σ : (MulAut A)ᵐᵒᵖ) (X : EllObj B)
    (α : (homLevel B A p hp).obj (op X)) :
    (homLevelEquiv X ((homLevelAction B A hσ σ).asIso.hom.app (op X) α)).val =
      (homLevelEquiv X α).val.comp σ.unop.toMonoidHom :=
  homLevelEquiv_homLevelMap_app _ (fun X φ h ↦ hσ X φ σ.unop h) X α

/-- The inverse action precomposes a level structure with $`\sigma^{-1}`. -/
@[simp]
theorem homLevelEquiv_homLevelAction_inv_app (σ : (MulAut A)ᵐᵒᵖ) (X : EllObj B)
    (α : (homLevel B A p hp).obj (op X)) :
    (homLevelEquiv X ((homLevelAction B A hσ σ).asIso.inv.app (op X) α)).val =
      (homLevelEquiv X α).val.comp σ.unop.symm.toMonoidHom :=
  homLevelEquiv_homLevelMap_app _ (fun X φ h ↦ hσ X φ σ.unop.symm h) X α

end Action

end ModuliProblem

end TauCeti.AlgebraicGeometry
