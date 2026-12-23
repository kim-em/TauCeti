/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicative level problem

Let $`N \ge 1`. A *multiplicative level structure* of level $`N` on an elliptic curve $`E` over a
scheme $`S` is a closed immersion of group schemes $`\alpha : \mu_{N,S} \hookrightarrow E[N]` from
the group scheme of $`N`-th roots of unity ({name}`TauCeti.GroupScheme.mu`) to the $`N`-torsion of
$`E`: a homomorphism of group schemes over $`S` whose underlying morphism of schemes is a closed
immersion.

Let $`g : E' \longrightarrow E` be a morphism of elliptic curves which lies over
$`f : S' \longrightarrow S`, forms a pullback square with the structure morphisms and carries zero
to zero. Then $`E'[N]` is the base change of $`E[N]`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_torsionMap)}`EllipticCurveGeom.isPullback_torsionMap`)
and $`\mu_{N,S'}` is the base change of $`\mu_{N,S}`
({name (full := TauCeti.GroupScheme.isPullback_diagonalizableBaseChangeMap)}`GroupScheme.isPullback_diagonalizableBaseChangeMap`),
so a morphism $`\alpha : \mu_{N,S} \longrightarrow E[N]` over $`S` has a base change
$`\mu_{N,S'} \longrightarrow E'[N]` over $`S'`
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.muHomPullback)}`EllipticCurveGeom.muHomPullback`).
It is characterised by its composite with $`E'[N] \longrightarrow E' \longrightarrow E`
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.eq_muHomPullback_iff)}`EllipticCurveGeom.eq_muHomPullback_iff`),
and it is a pullback of $`\alpha` along $`E'[N] \longrightarrow E[N]`
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_muHomPullback)}`EllipticCurveGeom.isPullback_muHomPullback`).
Both group laws are compatible with base change
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.mul_left_torsionMap)}`EllipticCurveGeom.mul_left_torsionMap`
and
{name (full := TauCeti.GroupScheme.mul_left_diagonalizableBaseChangeMap)}`GroupScheme.mul_left_diagonalizableBaseChangeMap`),
so the base change of a homomorphism is a homomorphism, and the base change of a closed immersion is
a closed immersion. Base change is functorial, so the multiplicative level structures form a moduli
problem over $`\operatorname{Ell}/B` for every $`N \ge 1`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevel)}`ModuliProblem.multiplicativeLevel`):
isomorphisms carry the immersion to the immersion, and pull-back is base change.

For a unit $`a` of $`\mathbb{Z}/N\mathbb{Z}`, precomposition with the power map
$`[a] : \zeta \mapsto \zeta^a` of $`\mu_N` gives the diamond operator
$`\langle a\rangle(E, \alpha) = (E, \alpha \circ [a])`; these form an action of
$`(\mathbb{Z}/N\mathbb{Z})^\times` on the problem by automorphisms
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelDiamond)}`ModuliProblem.multiplicativeLevelDiamond`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.muHomPullback`: the base change of a
  morphism $`\mu_{N,S} \longrightarrow E[N]` over $`S`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevel` applied to $`B` and $`N`:
  the multiplicative level problem over $`\operatorname{Ell}/B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelEquiv`: its level structures
  on an object $`(E/S)` of $`\operatorname{Ell}/B` are the closed immersions of group schemes
  $`\mu_{N,S} \hookrightarrow E[N]`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelDiamond` applied to $`B` and
  $`N`: the diamond action of $`(\mathbb{Z}/N\mathbb{Z})^\times`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_muHomPullback`: the base change
  of $`\alpha : \mu_{N,S} \longrightarrow E[N]` is the base change of $`\alpha` along
  $`E'[N] \longrightarrow E[N]`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelEquiv_map`: the pull-back of
  a level structure along an arrow of $`\operatorname{Ell}/B` is its base change.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Chapter 4: moduli problems over
  $`\operatorname{Ell}`.
* M. Fütterer, _Motivic p-adic L-functions for families of modular forms_, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4, pp. 95–96: the multiplicative marking
  $`\mu_N \hookrightarrow E[N]`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry MonObj
open scoped MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S S' : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom S'}
  {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}

section Mu

variable (N : ℕ) [NeZero N] (hg : IsPullback g E'.structureMap E.structureMap f)
  (h0 : E'.zero ≫ g = f ≫ E.zero)

include hg h0

/-- *The base change of a morphism $`\mu_{N,S} \longrightarrow E[N]`.* For a morphism
$`g : E' \longrightarrow E` of elliptic curves forming a pullback square over
$`f : S' \longrightarrow S` and carrying zero to zero, the base change of a morphism
$`\alpha : \mu_{N,S} \longrightarrow E[N]` over {lean}`S` is the morphism
$`\mu_{N,S'} \longrightarrow E'[N]` over {lean}`S'` whose composite with
$`E'[N] \longrightarrow E[N]` is $`\mu_{N,S'} \longrightarrow \mu_{N,S}` followed by {lean}`α`
({forward}`muHomPullback_left_torsionMap`). -/
noncomputable def muHomPullback (α : (GroupScheme.mu S N).X ⟶ (E.torsion N).X) :
    (GroupScheme.mu S' N).X ⟶ (E'.torsion N).X :=
  Over.homMk ((isPullback_torsionMap N hg h0).lift
      (GroupScheme.diagonalizableBaseChangeMap (ULift (ZMod N)) f ≫ α.left)
      (GroupScheme.mu S' N).X.hom
      (by rw [Category.assoc, Over.w, GroupScheme.diagonalizableBaseChangeMap_hom]))
    ((isPullback_torsionMap N hg h0).lift_snd _ _ _)

variable (α : (GroupScheme.mu S N).X ⟶ (E.torsion N).X)

/-- The base change of {lean}`α`, followed by $`E'[N] \longrightarrow E[N]`, is
$`\mu_{N,S'} \longrightarrow \mu_{N,S}` followed by {lean}`α`. -/
@[reassoc (attr := simp)]
theorem muHomPullback_left_torsionMap :
    (muHomPullback N hg h0 α).left ≫ torsionMap N hg h0 =
      GroupScheme.diagonalizableBaseChangeMap (ULift (ZMod N)) f ≫ α.left :=
  (isPullback_torsionMap N hg h0).lift_fst _ _ _

/-- The base change of {lean}`α`, followed by $`E'[N] \longrightarrow E' \longrightarrow E`, is
$`\mu_{N,S'} \longrightarrow \mu_{N,S}` followed by {lean}`α` and $`E[N] \longrightarrow E`. -/
@[reassoc (attr := simp)]
theorem muHomPullback_left_torsionι :
    (muHomPullback N hg h0 α).left ≫ (E'.torsionι N).left ≫ g =
      GroupScheme.diagonalizableBaseChangeMap (ULift (ZMod N)) f ≫ α.left ≫
        (E.torsionι N).left := by
  rw [← torsionMap_torsionι N hg h0, muHomPullback_left_torsionMap_assoc]

/-- *Characterisation of the base change.* A morphism $`\beta : \mu_{N,S'} \longrightarrow E'[N]`
over {lean}`S'` is the base change of {lean}`α` exactly when its composite with
$`E'[N] \longrightarrow E' \longrightarrow E` is $`\mu_{N,S'} \longrightarrow \mu_{N,S}` followed by
{lean}`α` and $`E[N] \longrightarrow E`. -/
theorem eq_muHomPullback_iff (β : (GroupScheme.mu S' N).X ⟶ (E'.torsion N).X) :
    β = muHomPullback N hg h0 α ↔
      β.left ≫ (E'.torsionι N).left ≫ g =
        GroupScheme.diagonalizableBaseChangeMap (ULift (ZMod N)) f ≫ α.left ≫
          (E.torsionι N).left := by
  refine ⟨fun h ↦ h ▸ muHomPullback_left_torsionι N hg h0 α, fun h ↦ ?_⟩
  rw [← muHomPullback_left_torsionι N hg h0 α, ← torsionMap_torsionι N hg h0] at h
  ext1
  refine (isPullback_torsionMap N hg h0).hom_ext
    ((cancel_mono (E.torsionι N).left).mp (by simpa only [Category.assoc] using h)) ?_
  simp only [Over.w]

/-- *The base change of {lean}`α` is a pullback of {lean}`α`*: the square formed by
$`\mu_{N,S'} \longrightarrow \mu_{N,S}`, the base change of {lean}`α`, {lean}`α` and
$`E'[N] \longrightarrow E[N]` is a pullback square. -/
theorem isPullback_muHomPullback :
    IsPullback (GroupScheme.diagonalizableBaseChangeMap (ULift (ZMod N)) f)
      (muHomPullback N hg h0 α).left α.left (torsionMap N hg h0) :=
  .of_bot (by rw [Over.w, Over.w]; exact GroupScheme.isPullback_diagonalizableBaseChangeMap _ f)
    (muHomPullback_left_torsionMap N hg h0 α).symm (isPullback_torsionMap N hg h0)

/-- The base change of a closed immersion $`\mu_{N,S} \longrightarrow E[N]` is a closed immersion.
-/
instance isClosedImmersion_muHomPullback_left [IsClosedImmersion α.left] :
    IsClosedImmersion (muHomPullback N hg h0 α).left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_muHomPullback N hg h0 α)
    ‹_›

/-- The base change of a homomorphism of group schemes $`\mu_{N,S} \longrightarrow E[N]` is a
homomorphism. -/
instance isMonHom_muHomPullback [IsMonHom α] : IsMonHom (muHomPullback N hg h0 α) where
  one_hom := by
    ext1
    refine (isPullback_torsionMap N hg h0).hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
    simp [GroupScheme.one_left_diagonalizableBaseChangeMap_assoc,
      Over.one_left_comp_of_mul_left_comp (torsionMap_hom N hg h0) (mul_left_torsionMap N hg h0)]
  mul_hom := by
    ext1
    refine (isPullback_torsionMap N hg h0).hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
    simp [GroupScheme.mul_left_diagonalizableBaseChangeMap_assoc, Over.mul_hom_left,
      Over.tensorHom_left,
      mul_left_torsionMap, pullback.map_comp_assoc]

/-- Base change commutes with precomposition by the power maps of $`\mu_N`. -/
theorem muHomPullback_muPow (a : ZMod N) :
    muHomPullback N hg h0 ((GroupScheme.muPow S N a).hom.hom ≫ α) =
      (GroupScheme.muPow S' N a).hom.hom ≫ muHomPullback N hg h0 α :=
  ((eq_muHomPullback_iff N hg h0 _ _).mpr (by
    simp [GroupScheme.muPow_def,
      GroupScheme.diagonalizableMap_left_diagonalizableBaseChangeMap_assoc])).symm

end Mu

end EllipticCurveGeom

namespace ModuliProblem

variable {B : Scheme.{u}}

variable (B) (N : ℕ) [NeZero N]

/-- *The multiplicative level problem* over $`\operatorname{Ell}/B`. A level structure on an object
$`(E/S)` of $`\operatorname{Ell}/B` is a closed immersion of group schemes
$`\mu_{N,S} \hookrightarrow E[N]` ({forward}`multiplicativeLevelEquiv`), and it pulls back along an
arrow of $`\operatorname{Ell}/B` by base change ({forward}`multiplicativeLevelEquiv_map`). -/
noncomputable def multiplicativeLevel : ModuliProblem B where
  obj X := ULift.{u + 1}
    {α : (GroupScheme.mu X.unop.base N).X ⟶ (X.unop.curve.torsion N).X //
      IsMonHom α ∧ IsClosedImmersion α.left}
  map φ := TypeCat.ofHom fun α ↦
    ⟨⟨EllipticCurveGeom.muHomPullback N φ.unop.isPullback φ.unop.zero_total α.down.val, by
      obtain ⟨_, _⟩ := α.down.property
      exact ⟨inferInstance, inferInstance⟩⟩⟩
  map_id X := by
    ext α
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_muHomPullback_iff _ _ _ _ _).mpr
      (by simp)).symm
  map_comp φ ψ := by
    ext α
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_muHomPullback_iff _ _ _ _ _).mpr
      (by simp [GroupScheme.diagonalizableBaseChangeMap_comp])).symm

variable {B N}

/-- The level structures of the multiplicative level problem on an object $`(E/S)` of
$`\operatorname{Ell}/B` are the closed immersions of group schemes
$`\mu_{N,S} \hookrightarrow E[N]`. -/
noncomputable def multiplicativeLevelEquiv (X : EllObj B) :
    (multiplicativeLevel B N).obj (op X) ≃
      {α : (GroupScheme.mu X.base N).X ⟶ (X.curve.torsion N).X //
        IsMonHom α ∧ IsClosedImmersion α.left} :=
  Equiv.ulift

/-- The pull-back of a multiplicative level structure along an arrow {lean}`φ` of
$`\operatorname{Ell}/B` is its base change along {lean}`φ`. -/
@[simp]
theorem multiplicativeLevelEquiv_map {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (multiplicativeLevel B N).obj (op Y)) :
    (multiplicativeLevelEquiv X ((multiplicativeLevel B N).map φ.op α)).val =
      EllipticCurveGeom.muHomPullback N φ.isPullback φ.zero_total
        (multiplicativeLevelEquiv Y α).val :=
  (rfl)

/-- Two morphisms into the multiplicative level problem agree if they agree on every level
structure. -/
@[ext]
theorem multiplicativeLevel_hom_ext {P : ModuliProblem B} {f g : P ⟶ multiplicativeLevel B N}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (multiplicativeLevelEquiv X (f.app (op X) α)).val =
        (multiplicativeLevelEquiv X (g.app (op X) α)).val) :
    f = g := by
  ext X α
  exact (multiplicativeLevelEquiv X.unop).injective (Subtype.ext (h X.unop α))

section Diamond

/-- The diamond operator $`\langle a\rangle : (E, \alpha) \mapsto (E, \alpha \circ [a])` of a unit
{lean}`a` of $`\mathbb{Z}/N\mathbb{Z}`, as an endomorphism of the multiplicative level problem;
$`[a]` is the power map $`\zeta \mapsto \zeta^a` of $`\mu_N`. -/
noncomputable def multiplicativeLevelDiamondHom (a : (ZMod N)ˣ) :
    multiplicativeLevel B N ⟶ multiplicativeLevel B N where
  app X := TypeCat.ofHom fun α ↦
    ⟨⟨(GroupScheme.muPow X.unop.base N a).hom.hom ≫ α.down.val, by
      obtain ⟨_, _⟩ := α.down.property
      exact ⟨inferInstance, by rw [Over.comp_left]; infer_instance⟩⟩⟩
  naturality X Y φ := by
    ext α
    exact ULift.ext (Subtype.ext (EllipticCurveGeom.muHomPullback_muPow N φ.unop.isPullback
      φ.unop.zero_total α.down.val a).symm)

/-- The diamond operator $`\langle a\rangle` precomposes a level structure with the power map
$`[a]`. -/
@[simp]
theorem multiplicativeLevelEquiv_multiplicativeLevelDiamondHom_app (a : (ZMod N)ˣ) (X : EllObj B)
    (α : (multiplicativeLevel B N).obj (op X)) :
    (multiplicativeLevelEquiv X ((multiplicativeLevelDiamondHom a).app (op X) α)).val =
      (GroupScheme.muPow X.base N a).hom.hom ≫ (multiplicativeLevelEquiv X α).val :=
  (rfl)

/-- The diamond operators compose by multiplying units:
$`\langle a\rangle \circ \langle b\rangle = \langle ab\rangle`. -/
theorem multiplicativeLevelDiamondHom_mul (a b : (ZMod N)ˣ) :
    multiplicativeLevelDiamondHom (a * b) =
      multiplicativeLevelDiamondHom (B := B) b ≫ multiplicativeLevelDiamondHom a := by
  ext X α : 2
  simp [Units.val_mul, GroupScheme.muPow_mul]

/-- The diamond operator of the unit $`1` is the identity. -/
@[simp]
theorem multiplicativeLevelDiamondHom_one :
    multiplicativeLevelDiamondHom (B := B) (1 : (ZMod N)ˣ) = 𝟙 _ := by
  ext X α : 2
  simp

variable (B N) in
/-- *The diamond operators* $`\langle a\rangle(E, \alpha) = (E, \alpha \circ [a])`, for the units
$`a` of $`\mathbb{Z}/N\mathbb{Z}`, as an action of $`(\mathbb{Z}/N\mathbb{Z})^\times` on the
multiplicative level problem by automorphisms. -/
noncomputable def multiplicativeLevelDiamond : (ZMod N)ˣ →* Aut (multiplicativeLevel B N) where
  toFun a := .of
    { hom := multiplicativeLevelDiamondHom a
      inv := multiplicativeLevelDiamondHom a⁻¹
      hom_inv_id := by rw [← multiplicativeLevelDiamondHom_mul, inv_mul_cancel,
        multiplicativeLevelDiamondHom_one]
      inv_hom_id := by rw [← multiplicativeLevelDiamondHom_mul, mul_inv_cancel,
        multiplicativeLevelDiamondHom_one] }
  map_one' := Aut.ext (Iso.ext multiplicativeLevelDiamondHom_one)
  map_mul' a b := Aut.ext (Iso.ext (multiplicativeLevelDiamondHom_mul a b))

/-- The automorphism $`\langle a\rangle` of the multiplicative level problem is
{lean}`multiplicativeLevelDiamondHom a`. -/
@[simp]
theorem multiplicativeLevelDiamond_asIso_hom (a : (ZMod N)ˣ) :
    (multiplicativeLevelDiamond B N a).asIso.hom = multiplicativeLevelDiamondHom a :=
  (rfl)

end Diamond

end ModuliProblem

end TauCeti.AlgebraicGeometry
