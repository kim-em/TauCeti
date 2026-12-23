/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Scheme
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
import scripts.DocRoles

set_option doc.verso true

/-!
# The moduli problem $`[\Gamma_1(N)]`

Following Katz and Mazur, a $`[\Gamma_1(N)]`-structure on an elliptic curve $`E` over a scheme $`S`
is an $`S`-point $`P` of $`E` of exact order $`N`: the divisor $`[P] + [2P] + \cdots + [NP]` on $`E`
is a subgroup scheme
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder)}`EllipticCurveGeom.IsOfExactOrder`).
This is Drinfeld's notion, which makes sense over every base, including bases on which $`N` is not
invertible.

An arrow $`(E'/S') \longrightarrow (E/S)` of $`\operatorname{Ell}/B` exhibits $`E'` as the base
change of $`E`, so every $`S`-point of $`E` has a base change, an $`S'`-point of $`E'`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback)}`EllipticCurveGeom.pointsPullback`),
and points of exact order $`N` pull back to points of exact order $`N`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.pointsPullback)}`EllipticCurveGeom.IsOfExactOrder.pointsPullback`).
Base change of points is functorial, so the $`[\Gamma_1(N)]`-structures form a moduli problem over
$`\operatorname{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOne)}`ModuliProblem.gammaOne`). For
$`N = 1` the only point of exact order one is the zero section, so $`[\Gamma_1(1)]` is the trivial
moduli problem $`[\Gamma(1)]`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneOneIso)}`ModuliProblem.gammaOneOneIso`).

For a unit $`a` of $`\mathbb{Z}/N\mathbb{Z}`, the diamond operator $`\langle a\rangle` sends
$`(E, P)` to $`(E, aP)`. The operators form an action of $`(\mathbb{Z}/N\mathbb{Z})^\times` by
automorphisms. The interface follows
{name (scope := "TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Basic")}`TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelDiamond`
in ModularCurve.MultiplicativeLevel. The group law on points is written multiplicatively, so $`aP`
is $`P^m` for any integer lift $`m` of $`a`.

The problem $`[\Gamma_1(N)]` is relatively representable
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneRelRepData)}`ModuliProblem.gammaOneRelRepData`):
for an object $`(E/S)` and a scheme $`T` over $`S`, the $`[\Gamma_1(N)]`-structures on the base
change $`E_T` are the morphisms from $`T` to the exact-order scheme
{name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.exactOrderScheme)}`EllipticCurveGeom.exactOrderScheme`
of $`E` and $`N` over $`S`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneBaseChangeEquiv)}`ModuliProblem.gammaOneBaseChangeEquiv`),
the closed subscheme of $`E` on which the universal point has exact order $`N`. It lies in $`E[N]`,
so for $`N \ne 0` the problem $`[\Gamma_1(N)]` is finite over $`\operatorname{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaOneRelRepData)}`ModuliProblem.hasProperty_isFinite_gammaOneRelRepData`).
No hypothesis is placed on $`B`.

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOne B N`: the moduli problem
  $`[\Gamma_1(N)]` over $`\operatorname{Ell}/B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneEquiv`: the $`[\Gamma_1(N)]`-structures
  on an object $`(E/S)` of $`\operatorname{Ell}/B` are the $`S`-points of $`E` of exact order $`N`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamondHom`: the endomorphism sending a
  marked point $`P` to $`aP` for a unit $`a` modulo $`N`.
* {forward_lean}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamond B N`: the diamond action on
  $`[\Gamma_1(N)]`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneBaseChangeEquiv`: the
  $`[\Gamma_1(N)]`-structures on the base change $`E_T` are the morphisms from $`T` to the
  exact-order scheme of $`E`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneRelRepData`: $`[\Gamma_1(N)]` is
  relatively representable, by the exact-order scheme.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneEquiv_map`: the pull-back of a
  $`[\Gamma_1(N)]`-structure along an arrow of $`\operatorname{Ell}/B` is the base change of its
  point.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneEquiv_gammaOneDiamondHom_app`: the
  diamond operator $`\langle a\rangle` multiplies the marked point by $`a`. The variant
  {forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq)}`gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq`
  accepts any integer lift of $`a`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamondHom_app_gammaOneDiamondHom_app`:
  applying $`\langle b\rangle` then $`\langle a\rangle` to a marking gives $`\langle ab\rangle`. The
  inverse of $`\langle a\rangle` is $`\langle a^{-1}\rangle`
  ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.inv_gammaOneDiamondHom)}`inv_gammaOneDiamondHom`).
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneOneIso`: $`[\Gamma_1(1)]` is the trivial
  moduli problem.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneBaseChangeEquiv_map`: the correspondence
  with morphisms to the exact-order scheme is natural in $`T`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaOneRelRepData`: for
  $`N \ne 0`, $`[\Gamma_1(N)]` is finite over $`\operatorname{Ell}/B`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §1.4 (points of exact order
  $`N`), §3.2 (the moduli problem $`[\Gamma_1(N)]`), 3.6.0 (its relative representability by a
  finite scheme) and Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

namespace ModuliProblem

variable (B) (N : ℕ)

/-- *The moduli problem $`[\Gamma_1(N)]`* over $`\operatorname{Ell}/B` (Katz–Mazur, §3.2). A
$`[\Gamma_1(N)]`-structure on an object $`(E/S)` of $`\operatorname{Ell}/B` is an $`S`-point of $`E`
of exact order {lean}`N` ({forward}`gammaOneEquiv`), and it pulls back along an arrow of
$`\operatorname{Ell}/B` by base change of points ({forward}`gammaOneEquiv_map`). -/
noncomputable def gammaOne : ModuliProblem B where
  obj X := ULift.{u + 1}
    {P : 𝟙_ (Over X.unop.base) ⟶ Over.mk X.unop.curve.structureMap //
      X.unop.curve.IsOfExactOrder P N}
  map φ := TypeCat.ofHom fun P ↦
    ⟨⟨EllipticCurveGeom.pointsPullback φ.unop.isPullback φ.unop.zero_total P.down.val,
      P.down.property.pointsPullback φ.unop.isPullback φ.unop.zero_total⟩⟩
  map_id X := by
    ext P
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr
      (by simp)).symm
  map_comp φ ψ := by
    ext P
    exact congrArg Over.Hom.left ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr
      (by simp)).symm

variable {B N}

/-- The $`[\Gamma_1(N)]`-structures on an object $`(E/S)` of $`\operatorname{Ell}/B` are the
$`S`-points of $`E` of exact order {lean}`N`. -/
noncomputable def gammaOneEquiv (X : EllObj B) :
    (gammaOne B N).obj (op X) ≃
      {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap // X.curve.IsOfExactOrder P N} :=
  Equiv.ulift

/-- The pull-back of a $`[\Gamma_1(N)]`-structure along an arrow {lean}`φ` of
$`\operatorname{Ell}/B` is the base change of its point along {lean}`φ`. -/
@[simp]
theorem gammaOneEquiv_map {X Y : EllObj B} (φ : X ⟶ Y) (α : (gammaOne B N).obj (op Y)) :
    (gammaOneEquiv X ((gammaOne B N).map φ.op α)).val =
      EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total (gammaOneEquiv Y α).val :=
  (rfl)

/-- Two morphisms into $`[\Gamma_1(N)]` agree if they give the same marked point on every object. -/
@[ext]
theorem gammaOne_hom_ext {P : ModuliProblem B} {f g : P ⟶ gammaOne B N}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (gammaOneEquiv X (f.app (op X) α)).val = (gammaOneEquiv X (g.app (op X) α)).val) :
    f = g := by
  ext ⟨X⟩ α
  exact (gammaOneEquiv X).injective (Subtype.ext (h X α))

section Diamond

/-- The diamond operator $`\langle a\rangle : (E, P) \mapsto (E, aP)` of a unit {lean}`a` of
$`\mathbb{Z}/N\mathbb{Z}`, as an endomorphism of $`[\Gamma_1(N)]`. -/
noncomputable def gammaOneDiamondHom (a : (ZMod N)ˣ) : gammaOne B N ⟶ gammaOne B N where
  app X := TypeCat.ofHom fun α ↦ (gammaOneEquiv X.unop).symm
    ⟨(gammaOneEquiv X.unop α).val ^ (a.val.cast : ℤ),
      (gammaOneEquiv X.unop α).property.zpow (by simp)⟩
  naturality X Y φ := by
    ext α
    apply (gammaOneEquiv Y.unop).injective
    apply Subtype.ext
    have h := gammaOneEquiv_map (N := N) φ.unop
    rw [Quiver.Hom.op_unop] at h
    simp [h]

/-- The diamond operator $`\langle a\rangle` multiplies the marked point by {lean}`a`. -/
@[simp]
theorem gammaOneEquiv_gammaOneDiamondHom_app (a : (ZMod N)ˣ) (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((gammaOneDiamondHom a).app (op X) α)).val =
      (gammaOneEquiv X α).val ^ (a.val.cast : ℤ) := by
  simp [gammaOneDiamondHom]

/-- Any integer lift of {lean}`a` computes the action of $`\langle a\rangle` on the marked point. -/
theorem gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq {a : (ZMod N)ˣ} {m : ℤ}
    (hm : (m : ZMod N) = a.val) (X : EllObj B) (α : (gammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((gammaOneDiamondHom a).app (op X) α)).val =
      (gammaOneEquiv X α).val ^ m := by
  rw [gammaOneEquiv_gammaOneDiamondHom_app, ← hm, ZMod.coe_intCast,
    ← zpow_eq_zpow_emod' m (gammaOneEquiv X α).property.pow_eq_one]

/-- The diamond operators compose by multiplying units:
$`\langle a\rangle \circ \langle b\rangle = \langle ab\rangle`. -/
@[reassoc (attr := simp ←)]
theorem gammaOneDiamondHom_mul (a b : (ZMod N)ˣ) :
    gammaOneDiamondHom (a * b) =
      gammaOneDiamondHom (B := B) b ≫ gammaOneDiamondHom a := by
  refine gammaOne_hom_ext fun X α ↦ ?_
  have h : ((a.val.cast * b.val.cast : ℤ) : ZMod N) = (a * b).val := by
    simp [Units.val_mul]
  rw [gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq h, zpow_mul']
  simp

/-- On each object, applying $`\langle b\rangle` followed by $`\langle a\rangle` acts by
$`\langle ab\rangle`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem gammaOneDiamondHom_app_gammaOneDiamondHom_app (a b : (ZMod N)ˣ) (Y : (EllObj B)ᵒᵖ) :
    (gammaOneDiamondHom b).app Y ≫ (gammaOneDiamondHom a).app Y =
      (gammaOneDiamondHom (a * b)).app Y := by
  rw [← NatTrans.comp_app, ← gammaOneDiamondHom_mul]

/-- The diamond operator of the unit $`1` is the identity. -/
@[simp]
theorem gammaOneDiamondHom_one :
    gammaOneDiamondHom (B := B) (1 : (ZMod N)ˣ) = 𝟙 _ := by
  refine gammaOne_hom_ext fun X α ↦ ?_
  rw [gammaOneEquiv_gammaOneDiamondHom_app_of_intCast_eq (m := 1) (by simp)]
  simp

variable (B N) in
/-- *The diamond operators* $`\langle a\rangle(E, P) = (E, aP)`, for the units $`a` of
$`\mathbb{Z}/N\mathbb{Z}`, as an action of $`(\mathbb{Z}/N\mathbb{Z})^\times` on $`[\Gamma_1(N)]` by
automorphisms. -/
noncomputable def gammaOneDiamond : (ZMod N)ˣ →* Aut (gammaOne B N) where
  toFun a := .of
    { hom := gammaOneDiamondHom a
      inv := gammaOneDiamondHom a⁻¹
      hom_inv_id := by simp
      inv_hom_id := by simp }
  map_one' := Aut.ext (Iso.ext gammaOneDiamondHom_one)
  map_mul' a b := Aut.ext (Iso.ext (gammaOneDiamondHom_mul a b))

/-- The automorphism $`\langle a\rangle` of $`[\Gamma_1(N)]` acts by {lean}`gammaOneDiamondHom a`.
-/
@[simp]
theorem gammaOneDiamond_asIso_hom (a : (ZMod N)ˣ) :
    (gammaOneDiamond B N a).asIso.hom = gammaOneDiamondHom a :=
  (rfl)

/-- The inverse of the diamond operator $`\langle a\rangle` multiplies the marked point by
$`a^{-1}`. -/
@[simp]
theorem gammaOneDiamond_asIso_inv (a : (ZMod N)ˣ) :
    (gammaOneDiamond B N a).asIso.inv = gammaOneDiamondHom a⁻¹ :=
  (rfl)

/-- Each diamond endomorphism of $`[\Gamma_1(N)]` is an isomorphism. -/
instance isIso_gammaOneDiamondHom (a : (ZMod N)ˣ) :
    IsIso (gammaOneDiamondHom (B := B) a) := by
  rw [← gammaOneDiamond_asIso_hom]
  infer_instance

/-- The inverse endomorphism of $`\langle a\rangle` is the diamond of the inverse unit. -/
@[simp]
theorem inv_gammaOneDiamondHom (a : (ZMod N)ˣ) :
    inv (gammaOneDiamondHom (B := B) a) = gammaOneDiamondHom a⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

/-- On each object, the inverse of the action of $`\langle a\rangle` acts by
$`\langle a^{-1}\rangle`. -/
@[simp]
theorem inv_gammaOneDiamondHom_app (a : (ZMod N)ˣ) (Y : (EllObj B)ᵒᵖ) :
    inv ((gammaOneDiamondHom a).app Y) = (gammaOneDiamondHom a⁻¹).app Y := by
  rw [← NatIso.isIso_inv_app, inv_gammaOneDiamondHom]

end Diamond

/-- An $`S`-point of exact order one is the zero section, so an object of $`\operatorname{Ell}/B`
has exactly one $`[\Gamma_1(1)]`-structure. -/
noncomputable instance (X : (EllObj B)ᵒᵖ) : Unique ((gammaOne B 1).obj X) where
  default := (gammaOneEquiv X.unop).symm ⟨1, EllipticCurveGeom.isOfExactOrder_one_iff.mpr rfl⟩
  uniq α := (gammaOneEquiv X.unop).injective <| Subtype.ext <| by
    simpa using EllipticCurveGeom.isOfExactOrder_one_iff.mp (gammaOneEquiv X.unop α).property

variable (B) in
/-- *$`[\Gamma_1(1)]` is the trivial moduli problem* $`[\Gamma(1)]`: the only point of exact order
one of an elliptic curve is its zero section. -/
noncomputable def gammaOneOneIso : gammaOne B 1 ≅ 𝟙_ (ModuliProblem B) :=
  isoTensorUnitOfUnique _

/-! ### Relative representability of $`[\Gamma_1(N)]` -/

section RelRep

/-- *$`[\Gamma_1(N)]`-structures on base changes are points of the exact-order scheme.* For an
object $`X = (E/S)` of $`\operatorname{Ell}/B` and a scheme {lean}`T` over $`S`, the
$`[\Gamma_1(N)]`-structures on the base change $`E_T` of $`E` correspond to the morphisms
$`T \longrightarrow \operatorname{exactOrderScheme}(E, N)` over $`S`: a structure, a {lean}`T`-point
$`P` of $`E_T` of exact order {lean}`N`, corresponds to the morphism whose image in $`E` is $`P`
followed by the projection $`E_T \longrightarrow E`
({forward}`gammaOneBaseChangeEquiv_apply_left_comp`). -/
noncomputable def gammaOneBaseChangeEquiv (X : EllObj B) (T : Over X.base) :
    (gammaOne B N).obj (op (X.baseChangeFunctor.obj T)) ≃ (T ⟶ X.curve.exactOrderScheme N) :=
  (gammaOneEquiv _).trans <|
    EllipticCurveGeom.exactOrderPointsEquivOfIsPullback (E' := X.curve.baseChange T.hom) N
      (X.curve.isPullback_baseChange T.hom) (by simp)

/-- The morphism $`T \longrightarrow \operatorname{exactOrderScheme}(E, N)` of a
$`[\Gamma_1(N)]`-structure on $`E_T`, followed by the inclusion of the exact-order scheme in $`E`,
is the point of the structure followed by the projection $`E_T \longrightarrow E`. -/
@[reassoc (attr := simp)]
theorem gammaOneBaseChangeEquiv_apply_left_comp (X : EllObj B) (T : Over X.base)
    (α : (gammaOne B N).obj (op (X.baseChangeFunctor.obj T))) :
    (gammaOneBaseChangeEquiv X T α).left ≫ (X.curve.exactOrderLocus N).subschemeι =
      (gammaOneEquiv _ α).val.left ≫ (X.curve.baseChangeIso T.hom).hom ≫ pullback.fst _ _ :=
  EllipticCurveGeom.exactOrderPointsEquivOfIsPullback_apply_left_comp _ _ _

/-- *Naturality of {name}`gammaOneBaseChangeEquiv`.* Along a morphism $`k : T' \longrightarrow T` of
schemes over the base of {lean}`X`, the morphism
$`T' \longrightarrow \operatorname{exactOrderScheme}(E, N)` of the pull-back to $`E_{T'}` of a
$`[\Gamma_1(N)]`-structure on $`E_T` is the composite of {lean}`k` with the morphism of the
structure. -/
theorem gammaOneBaseChangeEquiv_map (X : EllObj B) {T' T : Over X.base} (k : T' ⟶ T)
    (α : (gammaOne B N).obj (op (X.baseChangeFunctor.obj T))) :
    gammaOneBaseChangeEquiv X T' ((gammaOne B N).map (X.baseChangeFunctor.map k).op α) =
      k ≫ gammaOneBaseChangeEquiv X T α := by
  -- both sides are compared as points of `E` with values in `T'`
  refine (cancel_mono (X.curve.exactOrderSchemeι N)).mp ?_
  ext1
  simp only [Over.comp_left, Category.assoc, EllipticCurveGeom.exactOrderSchemeι_left,
    gammaOneBaseChangeEquiv_apply_left_comp, gammaOneEquiv_map]
  -- the morphism `E_{T'} ⟶ E_T` lies over `k` and composes with `E_T ⟶ E` to `E_{T'} ⟶ E`
  have hk := congrArg EllObj.Hom.total (X.baseChangeFunctor_map_baseChangeFunctorHom k)
  simp only [EllObj.comp_total, EllObj.baseChangeFunctorHom_total] at hk
  -- the composites are formed by terms, since the base change `E_{T'}` appears both as
  -- `(X.baseChangeFunctor.obj T').curve` and as `X.curve.baseChange T'.hom`
  exact (congrArg (fun m ↦ (EllipticCurveGeom.pointsPullback (X.baseChangeFunctor.map k).isPullback
    (X.baseChangeFunctor.map k).zero_total (gammaOneEquiv _ α).val).left ≫ m) hk.symm).trans
      (EllipticCurveGeom.pointsPullback_left_comp_assoc _ _ _ _)

/-- Naturality of {name}`gammaOneBaseChangeEquiv`, read backwards: the $`[\Gamma_1(N)]`-structure on
$`E_{T'}` of the composite of $`k : T' \longrightarrow T` with a morphism
$`T \longrightarrow \operatorname{exactOrderScheme}(E, N)` is the pull-back of the structure on
$`E_T` of that morphism. -/
theorem gammaOneBaseChangeEquiv_symm_comp (X : EllObj B) {T' T : Over X.base} (k : T' ⟶ T)
    (a : T ⟶ X.curve.exactOrderScheme N) :
    (gammaOneBaseChangeEquiv X T').symm (k ≫ a) =
      (gammaOne B N).map (X.baseChangeFunctor.map k).op ((gammaOneBaseChangeEquiv X T).symm a) := by
  rw [Equiv.symm_apply_eq, gammaOneBaseChangeEquiv_map, Equiv.apply_symm_apply]

variable (B N) in
/-- *The moduli problem $`[\Gamma_1(N)]` is relatively representable* (Katz–Mazur, 3.6.0). For an
object $`X = (E/S)` of $`\operatorname{Ell}/B`, the functor $`T \mapsto [\Gamma_1(N)](E_T/T)` on
schemes over $`S` is represented by the exact-order scheme
{name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.exactOrderScheme)}`EllipticCurveGeom.exactOrderScheme`
of $`E` and $`N`, the closed subscheme of $`E` of points of exact order {lean}`N`, through
{name}`gammaOneBaseChangeEquiv`. No hypothesis is placed on {lean}`B`, and {lean}`N` need not be
invertible on it. -/
noncomputable def gammaOneRelRepData : (gammaOne B N).RelRepData where
  rep X := X.curve.exactOrderScheme N
  representableBy X :=
    { homEquiv := (gammaOneBaseChangeEquiv X _).symm
      homEquiv_comp k a := (gammaOneBaseChangeEquiv_symm_comp X k a).trans
        -- the fibre of `[Γ₁(N)]` over `X` at `T` is `[Γ₁(N)](E_T/T)` after unfolding `fibre`
        rfl }

/-- The scheme representing $`[\Gamma_1(N)]`-structures on base changes of $`X = (E/S)` is the
exact-order scheme of $`E`. -/
@[simp]
theorem gammaOneRelRepData_rep (X : EllObj B) :
    (gammaOneRelRepData B N).rep X = X.curve.exactOrderScheme N :=
  (rfl)

/-- The $`[\Gamma_1(N)]`-structure on $`E_T` of a morphism from {lean}`T` to the representing scheme
is the one given by {name}`gammaOneBaseChangeEquiv`, after identifying the representing scheme with
the exact-order scheme through {name}`gammaOneRelRepData_rep`. -/
@[simp]
theorem gammaOneRelRepData_homEquiv (X : EllObj B) {T : Over X.base}
    (a : T ⟶ (gammaOneRelRepData B N).rep X) :
    ((gammaOneRelRepData B N).representableBy X).homEquiv a =
      (gammaOneBaseChangeEquiv X T).symm (a ≫ eqToHom (gammaOneRelRepData_rep X)) :=
  congrArg (gammaOneBaseChangeEquiv X T).symm (Category.comp_id a).symm

variable (B N) in
/-- *The moduli problem $`[\Gamma_1(N)]` is finite over $`\operatorname{Ell}/B`* (Katz–Mazur, 3.6.0)
for $`N \ne 0`: each representing scheme, the exact-order scheme of an elliptic curve $`E/S`, is a
closed subscheme of $`E[N]` and hence finite over $`S`. -/
theorem hasProperty_isFinite_gammaOneRelRepData [NeZero N] :
    (gammaOneRelRepData B N).HasProperty @IsFinite :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦
    EllipticCurveGeom.isFinite_exactOrderScheme_hom X.curve N

end RelRep

end ModuliProblem

end TauCeti.AlgebraicGeometry
