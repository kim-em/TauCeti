/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.HomLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ZModProdAut
import TauCeti.Data.ZMod.MonoidHomEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The moduli problem $`[\Gamma(N)]`

Following Katz and Mazur, a $`[\Gamma(N)]`-structure on an elliptic curve $`E` over a scheme $`S` is
a Drinfeld basis of $`E[N]`: a homomorphism $`\varphi` from $`(\mathbb{Z}/N\mathbb{Z})^2` to $`E(S)`
such that the divisor $`\sum_{a \in (\mathbb{Z}/N\mathbb{Z})^2} [\varphi(a)]` on $`E` is the closed
subscheme $`E[N]`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsDrinfeldBasis)}`EllipticCurveGeom.IsDrinfeldBasis`).
This is the notion of full level-$`N` structure over every base, including bases on which $`N` is
not invertible; there the naive $`[\Gamma(N)]`-structures
({name (scope := "TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel")}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaive`)
are not the right notion.

An arrow $`(E'/S') \longrightarrow (E/S)` of $`\mathrm{Ell}/B` exhibits $`E'` as the base change of
$`E`, and Drinfeld bases pull back to Drinfeld bases under base change of points
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsDrinfeldBasis.pointsPullback)}`EllipticCurveGeom.IsDrinfeldBasis.pointsPullback`).
Base change of points is functorial, so the $`[\Gamma(N)]`-structures form a moduli problem over
$`\mathrm{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gamma)}`ModuliProblem.gamma`), an
instance of
{name (full := TauCeti.AlgebraicGeometry.ModuliProblem.homLevel)}`ModuliProblem.homLevel`.
Precomposing a Drinfeld basis with an automorphism of $`(\mathbb{Z}/N\mathbb{Z})^2` gives another
Drinfeld basis
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isDrinfeldBasis_comp_mulEquiv_iff)}`EllipticCurveGeom.isDrinfeldBasis_comp_mulEquiv_iff`),
which defines the right action of $`\mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})` on $`[\Gamma(N)]`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaAction)}`ModuliProblem.gammaAction`),
the adjugate right action: a matrix $`g` precomposes with the automorphism
$`\operatorname{adj}(g)^T` of $`(\mathbb{Z}/N\mathbb{Z})^2`
({name}`Matrix.GeneralLinearGroup.adjugateTranspose`), sending the column frame $`F = (P, Q)^T` to
$`F \cdot g = \operatorname{adj}(g) F = (dP - bQ, -cP + aQ)^T` for
{forward_lean}`g = !![a, b; c, d]`. For $`N = 1` every homomorphism from the trivial group is a
Drinfeld basis, so $`[\Gamma(1)]` is the trivial moduli problem
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaLevelOneIso)}`ModuliProblem.gammaLevelOneIso`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gamma` applied to $`B` and $`N`: the moduli
  problem $`[\Gamma(N)]` over $`\mathrm{Ell}/B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv`: the $`[\Gamma(N)]`-structures on an
  object $`(E/S)` of $`\mathrm{Ell}/B` are the Drinfeld bases of $`E[N]`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaAction` applied to $`B` and $`N`: the right
  action of $`\mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})` on $`[\Gamma(N)]`,
  $`F \cdot g = \operatorname{adj}(g) F` on column frames $`F = (P, Q)^T`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllObj.Hom.isDrinfeldBasis_pointsPullback`: Drinfeld bases
  pull back along arrows of $`\mathrm{Ell}/B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv_map`: the pull-back of a
  $`[\Gamma(N)]`-structure along an arrow of $`\mathrm{Ell}/B` is its composite with base change of
  points.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv_gammaAction_hom_app`: a matrix $`g`
  in $`\mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})` sends a $`[\Gamma(N)]`-structure $`\varphi` to
  $`\varphi \circ \operatorname{adj}(g)^T`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv_gammaAction_hom_app_apply`: the
  structure $`(P, Q)^T \cdot g` sends $`(x, y)` to $`(dx - cy) P + (ay - bx) Q` for
  {forward_lean}`g = !![a, b; c, d]`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv_gammaAction_hom_app_apply_ofAdd_one_zero`
  and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv_gammaAction_hom_app_apply_ofAdd_zero_one`:
  $`(P, Q)^T \cdot g = (dP - bQ, -cP + aQ)^T`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaLevelOneIso`: $`[\Gamma(1)]` is the trivial
  moduli problem.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §3.1 (the moduli problem $`[\Gamma(N)]`), Chapter 4, and
  §7.1 (the action of $`\mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})` on $`[\Gamma(N)]`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

/-- *Drinfeld bases pull back along arrows of $`\mathrm{Ell}/B`*: an arrow
$`f : X \longrightarrow Y` exhibits {lean}`X` as a base change of {lean}`Y`, and a Drinfeld basis
from $`(\mathbb{Z}/N\mathbb{Z})^2` to $`E(S)` of $`E[N]` stays one after composing with base change
of points along {lean}`f`. -/
theorem EllObj.Hom.isDrinfeldBasis_pointsPullback {X Y : EllObj B} {N : ℕ} [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap)}
    (f : X ⟶ Y) (h : Y.curve.IsDrinfeldBasis N φ) :
    X.curve.IsDrinfeldBasis N
      ((EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp φ) :=
  h.pointsPullback f.isPullback f.zero_total

namespace ModuliProblem

variable (B) (N : ℕ) [NeZero N]

/-- *The moduli problem $`[\Gamma(N)]`* over $`\mathrm{Ell}/B` (Katz–Mazur, §3.1). A
$`[\Gamma(N)]`-structure on an object $`(E/S)` of $`\mathrm{Ell}/B` is a Drinfeld basis $`\varphi`
from $`(\mathbb{Z}/N\mathbb{Z})^2` to $`E(S)` of $`E[N]` ({forward}`gammaEquiv`), and it pulls back
along an arrow of $`\mathrm{Ell}/B` by base change of points ({forward}`gammaEquiv_map`). -/
noncomputable def gamma : ModuliProblem B :=
  homLevel B (Multiplicative (ZMod N × ZMod N)) (fun X φ ↦ X.curve.IsDrinfeldBasis N φ)
    EllObj.Hom.isDrinfeldBasis_pointsPullback

variable {B N}

/-- The $`[\Gamma(N)]`-structures on an object $`(E/S)` of $`\mathrm{Ell}/B` are the Drinfeld bases
from $`(\mathbb{Z}/N\mathbb{Z})^2` to $`E(S)` of $`E[N]`. -/
noncomputable def gammaEquiv (X : EllObj B) :
    (gamma B N).obj (op X) ≃
      {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) //
        X.curve.IsDrinfeldBasis N φ} :=
  homLevelEquiv (hp := EllObj.Hom.isDrinfeldBasis_pointsPullback) X

/-- The pull-back of a $`[\Gamma(N)]`-structure along an arrow {lean}`φ` of $`\mathrm{Ell}/B` is its
composite with base change of points along {lean}`φ`. -/
@[simp]
theorem gammaEquiv_map {X Y : EllObj B} (φ : X ⟶ Y) (α : (gamma B N).obj (op Y)) :
    (gammaEquiv X ((gamma B N).map φ.op α)).val =
      (EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total).comp (gammaEquiv Y α).val :=
  homLevelEquiv_map φ α

/-- Two morphisms of moduli problems into $`[\Gamma(N)]` agree once they assign the same
homomorphism $`(\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` to every structure. -/
@[ext]
theorem gamma_hom_ext {P : ModuliProblem B} {f g : P ⟶ gamma B N}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (gammaEquiv X (f.app (op X) α)).val = (gammaEquiv X (g.app (op X) α)).val) :
    f = g :=
  homLevel_hom_ext h

variable (B N) in
/-- *The adjugate right action of $`\mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})` on the moduli problem
$`[\Gamma(N)]`* (Katz–Mazur, §3.1 and §7.1). A $`[\Gamma(N)]`-structure $`\varphi` from
$`(\mathbb{Z}/N\mathbb{Z})^2` to $`E(S)` is read as the column frame $`F = (P, Q)^T` with
$`P = \varphi (1, 0)` and $`Q = \varphi (0, 1)`, and a matrix {forward_lean}`g = !![a, b; c, d]`
sends it to $`\varphi \circ \operatorname{adj}(g)^T`, where $`\operatorname{adj}(g)^T`
({name}`Matrix.GeneralLinearGroup.adjugateTranspose`) acts on $`(\mathbb{Z}/N\mathbb{Z})^2` by
multiplication of column vectors ({name}`TauCeti.zmodProdMulAutEquiv`): the frame
$`F \cdot g = \operatorname{adj}(g) F = (dP - bQ, -cP + aQ)^T`
({forward}`gammaEquiv_gammaAction_hom_app_apply`). Precomposing a Drinfeld basis with an
automorphism of $`(\mathbb{Z}/N\mathbb{Z})^2` gives another Drinfeld basis
({name}`EllipticCurveGeom.isDrinfeldBasis_comp_mulEquiv_iff`). Since
$`\operatorname{adj}(g h)^T = \operatorname{adj}(g)^T \operatorname{adj}(h)^T`,
$`(F \cdot g) \cdot h = F \cdot (g h)`: this is a right action, that is, a homomorphism from
$`\mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})^{\mathrm{op}}` to {lean}`Aut (gamma B N)`. The composition
and identity laws are {name}`map_mul` and {name}`map_one` of this homomorphism: as
{lean}`∀ g h : GL (Fin 2) (ZMod N), MulOpposite.op (g * h) = .op h * .op g` and
{name}`Aut.mul_asIso`, the automorphism of $`g \cdot h` is that of $`g` followed by that of $`h`.
Each automorphism is a natural transformation, and its naturality
({name}`CategoryTheory.NatTrans.naturality_apply`) is the compatibility of the action with pull-back
along arrows of $`\mathrm{Ell}/B`. On the source coordinates, the row $`(Q, -P)`, it is the right
action on row vectors used by Katz and Mazur: $`(Q, -P) g = (aQ - cP, bQ - dP)`. No invertibility
hypothesis on {lean}`N` is needed. -/
noncomputable def gammaAction : (GL (Fin 2) (ZMod N))ᵐᵒᵖ →* Aut (gamma B N) :=
  (homLevelAction (hp := EllObj.Hom.isDrinfeldBasis_pointsPullback) B _
    (fun _ _ σ h ↦ (EllipticCurveGeom.isDrinfeldBasis_comp_mulEquiv_iff σ).mpr h)).comp
      (MonoidHom.op
        ((zmodProdMulAutEquiv N).toMonoidHom.comp Matrix.GeneralLinearGroup.adjugateTranspose))

/-- A matrix {lean}`g` sends a $`[\Gamma(N)]`-structure
$`\varphi : (\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` to $`\varphi \circ \operatorname{adj}(g)^T`. -/
@[simp]
theorem gammaEquiv_gammaAction_hom_app (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) (X : EllObj B)
    (α : (gamma B N).obj (op X)) :
    (gammaEquiv X ((gammaAction B N g).asIso.hom.app (op X) α)).val =
      (gammaEquiv X α).val.comp
        (zmodProdMulAutEquiv N (Matrix.GeneralLinearGroup.adjugateTranspose g.unop)).toMonoidHom :=
  homLevelEquiv_homLevelAction_hom_app _ _ X α

/-- The inverse of the automorphism of $`[\Gamma(N)]` given by a matrix {lean}`g` sends a
$`[\Gamma(N)]`-structure $`\varphi : (\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` to
$`\varphi \circ (\operatorname{adj}(g)^T)^{-1}`.
-/
@[simp]
theorem gammaEquiv_gammaAction_inv_app (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) (X : EllObj B)
    (α : (gamma B N).obj (op X)) :
    (gammaEquiv X ((gammaAction B N g).asIso.inv.app (op X) α)).val =
      (gammaEquiv X α).val.comp
        (zmodProdMulAutEquiv N
          (Matrix.GeneralLinearGroup.adjugateTranspose g.unop)).symm.toMonoidHom :=
  homLevelEquiv_homLevelAction_inv_app _ _ X α

/-- *The adjugate action in coordinates.* Let $`P = \varphi (1, 0)` and $`Q = \varphi (0, 1)` for a
$`[\Gamma(N)]`-structure $`\varphi`. For {forward_lean}`g = !![a, b; c, d]`, the structure
$`\varphi \cdot g` sends $`(x, y)` to $`(dx - cy) P + (ay - bx) Q`. -/
theorem gammaEquiv_gammaAction_hom_app_apply (g : GL (Fin 2) (ZMod N)) (X : EllObj B)
    (α : (gamma B N).obj (op X)) (x y : ZMod N) :
    (gammaEquiv X ((gammaAction B N (.op g)).asIso.hom.app (op X) α)).val (.ofAdd (x, y)) =
      (gammaEquiv X α).val (.ofAdd (1, 0)) ^ (g 1 1 * x - g 1 0 * y).val *
        (gammaEquiv X α).val (.ofAdd (0, 1)) ^ (g 0 0 * y - g 0 1 * x).val := by
  rw [← coe_zmodProdMonoidHomEquiv_apply_fst (gammaEquiv X α).val,
    ← coe_zmodProdMonoidHomEquiv_apply_snd (gammaEquiv X α).val,
    ← zmodProdMonoidHomEquiv_symm_apply, Equiv.symm_apply_apply]
  simp [Matrix.adjugate_fin_two, sub_eq_add_neg, add_comm]

/-- *The adjugate action, first point.* The first point $`\varphi (1, 0)` of the
$`[\Gamma(N)]`-structure $`(P, Q)^T \cdot g` is $`dP - bQ`, for {forward_lean}`g = !![a, b; c, d]`
and $`(P, Q) = (\varphi (1, 0), \varphi (0, 1))`. -/
theorem gammaEquiv_gammaAction_hom_app_apply_ofAdd_one_zero (g : GL (Fin 2) (ZMod N))
    (X : EllObj B) (α : (gamma B N).obj (op X)) :
    (gammaEquiv X ((gammaAction B N (.op g)).asIso.hom.app (op X) α)).val (.ofAdd (1, 0)) =
      (gammaEquiv X α).val (.ofAdd (1, 0)) ^ (g 1 1).val *
        (gammaEquiv X α).val (.ofAdd (0, 1)) ^ (-g 0 1).val := by
  simpa using gammaEquiv_gammaAction_hom_app_apply g X α 1 0

/-- *The adjugate action, second point.* The second point $`\varphi (0, 1)` of the
$`[\Gamma(N)]`-structure $`(P, Q)^T \cdot g` is $`-cP + aQ`, for {forward_lean}`g = !![a, b; c, d]`
and $`(P, Q) = (\varphi (1, 0), \varphi (0, 1))`. -/
theorem gammaEquiv_gammaAction_hom_app_apply_ofAdd_zero_one (g : GL (Fin 2) (ZMod N))
    (X : EllObj B) (α : (gamma B N).obj (op X)) :
    (gammaEquiv X ((gammaAction B N (.op g)).asIso.hom.app (op X) α)).val (.ofAdd (0, 1)) =
      (gammaEquiv X α).val (.ofAdd (1, 0)) ^ (-g 1 0).val *
        (gammaEquiv X α).val (.ofAdd (0, 1)) ^ (g 0 0).val := by
  simpa using gammaEquiv_gammaAction_hom_app_apply g X α 0 1

/-- Every homomorphism from the trivial group $`(\mathbb{Z}/1\mathbb{Z})^2` is a Drinfeld basis of
$`E[1]`, so an object of $`\mathrm{Ell}/B` has exactly one $`[\Gamma(1)]`-structure. -/
noncomputable instance (X : (EllObj B)ᵒᵖ) : Unique ((gamma B 1).obj X) where
  default := (gammaEquiv X.unop).symm ⟨1, EllipticCurveGeom.isDrinfeldBasis_one 1⟩
  uniq α := (gammaEquiv X.unop).injective <| Subtype.ext <| MonoidHom.ext fun a ↦ by
    rw [Subsingleton.elim a 1, map_one, map_one]

variable (B) in
/-- *$`[\Gamma(1)]` is the trivial moduli problem*: every homomorphism from the trivial group is a
Drinfeld basis of $`E[1]`. -/
noncomputable def gammaLevelOneIso : gamma B 1 ≅ 𝟙_ (ModuliProblem B) :=
  isoTensorUnitOfUnique _

end ModuliProblem

end TauCeti.AlgebraicGeometry
