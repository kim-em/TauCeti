/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Naive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Full
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.One
public import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison of Drinfeld and naive $`[\Gamma_1(N)]`- and $`[\Gamma(N)]`-structures

This file compares the integral Drinfeld moduli problems $`[\Gamma_1(N)]`
({name (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOne)}`ModuliProblem.gammaOne`) and
$`[\Gamma(N)]` ({name (full := TauCeti.AlgebraicGeometry.ModuliProblem.gamma)}`ModuliProblem.gamma`)
over $`\operatorname{Ell}/B` with their naive counterparts
({name (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaive)}`ModuliProblem.gammaOneNaive`,
{name (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaive)}`ModuliProblem.gammaNaive`),
following Katz–Mazur §3.7:

1. *For $`[\Gamma_1(N)]`*: over a base scheme $`B` on which $`N` is invertible, a point $`P` of
   exact order $`N` on an elliptic curve $`E/S` over $`B` gives the naive $`[\Gamma_1(N)]`-structure
   $`a \mapsto aP`, injective on every fibre
   ({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective)}`EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective`).
   This defines an isomorphism $`[\Gamma_1(N)] \longrightarrow [\Gamma_1(N)]_{\mathrm{naive}}`
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneToGammaOneNaive)}`ModuliProblem.gammaOneToGammaOneNaive`).
   Consequently $`[\Gamma_1(N)]` inherits rigidity
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gammaOne)}`ModuliProblem.isRigid_gammaOne`)
   and is represented by the fine curve $`Y_1(N)`
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneRepresentableBy)}`ModuliProblem.gammaOneRepresentableBy`)
   for $`N \ge 4`. It also inherits étaleness: the exact-order scheme of an elliptic curve $`E/S` is
   étale over $`S` when $`N` is invertible on $`S`
   ({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_exactOrderScheme_hom)}`EllipticCurveGeom.etale_exactOrderScheme_hom`),
   so $`[\Gamma_1(N)]` is étale over $`\operatorname{Ell}/B`
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaOneRelRepData)}`ModuliProblem.hasProperty_etale_gammaOneRelRepData`),
   and finite étale together with
   {name (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaOneRelRepData)}`ModuliProblem.hasProperty_isFinite_gammaOneRelRepData`.
2. *For $`[\Gamma(N)]`*: over an arbitrary base $`B`, every naive $`[\Gamma(N)]`-structure is a
   Drinfeld basis
   ({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.isDrinfeldBasis)}`EllipticCurveGeom.IsFiberwiseInjective.isDrinfeldBasis`),
   giving a $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})`-equivariant monomorphism
   $`[\Gamma(N)]_{\mathrm{naive}} \longrightarrow [\Gamma(N)]`
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveToGamma)}`ModuliProblem.gammaNaiveToGamma`).
   Over a base $`B` on which $`N` is invertible, every Drinfeld basis is conversely a naive
   $`[\Gamma(N)]`-structure
   ({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsDrinfeldBasis.isFiberwiseInjective)}`EllipticCurveGeom.IsDrinfeldBasis.isFiberwiseInjective`),
   giving the inverse morphism $`[\Gamma(N)] \longrightarrow [\Gamma(N)]_{\mathrm{naive}}`
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaToGammaNaive)}`ModuliProblem.gammaToGammaNaive`)
   and the isomorphism $`[\Gamma(N)] \cong [\Gamma(N)]_{\mathrm{naive}}`
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaIsoGammaNaive)}`ModuliProblem.gammaIsoGammaNaive`).
   Over such a base, $`[\Gamma(N)]` therefore inherits from $`[\Gamma(N)]_{\mathrm{naive}}` freeness
   of the $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})`-action over nonempty bases
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.eq_one_of_gammaAction_hom_app_eq_self)}`ModuliProblem.eq_one_of_gammaAction_hom_app_eq_self`),
   rigidity for $`N \ge 3`
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gamma)}`ModuliProblem.isRigid_gamma`),
   and étaleness over $`\operatorname{Ell}/B`
   ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaRelRepData)}`ModuliProblem.hasProperty_etale_gammaRelRepData`),
   making $`[\Gamma(N)]` finite étale over $`\operatorname{Ell}/B` together with
   {name (full := TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaRelRepData)}`ModuliProblem.hasProperty_isFinite_gammaRelRepData`.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneToGammaOneNaive` applied to $`B`, $`N`
  and hN: the morphism from Drinfeld to naive $`[\Gamma_1(N)]`-structures over a base $`B` on which
  $`N` is invertible.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveToGamma` applied to $`B` and $`N`: the
  morphism from naive to Drinfeld $`[\Gamma(N)]`-structures over an arbitrary base $`B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaToGammaNaive` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaIsoGammaNaive`, applied to $`B`, $`N` and
  hN: the inverse morphism and isomorphism $`[\Gamma(N)] \cong [\Gamma(N)]_{\mathrm{naive}}` over
  a base $`B` on which $`N` is invertible.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_gammaOneToGammaOneNaive_app_apply`:
  the naive structure of a point $`P` of exact order $`N` sends $`a` to $`aP`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.isIso_gammaOneToGammaOneNaive`: the comparison
  is an isomorphism.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneRepresentableBy`: $`Y_1(N)` represents
  the Drinfeld problem for $`N \ge 4` invertible on the base.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gammaOne`: where $`N` is invertible on
  $`B`, Drinfeld $`[\Gamma_1(N)]`-structures are rigid for $`N \ge 4`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_exactOrderScheme_hom`: where $`N` is
  invertible on $`S`, the exact-order scheme of an elliptic curve over $`S` is étale over $`S`
  (Katz–Mazur 3.7.1).
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaOneRelRepData`: where
  $`N` is invertible on $`B`, $`[\Gamma_1(N)]` is étale over $`\operatorname{Ell}/B` (Katz–Mazur
  3.7.1).
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction_hom_comp_gammaNaiveToGamma` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaAction_hom_comp_gammaToGammaNaive`: the
  comparison morphisms between $`[\Gamma(N)]` and $`[\Gamma(N)]_{\mathrm{naive}}` are
  $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})`-equivariant.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.eq_one_of_gammaAction_hom_app_eq_self`: where
  $`N` is invertible on $`B`, $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` acts freely on
  $`[\Gamma(N)]` over a nonempty base.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gamma`: where $`N` is invertible on
  $`B`, $`[\Gamma(N)]` is rigid for $`N \ge 3` (Katz–Mazur 2.7.2).
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaRelRepData`: where $`N`
  is invertible on $`B`, $`[\Gamma(N)]` is étale over $`\operatorname{Ell}/B` (Katz–Mazur 3.7.1).

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.7.2 (rigidity for $`N \ge 3`),
  §3.1 ($`[\Gamma(N)]`-structures), §3.2 ($`[\Gamma_1(N)]`-structures), and §3.7 / 3.7.1 (comparison
  with naive level structures where $`N` is invertible).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}} {N : ℕ} [NeZero N]

/-! ### $`[\Gamma_1(N)]` where $`N` is invertible -/

variable (B N) in
/-- *Drinfeld $`[\Gamma_1(N)]`-structures are naive where {lean}`N` is invertible.* Over a base
{lean}`B` on which {lean}`N` is invertible, the point $`P` of exact order {lean}`N` of a
$`[\Gamma_1(N)]`-structure gives the naive $`[\Gamma_1(N)]`-structure $`a \mapsto aP`, injective on
every fibre by {name}`EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective`. This is natural in the
object of $`\operatorname{Ell}/B`. -/
noncomputable def gammaOneToGammaOneNaive (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaOne B N ⟶ gammaOneNaive B N where
  app X := TypeCat.ofHom fun α ↦ (naiveLevelEquiv X.unop).symm
    ⟨(zmodMonoidHomEquiv N _).symm
        ⟨(gammaOneEquiv X.unop α).val, (gammaOneEquiv X.unop α).property.pow_eq_one⟩,
      EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective
        (by rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]
            exact (gammaOneEquiv X.unop α).property)
        fun s ↦ X.unop.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)⟩
  naturality X Y φ := by
    ext α
    apply (naiveLevelEquiv _).injective
    apply Subtype.ext
    apply (zmodMonoidHomEquiv N _).injective
    apply Subtype.ext
    simp only [op_unop, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, Equiv.apply_symm_apply, coe_zmodMonoidHomEquiv_apply]
    rw [← Quiver.Hom.op_unop φ, gammaOneEquiv_map, naiveLevelEquiv_map, Equiv.apply_symm_apply,
      MonoidHom.comp_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]

variable {hN : ∀ b : B, (N : B.residueField b) ≠ 0}

/-- The naive $`[\Gamma_1(N)]`-structure of a point $`P` of exact order {lean}`N` sends {lean}`a` to
$`aP`. -/
@[simp]
theorem naiveLevelEquiv_gammaOneToGammaOneNaive_app_apply (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) (a : ZMod N) :
    (naiveLevelEquiv X ((gammaOneToGammaOneNaive B N hN).app (op X) α)).val (.ofAdd a) =
      (gammaOneEquiv X α).val ^ a.val := by
  simp [gammaOneToGammaOneNaive]

/-- The naive level structure associated to a Drinfeld point sends $`1` to that point,
including when $`N = 1`. -/
theorem naiveLevelEquiv_gammaOneToGammaOneNaive_app_one (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaOneToGammaOneNaive B N hN).app (op X) α)).val (.ofAdd 1) =
      (gammaOneEquiv X α).val := by
  simp only [gammaOneToGammaOneNaive, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
    Equiv.apply_symm_apply]
  rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]

/-- Where {lean}`N` is invertible, the comparison from Drinfeld to naive $`[\Gamma_1(N)]` is an
isomorphism of moduli problems. -/
instance isIso_gammaOneToGammaOneNaive : IsIso (gammaOneToGammaOneNaive B N hN) := by
  have (X : (EllObj B)ᵒᵖ) : IsIso ((gammaOneToGammaOneNaive B N hN).app X) := by
    apply (isIso_iff_bijective _).mpr
    refine ⟨?_, fun α ↦ ?_⟩
    · intro α β hαβ
      apply (gammaOneEquiv X.unop).injective
      apply Subtype.ext
      have := congrArg (fun γ ↦ (naiveLevelEquiv X.unop γ).val (.ofAdd 1)) hαβ
      rw [naiveLevelEquiv_gammaOneToGammaOneNaive_app_one,
        naiveLevelEquiv_gammaOneToGammaOneNaive_app_one] at this
      exact this
    let φ := (naiveLevelEquiv X.unop α).val
    have hφ := (naiveLevelEquiv X.unop α).property
    have hP := EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp hφ
    let β := (gammaOneEquiv X.unop).symm
      ⟨φ (.ofAdd 1), hP.isOfExactOrder fun s ↦
        X.unop.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)⟩
    refine ⟨β, ?_⟩
    apply (naiveLevelEquiv X.unop).injective
    apply Subtype.ext
    apply (zmodMonoidHomEquiv N _).injective
    apply Subtype.ext
    rw [coe_zmodMonoidHomEquiv_apply, coe_zmodMonoidHomEquiv_apply,
      naiveLevelEquiv_gammaOneToGammaOneNaive_app_one]
    dsimp only [β]
    rw [Equiv.apply_symm_apply]
  exact NatIso.isIso_of_isIso_app _

/-- The inverse comparison retains the point given by the image of $`1` under the naive level
structure. -/
@[simp]
theorem gammaOneEquiv_inv_gammaOneToGammaOneNaive_app (X : EllObj B)
    (α : (gammaOneNaive B N).obj (op X)) :
    (gammaOneEquiv X (inv ((gammaOneToGammaOneNaive B N hN).app (op X)) α)).val =
      (naiveLevelEquiv X α).val (.ofAdd 1) := by
  have h : (gammaOneToGammaOneNaive B N hN).app (op X)
      ((inv (gammaOneToGammaOneNaive B N hN)).app (op X) α) = α := by
    exact congrArg (fun k : gammaOneNaive B N ⟶ gammaOneNaive B N ↦ k.app (op X) α)
      (IsIso.inv_hom_id (gammaOneToGammaOneNaive B N hN))
  have hp := congrArg (fun β ↦ (naiveLevelEquiv X β).val (Multiplicative.ofAdd 1)) h
  simpa only [NatIso.isIso_inv_app,
    naiveLevelEquiv_gammaOneToGammaOneNaive_app_one] using hp

/-- For $`N \ge 4` invertible on {lean}`B`, the existing fine curve $`Y_1(N)` also represents the
integral Drinfeld $`[\Gamma_1(N)]` problem restricted to {lean}`B`. -/
noncomputable def gammaOneRepresentableBy (h4 : 4 ≤ N) :
    (gammaOne B N).RepresentableBy (EllObj.yOne B N) :=
  (gammaOneNaiveRepresentableBy h4).ofIso
    (asIso (gammaOneToGammaOneNaive B N hN)).symm

/-- The Drinfeld point classified by an arrow to $`Y_1(N)` is the pullback of the universal
Tate point $`(0, 0)`. -/
@[simp]
theorem gammaOneEquiv_gammaOneRepresentableBy_homEquiv (h4 : 4 ≤ N) {X : EllObj B}
    (k : X ⟶ EllObj.yOne B N) :
    (gammaOneEquiv X ((gammaOneRepresentableBy (hN := hN) h4).homEquiv k)).val =
      EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B N).isPullback
        (k ≫ EllObj.yOneι B N).zero_total (EllObj.universalTatePoint B) := by
  -- `RepresentableBy.ofIso` composes the representing equivalence with the component
  -- of the isomorphism; the pinned Mathlib has no evaluation lemma for this construction.
  dsimp only [gammaOneRepresentableBy, Functor.RepresentableBy.ofIso, Equiv.trans_apply]
  simp only [Iso.toEquiv_fun, Iso.app_hom, Iso.symm_hom, asIso_inv, NatIso.isIso_inv_app,
    gammaOneEquiv_inv_gammaOneToGammaOneNaive_app]
  exact naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv h4 k

variable (B N) in
/-- *$`[\Gamma_1(N)]` is rigid for $`N \ge 4` where {lean}`N` is invertible.* Over a base {lean}`B`
on which {lean}`N` is invertible, $`[\Gamma_1(N)]` maps to the rigid naive problem
$`[\Gamma_1(N)]_{\mathrm{naive}}` ({name}`ModuliProblem.isRigid_gammaOneNaive`). -/
theorem isRigid_gammaOne (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (hN4 : 4 ≤ N) :
    (gammaOne B N).IsRigid :=
  (isRigid_gammaOneNaive B N hN4).of_hom (gammaOneToGammaOneNaive B N hN)

/-! ### $`[\Gamma(N)]` and $`[\Gamma(N)]_{\mathrm{naive}}` -/

variable (B N) in
/-- *Naive $`[\Gamma(N)]`-structures are Drinfeld bases over every base.* The morphism of moduli
problems $`[\Gamma(N)]_{\mathrm{naive}} \longrightarrow [\Gamma(N)]` over $`\operatorname{Ell}/B`
sending a homomorphism $`(\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` of monoids injective on every fibre to
the Drinfeld basis it defines ({name}`EllipticCurveGeom.IsFiberwiseInjective.isDrinfeldBasis`). No
invertibility hypothesis on {lean}`N` is needed. -/
noncomputable def gammaNaiveToGamma : gammaNaive B N ⟶ gamma B N where
  app X := TypeCat.ofHom fun α ↦ (gammaEquiv X.unop).symm
    ⟨(naiveLevelEquiv X.unop α).val, (naiveLevelEquiv X.unop α).property.isDrinfeldBasis⟩
  naturality X Y φ := by
    ext α
    apply (gammaEquiv _).injective
    apply Subtype.ext
    simp only [op_unop, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, Equiv.apply_symm_apply]
    rw [← Quiver.Hom.op_unop φ, gammaEquiv_map, naiveLevelEquiv_map, Equiv.apply_symm_apply]

/-- {name}`gammaNaiveToGamma` preserves the underlying homomorphism
$`(\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` of monoids. -/
@[simp]
theorem gammaEquiv_gammaNaiveToGamma_app (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaEquiv X ((gammaNaiveToGamma B N).app (op X) α)).val = (naiveLevelEquiv X α).val := by
  simp [gammaNaiveToGamma]

/-- *Naive $`[\Gamma(N)]`-structures form a subproblem of Drinfeld $`[\Gamma(N)]`-structures* over
every base. -/
instance mono_gammaNaiveToGamma : Mono (gammaNaiveToGamma B N) := by
  have (X : (EllObj B)ᵒᵖ) : Mono ((gammaNaiveToGamma B N).app X) := by
    refine (mono_iff_injective _).mpr fun α β hαβ ↦ ?_
    apply (naiveLevelEquiv X.unop).injective
    apply Subtype.ext
    simpa [gammaNaiveToGamma] using congrArg (fun γ ↦ (gammaEquiv X.unop γ).val) hαβ
  exact NatTrans.mono_of_mono_app _

variable (B N) in
/-- *The comparison $`[\Gamma(N)]_{\mathrm{naive}} \longrightarrow [\Gamma(N)]` is
$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})`-equivariant.* -/
@[reassoc (attr := simp)]
theorem gammaNaiveAction_hom_comp_gammaNaiveToGamma (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) :
    (gammaNaiveAction B N g).asIso.hom ≫ gammaNaiveToGamma B N =
      gammaNaiveToGamma B N ≫ (gammaAction B N g).asIso.hom := by
  ext X α a
  simp

variable (B N) in
/-- *Drinfeld $`[\Gamma(N)]`-structures are naive where {lean}`N` is invertible* (Katz–Mazur, §3.7).
Over a base {lean}`B` on which {lean}`N` is invertible, every Drinfeld basis
$`(\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` of monoids is injective on every fibre
({name}`EllipticCurveGeom.IsDrinfeldBasis.isFiberwiseInjective`), defining a morphism of moduli
problems $`[\Gamma(N)] \longrightarrow [\Gamma(N)]_{\mathrm{naive}}` inverse to
{name}`gammaNaiveToGamma`. -/
noncomputable def gammaToGammaNaive (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gamma B N ⟶ gammaNaive B N where
  app X := TypeCat.ofHom fun α ↦ (naiveLevelEquiv X.unop).symm
    ⟨(gammaEquiv X.unop α).val, (gammaEquiv X.unop α).property.isFiberwiseInjective fun _ ↦
      X.unop.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)⟩
  naturality X Y φ := by
    ext α
    apply (naiveLevelEquiv _).injective
    apply Subtype.ext
    simp only [op_unop, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, Equiv.apply_symm_apply]
    rw [← Quiver.Hom.op_unop φ, naiveLevelEquiv_map, gammaEquiv_map, Equiv.apply_symm_apply]

/-- {name}`gammaToGammaNaive` preserves the underlying homomorphism
$`(\mathbb{Z}/N\mathbb{Z})^2 \to E(S)` of monoids. -/
@[simp]
theorem naiveLevelEquiv_gammaToGammaNaive_app (X : EllObj B) (α : (gamma B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaToGammaNaive B N hN).app (op X) α)).val = (gammaEquiv X α).val := by
  simp [gammaToGammaNaive]

/-- {name}`gammaToGammaNaive` and {name}`gammaNaiveToGamma` compose to the identity on
$`[\Gamma(N)]`. -/
@[reassoc (attr := simp)]
theorem gammaToGammaNaive_comp_gammaNaiveToGamma :
    gammaToGammaNaive B N hN ≫ gammaNaiveToGamma B N = 𝟙 (gamma B N) := by
  ext X α a
  simp

/-- {name}`gammaNaiveToGamma` and {name}`gammaToGammaNaive` compose to the identity on
$`[\Gamma(N)]_{\mathrm{naive}}`. -/
@[reassoc (attr := simp)]
theorem gammaNaiveToGamma_comp_gammaToGammaNaive :
    gammaNaiveToGamma B N ≫ gammaToGammaNaive B N hN = 𝟙 (gammaNaive B N) := by
  ext X α a
  simp

variable (B N) in
/-- *Drinfeld and naive $`[\Gamma(N)]`-structures coincide where {lean}`N` is invertible*
(Katz–Mazur, §3.7): over a base {lean}`B` on which {lean}`N` is invertible,
{name}`gammaToGammaNaive` and {name}`gammaNaiveToGamma` are mutually inverse isomorphisms between
$`[\Gamma(N)]` and $`[\Gamma(N)]_{\mathrm{naive}}`. -/
noncomputable def gammaIsoGammaNaive (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gamma B N ≅ gammaNaive B N where
  hom := gammaToGammaNaive B N hN
  inv := gammaNaiveToGamma B N
  hom_inv_id := gammaToGammaNaive_comp_gammaNaiveToGamma
  inv_hom_id := gammaNaiveToGamma_comp_gammaToGammaNaive

@[simp]
theorem gammaIsoGammaNaive_hom :
    (gammaIsoGammaNaive B N hN).hom = gammaToGammaNaive B N hN :=
  (rfl)

@[simp]
theorem gammaIsoGammaNaive_inv :
    (gammaIsoGammaNaive B N hN).inv = gammaNaiveToGamma B N :=
  (rfl)

/-- Where {lean}`N` is invertible on {lean}`B`, {name}`gammaToGammaNaive` is an isomorphism. -/
instance isIso_gammaToGammaNaive : IsIso (gammaToGammaNaive B N hN) :=
  (gammaIsoGammaNaive B N hN).isIso_hom

/-- Where {lean}`N` is invertible on {lean}`B`, {name}`gammaNaiveToGamma` is an isomorphism. -/
theorem isIso_gammaNaiveToGamma (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    IsIso (gammaNaiveToGamma B N) :=
  (gammaIsoGammaNaive B N hN).isIso_inv

/-- *The comparison $`[\Gamma(N)] \longrightarrow [\Gamma(N)]_{\mathrm{naive}}` is
$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})`-equivariant.* -/
@[reassoc (attr := simp)]
theorem gammaAction_hom_comp_gammaToGammaNaive (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) :
    (gammaAction B N g).asIso.hom ≫ gammaToGammaNaive B N hN =
      gammaToGammaNaive B N hN ≫ (gammaNaiveAction B N g).asIso.hom := by
  ext X α a
  simp

/-- *Where {lean}`N` is invertible, $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` acts freely on
$`[\Gamma(N)]` over a nonempty base.*
-/
theorem eq_one_of_gammaAction_hom_app_eq_self {X : EllObj B} [Nonempty X.base]
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) {g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ}
    {α : (gamma B N).obj (op X)} (h : (gammaAction B N g).asIso.hom.app (op X) α = α) :
    g = 1 := by
  apply eq_one_of_gammaNaiveAction_hom_app_eq_self (α := (gammaToGammaNaive B N hN).app (op X) α)
  have h' := congrArg ((gammaToGammaNaive B N hN).app (op X)) h
  have hcomp := congrArg (fun f : gamma B N ⟶ gammaNaive B N ↦ f.app (op X) α)
    (gammaAction_hom_comp_gammaToGammaNaive (hN := hN) g)
  exact hcomp.symm.trans h'

variable (B N) in
/-- *$`[\Gamma(N)]` is rigid for $`N \ge 3` where {lean}`N` is invertible* (Katz–Mazur, 2.7.2). Over
a base {lean}`B` on which {lean}`N` is invertible, $`[\Gamma(N)]` is isomorphic to the rigid naive
problem $`[\Gamma(N)]_{\mathrm{naive}}` ({name}`ModuliProblem.isRigid_gammaNaive`). -/
theorem isRigid_gamma (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (hN3 : 3 ≤ N) :
    (gamma B N).IsRigid :=
  (isRigid_gammaNaive B N hN3).of_hom (gammaToGammaNaive B N hN)

variable (B N) in
/-- *The moduli problem $`[\Gamma(N)]` is étale over $`\operatorname{Ell}/B` when {lean}`N` is
invertible on {lean}`B`* (Katz–Mazur, 3.7.1): where {lean}`N` is invertible on {lean}`B`,
$`[\Gamma(N)]` is isomorphic to $`[\Gamma(N)]_{\mathrm{naive}}`, whose representing schemes are
étale over their bases. Together with {name}`ModuliProblem.hasProperty_isFinite_gammaRelRepData`,
this makes $`[\Gamma(N)]` finite étale over $`\operatorname{Ell}/B`. -/
theorem hasProperty_etale_gammaRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaRelRepData B N).HasProperty @Etale := by
  exact ((gammaRelRepData B N).hasProperty_iff_of_iso gammaNaiveRelRepData
    (gammaIsoGammaNaive B N hN) @Etale).mpr hasProperty_etale_gammaNaiveRelRepData

end ModuliProblem

/-! ### Étaleness of $`[\Gamma_1(N)]` where $`N` is invertible -/

namespace EllipticCurveGeom

/-- *The exact-order scheme is étale where {lean}`N` is invertible* (Katz–Mazur, 3.7.1). If
{lean}`N` is invertible in every residue field of {lean}`S`, the scheme {lean}`E.exactOrderScheme N`
of points of exact order {lean}`N` of an elliptic curve $`E/S` is étale over {lean}`S`: there it
represents the same functor as the open naive locus of the étale {lean}`N`-torsion $`E[N]`. Since
$`[\Gamma_1(N)]` is represented over each object of $`\operatorname{Ell}/B` by its exact-order
scheme ({name}`ModuliProblem.gammaOneRelRepData_rep`), this is the étaleness of $`[\Gamma_1(N)]`
over every object $`E/S` on whose base {lean}`N` is invertible, whatever $`B` is. -/
theorem etale_exactOrderScheme_hom {S : Scheme.{u}} (E : EllipticCurveGeom S) (N : ℕ)
    (hN : ∀ s : S, (N : S.residueField s) ≠ 0) : Etale (E.exactOrderScheme N).hom := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
  · -- over the empty scheme the exact-order scheme is empty, and so open in its base
    have : IsEmpty (E.exactOrderScheme N).left := Function.isEmpty (E.exactOrderScheme N).hom
    infer_instance
  · have : NeZero N := ⟨fun h ↦ hN s (by simp [h])⟩
    -- over `Ell/S`, the exact-order scheme of `E` is the representing scheme of `[Γ₁(N)]` at
    -- the object `(E/S)`, and `[Γ₁(N)]` is isomorphic to the étale naive problem
    have h := (ModuliProblem.RelRepData.hasProperty_iff _).mp
      (((ModuliProblem.gammaOneRelRepData S N).hasProperty_iff_of_iso
        ModuliProblem.gammaOneNaiveRelRepData
        (asIso (ModuliProblem.gammaOneToGammaOneNaive S N hN)) @Etale).mpr
        (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hN)) ⟨S, 𝟙 S, E⟩
    rwa [ModuliProblem.gammaOneRelRepData_rep] at h

end EllipticCurveGeom

namespace ModuliProblem

variable {B : Scheme.{u}}

variable (B) in
/-- *The moduli problem $`[\Gamma_1(N)]` is étale over $`\operatorname{Ell}/B` when {lean}`N` is
invertible on {lean}`B`* (Katz–Mazur, 3.7.1): every representing scheme, the exact-order scheme of
an elliptic curve $`E/S` over {lean}`B`, is étale over $`S`
({name}`EllipticCurveGeom.etale_exactOrderScheme_hom`). Together with
{name}`ModuliProblem.hasProperty_isFinite_gammaOneRelRepData`, this makes $`[\Gamma_1(N)]` finite
étale over $`\operatorname{Ell}/B` for $`N \ne 0`. -/
theorem hasProperty_etale_gammaOneRelRepData (N : ℕ) (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaOneRelRepData B N).HasProperty @Etale :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦ by
    rw [gammaOneRelRepData_rep]
    exact X.curve.etale_exactOrderScheme_hom N fun _ ↦
      X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)

end ModuliProblem

end TauCeti.AlgebraicGeometry
