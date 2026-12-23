/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.One
import scripts.DocRoles

set_option doc.verso true

/-!
# The moduli problem $`[\Gamma_0(N)]`

Following Katz and Mazur, a $`[\Gamma_0(N)]`-structure on an elliptic curve $`E` over a scheme $`S`
is a cyclic subgroup of $`E` of order $`N`: a finite locally free subgroup scheme of rank $`N`
which, fppf-locally on $`S`, is the divisor $`[P] + [2P] + \cdots + [NP]` of a point $`P` of exact
order $`N`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsCyclicSubgroup)}`EllipticCurveGeom.IsCyclicSubgroup`).
Like $`[\Gamma_1(N)]`, this is meaningful over every base, including bases on which $`N` is not
invertible.

An arrow $`(E'/S') \longrightarrow (E/S)` of $`\mathrm{Ell}/B` exhibits $`E'` as the base change of
$`E`, and the inverse image of a cyclic subgroup of $`E` along it is a cyclic subgroup of $`E'` of
the same order
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsCyclicSubgroup.comap)}`EllipticCurveGeom.IsCyclicSubgroup.comap`).
Inverse images of ideal sheaves are functorial, so the $`[\Gamma_0(N)]`-structures form a moduli
problem over $`\mathrm{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaZero)}`ModuliProblem.gammaZero`).

A point $`P` of exact order $`N` generates the cyclic subgroup
$`\langle P\rangle = [P] + \cdots + [NP]`, and this construction commutes with base change. It is
therefore a morphism of moduli problems $`[\Gamma_1(N)] \longrightarrow [\Gamma_0(N)]`,
$`(E, P) \mapsto (E, \langle P\rangle)`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneToGammaZero)}`ModuliProblem.gammaOneToGammaZero`).

Multiplying $`P` by a unit modulo $`N` leaves the generated subgroup unchanged, so this morphism
is invariant under the diamond operators on $`[\Gamma_1(N)]`.

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaZero B N`: the moduli problem
  $`[\Gamma_0(N)]` over $`\mathrm{Ell}/B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroEquiv`: the $`[\Gamma_0(N)]`-structures
  on an object $`(E/S)` of $`\mathrm{Ell}/B` are the ideal sheaves on $`E` cutting out cyclic
  subgroups of order $`N`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneToGammaZero`: the morphism
  $`[\Gamma_1(N)] \longrightarrow [\Gamma_0(N)]` sending a point of exact order $`N` to the cyclic
  subgroup it generates.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroEquiv_map`: the pull-back of a
  $`[\Gamma_0(N)]`-structure along an arrow of $`\mathrm{Ell}/B` is the inverse image of its ideal
  sheaf.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroEquiv_gammaOneToGammaZero_app`: the
  image of a $`[\Gamma_1(N)]`-structure $`P` in $`[\Gamma_0(N)]` is the divisor
  $`[P] + \cdots + [NP]`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamondHom_gammaOneToGammaZero`:
  forgetting the generator is invariant under diamonds, also on each object
  ({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamondHom_app_gammaOneToGammaZero_app)}`gammaOneDiamondHom_app_gammaOneToGammaZero_app`).

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §3.4 (the moduli problem
  $`[\Gamma_0(N)]`) and Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

namespace ModuliProblem

variable (B) (N : ℕ)

/-- *The moduli problem $`[\Gamma_0(N)]`* over $`\mathrm{Ell}/B` (Katz–Mazur, §3.4). A
$`[\Gamma_0(N)]`-structure on an object $`(E/S)` of $`\mathrm{Ell}/B` is a cyclic subgroup of $`E`
of order {lean}`N`, recorded by its ideal sheaf ({forward}`gammaZeroEquiv`), and it pulls back along
an arrow of $`\mathrm{Ell}/B` by inverse image ({forward}`gammaZeroEquiv_map`). -/
noncomputable def gammaZero : ModuliProblem B where
  obj X := ULift.{u + 1}
    {I : X.unop.curve.carrier.IdealSheafData // X.unop.curve.IsCyclicSubgroup I N}
  map φ := TypeCat.ofHom fun I ↦
    ⟨⟨I.down.val.comap φ.unop.total, I.down.property.comap φ.unop.isPullback φ.unop.zero_total⟩⟩
  map_id X := by
    ext I : 5
    exact Scheme.IdealSheafData.comap_id _
  map_comp φ ψ := by
    ext I : 5
    exact Scheme.IdealSheafData.comap_comp _ _ _

variable {B N}

/-- The $`[\Gamma_0(N)]`-structures on an object $`(E/S)` of $`\mathrm{Ell}/B` are the ideal sheaves
on $`E` cutting out cyclic subgroups of order {lean}`N`. -/
noncomputable def gammaZeroEquiv (X : EllObj B) :
    (gammaZero B N).obj (op X) ≃
      {I : X.curve.carrier.IdealSheafData // X.curve.IsCyclicSubgroup I N} :=
  Equiv.ulift

/-- The pull-back of a $`[\Gamma_0(N)]`-structure along an arrow {lean}`φ` of $`\mathrm{Ell}/B` is
the inverse image of its ideal sheaf along the morphism of total spaces of {lean}`φ`. -/
@[simp]
theorem gammaZeroEquiv_map {X Y : EllObj B} (φ : X ⟶ Y) (α : (gammaZero B N).obj (op Y)) :
    (gammaZeroEquiv X ((gammaZero B N).map φ.op α)).val = (gammaZeroEquiv Y α).val.comap φ.total :=
  (rfl)

/-- Two morphisms into $`[\Gamma_0(N)]` agree if they give the same ideal sheaf on every object. -/
@[ext]
theorem gammaZero_hom_ext {P : ModuliProblem B} {f g : P ⟶ gammaZero B N}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (gammaZeroEquiv X (f.app (op X) α)).val = (gammaZeroEquiv X (g.app (op X) α)).val) :
    f = g := by
  ext ⟨X⟩ α
  exact (gammaZeroEquiv X).injective (Subtype.ext (h X α))

variable (B N) in
/-- *The cyclic subgroup generated by a point of exact order {lean}`N`*, as a morphism of moduli
problems $`[\Gamma_1(N)] \longrightarrow [\Gamma_0(N)]`: it sends a point $`P` of exact order
{lean}`N` on $`E` to the cyclic subgroup $`\langle P\rangle = [P] + \cdots + [NP]`
({forward}`gammaZeroEquiv_gammaOneToGammaZero_app`). -/
noncomputable def gammaOneToGammaZero : gammaOne B N ⟶ gammaZero B N where
  app X := TypeCat.ofHom fun P ↦ (gammaZeroEquiv X.unop).symm
    ⟨X.unop.curve.multiplesDivisor (gammaOneEquiv X.unop P).val N,
      (gammaOneEquiv X.unop P).property.isCyclicSubgroup_multiplesDivisor⟩
  naturality X Y φ := by
    ext P : 3
    -- Both sides are divisors `[Q] + ⋯ + [NQ]`: on the left `Q` is the pull-back of `P`, on the
    -- right the divisor of `P` is pulled back, and `multiplesDivisor_pointsPullback` equates them.
    have h := gammaOneEquiv_map (N := N) φ.unop P
    rw [Quiver.Hom.op_unop] at h
    exact (gammaZeroEquiv _).injective <| Subtype.ext <|
      (congrArg (fun Q ↦ Y.unop.curve.multiplesDivisor Q N) h).trans
        (EllipticCurveGeom.multiplesDivisor_pointsPullback φ.unop.isPullback φ.unop.zero_total _ N)

/-- The image of a $`[\Gamma_1(N)]`-structure {lean}`P` under {name}`gammaOneToGammaZero` is the
divisor $`[P] + \cdots + [NP]`. -/
@[simp]
theorem gammaZeroEquiv_gammaOneToGammaZero_app (X : EllObj B) (P : (gammaOne B N).obj (op X)) :
    (gammaZeroEquiv X ((gammaOneToGammaZero B N).app (op X) P)).val =
      X.curve.multiplesDivisor (gammaOneEquiv X P).val N :=
  (rfl)

/-- Forgetting the generator is invariant under the diamond operators:
$`P` and $`aP` generate the same cyclic subgroup. -/
@[reassoc (attr := simp)]
theorem gammaOneDiamondHom_gammaOneToGammaZero (a : (ZMod N)ˣ) :
    gammaOneDiamondHom a ≫ gammaOneToGammaZero B N = gammaOneToGammaZero B N := by
  refine gammaZero_hom_ext fun X α ↦ ?_
  simp only [NatTrans.comp_app, comp_apply,
    gammaZeroEquiv_gammaOneToGammaZero_app, gammaOneEquiv_gammaOneDiamondHom_app]
  exact EllipticCurveGeom.multiplesDivisor_zpow (gammaOneEquiv X α).property.pow_eq_one (by simp)

/-- On each object, forgetting the generator after applying $`\langle a\rangle` gives the same
subgroup. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem gammaOneDiamondHom_app_gammaOneToGammaZero_app (a : (ZMod N)ˣ) (Y : (EllObj B)ᵒᵖ) :
    (gammaOneDiamondHom a).app Y ≫ (gammaOneToGammaZero B N).app Y =
      (gammaOneToGammaZero B N).app Y := by
  rw [← NatTrans.comp_app, gammaOneDiamondHom_gammaOneToGammaZero]

end ModuliProblem

end TauCeti.AlgebraicGeometry
