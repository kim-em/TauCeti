/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.LocallyConstant
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of exterior powers in a locally constant degree

Let $`f : X \longrightarrow Y` be a morphism of schemes and $`r : Y \to \mathbb{N}` a locally
constant function. The exterior power $`\bigwedge^r M` of an $`\mathcal{O}_Y`-module is the $`n`-th
exterior power over each open set $`r^{-1}\{n\}`
({name}`TauCeti.AlgebraicGeometry.locallyConstantExteriorPower`). Its pullback is compared with the
exterior power of $`f^* M` in the locally constant degree $`r \circ f`:

$`f^*(\bigwedge^r M) \longrightarrow \bigwedge^{r \circ f}(f^* M)`.

Since $`\bigwedge^{r \circ f}` is the product of the pushforwards of its restrictions to the open
sets $`(r \circ f)^{-1}\{n\} = f^{-1}(r^{-1}\{n\})`, the comparison is determined by its
restrictions to these sets. There it is the $`n`-th exterior power comparison
$`f^*(\bigwedge^n M) \longrightarrow \bigwedge^n(f^* M)`, read through the identifications of
$`\bigwedge^r` and $`\bigwedge^{r \circ f}` with $`\bigwedge^n` over $`r^{-1}\{n\}` and
$`f^{-1}(r^{-1}\{n\})` and through the commutation of pullback with restriction to opens
({forward (full := TauCeti.AlgebraicGeometry.restrictFunctor_map_pullbackLocallyConstantExteriorPowerComparison_app_comp)}`restrictFunctor_map_pullbackLocallyConstantExteriorPowerComparison_app_comp`).
The open sets $`f^{-1}(r^{-1}\{n\})` cover $`X`, so invertibility of the fixed-degree comparisons
gives invertibility of the locally constant comparison for every module sheaf.

## Main declarations

* {forward_lean}`TauCeti.AlgebraicGeometry.pullbackLocallyConstantExteriorPowerComparison f r`: the
  natural comparison $`f^*(\bigwedge^r M) \longrightarrow \bigwedge^{r \circ f}(f^* M)`;
* {forward (full := TauCeti.AlgebraicGeometry.restrictFunctor_map_pullbackLocallyConstantExteriorPowerComparison_app_comp)}`restrictFunctor_map_pullbackLocallyConstantExteriorPowerComparison_app_comp`:
  over $`f^{-1}(r^{-1}\{n\})` it is the $`n`-th exterior power comparison;
* {forward}`TauCeti.AlgebraicGeometry.isIso_pullbackLocallyConstantExteriorPowerComparison`: the
  comparison is a natural isomorphism.

## References

* {cite "hartshorne1977"}[R. Hartshorne, _Algebraic Geometry_], Chapter II, Exercise 5.16
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (r : LocallyConstant Y ℕ)

/-- Over the fiber $`f^{-1}(r^{-1}\{n\})`, the restriction of $`f^*(\bigwedge^r M)` is that of
$`f^*(\bigwedge^n M)`: pullback commutes with restriction, and $`\bigwedge^r` restricts to
$`\bigwedge^n` over $`r^{-1}\{n\}`. -/
private def restrictPullbackIsoFiber (n : ℕ) :
    locallyConstantExteriorPower r ⋙ pullback f ⋙
        restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens) ≅
      SheafOfModules.exteriorPower Y.sheaf n ⋙ pullback f ⋙
        restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens) :=
  Functor.isoWhiskerLeft (locallyConstantExteriorPower r)
      (restrictPullbackIso f _ _ (r.comap_toOpens_fiberClopens f.base.hom n).ge) ≪≫
    Functor.isoWhiskerRight (restrictLocallyConstantExteriorPowerIso r (r.fiberClopens n).toOpens
      fun _ hx ↦ LocallyConstant.mem_fiberClopens.1 hx) _ ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.exteriorPower Y.sheaf n)
      (restrictPullbackIso f _ _ (r.comap_toOpens_fiberClopens f.base.hom n).ge).symm

/-- The restriction of the comparison to the fiber $`f^{-1}(r^{-1}\{n\})`: the identification
{name}`restrictPullbackIsoFiber` followed by the restricted {lean}`n`-th exterior power comparison.
-/
private def comparisonFiber (n : ℕ) :
    locallyConstantExteriorPower r ⋙ pullback f ⋙
        restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens) ⟶
      pullback f ⋙ SheafOfModules.exteriorPower X.sheaf n ⋙
        restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens) where
  app M := (restrictPullbackIsoFiber f r n).hom.app M ≫
    (restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens)).map
      ((pullbackExteriorPowerComparison f n).app M)
  naturality M N φ := by
    let R := restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens)
    -- The composites below are only type-correct up to unfolding `SheafOfModules.exteriorPower`,
    -- which defeats `rw` and `simp`; so the naturality squares are composed as terms.
    have h := (R.map_comp _ _).symm.trans ((congrArg R.map
      ((pullbackExteriorPowerComparison f n).naturality φ)).trans (R.map_comp _ _))
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ R.map ((pullbackExteriorPowerComparison f n).app N))
        ((restrictPullbackIsoFiber f r n).hom.naturality φ)).trans <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)

/-- The restriction of the locally constant comparison to each fiber is an isomorphism. -/
private lemma isIso_comparisonFiber_app (n : ℕ) (M : Y.Modules) :
    IsIso ((comparisonFiber f r n).app M) :=
  IsIso.comp_isIso' inferInstance (Functor.map_isIso
    (restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens)) _)

/-- The {lean}`n`-th component of the comparison, into the {lean}`n`-th factor of
$`\bigwedge^{r \circ f}`: the transpose of {name}`comparisonFiber` under the
restriction--pushforward adjunction. -/
private def comparisonπ (n : ℕ) :
    locallyConstantExteriorPower r ⋙ pullback f ⟶
      pullback f ⋙ locallyConstantExteriorPowerFactor (r.comap f.base.hom) n where
  app M :=
    (restrictAdjunction (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens)).homEquiv
      _ _ ((comparisonFiber f r n).app M)
  naturality M N φ := by
    rw [← Adjunction.homEquiv_naturality_left]
    exact (congrArg _ ((comparisonFiber f r n).naturality φ)).trans
      (Adjunction.homEquiv_naturality_right _ _ _)

/-- *The pullback comparison for exterior powers in a locally constant degree.* For a morphism of
schemes $`f : X \longrightarrow Y` and a locally constant $`r : Y \to \mathbb{N}`, the natural map
$`f^*(\bigwedge^r M) \longrightarrow \bigwedge^{r \circ f}(f^* M)` which over each open set
$`f^{-1}(r^{-1}\{n\})` is the $`n`-th exterior power comparison
$`f^*(\bigwedge^n M) \longrightarrow \bigwedge^n(f^* M)`
({forward}`restrictFunctor_map_pullbackLocallyConstantExteriorPowerComparison_app_comp`). -/
def pullbackLocallyConstantExteriorPowerComparison :
    locallyConstantExteriorPower r ⋙ pullback f ⟶
      pullback f ⋙ locallyConstantExteriorPower (r.comap f.base.hom) where
  app M := Limits.Pi.lift fun n ↦ (comparisonπ f r n).app M
  naturality M N φ := by
    refine Limits.Pi.hom_ext _ _ fun n ↦ ?_
    -- `⋀^{r ∘ f}` of a map is by definition a product of maps; state the goal with that product,
    -- where the composites are type-correct at instance transparency.
    have h : ((locallyConstantExteriorPower r ⋙ Scheme.Modules.pullback f).map φ ≫
          Limits.Pi.lift fun n ↦ (comparisonπ f r n).app N) ≫ Limits.Pi.π _ n =
        ((Limits.Pi.lift fun n ↦ (comparisonπ f r n).app M) ≫
          Limits.Pi.map fun n ↦ (locallyConstantExteriorPowerFactor (r.comap f.base.hom) n).map
            ((Scheme.Modules.pullback f).map φ)) ≫ Limits.Pi.π _ n := by
      simp only [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.map_π,
        Limits.Pi.lift_comp_π_assoc]
      exact (comparisonπ f r n).naturality φ
    exact h

/-- The projection of the comparison onto the {lean}`n`-th factor of $`\bigwedge^{r \circ f}` is the
transpose of its restriction to $`f^{-1}(r^{-1}\{n\})`. -/
private lemma comparison_app_π (n : ℕ) (M : Y.Modules) :
    (pullbackLocallyConstantExteriorPowerComparison f r).app M ≫
        (locallyConstantExteriorPowerπ (r.comap f.base.hom) n).app
          ((Scheme.Modules.pullback f).obj M) =
      (comparisonπ f r n).app M :=
  (congrArg (_ ≫ ·) (locallyConstantExteriorPowerπ_app _ _ _)).trans (Limits.Pi.lift_comp_π _ n)

/-- *The comparison over a fiber.* Over the open set $`f^{-1}(r^{-1}\{n\})`, on which $`r \circ f`
is constantly {lean}`n`, the comparison
$`f^*(\bigwedge^r M) \longrightarrow \bigwedge^{r \circ f}(f^* M)`, followed by the identification
of $`\bigwedge^{r \circ f}` with $`\bigwedge^n` there, is the {lean}`n`-th exterior power comparison
$`f^*(\bigwedge^n M) \longrightarrow \bigwedge^n(f^* M)`, read through the commutation of pullback
with restriction ({name}`Scheme.Modules.restrictPullbackIso`) and the identification of
$`\bigwedge^r` with $`\bigwedge^n` over $`r^{-1}\{n\}`. -/
theorem restrictFunctor_map_pullbackLocallyConstantExteriorPowerComparison_app_comp (n : ℕ)
    (M : Y.Modules) :
    (restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens)).map
        ((pullbackLocallyConstantExteriorPowerComparison f r).app M) ≫
      (restrictLocallyConstantExteriorPowerIso (r.comap f.base.hom)
          ((r.comap f.base.hom).fiberClopens n).toOpens
          fun _ hx ↦ LocallyConstant.mem_fiberClopens.1 hx).hom.app
            ((Scheme.Modules.pullback f).obj M) =
      (restrictPullbackIso f _ _ (r.comap_toOpens_fiberClopens f.base.hom n).ge).hom.app
          ((locallyConstantExteriorPower r).obj M) ≫
        (Scheme.Modules.pullback (f.resLE _ _ (r.comap_toOpens_fiberClopens f.base.hom n).ge)).map
          ((restrictLocallyConstantExteriorPowerIso r (r.fiberClopens n).toOpens
            fun _ hx ↦ LocallyConstant.mem_fiberClopens.1 hx).hom.app M) ≫
        (restrictPullbackIso f _ _ (r.comap_toOpens_fiberClopens f.base.hom n).ge).inv.app
          ((SheafOfModules.exteriorPower Y.sheaf n).obj M) ≫
        (restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens)).map
          ((pullbackExteriorPowerComparison f n).app M) := by
  let adj := restrictAdjunction (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens)
  let R := restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens)
  let e := restrictLocallyConstantExteriorPowerIso (r.comap f.base.hom)
    ((r.comap f.base.hom).fiberClopens n).toOpens fun _ hx ↦ LocallyConstant.mem_fiberClopens.1 hx
  -- The right-hand side is `(comparisonFiber f r n).app M`. Insert the triangle identity
  -- `R η ≫ ε = 𝟙`: the restricted unit turns `e` into the restricted projection onto the `n`-th
  -- factor (`restrictLocallyConstantExteriorPowerIso_hom_app_comp`), and transposing the
  -- projected comparison back along the adjunction gives `comparisonFiber`. As in
  -- `comparisonFiber`, the steps are composed as terms.
  -- `comparisonFiber` is private, so the statement spells out its component; `change` folds it
  -- back.
  change _ = (comparisonFiber f r n).app M
  calc R.map ((pullbackLocallyConstantExteriorPowerComparison f r).app M) ≫
        e.hom.app ((Scheme.Modules.pullback f).obj M)
      = R.map ((pullbackLocallyConstantExteriorPowerComparison f r).app M) ≫
          (e.hom.app ((Scheme.Modules.pullback f).obj M) ≫
            R.map (adj.unit.app ((SheafOfModules.exteriorPower X.sheaf n).obj
              ((Scheme.Modules.pullback f).obj M)))) ≫
          adj.counit.app (R.obj ((SheafOfModules.exteriorPower X.sheaf n).obj
            ((Scheme.Modules.pullback f).obj M))) :=
        (Category.comp_id _).symm.trans <| (congrArg (_ ≫ ·)
          (adj.left_triangle_components _).symm).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm) |>.trans (Category.assoc _ _ _).symm
          |>.trans (Category.assoc _ _ _)
    _ = R.map ((pullbackLocallyConstantExteriorPowerComparison f r).app M ≫
          (locallyConstantExteriorPowerπ (r.comap f.base.hom) n).app
            ((Scheme.Modules.pullback f).obj M)) ≫ adj.counit.app _ :=
        (congrArg (fun x ↦ R.map ((pullbackLocallyConstantExteriorPowerComparison f r).app M) ≫
          x ≫ adj.counit.app _)
          (restrictLocallyConstantExteriorPowerIso_hom_app_comp _ _ _ _)).trans <|
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (R.map_comp _ _).symm)
    _ = (comparisonFiber f r n).app M :=
        (congrArg (fun x ↦ R.map x ≫ adj.counit.app _) (comparison_app_π f r n M)).trans <|
          (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

/-- The comparison $`f^*(\bigwedge^r M) \longrightarrow \bigwedge^{r \circ f}(f^* M)` is an
isomorphism for every module sheaf {lean}`M` and every locally constant degree {lean}`r`. -/
private theorem isIso_pullbackLocallyConstantExteriorPowerComparison_app (M : Y.Modules) :
    IsIso ((pullbackLocallyConstantExteriorPowerComparison f r).app M) := by
  -- Being an isomorphism is checked over the open cover of `X` by the fibers of `r ∘ f`, where
  -- the comparison is the `n`-th exterior power comparison.
  rw [isIso_iff_of_isOpenCover (IsOpenCover.mk (r.comap f.base.hom).iSup_toOpens_fiberClopens)]
  intro n
  rw [← NatIso.isIso_map_iff (restrictFunctorIsoPullback _)]
  let e := restrictLocallyConstantExteriorPowerIso (r.comap f.base.hom)
    ((r.comap f.base.hom).fiberClopens n).toOpens fun _ hx ↦ LocallyConstant.mem_fiberClopens.1 hx
  have : IsIso ((restrictFunctor (Scheme.Opens.ι ((r.comap f.base.hom).fiberClopens n).toOpens)).map
      ((pullbackLocallyConstantExteriorPowerComparison f r).app M) ≫
        e.hom.app ((Scheme.Modules.pullback f).obj M)) :=
    (restrictFunctor_map_pullbackLocallyConstantExteriorPowerComparison_app_comp f r n M) ▸
      isIso_comparisonFiber_app f r n M
  exact IsIso.of_isIso_comp_right _ (e.hom.app ((Scheme.Modules.pullback f).obj M))

/-- The locally constant exterior-power pullback comparison is a natural isomorphism. -/
instance isIso_pullbackLocallyConstantExteriorPowerComparison :
    IsIso (pullbackLocallyConstantExteriorPowerComparison f r) := by
  have (M : Y.Modules) : IsIso ((pullbackLocallyConstantExteriorPowerComparison f r).app M) :=
    isIso_pullbackLocallyConstantExteriorPowerComparison_app f r M
  exact NatIso.isIso_of_isIso_app _

end

end TauCeti.AlgebraicGeometry
