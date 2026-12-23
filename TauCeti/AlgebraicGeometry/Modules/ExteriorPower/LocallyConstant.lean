/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Products
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.Topology.LocallyConstant.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior powers of $`\mathcal{O}_X`-modules in a locally constant degree

For a locally constant function $`r : X \to \mathbb{N}` on a scheme $`X`, the exterior power
$`\bigwedge^r M` of an $`\mathcal{O}_X`-module $`M` is the $`\mathcal{O}_X`-module which over each
open set $`r^{-1}\{n\}` is the $`n`-th exterior power $`\bigwedge^n M`. The sets $`r^{-1}\{n\}` form
a cover of $`X` by pairwise disjoint open sets, and $`\bigwedge^r M` is the product over $`n` of the
pushforwards of the restrictions of $`\bigwedge^n M` to $`r^{-1}\{n\}`: its sections over an open
$`V` are the families of sections of the $`\bigwedge^n M` over the sets $`V \cap r^{-1}\{n\}`. Over
an open set on which $`r` is constantly $`n`, the other factors have no nonzero sections, so
$`\bigwedge^r M` restricts there to $`\bigwedge^n M`
({forward (full := TauCeti.AlgebraicGeometry.restrictLocallyConstantExteriorPowerIso)}`restrictLocallyConstantExteriorPowerIso`),
and if $`r` is constantly $`n` then $`\bigwedge^r M \cong \bigwedge^n M`
({forward (full := TauCeti.AlgebraicGeometry.locallyConstantExteriorPowerIso)}`locallyConstantExteriorPowerIso`).
Both isomorphisms are the projection onto the $`n`-th factor, read through the unit of the
restriction--pushforward adjunction.

## Main declarations

* {forward_lean}`TauCeti.AlgebraicGeometry.locallyConstantExteriorPower r`: the exterior power
  $`\bigwedge^r` of $`\mathcal{O}_X`-modules in a locally constant degree $`r`;
* {forward_lean}`TauCeti.AlgebraicGeometry.locallyConstantExteriorPowerπ r n`: the projection of
  $`\bigwedge^r` onto its $`n`-th factor;
* {forward}`TauCeti.AlgebraicGeometry.restrictLocallyConstantExteriorPowerIso` and
  {forward}`TauCeti.AlgebraicGeometry.locallyConstantExteriorPowerIso`: over an open set where $`r`
  is constantly $`n`, and if $`r` is constantly $`n`, $`\bigwedge^r` is the $`n`-th exterior power.

## References

* {cite "hartshorne1977"}[R. Hartshorne, _Algebraic Geometry_], Chapter II, Exercise 5.16
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

/-- The {lean}`n`-th factor of {lean}`locallyConstantExteriorPower r`: the {lean}`n`-th exterior
power, restricted to the fiber $`r^{-1}\{n\}` and pushed forward to {lean}`X`. -/
abbrev locallyConstantExteriorPowerFactor (r : LocallyConstant X ℕ) (n : ℕ) :
    X.Modules ⥤ X.Modules :=
  SheafOfModules.exteriorPower X.sheaf n ⋙
    restrictFunctor (Scheme.Opens.ι (r.fiberClopens n).toOpens) ⋙
    pushforward (Scheme.Opens.ι (r.fiberClopens n).toOpens)

/-- The exterior power $`\bigwedge^r M` of an $`\mathcal{O}_X`-module $`M` in a locally constant
degree $`r : X \to \mathbb{N}`: the $`\mathcal{O}_X`-module whose restriction to each open set
$`r^{-1}\{n\}` is the $`n`-th exterior power of $`M` there
({forward}`restrictLocallyConstantExteriorPowerIso`). It is the product over $`n` of the
pushforwards of these restrictions, whose sections over an open $`V` are the families of sections of
$`\bigwedge^n M` over the sets $`V \cap r^{-1}\{n\}`. -/
@[expose] def locallyConstantExteriorPower (r : LocallyConstant X ℕ) : X.Modules ⥤ X.Modules where
  obj M := ∏ᶜ fun n ↦ (locallyConstantExteriorPowerFactor r n).obj M
  map φ := Limits.Pi.map fun n ↦ (locallyConstantExteriorPowerFactor r n).map φ
  map_id M := by simp
  map_comp φ ψ := by simp [Limits.Pi.map_comp_map]

/-- $`\bigwedge^r M` is the product over $`n` of the factors
{forward_lean}`locallyConstantExteriorPowerFactor r n`. -/
@[simp]
lemma locallyConstantExteriorPower_obj (r : LocallyConstant X ℕ) (M : X.Modules) :
    (locallyConstantExteriorPower r).obj M =
      ∏ᶜ fun n ↦ (locallyConstantExteriorPowerFactor r n).obj M :=
  (rfl)

/-- $`\bigwedge^r \varphi` is the product over {lean}`n` of the maps
{lean}`(locallyConstantExteriorPowerFactor r n).map φ`, compared through the projections onto the
{lean}`n`-th factor. -/
@[simp, reassoc]
lemma locallyConstantExteriorPower_map_π (r : LocallyConstant X ℕ) {M N : X.Modules}
    (φ : M ⟶ N) (n : ℕ) :
    (locallyConstantExteriorPower r).map φ ≫
        Pi.π (fun m ↦ (locallyConstantExteriorPowerFactor r m).obj N) n =
      Pi.π (fun m ↦ (locallyConstantExteriorPowerFactor r m).obj M) n ≫
        (locallyConstantExteriorPowerFactor r n).map φ :=
  Limits.Pi.map_π (fun m ↦ (locallyConstantExteriorPowerFactor r m).map φ) n

/-- The projection of $`\bigwedge^r M` onto its {lean}`n`-th factor, the pushforward of the
restriction of $`\bigwedge^n M` to $`r^{-1}\{n\}`. -/
def locallyConstantExteriorPowerπ (r : LocallyConstant X ℕ) (n : ℕ) :
    locallyConstantExteriorPower r ⟶ locallyConstantExteriorPowerFactor r n where
  app M := Pi.π (fun m ↦ (locallyConstantExteriorPowerFactor r m).obj M) n
  naturality _ _ _ := by simp [locallyConstantExteriorPower]

/-- The projection {lean}`locallyConstantExteriorPowerπ r n` is the product projection. -/
@[simp]
lemma locallyConstantExteriorPowerπ_app (r : LocallyConstant X ℕ) (n : ℕ) (M : X.Modules) :
    (locallyConstantExteriorPowerπ r n).app M =
      Pi.π (fun m ↦ (locallyConstantExteriorPowerFactor r m).obj M) n :=
  (rfl)

/-- Over an open {lean}`V` on which {lean}`r` is constantly {lean}`n`, the projection of
$`\bigwedge^r M` onto its {lean}`n`-th factor is an isomorphism on sections. -/
theorem isIso_locallyConstantExteriorPowerπ_app_app (r : LocallyConstant X ℕ) (M : X.Modules)
    {n : ℕ} {V : X.Opens} (hV : ∀ x ∈ V, r x = n) :
    IsIso (((locallyConstantExteriorPowerπ r n).app M).app V) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 <|
    bijective_app_π_of_subsingleton _ n V fun m hm ↦ ?_
  have h : Disjoint V (r.fiberClopens m).toOpens := by
    apply disjoint_iff_inf_le.mpr
    intro x hx
    exact hm ((LocallyConstant.mem_fiberClopens.1 hx.2).symm.trans (hV x hx.1))
  -- The `m`-th factor is by definition the composite `⋀ᵐ ⋙ restrict ⋙ pushforward`. Neither
  -- `rw` nor `simp` can apply `Functor.comp_obj` to it: `SheafOfModules.exteriorPower X.sheaf m`
  -- only type-checks after unfolding the type of `X.sheaf`, beyond instance transparency. So the
  -- composite is unfolded by `change`.
  change Subsingleton Γ((pushforward (Scheme.Opens.ι (r.fiberClopens m).toOpens)).obj _, V)
  exact subsingleton_sections_pushforward_of_disjoint _ h

/-- The unit
$`\bigwedge^n M \longrightarrow (\iota_{r^{-1}\{n\}})_* \left(\bigwedge^n M|_{r^{-1}\{n\}}\right)`
of the restriction--pushforward adjunction, as a natural transformation into the {lean}`n`-th factor
of $`\bigwedge^r`. -/
private def factorι (r : LocallyConstant X ℕ) (n : ℕ) :
    SheafOfModules.exteriorPower X.sheaf n ⟶ locallyConstantExteriorPowerFactor r n where
  app _ := (restrictAdjunction (Scheme.Opens.ι (r.fiberClopens n).toOpens)).unit.app _
  naturality _ _ _ :=
    (restrictAdjunction (Scheme.Opens.ι (r.fiberClopens n).toOpens)).unit.naturality _

private theorem isIso_factorι_app_app (r : LocallyConstant X ℕ) (M : X.Modules) {n : ℕ}
    {V : X.Opens} (hV : ∀ x ∈ V, r x = n) :
    IsIso (Scheme.Modules.Hom.app ((factorι r n).app M) V) :=
  isIso_restrictAdjunction_unit_app_app (Scheme.Opens.ι (r.fiberClopens n).toOpens) _ (by
    rw [Scheme.Opens.opensRange_ι]
    exact fun x hx ↦ LocallyConstant.mem_fiberClopens.2 (hV x hx))

/-- Over an open {lean}`U` on which {lean}`r` is constantly {lean}`n`, the restricted unit
$`\left(\bigwedge^n M\right)|_U \longrightarrow \left((\iota_{r^{-1}\{n\}})_* \left(\bigwedge^n M|_{r^{-1}\{n\}}\right)\right)|_U`
is an isomorphism, naturally in $`M`. -/
private def restrictFactorιIso (r : LocallyConstant X ℕ) {n : ℕ} (U : X.Opens)
    (hU : ∀ x ∈ U, r x = n) :
    SheafOfModules.exteriorPower X.sheaf n ⋙ restrictFunctor U.ι ≅
      locallyConstantExteriorPowerFactor r n ⋙ restrictFunctor U.ι :=
  have : ∀ M, IsIso ((Functor.whiskerRight (factorι r n) (restrictFunctor U.ι)).app M) :=
    fun M ↦ isIso_restrictFunctor_map_of_isIso_app _ U fun _ hV ↦
      isIso_factorι_app_app r M fun x hx ↦ hU x (hV hx)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight (factorι r n) (restrictFunctor U.ι))
  asIso (Functor.whiskerRight (factorι r n) (restrictFunctor U.ι))

/-- The forward map of {name}`restrictFactorιIso` is the restricted unit. -/
private lemma restrictFactorιIso_hom_app (r : LocallyConstant X ℕ) {n : ℕ} (U : X.Opens)
    (hU : ∀ x ∈ U, r x = n) (M : X.Modules) :
    (restrictFactorιIso r U hU).hom.app M =
      (restrictFunctor U.ι).map
        ((restrictAdjunction (Scheme.Opens.ι (r.fiberClopens n).toOpens)).unit.app
          ((SheafOfModules.exteriorPower X.sheaf n).obj M)) :=
  -- By construction, the forward map is the whiskered unit `factorι r n`.
  (rfl)

/-- *Restriction of $`\bigwedge^r M` to an open where {lean}`r` is constant.* Over an open {lean}`U`
on which the locally constant function {lean}`r` takes the value {lean}`n`, the restriction of
$`\bigwedge^r M` is the restriction of the {lean}`n`-th exterior power $`\bigwedge^n M`, naturally
in $`M`. -/
def restrictLocallyConstantExteriorPowerIso (r : LocallyConstant X ℕ) {n : ℕ} (U : X.Opens)
    (hU : ∀ x ∈ U, r x = n) :
    locallyConstantExteriorPower r ⋙ restrictFunctor U.ι ≅
      SheafOfModules.exteriorPower X.sheaf n ⋙ restrictFunctor U.ι :=
  have : ∀ M, IsIso
      ((Functor.whiskerRight (locallyConstantExteriorPowerπ r n) (restrictFunctor U.ι)).app M) :=
    fun M ↦ isIso_restrictFunctor_map_of_isIso_app _ U fun _ hV ↦
      isIso_locallyConstantExteriorPowerπ_app_app r M fun x hx ↦ hU x (hV hx)
  have := NatIso.isIso_of_isIso_app
    (Functor.whiskerRight (locallyConstantExteriorPowerπ r n) (restrictFunctor U.ι))
  asIso (Functor.whiskerRight (locallyConstantExteriorPowerπ r n) (restrictFunctor U.ι)) ≪≫
    (restrictFactorιIso r U hU).symm

/-- By construction, {name}`restrictLocallyConstantExteriorPowerIso` is the restricted projection
followed by the inverse of {name}`restrictFactorιIso`. -/
private lemma restrictLocallyConstantExteriorPowerIso_hom_app (r : LocallyConstant X ℕ) {n : ℕ}
    (U : X.Opens) (hU : ∀ x ∈ U, r x = n) (M : X.Modules) :
    (restrictLocallyConstantExteriorPowerIso r U hU).hom.app M =
      (restrictFunctor U.ι).map ((locallyConstantExteriorPowerπ r n).app M) ≫
        (restrictFactorιIso r U hU).inv.app M :=
  (rfl)

/-- {name}`restrictLocallyConstantExteriorPowerIso` is the restricted projection onto the
{lean}`n`-th factor, read through the restricted unit
$`\bigwedge^n M \longrightarrow (\iota_{r^{-1}\{n\}})_* \left(\bigwedge^n M|_{r^{-1}\{n\}}\right)`.
-/
@[reassoc]
lemma restrictLocallyConstantExteriorPowerIso_hom_app_comp (r : LocallyConstant X ℕ) {n : ℕ}
    (U : X.Opens) (hU : ∀ x ∈ U, r x = n) (M : X.Modules) :
    (restrictLocallyConstantExteriorPowerIso r U hU).hom.app M ≫
        (restrictFunctor U.ι).map
          ((restrictAdjunction (Scheme.Opens.ι (r.fiberClopens n).toOpens)).unit.app
            ((SheafOfModules.exteriorPower X.sheaf n).obj M)) =
      (restrictFunctor U.ι).map ((locallyConstantExteriorPowerπ r n).app M) := by
  -- The isomorphism is the restricted projection followed by the inverse of the restricted
  -- unit `restrictFactorιIso`, whose forward map is the second factor on the left.
  rw [← restrictFactorιIso_hom_app r U hU, restrictLocallyConstantExteriorPowerIso_hom_app]
  -- `rw` cannot cancel `inv ≫ hom` here, since `SheafOfModules.exteriorPower X.sheaf n` is not
  -- type-correct at instance transparency; so it is cancelled by an explicit term.
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((restrictFactorιIso r U hU).inv_hom_id_app M)).trans (Category.comp_id _)

/-- If {lean}`r` is constantly {lean}`n`, the unit
$`\bigwedge^n M \longrightarrow (\iota_{r^{-1}\{n\}})_* \left(\bigwedge^n M|_{r^{-1}\{n\}}\right)`
is an isomorphism, naturally in $`M`. -/
private def factorιIso (r : LocallyConstant X ℕ) {n : ℕ} (hr : ∀ x, r x = n) :
    SheafOfModules.exteriorPower X.sheaf n ≅ locallyConstantExteriorPowerFactor r n :=
  have : ∀ M, IsIso ((factorι r n).app M) := fun M ↦
    Hom.isIso_iff_isIso_app.2 fun _ ↦ isIso_factorι_app_app r M fun x _ ↦ hr x
  have := NatIso.isIso_of_isIso_app (factorι r n)
  asIso (factorι r n)

/-- The forward map of {name}`factorιIso` is the unit. -/
private lemma factorιIso_hom_app (r : LocallyConstant X ℕ) {n : ℕ} (hr : ∀ x, r x = n)
    (M : X.Modules) :
    (factorιIso r hr).hom.app M =
      (restrictAdjunction (Scheme.Opens.ι (r.fiberClopens n).toOpens)).unit.app
        ((SheafOfModules.exteriorPower X.sheaf n).obj M) :=
  -- By construction, the forward map is `factorι r n`.
  (rfl)

/-- *$`\bigwedge^r M` in constant degree.* If the locally constant function {lean}`r` is constantly
{lean}`n`, then $`\bigwedge^r M` is the {lean}`n`-th exterior power $`\bigwedge^n M`, naturally in
$`M`. -/
def locallyConstantExteriorPowerIso (r : LocallyConstant X ℕ) {n : ℕ} (hr : ∀ x, r x = n) :
    locallyConstantExteriorPower r ≅ SheafOfModules.exteriorPower X.sheaf n :=
  have : ∀ M, IsIso ((locallyConstantExteriorPowerπ r n).app M) := fun M ↦
    Hom.isIso_iff_isIso_app.2 fun _ ↦
      isIso_locallyConstantExteriorPowerπ_app_app r M fun x _ ↦ hr x
  have := NatIso.isIso_of_isIso_app (locallyConstantExteriorPowerπ r n)
  asIso (locallyConstantExteriorPowerπ r n) ≪≫ (factorιIso r hr).symm

/-- By construction, {name}`locallyConstantExteriorPowerIso` is the projection followed by the
inverse of {name}`factorιIso`. -/
private lemma locallyConstantExteriorPowerIso_hom_app (r : LocallyConstant X ℕ) {n : ℕ}
    (hr : ∀ x, r x = n) (M : X.Modules) :
    (locallyConstantExteriorPowerIso r hr).hom.app M =
      (locallyConstantExteriorPowerπ r n).app M ≫ (factorιIso r hr).inv.app M :=
  (rfl)

/-- {name}`locallyConstantExteriorPowerIso` is the projection onto the {lean}`n`-th factor, read
through the unit
$`\bigwedge^n M \longrightarrow (\iota_{r^{-1}\{n\}})_* \left(\bigwedge^n M|_{r^{-1}\{n\}}\right)`.
-/
@[reassoc]
lemma locallyConstantExteriorPowerIso_hom_app_comp (r : LocallyConstant X ℕ) {n : ℕ}
    (hr : ∀ x, r x = n) (M : X.Modules) :
    (locallyConstantExteriorPowerIso r hr).hom.app M ≫
        (restrictAdjunction (Scheme.Opens.ι (r.fiberClopens n).toOpens)).unit.app
          ((SheafOfModules.exteriorPower X.sheaf n).obj M) =
      (locallyConstantExteriorPowerπ r n).app M := by
  -- The isomorphism is the projection followed by the inverse of the unit `factorιIso`, whose
  -- forward map is the second factor on the left.
  rw [← factorιIso_hom_app r hr, locallyConstantExteriorPowerIso_hom_app]
  -- As above, `inv ≫ hom` is cancelled by an explicit term rather than by `rw`.
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((factorιIso r hr).inv_hom_id_app M)).trans (Category.comp_id _)

end

end TauCeti.AlgebraicGeometry
