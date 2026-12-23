/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.LocallyConstant
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior powers of finite locally free sheaves in a locally constant degree

For a locally constant function $`r : X \to \mathbb{N}`, the exterior power $`\bigwedge^r` of
$`\mathcal{O}_X`-modules ({forward_lean}`TauCeti.AlgebraicGeometry.locallyConstantExteriorPower r`)
restricts over each open set $`r^{-1}\{n\}` to the $`n`-th exterior power. Since $`\bigwedge^n`
preserves finite local freeness, so does $`\bigwedge^r`, and it restricts to an endofunctor of the
category of finite locally free sheaves on $`X`. The rank of $`\bigwedge^r E` at $`x` is
$`\binom{\operatorname{rank}(E, x)}{r(x)}`.

## Main declarations

* {forward_lean}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.locallyConstantExteriorPower X r`:
  the exterior power $`\bigwedge^r` of finite locally free sheaves;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_locallyConstantExteriorPower_apply`:
  the rank of $`\bigwedge^r E` at $`x` is $`\binom{\operatorname{rank}(E, x)}{r(x)}`.

## References

* {cite "hartshorne1977"}[R. Hartshorne, _Algebraic Geometry_], Chapter II, Exercise 5.16
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

namespace FiniteLocallyFreeSheaf

/-- The pullback of $`\bigwedge^r E` to the open set $`r^{-1}\{n\}` is the pullback of
$`\bigwedge^n E`. -/
private def pullbackFiberIso (r : LocallyConstant X ℕ) (n : ℕ) (M : X.Modules) :
    (Scheme.Modules.pullback (Scheme.Opens.ι (r.fiberClopens n).toOpens)).obj
        ((locallyConstantExteriorPower r).obj M) ≅
      (Scheme.Modules.pullback (Scheme.Opens.ι (r.fiberClopens n).toOpens)).obj
        ((SheafOfModules.exteriorPower X.sheaf n).obj M) :=
  ((restrictFunctorIsoPullback (Scheme.Opens.ι (r.fiberClopens n).toOpens)).app _).symm ≪≫
    (restrictLocallyConstantExteriorPowerIso r (r.fiberClopens n).toOpens
      fun _ hx ↦ LocallyConstant.mem_fiberClopens.1 hx).app M ≪≫
    (restrictFunctorIsoPullback (Scheme.Opens.ι (r.fiberClopens n).toOpens)).app _

/-- The exterior power $`\bigwedge^r E` of a finite locally free sheaf in a locally constant degree
{lean}`r` is finite locally free: over each open set $`r^{-1}\{n\}` it is the finite locally free
sheaf $`\bigwedge^n E`. -/
theorem isFiniteLocallyFree_locallyConstantExteriorPower (r : LocallyConstant X ℕ)
    (E : FiniteLocallyFreeSheaf X) :
    Scheme.Modules.isFiniteLocallyFree X ((locallyConstantExteriorPower r).obj E.obj) := by
  rw [isFiniteLocallyFree_iff_forall_pullback
    (X.openCoverOfIsOpenCover (fun n ↦ (r.fiberClopens n).toOpens)
      (IsOpenCover.mk r.iSup_toOpens_fiberClopens))]
  intro (n : ℕ)
  have h := ((pullback (Scheme.Opens.ι (r.fiberClopens n).toOpens)).obj
    ((exteriorPower X n).obj E)).property
  rw [pullback_obj_obj, exteriorPower_obj_obj] at h
  exact (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso (pullbackFiberIso r n E.obj).symm h

variable (X) in
/-- The exterior power $`E \mapsto \bigwedge^r E` of finite locally free sheaves in a locally
constant degree $`r : X \to \mathbb{N}`: over each open set $`r^{-1}\{n\}` it is the $`n`-th
exterior power. -/
def locallyConstantExteriorPower (r : LocallyConstant X ℕ) :
    FiniteLocallyFreeSheaf X ⥤ FiniteLocallyFreeSheaf X :=
  (Scheme.Modules.isFiniteLocallyFree X).lift
    ((Scheme.Modules.isFiniteLocallyFree X).ι ⋙ AlgebraicGeometry.locallyConstantExteriorPower r)
    (isFiniteLocallyFree_locallyConstantExteriorPower r)

/-- The underlying sheaf of $`\bigwedge^r E` is $`\bigwedge^r` of the underlying
$`\mathcal{O}_X`-module of {lean}`E`.
-/
@[simp]
lemma locallyConstantExteriorPower_obj_obj (r : LocallyConstant X ℕ)
    (E : FiniteLocallyFreeSheaf X) :
    ((locallyConstantExteriorPower X r).obj E).obj =
      (AlgebraicGeometry.locallyConstantExteriorPower r).obj E.obj :=
  (rfl)

/-- The exterior power $`\bigwedge^r` acts on morphisms of finite locally free sheaves through the
underlying morphisms of $`\mathcal{O}_X`-modules. -/
@[simp]
lemma locallyConstantExteriorPower_map_hom (r : LocallyConstant X ℕ)
    {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    ((locallyConstantExteriorPower X r).map φ).hom =
      eqToHom (locallyConstantExteriorPower_obj_obj r E) ≫
        (AlgebraicGeometry.locallyConstantExteriorPower r).map φ.hom ≫
          eqToHom (locallyConstantExteriorPower_obj_obj r F).symm := by
  -- Both `eqToHom`s are identities.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The pullback of $`\bigwedge^r E` to the open set $`r^{-1}\{n\}` is the pullback of
$`\bigwedge^n E`, as finite locally free sheaves. -/
private def pullbackFiberIso' (r : LocallyConstant X ℕ) (n : ℕ) (E : FiniteLocallyFreeSheaf X) :
    ((pullback (Scheme.Opens.ι (r.fiberClopens n).toOpens)).obj
        ((locallyConstantExteriorPower X r).obj E)).obj ≅
      ((pullback (Scheme.Opens.ι (r.fiberClopens n).toOpens)).obj
        ((exteriorPower X n).obj E)).obj :=
  eqToIso (by rw [pullback_obj_obj, locallyConstantExteriorPower_obj_obj]) ≪≫
    pullbackFiberIso r n E.obj ≪≫ eqToIso (by rw [pullback_obj_obj, exteriorPower_obj_obj])

/-- The rank of $`\bigwedge^r E` at {lean}`x` is {lean}`(E.rank x).choose (r x)`. -/
@[simp]
theorem rank_locallyConstantExteriorPower_apply (r : LocallyConstant X ℕ)
    (E : FiniteLocallyFreeSheaf X) (x : X) :
    ((locallyConstantExteriorPower X r).obj E).rank x = (E.rank x).choose (r x) := by
  -- Compute the rank after pulling back to the open set `r⁻¹{r x}` containing `x`.
  let y : Scheme.Opens.toScheme (r.fiberClopens (r x)).toOpens :=
    ⟨x, LocallyConstant.mem_fiberClopens.2 rfl⟩
  calc ((locallyConstantExteriorPower X r).obj E).rank x
      = ((pullback (Scheme.Opens.ι (r.fiberClopens (r x)).toOpens)).obj
          ((locallyConstantExteriorPower X r).obj E)).rank y :=
        by rw [rank_pullback_apply, Scheme.Opens.ι_apply]
    _ = ((pullback (Scheme.Opens.ι (r.fiberClopens (r x)).toOpens)).obj
          ((exteriorPower X (r x)).obj E)).rank y := by
        rw [rank_eq_of_iso (pullbackFiberIso' r (r x) E)]
    _ = (E.rank x).choose (r x) :=
        by rw [rank_pullback_apply, Scheme.Opens.ι_apply, rank_exteriorPower_apply]

end FiniteLocallyFreeSheaf

end

end TauCeti.AlgebraicGeometry
