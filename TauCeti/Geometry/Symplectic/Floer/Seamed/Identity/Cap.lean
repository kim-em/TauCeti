/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Area
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Action
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Identity
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth caps are reference cylinders of the identity

For the identity of a manifold $`M`, the seamed paths are the free loops of $`M`, and the
reference-cylinder cover of the sector of the constant path at $`x` is the cap cover of capped
Hamiltonian Floer theory ({name}`TauCeti.Floer.referenceCylinderCoverCapCoverHomeomorph`). This file
compares the two theories on their geometric representatives: the smooth reference cylinders
({name}`TauCeti.Floer.IsSmoothReferenceCylinder`) on the seamed side, and the smooth based
homotopies and caps ({name}`TauCeti.Floer.IsSmoothBasedHomotopy`,
{name}`TauCeti.Floer.IsSmoothBasedCap`) on the capped side.

A smooth based homotopy $`w` from a loop $`\gamma_1` to a loop $`\gamma_2` at $`x` is a smooth map
$`\mathbb{R} \times \mathbb{R} \to M`, $`1`-periodic in $`t`, from $`\gamma_1` at $`s = 0` to
$`\gamma_2` at $`s = 1`, whose seam $`t = 0` stays at $`x`. Forgetting the seam condition, it is a
smooth reference cylinder of the identity between $`\gamma_1` and $`\gamma_2`, read as seamed paths
({forward}`TauCeti.Floer.IsSmoothBasedHomotopy.isSmoothReferenceCylinder`). In particular a smooth
based cap $`u` of a loop $`\gamma` is a smooth reference cylinder from $`\gamma` to the constant
path at $`x` ({forward}`TauCeti.Floer.IsSmoothBasedCap.isSmoothReferenceCylinder`).

The point of the reference-cylinder cover of $`u`, carried to the cap cover by
{name}`TauCeti.Floer.referenceCylinderCoverCapCoverHomeomorph`, is the point of the cap cover of the
raw cap of $`u`
({forward (full := TauCeti.Floer.IsSmoothBasedCap.referenceCylinderCoverCapCoverHomeomorph_toReferenceCylinderCover)}`IsSmoothBasedCap.referenceCylinderCoverCapCoverHomeomorph_toReferenceCylinderCover`):
both are the class of the path of loops $`s \mapsto u (1 - s, \cdot)` from the constant loop to
$`\gamma`. The actions of the two theories on $`u` are opposite
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.Action")}`TauCeti.Floer.IsSmoothBasedCap.cylinderAction_eq_neg_action_homotopyClass`
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Cap.Action`).

## Main results

* {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.isSmoothReferenceCylinder`: a smooth based homotopy
  is a smooth reference cylinder of the identity.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.isSmoothReferenceCylinder`: a smooth based cap is a
  smooth reference cylinder of the identity to the constant path.
* {forward (full := TauCeti.Floer.IsSmoothBasedCap.referenceCylinderCoverCapCoverHomeomorph_toReferenceCylinderCover)}`IsSmoothBasedCap.referenceCylinderCoverCapCoverHomeomorph_toReferenceCylinderCover`:
  the point of the reference-cylinder cover of a smooth based cap goes to the point of the cap cover
  of its raw cap.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. 120 (1989),
  575–611.
* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the action of capped loops.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {x : M} {γ : Ω M x}
  {u : ℝ × ℝ → M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- *A smooth based homotopy is a reference cylinder of the identity.* A smooth based homotopy
{lean}`w` from a loop {lean}`γ₁` to a loop {lean}`γ₂` at {lean}`x` is a smooth reference cylinder of
the identity of {lean}`M` from {lean}`γ₁` to {lean}`γ₂`, read as seamed paths: the seam relation
$`w(s, t + 1) = w(s, t)` of the identity is its periodicity. -/
theorem IsSmoothBasedHomotopy.isSmoothReferenceCylinder {γ₁ γ₂ : Ω M x} {w : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) :
    IsSmoothReferenceCylinder I (Homeomorph.refl M)
      (SeamedPath.ofPath (φ := ⇑(Homeomorph.refl M)) γ₁)
      (SeamedPath.ofPath (φ := ⇑(Homeomorph.refl M)) γ₂) w where
  contMDiff := hw.contMDiff
  apply_add_one s t := hw.apply_add_one (s, t)
  apply_zero t :=
    (hw.apply_zero t).trans (SeamedPath.ofPath_apply (φ := ⇑(Homeomorph.refl M)) γ₁ t).symm
  apply_one t :=
    (hw.apply_one t).trans (SeamedPath.ofPath_apply (φ := ⇑(Homeomorph.refl M)) γ₂ t).symm

namespace IsSmoothBasedCap

/-- *A smooth based cap is a reference cylinder of the identity.* A smooth based cap {lean}`u` of a
loop {lean}`γ` at {lean}`x` is a smooth reference cylinder of the identity of {lean}`M` from
{lean}`γ`, read as a seamed path, to the constant path at {lean}`x`: the seam relation
$`u(s, t + 1) = u(s, t)` of the identity is its periodicity. -/
theorem isSmoothReferenceCylinder (hu : IsSmoothBasedCap I γ u) :
    IsSmoothReferenceCylinder I (Homeomorph.refl M)
      (SeamedPath.ofPath (φ := ⇑(Homeomorph.refl M)) γ)
      (SeamedPath.const (φ := ⇑(Homeomorph.refl M)) x rfl) u := by
  have h : SeamedPath.ofPath (φ := ⇑(Homeomorph.refl M)) (Path.refl x) =
      SeamedPath.const (φ := ⇑(Homeomorph.refl M)) x rfl :=
    SeamedPath.ext fun t ↦ (SeamedPath.ofPath_apply (φ := ⇑(Homeomorph.refl M)) _ t).trans
      (SeamedPath.const_apply (φ := ⇑(Homeomorph.refl M)) x rfl t).symm
  exact h ▸ IsSmoothBasedHomotopy.isSmoothReferenceCylinder hu

/-! ### The point of the cap cover -/

section Cover

variable [PathConnectedSpace M]

/-- At time {lean}`s`, the path of contractible free loops from the constant loop to {lean}`γ`
traced by the seamed paths of a smooth based cap {lean}`u` is the loop $`u (1 - s, \cdot)`. -/
private theorem coe_constReflPathComponentHomeomorph_componentPath_apply
    (hu : IsSmoothBasedCap I γ u) (s : unitInterval) (z : Circle) :
    (SeamedPath.constReflPathComponentHomeomorph x (hu.isSmoothReferenceCylinder.componentPath s) :
        C(Circle, M)) z = (hu.toPath (unitInterval.symm s)).toCircle z := by
  obtain ⟨t, rfl⟩ := unitToCircle_surjective z
  rw [SeamedPath.coe_constReflPathComponentHomeomorph_apply,
    SeamedPath.reflFreeLoopHomeomorph_unitToCircle, IsSmoothReferenceCylinder.componentPath_apply,
    Path.toCircle_unitToCircle, IsSmoothBasedHomotopy.toPath_apply, unitInterval.coe_symm_eq]

variable (ω c) in
/-- *The point of a smooth based cap in the cap cover.* The homeomorphism between the
reference-cylinder cover of the constant-loop sector of the identity and the cap cover sends the
point of a smooth based cap {lean}`u`, read as a reference cylinder, to the point of the cap cover
of the raw cap of {lean}`u`: both are the class of the path of loops $`s \mapsto u (1 - s, \cdot)`
from the constant loop at {lean}`x` to {lean}`γ`. -/
theorem referenceCylinderCoverCapCoverHomeomorph_toReferenceCylinderCover
    (hu : IsSmoothBasedCap I γ u) :
    referenceCylinderCoverCapCoverHomeomorph x ω c
        (hu.isSmoothReferenceCylinder.toReferenceCylinderCover
          (ω.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)
          (c.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom MappingTorus.reflFiberProj)).hom.toAddMonoidHom)) =
      RawCap.toCapCover ω c hu.homotopyClass := by
  rw [IsSmoothReferenceCylinder.coe_toReferenceCylinderCover,
    referenceCylinderCoverCapCoverHomeomorph_mk, IsSmoothReferenceCylinder.toUniversalCover_def]
  -- `erw`: the constant path at `x` carries the proof `rfl` of `Function.IsFixedPt (refl M) x`,
  -- which is not type-correct at reducible transparency, so `rw` cannot abstract the motive.
  erw [UniversalCover.map_mk]
  rw [IsSmoothBasedHomotopy.homotopyClass_def, RawCap.toCapCover_mk,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  -- Both paths of contractible free loops pass through the loop `u (1 - s, ·)` at time `s`.
  have h (s : unitInterval) : ((hu.isSmoothReferenceCylinder.componentPath.map
      (SeamedPath.constReflPathComponentHomeomorph x).continuous).cast
        (SeamedPath.constReflPathComponentHomeomorph_pathComponentSelf x).symm rfl) s =
      capCoverPath (RawCap.toCircle_mem_contractibleLoops (Path.Homotopic.Quotient.mk hu.toPath))
        hu.toPath s :=
    Subtype.ext <| ContinuousMap.ext fun z ↦ by
      rw [coe_capCoverPath_apply, ← coe_constReflPathComponentHomeomorph_componentPath_apply hu,
        Path.cast_coe, Path.map_coe, Function.comp_apply]
  exact congrArg Quotient.mk'' (UniversalCover.ext (by simpa using h 1)
    (Path.Homotopic.hpath_hext h))

end Cover

end IsSmoothBasedCap

end TauCeti.Floer
