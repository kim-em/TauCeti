/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.Symm
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Reflecting reference cylinders of seamed paths

Let $`\psi` be a homeomorphism of a manifold $`M`. Reversing time, $`t \mapsto 1 - t`, turns
$`\psi`-seamed paths into $`\psi^{-1}`-seamed paths ({name}`TauCeti.SeamedPath.symmHomeomorph`), and
lifts to a homeomorphism of the reference-cylinder covers
({name}`TauCeti.Floer.referenceCylinderCoverSymm`), which intertwines the deck actions of the common
period group by negation ({name}`TauCeti.Floer.referenceCylinderCoverSymm_vadd`). This file reflects
the smooth reference cylinders that measure the action on these covers, and shows that the action
changes sign.

A smooth reference cylinder $`u` from $`\gamma` to $`\gamma_0`
({name}`TauCeti.Floer.IsSmoothReferenceCylinder`), with $`u (s, t + 1) = \psi (u (s, t))`, reflects
to the map $`v(s, t) = u(s, 1 - t)`, which satisfies $`v (s, t + 1) = \psi^{-1} (v (s, t))`: it is a
smooth reference cylinder from the reversed path $`\gamma^-` to the reversed path $`\gamma_0^-`
({forward}`TauCeti.Floer.IsSmoothReferenceCylinder.reflect`). Its path of seamed paths is the
reversal of that of $`u` ({forward}`TauCeti.Floer.IsSmoothReferenceCylinder.seamedPath_reflect`). So
its point of the universal cover is the image of the point of $`u` under reversal of the path
components ({forward}`TauCeti.Floer.IsSmoothReferenceCylinder.toUniversalCover_reflect`), and its
point of the reference-cylinder cover is the image of the point of $`u` under the reversal of
reference cylinders
({forward}`TauCeti.Floer.IsSmoothReferenceCylinder.coe_toReferenceCylinderCover_reflect`).

For the action, let $`\psi = \varphi^{-1}` for a diffeomorphism $`\varphi` preserving a closed
two-form $`\sigma`, so that $`\varphi^{-1}` preserves $`\sigma` as well, and the reflected cylinders
are $`\varphi`-seamed. With the reflected Hamiltonian $`H\lor (t, x) = -H (1 - t) x`, the action of
the reflected cylinder is minus the action of $`u`
({name}`TauCeti.cylinderAction_comp_prodMap_id_one_sub`): the area term changes sign with the
orientation of the square, and so does the Hamiltonian term. On the covers, the reversal of
reference cylinders therefore carries the action on a fibre over $`\gamma` to minus the action on
the fibre over $`\gamma^-`
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction_reflect_referenceCylinderCoverSymm)}`IsSmoothReferenceCylinder.referenceCylinderCoverAction_reflect_referenceCylinderCoverSymm`,
in the namespace TauCeti.Floer):

$`A_{H\lor}(R e) = -A_H(e)`.

This is compatible with the two recapping laws: translating $`e` by a class $`g` of the period group
lowers $`A_H(e)` by the area of $`g` (its first component), while it translates $`R(e)` by $`-g`
({name}`TauCeti.Floer.referenceCylinderCoverSymm_vadd`), which raises $`A_{H\lor}(R e)` by the same
area.

The reversal of reference cylinders asks that the transgressions of the reversed side read, through
the homeomorphism from $`Y_\psi` to $`Y_{\psi^{-1}}` of {name}`TauCeti.MappingTorus.symmHomeomorph`,
as those of $`\gamma_0`. For the area transgressions of $`\varphi` and $`\varphi^{-1}` this holds
({name}`TauCeti.SmoothMappingTorus.areaTransgression_symm_singularHomologyMap_symmHomeomorph`); for
the second transgression $`\mathit{Ic}`, an arbitrary homomorphism here, it is assumed as a
hypothesis.

## Main results

* {forward}`TauCeti.Floer.IsSmoothReferenceCylinder.reflect`: the reflection of a smooth reference
  cylinder is a smooth reference cylinder between the reversed paths, for the inverse seam.
* {forward}`TauCeti.Floer.IsSmoothReferenceCylinder.toUniversalCover_reflect`,
  {forward}`TauCeti.Floer.IsSmoothReferenceCylinder.coe_toReferenceCylinderCover_reflect`: its
  points of the covers are the reversals of the points of the original cylinder.
* {forward}`TauCeti.Floer.IsSmoothReferenceCylinder.coe_referenceCylinderCoverSymm_vsub_reflect`:
  reversal negates the difference of a point of a fibre from the point of the cylinder.
* {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction_reflect_referenceCylinderCoverSymm)}`IsSmoothReferenceCylinder.referenceCylinderCoverAction_reflect_referenceCylinderCoverSymm`,
  in the namespace TauCeti.Floer: reversal of reference cylinders negates the action on the
  reference-cylinder covers.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. 120 (1989),
  575–611.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2, on the action functional and the
  reversal of time.
-/

public section

noncomputable section

open Set Function CategoryTheory AlgebraicTopology TauCeti.UniversalCover
open scoped Manifold ContDiff

namespace TauCeti.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

namespace IsSmoothReferenceCylinder

section Reflect

variable {ψ : M ≃ₜ M} {γ γ₀ : SeamedPath ψ} {u : ℝ × ℝ → M}

/-- *Reflecting a reference cylinder.* If {lean}`u` is a smooth reference cylinder from the
{lean}`ψ`-seamed path {lean}`γ` to {lean}`γ₀`, then $`v(s, t) = u(s, 1 - t)` is a smooth reference
cylinder from the reversed $`\psi^{-1}`-seamed path $`\gamma^-` to the reversed path $`\gamma_0^-`:
reversing time turns the seam relation $`u (s, t + 1) = \psi (u (s, t))` into
$`v (s, t + 1) = \psi^{-1} (v (s, t))`. -/
protected theorem reflect (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    IsSmoothReferenceCylinder I ψ.symm (SeamedPath.symmHomeomorph ψ γ)
      (SeamedPath.symmHomeomorph ψ γ₀) (u ∘ Prod.map id fun t ↦ 1 - t) where
  contMDiff :=
    hu.contMDiff.comp (contDiff_id.prodMap (contDiff_const.sub contDiff_id)).contMDiff
  apply_add_one s t := by
    have h := hu.apply_add_one s (-t)
    rw [neg_add_eq_sub] at h
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [h, Homeomorph.symm_apply_apply, show (1 : ℝ) - (t + 1) = -t by ring]
  apply_zero t := by
    rw [SeamedPath.symmHomeomorph_apply, ← hu.apply_zero, unitInterval.coe_symm_eq]
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
  apply_one t := by
    rw [SeamedPath.symmHomeomorph_apply, ← hu.apply_one, unitInterval.coe_symm_eq]
    simp only [Function.comp_apply, Prod.map_apply, id_eq]

/-- *The path of seamed paths of the reflected cylinder* is the reversal of the path of seamed
paths of {lean}`u`. -/
theorem seamedPath_reflect (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    hu.reflect.seamedPath = hu.seamedPath.map (SeamedPath.symmHomeomorph ψ).continuous := by
  refine Path.ext <| funext fun s ↦ Subtype.ext <| ContinuousMap.ext fun t ↦ ?_
  simp only [seamedPath_apply, Path.map_coe, Function.comp_apply, SeamedPath.symmHomeomorph_apply,
    unitInterval.coe_symm_eq, Prod.map_apply, id_eq]

/-- At time {lean}`s`, the backwards path of the reflected cylinder is the reversal of the backwards
path of {lean}`u`. -/
theorem coe_componentPath_reflect_apply (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (s : unitInterval) :
    (hu.reflect.componentPath s : SeamedPath ψ.symm) =
      seamedPathComponentCongr γ₀ (SeamedPath.symmHomeomorph ψ) (hu.componentPath s) := by
  refine Subtype.ext <| ContinuousMap.ext fun t ↦ ?_
  rw [componentPath_apply, coe_seamedPathComponentCongr_apply, SeamedPath.symmHomeomorph_apply,
    componentPath_apply, unitInterval.coe_symm_eq]
  simp only [Function.comp_apply, Prod.map_apply, id_eq]

/-- *The point of the universal cover of the reflected cylinder* is the image of the point of
{lean}`u` under reversal of the path components ({name}`TauCeti.Floer.seamedPathComponentCongr`). -/
theorem toUniversalCover_reflect (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    hu.reflect.toUniversalCover =
      -- `UniversalCover.map` takes a continuous map, so the base-point equation is read through
      -- the coercion `toContinuousMap`, as in `TauCeti.Floer.referenceCylinderCoverSymm`.
      UniversalCover.map
        (seamedPathComponentCongr γ₀ (SeamedPath.symmHomeomorph ψ)).toContinuousMap
        (seamedPathComponentCongr_toContinuousMap_self γ₀ _) hu.toUniversalCover := by
  rw [toUniversalCover_def, toUniversalCover_def, UniversalCover.map_mk,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  refine UniversalCover.ext (Subtype.ext ?_) (Path.Homotopic.hpath_hext fun s ↦ Subtype.ext ?_)
  · simp only [Homeomorph.coe_toContinuousMap, coe_seamedPathComponentCongr_apply]
  · rw [coe_componentPath_reflect_apply, Path.cast_coe, Path.map_coe, Function.comp_apply,
      Homeomorph.coe_toContinuousMap]

variable (Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℝ)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ)) →+ ℤ)
  {Iω' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ.symm)) →+ ℝ}
  {Ic' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus ψ.symm)) →+ ℤ}
  (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
    (MappingTorus.symmHomeomorph ψ).toContinuousMap A) = Iω A)
  (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
    (MappingTorus.symmHomeomorph ψ).toContinuousMap A) = Ic A)

/-- *The point of the reference-cylinder cover of the reflected cylinder* is the image of the
point of {lean}`u` under the reversal of reference cylinders
({name}`TauCeti.Floer.referenceCylinderCoverSymm`). -/
theorem coe_toReferenceCylinderCover_reflect (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u) :
    (hu.reflect.toReferenceCylinderCover Iω' Ic' :
        ReferenceCylinderCover (SeamedPath.symmHomeomorph ψ γ₀) Iω' Ic') =
      referenceCylinderCoverSymm γ₀ hω hc (hu.toReferenceCylinderCover Iω Ic) := by
  rw [coe_toReferenceCylinderCover, coe_toReferenceCylinderCover, referenceCylinderCoverSymm_mk,
    toUniversalCover_reflect]

/-- The reversal of reference cylinders maps the fibre over {lean}`γ` to the fibre over the reversed
path $`\gamma^-`. -/
theorem referenceCylinderCoverSymm_mem_fiber (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    referenceCylinderCoverSymm γ₀ hω hc e ∈
      referenceCylinderCoverProj (SeamedPath.symmHomeomorph ψ γ₀) Iω' Ic' ⁻¹'
        {⟨SeamedPath.symmHomeomorph ψ γ, hu.reflect.mem_pathComponent⟩} := by
  rw [mem_preimage, referenceCylinderCoverProj_referenceCylinderCoverSymm, mem_singleton_iff,
    e.property]
  exact Subtype.ext (coe_seamedPathComponentCongr_apply γ₀ _ _)

/-- *Reversal negates differences from the reflected cylinder.* Let {lean}`e` be a point of the
reference-cylinder cover over {lean}`γ`. Its reversal $`R(e)` differs from the point of the
reflected cylinder by the negative of the class by which {lean}`e` differs from the point of
{lean}`u`: reversal intertwines the deck actions of the common period group by negation
({name}`TauCeti.Floer.referenceCylinderCoverSymm_vadd`). -/
theorem coe_referenceCylinderCoverSymm_vsub_reflect
    [LocallyPathConnectedSpace (pathComponent γ₀)]
    [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
    [LocallyPathConnectedSpace (pathComponent (SeamedPath.symmHomeomorph ψ γ₀))]
    [SemilocallySimplyConnectedSpace (pathComponent (SeamedPath.symmHomeomorph ψ γ₀))]
    (hu : IsSmoothReferenceCylinder I ψ γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    ((⟨referenceCylinderCoverSymm γ₀ hω hc e,
        referenceCylinderCoverSymm_mem_fiber Iω Ic hω hc hu e⟩ -ᵥ
          hu.reflect.toReferenceCylinderCover Iω' Ic' :
        seamedPeriodGroup (SeamedPath.symmHomeomorph ψ γ₀) Iω' Ic') : ℝ × ℤ) =
      -((e -ᵥ hu.toReferenceCylinderCover Iω Ic : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ) := by
  -- The negative of the difference lies in the period group of the reversed path, which is the
  -- same subgroup of `ℝ × ℤ`.
  have hmem : -((e -ᵥ hu.toReferenceCylinderCover Iω Ic : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ) ∈
      seamedPeriodGroup (SeamedPath.symmHomeomorph ψ γ₀) Iω' Ic' := by
    rw [seamedPeriodGroup_symmHomeomorph γ₀ hω hc]
    exact neg_mem (SetLike.coe_mem _)
  -- Reversal carries `e = g +ᵥ p`, for the point `p` of `u`, to `-g +ᵥ R p`, where `R p` is the
  -- point of the reflected cylinder.
  suffices h : (⟨referenceCylinderCoverSymm γ₀ hω hc e,
      referenceCylinderCoverSymm_mem_fiber Iω Ic hω hc hu e⟩ -ᵥ
        hu.reflect.toReferenceCylinderCover Iω' Ic' :
          seamedPeriodGroup (SeamedPath.symmHomeomorph ψ γ₀) Iω' Ic') = ⟨_, hmem⟩ by
    rw [h]
  rw [← eq_vadd_iff_vsub_eq]
  refine Subtype.ext ?_
  rw [ReferenceCylinderCover.coe_vadd_fiber, coe_toReferenceCylinderCover_reflect Iω Ic hω hc hu,
    ← referenceCylinderCoverSymm_vadd γ₀ hω hc _ _ rfl, ReferenceCylinderCover.vsub_vadd_coe]

end Reflect

/-! ### The action of the reflected cylinder -/

section Action

open SmoothMappingTorus (areaTransgression_symm_singularHomologyMap_symmHomeomorph)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u : ℝ × ℝ → M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)
  {Ic' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.symm.toHomeomorph.symm)) →+ ℤ}
  (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
    (MappingTorus.symmHomeomorph φ.toHomeomorph.symm).toContinuousMap A) = Ic A)
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
  [LocallyPathConnectedSpace (pathComponent (X := SeamedPath φ.symm.toHomeomorph.symm)
    (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀))]
  [SemilocallySimplyConnectedSpace (pathComponent (X := SeamedPath φ.symm.toHomeomorph.symm)
    (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀))]

/-- *Reversal negates the action on the reference-cylinder covers.* Let {lean}`φ` preserve the
closed two-form {lean}`σ`, and let {lean}`u` be a smooth reference cylinder from the
$`\varphi^{-1}`-seamed path {lean}`γ` to {lean}`γ₀`. For a point {lean}`e` of the reference-cylinder
cover over {lean}`γ`, its reversal $`R(e)` lies over the reversed {lean}`φ`-seamed path $`\gamma^-`,
and its action for the reflected Hamiltonian $`H\lor (t, x) = -H (1 - t) x`, measured through the
reflected cylinder, is minus the action of {lean}`e`: $`A_{H\lor}(R e) = -A_H(e)`. -/
theorem referenceCylinderCoverAction_reflect_referenceCylinderCoverSymm
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (Ham : ℝ → M → ℝ)
    (e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}) :
    referenceCylinderCoverAction (φ := φ.symm) (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ)
        hσc Ic' hu.reflect (fun t x ↦ -Ham (1 - t) x)
        ⟨referenceCylinderCoverSymm γ₀
          (areaTransgression_symm_singularHomologyMap_symmHomeomorph hσ hσc) hc e,
          -- Elaborated by `exact` against the expected type: as a plain term, unifying the fibre of
          -- the `φ⁻¹⁻¹`-seamed paths with the one of the `φ`-seamed paths, which agree only up to
          -- unfolding `Diffeomorph.symm`, fails to solve for `e`.
          by
            exact referenceCylinderCoverSymm_mem_fiber _ Ic
              (areaTransgression_symm_singularHomologyMap_symmHomeomorph hσ hσc)
              hc hu e⟩ =
      -hu.referenceCylinderCoverAction hσ hσc Ic Ham e := by
  -- The instances on the path component of the reversed path, read in the space of
  -- `φ⁻¹⁻¹`-seamed paths, where `TauCeti.Floer.referenceCylinderCoverSymm` lives.
  have : LocallyPathConnectedSpace
      (pathComponent (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀)) := ‹_›
  have : SemilocallySimplyConnectedSpace
      (pathComponent (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀)) := ‹_›
  refine (referenceCylinderCoverAction_def (φ := φ.symm) _ hσc Ic' hu.reflect _ _).trans ?_
  -- The difference in the definition is the one of
  -- `coe_referenceCylinderCoverSymm_vsub_reflect`, read in the space of
  -- `φ⁻¹⁻¹`-seamed paths, which is the space of `φ`-seamed paths only up to unfolding
  -- `Diffeomorph.symm`; `erw` matches the two.
  erw [coe_referenceCylinderCoverSymm_vsub_reflect _ Ic
    (areaTransgression_symm_singularHomologyMap_symmHomeomorph hσ hσc) hc hu e]
  -- The reflected cylinder has the opposite action for the reflected Hamiltonian.
  rw [cylinderAction_comp_prodMap_id_one_sub _ _ (hu.contMDiff.mdifferentiable (by simp)),
    referenceCylinderCoverAction_def, Prod.fst_neg]
  ring

end Action

end IsSmoothReferenceCylinder

end TauCeti.Floer
