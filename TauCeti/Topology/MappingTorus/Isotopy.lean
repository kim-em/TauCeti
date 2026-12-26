/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingTorus.Interval
public import TauCeti.Topology.MappingTorus.Section
public import TauCeti.Topology.PathSpace.Seamed.Isotopy
import TauCeti.Topology.Instances.AddCircle.UnitInterval
import scripts.DocRoles

set_option doc.verso true

/-!
# Mapping tori along an ambient isotopy

Let $`\Phi` be an ambient isotopy of $`F` ({name}`TauCeti.AmbientIsotopy`), with time-$`t`
homeomorphisms $`\Phi_t` and $`\Phi_0 = id`, and let $`\varphi, \psi : F \simeq_{t} F` with
$`\psi = \Phi_1 \circ \varphi`. Then the mapping tori of $`\varphi` and of $`\psi` are homeomorphic
over the circle, by

$`[x, t] \mapsto [\Phi_t x, t]`,  $`t \in [0, 1]`

({forward}`TauCeti.MappingTorus.isotopyHomeomorph`). On the closed-interval model
$`(F \times [0, 1]) / ((x, 0) \sim (\varphi x, 1))` ({name}`TauCeti.IntervalMappingTorus`) this is
well defined because the glued pair $`(x, 0) \sim (\varphi x, 1)` goes to $`(x, 0)` and
$`(\Phi_1 (\varphi x), 1) = (\psi x, 1)`, which are glued in the mapping torus of $`\psi`. The
inverse moves $`[y, t]` by the inverse isotopy.

The homeomorphism is the identity on the fibre over $`0` and lies over the identity of the circle
({forward}`TauCeti.MappingTorus.proj_isotopyHomeomorph`). It is the map of mapping tori under which
the section of a $`\varphi`-seamed path $`\gamma` goes to the section of the $`\psi`-seamed path
$`t \mapsto \Phi_t(\gamma(t))` ({name}`TauCeti.SeamedPath.isotopyHomeomorph`):
{forward}`TauCeti.SeamedPath.sectionHomeomorph_isotopyHomeomorph_apply`, and on free loops
{forward}`TauCeti.SeamedPath.sectionLoop_isotopyHomeomorph`. So a loop of $`\varphi`-seamed paths
and its transport along the isotopy sweep out tori that correspond under this homeomorphism.

## Main definitions

* {forward}`TauCeti.MappingTorus.isotopyHomeomorph` applied to $`\Phi` and $`h`: the homeomorphism
  $`[x, t] \mapsto [\Phi_t x, t]` from the mapping torus of $`\varphi` to that of $`\psi`, for
  $`h : \forall x,\ \Phi_1(\varphi(x)) = \psi(x)`.

## Main results

* {forward}`TauCeti.MappingTorus.isotopyHomeomorph_mk`,
  {forward}`TauCeti.MappingTorus.isotopyHomeomorph_symm_mk`: the homeomorphism moves $`[x, t]`,
  $`t \in [0, 1]`, by the isotopy at time $`t`, and its inverse by the inverse isotopy.
* {forward}`TauCeti.MappingTorus.proj_isotopyHomeomorph`: it lies over the identity of the circle.
* {forward}`TauCeti.SeamedPath.sectionHomeomorph_isotopyHomeomorph_apply`,
  {forward}`TauCeti.SeamedPath.sectionLoop_isotopyHomeomorph`: it carries the section of a seamed
  path to the section of its transport along the isotopy.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 2.2, for the mapping
  torus.
* M. W. Hirsch, _Differential Topology_, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 8, for isotopies.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti

variable {F : Type*} [TopologicalSpace F] (Φ : AmbientIsotopy F) {φ ψ : F ≃ₜ F}

namespace MappingTorus

/-- The map $`[x, t] \mapsto [\Phi_t x, t]` of closed-interval models of mapping tori, when
$`\Phi_1 \circ \varphi = \psi`. -/
private def intervalIsotopyMap (h : ∀ x, Φ.final (φ x) = ψ x) :
    C(IntervalMappingTorus φ, IntervalMappingTorus ψ) where
  toFun := IntervalMappingTorus.lift φ
    (fun p : F × I ↦ IntervalMappingTorus.mk ψ (Φ.toContinuousMap (p.2, p.1)) p.2) fun x ↦ by
      dsimp only
      rw [Φ.map_zero_left, ← AmbientIsotopy.final_apply, h, IntervalMappingTorus.mk_apply_one]
  continuous_toFun := IntervalMappingTorus.continuous_lift φ _ <|
    (IntervalMappingTorus.continuous_mk ψ).comp
      ((Φ.toContinuousMap.continuous.comp continuous_swap).prodMk continuous_snd)

private theorem intervalIsotopyMap_mk (h : ∀ x, Φ.final (φ x) = ψ x) (x : F) (t : I) :
    intervalIsotopyMap Φ h (IntervalMappingTorus.mk φ x t) =
      IntervalMappingTorus.mk ψ (Φ.toContinuousMap (t, x)) t :=
  IntervalMappingTorus.lift_mk φ _ _ x t

/-- *Mapping tori along an ambient isotopy.* For an ambient isotopy {lean}`Φ` of {lean}`F` and
homeomorphisms $`\varphi, \psi` of {lean}`F` with $`\Phi_1 \circ \varphi = \psi`, moving the point
$`[x, t]`, $`t \in [0, 1]`, of the mapping torus of {lean}`φ` by the isotopy at time $`t`,
$`[x, t] \mapsto [\Phi_t x, t]`, is a homeomorphism onto the mapping torus of {lean}`ψ`. Its inverse
moves $`[y, t]` by the inverse isotopy. -/
def isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x) : MappingTorus φ ≃ₜ MappingTorus ψ :=
  (IntervalMappingTorus.homeomorphMappingTorus φ).symm.trans <|
    (Homeomorph.mk
      { toFun := intervalIsotopyMap Φ h
        invFun := intervalIsotopyMap Φ.symm (Φ.symm_final_of_final h)
        left_inv z := by
          obtain ⟨⟨x, t⟩, rfl⟩ := IntervalMappingTorus.mk_surjective φ z
          simp only [intervalIsotopyMap_mk, AmbientIsotopy.symm_apply_apply_slice]
        right_inv z := by
          obtain ⟨⟨x, t⟩, rfl⟩ := IntervalMappingTorus.mk_surjective ψ z
          simp only [intervalIsotopyMap_mk, AmbientIsotopy.apply_symm_apply_slice] }
      (intervalIsotopyMap Φ h).continuous
      (intervalIsotopyMap Φ.symm (Φ.symm_final_of_final h)).continuous).trans
    (IntervalMappingTorus.homeomorphMappingTorus ψ)

/-- The homeomorphism $`Y_\varphi \simeq_{t} Y_\psi` along the isotopy sends $`[x, t]`, for a time
{lean}`t` in $`[0, 1]`, to $`[\Phi_t x, t]`. -/
@[simp]
theorem isotopyHomeomorph_mk (h : ∀ x, Φ.final (φ x) = ψ x) (x : F) (t : I) :
    isotopyHomeomorph Φ h (mk φ x t) = mk ψ (Φ.toContinuousMap (t, x)) t := by
  simp only [isotopyHomeomorph, Homeomorph.trans_apply,
    IntervalMappingTorus.homeomorphMappingTorus_symm_mk, Homeomorph.homeomorph_mk_coe,
    Equiv.coe_fn_mk, intervalIsotopyMap_mk, IntervalMappingTorus.homeomorphMappingTorus_mk]

/-- The inverse of the homeomorphism $`Y_\varphi \simeq_{t} Y_\psi` along the isotopy sends
$`[y, t]`, for a time {lean}`t` in $`[0, 1]`, to $`[\Phi_t^{-1} y, t]`. -/
@[simp]
theorem isotopyHomeomorph_symm_mk (h : ∀ x, Φ.final (φ x) = ψ x) (y : F) (t : I) :
    (isotopyHomeomorph Φ h).symm (mk ψ y t) = mk φ (Φ.symm.toContinuousMap (t, y)) t := by
  rw [Homeomorph.symm_apply_eq, isotopyHomeomorph_mk, AmbientIsotopy.apply_symm_apply_slice]

/-- *The homeomorphism along the isotopy lies over the circle*: it keeps the circle coordinate. -/
@[simp]
theorem proj_isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x) (z : MappingTorus φ) :
    proj ψ (isotopyHomeomorph Φ h z) = proj φ z := by
  obtain ⟨⟨x, t⟩, rfl⟩ := (IntervalMappingTorus.homeomorphMappingTorus φ).surjective.comp
    (IntervalMappingTorus.mk_surjective φ) z
  simp only [Function.comp_apply, IntervalMappingTorus.homeomorphMappingTorus_mk,
    isotopyHomeomorph_mk, proj_mk]

end MappingTorus

namespace SeamedPath

open MappingTorus

/-- *The section of a seamed path transported along an isotopy.* The section of the {lean}`ψ`-seamed
path $`t \mapsto \Phi_t(\gamma(t))` passes at {lean}`θ` through the image under
$`Y_\varphi \simeq_{t} Y_\psi` of the point of the section of {lean}`γ` at {lean}`θ`. -/
theorem sectionHomeomorph_isotopyHomeomorph_apply (h : ∀ x, Φ.final (φ x) = ψ x)
    (γ : SeamedPath φ) (θ : UnitAddCircle) :
    (sectionHomeomorph ψ (SeamedPath.isotopyHomeomorph Φ h γ)).val θ =
      MappingTorus.isotopyHomeomorph Φ h ((sectionHomeomorph φ γ).val θ) := by
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval (p := 1) θ
  have ht : AddCircle.ofUnitInterval 1 t = (((t : I) : ℝ) : UnitAddCircle) := by
    simp [AddCircle.ofUnitInterval_apply]
  rw [ht, sectionHomeomorph_apply, sectionHomeomorph_apply, isotopyHomeomorph_apply,
    MappingTorus.isotopyHomeomorph_mk]

/-- *The free loop of a seamed path transported along an isotopy* is the image under
$`Y_\varphi \simeq_{t} Y_\psi` of the free loop of the seamed path. -/
theorem sectionLoop_isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath φ) :
    sectionLoop ψ (SeamedPath.isotopyHomeomorph Φ h γ) =
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap.comp (sectionLoop φ γ) := by
  ext z
  simp [sectionLoop_apply, sectionHomeomorph_isotopyHomeomorph_apply]

end SeamedPath

end TauCeti
