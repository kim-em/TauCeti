/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The variation field of a family of maps

For a family of maps $`\Phi t : M \to N`, $`t \in \mathbb{R}`, the variation field
$`X = \partial_t \Phi(t_0, \cdot)` ({forward}`TauCeti.familyVariationField`) at $`t_0` is the vector
field along $`\Phi t_0` whose value at $`y` is the velocity at $`t_0` of the curve
$`t \mapsto \Phi t y`. It is the family analogue of the variation field
{name}`TauCeti.Manifold.variationField` of a two-parameter family of curves, and is the
infinitesimal deformation in the first variation of volume of an immersion
({module -checked}`TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Basic`).

## Main definitions

* {forward}`TauCeti.familyVariationField`: the variation field $`X = \partial_t \Phi(t_0, \cdot)` of
  a family of maps.

## Main results

* {forward}`TauCeti.familyVariationField_eq_zero`: the variation field vanishes where the family is
  locally constant in $`t`.
* {forward}`TauCeti.familyVariationField_eq_mfderiv`: the variation field is the differential of the
  uncurried family in the direction of the parameter.
* {forward}`TauCeti.contMDiffAt_familyVariationField`,
  {forward}`TauCeti.mdifferentiableAt_sectionCoord_familyVariationField`: the variation field of a
  family which is $`C^2` at $`(t_0, x)` is a $`C^1` section along $`\Phi t_0` near $`x`, with a
  differentiable coordinate reading.
* {forward}`TauCeti.eventually_mfderiv_family_apply_curveVelocity`: near $`t_0`, $`d\Phi_t` sends
  the velocity of a curve $`c` to the velocity of $`s \mapsto \Phi t (c(s))`.
* {forward}`TauCeti.contMDiffAt_surface_family`: through a curve $`c`, a $`C^2` family gives the
  $`C^2` parametrized surface $`(t, s) \mapsto \Phi t (c(s))`.
-/

public section

open Bundle Manifold Filter Function
open TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {Φ : ℝ → M → N} {t₀ : ℝ} {x : M}

variable (J Φ t₀) in
/-- The *variation field* $`X = \partial_t \Phi(t_0, \cdot)` of a family of maps $`\Phi t : M \to N`
at {lean}`t₀`: at {lean}`y`, the velocity at {lean}`t₀` of the curve $`t \mapsto \Phi t y`. It is a
vector field along {lean}`Φ t₀`. -/
def familyVariationField (y : M) : TangentSpace J (Φ t₀ y) :=
  curveVelocity J (fun t ↦ Φ t y) t₀

omit [TopologicalSpace M] in
/-- The defining formula for the variation field. -/
theorem familyVariationField_apply (y : M) :
    familyVariationField J Φ t₀ y = curveVelocity J (fun t ↦ Φ t y) t₀ :=
  (rfl)

omit [TopologicalSpace M] in
/-- The variation field as a function of the point: the unapplied form of
{name}`familyVariationField_apply`. -/
theorem familyVariationField_def :
    familyVariationField J Φ t₀ = fun y ↦ curveVelocity J (fun t ↦ Φ t y) t₀ :=
  (rfl)

omit [TopologicalSpace M] in
/-- At a point which the maps of the family near {lean}`t₀` all send to the same image, the
variation field vanishes. -/
@[simp]
theorem familyVariationField_eq_zero {y : M} (h : ∀ᶠ t in 𝓝 t₀, Φ t y = Φ t₀ y) :
    familyVariationField J Φ t₀ y = 0 := by
  rw [familyVariationField_apply, curveVelocity_apply,
    Filter.EventuallyEq.mfderiv_eq (f := fun _ ↦ Φ t₀ y) h, mfderiv_const]
  exact zero_apply _

/-- The variation field is the differential of the uncurried family in the direction of the
parameter. -/
theorem familyVariationField_eq_mfderiv {y : M}
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod I) J (uncurry Φ) (t₀, y)) :
    familyVariationField J Φ t₀ y = mfderiv (𝓘(ℝ).prod I) J (uncurry Φ) (t₀, y) (1, 0) :=
  hΦ.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero (g := id) (hasDerivAt_id t₀)

/-- The parametrized surface $`(t, s) \mapsto \Phi t (c(s))` of a family $`C^2` at {lean}`(t₀, c 0)`
and a curve $`C^2` at $`0` is $`C^2` at $`(t_0, 0)`. -/
theorem contMDiffAt_surface_family {c : ℝ → M}
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, c 0))
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) I 2 c 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J 2 (fun z : ℝ × ℝ ↦ Φ z.1 (c z.2)) (t₀, 0) :=
  hΦ.comp (t₀, (0 : ℝ)) ((contDiffAt_fst.contMDiffAt (n := 2)).prodMk
    (hc.comp (t₀, (0 : ℝ)) contDiffAt_snd.contMDiffAt))

/-- For a family which is jointly $`C^n`, $`n \ne 0`, at {lean}`(t₀, c s)` and a curve {lean}`c`
differentiable at {lean}`s`, for every $`t` near {lean}`t₀` the differential $`d\Phi_t` sends the
velocity of {lean}`c` at {lean}`s` to the velocity of $`s \mapsto \Phi t (c(s))`. -/
theorem eventually_mfderiv_family_apply_curveVelocity [IsManifold I 1 M] [IsManifold J 1 N]
    {n : ℕ∞ω} {c : ℝ → M} {s : ℝ} (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J n (uncurry Φ) (t₀, c s))
    (hn : n ≠ 0) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c s) :
    ∀ᶠ t in 𝓝 t₀, mfderiv I J (Φ t) (c s) (curveVelocity I c s) =
      curveVelocity J (fun u ↦ Φ t (c u)) s :=
  (eventually_mdifferentiableAt_family hΦ hn).mono fun _ ht ↦ (curveVelocity_map ht hc).symm

variable [IsManifold I 2 M] [IsManifold J 2 N]

/-- The variation field of a family which is $`C^2` at $`(t_0, x)` is $`C^1` at {lean}`x`, as a
section of the tangent bundle of {lean}`N` along {lean}`Φ t₀`. -/
theorem contMDiffAt_familyVariationField
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x)) :
    ContMDiffAt I J.tangent 1
      (fun y ↦ (⟨Φ t₀ y, familyVariationField J Φ t₀ y⟩ : TangentBundle J N)) x := by
  have hf : ContMDiffAt (I.prod 𝓘(ℝ)) J 2 (uncurry fun (y : M) (t : ℝ) ↦ Φ t y) (x, t₀) :=
    hΦ.comp (x, t₀) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have hϕ := hf.mfderiv (fun (y : M) (t : ℝ) ↦ Φ t y) (fun _ ↦ t₀) (m := 1) contMDiffAt_const
    (by norm_num)
  have hv : ContMDiffAt I 𝓘(ℝ).tangent 1
      (fun _ : M ↦ (⟨t₀, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) x := contMDiffAt_const
  have hb : ContMDiffAt I J 1 (fun y ↦ Φ t₀ y) x :=
    hΦ.curry_right.of_le (by norm_num)
  have := ContMDiffAt.clm_apply_of_inCoordinates hϕ hv hb
  simpa only [familyVariationField, curveVelocity_apply] using this

/-- The variation field of a family which is $`C^2` at $`(t_0, x)` has a differentiable coordinate
reading at {lean}`x`. -/
theorem mdifferentiableAt_sectionCoord_familyVariationField
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x)) :
    MDifferentiableAt I 𝓘(ℝ, F)
      (sectionCoord ℝ (F := F) (Φ t₀) (familyVariationField J Φ t₀) (Φ t₀ x)) x :=
  mdifferentiableAt_sectionCoord (Φ t₀) _
    ((contMDiffAt_familyVariationField hΦ).mdifferentiableAt (by norm_num))
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (Φ t₀ x))

end TauCeti
