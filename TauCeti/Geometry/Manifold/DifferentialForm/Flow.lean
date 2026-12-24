/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Analysis.Calculus.DifferentialForm.Flow
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricFDeriv.Velocity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie derivatives of differential forms along flows

Let $`Z` be a $`C^1` vector field on a finite-dimensional manifold without boundary, with maximal
flow $`\varphi` ({name}`TauCeti.flowOf`), and let $`\alpha` be a differential form. Wherever the
flow through a point $`x` is defined at time $`t`, the pullbacks $`\varphi_t^* \alpha` at $`x` form
a curve in the alternating maps on $`T_x M`, and its velocity is the pullback of the Lie derivative:

$`\frac{d}{dt} (\varphi_t^* \alpha)_x = (\varphi_t^* L_Z \alpha)_x`

({forward}`TauCeti.hasDerivAt_mpullback_flowOf`). Here $`L_Z \alpha` is
{name}`TauCeti.mlieDerivForm`, which is defined in charts with no reference to flows, so this is the
flow characterization of the Lie derivative of forms. At $`t = 0` it reads
$`\left.\frac{d}{dt}\right|_{0} (\varphi_t^* \alpha)_x = (L_Z \alpha)_x`. No completeness is needed.

Integrating it along the open interval of times at which the flow through $`x` is defined: if
$`L_Z \alpha = g \cdot \alpha` for a continuous function $`g`, then
$`(\varphi_t^* \alpha)_x = \exp\left(\int_0^t g(\varphi_s(x))\,ds\right) \cdot \alpha_x`
({forward}`TauCeti.mpullback_flowOf_apply_eq_exp_integral_smul`). This is how the local flow of a
contact Hamiltonian vector field rescales the contact form. Only the trajectory from $`x` to
$`\varphi_t x` enters: it suffices that $`L_Z \alpha = g s \cdot \alpha` at each of its points
$`\varphi_s x` ({forward}`TauCeti.mpullback_flowOf_apply_eq_exp_integral_smul_of_forall_mem_uIcc`).
When $`\alpha_x \ne 0`, the flow preserves $`\alpha` at $`x` at all times at which it is defined
exactly when $`g` vanishes along the trajectory of $`x`
({forward}`TauCeti.forall_mpullback_flowOf_apply_eq_self_iff_of_mlieDerivForm_eq_smul`). For a
closed form $`\beta` with closed contraction $`\iota_Z \beta`, Cartan's formula gives
$`L_Z \beta = 0`, so $`(\varphi_t^* \beta)_x = \beta_x` wherever the flow through $`x` is defined at
time $`t` ({forward}`TauCeti.mpullback_flowOf_apply_of_mextDeriv_interior_eq_zero`). Likewise a
one-form $`\alpha` taking a constant value on $`Z`, with $`\iota_Z d\alpha = 0`, has
$`L_Z \alpha = 0` and is preserved by the local flow
({forward}`TauCeti.mpullback_flowOf_apply_of_interior_mextDeriv_eq_zero`); this applies to the Reeb
flow of a contact form.

When $`Z` is complete its maximal flow is the global flow $`\psi` ({name}`TauCeti.globalFlow`), and
these statements hold at every time and point ({forward}`TauCeti.hasDerivAt_mpullback_globalFlow`,
{forward}`TauCeti.mpullback_globalFlow_apply_eq_exp_integral_smul`). In particular, if
$`L_Z \alpha = c \cdot \alpha` for a real number $`c`, then $`\psi_t^* \alpha = e^{ct} \alpha` for
every time $`t` ({forward}`TauCeti.mpullback_globalFlow_eq_exp_smul`). This is how a Liouville flow
rescales the symplectic form and its primitive, which turns hypersurfaces of contact type and the
boundary of a Liouville domain into one-parameter families with conjugate characteristic foliations.
For a closed form with closed contraction $`\iota_Z \alpha`, Cartan's formula gives
$`L_Z \alpha = 0`, so the flow preserves the form
({forward}`TauCeti.mpullback_globalFlow_of_mextDeriv_interior_eq_zero`); this is why Hamiltonian
flows are symplectic.

In the preferred chart at a point the statement reduces to its flat counterpart
{name}`TauCeti.hasDerivAt_compContinuousLinearMap_fderiv`, once the spatial derivative of the flow
read in the chart is known to solve the variational equation. This reduction holds for every jointly
$`C^2` family of maps $`\psi_u` which is the identity near $`y` at a time $`t` and moves the points
near $`y` with the velocity of a vector field $`V` at time $`t`: then
$`\left.\frac{d}{du}\right|_{u = t} (\psi_u^* \alpha)_y = (L_V \alpha)_y`
({forward}`TauCeti.hasDerivAt_mpullback_of_eq_id`). Smooth isotopies with their Eulerian velocity
fields ({module -checked}`TauCeti.Geometry.Manifold.DifferentialForm.Flow.Eulerian`) are further
instances. The maximal flow of a $`C^1` field is only a $`C^1` family, but it moves the points near
$`y` with the velocity of $`V` at every time near $`t`; then the spatial derivative of its chart
expression solves the variational equation by
{name}`TauCeti.hasDerivAt_fderiv_slice_of_contDiffAt_velocity`, with no second derivative of the
family, and the same conclusion holds
({forward}`TauCeti.hasDerivAt_mpullback_of_eq_id_of_eventually_nhds_prod`). The velocity may also be
that of a field $`V(u)` depending on the time $`u`, jointly $`C^1`, as for the time-dependent flow
of a jointly $`C^1` time-dependent vector field
({module -checked}`TauCeti.Geometry.Manifold.DifferentialForm.Flow.TimeDependent`); the Lie
derivative is then along $`V(t)`.

## Main results

* {forward}`TauCeti.hasDerivAt_mpullback_of_eq_id`: along a $`C^2` family of maps which is the
  identity near $`y` at time $`t`, the velocity of the pullbacks at $`y` at time $`t` is the Lie
  derivative.
* {forward}`TauCeti.hasDerivAt_mpullback_of_eq_id_of_eventually_nhds_prod`: the same along a $`C^1`
  family moving with the velocity of a jointly $`C^1`, possibly time-dependent, field at all times
  near $`t`, such as the flow of a $`C^1` field.
* {forward}`TauCeti.hasDerivAt_mpullback_of_eq_comp`: for a family factoring as
  $`\psi_u = \chi_u \circ g`, the velocity of the pullbacks by $`\psi_u` is the pullback by $`g` of
  the velocity of those by $`\chi_u`.
* {forward}`TauCeti.mpullback_eq_of_forall_mlieDerivForm_eq_zero`: pullbacks whose velocities are
  the pullbacks of vanishing Lie derivatives are independent of time.
* {forward}`TauCeti.hasDerivAt_mpullback_flowOf_zero`,
  {forward}`TauCeti.hasDerivAt_mpullback_globalFlow_zero`: the velocity of the pullbacks along the
  maximal or global flow at $`t = 0` is $`L_Z \alpha`.
* {forward}`TauCeti.hasDerivAt_mpullback_flowOf`: wherever the maximal flow is defined, the time
  derivative of $`\varphi_t^* \alpha` is $`\varphi_t^* L_Z \alpha`.
* {forward}`TauCeti.mpullback_flowOf_apply_eq_exp_integral_smul`: if $`L_Z \alpha = g \cdot \alpha`,
  then $`(\varphi_t^* \alpha)_x = \exp\left(\int_0^t g(\varphi_s(x))\,ds\right) \cdot \alpha_x`
  wherever the maximal flow is defined.
* {forward}`TauCeti.mpullback_flowOf_apply_eq_exp_integral_smul_of_forall_mem_uIcc`: the same when
  $`L_Z \alpha = g s \cdot \alpha` holds only at the points $`\varphi_s x` of the trajectory from
  $`x` to $`\varphi_t x`.
* {forward}`TauCeti.forall_mpullback_flowOf_apply_eq_self_iff_of_mlieDerivForm_eq_smul`,
  {forward}`TauCeti.forall_mpullback_globalFlow_apply_eq_self_iff_of_mlieDerivForm_eq_smul`: if
  $`L_Z \alpha = g \cdot \alpha` and $`\alpha_x \ne 0`, the flow preserves $`\alpha` at $`x` at all
  times exactly when $`g` vanishes along the trajectory of $`x`.
* {forward}`TauCeti.mpullback_flowOf_apply_of_mextDeriv_interior_eq_zero`: if $`\beta` is closed and
  $`\iota_Z \beta` is closed, then $`(\varphi_t^* \beta)_x = \beta_x` wherever the maximal flow is
  defined.
* {forward}`TauCeti.mpullback_flowOf_apply_of_interior_mextDeriv_eq_zero`: if $`\alpha(Z)` is
  constant and $`\iota_Z d\alpha = 0`, then $`(\varphi_t^* \alpha)_x = \alpha_x` wherever the
  maximal flow is defined.
* {forward}`TauCeti.hasDerivAt_mpullback_globalFlow`: the time derivative of $`\psi_t^* \alpha` is
  $`\psi_t^* L_Z \alpha`.
* {forward}`TauCeti.mpullback_globalFlow_apply_eq_exp_integral_smul`: if
  $`L_Z \alpha = g \cdot \alpha`, then
  $`(\psi_t^* \alpha)_x = \exp\left(\int_0^t g(\psi_s(x))\,ds\right) \cdot \alpha_x`.
* {forward}`TauCeti.mpullback_globalFlow_eq_exp_smul`: if $`L_Z \alpha = c \cdot \alpha`, then
  $`\psi_t^* \alpha = e^{ct} \alpha`.
* {forward}`TauCeti.mpullback_globalFlow_of_mextDeriv_interior_eq_zero`: if $`\alpha` is closed and
  $`\iota_Z \alpha` is closed, then $`\psi_t^* \alpha = \alpha`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2012, Theorem 12.37 and
  Proposition 12.36.
-/

public section

noncomputable section

open Set Filter Bundle ContinuousAlternatingMap
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {Z : (x : M) → TangentSpace I x} {α : RoughForm I M F k}

/-! ### Pullbacks along a family of maps -/

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The common step of {forward}`TauCeti.hasDerivAt_mpullback_of_eq_id` and
{forward}`TauCeti.hasDerivAt_mpullback_of_eq_id_of_eventually_nhds_prod`: read in the chart at
{lean}`y`, a $`C^1` family which is the identity near {lean}`y` at time {lean}`t`, moves the chart
centre with the coordinate velocity $`W` of {lean}`V` and has spatial derivative solving the
variational equation $`\partial_u D_z G = DW` at time {lean}`t`, pulls {lean}`α` back with velocity
$`L_V \alpha`. -/
private theorem hasDerivAt_mpullback_of_eq_id_of_hasDerivAt_fderiv {ψ : ℝ → M → M}
    {V : (x : M) → TangentSpace I x} {t : ℝ} (y : M) (hid : ∀ᶠ x in 𝓝 y, ψ t x = x)
    (hsmooth : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ ψ p.1 p.2) (t, y))
    (hvel : HasDerivAt
      (fun u ↦ extChartAt I y (ψ u ((extChartAt I y).symm (extChartAt I y y))))
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm V (range I)
        (extChartAt I y y)) t)
    (hspatial : HasDerivAt
      (fun u ↦ fderiv ℝ (fun z ↦ extChartAt I y (ψ u ((extChartAt I y).symm z)))
        (extChartAt I y y))
      (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm V (range I))
        (extChartAt I y y)) t)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) y) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun u ↦ mpullback I I (ψ u) α y)
      (mlieDerivForm V α y) t := by
  -- The family read in the chart at `y`, and the field read in the same chart.
  set G : ℝ × E → E := fun p ↦ extChartAt I y (ψ p.1 ((extChartAt I y).symm p.2))
  set W := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm V (range I) with hW
  have hGt_nhds : (fun z ↦ G (t, z)) =ᶠ[𝓝 (extChartAt I y y)] id :=
    Manifold.eventuallyEq_extChartAt_family_of_eq_id hid
  have hGt : G (t, extChartAt I y y) = extChartAt I y y := hGt_nhds.self_of_nhds
  have hflat := hasDerivAt_compContinuousLinearMap_fderiv («ω» := fun _ ↦ α.inChartAt y)
    (ψ := fun u z ↦ G (u, z)) (X := fun _ ↦ W) (x := extChartAt I y y) (t := t)
    (by
      rw [hGt]
      exact (α.differentiableAt_inChartAt hα).comp (t, extChartAt I y y)
        differentiableAt_snd)
    (by rw [hGt]; exact hvel)
    (by rw [hGt, hGt_nhds.fderiv_eq, fderiv_id, ContinuousLinearMap.comp_id]; exact hspatial)
  refine (hflat.congr_of_eventuallyEq
    (RoughForm.eventuallyEq_mpullback_compContinuousLinearMap α y
      (by rw [hid.self_of_nhds]; exact mem_extChartAt_source y) hsmooth)).congr_deriv ?_
  rw [deriv_const, zero_add, hGt, hGt_nhds.fderiv_eq, fderiv_id, mlieDerivForm_def,
    ← hW, I.range_eq_univ]
  -- `W` takes values in the tangent spaces of the model, which are `E` only up to unfolding.
  erw [lieDerivFormWithin_univ]
  ext v
  simp

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- *The Lie derivative is the velocity of pulled-back forms along a family of maps.* Let $`\psi_u`
be a family of maps of {lean}`M` which is the identity near {lean}`y` at time {lean}`t`, is jointly
$`C^2` near $`(t, y)`, and moves the points near {lean}`y` at time {lean}`t` with the velocity of a
vector field {lean}`V`. Then for a form {lean}`α` differentiable at {lean}`y`,
$`\left.\frac{d}{du}\right|_{u = t} (\psi_u^* \alpha)_y = (L_V \alpha)_y`. -/
theorem hasDerivAt_mpullback_of_eq_id {ψ : ℝ → M → M} {V : (x : M) → TangentSpace I x} {t : ℝ}
    (y : M) (hid : ∀ᶠ x in 𝓝 y, ψ t x = x)
    (hsmooth : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ ψ p.1 p.2) (t, y))
    (hvel : ∀ᶠ x in 𝓝 y,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u x) t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (ψ t x))))
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) y) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun u ↦ mpullback I I (ψ u) α y)
      (mlieDerivForm V α y) t := by
  have hGsmooth : ContDiffAt ℝ (minSmoothness ℝ 2)
      (fun p : ℝ × E ↦ extChartAt I y (ψ p.1 ((extChartAt I y).symm p.2)))
      (t, extChartAt I y y) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      Manifold.contDiffAt_extChartAt_family hid.self_of_nhds hsmooth
  have hvel' := eventually_hasDerivAt_extChartAt_family hid hvel
  -- The spatial derivative of the coordinate family solves the variational equation at time `t`.
  exact hasDerivAt_mpullback_of_eq_id_of_hasDerivAt_fderiv y hid (hsmooth.of_le one_le_two)
    hvel'.self_of_nhds (hGsmooth.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hvel') hα

omit [T2Space M] in
/-- *The Lie derivative is the velocity of pulled-back forms along a $`C^1` family of maps.* Let
$`\psi_u` be a family of maps of {lean}`M` which is the identity near {lean}`y` at time {lean}`t`,
is jointly $`C^1` near $`(t, y)`, and moves the points near {lean}`y` at every time $`u` near
{lean}`t` with the velocity of a vector field $`V(u)`, where $`(u, x) \mapsto V u x` is jointly
$`C^1` at $`(t, y)`. Then for a form {lean}`α` differentiable at {lean}`y`,
$`\left.\frac{d}{du}\right|_{u = t} (\psi_u^* \alpha)_y = (L_{V(t)} \alpha)_y`. Unlike
{name}`TauCeti.hasDerivAt_mpullback_of_eq_id`, no second derivative of the family is needed; the
velocity is required at all times near {lean}`t` instead. The maximal flow of a $`C^1` vector field,
with {lean}`V` constant in time, and the time-dependent flow of a jointly $`C^1` time-dependent
vector field are such families. -/
theorem hasDerivAt_mpullback_of_eq_id_of_eventually_nhds_prod {ψ : ℝ → M → M}
    {V : ℝ → (x : M) → TangentSpace I x} {t : ℝ} (y : M) (hid : ∀ᶠ x in 𝓝 y, ψ t x = x)
    (hsmooth : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ ψ p.1 p.2) (t, y))
    (hV : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)) (t, y))
    (hvel : ∀ᶠ p in 𝓝 (t, y),
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u p.2) p.1
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V p.1 (ψ p.1 p.2))))
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) y) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun u ↦ mpullback I I (ψ u) α y)
      (mlieDerivForm (V t) α y) t := by
  -- The family read in the chart at `y`, and the fields read in the same chart.
  set G : ℝ × E → E := fun p ↦ extChartAt I y (ψ p.1 ((extChartAt I y).symm p.2))
  set W : ℝ × E → E := fun p ↦
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm (V p.1) (range I) p.2
  have hGsmooth : ContDiffAt ℝ 1 G (t, extChartAt I y y) :=
    Manifold.contDiffAt_extChartAt_family hid.self_of_nhds hsmooth
  have hGt_nhds : (fun z ↦ G (t, z)) =ᶠ[𝓝 (extChartAt I y y)] id :=
    Manifold.eventuallyEq_extChartAt_family_of_eq_id hid
  have hGt : G (t, extChartAt I y y) = extChartAt I y y := hGt_nhds.self_of_nhds
  have hWsmooth : ContDiffAt ℝ 1 W (t, extChartAt I y y) := by
    rw [← extChartAt_to_inv (I := I) y] at hV
    exact hV.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm (n := 2) (by norm_num)
      (mem_extChartAt_target y)
  -- Read in the chart, the family moves with the velocity `W (u, G (u, z))` at all times `u` near
  -- `t`, so its spatial derivative solves the variational equation.
  have hvel' : ∀ᶠ p in 𝓝 (t, extChartAt I y y),
      HasDerivAt (fun u ↦ G (u, p.2)) (W (p.1, G p)) p.1 :=
    eventually_hasDerivAt_extChartAt_family_of_eventually_nhds_prod hid.self_of_nhds
      hsmooth.continuousAt hvel
  have hWG : (fun z ↦ W (t, G (t, z))) =ᶠ[𝓝 (extChartAt I y y)] fun z ↦ W (t, z) :=
    hGt_nhds.mono fun _ hz ↦ congrArg (fun z ↦ W (t, z)) hz
  have hWt : ContDiffAt ℝ 1 W (t, G (t, extChartAt I y y)) := by rw [hGt]; exact hWsmooth
  have hg : ContDiffAt ℝ 1 (fun p ↦ W (p.1, G p)) (t, extChartAt I y y) :=
    (hWt.comp (t, extChartAt I y y) (contDiffAt_fst.prodMk hGsmooth) :)
  refine hasDerivAt_mpullback_of_eq_id_of_hasDerivAt_fderiv y hid hsmooth ?_
    ((hasDerivAt_fderiv_slice_of_contDiffAt_velocity
      ((hGsmooth.differentiableAt one_ne_zero).comp _ (by fun_prop)) hg hvel').congr_deriv
      hWG.fderiv_eq) hα
  have h := hvel'.self_of_nhds
  rw [hGt] at h
  exact h

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [IsManifold I 2 M] in
/-- *Moving the base point of pulled-back forms.* Let the maps $`\psi_u : M \to N` factor near time
{lean}`t` and near {lean}`x` as $`\chi_u \circ g` through a map $`g : M \to N` differentiable at
{lean}`x`, with each $`\chi_u : N \to N` differentiable at {lean}`g x`. If the pullbacks
$`(\chi_u^* \alpha)_{g(x)}` of a form {lean}`α` on {lean}`N` have velocity {lean}`β (g x)` at time
{lean}`t`, then the pullbacks $`(\psi_u^* \alpha)_x` have velocity $`(g^* \beta)_x` there. -/
theorem hasDerivAt_mpullback_of_eq_comp {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {α β : RoughForm I' N F k} {ψ : ℝ → M → N} {χ : ℝ → N → N} {g : M → N}
    {x : M} {t : ℝ} (hψ : ∀ᶠ u in 𝓝 t, ψ u =ᶠ[𝓝 x] χ u ∘ g) (hg : MDifferentiableAt I I' g x)
    (hχ : ∀ᶠ u in 𝓝 t, MDifferentiableAt I' I' (χ u) (g x))
    (h : HasDerivAt (F := E' [⋀^Fin k]→L[ℝ] F) (fun u ↦ mpullback I' I' (χ u) α (g x))
      (β (g x)) t) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun u ↦ mpullback I I' (ψ u) α x)
      (mpullback I I' g β x) t := by
  -- Pulling back along `g` composes with its derivative, a continuous linear operator.
  set L : E →L[ℝ] E' := mfderiv I I' g x
  have hL := (compContinuousLinearMapCLM (ι := Fin k) (F := F) L).hasFDerivAt.comp_hasDerivAt t h
  refine (hL.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hψ, hχ] with u hu hχu
    rw [hu.mpullback_eq, mpullback_comp_at hg hχu]
    exact mpullback_apply_eq_compContinuousLinearMapCLM g _ x
  · exact (mpullback_apply_eq_compContinuousLinearMapCLM g β x).symm

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [IsManifold I 2 M] in
/-- *Pullbacks with vanishing Lie derivatives are constant.* If at every time $`u` and point $`x`
the pullbacks $`(\psi_u^* \alpha)_x` have velocity $`(\psi_u^* L_{V_u} \alpha)_x`, and every Lie
derivative $`L_{V_u} \alpha` vanishes, then $`\psi_s^* \alpha = \psi_t^* \alpha` for all times
{lean}`s` and {lean}`t`. -/
theorem mpullback_eq_of_forall_mlieDerivForm_eq_zero {ψ : ℝ → M → M}
    {V : ℝ → (x : M) → TangentSpace I x}
    (hd : ∀ u x, HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun u ↦ mpullback I I (ψ u) α x)
      (mpullback I I (ψ u) (mlieDerivForm (V u) α) x) u)
    (hV : ∀ u, mlieDerivForm (V u) α = 0) (s t : ℝ) :
    mpullback I I (ψ s) α = mpullback I I (ψ t) α := by
  funext x
  have hderiv (u : ℝ) :
      HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun u ↦ mpullback I I (ψ u) α x) 0 u := by
    have h := hd u x
    rwa [hV u, _root_.map_zero] at h
  exact is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ (hderiv u).deriv) s t

/-! ### Maximal flows -/

section MaximalFlow

/-- The flow lemmas are applied at smoothness $`1`, read in {lean}`ℕ∞`. -/
local instance : IsManifold I ((1 : ℕ∞) : WithTop ℕ∞) M := IsManifold.of_le (n := 2) (by norm_num)

variable (hZ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M)))
include hZ

/-- *The Lie derivative is the velocity of pulled-back forms at time zero.* For a $`C^1` vector
field {lean}`Z` with maximal flow $`\varphi` and a form {lean}`α` differentiable at {lean}`y`,
$`\left.\frac{d}{dt}\right|_{0} (\varphi_t^* \alpha)_y = (L_Z \alpha)_y`. The field need not be
complete. -/
theorem hasDerivAt_mpullback_flowOf_zero (y : M)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) y) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ mpullback I I (flowOf Z s) α y)
      (mlieDerivForm Z α y) 0 := by
  have hD := isOpen_flowDomain hZ
  -- The flow moves every point of its open domain with the velocity of `Z`.
  refine hasDerivAt_mpullback_of_eq_id_of_eventually_nhds_prod (ψ := flowOf Z) (V := fun _ ↦ Z) y
    (Eventually.of_forall (flowOf_zero Z))
    ((contMDiffOn_flowOf (n := 1) le_rfl hZ).contMDiffAt
      (hD.mem_nhds (mem_flowDomain_zero (hZ y)))) (hZ.comp contMDiff_snd).contMDiffAt ?_ hα
  filter_upwards [hD.mem_nhds (mem_flowDomain_zero (hZ y))] with p hp
  exact (isMIntegralCurveAt_flowOf hZ hp).hasMFDerivAt

/-- *Lie derivatives along maximal flows.* For a $`C^1` vector field {lean}`Z` with maximal flow
$`\varphi`, a time {lean}`t` at which the flow through {lean}`x` is defined, and a form {lean}`α`
differentiable at $`\varphi_t x`, the pullbacks $`(\varphi_s^* \alpha)_x` have velocity
$`(\varphi_t^* L_Z \alpha)_x` at time {lean}`t`. -/
theorem hasDerivAt_mpullback_flowOf {t : ℝ} {x : M} (hx : (t, x) ∈ flowDomain Z)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) (flowOf Z t x)) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun s ↦ mpullback I I (flowOf Z s) α x)
      (mpullback I I (flowOf Z t) (mlieDerivForm Z α) x) t := by
  have hD := isOpen_flowDomain hZ
  have hφ : ContMDiffAt I I 1 (flowOf Z t) x :=
    contMDiffAt_flowOf_comp (n := 1) le_rfl hZ contMDiffAt_const contMDiffAt_id hx
  -- Near `(0, x)`, the time-`t` map is defined at the second coordinate and the time given by the
  -- first coordinate is defined after it.
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), x),
      (t, p.2) ∈ flowDomain Z ∧ (p.1, flowOf Z t p.2) ∈ flowDomain Z :=
    ((continuous_const.prodMk continuous_snd).continuousAt.eventually_mem (hD.mem_nhds hx)).and
      ((continuousAt_fst.prodMk (hφ.continuousAt.comp continuousAt_snd)).eventually_mem
        (hD.mem_nhds (mem_flowDomain_zero (hZ _))))
  rw [nhds_prod_eq] at hev
  have hsub : Tendsto (fun s ↦ s - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_sub_right t).tendsto t
  -- By the group law, `φₛ = φ_{s - t} ∘ φₜ` near `x` for `s` near `t`, so the derivative at `t` is
  -- read at `0`.
  have h0 := hasDerivAt_mpullback_flowOf_zero hZ (flowOf Z t x) hα
  refine hasDerivAt_mpullback_of_eq_comp (ψ := flowOf Z) (χ := fun s ↦ flowOf Z (s - t)) ?_
    (hφ.mdifferentiableAt (by norm_num)) ?_
    (HasDerivAt.comp_sub_const (x := t) (a := t) (by rwa [sub_self]))
  · filter_upwards [hsub.eventually hev.curry] with s hs
    refine hs.mono fun y hy ↦ ?_
    have h := (flowOf_add hZ hy.1 hy.2).2
    rw [add_sub_cancel] at h
    exact h.symm
  · filter_upwards [hsub.eventually hev.curry] with s hs
    exact (contMDiffAt_flowOf_comp (n := 1) le_rfl hZ contMDiffAt_const contMDiffAt_id
      hs.self_of_nhds.2).mdifferentiableAt (by norm_num)

/-- *Rescaling along one trajectory.* Let the maximal flow $`\varphi` of a $`C^1` vector field
{lean}`Z` through {lean}`x` be defined at time {lean}`t`. If at each point $`\varphi_s x` of the
trajectory, for times $`s` between $`0` and {lean}`t`, the form {lean}`α` is differentiable and its
Lie derivative along {lean}`Z` is $`g s \cdot \alpha`, for a function {lean}`g` continuous on these
times, then the time-{lean}`t` map pulls {lean}`α` back at {lean}`x` to
$`\exp\left(\int_0^t g(s)\,ds\right) \cdot \alpha(x)`. Only the trajectory from {lean}`x` to
$`\varphi_t x` enters. -/
theorem mpullback_flowOf_apply_eq_exp_integral_smul_of_forall_mem_uIcc {g : ℝ → ℝ} {t : ℝ}
    {x : M} (hx : (t, x) ∈ flowDomain Z) (hg : ContinuousOn g (uIcc 0 t))
    (hα : ∀ s ∈ uIcc 0 t, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) (flowOf Z s x))
    (hL : ∀ s ∈ uIcc 0 t, mlieDerivForm Z α (flowOf Z s x) = g s • α (flowOf Z s x)) :
    mpullback I I (flowOf Z t) α x = Real.exp (∫ s in 0..t, g s) • α x := by
  have hsub := uIcc_subset_setOf_mem_flowDomain hx
  -- The pullbacks at `x`, as alternating maps on the model space.
  set P : ℝ → E [⋀^Fin k]→L[ℝ] F := fun s ↦ mpullback I I (flowOf Z s) α x
  have hP (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt P (g s • P s) s := by
    have h := hasDerivAt_mpullback_flowOf hZ (hsub hs) (hα s hs)
    rwa [mpullback_apply_congr (η := g s • α) (hL s hs), mpullback_smul] at h
  have hP0 : P 0 = α x := by
    have h : mpullback I I (flowOf Z 0) α = α := by
      rw [show flowOf Z 0 = id from funext (flowOf_zero Z), mpullback_id]
    exact congrFun h x
  -- The value at `x` of the pulled-back form is `P t`.
  rw [← hP0]
  exact eq_exp_integral_smul_of_hasDerivWithinAt_smul (V := E [⋀^Fin k]→L[ℝ] F) ordConnected_uIcc
    hg (fun s hs ↦ (hP s hs).hasDerivWithinAt) left_mem_uIcc right_mem_uIcc

/-- *Rescaling along a maximal flow.* If the Lie derivative of a differentiable form {lean}`α` along
a $`C^1` vector field {lean}`Z` is $`g \cdot \alpha` for a continuous function {lean}`g`, then
wherever the maximal flow $`\varphi` of {lean}`Z` through {lean}`x` is defined at time {lean}`t`,
the time-{lean}`t` map pulls {lean}`α` back at {lean}`x` to
$`\exp\left(\int_0^t g(\varphi_s(x))\,ds\right) \cdot \alpha(x)`. -/
theorem mpullback_flowOf_apply_eq_exp_integral_smul {g : M → ℝ} (hg : Continuous g)
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)))
    (hL : mlieDerivForm Z α = fun y ↦ g y • α y) {t : ℝ} {x : M} (hx : (t, x) ∈ flowDomain Z) :
    mpullback I I (flowOf Z t) α x = Real.exp (∫ s in 0..t, g (flowOf Z s x)) • α x :=
  mpullback_flowOf_apply_eq_exp_integral_smul_of_forall_mem_uIcc hZ hx
    (hg.comp_continuousOn ((isMIntegralCurveOn_flowOf hZ x).continuousOn.mono
      (uIcc_subset_setOf_mem_flowDomain hx)))
    (fun _ _ ↦ hα _) fun _ _ ↦ congrFun hL _

/-- *Preservation of a form along one trajectory.* Let the Lie derivative of a differentiable form
{lean}`α` along a $`C^1` vector field {lean}`Z` be $`g \cdot \alpha` for a continuous function
{lean}`g`, and let {lean}`α` not vanish at {lean}`x`. Then the maximal flow $`\varphi` of {lean}`Z`
satisfies $`(\varphi_t^* \alpha)_x = \alpha_x` at every time $`t` at which the flow through
{lean}`x` is defined exactly when {lean}`g` vanishes along the trajectory of {lean}`x`:
$`g(\varphi_t(x)) = 0` for all those times. -/
theorem forall_mpullback_flowOf_apply_eq_self_iff_of_mlieDerivForm_eq_smul {g : M → ℝ}
    (hg : Continuous g)
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)))
    (hL : mlieDerivForm Z α = fun y ↦ g y • α y) {x : M} (hx : α x ≠ 0) :
    (∀ t, (t, x) ∈ flowDomain Z → mpullback I I (flowOf Z t) α x = α x) ↔
      ∀ t, (t, x) ∈ flowDomain Z → g (flowOf Z t x) = 0 := by
  constructor
  · intro h t ht
    -- The pullbacks at `x` are constant near `t`, and their velocity at `t` is
    -- `(φₜ^* L_Z α)ₓ = g (φₜ x) • (φₜ^* α)ₓ = g (φₜ x) • αₓ`.
    have hd := hasDerivAt_mpullback_flowOf hZ ht (hα _)
    rw [hL, mpullback_fun_smul] at hd
    have hconst : (fun s ↦ mpullback I I (flowOf Z s) α x) =ᶠ[𝓝 t] fun _ ↦ α x := by
      filter_upwards [((isOpen_flowDomain hZ).preimage
        (continuous_id.prodMk continuous_const)).mem_nhds ht] with s hs
      exact h s hs
    have h0 : (g (flowOf Z t x) • mpullback I I (flowOf Z t) α x : E [⋀^Fin k]→L[ℝ] F) = 0 :=
      (hd.congr_of_eventuallyEq hconst.symm).unique
        (hasDerivAt_const (F := E [⋀^Fin k]→L[ℝ] F) t (α x))
    rw [h t ht] at h0
    exact (smul_eq_zero.mp h0).resolve_right hx
  · intro h t ht
    -- The rescaling exponent `∫₀ᵗ g (φₛ x) ds` vanishes, since `[0, t]` lies in the domain.
    have hint : ∫ s in 0..t, g (flowOf Z s x) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
        fun s hs ↦ h s (uIcc_subset_setOf_mem_flowDomain ht hs)]
      exact intervalIntegral.integral_zero
    rw [mpullback_flowOf_apply_eq_exp_integral_smul hZ hg hα hL ht, hint, Real.exp_zero,
      one_smul]

/-- *Maximal flows preserve closed forms with closed contraction.* For a closed smooth form
{lean}`β` whose contraction $`\iota_Z \beta` with a $`C^1` vector field {lean}`Z` is closed, the
time-{lean}`t` map of the maximal flow $`\varphi` of {lean}`Z` satisfies
$`(\varphi_t^* \beta)_x = \beta_x` wherever the flow through {lean}`x` is defined at time {lean}`t`,
because Cartan's formula gives $`L_Z \beta = d(\iota_Z \beta) = 0`. The field need not be complete.
-/
theorem mpullback_flowOf_apply_of_mextDeriv_interior_eq_zero {β : SmoothForm I M F (k + 1)}
    (hβ : β.IsClosed) (hZβ : mextDeriv (RoughForm.interior Z β.val) = 0) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain Z) :
    mpullback (F := F) I I (flowOf Z t) β.val x = β.val x := by
  -- Cartan's formula: `L_Z β = d(ι_Z β) = 0`, a zero multiple of `β`.
  have hL : mlieDerivForm Z β.val = fun y ↦ (fun _ : M ↦ (0 : ℝ)) y • β.val y := by
    rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior (hZ.mdifferentiable one_ne_zero) hβ, hZβ]
    funext y
    simp
  simpa only [intervalIntegral.integral_zero, Real.exp_zero, one_smul] using
    mpullback_flowOf_apply_eq_exp_integral_smul hZ continuous_const β.mdifferentiable hL hx

/-- *Maximal flows preserve one-forms of constant value whose derivative annihilates the field.* If
a smooth one-form {lean}`α` takes a constant value {lean}`c` on a $`C^1` vector field {lean}`Z` and
$`\iota_Z d\alpha = 0`, then the time-{lean}`t` map of the maximal flow $`\varphi` of {lean}`Z`
satisfies $`(\varphi_t^* \alpha)_x = \alpha_x` wherever the flow through {lean}`x` is defined at
time {lean}`t`, because Cartan's formula gives $`L_Z \alpha = \iota_Z d\alpha + d(\alpha(Z)) = 0`.
This applies to the Reeb vector field of a contact form. The field need not be complete. -/
theorem mpullback_flowOf_apply_of_interior_mextDeriv_eq_zero {α : SmoothForm I M F 1} {c : F}
    (hαZ : ∀ y, α.val y ![Z y] = c) (hZα : (mextDeriv α.val).interior Z = 0) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain Z) :
    mpullback (F := F) I I (flowOf Z t) α.val x = α.val x := by
  -- Cartan's formula: `L_Z α = ι_Z dα + d(α(Z)) = 0`, a zero multiple of `α`.
  have hL : mlieDerivForm Z α.val = fun y ↦ (fun _ : M ↦ (0 : ℝ)) y • α.val y := by
    funext y
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun i ↦ by fin_cases i; rfl⟩
    have h0 := congrArg (fun β : RoughForm I M F 1 ↦ β y ![w]) hZα
    simp only [RoughForm.interior_apply, Pi.zero_apply, FunLike.coe_zero] at h0
    rw [mlieDerivForm_apply_eq_mextDeriv_add hαZ (α.mdifferentiable y)
      (hZ.mdifferentiable one_ne_zero y), h0]
    simp [mvfderiv_const]
  simpa only [intervalIntegral.integral_zero, Real.exp_zero, one_smul] using
    mpullback_flowOf_apply_eq_exp_integral_smul hZ continuous_const α.mdifferentiable hL hx

end MaximalFlow

/-! ### Complete vector fields -/

variable (hc : IsCompleteVectorField Z)
  (hZ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M)))
include hc hZ

/-- *The Lie derivative is the velocity of pulled-back forms at time zero.* For a complete $`C^1`
vector field {lean}`Z` with flow $`\psi` and a form {lean}`α` differentiable at {lean}`y`,
$`\left.\frac{d}{dt}\right|_{0} (\psi_t^* \alpha)_y = (L_Z \alpha)_y`. -/
theorem hasDerivAt_mpullback_globalFlow_zero (y : M)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) y) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun s ↦ mpullback I I (globalFlow Z hZ hc s) α y)
      (mlieDerivForm Z α y) 0 := by
  rw [← flowOf_eq_globalFlow hZ hc]
  exact hasDerivAt_mpullback_flowOf_zero hZ y hα

/-- *Lie derivatives along flows.* For a complete $`C^1` vector field {lean}`Z` with flow $`\psi`
and a form {lean}`α` differentiable at $`\psi_t x`, the pullbacks $`(\psi_s^* \alpha)_x` have
velocity $`(\psi_t^* L_Z \alpha)_x` at time {lean}`t`. -/
theorem hasDerivAt_mpullback_globalFlow (x : M) (t : ℝ)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z))
      (globalFlow Z hZ hc t x)) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun s ↦ mpullback I I (globalFlow Z hZ hc s) α x)
      (mpullback I I (globalFlow Z hZ hc t) (mlieDerivForm Z α) x) t := by
  rw [← flowOf_eq_globalFlow hZ hc] at hα ⊢
  exact hasDerivAt_mpullback_flowOf hZ (hc.mem_flowDomain t x) hα

/-- *Rescaling along a flow.* If the Lie derivative of a differentiable form {lean}`α` along a
complete $`C^1` vector field {lean}`Z` is $`g \cdot \alpha` for a continuous function {lean}`g`,
then the time-{lean}`t` map of the flow $`\psi` of {lean}`Z` pulls {lean}`α` back at {lean}`x` to
$`\exp\left(\int_0^t g(\psi_s(x))\,ds\right) \cdot \alpha(x)`. -/
theorem mpullback_globalFlow_apply_eq_exp_integral_smul {g : M → ℝ} (hg : Continuous g)
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)))
    (hL : mlieDerivForm Z α = fun y ↦ g y • α y) (t : ℝ) (x : M) :
    mpullback I I (globalFlow Z hZ hc t) α x =
      Real.exp (∫ s in 0..t, g (globalFlow Z hZ hc s x)) • α x := by
  rw [← flowOf_eq_globalFlow hZ hc]
  exact mpullback_flowOf_apply_eq_exp_integral_smul hZ hg hα hL (hc.mem_flowDomain t x)

/-- *Preservation of a form along one orbit.* Let the Lie derivative of a differentiable form
{lean}`α` along a complete $`C^1` vector field {lean}`Z` be $`g \cdot \alpha` for a continuous
function {lean}`g`, and let {lean}`α` not vanish at {lean}`x`. Then the flow $`\psi` of {lean}`Z`
satisfies $`(\psi_t^* \alpha)_x = \alpha_x` for every time $`t` exactly when {lean}`g` vanishes
along the orbit of {lean}`x`. -/
theorem forall_mpullback_globalFlow_apply_eq_self_iff_of_mlieDerivForm_eq_smul {g : M → ℝ}
    (hg : Continuous g)
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)))
    (hL : mlieDerivForm Z α = fun y ↦ g y • α y) {x : M} (hx : α x ≠ 0) :
    (∀ t, mpullback I I (globalFlow Z hZ hc t) α x = α x) ↔
      ∀ t, g (globalFlow Z hZ hc t x) = 0 := by
  simpa [← flowOf_eq_globalFlow hZ hc, hc.mem_flowDomain] using
    forall_mpullback_flowOf_apply_eq_self_iff_of_mlieDerivForm_eq_smul hZ hg hα hL hx

/-- *Exponential rescaling along a flow.* If the Lie derivative of a differentiable form {lean}`α`
along a complete $`C^1` vector field {lean}`Z` is $`c \cdot \alpha`, then the time-{lean}`t` map of
the flow of {lean}`Z` pulls {lean}`α` back to $`e^{ct} \alpha`. -/
theorem mpullback_globalFlow_eq_exp_smul {c : ℝ}
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)))
    (hL : mlieDerivForm Z α = c • α) (t : ℝ) :
    mpullback I I (globalFlow Z hZ hc t) α = Real.exp (c * t) • α := by
  funext x
  rw [mpullback_globalFlow_apply_eq_exp_integral_smul hc hZ continuous_const hα hL t x,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, Pi.smul_apply]

/-- *Flows preserve closed forms with closed contraction.* For a closed smooth form {lean}`β` whose
contraction $`\iota_Z \beta` with a complete $`C^1` vector field {lean}`Z` is closed, the flow
$`\psi` of {lean}`Z` satisfies $`\psi_t^* \beta = \beta` for every time {lean}`t`, because Cartan's
formula gives $`L_Z \beta = d(\iota_Z \beta) = 0`. -/
theorem mpullback_globalFlow_of_mextDeriv_interior_eq_zero {β : SmoothForm I M F (k + 1)}
    (hβ : β.IsClosed) (hZβ : mextDeriv (RoughForm.interior Z β.val) = 0) (t : ℝ) :
    mpullback (F := F) I I (globalFlow Z hZ hc t) β.val = β.val := by
  funext x
  rw [← flowOf_eq_globalFlow hZ hc]
  exact mpullback_flowOf_apply_of_mextDeriv_interior_eq_zero hZ hβ hZβ (hc.mem_flowDomain t x)

end TauCeti
