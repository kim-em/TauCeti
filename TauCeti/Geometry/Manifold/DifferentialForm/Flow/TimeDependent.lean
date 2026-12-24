/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Analysis.ODE.ScalarLinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie derivatives of differential forms along time-dependent flows

Let $`X` be a jointly $`C^1` time-dependent vector field on a finite-dimensional manifold without
boundary, and let $`\varphi_{s,t}` be its time-dependent flow from time $`s` to time $`t`
({name}`TauCeti.timeDependentFlowOf`), a maximal flow defined on an open domain
({name}`TauCeti.timeDependentFlowDomain`). For a differential form $`\alpha`, the pullbacks
$`\varphi_{s,t}^* \alpha` at a point $`x` form a curve in the alternating maps on $`T_x M`, and
wherever the flow from $`(s, x)` is defined its velocity is the pullback of the Lie derivative along
the field at the current time:

$`\frac{d}{dt} (\varphi_{s,t}^* \alpha)_x = (\varphi_{s,t}^* L_{X_t} \alpha)_x`

({forward}`TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_of_mem`). This is the time-dependent
counterpart of {name}`TauCeti.hasDerivAt_mpullback_flowOf`. The Lie derivative $`L_{X_t} \alpha` is
{name}`TauCeti.mlieDerivForm` applied to $`X_t` and $`\alpha`, defined in charts with no reference
to flows.

At the base time itself, the flow $`u \mapsto \varphi_{t,u}` is a jointly $`C^1` family of maps
which is the identity at time $`t` and moves with velocity $`X(u)` at every time $`u`, so
$`\frac{d}{du}\Big|_{u = t} (\varphi_{t,u}^* \alpha) = L_{X_t} \alpha` is an instance of
{name}`TauCeti.hasDerivAt_mpullback_of_eq_id_of_eventually_nhds_prod`. The two-time composition law
$`\varphi_{s,u} = \varphi_{t,u} \circ \varphi_{s,t}`, valid near $`x` for $`u` near $`t` because the
domain is open, moves this to an arbitrary base time $`s`.

Integrating the identity: if $`\beta` is closed and every contraction $`\iota_{X_u} \beta` is closed
for the times $`u` between $`s` and $`t`, then $`(\varphi_{s,t}^* \beta)_x = \beta_x` wherever the
flow from $`(s, x)` is defined up to time $`t`
({forward}`TauCeti.mpullback_timeDependentFlowOf_apply_of_mextDeriv_interior_eq_zero`), since
Cartan's formula gives $`L_{X_u} \beta = d(\iota_{X_u} \beta) = 0`. No completeness is needed. For a
symplectic form $`\omega`, this says that the flow of a time-dependent symplectic vector field
consists of symplectomorphisms wherever it is defined; this is the input to the flux of a symplectic
isotopy, whose velocity one-forms $`\iota_{X_t} \omega` are closed. More generally, if
$`L_{X_u} \alpha = g_u \cdot \alpha` for a continuous rate $`g`, then
$`(\varphi_{s,t}^* \alpha)_x = \exp\left(\int_s^t g_u(\varphi_{s,u}(x)) \, du\right) \cdot \alpha_x`
({forward}`TauCeti.mpullback_timeDependentFlowOf_apply_eq_exp_integral_smul`); for a contact form
and the contact Hamiltonian vector fields of a time-dependent Hamiltonian, this says that the flow
rescales the contact form.

When the suspension $`(t, x) \mapsto (1, X t x)` is complete, the flow is defined everywhere, the
velocity identity holds at all times and points
({forward}`TauCeti.hasDerivAt_mpullback_timeDependentFlowOf`), and the flow preserves a
differentiable form $`\alpha` at all times exactly when $`L_{X_t} \alpha = 0` for every $`t`
({forward}`TauCeti.mpullback_timeDependentFlowOf_eq_self_iff`).

## Main results

* {forward}`TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_self`: the velocity of
  $`\varphi_{t,u}^* \alpha` at $`u = t` is $`L_{X_t} \alpha`.
* {forward}`TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_of_mem`: the time derivative of
  $`\varphi_{s,t}^* \alpha` is $`\varphi_{s,t}^* L_{X_t} \alpha` wherever the flow is defined.
* {forward}`TauCeti.mpullback_timeDependentFlowOf_apply_of_mextDeriv_interior_eq_zero`: a closed
  form whose contractions with the $`X(u)` are closed is preserved by the flow wherever it is
  defined.
* {forward}`TauCeti.mpullback_timeDependentFlowOf_apply_eq_exp_integral_smul`: a form whose Lie
  derivatives are proportional to it is rescaled by the flow wherever it is defined.
* {forward}`TauCeti.hasDerivAt_mpullback_timeDependentFlowOf`,
  {forward}`TauCeti.mpullback_timeDependentFlowOf_of_mextDeriv_interior_eq_zero`: the same for a
  complete suspension, at all times and points.
* {forward}`TauCeti.mpullback_timeDependentFlowOf_eq_self_iff`: for a complete suspension, the flow
  preserves $`\alpha` exactly when every $`L_{X_t} \alpha` vanishes.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2012, Theorem 9.48
  (time-dependent flows) and Chapter 22 (derivatives of pullbacks along time-dependent flows in
  Moser's proof of the Darboux theorem).
* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2 (symplectic isotopies and their generating vector fields).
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
  {X : ℝ → (x : M) → TangentSpace I x} {α : RoughForm I M F k}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I 2 M] in
variable (X) in
/-- The time-dependent flow from a time to itself is the identity, so it pulls every form back to
itself: $`\varphi_{s,s}^* \alpha = \alpha`. -/
@[simp]
theorem mpullback_timeDependentFlowOf_self (s : ℝ) (α : RoughForm I M F k) :
    mpullback I I (timeDependentFlowOf X s s) α = α := by
  rw [funext (timeDependentFlowOf_self X s)]
  exact mpullback_id α

variable (hc : IsCompleteVectorField (timeDependentSuspensionField X))
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hX

/-! ### Maximal time-dependent flows -/

/-- The flow lemmas are applied at smoothness $`1`, read in {lean}`ℕ∞`. -/
local instance : IsManifold I ((1 : ℕ∞) : WithTop ℕ∞) M := IsManifold.of_le (n := 2) (by norm_num)

/-- *The Lie derivative is the velocity of pulled-back forms at the base time.* For a jointly $`C^1`
time-dependent vector field {lean}`X` and a form {lean}`α` differentiable at {lean}`y`, the
pullbacks by the time-dependent flow from time {lean}`t` satisfy
$`\frac{d}{du}\Big|_{u = t} (\varphi_{t,u}^* \alpha)_y = (L_{X_t} \alpha)_y`. No completeness is
needed: the flow is $`C^1` on its open domain, which contains $`((t, t), y)`, and it moves every
point with the velocity of the field at the current time. -/
theorem hasDerivAt_mpullback_timeDependentFlowOf_self (t : ℝ) (y : M)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) y) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun u ↦ mpullback I I (timeDependentFlowOf X t u) α y)
      (mlieDerivForm (X t) α y) t := by
  have hy := mem_timeDependentFlowDomain_self hX t y
  refine hasDerivAt_mpullback_of_eq_id_of_eventually_nhds_prod (ψ := timeDependentFlowOf X t)
    (V := X) y (Eventually.of_forall (timeDependentFlowOf_self X t))
    (contMDiffAt_uncurry_timeDependentFlowOf (n := 1) le_rfl hX hy) (hX (t, y)) ?_ hα
  -- The flow from `t` is defined near `(t, y)`, and moves its points with the field `X u`.
  filter_upwards [(by fun_prop : Continuous fun p : ℝ × M ↦ ((t, p.1), p.2)).continuousAt
    |>.eventually_mem ((isOpen_timeDependentFlowDomain hX).mem_nhds hy)] with p hp
  exact hasMFDerivAt_timeDependentFlowOf hX hp

/-- *Lie derivatives along time-dependent flows.* For a jointly $`C^1` time-dependent vector field
{lean}`X`, a point {lean}`x` at which the flow from time {lean}`s` is defined up to time {lean}`t`,
and a form {lean}`α` differentiable at $`\varphi_{s,t} x`, the pullbacks
$`(\varphi_{s,u}^* \alpha)_x` by the time-dependent flow from time {lean}`s` have velocity
$`(\varphi_{s,t}^* L_{X_t} \alpha)_x` at time {lean}`t`. No completeness is needed. -/
theorem hasDerivAt_mpullback_timeDependentFlowOf_of_mem {s t : ℝ} {x : M}
    (h : ((s, t), x) ∈ timeDependentFlowDomain X)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) (timeDependentFlowOf X s t x)) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun u ↦ mpullback I I (timeDependentFlowOf X s u) α x)
      (mpullback I I (timeDependentFlowOf X s t) (mlieDerivForm (X t) α) x) t := by
  have hD := isOpen_timeDependentFlowDomain hX
  have hφ : MDifferentiableAt I I (timeDependentFlowOf X s t) x :=
    mdifferentiableAt_timeDependentFlowOf hX h
  -- Near `(t, x)`, the flow from `s` is defined up to time `t` at the second coordinate, and the
  -- flow from `t` is defined at its image up to the time given by the first coordinate.
  have hev : ∀ᶠ p in 𝓝 (t, x), ((s, t), p.2) ∈ timeDependentFlowDomain X ∧
      ((t, p.1), timeDependentFlowOf X s t p.2) ∈ timeDependentFlowDomain X :=
    ((continuous_const.prodMk continuous_snd).continuousAt.eventually_mem (hD.mem_nhds h)).and
      (((continuous_const.prodMk continuous_fst).continuousAt.prodMk
        (hφ.continuousAt.comp continuousAt_snd)).eventually_mem
          (hD.mem_nhds (mem_timeDependentFlowDomain_self hX t _)))
  rw [nhds_prod_eq] at hev
  -- By the composition law, `φ_{s,u} = φ_{t,u} ∘ φ_{s,t}` near `x` for `u` near `t`, so the
  -- derivative at `t` is read at the base time of the flow from `t`.
  refine hasDerivAt_mpullback_of_eq_comp (χ := timeDependentFlowOf X t) ?_ hφ ?_
    (hasDerivAt_mpullback_timeDependentFlowOf_self hX t _ hα)
  · filter_upwards [hev.curry] with u hu
    filter_upwards [hu] with y hy
    exact (timeDependentFlowOf_trans_of_mem hX hy.1 hy.2).2.symm
  · filter_upwards [hev.curry] with u hu
    exact mdifferentiableAt_timeDependentFlowOf hX hu.self_of_nhds.2

/-- *Time-dependent flows preserve closed forms with closed contractions, where they are defined.*
Let {lean}`X` be a jointly $`C^1` time-dependent vector field and {lean}`β` a differentiable closed
form whose contraction $`\iota_{X_u} \beta` is closed for every time $`u` between {lean}`s` and
{lean}`t`. If the flow from $`(s, x)` is defined up to time {lean}`t`, then
$`(\varphi_{s,t}^* \beta)_x = \beta_x`, because Cartan's formula gives
$`L_{X_u} \beta = d(\iota_{X_u} \beta) = 0`. No completeness is needed. For a symplectic form
{lean}`β`, these are the time-dependent symplectic vector fields. -/
theorem mpullback_timeDependentFlowOf_apply_of_mextDeriv_interior_eq_zero
    {β : RoughForm I M F (k + 1)}
    (hβ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) z (β z)))
    (hdβ : mextDeriv β = 0) {s t : ℝ}
    (hXβ : ∀ u ∈ uIcc s t, mextDeriv (RoughForm.interior (X u) β) = 0) {x : M}
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    mpullback (F := F) I I (timeDependentFlowOf X s t) β x = β x := by
  -- The flow from `(s, x)` is defined at every time between `s` and `t`.
  have hJ := uIcc_subset_setOf_mem_timeDependentFlowDomain h
  -- The pullbacks at `x`, as alternating maps on the model space.
  set P : ℝ → E [⋀^Fin (k + 1)]→L[ℝ] F := fun u ↦ mpullback I I (timeDependentFlowOf X s u) β x
  -- Between `s` and `t` they have velocity `φ_{s,u}^* L_{X_u} β = 0`.
  have hd (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivWithinAt P 0 (uIcc s t) u := by
    have hXu : MDifferentiable I I.tangent (fun y ↦ (⟨y, X u y⟩ : TangentBundle I M)) :=
      (hX.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)).mdifferentiable one_ne_zero
    have h' := hasDerivAt_mpullback_timeDependentFlowOf_of_mem hX (hJ hu) (hβ _)
    rw [mlieDerivForm_eq_mextDeriv_interior hβ hXu hdβ, hXβ u hu, _root_.map_zero] at h'
    exact h'.hasDerivWithinAt
  have hconst := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ 0) (C := 0) hd (fun _ _ ↦ by simp) left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  exact hconst.trans (congrFun (mpullback_timeDependentFlowOf_self X s β) x)

/-- *Time-dependent flows rescale forms whose Lie derivatives are proportional to them.* Let
{lean}`X` be a jointly $`C^1` time-dependent vector field and {lean}`α` a differentiable form with
$`L_{X_u} \alpha = g_u \cdot \alpha` for every time $`u` between {lean}`s` and {lean}`t`, for a
jointly continuous function {lean}`g`. If the flow from $`(s, x)` is defined up to time {lean}`t`,
then
$`(\varphi_{s,t}^* \alpha)_x = \exp\left(\int_s^t g_u(\varphi_{s,u}(x)) \, du\right) \cdot \alpha_x`.
No completeness is needed. This is the time-dependent counterpart of
{name}`TauCeti.mpullback_flowOf_apply_eq_exp_integral_smul`. -/
theorem mpullback_timeDependentFlowOf_apply_eq_exp_integral_smul {g : ℝ → M → ℝ}
    (hg : Continuous (Function.uncurry g))
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z))) {s t : ℝ}
    (hL : ∀ u ∈ uIcc s t, mlieDerivForm (X u) α = fun y ↦ g u y • α y) {x : M}
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    mpullback I I (timeDependentFlowOf X s t) α x =
      Real.exp (∫ u in s..t, g u (timeDependentFlowOf X s u x)) • α x := by
  -- The flow from `(s, x)` is defined at every time between `s` and `t`.
  have hJ := uIcc_subset_setOf_mem_timeDependentFlowDomain h
  -- The pullbacks at `x`, as alternating maps on the model space.
  set P : ℝ → E [⋀^Fin k]→L[ℝ] F := fun u ↦ mpullback I I (timeDependentFlowOf X s u) α x
  have hP (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivWithinAt P (g u (timeDependentFlowOf X s u x) • P u) (uIcc s t) u := by
    have h' := hasDerivAt_mpullback_timeDependentFlowOf_of_mem hX (hJ hu) (hα _)
    rw [hL u hu, mpullback_fun_smul] at h'
    exact h'.hasDerivWithinAt
  -- The rate `u ↦ g_u (φ_{s,u} x)` is continuous along the trajectory.
  have hcont : ContinuousOn (fun u ↦ g u (timeDependentFlowOf X s u x)) (uIcc s t) :=
    hg.comp_continuousOn (continuousOn_id.prodMk
      ((contMDiffOn_timeDependentFlowOf (n := 1) le_rfl hX).continuousOn.comp
        (by fun_prop : Continuous fun u : ℝ ↦ ((s, u), x)).continuousOn fun _ hu ↦ hJ hu))
  have hP0 : P s = α x := congrFun (mpullback_timeDependentFlowOf_self X s α) x
  rw [← hP0]
  exact eq_exp_integral_smul_of_hasDerivWithinAt_smul (V := E [⋀^Fin k]→L[ℝ] F) ordConnected_uIcc
    hcont hP left_mem_uIcc right_mem_uIcc

/-! ### Complete suspensions -/

include hc

/-- *Lie derivatives along complete time-dependent flows.* For a jointly $`C^1` time-dependent
vector field {lean}`X` with complete suspension and a form {lean}`α` differentiable at
$`\varphi_{s,t} x`, the pullbacks $`(\varphi_{s,u}^* \alpha)_x` by the time-dependent flow from time
{lean}`s` have velocity $`(\varphi_{s,t}^* L_{X_t} \alpha)_x` at time {lean}`t`. -/
theorem hasDerivAt_mpullback_timeDependentFlowOf (s t : ℝ) (x : M)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z)) (timeDependentFlowOf X s t x)) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F)
      (fun u ↦ mpullback I I (timeDependentFlowOf X s u) α x)
      (mpullback I I (timeDependentFlowOf X s t) (mlieDerivForm (X t) α) x) t :=
  hasDerivAt_mpullback_timeDependentFlowOf_of_mem hX
    (mem_timeDependentFlowDomain.2 (hc.mem_flowDomain _ _)) hα

/-- *Invariance of forms under time-dependent flows.* For a jointly $`C^1` time-dependent vector
field {lean}`X` with complete suspension, the time-dependent flow preserves a differentiable form
{lean}`α`, $`\varphi_{s,t}^* \alpha = \alpha` for all times $`s` and $`t`, exactly when
$`L_{X_t} \alpha = 0` for every time $`t`. -/
theorem mpullback_timeDependentFlowOf_eq_self_iff
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (α z))) :
    (∀ s t, mpullback I I (timeDependentFlowOf X s t) α = α) ↔
      ∀ t, mlieDerivForm (X t) α = 0 := by
  constructor
  · -- The pullbacks by the flow from `t` are constant, so their velocity at `t` vanishes.
    intro h t
    funext y
    have hd := hasDerivAt_mpullback_timeDependentFlowOf_self hX t y (hα y)
    have hconst : (fun u ↦ mpullback I I (timeDependentFlowOf X t u) α y) = fun _ ↦ α y :=
      funext fun u ↦ congrFun (h t u) y
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const (F := E [⋀^Fin k]→L[ℝ] F) t (α y))
  · -- With vanishing Lie derivatives, the pullbacks by the flow from `s` are constant.
    intro h s t
    rw [mpullback_eq_of_forall_mlieDerivForm_eq_zero
      (fun u x ↦ hasDerivAt_mpullback_timeDependentFlowOf hc hX s u x (hα _)) h t s,
      mpullback_timeDependentFlowOf_self]

/-- *Time-dependent flows preserve closed forms with closed contractions.* For a jointly $`C^1`
time-dependent vector field {lean}`X` with complete suspension and a differentiable closed form
{lean}`β` whose contraction $`\iota_{X_t} \beta` is closed for every time {lean}`t`, the
time-dependent flow satisfies $`\varphi_{s,t}^* \beta = \beta`, because Cartan's formula gives
$`L_{X_t} \beta = d(\iota_{X_t} \beta) = 0`. For a symplectic form {lean}`β`, these are the
time-dependent symplectic vector fields. -/
theorem mpullback_timeDependentFlowOf_of_mextDeriv_interior_eq_zero
    {β : RoughForm I M F (k + 1)}
    (hβ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) z (β z)))
    (hdβ : mextDeriv β = 0) (hXβ : ∀ t, mextDeriv (RoughForm.interior (X t) β) = 0) (s t : ℝ) :
    mpullback (F := F) I I (timeDependentFlowOf X s t) β = β :=
  funext fun _ ↦ mpullback_timeDependentFlowOf_apply_of_mextDeriv_interior_eq_zero hX hβ hdβ
    (fun u _ ↦ hXβ u) (mem_timeDependentFlowDomain.2 (hc.mem_flowDomain _ _))

end TauCeti
