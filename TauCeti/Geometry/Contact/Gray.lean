/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Family
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Gray stability for families of contact forms

A smooth time-dependent family of one-forms $`\alpha_t` on a manifold $`M` is represented by a
single smooth one-form $`\alpha` on $`\mathbb{R} \times M`, whose slices
$`\alpha_t = \iota_t^* \alpha` are the forms of the family, and whose time derivative
$`\partial_t \alpha` ({name}`TauCeti.SmoothForm.timeDeriv`) has as slices the velocities
$`d/dt \alpha_t`. When every $`\alpha_t` is a contact form, the *Gray vector field*
{forward}`TauCeti.SmoothForm.grayVectorField` is the time-dependent vector field $`Y_t` which at
each time is the horizontal contact-Moser vector field of $`(\alpha_t, \partial_t \alpha_t)`: the
unique vector field in the contact hyperplanes $`\ker \alpha_t` with
$`(\iota_{Y_t} d\alpha_t + \partial_t \alpha_t)|_{\ker \alpha_t} = 0`. It depends smoothly on time
and point, and satisfies Gray's equation $`L_{Y_t} \alpha_t + \partial_t \alpha_t = \mu_t \alpha_t`
with $`\mu_t = (\partial_t \alpha_t)(R_{\alpha_t})`, where $`R_{\alpha_t}` is the Reeb field.

On a compact manifold without boundary, the time-dependent flow $`\varphi_{s,t}` of the Gray vector
field is defined for all times. *Gray's stability theorem* says that it carries the contact
structures into one another, preserving their coorientations:
$`\varphi_{s,t}^* \alpha_t = \exp\left(\int_s^t \mu_u \circ \varphi_{s,u} \, du\right) \alpha_s`
({forward}`TauCeti.SmoothForm.mpullback_grayDiffeomorph_apply`). So the diffeomorphisms
{forward}`TauCeti.SmoothForm.grayDiffeomorph` form a smooth isotopy of coorientation-preserving
contactomorphisms from $`\ker \alpha_s` to $`\ker \alpha_t`. The isotopy fixes every point at which
the contact hyperplane $`\ker \alpha_t` does not move with $`t`, because the Gray vector field
vanishes there.

Without compactness the flow need not be defined for all times, but its domain is open, and on it
the same computation applies. The time map from $`s` to $`t` is then a smooth partial diffeomorphism
{forward}`TauCeti.SmoothForm.grayPartialDiffeomorph`, defined on the open set of points whose
trajectory exists from time $`s` up to time $`t`, with inverse the flow back from $`t` to $`s`. It
rescales the forms by $`\exp\left(\int_s^t \mu_u \circ \varphi_{s,u} \, du\right)` on its source
({forward}`TauCeti.SmoothForm.mpullback_grayPartialDiffeomorph_apply`). At a point where the contact
hyperplane does not move, the Gray vector field vanishes at all times, so the constant trajectory is
defined for all times. Hence the source and the target contain every such point, and the partial
isotopy fixes it. This is *relative Gray stability*: if the contact hyperplanes of the family agree
along a set $`K` of points, a partial contactomorphism from $`\ker \alpha_s` to $`\ker \alpha_t`
fixing $`K` is defined on an open neighbourhood of $`K`
({forward}`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul`). Neither $`K` nor $`M`
need be compact.

The Gray vector field only depends on the contact hyperplanes: if $`\alpha'_t` has the same kernel
as $`\alpha_t` for all times near $`t_0`, so that locally $`\alpha'_t = f_t \alpha_t` for a
nowhere-zero function $`f` of either sign, the two families have the same Gray vector field at
$`t_0` ({forward}`TauCeti.SmoothForm.grayVectorField_eq_of_kerDistribution_eq`). It is also natural
under smooth maps $`f` with bijective differentials, such as inclusions of open sets: $`f` carries
the Gray vector field of $`f^* \alpha_t` to that of $`\alpha_t`
({forward}`TauCeti.SmoothForm.mfderiv_grayVectorField_mpullback_prodMap`). Together these let local
Gray vector fields glue for a family of contact structures that has no global defining forms
({module -checked}`TauCeti.Geometry.Contact.Gray.Distribution`).

## Main definitions

* {forward}`TauCeti.SmoothForm.grayVectorField`: the Gray vector field of a family of one-forms.
* {forward}`TauCeti.SmoothForm.grayPartialDiffeomorph`: its time-dependent flow from time $`s` to
  time $`t`, as a partial diffeomorphism.
* {forward}`TauCeti.SmoothForm.grayDiffeomorph`: on a compact manifold, its time-dependent flow from
  time $`s` to time $`t`, as a diffeomorphism.

## Main results

* {forward}`TauCeti.SmoothForm.eq_grayVectorField_iff`: the Gray vector field is characterized by
  the horizontal contact-Moser equation.
* {forward}`TauCeti.SmoothForm.mlieDerivForm_grayVectorField_add`: Gray's equation.
* {forward}`TauCeti.SmoothForm.mpullback_prodMk_mlieDerivForm_add_mlieDerivForm_grayVectorField`:
  Gray's equation at a single time, as the identity of forms that Moser's principle for families of
  forms consumes.
* {forward}`TauCeti.SmoothForm.contMDiff_grayVectorField`: the Gray vector field is jointly smooth.
* {forward}`TauCeti.SmoothForm.grayVectorField_eq_zero`: the Gray vector field vanishes at points
  where the contact hyperplane is stationary near the given time;
  {forward}`TauCeti.SmoothForm.grayVectorField_eq_zero_of_nhdsWithin` only asks for stationarity at
  the times of a set near the given time, such as an interval ending there.
* {forward}`TauCeti.SmoothForm.grayVectorField_eq_of_kerDistribution_eq`: families with the same
  kernels have the same Gray vector field.
* {forward}`TauCeti.SmoothForm.mfderiv_grayVectorField_mpullback_prodMap`: naturality under maps
  with bijective differentials.
* {forward}`TauCeti.SmoothForm.mpullback_grayPartialDiffeomorph_apply`: Gray's stability theorem on
  the domain of the flow,
  $`\varphi_{s,t}^* \alpha_t = \exp\left(\int_s^t \mu_u \circ \varphi_{s,u} \, du\right) \alpha_s`.
* {forward}`TauCeti.SmoothForm.mpullback_timeDependentFlowOf_apply_eq_exp_integral_grayRate_smul`:
  the same along a trajectory for a family whose slices are contact forms only on an interval of
  times, and {forward}`TauCeti.SmoothForm.mfderiv_timeDependentFlowOf_mem_kerDistribution_iff`:
  there the flow carries $`\ker \alpha_s` to $`\ker \alpha_t`. Local defining forms of contact
  structures are of this kind ({module -checked}`TauCeti.Geometry.Contact.Gray.Relative`).
* {forward}`TauCeti.SmoothForm.mem_grayPartialDiffeomorph_source`,
  {forward}`TauCeti.SmoothForm.mem_grayPartialDiffeomorph_target`,
  {forward}`TauCeti.SmoothForm.grayPartialDiffeomorph_apply_eq_self`: the partial isotopy is defined
  at, and fixes, the points at which the contact hyperplane is stationary.
* {forward}`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul`: relative Gray stability
  near a set of points with stationary contact hyperplanes.
* {forward}`TauCeti.SmoothForm.mpullback_grayDiffeomorph_apply`: Gray's stability theorem on a
  compact manifold, in the explicit form
  $`\varphi_{s,t}^* \alpha_t = \exp\left(\int_s^t \mu_u \circ \varphi_{s,u} \, du\right) \alpha_s`.
* {forward}`TauCeti.SmoothForm.preservesCoorientation_grayDiffeomorph`,
  {forward}`TauCeti.SmoothForm.isContactomorphism_grayDiffeomorph`: the flow maps are
  coorientation-preserving contactomorphisms.
* {forward}`TauCeti.SmoothForm.contMDiff_grayDiffeomorph`: they form a smooth isotopy, jointly
  smooth in both times and the point.
* {forward}`TauCeti.SmoothForm.grayDiffeomorph_apply_eq_self`: the isotopy fixes the points at which
  the contact hyperplane is stationary.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Theorem 2.2.2 (Gray stability) and its proof.
* J. W. Gray, _Some global properties of contact structures_, Ann. of Math. 69 (1959), 421–450.
-/

public section

noncomputable section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### The Gray vector field -/

variable (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)

/-- The *Gray vector field* of a smooth family of one-forms $`\alpha_t = \iota_t^* \alpha` on
{lean}`M`, represented by a one-form {lean}`α` on $`\mathbb{R} \times M`. At time {lean}`t` it is
the horizontal contact-Moser vector field of $`\alpha_t` and of the velocity $`\partial_t \alpha_t`:
when $`\alpha_t` is a contact form, this is the unique vector field $`Y_t` with $`\alpha_t(Y_t) = 0`
and $`(\iota_{Y_t} d\alpha_t + \partial_t \alpha_t)|_{\ker \alpha_t} = 0`
({forward}`TauCeti.SmoothForm.eq_grayVectorField_iff`). -/
def grayVectorField (t : ℝ) (x : M) : TangentSpace I x :=
  (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).contactMoserVectorField
    (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv) x

/-- The Gray vector field is the contact-Moser vector field of the slice and its velocity. -/
theorem grayVectorField_def (t : ℝ) (x : M) :
    α.grayVectorField t x =
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).contactMoserVectorField
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv) x :=
  (rfl)

/-- The *Gray rate* $`\mu_t = (\partial_t \alpha_t)(R_{\alpha_t})` of a smooth family of one-forms
$`\alpha_t = \iota_t^* \alpha`, as a function of time and point. When every $`\alpha_t` is a contact
form, it is the coefficient in Gray's equation
$`L_{Y_t} \alpha_t + \partial_t \alpha_t = \mu_t \alpha_t`
({forward}`TauCeti.SmoothForm.mlieDerivForm_grayVectorField_add`), and the flow of the Gray vector
field rescales $`\alpha_t` by the exponential of its integral
({forward}`TauCeti.SmoothForm.mpullback_grayDiffeomorph_apply`). -/
def grayRate (p : ℝ × M) : ℝ :=
  (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv).val p.2
    ![(mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField p.2]

/-- The Gray rate is the velocity of the slices evaluated on the Reeb field. -/
theorem grayRate_def (t : ℝ) (x : M) :
    α.grayRate (t, x) =
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv).val x
        ![(mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField x] :=
  (rfl)

variable {α} [FiniteDimensional ℝ E]

section Slice

variable {t : ℝ}
  (hc : (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
include hc

/-- The Gray vector field is horizontal: $`\alpha_t(Y_t) = 0` whenever the slice $`\alpha_t` is a
contact form. -/
theorem apply_grayVectorField (x : M) :
    (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x
      ![α.grayVectorField t x] = 0 :=
  hc.apply_contactMoserVectorField _ x

/-- *The Gray vector field is characterized by the horizontal contact-Moser equation*: if the slice
$`\alpha_t` is a contact form, a tangent vector is the value of the Gray vector field at time
{lean}`t` exactly when it lies in $`\ker \alpha_t` and
$`(\iota_v d\alpha_t + \partial_t \alpha_t)|_{\ker \alpha_t} = 0`. -/
theorem eq_grayVectorField_iff {x : M} {v : TangentSpace I x} :
    v = α.grayVectorField t x ↔
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x ![v] = 0 ∧
        ∀ w ∈ (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x,
          mextDeriv (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x ![v, w] +
            (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv).val x ![w] =
              0 :=
  hc.eq_contactMoserVectorField_iff

/-- *Gray's equation*: if the slice $`\alpha_t` is a contact form, then
$`L_{Y_t} \alpha_t + \partial_t \alpha_t = \mu_t \alpha_t`, where
$`\mu_t = (\partial_t \alpha_t)(R_{\alpha_t})` is the Gray rate, evaluated on a tangent vector. -/
theorem mlieDerivForm_grayVectorField_add (x : M) (v : TangentSpace I x) :
    mlieDerivForm (α.grayVectorField t)
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x ![v] +
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv).val x ![v] =
        α.grayRate (t, x) *
          (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x ![v] :=
  hc.mlieDerivForm_contactMoserVectorField_add _ x v

/-- *Gray's equation* as an identity of forms on {lean}`M` at time {lean}`t`: if the slice
$`\alpha_t` is a contact form, the rate $`\iota_t^* L_{\partial_t} \alpha + L_{Y_t} \alpha_t` of the
family $`\alpha_t` along the Gray vector field is $`\mu_t \alpha_t`. This is the hypothesis of
Moser's principle for families of forms, which turns it into the rescaling of the slices by the flow
of the Gray vector field. -/
theorem mpullback_prodMk_mlieDerivForm_add_mlieDerivForm_grayVectorField :
    TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α.val) +
      mlieDerivForm (α.grayVectorField t) (TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) α.val) =
    fun y ↦ α.grayRate (t, y) • TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) α.val y := by
  funext y
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  have h := mlieDerivForm_grayVectorField_add hc y (v 0)
  rw [hv]
  simp only [coe_mpullback, coe_timeDeriv, Pi.add_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul] at h ⊢
  rw [add_comm, h]

/-- *The Gray vector field vanishes where the hyperplane is stationary within a set of times.* If
$`\alpha_t` is a contact form and the hyperplane $`\ker \alpha_u` at {lean}`x` is the same for all
times $`u` of a set {lean}`S` near {lean}`t`, at which {lean}`S` has unique derivatives (for
instance an interval $`[a, b]` with $`a < b` containing {lean}`t`), then $`Y_t(x) = 0`: the velocity
$`\partial_t \alpha_t`, a derivative within {lean}`S`, annihilates the hyperplane at {lean}`x`,
which the contact-Moser field then ignores. -/
theorem grayVectorField_eq_zero_of_nhdsWithin [I.Boundaryless] {x : M} {S : Set ℝ}
    (hS : UniqueDiffWithinAt ℝ S t)
    (hx : ∀ᶠ u in 𝓝[S] t,
      (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x) :
    α.grayVectorField t x = 0 := by
  rw [grayVectorField_def, hc.contactMoserVectorField_eq_zero_iff]
  intro w hw
  -- The vector `w` stays in the hyperplane at the times of `S` near `t`, so `u ↦ α_u(w)` vanishes
  -- there, and its derivative `(∂_t α_t)(w)` within `S` is zero.
  have hd := (ContinuousAlternatingMap.apply ℝ E ℝ ![w]).hasFDerivAt.comp_hasDerivAt t
    (α.hasDerivAt_mpullback_prodMk_timeDeriv t x)
  have hfun : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝[S] t] (⇑(ContinuousAlternatingMap.apply ℝ E ℝ ![w]) ∘ fun u ↦
      (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x) := by
    filter_upwards [hx] with u hu
    exact (ContinuousAlternatingMap.apply_apply.trans
      (mem_kerDistribution.1 (by rw [hu]; exact hw))).symm
  -- `ContinuousAlternatingMap.apply_apply` evaluates the left side, read in the fibre
  -- `Trivial M ℝ x`, which is `ℝ`.
  have h0 : (⇑(ContinuousAlternatingMap.apply ℝ E ℝ ![w]) ∘ fun u ↦
      (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x) t = 0 :=
    ContinuousAlternatingMap.apply_apply.trans (mem_kerDistribution.1 hw)
  exact hS.eq_deriv _ hd.hasDerivWithinAt
    ((hasDerivWithinAt_const t S (0 : ℝ)).congr_of_eventuallyEq hfun.symm h0)

/-- *The Gray vector field vanishes where the contact hyperplane is stationary.* If the slice
$`\alpha_t` is a contact form and the hyperplane $`\ker \alpha_u` at {lean}`x` is the same for all
times $`u` near {lean}`t`, then $`Y_t(x) = 0`: the velocity $`\partial_t \alpha_t` annihilates the
hyperplane at {lean}`x`, which the contact-Moser field then ignores. -/
theorem grayVectorField_eq_zero [I.Boundaryless] {x : M}
    (hx : ∀ᶠ u in 𝓝 t,
      (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x) :
    α.grayVectorField t x = 0 :=
  grayVectorField_eq_zero_of_nhdsWithin hc uniqueDiffWithinAt_univ (by rwa [nhdsWithin_univ])

end Slice

/-! ### Naturality and change of defining family -/

section Naturality

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [I.Boundaryless] [I'.Boundaryless]

/-- *Naturality of the Gray vector field.* Let $`f : M \to M'` be a smooth map whose differentials
are bijective, such as a local diffeomorphism or the inclusion of an open subset, and let
$`\alpha_t` be a family of one-forms on {lean}`M'` whose slice at time {lean}`t` is a contact form.
Then {lean}`f` carries the Gray vector field of the pulled-back family $`f^* \alpha_t` at time
{lean}`t` to the Gray vector field of $`\alpha_t`. -/
theorem mfderiv_grayVectorField_mpullback_prodMap
    (α : SmoothForm (𝓘(ℝ, ℝ).prod I') (ℝ × M') ℝ 1) {t : ℝ}
    (hc : (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    (f : M → M') (hf : ContMDiff I I' ∞ f) (hdf : ∀ x, Function.Bijective (mfderiv I I' f x))
    (x : M) :
    mfderiv I I' f x
        ((mpullback (Prod.map id f) (contMDiff_id.prodMap hf) α).grayVectorField t x) =
      α.grayVectorField t (f x) := by
  have : FiniteDimensional ℝ E' := LinearEquiv.finiteDimensional
    (LinearEquiv.ofBijective (mfderiv I I' f x).toLinearMap (hdf x) :
      TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (f x))
  have hc' : (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
      (mpullback (Prod.map id f) (contMDiff_id.prodMap hf) α)).IsContactForm := by
    rw [mpullback_prodMk_mpullback_prodMap f hf]
    exact hc.mpullback f hf hdf
  obtain ⟨h₁, h₂⟩ := (eq_grayVectorField_iff hc' (x := x)).1 rfl
  refine (eq_grayVectorField_iff hc).2 ⟨?_, fun w hw ↦ ?_⟩
  · rwa [mpullback_prodMk_mpullback_prodMap f hf, mpullback_apply_one] at h₁
  · obtain ⟨w', rfl⟩ := (hdf x).2 w
    have hw' : w' ∈ (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (mpullback (Prod.map id f) (contMDiff_id.prodMap hf) α)).kerDistribution x := by
      rw [mem_kerDistribution, mpullback_prodMk_mpullback_prodMap f hf, mpullback_apply_one]
      exact mem_kerDistribution.1 hw
    have h := h₂ w' hw'
    rwa [mpullback_prodMk_mpullback_prodMap f hf, mextDeriv_mpullback_apply_two,
      mpullback_prodMk_timeDeriv_mpullback_prodMap f hf, mpullback_apply_one] at h

omit [I'.Boundaryless] in
/-- *The Gray vector field depends only on the contact structures.* Let $`\alpha_t` and $`\alpha'_t`
be smooth families of one-forms on {lean}`M` such that, for all times near {lean}`t₀`, the forms
$`\alpha_t` are contact forms and $`\alpha'_t` has the same kernel as $`\alpha_t` at every point.
Then the two families have the same Gray vector field at time {lean}`t₀`. Locally
$`\alpha'_t = f_t \alpha_t` for a nowhere-zero function $`f`, which may be negative, and the
horizontal contact-Moser equation only sees the contact hyperplanes. -/
theorem grayVectorField_eq_of_kerDistribution_eq
    {α α' : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1} {t₀ : ℝ}
    (hc : ∀ᶠ t in 𝓝 t₀,
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    (hker : ∀ᶠ t in 𝓝 t₀, ∀ x,
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α').kerDistribution x =
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x) :
    α'.grayVectorField t₀ = α.grayVectorField t₀ := by
  -- The multiplier `f_t = α'_t(R_(α_t))`, jointly smooth in time and point.
  set f : ℝ × M → ℝ := fun p ↦
    (mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α').val p.2
      ![(mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField p.2]
  have hprop : ∀ᶠ t in 𝓝 t₀, ∀ x,
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α').val x =
        f (t, x) • (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x := by
    filter_upwards [hc, hker] with t ht hk x
    exact apply_eq_smul_of_kerDistribution_le (hk x).ge (ht.apply_reebVectorField x)
  have hfs (x : M) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ f (t₀, x) :=
    contMDiffAt_apply_reebVectorField_mpullback_prodMk α α'
      ((continuous_fst.continuousAt.eventually hc).mono fun q hq ↦
        isContactForm_iff_forall_isContactFormAt.1 hq q.2)
  have hf₀ : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ f (t₀, x)) := fun x ↦
    ((hfs x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).of_le (by simp)
  have hne (x : M) : f (t₀, x) ≠ 0 := by
    intro h0
    have hmem : (mpullback (Prod.mk t₀) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField
        x ∈
          (mpullback (Prod.mk t₀) (contMDiff_const.prodMk contMDiff_id) α').kerDistribution x := by
      rw [mem_kerDistribution, hprop.self_of_nhds x, h0, zero_smul,
        FunLike.coe_zero, Pi.zero_apply]
    rw [hker.self_of_nhds x, mem_kerDistribution, hc.self_of_nhds.apply_reebVectorField] at hmem
    exact one_ne_zero hmem
  -- The time derivative of `α'_t = f_t α_t` is `f_t ∂_t α_t + (∂_t f_t) α_t`.
  have hβ (x : M) :
      (mpullback (Prod.mk t₀) (contMDiff_const.prodMk contMDiff_id) α'.timeDeriv).val x =
        f (t₀, x) •
            (mpullback (Prod.mk t₀) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv).val x +
          deriv (fun u ↦ f (u, x)) t₀ •
            (mpullback (Prod.mk t₀) (contMDiff_const.prodMk contMDiff_id) α).val x := by
    have hd : DifferentiableAt ℝ (fun u ↦ f (u, x)) t₀ :=
      mdifferentiableAt_iff_differentiableAt.1 (((hfs x).comp t₀
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp))
    refine (α'.hasDerivAt_mpullback_prodMk_timeDeriv t₀ x).unique ?_
    refine (hd.hasDerivAt.smul
      (α.hasDerivAt_mpullback_prodMk_timeDeriv t₀ x)).congr_of_eventuallyEq ?_
    filter_upwards [hprop] with u hu
    exact hu x
  funext x
  rw [grayVectorField_def, grayVectorField_def,
    hc.self_of_nhds.contactMoserVectorField_of_eq_smul hf₀ hne hprop.self_of_nhds hβ]

end Naturality

/-- The Gray rate $`\mu_t = (\partial_t \alpha_t)(R_{\alpha_t})` is smooth at every point $`(t, x)`
such that the slices $`\alpha_u` are contact forms for all times $`u` near $`t`. -/
theorem contMDiffAt_grayRate {p : ℝ × M}
    (hc : ∀ᶠ t in 𝓝 p.1,
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ α.grayRate p :=
  contMDiffAt_apply_reebVectorField_mpullback_prodMk α α.timeDeriv
    ((continuous_fst.continuousAt.eventually hc).mono fun q hq ↦
      isContactForm_iff_forall_isContactFormAt.1 hq q.2)

variable (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
include hc

/-- The Gray vector field of a smooth family of contact forms depends smoothly on time and point:
$`(t, x) \mapsto (x, Y_t(x))` is smooth into the tangent bundle. -/
theorem contMDiff_grayVectorField :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, α.grayVectorField p.1 p.2⟩ : TangentBundle I M)) :=
  contMDiff_contactMoserVectorField_mpullback_prodMk α α.timeDeriv hc

/-- The Gray rate $`\mu_t = (\partial_t \alpha_t)(R_{\alpha_t})` of a smooth family of contact forms
depends smoothly on time and point. -/
theorem contMDiff_grayRate : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ α.grayRate := fun _ ↦
  contMDiffAt_grayRate (.of_forall hc)

/-- The Gray vector field of a smooth family of contact forms vanishes at every time at a point
where the contact hyperplane $`\ker \alpha_u` is the same for all times {lean}`u`. -/
theorem grayVectorField_eq_zero_of_kerDistribution_eq [I.Boundaryless] {x : M} {t₀ : ℝ}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
      (mpullback (Prod.mk t₀) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x)
    (u : ℝ) : α.grayVectorField u x = 0 :=
  grayVectorField_eq_zero (hc u) (.of_forall fun v ↦ (hx v).trans (hx u).symm)

/-! ### Relative Gray stability -/

section Relative

variable [I.Boundaryless] [T2Space M]

/-- *Gray's partial isotopy.* The time-dependent flow of the Gray vector field of a smooth family of
contact forms, from time {lean}`s` to time {lean}`t`, as a smooth partial diffeomorphism of
{lean}`M`. Its source is the open set of points from which the flow is defined from time {lean}`s`
up to time {lean}`t`, and its inverse is the flow from {lean}`t` back to {lean}`s`. It contains
every point at which the contact hyperplane does not move
({forward}`TauCeti.SmoothForm.mem_grayPartialDiffeomorph_source`), and it pulls $`\alpha_t` back to
a positive multiple of $`\alpha_s` on its source
({forward}`TauCeti.SmoothForm.mpullback_grayPartialDiffeomorph_apply`). No compactness is needed. -/
def grayPartialDiffeomorph (s t : ℝ) : PartialDiffeomorph I I M M ∞ :=
  timeDependentFlowPartialDiffeomorph le_top (contMDiff_grayVectorField hc) s t

/-- Gray's partial isotopy is the time-dependent flow of the Gray vector field. -/
@[simp]
theorem grayPartialDiffeomorph_apply (s t : ℝ) (x : M) :
    grayPartialDiffeomorph hc s t x = timeDependentFlowOf α.grayVectorField s t x :=
  timeDependentFlowPartialDiffeomorph_apply _ _ s t x

/-- As a function, Gray's partial isotopy is the time-dependent flow of the Gray vector field. -/
theorem coe_grayPartialDiffeomorph (s t : ℝ) :
    ⇑(grayPartialDiffeomorph hc s t) = timeDependentFlowOf α.grayVectorField s t :=
  funext (grayPartialDiffeomorph_apply hc s t)

/-- The inverse of Gray's partial isotopy from {lean}`s` to {lean}`t` is the time-dependent flow of
the Gray vector field from {lean}`t` to {lean}`s`. -/
@[simp]
theorem grayPartialDiffeomorph_symm_apply (s t : ℝ) (x : M) :
    (grayPartialDiffeomorph hc s t).toPartialEquiv.symm x =
      timeDependentFlowOf α.grayVectorField t s x :=
  timeDependentFlowPartialDiffeomorph_symm_apply _ _ s t x

/-- A point lies in the source of Gray's partial isotopy from {lean}`s` to {lean}`t` exactly when
the flow of the Gray vector field from $`(s, x)` is defined up to time {lean}`t`. -/
@[simp]
theorem mem_grayPartialDiffeomorph_source_iff {s t : ℝ} {x : M} :
    x ∈ (grayPartialDiffeomorph hc s t).source ↔
      ((s, t), x) ∈ timeDependentFlowDomain α.grayVectorField :=
  mem_timeDependentFlowPartialDiffeomorph_source_iff _ _

/-- A point lies in the target of Gray's partial isotopy from {lean}`s` to {lean}`t` exactly when
the flow of the Gray vector field from $`(t, x)` is defined back to time {lean}`s`. -/
@[simp]
theorem mem_grayPartialDiffeomorph_target_iff {s t : ℝ} {x : M} :
    x ∈ (grayPartialDiffeomorph hc s t).target ↔
      ((t, s), x) ∈ timeDependentFlowDomain α.grayVectorField :=
  mem_timeDependentFlowPartialDiffeomorph_target_iff _ _

/-- Gray's partial isotopy depends smoothly on the final time and the point, on the open set of
pairs $`(t, x)` for which the flow from $`(s, x)` is defined up to time $`t`. -/
theorem contMDiffOn_grayPartialDiffeomorph (s : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ grayPartialDiffeomorph hc s p.1 p.2)
      {p | ((s, p.1), p.2) ∈ timeDependentFlowDomain α.grayVectorField} := by
  simp only [grayPartialDiffeomorph_apply]
  exact (contMDiffOn_timeDependentFlowOf le_top (contMDiff_grayVectorField hc)).comp
    (((contMDiff_const (c := s)).prodMk contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun _ hp ↦ hp

/-- *Gray's stability theorem along the domain of the flow.* On the source of Gray's partial isotopy
$`\varphi_{s,t}`, the flow of the Gray vector field of a smooth family of contact forms $`\alpha_t`
rescales the forms:
$`\varphi_{s,t}^* \alpha_t = \exp\left(\int_s^t \mu_u \circ \varphi_{s,u} \, du\right) \alpha_s`,
where $`\mu_u = (\partial_t \alpha_u)(R_{\alpha_u})`. -/
theorem mpullback_grayPartialDiffeomorph_apply {s t : ℝ} {x : M}
    (hx : x ∈ (grayPartialDiffeomorph hc s t).source) :
    TauCeti.mpullback I I (grayPartialDiffeomorph hc s t)
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x =
      Real.exp (∫ u in s..t, α.grayRate (u, grayPartialDiffeomorph hc s u x)) •
        (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val x := by
  have h := mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_exp_integral_smul_of_mem
    ((contMDiff_grayVectorField hc).of_le (by simp)) Set.ordConnected_univ
    (contMDiff_grayRate hc).continuous.continuousOn (α.contMDiff.of_le (by simp))
    (fun t _ ↦ mpullback_prodMk_mlieDerivForm_add_mlieDerivForm_grayVectorField (hc t))
    (Set.mem_univ s) (Set.mem_univ t) ((mem_grayPartialDiffeomorph_source_iff hc).1 hx)
  simpa only [coe_mpullback, coe_grayPartialDiffeomorph] using h

omit hc in
/-- *Gray's stability theorem on an interval of times, along a trajectory.* Let $`\alpha_t` be a
smooth family of one-forms whose slices are contact forms at the times of an open interval
{lean}`T`, and let {lean}`Z` be a jointly $`C^2` time-dependent vector field which is the Gray
vector field of {lean}`α` at the times of {lean}`T`. If the flow $`\varphi` of {lean}`Z` runs from
$`(s, x)` up to time {lean}`t`, with $`s, t \in T`, then it rescales the forms:
$`(\varphi_{s,t}^* \alpha_t)_x = \exp\left(\int_s^t \mu_u(\varphi_{s,u}(x)) \, du\right) (\alpha_s)_x`,
where $`\mu_u = (\partial_t \alpha_u)(R_{\alpha_u})` is the Gray rate. -/
theorem mpullback_timeDependentFlowOf_apply_eq_exp_integral_grayRate_smul {T : Set ℝ}
    {Z : ℝ → (x : M) → TangentSpace I x} (hT : IsOpen T) (hTc : T.OrdConnected)
    (hc : ∀ t ∈ T, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    (hZ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, Z p.1 p.2⟩ : TangentBundle I M)))
    (hZα : ∀ t ∈ T, Z t = α.grayVectorField t) {s t : ℝ} {x : M} (hs : s ∈ T) (ht : t ∈ T)
    (h : ((s, t), x) ∈ timeDependentFlowDomain Z) :
    TauCeti.mpullback I I (timeDependentFlowOf Z s t)
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x =
      Real.exp (∫ u in s..t, α.grayRate (u, timeDependentFlowOf Z s u x)) •
        (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val x := by
  -- The Gray rate is continuous at the times of `T`, where the slices are contact forms.
  have hg : ContinuousOn α.grayRate (T ×ˢ Set.univ) := fun p hp ↦
    (contMDiffAt_grayRate (eventually_of_mem (hT.mem_nhds hp.1) hc)).continuousAt.continuousWithinAt
  have h' := mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_exp_integral_smul_of_mem hZ
    hTc hg (α.contMDiff.of_le (by simp)) (fun u hu ↦ by
      rw [hZα u hu]
      exact mpullback_prodMk_mlieDerivForm_add_mlieDerivForm_grayVectorField (hc u hu)) hs ht h
  simpa only [coe_mpullback] using h'

omit hc in
/-- *The flow of the Gray vector field carries the kernels of a family of contact forms into each
other, on an interval of times.* Under the hypotheses of
{name}`TauCeti.SmoothForm.mpullback_timeDependentFlowOf_apply_eq_exp_integral_grayRate_smul`, the
differential of the flow from {lean}`s` to {lean}`t` at {lean}`x` maps a tangent vector into
$`\ker \alpha_t` exactly when the vector lies in $`\ker \alpha_s`. -/
theorem mfderiv_timeDependentFlowOf_mem_kerDistribution_iff {T : Set ℝ}
    {Z : ℝ → (x : M) → TangentSpace I x} (hT : IsOpen T) (hTc : T.OrdConnected)
    (hc : ∀ t ∈ T, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    (hZ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, Z p.1 p.2⟩ : TangentBundle I M)))
    (hZα : ∀ t ∈ T, Z t = α.grayVectorField t) {s t : ℝ} {x : M} (hs : s ∈ T) (ht : t ∈ T)
    (h : ((s, t), x) ∈ timeDependentFlowDomain Z) {v : TangentSpace I x} :
    mfderiv I I (timeDependentFlowOf Z s t) x v ∈
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution
          (timeDependentFlowOf Z s t x) ↔
      v ∈ (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x := by
  have h₁ := congrArg (· ![v])
    (mpullback_timeDependentFlowOf_apply_eq_exp_integral_grayRate_smul hT hTc hc hZ hZα hs ht h)
  rw [TauCeti.mpullback_apply, _root_.smul_apply, smul_eq_mul] at h₁
  rw [mem_kerDistribution, mem_kerDistribution]
  -- The two evaluations differ by the positive factor `exp (∫ₛᵗ μ_u ∘ φ_{s,u} du)`.
  have hv : (fun i ↦ mfderiv I I (timeDependentFlowOf Z s t) x (![v] i)) =
      ![mfderiv I I (timeDependentFlowOf Z s t) x v] := by
    ext i
    fin_cases i
    rfl
  rw [hv] at h₁
  rw [h₁, mul_eq_zero, or_iff_right (Real.exp_pos _).ne']

/-- A point at which the contact hyperplane $`\ker \alpha_t` is the same for all times lies in the
source of Gray's partial isotopy between any two times: the Gray vector field vanishes there, so the
constant trajectory is defined for all times. -/
theorem mem_grayPartialDiffeomorph_source {x : M}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x)
    (s t : ℝ) : x ∈ (grayPartialDiffeomorph hc s t).source :=
  (mem_grayPartialDiffeomorph_source_iff hc).2
    (mem_timeDependentFlowDomain_of_forall_eq_zero
      (grayVectorField_eq_zero_of_kerDistribution_eq hc hx) s t)

/-- A point at which the contact hyperplane $`\ker \alpha_t` is the same for all times lies in the
target of Gray's partial isotopy between any two times. -/
theorem mem_grayPartialDiffeomorph_target {x : M}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x)
    (s t : ℝ) : x ∈ (grayPartialDiffeomorph hc s t).target :=
  (mem_grayPartialDiffeomorph_target_iff hc).2
    (mem_timeDependentFlowDomain_of_forall_eq_zero
      (grayVectorField_eq_zero_of_kerDistribution_eq hc hx) t s)

/-- Gray's partial isotopy fixes every point at which the contact hyperplane $`\ker \alpha_t` is the
same for all times. -/
theorem grayPartialDiffeomorph_apply_eq_self {x : M}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x)
    (s t : ℝ) : grayPartialDiffeomorph hc s t x = x := by
  rw [grayPartialDiffeomorph_apply]
  exact timeDependentFlowOf_eq_self_of_forall_eq_zero
    ((contMDiff_grayVectorField hc).of_le (by simp))
    (grayVectorField_eq_zero_of_kerDistribution_eq hc hx) s t

/-- *Relative Gray stability.* Let $`\alpha_t` be a smooth family of contact forms on a boundaryless
manifold, and let {lean}`K` be a set of points at each of which the contact hyperplane
$`\ker \alpha_t` is the same for all times. Then for all times {lean}`s` and {lean}`t` there is a
smooth partial diffeomorphism $`\varphi` of {lean}`M`, whose source and target are open
neighbourhoods of {lean}`K`, which fixes every point of {lean}`K` and pulls $`\alpha_t` back to a
positive multiple of $`\alpha_s` on its source. It is Gray's partial isotopy
{name}`TauCeti.SmoothForm.grayPartialDiffeomorph`, so as a function it is the time-dependent flow of
the Gray vector field from {lean}`s` to {lean}`t`. Neither {lean}`K` nor {lean}`M` need be compact,
and {lean}`K` need not be closed. -/
theorem exists_partialDiffeomorph_mpullback_eq_smul {K : Set M}
    (hK : ∀ x ∈ K, ∀ u,
      (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
        (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x)
    (s t : ℝ) :
    ∃ φ : PartialDiffeomorph I I M M ∞, K ⊆ φ.source ∧ K ⊆ φ.target ∧ (∀ x ∈ K, φ x = x) ∧
      (∀ x ∈ φ.source, ∃ g : ℝ, 0 < g ∧
        TauCeti.mpullback I I φ
            (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x =
          g • (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val x) ∧
      ⇑φ = timeDependentFlowOf α.grayVectorField s t :=
  ⟨grayPartialDiffeomorph hc s t, fun x hx ↦ mem_grayPartialDiffeomorph_source hc (hK x hx) s t,
    fun x hx ↦ mem_grayPartialDiffeomorph_target hc (hK x hx) s t,
    fun x hx ↦ grayPartialDiffeomorph_apply_eq_self hc (hK x hx) s t,
    fun _ hx ↦ ⟨_, Real.exp_pos _, mpullback_grayPartialDiffeomorph_apply hc hx⟩,
    coe_grayPartialDiffeomorph hc s t⟩

end Relative

/-! ### Gray's stability theorem on compact manifolds -/

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- On a compact manifold, the Gray vector field has a complete suspension: its time-dependent flow
is defined for all times. -/
theorem isCompleteVectorField_timeDependentSuspensionField_grayVectorField :
    IsCompleteVectorField (timeDependentSuspensionField α.grayVectorField) :=
  isCompleteVectorField_timeDependentSuspensionField_of_compactSpace
    ((contMDiff_grayVectorField hc).of_le (by simp))

/-- *Gray's isotopy.* On a compact manifold without boundary, the time-dependent flow of the
Gray vector field of a smooth family of contact forms, from time {lean}`s` to time {lean}`t`, as a
diffeomorphism. It pulls $`\alpha_t` back to a positive multiple of $`\alpha_s`
({forward}`TauCeti.SmoothForm.mpullback_grayDiffeomorph_apply`). -/
def grayDiffeomorph (s t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  timeDependentFlowDiffeomorph (isCompleteVectorField_timeDependentSuspensionField_grayVectorField
    hc) le_top (contMDiff_grayVectorField hc) s t

/-- Gray's isotopy is the time-dependent flow of the Gray vector field. -/
theorem grayDiffeomorph_apply (s t : ℝ) (x : M) :
    grayDiffeomorph hc s t x = timeDependentFlowOf α.grayVectorField s t x :=
  timeDependentFlowDiffeomorph_apply _ _ _ s t x

/-- The inverse of Gray's isotopy from {lean}`s` to {lean}`t` is Gray's isotopy from {lean}`t` to
{lean}`s`. -/
@[simp]
theorem grayDiffeomorph_symm_apply (s t : ℝ) (x : M) :
    (grayDiffeomorph hc s t).symm x = grayDiffeomorph hc t s x :=
  (timeDependentFlowDiffeomorph_symm_apply _ _ _ s t x).trans (grayDiffeomorph_apply hc t s x).symm

/-- Gray's isotopy from a time to itself is the identity. -/
@[simp]
theorem grayDiffeomorph_self (s : ℝ) (x : M) : grayDiffeomorph hc s s x = x := by
  rw [grayDiffeomorph_apply, timeDependentFlowOf_self]

/-- Gray's isotopy composes: flowing from {lean}`r` to {lean}`s` and then from {lean}`s` to
{lean}`t` is flowing from {lean}`r` to {lean}`t`. -/
@[simp]
theorem grayDiffeomorph_grayDiffeomorph (r s t : ℝ) (x : M) :
    grayDiffeomorph hc s t (grayDiffeomorph hc r s x) = grayDiffeomorph hc r t x := by
  simp only [grayDiffeomorph_apply]
  exact timeDependentFlowOf_trans
    (isCompleteVectorField_timeDependentSuspensionField_grayVectorField hc)
    ((contMDiff_grayVectorField hc).of_le (by simp)) r s t x

/-- Gray's isotopy depends smoothly on the initial time, the final time and the point. -/
theorem contMDiff_grayDiffeomorph :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
      (fun p : (ℝ × ℝ) × M ↦ grayDiffeomorph hc p.1.1 p.1.2 p.2) := by
  simp only [grayDiffeomorph_apply]
  exact contMDiff_timeDependentFlowOf
    (isCompleteVectorField_timeDependentSuspensionField_grayVectorField hc) le_top
    (contMDiff_grayVectorField hc)

/-- *Gray's stability theorem.* On a compact manifold without boundary, the time-dependent flow
$`\varphi_{s,t}` of the Gray vector field of a smooth family of contact forms $`\alpha_t` rescales
the forms:
$`\varphi_{s,t}^* \alpha_t = \exp\left(\int_s^t \mu_u \circ \varphi_{s,u} \, du\right) \alpha_s`,
where $`\mu_u = (\partial_t \alpha_u)(R_{\alpha_u})`. -/
theorem mpullback_grayDiffeomorph_apply (s t : ℝ) (x : M) :
    (mpullback (grayDiffeomorph hc s t) (grayDiffeomorph hc s t).contMDiff
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α)).val x =
      Real.exp (∫ u in s..t, α.grayRate (u, grayDiffeomorph hc s u x)) •
        (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val x := by
  have h := mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_exp_integral_smul
    ((contMDiff_grayVectorField hc).of_le (by simp))
    (isCompleteVectorField_timeDependentSuspensionField_grayVectorField hc)
    (contMDiff_grayRate hc).continuous (α.contMDiff.of_le (by simp))
    (fun t ↦ mpullback_prodMk_mlieDerivForm_add_mlieDerivForm_grayVectorField (hc t)) s t x
  have hφ : ⇑(grayDiffeomorph hc s t) = timeDependentFlowOf α.grayVectorField s t :=
    funext (grayDiffeomorph_apply hc s t)
  simpa only [coe_mpullback, grayDiffeomorph_apply, hφ] using h

/-- *Gray's stability theorem*, coorientation form: Gray's isotopy from {lean}`s` to {lean}`t` is a
contactomorphism from $`\ker \alpha_s` to $`\ker \alpha_t` carrying the coorientation given by
$`\alpha_s` to that given by $`\alpha_t`. -/
theorem preservesCoorientation_grayDiffeomorph (s t : ℝ) :
    (grayDiffeomorph hc s t).PreservesCoorientation
      (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α)
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α) :=
  Diffeomorph.preservesCoorientation_def.2 fun x ↦
    ⟨_, Real.exp_pos _, mpullback_grayDiffeomorph_apply hc s t x⟩

/-- *Gray's stability theorem*: Gray's isotopy from {lean}`s` to {lean}`t` is a contactomorphism
from $`\ker \alpha_s` to $`\ker \alpha_t`. -/
theorem isContactomorphism_grayDiffeomorph (s t : ℝ) :
    (grayDiffeomorph hc s t).IsContactomorphism
      (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α)
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α) :=
  (preservesCoorientation_grayDiffeomorph hc s t).isContactomorphism

/-- Gray's isotopy fixes every point at which the contact hyperplane $`\ker \alpha_t` is the same
for all times. -/
theorem grayDiffeomorph_apply_eq_self {x : M}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x)
    (s t : ℝ) : grayDiffeomorph hc s t x = x := by
  rw [grayDiffeomorph_apply]
  exact timeDependentFlowOf_eq_self_of_forall_eq_zero
    ((contMDiff_grayVectorField hc).of_le (by simp))
    (grayVectorField_eq_zero_of_kerDistribution_eq hc hx) s t

end TauCeti.SmoothForm
