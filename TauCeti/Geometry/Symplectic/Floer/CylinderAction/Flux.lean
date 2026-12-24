/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.MeasureTheory.Integral.Rectangle
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of Floer cylinders with a flux term

Let $`\sigma` be a two-form on a manifold $`M` and $`X_t` a time-dependent vector field, with the
one-forms $`\theta_t = \iota_{X_t} \sigma` ({name}`TauCeti.RoughForm.interior`). In the Floer theory
of a symplectomorphism perturbed by a symplectic vector field that need not be Hamiltonian, the
Floer equation reads

$`\partial_s u + J (\partial_t u - X_t(u)) = 0`

for a map $`u : \mathbb{R} \times \mathbb{R} \to M` and almost complex structures $`J` for which
$`g(v, w) = \sigma(J v, w)` is a metric. This is the convention of the formal negative gradient flow
$`\partial_s u = -\operatorname{grad} Y_X(u)` of the closed action one-form
$`Y_X(\gamma)(\xi) = -\int_0^1 \sigma(\partial_t \gamma, \xi) \, dt + \int_0^1 \theta_t(\xi) \, dt`:
indeed $`\sigma(J (J (\partial_t u - X)), \xi) = -\sigma(\partial_t u, \xi) + \theta_t(\xi)`. Its
energy density is $`|\partial_s u|^2 = \sigma(J \partial_s u, \partial_s u)`. Since
$`J \partial_s u = \partial_t u - X`, it is

$`\sigma(J \partial_s u, \partial_s u) = -(\sigma(\partial_s u, \partial_t u) + \theta_t(\partial_s u))`

({forward}`TauCeti.AlmostComplexStructure.apply_apply_self_eq_neg_of_add_apply_sub_eq_zero`), minus
the sum of the area density and the flux density; in particular it is continuous whatever the
regularity of $`J` ({forward}`TauCeti.continuousOn_apply_apply_self`). Over a rectangle
$`[a_1, b_1] \times [a_2, b_2]` the energy is therefore minus the area $`\int u^* \sigma` minus the
flux $`\int \int \theta_t(\partial_s u) \, ds \, dt`
({forward}`TauCeti.setIntegral_apply_apply_self_eq_neg_rectangleIntegral_add`); on the strip
$`[s_0, s_1] \times [0, 1]` it is minus the action with a flux term
{name}`TauCeti.cylinderFluxAction` of the cylinder $`u` rescaled to $`[0, 1] \times [0, 1]`
({forward}`TauCeti.setIntegral_apply_apply_self_eq_neg_cylinderFluxAction`). No closedness or
nondegeneracy of $`\sigma` and no relation between $`\sigma` and $`J` are needed for these
identities.

The positivity of $`\sigma(J \cdot, \cdot)` is the tameness $`\sigma(v, J' v) \ge 0` of $`J' = -J`,
and the reflected map $`v(s, t) = u(-s, t)` solves $`\partial_s v + J' (\partial_t v - X_t(v)) = 0`,
the Floer equation in the convention of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.CylinderAction` for tame structures. The two
conventions are exchanged by this reflection, which also exchanges the input and output ends.

The action with a flux term of a cylinder is the integral of the action one-form $`Y_X` along its
paths $`u (s, \cdot)`, from $`s = 0` to $`s = 1`. The identity over the strip therefore says that
the energy of a Floer cylinder is minus the integral of $`Y_X` along the flow line from
$`u (s_0, \cdot)` to $`u (s_1, \cdot)`: it is the drop of a primitive of $`Y_X` from the input end
to the output end. In particular, when $`\sigma(J \cdot, \cdot)` is nonnegative this integral is
nonpositive ({forward}`TauCeti.cylinderFluxAction_comp_prodMap_affine_nonpos`). When
$`\sigma(J \cdot, \cdot)` is positive definite, the energy density is continuous and vanishes only
where $`\partial_s u` does, so a Floer cylinder of zero energy over a nondegenerate rectangle does
not depend on $`s` there ({forward}`TauCeti.apply_eq_of_setIntegral_apply_apply_self_eq_zero`).

## Main results

* {forward}`TauCeti.AlmostComplexStructure.apply_apply_self_eq_neg_of_add_apply_sub_eq_zero`: the
  energy density of the Floer equation with a flux term.
* {forward}`TauCeti.continuousOn_apply_apply_self`: the energy density of a Floer cylinder is
  continuous.
* {forward}`TauCeti.setIntegral_apply_apply_self_eq_neg_rectangleIntegral_add`: the energy over a
  rectangle is minus the area minus the flux.
* {forward}`TauCeti.setIntegral_apply_apply_self_eq_neg_cylinderFluxAction`: the energy over a strip
  is minus the action with a flux term of the rescaled cylinder.
* {forward}`TauCeti.cylinderFluxAction_comp_prodMap_affine_nonpos`: the integral of the action
  one-form along a Floer cylinder is nonpositive.
* {forward}`TauCeti.apply_eq_of_setIntegral_apply_apply_self_eq_zero`: a Floer cylinder of zero
  energy over a nondegenerate rectangle does not depend on $`s` there, when
  $`\sigma(J \cdot, \cdot)` is positive definite.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §§3.1–3.2, on the action one-form of a
  symplectomorphism perturbed by a symplectic vector field and its gradient flow.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS, 2012,
  the energy identity of Floer cylinders.
-/

public section

noncomputable section

open Set MeasureTheory Function
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The energy density -/

namespace AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- *The energy density of the Floer equation with a flux term.* If {lean}`v + J (w - x) = 0`, which
is the equation $`\partial_s u + J (\partial_t u - X) = 0` at a point for $`v = \partial_s u`,
$`w = \partial_t u` and $`x = X`, then for every alternating form {lean}`f`,

$`f(J v, v) = -(f(v, w) + f(x, v))`.

When $`f(J \cdot, \cdot)` is a metric, the left side is the energy density $`|\partial_s u|^2`, and
the right side is minus the sum of the area density $`f(\partial_s u, \partial_t u)` and the flux
density $`(\iota_X f)(\partial_s u)`.
-/
theorem apply_apply_self_eq_neg_of_add_apply_sub_eq_zero (J : AlmostComplexStructure V)
    (f : V [⋀^Fin 2]→L[ℝ] ℝ) {v w x : V} (h : v + J (w - x) = 0) :
    f ![J v, v] = -(f ![v, w] + f ![x, v]) := by
  have hJv : J v = w - x := by
    rw [eq_neg_of_add_eq_zero_left h, map_neg, J.apply_apply, neg_neg]
  have hsub : f ![w - x, v] = f ![w, v] - f ![x, v] := f.map_vecCons_sub w x ![v]
  rw [hJv, hsub, f.apply_vecCons_swap v w]
  ring

end AlmostComplexStructure

/-! ### The energy over a rectangle -/

section Rectangle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {σ : RoughForm I M ℝ 2} {X : ℝ → (x : M) → TangentSpace I x} {u : ℝ × ℝ → M}

/-- The flux density $`\theta_t(\partial_s u)` of a $`C^1` map is continuous on a rectangle
$`[a_1, b_1] \times [a_2, b_2]` over whose times the one-forms $`\theta_t = \iota_{X_t} \sigma` are
jointly continuous in the time and the point. -/
private theorem continuousOn_fluxDensity {a b : ℝ × ℝ} (hθ : ∀ x, ∀ t ∈ Icc a.2 b.2,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) :
    ContinuousOn (fun z : ℝ × ℝ ↦ RoughForm.interior (X z.2) σ (u z)
      fun _ ↦ Manifold.curveVelocity I (fun s ↦ u (s, z.2)) z.1) (Icc a b) := by
  intro z hz
  have h := ContMDiffAt.continuousAt_apply_curveVelocity_family_of_family
    (hθ (u (z.1, z.2)) z.2 ⟨hz.1.2, hz.2.2⟩)
    (θ := fun t ↦ RoughForm.interior (X t) σ) (γ := fun t s ↦ u (s, t)) (s := z.2) (t := z.1)
    ((contMDiff_prod_modelWithCornersSelf_iff.2
      (hu.comp (contDiff_snd.prodMk contDiff_fst).contMDiff)) (z.2, z.1))
  exact (h.comp_of_eq continuous_swap.continuousAt rfl).continuousWithinAt

omit [IsManifold I 1 M] in
/-- Where a $`C^1` map solves the Floer equation $`\partial_s u + J (\partial_t u - X_t(u)) = 0`,
its energy density $`\sigma(J \partial_s u, \partial_s u)` is minus the area density
$`\sigma(\partial_s u, \partial_t u)` minus the flux density $`\theta_t(\partial_s u)`. -/
private theorem apply_apply_self_eq_neg_add_fluxDensity (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z))) {z : ℝ × ℝ}
    (hJ : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    σ (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      -(σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] +
        RoughForm.interior (X z.2) σ (u z)
          fun _ ↦ Manifold.curveVelocity I (fun s ↦ u (s, z.2)) z.1) := by
  have hvel : Manifold.curveVelocity I (fun s ↦ u (s, z.2)) z.1 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) :=
    Manifold.curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t)) (t := z.2)
      ((hu z).mdifferentiableAt one_ne_zero)
  rw [(J z).apply_apply_self_eq_neg_of_add_apply_sub_eq_zero (σ (u z)) hJ]
  simp only [RoughForm.interior_apply, hvel]
  -- The interior product inserts `X` in front of `![∂_s u]`, which is `![X, ∂_s u]` entrywise.
  congr 3
  funext i
  fin_cases i <;> rfl

/-- *The energy density of a Floer cylinder with a flux term is continuous.* Let {lean}`σ` be a
continuous two-form and $`X_t` a time-dependent vector field whose one-forms
$`\theta_t = \iota_{X_t} \sigma` are jointly continuous in the time and the point. If a $`C^1` map
{lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_t(u)) = 0` on the rectangle
$`[a_1, b_1] \times [a_2, b_2]`, for any almost complex structures {lean}`J`, not necessarily
continuous in $`z`, then its energy density $`\sigma(J \partial_s u, \partial_s u)` is continuous on
the rectangle. -/
theorem continuousOn_apply_apply_self (hσ : IsSmoothForm I 0 σ) {a b : ℝ × ℝ}
    (hθ : ∀ x, ∀ t ∈ Icc a.2 b.2,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    ContinuousOn (fun z ↦ σ (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)]) (Icc a b) :=
  ((hσ.continuous_apply_mfderiv hu (1, 0) (0, 1)).continuousOn.add
    (continuousOn_fluxDensity hθ hu)).neg.congr fun z hz ↦
      apply_apply_self_eq_neg_add_fluxDensity hu J (hJ z hz)

/-- *The energy of a Floer cylinder with a flux term over a rectangle.* Let {lean}`σ` be a
continuous two-form and $`X_t` a time-dependent vector field whose one-forms
$`\theta_t = \iota_{X_t} \sigma` are jointly continuous in the time and the point. If a $`C^1` map
{lean}`u` solves the Floer equation $`\partial_s u + J (\partial_t u - X_t(u)) = 0` on the rectangle
$`[a_1, b_1] \times [a_2, b_2]`, for any almost complex structures {lean}`J`, then its energy
$`\int \sigma(J \partial_s u, \partial_s u)` over the rectangle is minus the area $`\int u^* \sigma`
minus the flux $`\int_{a_2}^{b_2} \int_{a_1}^{b_1} \theta_t(\partial_s u(s, t)) \, ds \, dt`. -/
theorem setIntegral_apply_apply_self_eq_neg_rectangleIntegral_add (hσ : IsSmoothForm I 0 σ)
    {a b : ℝ × ℝ} (hab : a ≤ b) (hθ : ∀ x, ∀ t ∈ Icc a.2 b.2,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    ∫ z in Icc a b, σ (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      -(rectangleIntegral σ u a b +
        ∫ t in a.2..b.2, pathIntegral (RoughForm.interior (X t) σ) (fun s ↦ u (s, t)) a.1 b.1) := by
  -- The flux density `θ_t(∂_s u)`, written with the velocity of the curve `s ↦ u (s, t)`.
  set F : ℝ × ℝ → ℝ := fun z ↦ RoughForm.interior (X z.2) σ (u z)
    fun _ ↦ Manifold.curveVelocity I (fun s ↦ u (s, z.2)) z.1
  -- Both densities are continuous on the rectangle, hence integrable there.
  have hA : IntegrableOn (fun z ↦ σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (Icc a b) :=
    (hσ.continuous_apply_mfderiv hu (1, 0) (0, 1)).continuousOn.integrableOn_compact isCompact_Icc
  have hFi : IntegrableOn F (Icc a b) :=
    (continuousOn_fluxDensity hθ hu).integrableOn_compact isCompact_Icc
  -- The flux density integrates, by Fubini, to the time integral of the line integrals.
  have hflux : ∫ z in Icc a b, F z =
      ∫ t in a.2..b.2, pathIntegral (RoughForm.interior (X t) σ) (fun s ↦ u (s, t)) a.1 b.1 := by
    rw [Icc_prod_eq, Measure.volume_eq_prod] at hFi ⊢
    rw [← Measure.prod_restrict, integral_prod_symm _ (by rwa [Measure.prod_restrict]),
      intervalIntegral.integral_of_le hab.2, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [pathIntegral_def, intervalIntegral.integral_of_le hab.1, ← integral_Icc_eq_integral_Ioc]
  -- Pointwise, the energy density is minus the area density minus the flux density.
  have hpt : ∀ z ∈ Icc a b, σ (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      -(σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] + F z) :=
    fun z hz ↦ apply_apply_self_eq_neg_add_fluxDensity hu J (hJ z hz)
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_neg, integral_add hA hFi,
    hσ.setIntegral_eq_rectangleIntegral hu hab, hflux]

/-- *A Floer cylinder of zero energy does not depend on $`s`.* Let {lean}`σ` be a continuous
two-form, $`X_t` a time-dependent vector field whose one-forms $`\theta_t = \iota_{X_t} \sigma` are
jointly continuous in the time and the point, and {lean}`u` a $`C^1` map solving the Floer equation
$`\partial_s u + J (\partial_t u - X_t(u)) = 0` on a nondegenerate rectangle
$`[a_1, b_1] \times [a_2, b_2]`, for structures {lean}`J` with $`\sigma(J v, v) > 0` for every
nonzero tangent vector $`v`, as when $`\sigma(J \cdot, \cdot)` is a metric. If its energy
$`\int \sigma(J \partial_s u, \partial_s u)` over the rectangle vanishes, then
$`u (s, t) = u (a_1, t)` on the rectangle. -/
theorem apply_eq_of_setIntegral_apply_apply_self_eq_zero [T2Space M] (hσ : IsSmoothForm I 0 σ)
    {a b : ℝ × ℝ} (hab₁ : a.1 < b.1) (hab₂ : a.2 < b.2) (hθ : ∀ x, ∀ t ∈ Icc a.2 b.2,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc a b, ∀ v : TangentSpace I (u z), v ≠ 0 → 0 < σ (u z) ![J z v, v])
    (h : ∫ z in Icc a b, σ (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] = 0)
    {z : ℝ × ℝ} (hz : z ∈ Icc a b) : u z = u (a.1, z.2) := by
  set g : ℝ × ℝ → ℝ := fun z ↦ σ (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
    mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] with hg
  -- The energy density is minus the area density minus the flux density, so it is continuous.
  have hgc : ContinuousOn g (Icc a b) := continuousOn_apply_apply_self hσ hθ hu J hJ
  have hg₀ : ∀ z ∈ Icc a b, 0 ≤ g z := fun z hz ↦ by
    by_cases hv : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) = 0
    · simp only [hg, hv, map_zero]
      exact ((σ (u z)).map_coord_zero 0 rfl).ge
    · exact (hpos z hz _ hv).le
  -- A continuous nonnegative function with zero integral vanishes on the rectangle.
  rw [Icc_prod_eq] at hgc hg₀ h
  have hg0 : EqOn g 0 (Icc a b) := by
    rw [Icc_prod_eq]
    exact eqOn_zero_of_setIntegral_rect_eq_zero hab₁ hab₂ hgc hg₀ h
  -- So `∂_s u` vanishes on the rectangle, and each curve `s ↦ u (s, t)` is constant on it.
  have hd (w : ℝ × ℝ) (hw : w ∈ Icc a b) : mfderiv 𝓘(ℝ, ℝ × ℝ) I u w (1, 0) = 0 := by
    by_contra hv
    exact (hpos w hw _ hv).ne' (hg0 hw)
  have hc : MDifferentiable 𝓘(ℝ, ℝ) I fun s ↦ u (s, z.2) :=
    (hu.comp (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiable one_ne_zero
  have hc₀ (s : ℝ) (hs : s ∈ Ioo a.1 b.1) : mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ u (s, z.2)) s = 0 := by
    have hvel : Manifold.curveVelocity I (fun s ↦ u (s, z.2)) s = 0 := by
      rw [Manifold.curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t)) (t := z.2)
        ((hu (s, z.2)).mdifferentiableAt one_ne_zero)]
      exact hd (s, z.2) ⟨⟨hs.1.le, hz.1.2⟩, ⟨hs.2.le, hz.2.2⟩⟩
    ext1
    exact Manifold.curveVelocity_apply.symm.trans hvel
  have hm : (a.1 + b.1) / 2 ∈ Ioo a.1 b.1 := ⟨by linarith, by linarith⟩
  have hconst : EqOn (fun s ↦ u (s, z.2)) (fun _ ↦ u ((a.1 + b.1) / 2, z.2)) (Icc a.1 b.1) :=
    EqOn.of_subset_closure (fun s hs ↦ hc.mdifferentiableOn.apply_eq_of_mfderiv_eq_zero isOpen_Ioo
      isPreconnected_Ioo hc₀ hs hm) hc.continuous.continuousOn continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hab₁.ne])
  exact (hconst ⟨hz.1.1, hz.2.1⟩).trans (hconst ⟨le_rfl, hab₁.le⟩).symm

/-- *The energy of a Floer cylinder with a flux term over a strip.* If a $`C^1` map {lean}`u` solves
the Floer equation $`\partial_s u + J (\partial_t u - X_t(u)) = 0` on $`[s_0, s_1] \times [0, 1]`,
its energy there is minus the action with a flux term, for $`\theta_t = \iota_{X_t} \sigma`, of
{lean}`u` restricted to the strip and rescaled to $`[0, 1] \times [0, 1]`. -/
theorem setIntegral_apply_apply_self_eq_neg_cylinderFluxAction (hσ : IsSmoothForm I 0 σ)
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (s₀, 0) (s₁, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    ∫ z in Icc (s₀, 0) (s₁, 1), σ (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      -cylinderFluxAction σ (fun t ↦ RoughForm.interior (X t) σ)
        (u ∘ Prod.map (fun s ↦ s₀ + (s₁ - s₀) * s) id) := by
  rw [setIntegral_apply_apply_self_eq_neg_rectangleIntegral_add hσ
      (Prod.mk_le_mk.2 ⟨hs, zero_le_one⟩) hθ hu J hJ,
    cylinderFluxAction_comp_prodMap_affine hσ
      (fun t ht ↦ isSmoothForm_of_contMDiffAt_family
        (θ := fun t ↦ RoughForm.interior (X t) σ) fun x ↦ hθ x t ht) hu]

/-- *The action one-form integrates to a nonpositive number along a Floer cylinder.* Under the
hypotheses of {name}`TauCeti.setIntegral_apply_apply_self_eq_neg_cylinderFluxAction`, if moreover
$`\sigma(J z v, v) \ge 0` for every tangent vector $`v` at $`u(z)` and every $`z` in the strip, as
for structures {lean}`J` for which $`\sigma(J \cdot, \cdot)` is a metric, then the action with a
flux term of the rescaled cylinder, the integral of $`Y_X` along the paths $`u (s, \cdot)` from
$`s = s_0` to $`s = s_1`, is nonpositive. -/
theorem cylinderFluxAction_comp_prodMap_affine_nonpos (hσ : IsSmoothForm I 0 σ)
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (s₀, 0) (s₁, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc (s₀, 0) (s₁, 1), ∀ v : TangentSpace I (u z),
      0 ≤ σ (u z) ![J z v, v]) :
    cylinderFluxAction σ (fun t ↦ RoughForm.interior (X t) σ)
      (u ∘ Prod.map (fun s ↦ s₀ + (s₁ - s₀) * s) id) ≤ 0 := by
  have hE := setIntegral_apply_apply_self_eq_neg_cylinderFluxAction hσ hθ hu hs J hJ
  have h : 0 ≤ ∫ z in Icc (s₀, 0) (s₁, 1), σ (u z)
      ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] :=
    setIntegral_nonneg measurableSet_Icc fun z hz ↦ hpos z hz _
  linarith

end Rectangle

end TauCeti
