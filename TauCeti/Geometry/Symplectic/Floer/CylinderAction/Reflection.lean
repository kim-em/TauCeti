/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Flux
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.MeasureTheory.Integral.Rectangle
import scripts.DocRoles

set_option doc.verso true

/-!
# Reflecting Floer cylinders with a flux term

Let $`\sigma` be a two-form on a manifold $`M` and $`X_t` a time-dependent vector field, with the
one-forms $`\theta_t = \iota_{X_t} \sigma`. The Floer equation of a symplectomorphism perturbed by
$`X` comes in two conventions, exchanged by the reflection $`(s, t) \mapsto (-s, t)` of the domain.

* In the _gradient_ convention of {module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction.Flux`, a
  map $`u : \mathbb{R} \times \mathbb{R} \to M` solves
  $`\partial_s u + J_L (\partial_t u - X_t(u)) = 0` for structures $`J_L` for which
  $`\sigma(J_L \cdot, \cdot)` is a metric, the energy density is
  $`\sigma(J_L \partial_s u, \partial_s u)`, and the energy over a strip is minus the action with a
  flux term: the action one-form $`Y_X` decreases along $`u`.
* In the _tame_ convention, a map $`v` solves $`\partial_s v + J_D (\partial_t v - X_t(v)) = 0` for
  structures $`J_D` tamed by $`\sigma`, that is with $`\sigma(\cdot, J_D \cdot)` positive, and the
  energy density is $`\sigma(\partial_s v, J_D \partial_s v)`. This is the convention of the
  Hamiltonian Floer cylinders of
  {module -checked}`TauCeti.Geometry.Symplectic.Floer.CylinderAction`.

For $`J_D = -J_L` the two metrics agree, $`\sigma(J_L w, w') = \sigma(w, J_D w')` when $`J_L`
preserves $`\sigma` ({name}`TauCeti.SymplecticForm.Invariant.apply_apply_eq_neg`), and the
reflection $`v(s, t) = u(-s, t)` carries the solutions of one equation to those of the other
({forward}`TauCeti.mfderiv_comp_prodMap_neg_id_add_apply_sub_eq_zero_iff`), with the same energy
density at corresponding points ({forward}`TauCeti.apply_neg_apply_comp_prodMap_neg_id`,
{forward}`TauCeti.apply_apply_neg_comp_prodMap_neg_id`). Over corresponding rectangles the energies
agree ({forward}`TauCeti.setIntegral_apply_neg_apply_comp_prodMap_neg_id`). The reflection exchanges
the ends: if $`u` runs from $`x_-` at $`s = -\infty` to $`x_+` at $`s = +\infty`, then $`v` runs
from $`x_+` to $`x_-`.

Reflecting a solution of the tame equation into the gradient convention therefore gives the energy
identity of the tame convention, with the opposite sign: the energy of $`v` over a rectangle is the
area plus the flux,

$`\int \sigma(\partial_s v, J_D \partial_s v) = \int v^* \sigma + \int \int \theta_t(\partial_s v) \, ds \, dt`

({forward}`TauCeti.setIntegral_apply_self_apply_eq_rectangleIntegral_add`), and over a strip it is
the action with a flux term ({forward}`TauCeti.setIntegral_apply_self_apply_eq_cylinderFluxAction`),
which is therefore nonnegative ({forward}`TauCeti.cylinderFluxAction_comp_prodMap_affine_nonneg`):
the action one-form increases along tame solutions. A tame solution of zero energy over a
nondegenerate rectangle does not depend on $`s` there
({forward}`TauCeti.apply_eq_of_setIntegral_apply_self_apply_eq_zero`).

## Main results

* {forward}`TauCeti.mfderiv_comp_prodMap_neg_id_add_apply_sub_eq_zero_iff`: the reflection exchanges
  the Floer equations for $`J` and for $`-J`.
* {forward}`TauCeti.apply_neg_apply_comp_prodMap_neg_id`,
  {forward}`TauCeti.apply_apply_neg_comp_prodMap_neg_id`: the reflection exchanges the energy
  densities of the two conventions.
* {forward}`TauCeti.setIntegral_apply_neg_apply_comp_prodMap_neg_id`: the energy of the reflected
  cylinder over the reflected rectangle.
* {forward}`TauCeti.setIntegral_apply_self_apply_eq_rectangleIntegral_add`,
  {forward}`TauCeti.setIntegral_apply_self_apply_eq_cylinderFluxAction`: the energy identity of the
  tame convention.
* {forward}`TauCeti.cylinderFluxAction_comp_prodMap_affine_nonneg`: the action with a flux term
  increases along tame solutions.
* {forward}`TauCeti.apply_eq_of_setIntegral_apply_self_apply_eq_zero`: a tame solution of zero
  energy does not depend on $`s`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §§3.1–3.2, on the gradient convention.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the reflection $`s \mapsto -s` exchanging the two conventions.
-/

public section

open Set MeasureTheory
open scoped Manifold

namespace TauCeti

/-! ### The two energy densities -/

namespace AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- At a reflected point, where $`\partial_s` changes sign, the tame energy density for $`-J` is the
gradient energy density for {lean}`J`: $`f(-w, (-J)(-w)) = f(J w, w)` for every alternating form
{lean}`f`. -/
theorem apply_neg_apply_neg (J : AlmostComplexStructure V) (f : V [⋀^Fin 2]→L[ℝ] ℝ) (w : V) :
    f ![-w, (-J) (-w)] = f ![J w, w] := by
  rw [neg_apply, map_neg, neg_neg, f.apply_vecCons_neg_left, f.apply_vecCons_swap (J w) w, neg_neg]

/-- At a reflected point, where $`\partial_s` changes sign, the gradient energy density for
{lean}`J` is the tame energy density for $`-J`: $`f(J(-w), -w) = f(w, (-J) w)` for every alternating
form {lean}`f`.
-/
theorem apply_apply_neg_neg (J : AlmostComplexStructure V) (f : V [⋀^Fin 2]→L[ℝ] ℝ) (w : V) :
    f ![J (-w), -w] = f ![w, (-J) w] := by
  rw [map_neg, neg_apply, f.apply_vecCons_neg_left, f.apply_vecCons_neg_right (J w) w,
    f.apply_vecCons_neg_right w (J w), f.apply_vecCons_swap (J w) w]

end AlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {σ : RoughForm I M ℝ 2} {X : ℝ → (x : M) → TangentSpace I x}

/-! ### Reflection of solutions and of energy densities -/

/-- *Reflection exchanges the two conventions of the Floer equation.* For $`v(s, t) = u(-s, t)`, the
map $`v` solves $`\partial_s v + J (\partial_t v - X_t(v)) = 0` at {lean}`z` exactly when {lean}`u`
solves $`\partial_s u + (-J) (\partial_t u - X_t(u)) = 0` at the reflected point
{lean}`(-z.1, z.2)`. -/
theorem mfderiv_comp_prodMap_neg_id_add_apply_sub_eq_zero_iff (u : ℝ × ℝ → M) (z : ℝ × ℝ)
    (J : AlmostComplexStructure (TangentSpace I (u (-z.1, z.2)))) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (-w.1, w.2)) z (1, 0) +
        J (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (-w.1, w.2)) z (0, 1) - X z.2 (u (-z.1, z.2))) =
          0 ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-z.1, z.2) (1, 0) +
        (-J) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-z.1, z.2) (0, 1) - X z.2 (u (-z.1, z.2))) = 0 := by
  rw [mfderiv_comp_prodMap_neg_id_apply_mk_zero, mfderiv_comp_prodMap_neg_id_apply_zero_mk,
    AlmostComplexStructure.neg_apply, neg_add_eq_zero, add_neg_eq_zero]

/-- *Reflection carries the gradient energy density to the tame one.* For $`v(s, t) = u(-s, t)` and
any structure {lean}`J` at {lean}`u (-z.1, z.2)`, the tame energy density
$`\sigma(\partial_s v, (-J) \partial_s v)` of $`v` at {lean}`z` is the gradient energy density
$`\sigma(J \partial_s u, \partial_s u)` of {lean}`u` at {lean}`(-z.1, z.2)`. -/
theorem apply_neg_apply_comp_prodMap_neg_id (u : ℝ × ℝ → M) (z : ℝ × ℝ)
    (J : AlmostComplexStructure (TangentSpace I (u (-z.1, z.2)))) :
    σ (u (-z.1, z.2)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (-w.1, w.2)) z (1, 0),
        (-J) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (-w.1, w.2)) z (1, 0))] =
      σ (u (-z.1, z.2)) ![J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-z.1, z.2) (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-z.1, z.2) (1, 0)] := by
  rw [mfderiv_comp_prodMap_neg_id_apply_mk_zero, J.apply_neg_apply_neg]

/-- *Reflection carries the tame energy density to the gradient one.* For $`v(s, t) = u(-s, t)` and
any structure {lean}`J` at {lean}`u (-z.1, z.2)`, the gradient energy density
$`\sigma(J \partial_s v, \partial_s v)` of $`v` at {lean}`z` is the tame energy density
$`\sigma(\partial_s u, (-J) \partial_s u)` of {lean}`u` at {lean}`(-z.1, z.2)`.
-/
theorem apply_apply_neg_comp_prodMap_neg_id (u : ℝ × ℝ → M) (z : ℝ × ℝ)
    (J : AlmostComplexStructure (TangentSpace I (u (-z.1, z.2)))) :
    σ (u (-z.1, z.2)) ![J (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (-w.1, w.2)) z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (-w.1, w.2)) z (1, 0)] =
      σ (u (-z.1, z.2)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-z.1, z.2) (1, 0),
        (-J) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-z.1, z.2) (1, 0))] := by
  rw [mfderiv_comp_prodMap_neg_id_apply_mk_zero, J.apply_apply_neg_neg]

/-- *The energy of a reflected cylinder.* For $`v(s, t) = u(-s, t)` and structures $`J(z)` along
{lean}`u`, the tame energy of $`v` for $`-J(-s, t)` over the rectangle with corners
{lean}`(-b.1, a.2)` and {lean}`(-a.1, b.2)` is the gradient energy of {lean}`u` for {lean}`J` over
the rectangle with corners {lean}`a` and {lean}`b`. -/
theorem setIntegral_apply_neg_apply_comp_prodMap_neg_id (u : ℝ × ℝ → M)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z))) (a b : ℝ × ℝ) :
    ∫ z in Icc (-b.1, a.2) (-a.1, b.2),
        σ (u (-z.1, z.2)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (-w.1, w.2)) z (1, 0),
          (-J (-z.1, z.2)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (-w.1, w.2)) z (1, 0))] =
      ∫ z in Icc a b, σ (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] := by
  rw [← setIntegral_preimage_prodMap_neg_id _ (Icc a b), preimage_prodMap_neg_id_Icc]
  exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦
    apply_neg_apply_comp_prodMap_neg_id u z (J (-z.1, z.2))

/-! ### The energy identity of the tame convention -/

section Rectangle

variable [IsManifold I 1 M] {v : ℝ × ℝ → M}

omit [IsManifold I 1 M] in
/-- The reflection $`u(s, t) = v(-s, t)` of a $`C^1` map is $`C^1`. -/
private theorem contMDiff_comp_prodMap_neg_id (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 fun w : ℝ × ℝ ↦ v (-w.1, w.2) :=
  hv.comp (contDiff_neg.prodMap contDiff_id).contMDiff

omit [IsManifold I 1 M] in
/-- The tame energy of {lean}`v` over a rectangle is the gradient energy of its reflection
$`u(s, t) = v(-s, t)` for the structures $`-J(-s, t)` over the reflected rectangle. -/
private theorem setIntegral_apply_self_apply_eq_setIntegral_comp_prodMap_neg_id
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (v z))) (a b : ℝ × ℝ) :
    ∫ z in Icc a b, σ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0),
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0))] =
      ∫ z in Icc (-b.1, a.2) (-a.1, b.2),
        σ (v (-z.1, z.2)) ![(-J (-z.1, z.2))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ v (-w.1, w.2)) z (1, 0)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ v (-w.1, w.2)) z (1, 0)] := by
  rw [← setIntegral_preimage_prodMap_neg_id _ (Icc a b), preimage_prodMap_neg_id_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
  rw [apply_apply_neg_comp_prodMap_neg_id]
  simp only [AlmostComplexStructure.neg_apply, neg_neg, Prod.map_apply', id_eq]

omit [IsManifold I 1 M] in
/-- The reflection $`u(s, t) = v(-s, t)` of a solution of the tame equation for {lean}`J` on a
rectangle solves the gradient equation for $`-J(-s, t)` on the reflected rectangle. -/
private theorem add_apply_sub_eq_zero_comp_prodMap_neg_id
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (v z))) {a b : ℝ × ℝ}
    (hJ : ∀ z ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1) - X z.2 (v z)) = 0) :
    ∀ z ∈ Icc (-b.1, a.2) (-a.1, b.2),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ v (-w.1, w.2)) z (1, 0) +
        (-J (-z.1, z.2)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ v (-w.1, w.2)) z (0, 1) -
          X z.2 (v (-z.1, z.2))) = 0 := by
  intro z hz
  rw [← preimage_prodMap_neg_id_Icc] at hz
  rw [mfderiv_comp_prodMap_neg_id_add_apply_sub_eq_zero_iff]
  simp only [AlmostComplexStructure.neg_apply, neg_neg]
  exact hJ _ hz

/-- *The energy of a tame Floer cylinder with a flux term over a rectangle.* Let {lean}`σ` be a
continuous two-form and $`X_t` a time-dependent vector field whose one-forms
$`\theta_t = \iota_{X_t} \sigma` are jointly continuous in the time and the point. If a $`C^1` map
{lean}`v` solves the Floer equation $`\partial_s v + J (\partial_t v - X_t(v)) = 0` on the rectangle
$`[a_1, b_1] \times [a_2, b_2]`, for any almost complex structures {lean}`J`, then its energy
$`\int \sigma(\partial_s v, J \partial_s v)` over the rectangle is the area $`\int v^* \sigma` plus
the flux $`\int_{a_2}^{b_2} \int_{a_1}^{b_1} \theta_t(\partial_s v(s, t)) \, ds \, dt`. -/
theorem setIntegral_apply_self_apply_eq_rectangleIntegral_add (hσ : IsSmoothForm I 0 σ)
    {a b : ℝ × ℝ} (hab : a ≤ b) (hθ : ∀ x, ∀ t ∈ Icc a.2 b.2,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (v z)))
    (hJ : ∀ z ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1) - X z.2 (v z)) = 0) :
    ∫ z in Icc a b, σ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0),
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0))] =
      rectangleIntegral σ v a b +
        ∫ t in a.2..b.2, pathIntegral (RoughForm.interior (X t) σ) (fun s ↦ v (s, t)) a.1 b.1 := by
  -- Reflect `v` into the gradient convention, where the energy identity is known.
  have hE := setIntegral_apply_apply_self_eq_neg_rectangleIntegral_add hσ
    (a := (-b.1, a.2)) (b := (-a.1, b.2)) ⟨neg_le_neg hab.1, hab.2⟩ hθ
    (contMDiff_comp_prodMap_neg_id hv)
    (fun z ↦ -J (-z.1, z.2)) (add_apply_sub_eq_zero_comp_prodMap_neg_id J hJ)
  -- The reflection reverses the orientation of the rectangle and of each curve `s ↦ v (s, t)`.
  have hrect : rectangleIntegral σ (fun w ↦ v (-w.1, w.2)) (-b.1, a.2) (-a.1, b.2) =
      -rectangleIntegral σ v a b := by
    rw [show (fun w : ℝ × ℝ ↦ v (-w.1, w.2)) = v ∘ Prod.map Neg.neg id from
        funext fun w ↦ by simp only [Function.comp_apply, Prod.map_apply', id_eq],
      rectangleIntegral_comp_prodMap_neg_id σ (hv.mdifferentiable one_ne_zero), neg_neg,
      neg_neg, rectangleIntegral_symm_fst]
  have hpath : ∫ t in a.2..b.2, pathIntegral (RoughForm.interior (X t) σ)
      (fun s ↦ (fun w ↦ v (-w.1, w.2)) (s, t)) (-b.1) (-a.1) =
      -∫ t in a.2..b.2, pathIntegral (RoughForm.interior (X t) σ) (fun s ↦ v (s, t)) a.1 b.1 := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.2] at ht
    have h := pathIntegral_comp_sub_left
      (isSmoothForm_of_contMDiffAt_family (θ := fun t ↦ RoughForm.interior (X t) σ)
        fun x ↦ hθ x t ht)
      (γ := fun s ↦ v (s, t))
      (hv.comp (contDiff_id.prodMk (contDiff_const (c := t))).contMDiff) 0 (-b.1) (-a.1)
    -- `h` reads `∫_{-b₁}^{-a₁} v(0 - s, t) = -∫_{0 - -a₁}^{0 - -b₁} v(s, t)`.
    simp only [zero_sub, neg_neg] at h
    exact h
  rw [setIntegral_apply_self_apply_eq_setIntegral_comp_prodMap_neg_id, hE, hrect, hpath]
  ring

/-- *The energy of a tame Floer cylinder with a flux term over a strip.* If a $`C^1` map {lean}`v`
solves the Floer equation $`\partial_s v + J (\partial_t v - X_t(v)) = 0` on
$`[s_0, s_1] \times [0, 1]`, its energy $`\int \sigma(\partial_s v, J \partial_s v)` there is the
action with a flux term, for $`\theta_t = \iota_{X_t} \sigma`, of {lean}`v` restricted to the strip
and rescaled to $`[0, 1] \times [0, 1]`. -/
theorem setIntegral_apply_self_apply_eq_cylinderFluxAction (hσ : IsSmoothForm I 0 σ)
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (v z)))
    (hJ : ∀ z ∈ Icc (s₀, 0) (s₁, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1) - X z.2 (v z)) = 0) :
    ∫ z in Icc (s₀, 0) (s₁, 1), σ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0),
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0))] =
      cylinderFluxAction σ (fun t ↦ RoughForm.interior (X t) σ)
        (v ∘ Prod.map (fun s ↦ s₀ + (s₁ - s₀) * s) id) := by
  rw [setIntegral_apply_self_apply_eq_rectangleIntegral_add hσ
      (Prod.mk_le_mk.2 ⟨hs, zero_le_one⟩) hθ hv J hJ,
    cylinderFluxAction_comp_prodMap_affine hσ
      (fun t ht ↦ isSmoothForm_of_contMDiffAt_family
        (θ := fun t ↦ RoughForm.interior (X t) σ) fun x ↦ hθ x t ht) hv]

/-- *The action one-form integrates to a nonnegative number along a tame Floer cylinder.* Under the
hypotheses of {name}`TauCeti.setIntegral_apply_self_apply_eq_cylinderFluxAction`, if moreover
$`\sigma(w, J z w) \ge 0` for every tangent vector $`w` at $`v(z)` and every $`z` in the strip, as
for structures {lean}`J` tamed by {lean}`σ`, then the action with a flux term of the rescaled
cylinder, the integral of $`Y_X` along the paths $`v (s, \cdot)` from $`s = s_0` to $`s = s_1`, is
nonnegative. -/
theorem cylinderFluxAction_comp_prodMap_affine_nonneg (hσ : IsSmoothForm I 0 σ)
    (hθ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (v z)))
    (hJ : ∀ z ∈ Icc (s₀, 0) (s₁, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1) - X z.2 (v z)) = 0)
    (hpos : ∀ z ∈ Icc (s₀, 0) (s₁, 1), ∀ w : TangentSpace I (v z), 0 ≤ σ (v z) ![w, J z w]) :
    0 ≤ cylinderFluxAction σ (fun t ↦ RoughForm.interior (X t) σ)
      (v ∘ Prod.map (fun s ↦ s₀ + (s₁ - s₀) * s) id) := by
  rw [← setIntegral_apply_self_apply_eq_cylinderFluxAction hσ hθ hv hs J hJ]
  exact setIntegral_nonneg measurableSet_Icc fun z hz ↦ hpos z hz _

/-- *A tame Floer cylinder of zero energy does not depend on $`s`.* Let {lean}`σ` be a continuous
two-form, $`X_t` a time-dependent vector field whose one-forms $`\theta_t = \iota_{X_t} \sigma` are
jointly continuous in the time and the point, and {lean}`v` a $`C^1` map solving the Floer equation
$`\partial_s v + J (\partial_t v - X_t(v)) = 0` on a nondegenerate rectangle
$`[a_1, b_1] \times [a_2, b_2]`, for structures {lean}`J` tamed by {lean}`σ`, with
$`\sigma(w, J w) > 0` for every nonzero tangent vector $`w`. If its energy
$`\int \sigma(\partial_s v, J \partial_s v)` over the rectangle vanishes, then
$`v (s, t) = v (b_1, t)` on the rectangle. -/
theorem apply_eq_of_setIntegral_apply_self_apply_eq_zero [T2Space M] (hσ : IsSmoothForm I 0 σ)
    {a b : ℝ × ℝ} (hab₁ : a.1 < b.1) (hab₂ : a.2 < b.2) (hθ : ∀ x, ∀ t ∈ Icc a.2 b.2,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 0
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ q.2)) (t, x))
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (v z)))
    (hJ : ∀ z ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1) - X z.2 (v z)) = 0)
    (hpos : ∀ z ∈ Icc a b, ∀ w : TangentSpace I (v z), w ≠ 0 → 0 < σ (v z) ![w, J z w])
    (h : ∫ z in Icc a b, σ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0),
        J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0))] = 0)
    {z : ℝ × ℝ} (hz : z ∈ Icc a b) : v z = v (b.1, z.2) := by
  -- In the gradient convention, the reflection `u(s, t) = v(-s, t)` is a solution of zero energy
  -- for the structures `-J(-s, t)`, which `σ(-J ·, ·)` makes positive.
  have hpos' : ∀ w ∈ Icc (-b.1, a.2) (-a.1, b.2), ∀ y : TangentSpace I (v (-w.1, w.2)), y ≠ 0 →
      0 < σ (v (-w.1, w.2)) ![(-J (-w.1, w.2)) y, y] := by
    intro w hw y hy
    rw [← preimage_prodMap_neg_id_Icc] at hw
    rw [AlmostComplexStructure.neg_apply, (σ _).apply_vecCons_swap y,
      (σ _).apply_vecCons_neg_right, neg_neg]
    exact hpos _ hw y hy
  have h' := setIntegral_apply_self_apply_eq_setIntegral_comp_prodMap_neg_id J a b ▸ h
  have hz' : (-z.1, z.2) ∈ Icc (-b.1, a.2) (-a.1, b.2) := by
    rw [← preimage_prodMap_neg_id_Icc]
    simpa using hz
  have key := apply_eq_of_setIntegral_apply_apply_self_eq_zero hσ (a := (-b.1, a.2))
    (b := (-a.1, b.2)) (neg_lt_neg hab₁) hab₂ hθ (contMDiff_comp_prodMap_neg_id hv)
    (fun w ↦ -J (-w.1, w.2))
    (add_apply_sub_eq_zero_comp_prodMap_neg_id J hJ) hpos' h' hz'
  simpa using key

end Rectangle

end TauCeti
