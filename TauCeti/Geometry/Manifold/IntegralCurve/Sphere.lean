/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral curves on the unit sphere from ambient curves

Let $`X` be a vector field on the unit sphere $`S` of a real inner product space $`E`. A $`C^1`
curve $`c` in $`E` that stays on $`S` is, viewed as a curve in $`S`, an integral curve of $`X` as
soon as its ambient velocity at each time is the image of $`X` under the differential of the
inclusion $`S \to E`. This is how explicit flows on the sphere, given by formulas in $`E`, are
recognised as the flows of vector fields: the differential of the inclusion is injective
({name}`injective_mvfderiv_subtypeVal_sphere`), so the velocities can be compared in $`E`.

## Main results

* {forward}`TauCeti.isMIntegralCurve_codRestrict_sphere`: a $`C^1` curve of $`E` on the unit sphere
  whose velocity is the ambient image of $`X` is an integral curve of $`X`.

## Implementation notes

The lemma is stated for an arbitrary vector field on the sphere, so that it recognises every
explicit flow given by a formula in $`E`: for instance the Reeb orbits of the unit sphere
({name (scope := "TauCeti.Geometry.Contact.Sphere")}`TauCeti.SymplecticForm.isMIntegralCurve_reebVectorField_sphereContactForm_iff`)
and the rotations of $`S^2` that are the Hamiltonian flows of its heights
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Sphere.HeightFlow")}`TauCeti.ofLp_coe_flowOf_hamiltonianVectorField_mul_sphereHeight`).
-/

public section

open Metric Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- *Integral curves on the unit sphere from ambient curves.* A $`C^1` curve {lean}`c` of {lean}`E`
on the unit sphere whose velocity at each time {lean}`t` is the image of $`X(c(t))` under the
differential of the inclusion of the sphere is an integral curve of the vector field {lean}`X` on
the sphere. -/
theorem isMIntegralCurve_codRestrict_sphere {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    {c : ℝ → E} (hc : ContDiff ℝ 1 c) (hmem : ∀ t, c t ∈ sphere (0 : E) 1)
    (hX : ∀ t, HasDerivAt c
      (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) ⟨c t, hmem t⟩ (X ⟨c t, hmem t⟩)) t) :
    IsMIntegralCurve (Set.codRestrict c (sphere (0 : E) 1) hmem) X := by
  intro t
  set γ := Set.codRestrict c (sphere (0 : E) 1) hmem
  have hγd : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t :=
    (hc.contMDiff.codRestrict_sphere hmem).mdifferentiableAt one_ne_zero
  have hcoe : HasMFDerivAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (γ t)
      (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (γ t)) :=
    ((contMDiff_coe_sphere (γ t)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  -- The velocity of `γ`, read in `E`, is the ambient image of `X (γ t)`.
  have hv : mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (γ t)
      (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) =
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (γ t) (X (γ t)) := by
    have h1 := hcoe.comp t hγd.hasMFDerivAt
    rw [show ((↑) : sphere (0 : E) 1 → E) ∘ γ = c from
      funext (Set.val_codRestrict_apply c _ hmem)] at h1
    have h := DFunLike.congr_fun (h1.mfderiv.symm.trans (hX t).hasFDerivAt.hasMFDerivAt.mfderiv)
      (1 : ℝ)
    -- `change` unfolds the `TangentSpace` synonyms to evaluate the derivative at `1`.
    change _ = (1 : ℝ) • mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (γ t) (X (γ t)) at h
    rwa [one_smul] at h
  refine hγd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine Eq.trans ?_ (one_smul ℝ _).symm
  -- Compare the velocities after pushing them forward along the injective inclusion.
  refine injective_mvfderiv_subtypeVal_sphere (n := n) (γ t) ?_
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact hv

end TauCeti
