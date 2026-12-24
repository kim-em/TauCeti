/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Geometry.Symplectic.ConleyZehnder.Homotopy
import TauCeti.LinearAlgebra.Eigenspace.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Rotating the time origin of a Hamiltonian orbit

Let $`(V, \omega)` be a finite-dimensional symplectic vector space,
$`H : \mathbb{R} \to V \to \mathbb{R}` a time-dependent Hamiltonian of period one in time and $`x` a
one-periodic orbit of $`H`. Moving the time origin by $`a`, the Hamiltonian $`H_a(t) = H(t + a)` has
the rotated orbit $`x_a(t) = x(t + a)`. This is how an end of a Floer solution reads when its
asymptotic marker is rotated: for instance the input exchange $`w \mapsto 1 - w` of a pair of pants
turns its output end by half a period, so that the exchanged end Hamiltonian is
$`H_{\infty}(t + 1/2)`. This file shows that the nondegeneracy and the Conley–Zehnder index of the
orbit, which decide whether it generates the Floer complex and in which degree, do not see the
rotation.

The nondegeneracy, and the Lipschitz suspension of $`H_a` it is stated with, are in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent`
({name}`TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_comp_add_right`
and {name}`TauCeti.SymplecticForm.lipschitzWith_timeDependentHamiltonianSuspension_comp_add_right`):
the return map of the linearized equation along $`x_a` is $`\Psi(a) \Psi(1) \Psi(a)^{-1}`, for the
propagator $`\Psi` of the linearized equation along $`x`
({name}`TauCeti.dysonSeriesLeft_comp_const_add_of_periodic`). This file proves the Conley–Zehnder
index identity $`\operatorname{CZ}(H_a, x_a) = \operatorname{CZ}(H, x)`
({forward}`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_add_right`), whether or not $`x` is
nondegenerate. The propagators $`\Psi_{s a}` of the rotations by $`s a`, $`0 \le s \le 1`, form a
square of linear symplectic maps from the identity, so the index of $`\Psi_a` is that of $`\Psi`
plus the index of the path $`s \mapsto \Psi_{s a}(1)` of their return maps
({name}`TauCeti.SymplecticForm.conleyZehnderIndex_eq_add_of_forall_eq_one`). These return maps are
the conjugates $`\Psi(s a) \Psi(1) \Psi(s a)^{-1}` of $`\Psi(1)`, so the eigenvalue $`1` keeps its
multiplicity along that path ({name}`Module.End.finrank_eigenspace_comp_comp_of_comp_eq_id`), and
its index vanishes
({name}`TauCeti.SymplecticForm.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq`).

On a manifold, the corresponding statements on one-periodic orbits and their nondegeneracy are in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit`, and the invariance of the
capped action in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped`.

## Main results

* {forward}`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_add_right`: the rotation identity
  $`\operatorname{CZ}(H_a, x_a) = \operatorname{CZ}(H, x)`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7*, AMS, 1999, Lecture 2 (the Conley–Zehnder index of a periodic orbit).
* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827–844,
  Section 2 (the homotopy and zero axioms).
-/

public section

noncomputable section

open Function
open scoped unitInterval NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {H : ℝ → V → ℝ} {x : ℝ → V}

/-- *The rotation identity for Hamiltonian orbits.* Let {lean}`H` be a jointly $`C^2` Hamiltonian of
period one in time on a finite-dimensional symplectic vector space and {lean}`x` a continuous path
of period one, for instance a one-periodic orbit of {lean}`H`. Moving the time origin by {lean}`a`,
the Hamiltonian $`t \mapsto H (t + a)` along the rotated path $`t \mapsto x (t + a)` has the same
Conley–Zehnder index: $`\operatorname{CZ}(H_a, x_a) = \operatorname{CZ}(H, x)`. So the grading of a
generator of the Floer complex does not depend on where its asymptotic marker starts the orbit. -/
theorem orbitConleyZehnderIndex_comp_add_right (hH : ContDiff ℝ 2 (uncurry H))
    (hHp : Periodic H 1) (hx : Continuous x) (hxp : Periodic x 1) (a : ℝ) :
    ω.orbitConleyZehnderIndex (H := fun t ↦ H (t + a)) (hH.uncurry_comp_add_right a)
        (hx.comp (continuous_add_const a)) =
      ω.orbitConleyZehnderIndex hH hx := by
  set S : ℝ → V →L[ℝ] V := fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) with hS
  have hSc : Continuous S := ω.continuous_fderiv_hamiltonianVectorField_comp hH hx
  have hper : Periodic S 1 := fun t ↦ by simp only [hS, hHp t, hxp t]
  -- The square of the propagators `F (s, t) = Ψ_{s a}(t)` of the rotations by `s a`.
  have hFc : Continuous fun p : I × I ↦ dysonSeriesLeft (fun r ↦ S ((p.1 : ℝ) * a + r)) p.2 :=
    (continuous_parametric_dysonSeriesLeft (p := fun c r ↦ S (c + r))
      (hSc.comp continuous_add)).comp
      (by fun_prop : Continuous fun p : I × I ↦ ((p.1 : ℝ) * a, (p.2 : ℝ)))
  let F : C(I × I, V →L[ℝ] V) := ⟨_, hFc⟩
  have hF (p : I × I) (u v : V) : ω (F p u) (F p v) = ω u v :=
    ω.apply_dysonSeriesLeft_fderiv_hamiltonianVectorField hH hx _ _ u v
  have h₀ (t : I) : F (0, t) = ω.linearizedFlowPath hH hx t := by
    simp [F, hS]
  have h₁ (t : I) : F (1, t) = ω.linearizedFlowPath (H := fun t ↦ H (t + a))
      (hH.uncurry_comp_add_right a) (hx.comp (continuous_add_const a)) t :=
    (by simp [F, hS, add_comm a] : F (1, t) = dysonSeriesLeft
      (fun r ↦ fderiv ℝ (ω.hamiltonianVectorField (H (r + a))) (x (r + a))) t).trans
      (ω.linearizedFlowPath_apply _ _ t).symm
  -- The path `s ↦ Ψ_{s a}(1)` of the return maps of the rotations.
  let β : Path (dysonSeriesLeft S 1) (dysonSeriesLeft (fun r ↦ S (r + a)) 1) :=
    { toFun := fun s ↦ F (s, 1)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by simpa using h₀ 1
      target' := by simpa [hS] using h₁ 1 }
  -- Each return map `Ψ_c(1) = Ψ(c) Ψ(1) Ψ(c)⁻¹` is conjugate to `Ψ(1)`, so the eigenvalue `1`
  -- keeps its multiplicity along `β`, and `β` has index zero.
  have hβ : ω.conleyZehnderIndex β (fun s ↦ hF (s, 1)) = 0 := by
    refine ω.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq β _
      (k := Module.finrank ℝ
        (Module.End.eigenspace ((dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) 1))
      fun s ↦ ?_
    have hs : β s = dysonSeriesLeft S (s * a) * (dysonSeriesLeft S 1 * dysonSeries (-S) (s * a)) :=
      dysonSeriesLeft_comp_const_add_of_periodic hSc hper _
    rw [hs]
    exact Module.End.finrank_eigenspace_comp_comp_of_comp_eq_id _
      (LinearMap.ext <| dysonSeries_neg_apply_dysonSeriesLeft_apply hSc _) isUnit_one
  have key := ω.conleyZehnderIndex_eq_add_of_forall_eq_one (ω.linearizedFlowPath hH hx)
    (ω.linearizedFlowPath (H := fun t ↦ H (t + a)) (hH.uncurry_comp_add_right a)
      (hx.comp (continuous_add_const a))) β F hF h₀ h₁ (fun _ ↦ rfl)
    fun s ↦ dysonSeriesLeft_zero _
  refine (ω.orbitConleyZehnderIndex_def _ _).trans ?_
  rw [orbitConleyZehnderIndex_def]
  exact key.trans (by rw [hβ, add_zero])

end TauCeti.SymplecticForm
