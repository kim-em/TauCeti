/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder.Parity
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
public import TauCeti.Analysis.Calculus.ContDiff.Prod

import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Conley–Zehnder index of a Hamiltonian orbit in a symplectic vector space

Let $`(V, \omega)` be a finite-dimensional symplectic vector space,
$`H : \mathbb{R} \to V \to \mathbb{R}` a jointly $`C^2` time-dependent Hamiltonian and $`x` a
continuous path in $`V`. The propagator $`\Psi(t) = \operatorname{dysonSeriesLeft}(S, t)` of the
linearized Hamiltonian equation $`\zeta' = S_t \zeta`, $`S_t = dX_{H_t}(x(t))`, preserves $`\omega`
({name}`TauCeti.SymplecticForm.apply_dysonSeriesLeft_fderiv_hamiltonianVectorField`), and along an
orbit it is the derivative of the Hamiltonian evolution, $`\Psi(t) = d\varphi_{0,t}(x(0))`
({name}`TauCeti.SymplecticForm.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft`). On
$`[0, 1]` it is therefore a path of linear symplectic maps from the identity
({forward}`TauCeti.SymplecticForm.linearizedFlowPath`), and its Conley–Zehnder index
({name}`TauCeti.SymplecticForm.conleyZehnderIndex`) is the *Conley–Zehnder index of the orbit*
{forward}`TauCeti.SymplecticForm.orbitConleyZehnderIndex`. Its sign convention is that of the matrix
index {name}`TauCeti.GLSymplectic.conleyZehnderIndex`, read in bases in which $`\omega` has the
matrix $`J`. On a vector space no trivialization has to be chosen along a cap: the identity of $`V`
frames the tangent spaces along the whole orbit.

The index is the Conley–Zehnder index of the matrices of $`\Psi` in any symplectic basis
({name}`TauCeti.SymplecticForm.conleyZehnderIndex_eq`); no basis is part of the definition. When
$`x` is a one-periodic orbit of a one-periodic Hamiltonian and $`x(0)` is a nondegenerate fixed
point of the time-one map, the return map $`\Psi(1)` has no eigenvector for the eigenvalue $`1`
({forward}`TauCeti.SymplecticForm.eigenspace_linearizedFlowPath_one_eq_bot`), and so its matrix in
any basis has no eigenvalue $`1`
({forward}`TauCeti.SymplecticForm.finrank_eigenspace_toLin'_toMatrix_linearizedFlowPath_one_eq_zero`).
This is the endpoint condition that makes the orbit nondegenerate, and under it the index of the
orbit is an integer $`k` with $`(-1)^{n - k} = \operatorname{sign} \det(1 - \Psi(1))`,
$`2n = \dim V` ({forward}`TauCeti.SymplecticForm.exists_int_orbitConleyZehnderIndex_eq`).

Reversing time changes the sign of the index. For a Hamiltonian $`H` and a path $`x`, both of period
one, the linearized flow $`\Psi\lor` of the reflected Hamiltonian $`H\lor(t, y) = -H(-t, y)` along
the reflected path $`x\lor(t) = x(-t)` is $`\Psi\lor(t) = \Psi(-t) = \Psi(1 - t) \Psi(1)^{-1}`
({name}`TauCeti.dysonSeriesLeft_neg_comp_neg_mul_of_periodic`), so
$`\operatorname{CZ}(H\lor, x\lor) = -\operatorname{CZ}(H, x)`
({forward}`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_neg`). This is the sign by which the
gradings of the Floer theories of $`H` and $`H\lor` differ, as at the output end of a pair of pants
read in the coordinates of a positive end.

## Main definitions

* {forward}`TauCeti.SymplecticForm.linearizedFlowPath`: the propagator of the linearized Hamiltonian
  equation along $`x` on $`[0, 1]`, a path of linear symplectic maps from the identity.
* {forward}`TauCeti.SymplecticForm.orbitConleyZehnderIndex`: its Conley–Zehnder index.

## Main results

* {forward}`TauCeti.SymplecticForm.exists_int_orbitConleyZehnderIndex_eq`: the index of a
  nondegenerate orbit is an integer of the parity of its return map.
* {forward}`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_neg`: the reflection identity
  $`\operatorname{CZ}(H\lor, x\lor) = -\operatorname{CZ}(H, x)`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7*, AMS, 1999, Lectures 1 and 2 (the Conley–Zehnder index of a nondegenerate
  periodic orbit).
* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827–844.
-/

public section

noncomputable section

open Function Matrix Module
open scoped unitInterval NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {H : ℝ → V → ℝ} {x : ℝ → V}

/-- *The linearized Hamiltonian flow along a path.* For a jointly $`C^2` Hamiltonian {lean}`H` and a
continuous path {lean}`x`, the propagator $`t \mapsto \Psi(t)` of the linearized Hamiltonian
equation $`\zeta' = dX_{H_t}(x(t)) \zeta` on $`[0, 1]`, a path of linear maps from the identity to
the return map $`\Psi(1)`. Along an orbit of {lean}`H` it is $`t \mapsto d\varphi_{0,t}(x(0))`. -/
def linearizedFlowPath (hH : ContDiff ℝ 2 (uncurry H)) (hx : Continuous x) :
    Path (1 : V →L[ℝ] V)
      (dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) where
  toFun t := dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) t
  continuous_toFun :=
    (continuous_dysonSeriesLeft (ω.continuous_fderiv_hamiltonianVectorField_comp hH hx)).comp
      continuous_subtypeVal
  source' := by simp [dysonSeriesLeft_zero]
  target' := by simp

@[simp]
theorem linearizedFlowPath_apply (hH : ContDiff ℝ 2 (uncurry H)) (hx : Continuous x) (t : I) :
    ω.linearizedFlowPath hH hx t =
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) t :=
  (rfl)

/-- *The linearized Hamiltonian flow is symplectic.* Every map of the path
{name}`TauCeti.SymplecticForm.linearizedFlowPath` preserves {lean}`ω`. -/
theorem apply_linearizedFlowPath_apply (hH : ContDiff ℝ 2 (uncurry H)) (hx : Continuous x)
    (t : I) (u v : V) :
    ω (ω.linearizedFlowPath hH hx t u) (ω.linearizedFlowPath hH hx t v) = ω u v := by
  simpa only [linearizedFlowPath_apply, zero_add] using
    ω.apply_dysonSeriesLeft_fderiv_hamiltonianVectorField hH hx 0 t u v

/-- *The Conley–Zehnder index of a Hamiltonian orbit.* For a jointly $`C^2` Hamiltonian {lean}`H` on
a finite-dimensional symplectic vector space and a continuous path {lean}`x`, the Conley–Zehnder
index of the linearized Hamiltonian flow $`t \mapsto \Psi(t)` along {lean}`x` on $`[0, 1]`, read in
symplectic bases. -/
def orbitConleyZehnderIndex (hH : ContDiff ℝ 2 (uncurry H)) (hx : Continuous x) : ℝ :=
  ω.conleyZehnderIndex (ω.linearizedFlowPath hH hx) (ω.apply_linearizedFlowPath_apply hH hx)

/-- The Conley–Zehnder index of a Hamiltonian orbit is that of its linearized flow; in a
symplectic basis it is computed by {name}`TauCeti.SymplecticForm.conleyZehnderIndex_eq`. -/
theorem orbitConleyZehnderIndex_def (hH : ContDiff ℝ 2 (uncurry H)) (hx : Continuous x) :
    ω.orbitConleyZehnderIndex hH hx =
      ω.conleyZehnderIndex (ω.linearizedFlowPath hH hx) (ω.apply_linearizedFlowPath_apply hH hx) :=
  (rfl)

/-- *The return map of a nondegenerate orbit has no eigenvalue $`1`.* For a one-periodic orbit
{lean}`x` of a jointly $`C^2` time-dependent Hamiltonian whose suspended vector field is globally
Lipschitz, if $`x(0)` is a nondegenerate fixed point of the time-one map, then the endpoint
$`\Psi(1)` of the linearized flow fixes no nonzero vector. -/
theorem eigenspace_linearizedFlowPath_one_eq_bot (hH : ContDiff ℝ 2 (uncurry H)) {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    End.eigenspace (ω.linearizedFlowPath hH
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) 1 : V →ₗ[ℝ] V) 1 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hX hH hx
    hnd ?_
  rw [End.mem_eigenspace_iff, one_smul] at hv
  simpa using hv

/-- *The return matrix of a nondegenerate orbit has no eigenvalue $`1`.* In every basis, the matrix
of the endpoint $`\Psi(1)` of the linearized flow along a nondegenerate one-periodic orbit has no
eigenvector for the eigenvalue $`1`: the return map of the orbit is nondegenerate. -/
theorem finrank_eigenspace_toLin'_toMatrix_linearizedFlowPath_one_eq_zero
    (hH : ContDiff ℝ 2 (uncurry H)) {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) :
    finrank ℝ (End.eigenspace (toLin' (LinearMap.toMatrix b b (ω.linearizedFlowPath hH
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) 1 : V →ₗ[ℝ] V))) 1) = 0 := by
  rw [LinearMap.finrank_eigenspace_toLin'_toMatrix,
    ω.eigenspace_linearizedFlowPath_one_eq_bot hH hX hx hnd, finrank_bot]

/-- *The Conley–Zehnder index of a nondegenerate orbit is an integer.* For a one-periodic orbit
{lean}`x` of a jointly $`C^2` time-dependent Hamiltonian on a symplectic vector space of dimension
$`2n`, whose suspended vector field is globally Lipschitz, if $`x(0)` is a nondegenerate fixed point
of the time-one map, then the Conley–Zehnder index of {lean}`x` is an integer $`k` whose parity is
that of the return map $`\Psi(1)`: $`(-1)^{n - k} = \operatorname{sign} \det(1 - \Psi(1))`. -/
theorem exists_int_orbitConleyZehnderIndex_eq (hH : ContDiff ℝ 2 (uncurry H)) {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    ∃ k : ℤ, ω.orbitConleyZehnderIndex hH
        (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) = k ∧
      ((((finrank ℝ V / 2 : ℕ) : ℤ) - k).negOnePow : ℤ) =
        SignType.sign (LinearMap.det (1 - (ω.linearizedFlowPath hH
          (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) 1 : V →ₗ[ℝ] V))) := by
  have hB := ω.eigenspace_linearizedFlowPath_one_eq_bot hH hX hx hnd
  rw [Path.target] at hB ⊢
  exact ω.exists_int_conleyZehnderIndex_eq_of_one _ _ hB

/-- The Conley–Zehnder index of an orbit depends only on the Hamiltonian and the path, not on the
proofs of their regularity: equal Hamiltonians along equal paths have equal indices. -/
theorem orbitConleyZehnderIndex_congr {H' : ℝ → V → ℝ} {x' : ℝ → V}
    (hH : ContDiff ℝ 2 (uncurry H)) (hx : Continuous x) (hH' : ContDiff ℝ 2 (uncurry H'))
    (hx' : Continuous x') (hHH' : H = H') (hxx' : x = x') :
    ω.orbitConleyZehnderIndex hH hx = ω.orbitConleyZehnderIndex hH' hx' := by
  subst hHH' hxx'
  rfl

/-! ### Reflection -/

/-- *The reflection identity for Hamiltonian orbits.* Let {lean}`H` be a jointly $`C^2` Hamiltonian
of period one in time on a finite-dimensional symplectic vector space and {lean}`x` a continuous
path of period one, for instance a one-periodic orbit of {lean}`H`. The reflected Hamiltonian
$`H\lor(t, y) = -H(-t, y)` along the reflected path $`x\lor(t) = x(-t)` has the opposite
Conley–Zehnder index: $`\operatorname{CZ}(H\lor, x\lor) = -\operatorname{CZ}(H, x)`. When {lean}`x`
is an orbit of {lean}`H`, $`x\lor` is an orbit of $`H\lor`, so this compares the gradings of the
Floer theories of {lean}`H` and of $`H\lor`, as at the output end of a pair of pants read in its
positive end chart. -/
theorem orbitConleyZehnderIndex_comp_neg (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1)
    (hx : Continuous x) (hxp : Periodic x 1) :
    ω.orbitConleyZehnderIndex (H := fun t y ↦ -H (-t) y) hH.uncurry_neg_comp_neg
        (hx.comp continuous_neg) =
      -ω.orbitConleyZehnderIndex hH hx := by
  set S := fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) with hS_def
  -- The linearized equation along `x∨` has the reflected coefficient `S∨(t) = -S(-t)`.
  have hS (t : ℝ) : fderiv ℝ (ω.hamiltonianVectorField fun y ↦ -H (-t) y) (x (-t)) = -S (-t) := by
    rw [show (ω.hamiltonianVectorField fun y ↦ -H (-t) y) = -ω.hamiltonianVectorField (H (-t)) from
      funext (ω.hamiltonianVectorField_neg (H (-t))), fderiv_neg]
  have hper : Periodic S 1 := fun t ↦ by simp only [hS_def, hHp t, hxp t]
  rw [orbitConleyZehnderIndex_def, orbitConleyZehnderIndex_def]
  -- The propagators satisfy `Ψ∨(t) Ψ(1) = Ψ(1 - t)`.
  refine ω.conleyZehnderIndex_eq_neg_of_apply_apply_eq _ _ _ _ rfl fun t v ↦ ?_
  simp only [linearizedFlowPath_apply, unitInterval.coe_symm_eq, Function.comp_apply, hS]
  rw [← mul_apply_eq_comp, dysonSeriesLeft_neg_comp_neg_mul_of_periodic
    (ω.continuous_fderiv_hamiltonianVectorField_comp hH hx) hper]

end TauCeti.SymplecticForm
