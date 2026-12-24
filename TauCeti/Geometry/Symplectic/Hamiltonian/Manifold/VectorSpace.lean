/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian flows of a symplectic vector space as manifold flows

Let $`(V, \omega)` be a finite-dimensional symplectic vector space and $`H : V \to \mathbb{R}` a
Hamiltonian whose vector field $`X_H`, $`\omega(X_H, \cdot) = dH`
({name}`TauCeti.SymplecticForm.hamiltonianVectorField`), is globally Lipschitz, with flow
$`\varphi_t` ({name}`TauCeti.SymplecticForm.hamiltonianFlow`). The same data read on $`V` as a
manifold modelled on itself, with the constant symplectic form
{name}`TauCeti.SymplecticForm.constSmooth` of $`\omega`, have the Hamiltonian
vector field of the manifold theory
({name}`TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth`). This file identifies the two
flows:

* the orbits of $`\varphi_t` are integral curves of the Hamiltonian vector field of $`\omega` viewed
  as a constant form on the manifold $`V`
  ({forward}`TauCeti.SymplecticForm.isMIntegralCurve_hamiltonianFlow_constSmooth`);
* the Hamiltonian vector field of $`\omega` viewed as a constant form on the manifold $`V` is
  complete as soon as $`X_H` is globally Lipschitz
  ({forward}`TauCeti.SymplecticForm.isCompleteVectorField_hamiltonianVectorField_constSmooth`);
* for a $`C^2` Hamiltonian its flow is $`\varphi_t`
  ({forward}`TauCeti.SymplecticForm.flowOf_hamiltonianVectorField_constSmooth`).

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, §3.1 (Hamiltonian flows).
-/

public section

noncomputable section

open Set
open scoped Manifold NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {H : V → ℝ} {L : ℝ≥0}

/-- The orbits of the Hamiltonian flow of the linear theory are integral curves of the Hamiltonian
vector field of the constant symplectic form. -/
theorem isMIntegralCurve_hamiltonianFlow_constSmooth
    (hX : LipschitzWith L (ω.hamiltonianVectorField H)) (x : V) :
    IsMIntegralCurve (fun t ↦ ω.hamiltonianFlow H hX t x)
      (ω.constSmooth.hamiltonianVectorField H) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, isMIntegralCurveOn_iff_isIntegralCurveOn,
    hamiltonianVectorField_constSmooth]
  exact fun t _ ↦ (ω.hasDerivAt_hamiltonianFlow H hX x t).hasDerivWithinAt

/-- The Hamiltonian vector field of a constant symplectic form is complete when the Hamiltonian
vector field of the linear theory is globally Lipschitz. -/
theorem isCompleteVectorField_hamiltonianVectorField_constSmooth
    (hX : LipschitzWith L (ω.hamiltonianVectorField H)) :
    IsCompleteVectorField (ω.constSmooth.hamiltonianVectorField H) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨_, by simp, ω.isMIntegralCurve_hamiltonianFlow_constSmooth hX x⟩

/-- *The two Hamiltonian flows agree.* For a $`C^2` Hamiltonian with globally Lipschitz vector
field, the flow of the Hamiltonian vector field of the constant symplectic form
{lean}`ω.constSmooth` is the Hamiltonian flow of the linear theory. -/
theorem flowOf_hamiltonianVectorField_constSmooth (hH : ContDiff ℝ 2 H)
    (hX : LipschitzWith L (ω.hamiltonianVectorField H)) (t : ℝ) :
    flowOf (ω.constSmooth.hamiltonianVectorField H) t = ω.hamiltonianFlow H hX t := by
  funext x
  have hv := (isNondegenerate_constSmooth ω).contMDiff_hamiltonianVectorField (n := 1) (by simp)
    (by simpa [one_add_one_eq_two] using hH.contMDiff)
  simpa using
    flowOf_eq_of_isMIntegralCurve hv (ω.isMIntegralCurve_hamiltonianFlow_constSmooth hX x) t

end TauCeti.SymplecticForm
