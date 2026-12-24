/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Energy
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import scripts.DocRoles

set_option doc.verso true

/-!
# The curvature of the linear perturbation $`q\,ds + p\,dt`

The curvature of a Hamiltonian perturbation $`K = K_s ds + K_t dt` is
$`R_K = \partial_s K_t - \partial_t K_s - \{K_s, K_t\}`
({name}`TauCeti.SymplecticForm.hamiltonianCurvature`), and the Poisson bracket term is what makes
the energy identity $`E = \omega(\partial_s u, \partial_t u) + d(K(u)) - R_K(u)` hold. This file
computes the simplest perturbation in which that term is the whole curvature: linear position and
momentum coordinates, constant in the domain.

On the phase space $`V \times V` with its standard symplectic form
$`\omega_0 = \Sigma dq_i \land dp_i` ({name}`TauCeti.stdSymplecticForm`), take
$`K = \langle a, q\rangle\,ds + \langle b, p\rangle\,dt`. Its components do not depend on the domain
point, so $`\partial_s K_t - \partial_t K_s = 0`, while the canonical Poisson bracket is
$`\{\langle a, q\rangle, \langle b, p\rangle\} = \langle a, b\rangle`
({name}`TauCeti.stdSymplecticForm_poissonBracket_inner_fst_inner_snd`). Hence

* the curvature is $`R_K = -\langle a, b\rangle`
  ({forward}`TauCeti.stdSymplecticForm_hamiltonianCurvature_inner_fst_inner_snd`);
* a constant map has energy density $`\omega_0(X_{K_s}, X_{K_t}) = \langle a, b\rangle = -R_K`
  ({forward}`TauCeti.stdSymplecticForm_floerEnergyDensity_inner_fst_inner_snd_fun_const`), as the
  energy identity requires of a map with no area and no boundary term.

For the plane $`(\mathbb{R}^2, dq \land dp)` and $`K = q\,ds + p\,dt` this reads
$`X_q = -\partial_p`, $`X_p = \partial_q`, $`\{q, p\} = 1`, $`R_K = -1`, and every constant map has
energy density $`1` ({forward}`TauCeti.stdSymplecticForm_hamiltonianVectorField_fst`,
{forward}`TauCeti.stdSymplecticForm_hamiltonianVectorField_snd`,
{forward}`TauCeti.stdSymplecticForm_hamiltonianCurvature_fst_snd`,
{forward}`TauCeti.stdSymplecticForm_floerEnergyDensity_fst_snd_fun_const`). A curvature
$`\partial_s K_t - \partial_t K_s` without the bracket term would vanish here, and the energy
identity would fail at constant maps.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 8.1 (Hamiltonian perturbations, their curvature and
  the energy identity).
-/

public section

namespace TauCeti

open scoped InnerProductSpace

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The perturbation $`K = \langle a, q\rangle\,ds + \langle b, p\rangle\,dt` on $`V \times V` has
curvature $`R_K = -\langle a, b\rangle`. -/
theorem stdSymplecticForm_hamiltonianCurvature_inner_fst_inner_snd (a b : V) (z : ℝ × ℝ)
    (x : V × V) :
    (stdSymplecticForm (V := V)).hamiltonianCurvature (fun _ y ↦ ⟪a, y.1⟫_ℝ)
      (fun _ y ↦ ⟪b, y.2⟫_ℝ) z x = -⟪a, b⟫_ℝ := by
  simp

/-- For the perturbation $`K = \langle a, q\rangle\,ds + \langle b, p\rangle\,dt` on $`V \times V`,
every constant map has Floer energy density {lean}`⟪a, b⟫_ℝ`, which is $`-R_K`. -/
theorem stdSymplecticForm_floerEnergyDensity_inner_fst_inner_snd_fun_const (a b : V) (x : V × V)
    (z : ℝ × ℝ) :
    (stdSymplecticForm (V := V)).floerEnergyDensity (fun _ y ↦ ⟪a, y.1⟫_ℝ)
      (fun _ y ↦ ⟪b, y.2⟫_ℝ) (fun _ ↦ x) z = ⟪a, b⟫_ℝ := by
  simp

end InnerProductSpace

section Plane

/-- On $`(\mathbb{R}^2, dq \land dp)` the position $`q` has Hamiltonian vector field
$`X_q = -\partial_p`.
-/
theorem stdSymplecticForm_hamiltonianVectorField_fst (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField Prod.fst x = (0, -1) := by
  simpa using stdSymplecticForm_hamiltonianVectorField_inner_fst (1 : ℝ) x

/-- On $`(\mathbb{R}^2, dq \land dp)` the momentum $`p` has Hamiltonian vector field
$`X_p = \partial_q`. -/
theorem stdSymplecticForm_hamiltonianVectorField_snd (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianVectorField Prod.snd x = (1, 0) := by
  simpa using stdSymplecticForm_hamiltonianVectorField_inner_snd (1 : ℝ) x

/-- On $`(\mathbb{R}^2, dq \land dp)` the perturbation $`K = q\,ds + p\,dt` has curvature
$`R_K = -1`.
-/
theorem stdSymplecticForm_hamiltonianCurvature_fst_snd (z : ℝ × ℝ) (x : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).hamiltonianCurvature (fun _ ↦ Prod.fst) (fun _ ↦ Prod.snd) z x =
      -1 := by
  simpa using stdSymplecticForm_hamiltonianCurvature_inner_fst_inner_snd (1 : ℝ) 1 z x

/-- On $`(\mathbb{R}^2, dq \land dp)`, for the perturbation $`K = q\,ds + p\,dt`, every constant map
has Floer energy density $`\omega(X_q, X_p) = 1 = -R_K`. -/
theorem stdSymplecticForm_floerEnergyDensity_fst_snd_fun_const (x : ℝ × ℝ) (z : ℝ × ℝ) :
    (stdSymplecticForm (V := ℝ)).floerEnergyDensity (fun _ ↦ Prod.fst) (fun _ ↦ Prod.snd)
      (fun _ ↦ x) z = 1 := by
  simpa using stdSymplecticForm_floerEnergyDensity_inner_fst_inner_snd_fun_const (1 : ℝ) 1 x z

end Plane

end TauCeti
