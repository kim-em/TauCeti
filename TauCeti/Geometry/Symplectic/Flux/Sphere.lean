/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Sphere
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.Kernel
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
import TauCeti.Geometry.Sphere.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian diffeomorphisms of spheres

On a compact symplectic manifold $`(M, \sigma)`, the endpoint flux identifies the quotient of the
group $`G_{\sigma}` of final maps of symplectic isotopies by the Hamiltonian group
$`\operatorname{Ham}(M, \sigma)` with $`H^1_{dR}(M) / \Gamma_{\sigma}`
({name}`TauCeti.quotientHamiltonianGroupEquiv`). The unit sphere $`S^n` of an $`(n + 1)`-dimensional
real inner product space, for $`n \ge 2`, is compact and has $`H^1_{dR}(S^n) = 0`
({name}`TauCeti.subsingleton_deRhamCohomology_sphere_one`). So the flux of every symplectic isotopy
of a sphere vanishes and

$`\operatorname{Ham}(S^n, \sigma) = G_{\sigma}`

for every symplectic form $`\sigma`
({forward}`TauCeti.hamiltonianGroup_eq_isotopyStabilizer_sphere`). Among these spheres only $`S^2`
carries a symplectic form, and for its area form $`\sigma_x(v, w) = x \cdot (v \times w)`
({name}`TauCeti.sphereAreaForm`) this says that every diffeomorphism of $`S^2` joined to the
identity by a smooth isotopy through area-preserving diffeomorphisms is Hamiltonian
({forward}`TauCeti.hamiltonianGroup_sphereAreaForm`).

## Main results

* {forward}`TauCeti.hamiltonianGroup_eq_isotopyStabilizer_sphere`: for a symplectic form on a sphere
  of dimension at least two, $`\operatorname{Ham}(S^n, \sigma) = G_{\sigma}`.
* {forward}`TauCeti.hamiltonianGroup_sphereAreaForm`:
  $`\operatorname{Ham}(S^2, \sigma) = G_{\sigma}` for the area form of $`S^2`.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the flux homomorphism and its kernel).
* Augustin Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II.
-/

public section

noncomputable section

open Metric Module
open scoped Manifold

namespace TauCeti

open SmoothForm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- *Symplectic isotopies of spheres are Hamiltonian.* For a symplectic form {lean}`σ` on the unit
sphere $`S^n` of an $`(n + 1)`-dimensional real inner product space with $`n \ge 2`, the Hamiltonian
group $`\operatorname{Ham}(S^n, \sigma)` is the whole group $`G_{\sigma}` of final maps of
diffeotopies preserving {lean}`σ`, because $`H^1_{dR}(S^n) = 0`. -/
theorem hamiltonianGroup_eq_isotopyStabilizer_sphere (hn : 1 < n)
    {σ : SmoothTwoForm (𝓡 n) (sphere (0 : E) 1)} (hσ : σ.IsSymplectic) :
    hamiltonianGroup σ = isotopyStabilizer σ := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : NeZero n := ⟨by omega⟩
  have := subsingleton_deRhamCohomology_sphere_one (E := E) hn
  exact hamiltonianGroup_eq_isotopyStabilizer hσ

/-- *Area-preserving isotopies of the two-sphere are Hamiltonian.* For the area form
$`\sigma_x(v, w) = x \cdot (v \times w)` of the unit sphere $`S^2 \subset \mathbb{R}^3`, the
Hamiltonian group $`\operatorname{Ham}(S^2, \sigma)` is the whole group $`G_{\sigma}` of final maps
of diffeotopies preserving $`\sigma`. -/
theorem hamiltonianGroup_sphereAreaForm :
    hamiltonianGroup sphereAreaForm = isotopyStabilizer sphereAreaForm :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  hamiltonianGroup_eq_isotopyStabilizer_sphere one_lt_two isSymplectic_sphereAreaForm

end TauCeti
