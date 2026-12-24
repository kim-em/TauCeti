/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# The intersection form on middle-degree de Rham cohomology

Let $`M` be a compact oriented boundaryless manifold of dimension $`k + k`. The wedge product
$`H^k_{dR}(M) \times H^k_{dR}(M) \to H^{k+k}_{dR}(M)` followed by integration is the bilinear form

$`Q([\varphi], [\psi]) = \int_M \varphi \land \psi`

on the middle-degree de Rham cohomology ({forward}`TauCeti.deRhamCohomology.intersectionForm`), the
real intersection form of $`M`. On a closed oriented four-manifold ($`k = 2`) its positive and
negative indices of inertia are the Betti numbers $`b_2^+` and $`b_2^-`, which enter the index of
the Seiberg–Witten deformation complex and the chamber structure of the Seiberg–Witten invariant
when $`b_2^+ = 1`.

* On the classes of closed forms the form is $`\int_M \varphi \land \psi`
  ({forward}`TauCeti.deRhamCohomology.intersectionForm_mk`).
* Through the comparison map $`H^k_c(M) \to H^k_{dR}(M)`, which is bijective on a compact manifold,
  it is the Poincaré pairing
  ({forward}`TauCeti.deRhamCohomology.intersectionForm_toDeRhamCohomology`).
* It is graded symmetric, $`Q(y, x) = (-1)^{k k} Q(x, y)`
  ({forward}`TauCeti.deRhamCohomology.intersectionForm_swap`), and in particular symmetric for even
  $`k` ({forward}`TauCeti.deRhamCohomology.isSymm_intersectionForm`).
* It is nondegenerate in every middle degree, by Poincaré duality
  ({forward}`TauCeti.deRhamCohomology.intersectionForm_nondegenerate`).

For $`k = 1` on a closed oriented surface it is the reduced Atiyah–Bott form
{name (scope := "TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Reduced")}`TauCeti.deRhamCohomology.atiyahBottForm`.

## References

* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, GTM 82, §5 (Poincaré duality).
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press
  (1990), §1.1.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.deRhamCohomology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] {k : ℕ}
  (o : Manifold.Orientation I M (Fin (k + k)))

/-- The *intersection form* $`Q([\varphi], [\psi]) = \int_M \varphi \land \psi` on the middle-degree
de Rham cohomology of a compact oriented boundaryless manifold of dimension $`k + k`: the wedge
product $`H^k \times H^k \to H^{k+k}` followed by integration. -/
def intersectionForm : LinearMap.BilinForm ℝ (deRhamCohomology I M k) :=
  (wedge I M k k).compr₂ (integral o)

theorem intersectionForm_apply (x y : deRhamCohomology I M k) :
    intersectionForm o x y = integral o (wedge I M k k x y) :=
  (rfl)

/-- On the classes of two closed forms, the intersection form is $`\int_M \varphi \land \psi`. -/
@[simp]
theorem intersectionForm_mk (φ ψ : closedForms I M k) :
    intersectionForm o (mk I k φ) (mk I k ψ) =
      integralTopForm o (RoughForm.wedge (φ.val : RoughForm I M ℝ k) ψ.val.val) := by
  rw [intersectionForm_apply, wedge_mk, integral_mk, SmoothForm.coe_wedge]

/-- *The intersection form is the Poincaré pairing.* On a compact manifold the comparison map
$`H^k_c(M) \to H^k_{dR}(M)` is bijective
({name}`TauCeti.compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective`), and the
intersection form of a class {lean}`x` and the image of a compactly supported class {lean}`y` is the
Poincaré pairing of {lean}`x` and {lean}`y`. -/
theorem intersectionForm_toDeRhamCohomology (x : deRhamCohomology I M k)
    (y : compactlySupportedDeRhamCohomology I M k) :
    intersectionForm o x (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M k y) =
      poincarePairing I M o x y := by
  obtain ⟨φ, rfl⟩ := mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I k y
  rw [compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk, intersectionForm_mk,
    poincarePairing_mk]

/-- *The intersection form is graded symmetric*: $`Q(y, x) = (-1)^{k k} Q(x, y)`. -/
theorem intersectionForm_swap (x y : deRhamCohomology I M k) :
    intersectionForm o y x = (-1 : ℝ) ^ (k * k) * intersectionForm o x y := by
  obtain ⟨φ, rfl⟩ := mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := mk_surjective I k y
  rw [intersectionForm_mk, intersectionForm_mk, ← SmoothForm.coe_wedge, ← SmoothForm.coe_wedge,
    SmoothForm.wedge_eq_neg_one_pow_smul_wedge_comm ψ.val, Submodule.coe_smul,
    integralTopForm_smul]

/-- *The intersection form is symmetric in even middle degree.* -/
theorem isSymm_intersectionForm (hk : Even k) : (intersectionForm o).IsSymm :=
  LinearMap.BilinForm.isSymm_def.2 fun x y ↦ by
    rw [intersectionForm_swap o x y, (hk.mul_right k).neg_one_pow, one_mul]

/-- *The intersection form is nondegenerate* (Poincaré duality), in every middle degree. -/
theorem intersectionForm_nondegenerate : (intersectionForm o).Nondegenerate := by
  -- Separating on the left is injectivity of the Poincaré pairing; the graded symmetry
  -- `TauCeti.deRhamCohomology.intersectionForm_swap` transfers it to the right.
  have hleft : (intersectionForm o).SeparatingLeft := fun x hx ↦
    (bijective_poincarePairing (k := k) (l := k) o).1 (LinearMap.ext fun y ↦ by
      rw [← intersectionForm_toDeRhamCohomology, hx, map_zero, LinearMap.zero_apply])
  refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
  rw [intersectionForm_swap, hy, mul_zero]

end TauCeti.deRhamCohomology
