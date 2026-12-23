/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The power maps of the Riemann sphere

For $`n \ne 0`, the power map $`z \mapsto z^n` of $`\mathbb{C}` extends to the Riemann sphere
{lean}`OnePoint ℂ` by sending $`\infty` to $`\infty`; this extension is Mathlib's
{name}`OnePoint.map`. In the affine chart it is $`z \mapsto z^n`, and in the inverted chart at
$`\infty` it is again $`w \mapsto w^n`, because $`({w^{-1}}^n)^{-1} = w^n`. So it is holomorphic, it
has local multiplicity $`n` at $`0` and at $`\infty`, and local multiplicity $`1` everywhere else,
where its derivative $`n z^{n - 1}` does not vanish.

Its fibre over $`0` is the single point $`0`, so its degree is $`n`, and its only possible branch
values are $`0` and $`\infty`. Together with the identity ($`n = 1`), these are the simplest finite
holomorphic maps of the sphere, and the basic examples of branched covers of the sphere with
few branch values: $`z \mapsto z^n` is the local model of every branched cover near a ramification
point of index $`n`.

The power map is the polynomial map of $`X^n`, so holomorphy, the local multiplicities away from
$`0`, the degree and the branch values are read off from the general polynomial maps of the sphere,
using that $`0` is the only critical point of $`X^n` when $`n \ge 2`, while $`X` has no critical
points.

## Main declarations

* {forward}`TauCeti.RiemannSurface.mdifferentiable_onePointMap_pow`: the extension of
  $`z \mapsto z^n` to the Riemann sphere is holomorphic.
* {forward}`TauCeti.RiemannSurface.localMultiplicity_onePointMap_pow_zero`,
  {forward}`TauCeti.RiemannSurface.localMultiplicity_onePointMap_pow_infty`,
  {forward}`TauCeti.RiemannSurface.localMultiplicity_onePointMap_pow_coe_of_ne_zero`: its local
  multiplicities are $`n` at $`0` and $`\infty`, and $`1` elsewhere.
* {forward}`TauCeti.RiemannSurface.FiniteHolomorphicMap.spherePow`: the power map as a finite
  holomorphic map of the Riemann sphere.
* {forward}`TauCeti.RiemannSurface.degree_onePointMap_pow`: it has degree $`n`.
* {forward}`TauCeti.RiemannSurface.ramificationDegree_onePointMap_pow`: it has ramification degree
  $`2(n - 1)`.
* {forward}`TauCeti.RiemannSurface.FiniteHolomorphicMap.branchValues_spherePow_subset`: its branch
  values lie in $`\{0, \infty\}`.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81,
  Springer, 1981, §1.5 (c) (the charts of the Riemann sphere) and §2 (the local behaviour of
  holomorphic maps, $`z \mapsto z^k`).
-/

public noncomputable section

open Filter Function OnePoint Polynomial Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface

variable {n : ℕ}

/-- The extension of $`X^n` to the Riemann sphere is the extension of $`z \mapsto z^n`. -/
private theorem onePointMap_eval_X_pow :
    (OnePoint.map fun z : ℂ ↦ (X ^ n : ℂ[X]).eval z) = OnePoint.map fun z : ℂ ↦ z ^ n := by
  simp

/-- *The power maps of the Riemann sphere are holomorphic.* For $`n \ne 0`, the extension of
$`z \mapsto z^n` to {lean}`OnePoint ℂ`, sending $`\infty` to $`\infty`, is holomorphic. -/
theorem mdifferentiable_onePointMap_pow (hn : n ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (OnePoint.map fun z : ℂ ↦ z ^ n) := by
  rw [← onePointMap_eval_X_pow]
  exact mdifferentiable_onePointMap_eval (by simp [Nat.pos_iff_ne_zero, hn])

/-- At a finite point {lean}`z`, the local multiplicity of the extension of $`z \mapsto z^n` to the
Riemann sphere is the order of vanishing of $`w \mapsto w^n - z^n` at {lean}`z`: both charts are the
affine chart. -/
private theorem localMultiplicity_onePointMap_pow_coe (z : ℂ) :
    localMultiplicity (OnePoint.map fun z : ℂ ↦ z ^ n) (z : OnePoint ℂ) =
      analyticOrderNatAt (fun w ↦ w ^ n - z ^ n) z := by
  simp [localMultiplicity_def]

/-- The extension of $`z \mapsto z^n` to the Riemann sphere has local multiplicity {lean}`n` at
$`0`. -/
@[simp]
theorem localMultiplicity_onePointMap_pow_zero :
    localMultiplicity (OnePoint.map fun z : ℂ ↦ z ^ n) ((0 : ℂ) : OnePoint ℂ) = n := by
  simpa [localMultiplicity_onePointMap_pow_coe] using localMultiplicity_pow_zero n

/-- The extension of $`z \mapsto z^n` to the Riemann sphere has local multiplicity {lean}`n` at
$`\infty`. For $`n \ne 0` it is $`w \mapsto w^n` in the inverted chart. For $`n = 0` it is $`0` at
$`0` and $`1` elsewhere there, and the multiplicity is $`0` by the convention for the analytic
order. -/
@[simp]
theorem localMultiplicity_onePointMap_pow_infty :
    localMultiplicity (OnePoint.map fun z : ℂ ↦ z ^ n) (∞ : OnePoint ℂ) = n := by
  rw [← onePointMap_eval_X_pow,
    localMultiplicity_onePointMap_eval_infty, natDegree_X_pow]

/-- Away from $`0` and $`\infty`, the extension of $`z \mapsto z^n` to the Riemann sphere has local
multiplicity $`1`: there the derivative $`n z^{n - 1}` does not vanish. -/
theorem localMultiplicity_onePointMap_pow_coe_of_ne_zero (hn : n ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    localMultiplicity (OnePoint.map fun z : ℂ ↦ z ^ n) (z : OnePoint ℂ) = 1 := by
  rw [← onePointMap_eval_X_pow]
  exact localMultiplicity_onePointMap_eval_coe_of_not_isRoot (by simp [derivative_X_pow, hn, hz])

namespace FiniteHolomorphicMap

/-- The *power map* $`z \mapsto z^n` of the Riemann sphere, for $`n \ne 0`, sending $`\infty` to
$`\infty`, as a finite holomorphic map: the polynomial map of $`X^n`. -/
def spherePow (hn : n ≠ 0) : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) :=
  spherePolynomial (p := X ^ n) (by simp [Nat.pos_iff_ne_zero, hn])

@[simp]
theorem coe_spherePow (hn : n ≠ 0) :
    ⇑(spherePow hn) = OnePoint.map fun z : ℂ ↦ z ^ n :=
  (coe_spherePolynomial _).trans onePointMap_eval_X_pow

/-- The branch values of the power map $`z \mapsto z^n` of the Riemann sphere lie in
$`\{0, \infty\}`. -/
theorem branchValues_spherePow_subset (hn : n ≠ 0) :
    (spherePow hn).branchValues ⊆ {((0 : ℂ) : OnePoint ℂ), ∞} := by
  refine (branchValues_spherePolynomial_subset _).trans (insert_subset_iff.2 ⟨by simp, ?_⟩)
  rintro _ ⟨_, hy, rfl⟩
  obtain ⟨z, hz, rfl⟩ := (mem_criticalValues_self_iff (by simp [derivative_X_pow, hn])).1 hy
  simp [derivative_X_pow, hn] at hz
  simp [hz, zero_pow hn]

end FiniteHolomorphicMap

/-- The power map $`z \mapsto z^n` of the Riemann sphere has degree {lean}`n`, the degree of $`X^n`.
-/
@[simp]
theorem degree_onePointMap_pow :
    degree (OnePoint.map fun z : ℂ ↦ z ^ n) = n := by
  rw [← onePointMap_eval_X_pow, degree_onePointMap_eval, natDegree_X_pow]

/-- The power map $`z \mapsto z^n` of the Riemann sphere has ramification degree $`2(n - 1)`: it
has local multiplicity {lean}`n` at $`0` and at $`\infty`, and $`1` everywhere else. -/
@[simp]
theorem ramificationDegree_onePointMap_pow (hn : n ≠ 0) :
    ramificationDegree (OnePoint.map fun z : ℂ ↦ z ^ n) = 2 * (n - 1) := by
  classical
  have hsupp : (support fun x ↦ localMultiplicity (OnePoint.map fun z : ℂ ↦ z ^ n) x - 1) ⊆
      (({((0 : ℂ) : OnePoint ℂ), ∞} : Finset (OnePoint ℂ)) : Set (OnePoint ℂ)) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => simp
    | coe z =>
      by_cases hz : z = 0
      · simp [hz]
      · simp [localMultiplicity_onePointMap_pow_coe_of_ne_zero hn hz] at hx
  rw [ramificationDegree_def, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_pair (coe_ne_infty 0)]
  simp [two_mul]

end TauCeti.RiemannSurface
