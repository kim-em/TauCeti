/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit.Basic
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import scripts.DocRoles

set_option doc.verso true

/-!
# The parity of closed orbits and the even-cover criterion

Let $`(\alpha, \omega)` be a stable Hamiltonian structure with complete characteristic flow, for
instance a contact form $`\alpha` with $`\omega = d\alpha`, whose closed orbits are the closed Reeb
orbits, and let $`\gamma` be a closed orbit with linearized return map $`A_{\gamma}` on the
hyperplane $`\xi = \ker \alpha`. The characteristic polynomial of $`A_{\gamma}` does not depend on
the periodic trajectory representing $`\gamma`
({forward}`TauCeti.SmoothForm.IsStableHamiltonian.returnCharpoly`), and neither does the sign of
$`\det (1 - A_{\gamma})`. This sign is the *parity* of $`\gamma`
({forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity`): it is nonzero exactly when
$`\gamma` is nondegenerate, and then equals $`(-1)^i_+`, where $`i_+` is the number of real
eigenvalues of $`A_{\gamma}` in $`(1, \infty)`, counted with algebraic multiplicity. In a
trivialization of $`\xi` along $`\gamma`, the linearized flow is a path of symplectic matrices from
the identity to a matrix conjugate to $`A_{\gamma}`, so when $`\xi` has dimension $`2n - 2` the
matrix identity
{name (scope := "TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Parity")}`TauCeti.GLSymplectic.exists_int_conleyZehnderIndex_eq_of_one`
identifies this sign with $`(-1)^{\operatorname{CZ}(\gamma) + n - 3}`; this file uses no
trivialization.

The parity of an iterate is governed by the eigenvalues of $`A_{\gamma}` in $`(-1, 0)`. Write
$`N_{\gamma}` for their number, counted with algebraic multiplicity. If the $`k`-fold iterate
$`\gamma^k` is nondegenerate, then

$`\operatorname{parity}(\gamma^k) = \operatorname{parity}(\gamma) \cdot (-1)^{(k + 1) N_{\gamma}}`

({forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity_iterate`). The sign formula
{name}`LinearMap.sign_det_one_sub_pow` expresses the parity of $`\gamma^k` through the eigenvalues
in $`(-\infty, -1)` instead; the two counts have the same parity because $`\det A_{\gamma} = 1`, the
return map being a linear symplectomorphism of $`(\xi, \omega)`
({name}`LinearMap.neg_one_pow_card_filter_lt_neg_one_of_det_pos`). Hence the parity of $`\gamma^k`
differs from that of $`\gamma` exactly when $`k` is even and $`N_{\gamma}` is odd
({forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity_iterate_ne_iff`). Applied to the
primitive orbit underlying $`\gamma`, this is the even-cover criterion of Eliashberg–Givental–Hofer
and Pardon: a nondegenerate closed orbit has a parity different from that of its underlying simple
orbit if and only if its multiplicity is even and the return map of the simple orbit has an odd
number of eigenvalues in $`(-1, 0)`
({forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity_ne_orbitParity_primitive_iff`).
Eliashberg–Givental–Hofer call these orbits bad; the description of bad orbits through the action of
the covering group on orientation lines is not formalized here. For example, in dimension three the
double cover of a negative hyperbolic orbit, with eigenvalues $`\lambda \in (-1, 0)` and
$`1 / \lambda`, changes parity, while the double covers of elliptic and positive hyperbolic orbits
do not.

## Main definitions

* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.returnCharpoly`: the characteristic polynomial of
  the linearized return map of a closed orbit.
* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity`: the sign of
  $`\det (1 - A_{\gamma})`.

## Main results

* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity_ne_zero_iff`: the parity is nonzero
  exactly for nondegenerate orbits.
* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.det_periodicLinearizedReturn`: the return map has
  determinant $`1`.
* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity_eq_neg_one_pow`: the parity is
  $`(-1)^i_+`.
* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity_iterate`: the parity of an iterate.
* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity_iterate_ne_iff` and
  {forward}`TauCeti.SmoothForm.IsStableHamiltonian.orbitParity_ne_orbitParity_primitive_iff`: the
  even-cover criterion.

## References

* Y. Eliashberg, A. Givental and H. Hofer, _Introduction to symplectic field theory_, Geom. Funct.
  Anal. (2000), Special Volume, Part II, 560–673, Lemma 1.8.8 and Remark 1.9.2.
* J. Pardon, _Contact homology and virtual fundamental cycles_, J. Amer. Math. Soc. *32*
  (2019), 825–919, Definitions 2.48 and 2.49 and (2.59).
-/

public section

open Polynomial

namespace TauCeti.SmoothForm

namespace IsStableHamiltonian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2} (h : α.IsStableHamiltonian ω)
  (hc : IsCompleteVectorField (α.characteristicVectorField ω))

/-- The characteristic polynomial of the linearized return map of a closed orbit {lean}`γ` on
the hyperplane $`\xi = \ker \alpha`, common to all periodic trajectories representing {lean}`γ`. -/
noncomputable def returnCharpoly (γ : Flow.ClosedOrbit (h.characteristicFlow hc)) : ℝ[X] :=
  (h.periodicLinearizedReturn hc (Flow.ClosedOrbit.mk_surjective γ).choose).charpoly

@[simp]
theorem returnCharpoly_mk (δ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.returnCharpoly hc (Flow.ClosedOrbit.mk δ) = (h.periodicLinearizedReturn hc δ).charpoly :=
  h.charpoly_periodicLinearizedReturn_eq_of_mk_eq hc (Flow.ClosedOrbit.mk_surjective _).choose_spec

/-- The return map of the {lean}`k`-fold iterate of a closed orbit has the characteristic
polynomial of the {lean}`k`-th power of the return map of the orbit. -/
theorem returnCharpoly_iterate_mk (δ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (k : ℕ+) :
    h.returnCharpoly hc ((Flow.ClosedOrbit.mk δ).iterate k) =
      (h.periodicLinearizedReturn hc δ ^ (k : ℕ)).charpoly := by
  rw [Flow.ClosedOrbit.iterate_mk, returnCharpoly_mk,
    h.charpoly_periodicLinearizedReturn_iterate hc δ k]

/-- A closed orbit is nondegenerate exactly when $`1` is not a root of the characteristic
polynomial of its return map. -/
theorem isNondegenerateOrbit_iff_eval_one_returnCharpoly_ne_zero
    (γ : Flow.ClosedOrbit (h.characteristicFlow hc)) :
    h.IsNondegenerateOrbit hc γ ↔ (h.returnCharpoly hc γ).eval 1 ≠ 0 := by
  induction γ using Flow.ClosedOrbit.ind with | h δ => _
  rw [isNondegenerateOrbit_mk_iff, returnCharpoly_mk, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    IsRoot.def]

/-- The *parity* of a closed orbit {lean}`γ`: the sign of $`\det (1 - A_{\gamma})` for its
linearized return map $`A_{\gamma}` on the hyperplane $`\xi = \ker \alpha`. It is nonzero exactly
when {lean}`γ` is nondegenerate. -/
noncomputable def orbitParity (γ : Flow.ClosedOrbit (h.characteristicFlow hc)) : SignType :=
  SignType.sign ((h.returnCharpoly hc γ).eval 1)

/-- The parity of a closed orbit is the sign of the characteristic polynomial of its return
map evaluated at $`1`. -/
theorem orbitParity_def (γ : Flow.ClosedOrbit (h.characteristicFlow hc)) :
    h.orbitParity hc γ = SignType.sign ((h.returnCharpoly hc γ).eval 1) :=
  (rfl)

/-- The parity of the closed orbit of a periodic trajectory {lean}`δ` is the sign of
$`\det (1 - A_{\delta})`. -/
@[simp]
theorem orbitParity_mk (δ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.orbitParity hc (Flow.ClosedOrbit.mk δ) =
      SignType.sign (1 - h.periodicLinearizedReturn hc δ).det := by
  rw [orbitParity_def, returnCharpoly_mk, LinearMap.eval_charpoly, map_one]

/-- The parity of the {lean}`k`-fold iterate of the closed orbit of a periodic trajectory {lean}`δ`
is the sign of $`\det (1 - A_{\delta}^k)`. -/
theorem orbitParity_iterate_mk (δ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (k : ℕ+) :
    h.orbitParity hc ((Flow.ClosedOrbit.mk δ).iterate k) =
      SignType.sign (1 - h.periodicLinearizedReturn hc δ ^ (k : ℕ)).det := by
  rw [orbitParity_def, returnCharpoly_iterate_mk, LinearMap.eval_charpoly, map_one]

/-- The parity of a closed orbit is nonzero exactly when the orbit is nondegenerate. -/
theorem orbitParity_ne_zero_iff (γ : Flow.ClosedOrbit (h.characteristicFlow hc)) :
    h.orbitParity hc γ ≠ 0 ↔ h.IsNondegenerateOrbit hc γ := by
  rw [orbitParity_def, sign_ne_zero, isNondegenerateOrbit_iff_eval_one_returnCharpoly_ne_zero]

/-- The closed orbit of a periodic trajectory {lean}`δ` is nondegenerate exactly when
$`\det (1 - A_{\delta}) \ne 0`. -/
theorem isNondegenerateOrbit_mk_iff_det_one_sub_ne_zero
    (δ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.IsNondegenerateOrbit hc (Flow.ClosedOrbit.mk δ) ↔
      (1 - h.periodicLinearizedReturn hc δ).det ≠ 0 := by
  rw [← orbitParity_ne_zero_iff, orbitParity_mk, sign_ne_zero]

/-- The {lean}`k`-fold iterate of the closed orbit of a periodic trajectory {lean}`δ` is
nondegenerate exactly when $`\det (1 - A_{\delta}^k) \ne 0`. -/
theorem isNondegenerateOrbit_iterate_mk_iff_det_one_sub_ne_zero
    (δ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (k : ℕ+) :
    h.IsNondegenerateOrbit hc ((Flow.ClosedOrbit.mk δ).iterate k) ↔
      (1 - h.periodicLinearizedReturn hc δ ^ (k : ℕ)).det ≠ 0 := by
  rw [← orbitParity_ne_zero_iff, orbitParity_iterate_mk, sign_ne_zero]

/-- The linearized return map of a periodic trajectory is a linear symplectomorphism of the
hyperplane $`\xi = \ker \alpha`, so its determinant is $`1`. -/
@[simp]
theorem det_periodicLinearizedReturn (δ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    (h.periodicLinearizedReturn hc δ).det = 1 := by
  rw [periodicLinearizedReturn_def, ← toLinearMap_linearizedReturnEquiv]
  exact (h.isSymplectomorphism_linearizedReturnEquiv _ _).det_eq_one

/-- The parity of a nondegenerate closed orbit is $`(-1)^i_+`, where $`i_+` is the number of
real eigenvalues of its return map in $`(1, \infty)`, counted with algebraic multiplicity. -/
theorem orbitParity_eq_neg_one_pow {γ : Flow.ClosedOrbit (h.characteristicFlow hc)}
    (hγ : h.IsNondegenerateOrbit hc γ) :
    h.orbitParity hc γ = (-1) ^ ((h.returnCharpoly hc γ).roots.filter (1 < ·)).card := by
  induction γ using Flow.ClosedOrbit.ind with | h δ => _
  rw [isNondegenerateOrbit_mk_iff_det_one_sub_ne_zero] at hγ
  rw [orbitParity_mk, LinearMap.sign_det_one_sub _ hγ, returnCharpoly_mk]

/-- *The parity of an iterate.* If the {lean}`k`-fold iterate $`\gamma^k` of a closed orbit
{lean}`γ` is nondegenerate, then
$`\operatorname{parity}(\gamma^k) = \operatorname{parity}(\gamma) \cdot (-1)^{(k + 1) N_{\gamma}}`,
where $`N_{\gamma}` is the number of real eigenvalues of the return map of {lean}`γ` in $`(-1, 0)`,
counted with algebraic multiplicity. -/
theorem orbitParity_iterate {γ : Flow.ClosedOrbit (h.characteristicFlow hc)} {k : ℕ+}
    (hγ : h.IsNondegenerateOrbit hc (γ.iterate k)) :
    h.orbitParity hc (γ.iterate k) = h.orbitParity hc γ *
      (-1) ^ (((k : ℕ) + 1) *
        ((h.returnCharpoly hc γ).roots.filter (· ∈ Set.Ioo (-1) 0)).card) := by
  induction γ using Flow.ClosedOrbit.ind with | h δ => _
  rw [orbitParity_iterate_mk,
    h.orbitParity_eq_neg_one_pow hc (h.isNondegenerateOrbit_of_iterate hc hγ),
    LinearMap.sign_det_one_sub_pow _ k
      ((h.isNondegenerateOrbit_iterate_mk_iff_det_one_sub_ne_zero hc δ k).1 hγ),
    returnCharpoly_mk]
  congr 1
  rcases Nat.even_or_odd (k : ℕ) with he | ho
  · -- For even `k`, `1 + A` is invertible for the return map `A`, and `det A = 1` relates its
    -- eigenvalues in `(-∞, -1)` to those in `(-1, 0)`.
    have hneg := LinearMap.det_one_add_ne_zero_of_det_one_sub_pow_ne_zero _ he
      ((h.isNondegenerateOrbit_iterate_mk_iff_det_one_sub_ne_zero hc δ k).1 hγ)
    rw [pow_mul', pow_mul', LinearMap.neg_one_pow_card_filter_lt_neg_one_of_det_pos _
      (by rw [h.det_periodicLinearizedReturn hc δ]; exact one_pos) hneg]
  · -- For odd `k`, both sides are even powers of `-1`.
    rw [pow_mul, pow_mul, ho.add_one.neg_one_pow, one_pow, one_pow]

/-- *The even-cover criterion for iterates.* If the {lean}`k`-fold iterate $`\gamma^k` of a closed
orbit {lean}`γ` is nondegenerate, its parity differs from that of {lean}`γ` exactly when {lean}`k`
is even and the return map of {lean}`γ` has an odd number of real eigenvalues in $`(-1, 0)`, counted
with algebraic multiplicity. -/
theorem orbitParity_iterate_ne_iff {γ : Flow.ClosedOrbit (h.characteristicFlow hc)} {k : ℕ+}
    (hγ : h.IsNondegenerateOrbit hc (γ.iterate k)) :
    h.orbitParity hc (γ.iterate k) ≠ h.orbitParity hc γ ↔
      Even (k : ℕ) ∧ Odd ((h.returnCharpoly hc γ).roots.filter (· ∈ Set.Ioo (-1) 0)).card := by
  have h0 : h.orbitParity hc γ ≠ 0 :=
    (h.orbitParity_ne_zero_iff hc γ).2 (h.isNondegenerateOrbit_of_iterate hc hγ)
  rw [h.orbitParity_iterate hc hγ, ne_eq, mul_eq_left₀ h0, neg_one_pow_eq_one_iff_even (by decide),
    Nat.even_mul, Nat.even_add_one, ← Nat.not_even_iff_odd]
  tauto

/-- *The even-cover criterion.* A nondegenerate closed orbit {lean}`γ` has a parity different from
that of its underlying primitive orbit $`\gamma_0` exactly when its multiplicity is even and the
return map of $`\gamma_0` has an odd number of real eigenvalues in $`(-1, 0)`, counted with
algebraic multiplicity. -/
theorem orbitParity_ne_orbitParity_primitive_iff {γ : Flow.ClosedOrbit (h.characteristicFlow hc)}
    (hγ : h.IsNondegenerateOrbit hc γ) :
    h.orbitParity hc γ ≠ h.orbitParity hc γ.primitive ↔
      Even (γ.multiplicity : ℕ) ∧
        Odd ((h.returnCharpoly hc γ.primitive).roots.filter (· ∈ Set.Ioo (-1) 0)).card := by
  have hne := h.orbitParity_iterate_ne_iff hc (γ := γ.primitive) (k := γ.multiplicity)
    (by rwa [γ.primitive_iterate_multiplicity])
  rwa [γ.primitive_iterate_multiplicity] at hne

end IsStableHamiltonian

end TauCeti.SmoothForm
