/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Geometry.Variational.PolynomialJet.Bicomplex
public import TauCeti.Geometry.Variational.PolynomialJet.Euler
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Data.Finsupp.Multiset
import scripts.DocRoles

set_option doc.verso true

/-!
# Noether's first theorem for polynomial jets

A characteristic $`Q = (Q^a)_a` is a _divergence symmetry_ of a Lagrangian $`L` when its prolonged
evolutionary derivation changes $`L` by a total divergence,
$`\operatorname{pr} Q (L) = \sum_i D_i K^i`. The first variation formula
$`\operatorname{pr} Q (L) = \sum_a Q^a E_a(L) + \sum_i D_i \Theta^i` then shows that the _Noether
current_ $`\Theta - K` satisfies

$`\sum_i D_i (\Theta - K)^i = -\sum_a Q^a E_a(L)`,

so it is conserved on solutions of the Euler–Lagrange equations. Conversely, whenever
$`\sum_a Q^a E_a(L)` is a total divergence, $`Q` is a divergence symmetry.

The current is not unique. Replacing $`L` by $`L + \sum_i D_i B^i` shifts both $`\Theta` and $`K` by
$`\operatorname{pr}(Q, B)`, leaving $`\Theta - K` unchanged. A superpotential $`U`, alternating in
its two base indices, has the _superpotential current_ $`J^i = \sum_j D_j U^{ji}`
({forward (full := TauCeti.PolynomialJet.superpotentialCurrent)}`PolynomialJet.superpotentialCurrent`),
whose total divergence vanishes, so adding it to a Noether current gives another current with the
same divergence. This is the improvement law.

On the $`n + 1` base coordinates indexed by {forward_lean}`Fin (n + 1)` a current $`J` is the
horizontal $`n`-form
$`\sum_{\mu} (-1)^{\mu} J^{\mu} \, dx^0 \wedge \cdots \wedge \widehat{dx^{\mu}} \wedge \cdots \wedge dx^n`
({forward (full := TauCeti.PolynomialJet.currentForm)}`PolynomialJet.currentForm`), the factor
$`dx^{\mu}` omitted, whose horizontal differential is
$`\left(\sum_i D_i J^i\right) dx^0 \wedge \cdots \wedge dx^n`.

Symmetries that move the base coordinates are handled through their characteristic. A generalized
vector field
$`v = \sum_{\mu} \xi^{\mu} \partial/\partial x^{\mu} + \sum_a \varphi^a \partial/\partial u^a` has
the evolutionary characteristic

$`Q^a = \varphi^a - \sum_{\mu} \xi^{\mu} u^a_{\mu}`

({forward (full := TauCeti.PolynomialJet.characteristic)}`PolynomialJet.characteristic`) and the
prolongation $`pr v = pr Q + \sum_{\mu} \xi^{\mu} D_{\mu}`
({forward (full := TauCeti.PolynomialJet.prolongation)}`PolynomialJet.prolongation`). This
prolongation is characterized as the only derivation that agrees with $`v` on the base and field
coordinates and satisfies the prolongation commutation law
$`[pr v, D_i] = -\sum_{\mu} D_i(\xi^{\mu}) D_{\mu}`. If
$`\operatorname{pr} v (L) + L \sum_{\mu} D_{\mu} \xi^{\mu} = \sum_i D_i B^i`, the characteristic is
a divergence symmetry with $`K = B - L \xi`. A translation $`\xi = e_j`, $`\varphi = 0` has
prolongation the explicit partial derivative $`\partial/\partial x^j`, so a Lagrangian not depending
explicitly on $`x^j` gives the conservation law of canonical energy–momentum,
$`\sum_i D_i (\Theta + L e_j)^i = \sum_a u^a_j E_a(L)`.

## Main results

* {forward (full := TauCeti.PolynomialJet.totalDivergence_sub_eq_neg_finsum_mul_euler)}`PolynomialJet.totalDivergence_sub_eq_neg_finsum_mul_euler`,
  {forward (full := TauCeti.PolynomialJet.exists_totalDivergence_sub_eq_neg_finsum_mul_euler)}`PolynomialJet.exists_totalDivergence_sub_eq_neg_finsum_mul_euler`:
  *Noether's first theorem*.
* {forward (full := TauCeti.PolynomialJet.evolutionaryDeriv_mem_range_totalDivergence_iff)}`PolynomialJet.evolutionaryDeriv_mem_range_totalDivergence_iff`:
  $`Q` is a divergence symmetry exactly when $`\sum_a Q^a E_a(L)` is a total divergence.
* {forward (full := TauCeti.PolynomialJet.evolutionaryDeriv_add_totalDivergence_eq)}`PolynomialJet.evolutionaryDeriv_add_totalDivergence_eq`:
  the boundary term and the symmetry potential of $`L + \sum_i D_i B^i`.
* {forward (full := TauCeti.PolynomialJet.totalDivergence_superpotentialCurrent)}`PolynomialJet.totalDivergence_superpotentialCurrent`:
  superpotential currents are divergence-free.
* {forward (full := TauCeti.PolynomialJet.horizontalDiff_currentForm)}`PolynomialJet.horizontalDiff_currentForm`,
  {forward (full := TauCeti.PolynomialJet.horizontalDiff_currentForm_sub)}`PolynomialJet.horizontalDiff_currentForm_sub`:
  the horizontal differential of the form of a current, and Noether's first theorem in this form.
* {forward (full := TauCeti.PolynomialJet.eq_prolongation)}`PolynomialJet.eq_prolongation`,
  {forward (full := TauCeti.PolynomialJet.lie_prolongation_totalDeriv)}`PolynomialJet.lie_prolongation_totalDeriv`:
  the prolongation of a generalized vector field and its characterization.
* {forward (full := TauCeti.PolynomialJet.exists_totalDivergence_sub_add_smul_eq_neg_finsum_mul_euler)}`PolynomialJet.exists_totalDivergence_sub_add_smul_eq_neg_finsum_mul_euler`:
  Noether's first theorem for variational symmetries moving the base coordinates.
* {forward (full := TauCeti.PolynomialJet.exists_totalDivergence_add_single_eq_finsum_mul_euler)}`PolynomialJet.exists_totalDivergence_add_single_eq_finsum_mul_euler`:
  conservation of canonical energy–momentum for a Lagrangian not depending explicitly on $`x^j`.

For example, in one base direction the Lagrangian $`L = u_1^2/2` has $`E(L) = -u_2`, and the
constant characteristic $`Q = 1` has $`\operatorname{pr}(Q, L) = 0`, so $`K = 0`. A boundary term is
$`\Theta = u_1`, and the current $`u_1` has derivative $`u_2 = -Q E(L)`. For
$`L + D(u^2/2) = u_1^2/2 + u u_1` the boundary term becomes $`u_1 + u` and $`K = u`, and the current
is still $`u_1`.

These are identities of polynomial jet expressions over an arbitrary commutative ring with a finite
set of base directions: no smooth jet bundle, integral, support or boundary flux is involved.

## References

* E. Noether, _Invariante Variationsprobleme_, Nachr. Ges. Wiss. Göttingen (1918), 235–257,
  Theorem I.
* P. J. Olver, _Applications of Lie Groups to Differential Equations_, 2nd ed. (1993), §4.4
  (Noether's theorem and divergence symmetries) and §§5.1–5.3 (generalized vector fields, the
  prolongation $`\operatorname{pr} v = \operatorname{pr} v_Q + \sum \xi^i D_i`, and Noether's
  theorem for generalized symmetries).
* I. M. Anderson, _The Variational Bicomplex_ (1989), §5A, Corollary 5.3, for the current
  $`\Theta - K`.
* G. Barnich, F. Brandt, M. Henneaux, _Local BRST cohomology in gauge theories_, Phys. Rep. 338
  (2000), arXiv:hep-th/0002245, §6.6, for currents and their improvements.
-/

public section

namespace TauCeti

namespace PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι α : Type*} [CommRing R] [Fintype ι]

/-! ### Noether's first theorem -/

/-- *Noether's first theorem*. If {lean}`Θ` is a boundary term of the first variation of {lean}`L`
along {lean}`Q` and $`\operatorname{pr} Q (L) = \sum_i D_i K^i`, then the Noether current
$`\Theta - K` has total divergence $`-\sum_a Q^a E_a(L)`. -/
theorem totalDivergence_sub_eq_neg_finsum_mul_euler {Q : α → PolynomialJet R ι α}
    {L : PolynomialJet R ι α} {Θ K : ι →₀ PolynomialJet R ι α}
    (hΘ : evolutionaryDeriv Q L = ∑ᶠ a, Q a * euler a L + totalDivergence R ι α Θ)
    (hK : evolutionaryDeriv Q L = totalDivergence R ι α K) :
    totalDivergence R ι α (Θ - K) = -∑ᶠ a, Q a * euler a L := by
  rw [map_sub, ← hK, hΘ]
  abel

/-- *Noether's first theorem*. A divergence symmetry {lean}`Q` of {lean}`L`, with
$`\operatorname{pr} Q (L) = \sum_i D_i K^i`, has a boundary term $`\Theta` of the first variation,
and the Noether current $`\Theta - K` has total divergence $`-\sum_a Q^a E_a(L)`: it is conserved on
solutions of the Euler–Lagrange equations. -/
theorem exists_totalDivergence_sub_eq_neg_finsum_mul_euler {Q : α → PolynomialJet R ι α}
    {L : PolynomialJet R ι α} {K : ι →₀ PolynomialJet R ι α}
    (hK : evolutionaryDeriv Q L = totalDivergence R ι α K) :
    ∃ Θ : ι →₀ PolynomialJet R ι α,
      evolutionaryDeriv Q L = ∑ᶠ a, Q a * euler a L + totalDivergence R ι α Θ ∧
        totalDivergence R ι α (Θ - K) = -∑ᶠ a, Q a * euler a L := by
  obtain ⟨Θ, hΘ⟩ := exists_evolutionaryDeriv_eq_finsum_mul_euler_add_totalDivergence Q L
  exact ⟨Θ, hΘ, totalDivergence_sub_eq_neg_finsum_mul_euler hΘ hK⟩

/-- *Noether's correspondence*. A characteristic {lean}`Q` is a divergence symmetry of {lean}`L`
exactly when $`\sum_a Q^a E_a(L)` is a total divergence, that is, when {lean}`Q` is the
characteristic of a conservation law of the Euler–Lagrange equations. -/
theorem evolutionaryDeriv_mem_range_totalDivergence_iff (Q : α → PolynomialJet R ι α)
    (L : PolynomialJet R ι α) :
    evolutionaryDeriv Q L ∈ LinearMap.range (totalDivergence R ι α) ↔
      ∑ᶠ a, Q a * euler a L ∈ LinearMap.range (totalDivergence R ι α) := by
  obtain ⟨Θ, hΘ⟩ := exists_evolutionaryDeriv_eq_finsum_mul_euler_add_totalDivergence Q L
  rw [hΘ]
  exact Submodule.add_mem_iff_left _ (LinearMap.mem_range_self _ Θ)

/-- *Adding a total divergence to the Lagrangian*. If {lean}`Θ` is a boundary term of the first
variation of {lean}`L` along {lean}`Q` and $`\operatorname{pr} Q (L) = \sum_i D_i K^i`, then for
$`L + \sum_i D_i B^i` the boundary term is $`\Theta + pr Q (B)` and the symmetry potential is
$`K + \operatorname{pr}(Q, B)`. The Noether current
$`(\Theta + pr Q (B)) - (K + pr Q (B)) = \Theta - K` is unchanged. -/
theorem evolutionaryDeriv_add_totalDivergence_eq {Q : α → PolynomialJet R ι α}
    {L : PolynomialJet R ι α} {Θ K : ι →₀ PolynomialJet R ι α}
    (hΘ : evolutionaryDeriv Q L = ∑ᶠ a, Q a * euler a L + totalDivergence R ι α Θ)
    (hK : evolutionaryDeriv Q L = totalDivergence R ι α K) (B : ι →₀ PolynomialJet R ι α) :
    evolutionaryDeriv Q (L + totalDivergence R ι α B) =
        ∑ᶠ a, Q a * euler a (L + totalDivergence R ι α B) +
          totalDivergence R ι α (Θ + B.mapRange (evolutionaryDeriv Q) (map_zero _)) ∧
      evolutionaryDeriv Q (L + totalDivergence R ι α B) =
        totalDivergence R ι α (K + B.mapRange (evolutionaryDeriv Q) (map_zero _)) := by
  simp only [map_add, euler_totalDivergence, add_zero, evolutionaryDeriv_totalDivergence]
  exact ⟨by rw [hΘ, add_assoc], by rw [hK]⟩

/-! ### Superpotential currents -/

/-- The current $`J^i = \sum_j D_j U^{ji}` of a superpotential {lean}`U`. When {lean}`U` is
alternating its total divergence vanishes
({forward}`PolynomialJet.totalDivergence_superpotentialCurrent`). -/
def superpotentialCurrent (U : ι → ι → PolynomialJet R ι α) : ι →₀ PolynomialJet R ι α :=
  Finsupp.equivFunOnFinite.symm fun i ↦ ∑ j, totalDeriv j (U j i)

@[simp]
theorem superpotentialCurrent_apply (U : ι → ι → PolynomialJet R ι α) (i : ι) :
    superpotentialCurrent U i = ∑ j, totalDeriv j (U j i) :=
  (rfl)

/-- *Superpotential currents are divergence-free*: for an alternating superpotential {lean}`U`,
$`\sum_i D_i \sum_j D_j U^{ji} = 0`. -/
theorem totalDivergence_superpotentialCurrent {U : ι → ι → PolynomialJet R ι α}
    (hU : ∀ i j, U i j + U j i = 0) (hdiag : ∀ i, U i i = 0) :
    totalDivergence R ι α (superpotentialCurrent U) = 0 := by
  simp only [totalDivergence_eq_sum, superpotentialCurrent_apply, map_sum]
  refine Finset.sum_sum_eq_zero_of_diag _ (fun i _ ↦ by simp [hdiag]) fun i _ j _ _ ↦ ?_
  rw [totalDeriv_comm i j, ← map_add, ← map_add, hU, map_zero, map_zero]

/-- *The improvement law*: adding a superpotential current to a current does not change its
total divergence. -/
theorem totalDivergence_add_superpotentialCurrent (J : ι →₀ PolynomialJet R ι α)
    {U : ι → ι → PolynomialJet R ι α} (hU : ∀ i j, U i j + U j i = 0)
    (hdiag : ∀ i, U i i = 0) :
    totalDivergence R ι α (J + superpotentialCurrent U) = totalDivergence R ι α J := by
  rw [map_add, totalDivergence_superpotentialCurrent hU hdiag, add_zero]

/-! ### Currents as horizontal forms -/

section CurrentForm

variable {n : ℕ}

/-- The horizontal {lean}`n`-form
$`\sum_{\mu} (-1)^{\mu} J^{\mu} \, dx^0 \wedge \cdots \wedge \widehat{dx^{\mu}} \wedge \cdots \wedge dx^n`
of a current {lean}`J` on the $`n + 1` base coordinates indexed by {lean}`Fin (n + 1)`, the factor
$`dx^{\mu}` being omitted. With base indices counted from $`1` the sign is $`(-1)^{\mu - 1}`. Its
horizontal differential is $`\left(\sum_i D_i J^i\right) dx^0 \wedge \cdots \wedge dx^n`
({forward}`PolynomialJet.horizontalDiff_currentForm`). -/
def currentForm (J : Fin (n + 1) →₀ PolynomialJet R (Fin (n + 1)) α) :
    Forms R (Fin (n + 1)) α :=
  ∑ μ : Fin (n + 1), ((-1 : R) ^ (μ : ℕ) • J μ) • ExteriorAlgebra.ιMulti _ n
    fun k ↦ KaehlerDifferential.D R _ (X (Sum.inl (μ.succAbove k)))

theorem currentForm_def (J : Fin (n + 1) →₀ PolynomialJet R (Fin (n + 1)) α) :
    currentForm J = ∑ μ : Fin (n + 1), ((-1 : R) ^ (μ : ℕ) • J μ) • ExteriorAlgebra.ιMulti _ n
      fun k ↦ KaehlerDifferential.D R _ (X (Sum.inl (μ.succAbove k))) :=
  (rfl)

/-- The horizontal differential of the form of a current is its total divergence times the
horizontal volume form:
$`d_H\left(\sum_{\mu} (-1)^{\mu} J^{\mu} \widehat{dx^{\mu}}\right) = \left(\sum_i D_i J^i\right) dx^0 \wedge \cdots \wedge dx^n`.
-/
theorem horizontalDiff_currentForm (J : Fin (n + 1) →₀ PolynomialJet R (Fin (n + 1)) α) :
    horizontalDiff R (Fin (n + 1)) α (currentForm J) =
      totalDivergence R (Fin (n + 1)) α J • horizontalVolume R α (n + 1) := by
  rw [horizontalDiff_apply, totalDivergence_eq_sum, Finset.sum_smul]
  simp only [currentForm_def, map_sum, totalLieDeriv_smul, totalLieDeriv_ιMulti_D_X_base, smul_zero,
    add_zero, Finset.mul_sum, mul_smul_comm, horizontalForm_mul_ιMulti_succAbove, smul_ite,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.map_smul, smul_assoc, smul_comm (totalDeriv i (J i)), smul_smul]
  simp [← mul_pow]

/-- *Noether's first theorem for current forms*. If {lean}`Θ` is a boundary term of the first
variation of {lean}`L` along {lean}`Q` and $`\operatorname{pr} Q (L) = \sum_i D_i K^i`, the
horizontal differential of the {lean}`n`-form of the Noether current $`\Theta - K` is
$`-\left(\sum_a Q^a E_a(L)\right) dx^0 \wedge \cdots \wedge dx^n`. -/
theorem horizontalDiff_currentForm_sub {Q : α → PolynomialJet R (Fin (n + 1)) α}
    {L : PolynomialJet R (Fin (n + 1)) α} {Θ K : Fin (n + 1) →₀ PolynomialJet R (Fin (n + 1)) α}
    (hΘ : evolutionaryDeriv Q L = ∑ᶠ a, Q a * euler a L + totalDivergence R (Fin (n + 1)) α Θ)
    (hK : evolutionaryDeriv Q L = totalDivergence R (Fin (n + 1)) α K) :
    horizontalDiff R (Fin (n + 1)) α (currentForm (Θ - K)) =
      -(∑ᶠ a, Q a * euler a L) • horizontalVolume R α (n + 1) := by
  rw [horizontalDiff_currentForm, totalDivergence_sub_eq_neg_finsum_mul_euler hΘ hK]

end CurrentForm

/-! ### Prolongation of generalized vector fields -/

/-- The evolutionary characteristic $`Q^a = \varphi^a - \sum_{\mu} \xi^{\mu} u^a_{\mu}` of the
generalized vector field
$`v = \sum_{\mu} \xi^{\mu} \partial/\partial x^{\mu} + \sum_a \varphi^a \partial/\partial u^a`. -/
def characteristic (ξ : ι →₀ PolynomialJet R ι α) (φ : α → PolynomialJet R ι α) (a : α) :
    PolynomialJet R ι α :=
  φ a - ∑ μ, ξ μ * X (Sum.inr (a, Finsupp.single μ 1))

theorem characteristic_apply (ξ : ι →₀ PolynomialJet R ι α) (φ : α → PolynomialJet R ι α)
    (a : α) :
    characteristic ξ φ a = φ a - ∑ μ, ξ μ * X (Sum.inr (a, Finsupp.single μ 1)) :=
  (rfl)

/-- A vector field without base component has characteristic its field component. -/
@[simp]
theorem characteristic_zero_left (φ : α → PolynomialJet R ι α) :
    characteristic (0 : ι →₀ PolynomialJet R ι α) φ = φ := by
  ext1 a
  simp [characteristic_apply]

/-- The translation $`\partial/\partial x^j` has characteristic $`Q^a = -u^a_j`. -/
@[simp]
theorem characteristic_single_one_zero (j : ι) (a : α) :
    characteristic (Finsupp.single j 1) (0 : α → PolynomialJet R ι α) a =
      -X (Sum.inr (a, Finsupp.single j 1)) := by
  classical
  simp [characteristic_apply, Finsupp.single_apply]

/-- The prolongation $`pr v = pr Q + \sum_{\mu} \xi^{\mu} D_{\mu}` of the generalized vector field
$`v = \sum_{\mu} \xi^{\mu} \partial/\partial x^{\mu} + \sum_a \varphi^a \partial/\partial u^a`,
where $`Q` is its characteristic. It is the unique derivation extending $`v` on the base and field
coordinates with $`[pr v, D_i] = -\sum_{\mu} D_i(\xi^{\mu}) D_{\mu}`
({forward}`PolynomialJet.eq_prolongation`). -/
def prolongation (ξ : ι →₀ PolynomialJet R ι α) (φ : α → PolynomialJet R ι α) :
    Derivation R (PolynomialJet R ι α) (PolynomialJet R ι α) :=
  evolutionaryDeriv (characteristic ξ φ) + ∑ μ, ξ μ • totalDeriv μ

theorem prolongation_apply (ξ : ι →₀ PolynomialJet R ι α) (φ : α → PolynomialJet R ι α)
    (p : PolynomialJet R ι α) :
    prolongation ξ φ p =
      evolutionaryDeriv (characteristic ξ φ) p + ∑ μ, ξ μ * totalDeriv μ p := by
  simp [prolongation]

/-- A vector field without base component prolongs to its evolutionary derivation. -/
@[simp]
theorem prolongation_zero_left (φ : α → PolynomialJet R ι α) :
    prolongation (0 : ι →₀ PolynomialJet R ι α) φ = evolutionaryDeriv φ := by
  ext p
  simp [prolongation_apply]

/-- The prolongation acts on the base coordinates by the base component of the vector field. -/
@[simp]
theorem prolongation_X_base (ξ : ι →₀ PolynomialJet R ι α) (φ : α → PolynomialJet R ι α)
    (j : ι) : prolongation ξ φ (X (Sum.inl j)) = ξ j := by
  classical
  simp [prolongation_apply, totalDeriv_X_base]

/-- The prolongation acts on the field coordinate $`u^a_I` by
$`D_I Q^a + \sum_{\mu} \xi^{\mu} u^a_{I+e_{\mu}}`. -/
theorem prolongation_X_field (ξ : ι →₀ PolynomialJet R ι α) (φ : α → PolynomialJet R ι α)
    (a : α) (I : ι →₀ ℕ) :
    prolongation ξ φ (X (Sum.inr (a, I))) =
      iteratedTotalDeriv I (characteristic ξ φ a) +
        ∑ μ, ξ μ * X (Sum.inr (a, I + Finsupp.single μ 1)) := by
  simp [prolongation_apply]

/-- The prolongation acts on the undifferentiated field coordinates by the field component of the
vector field. -/
@[simp]
theorem prolongation_X_field_zero (ξ : ι →₀ PolynomialJet R ι α) (φ : α → PolynomialJet R ι α)
    (a : α) : prolongation ξ φ (X (Sum.inr (a, 0))) = φ a := by
  simp [prolongation_X_field, characteristic_apply]

/-- *The prolongation commutation law*: $`[pr v, D_i] = -\sum_{\mu} D_i(\xi^{\mu}) D_{\mu}`. -/
theorem lie_prolongation_totalDeriv (ξ : ι →₀ PolynomialJet R ι α)
    (φ : α → PolynomialJet R ι α) (i : ι) :
    ⁅prolongation ξ φ, totalDeriv i⁆ = -∑ μ, totalDeriv i (ξ μ) •
      (totalDeriv μ : Derivation R (PolynomialJet R ι α) (PolynomialJet R ι α)) := by
  refine Derivation.ext fun p ↦ ?_
  simp only [Derivation.commutator_apply, prolongation_apply, map_add, map_sum,
    Derivation.leibniz, smul_eq_mul, evolutionaryDeriv_totalDeriv_comm, neg_apply, sum_apply,
    smul_apply, Finset.sum_add_distrib, totalDeriv_comm i,
    mul_comm (totalDeriv _ p)]
  abel

/-- *Characterization of the prolongation*. A derivation that acts on the base coordinates by
{lean}`ξ`, on the undifferentiated field coordinates by {lean}`φ`, and satisfies the prolongation
commutation law $`[V, D_i] = -\sum_{\mu} D_i(\xi^{\mu}) D_{\mu}` is the prolongation of
$`v = \sum_{\mu} \xi^{\mu} \partial/\partial x^{\mu} + \sum_a \varphi^a \partial/\partial u^a`. -/
theorem eq_prolongation (ξ : ι →₀ PolynomialJet R ι α) (φ : α → PolynomialJet R ι α)
    (V : Derivation R (PolynomialJet R ι α) (PolynomialJet R ι α))
    (hx : ∀ j, V (X (Sum.inl j)) = ξ j) (hu : ∀ a, V (X (Sum.inr (a, 0))) = φ a)
    (hV : ∀ i, ⁅V, totalDeriv i⁆ = -∑ μ, totalDeriv i (ξ μ) •
      (totalDeriv μ : Derivation R (PolynomialJet R ι α) (PolynomialJet R ι α))) :
    V = prolongation ξ φ := by
  -- the difference `W` vanishes on `xʲ` and `uᵃ`, and commutes with every total derivative
  have hW : ∀ i p, (V - prolongation ξ φ) (totalDeriv i p) =
      totalDeriv i ((V - prolongation ξ φ) p) := fun i p ↦ by
    have h := congr($(hV i) p)
    rw [← lie_prolongation_totalDeriv ξ φ i, Derivation.commutator_apply,
      Derivation.commutator_apply] at h
    simp only [sub_apply, map_sub]
    rwa [sub_eq_sub_iff_sub_eq_sub] at h
  apply MvPolynomial.derivation_ext
  rintro (j | ⟨a, I⟩)
  · simp [hx]
  · rw [← sub_eq_zero, ← sub_apply]
    induction I using Finsupp.induction_add_single_one with
    | zero => simp [hu]
    | add_single_one i I ih =>
      rw [← totalDeriv_X_field, hW, ih, map_zero]

/-- The prolongation of the translation $`\partial/\partial x^j` is the explicit partial derivative
$`\partial/\partial x^j`. -/
@[simp]
theorem prolongation_single_one_zero (j : ι) :
    prolongation (Finsupp.single j 1) (0 : α → PolynomialJet R ι α) = pderiv (Sum.inl j) := by
  classical
  apply MvPolynomial.derivation_ext
  rintro (k | ⟨a, I⟩)
  · simp [pderiv_X, Pi.single_apply, Finsupp.single_apply, eq_comm]
  · simp [prolongation_X_field, Finsupp.single_apply, add_comm I]

/-! ### Noether's first theorem for symmetries moving the base coordinates -/

/-- A generalized vector field $`v` with
$`\operatorname{pr} v (L) + L \sum_{\mu} D_{\mu} \xi^{\mu} = \sum_i D_i B^i` is a variational
symmetry of {lean}`L` (up to divergence). Then its characteristic $`Q` is a divergence symmetry:
$`\operatorname{pr} Q (L) = \sum_i D_i (B - L \xi)^i`. -/
theorem evolutionaryDeriv_characteristic_eq_totalDivergence {ξ : ι →₀ PolynomialJet R ι α}
    {φ : α → PolynomialJet R ι α} {L : PolynomialJet R ι α} {B : ι →₀ PolynomialJet R ι α}
    (h : prolongation ξ φ L + L * totalDivergence R ι α ξ = totalDivergence R ι α B) :
    evolutionaryDeriv (characteristic ξ φ) L = totalDivergence R ι α (B - L • ξ) := by
  rw [map_sub, ← h, prolongation_apply]
  simp only [totalDivergence_eq_sum, smul_apply, smul_eq_mul, Derivation.leibniz,
    Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- *Noether's first theorem for variational symmetries moving the base coordinates*. If
$`\operatorname{pr} v (L) + L \sum_{\mu} D_{\mu} \xi^{\mu} = \sum_i D_i B^i` for the generalized
vector field
$`v = \sum_{\mu} \xi^{\mu} \partial/\partial x^{\mu} + \sum_a \varphi^a \partial/\partial u^a` with
characteristic $`Q`, then there is a boundary term $`\Theta` of the first variation of {lean}`L`
along $`Q` such that the current $`\Theta - B + L \xi` has total divergence $`-\sum_a Q^a E_a(L)`.
-/
theorem exists_totalDivergence_sub_add_smul_eq_neg_finsum_mul_euler
    {ξ : ι →₀ PolynomialJet R ι α} {φ : α → PolynomialJet R ι α} {L : PolynomialJet R ι α}
    {B : ι →₀ PolynomialJet R ι α}
    (h : prolongation ξ φ L + L * totalDivergence R ι α ξ = totalDivergence R ι α B) :
    ∃ Θ : ι →₀ PolynomialJet R ι α,
      evolutionaryDeriv (characteristic ξ φ) L =
          ∑ᶠ a, characteristic ξ φ a * euler a L + totalDivergence R ι α Θ ∧
        totalDivergence R ι α (Θ - B + L • ξ) =
          -∑ᶠ a, characteristic ξ φ a * euler a L := by
  obtain ⟨Θ, hΘ, hcur⟩ :=
    exists_totalDivergence_sub_eq_neg_finsum_mul_euler
      (evolutionaryDeriv_characteristic_eq_totalDivergence h)
  exact ⟨Θ, hΘ, by rwa [sub_sub_eq_add_sub, add_sub_right_comm] at hcur⟩

/-- *Conservation of canonical energy–momentum*. If {lean}`L` does not depend explicitly on the base
coordinate $`x^j`, then the translation characteristic $`Q^a = -u^a_j` has a boundary term $`\Theta`
of the first variation of {lean}`L`, and the canonical current $`\Theta + L e_j` has total
divergence $`\sum_a u^a_j E_a(L)`. -/
theorem exists_totalDivergence_add_single_eq_finsum_mul_euler (j : ι)
    {L : PolynomialJet R ι α} (hL : pderiv (Sum.inl j) L = 0) :
    ∃ Θ : ι →₀ PolynomialJet R ι α,
      evolutionaryDeriv (fun a ↦ -X (Sum.inr (a, Finsupp.single j 1))) L =
          ∑ᶠ a, -X (Sum.inr (a, Finsupp.single j 1)) * euler a L + totalDivergence R ι α Θ ∧
        totalDivergence R ι α (Θ + Finsupp.single j L) =
          ∑ᶠ a, X (Sum.inr (a, Finsupp.single j 1)) * euler a L := by
  have h : prolongation (Finsupp.single j 1) (0 : α → PolynomialJet R ι α) L +
      L * totalDivergence R ι α (Finsupp.single j 1) = totalDivergence R ι α 0 := by
    simp [hL]
  obtain ⟨Θ, hΘ, hcur⟩ := exists_totalDivergence_sub_add_smul_eq_neg_finsum_mul_euler h
  have hQ : characteristic (Finsupp.single j 1) (0 : α → PolynomialJet R ι α) =
      fun a ↦ -X (Sum.inr (a, Finsupp.single j 1)) := funext fun a ↦ by simp
  rw [hQ] at hΘ hcur
  refine ⟨Θ, hΘ, ?_⟩
  simpa [Finsupp.smul_single, ← finsum_neg_distrib] using hcur

end

end PolynomialJet

end TauCeti
