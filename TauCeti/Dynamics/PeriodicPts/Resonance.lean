/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
public import TauCeti.Topology.Algebra.Module.Determinant

import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.Dynamics.PeriodicPts.FixedPointIndex.Orbit
import TauCeti.Logic.Function.Iterate
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap
import TauCeti.Topology.Homotopy.Homotopic.Iterate
import scripts.DocRoles

set_option doc.verso true

/-!
# The signs of the periodic points at a resonant bifurcation

Let $`E` be a finite-dimensional real normed space and $`\varphi_{\tau}`, $`\tau \in [0, 1]`, a
homotopy of continuous self-maps of $`E`. A _resonant bifurcation of order $`n`_ on an open set
$`U \subseteq E` ({forward}`ContinuousMap.Homotopy.IsResonantBifurcation`) is the situation in which
a fixed point $`p_0` of $`\varphi_0` is the only point of $`U` fixed by $`\varphi_0^n`, while the
points of $`U` fixed by $`\varphi_1^n` are a fixed point $`p_1` of $`\varphi_1` together with two
distinct orbits, through $`q` and $`q'`, of least period $`n`, and no fixed point of
$`\varphi_{\tau}^n` leaves a compact subset of $`U` in between. For an area-preserving map of a
surface this models the one-sided birth of a pair of periodic orbits of period $`n` from an elliptic
fixed point (or, read backwards, their death into it) when the rotation of the fixed point passes
through a rational multiple $`2\pi k / n` of a full turn: the island chain of an $`n`-th root of
unity. Along a generic family this is the bifurcation at every resonance with $`n \ge 5`, and in one
of the two generic cases with $`n = 4`. It does not model the generic resonance with $`n = 3`, nor
the transcritical case with $`n = 4`, in which orbits of period $`n` exist on both sides and pass
through the fixed point, so that $`p_0` is not the only fixed point of $`\varphi_0^n` near it.

This file determines the signs $`\operatorname{sign} \det (1 - D)` of the nondegenerate periodic
points involved, for derivatives $`P_0` of $`\varphi_0` at $`p_0` and $`P_1` of $`\varphi_1` at
$`p_1`, and $`Q`, $`Q'` of $`\varphi_1^n` at $`q` and $`q'`. The fixed-point index
({name}`ContinuousMap.fixedPointIndex`) of $`\varphi_{\tau}^n` on $`U` does not depend on $`\tau`
({name}`ContinuousMap.fixedPointIndex_eq_of_homotopy`), and it is the signed count of the
nondegenerate fixed points ({name}`ContinuousMap.fixedPointIndex_eq_sum_sign_det`). All points of an
orbit contribute the same sign, since at $`\varphi^i q` the derivative of $`\varphi^n` is $`A B` and
at $`q` it is $`B A`, with $`\det(1 - A(B)) = \det(1 - B(A))`
({name (scope := "TauCeti.Dynamics.PeriodicPts.FDeriv")}`TauCeti.det_one_sub_fderiv_iterate_iterate_apply`).
Near a fixed point and two orbits of least period $`n`, the index of $`\varphi^N`, for a multiple
$`N` of $`n`, is therefore
$`\operatorname{sign} \det (1 - P^N) + n (\operatorname{sign} \det (1 - Q) + \operatorname{sign} \det (1 - Q'))`
({name}`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_add`). So

$`\operatorname{sign} \det (1 - P_0^n) = \operatorname{sign} \det (1 - P_1^n) + n (\operatorname{sign} \det (1 - Q) + \operatorname{sign} \det (1 - Q'))`

({forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq_add_mul`). When
$`n \ge 2` the last term would have absolute value $`2 n \ge 4` unless the two signs cancel, while
the difference of the first two is at most $`2`. Hence

* $`\operatorname{sign} \det (1 - Q') = -\operatorname{sign} \det (1 - Q)`: the two orbits born
  together have opposite signs
  ({forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq_neg`);
* $`\operatorname{sign} \det (1 - P_1^n) = \operatorname{sign} \det (1 - P_0^n)`: the fixed point
  traversed $`n` times keeps its sign
  ({forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq`).

The same argument for $`\varphi_{\tau}` itself, whose only fixed points in $`U` are $`p_0` and
$`p_1` when $`n \ge 2`, gives
$`\operatorname{sign} \det (1 - P_1) = \operatorname{sign} \det (1 - P_0)`
({forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq`), by the homotopy
invariance {name}`ContinuousMap.Homotopy.sign_det_one_sub_eq_of_isCompact`, shared with period
doubling. For a periodic orbit of an area-preserving surface map these are the untwisted signs
$`\operatorname{sign} \det (1 - P)` of the orbit tori involved.

The twisted signs $`\operatorname{sign} \det (1 + P)`, which the four-twist labels also depend on,
are not seen by the index of $`\varphi_{\tau}^n`, but those of the double covers are. Suppose that
the fixed points of $`\varphi_{\tau}^{2 n}` in $`U` form a compact set along the homotopy and that,
at $`\tau = 0` and $`\tau = 1`, every point of $`U` fixed by $`\varphi_{\tau}^{2 n}` is fixed by
$`\varphi_{\tau}^n`. The derivative of $`\varphi_1^{2 n}` at $`q` is $`Q Q`, so the same count for
the $`2 n`-th iterates gives

$`\operatorname{sign} \det (1 - P_0^n P_0^n) = \operatorname{sign} \det (1 - P_1^n P_1^n) + n (\operatorname{sign} \det (1 - Q Q) + \operatorname{sign} \det (1 - Q' Q'))`

({forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_comp_pow_eq_add_mul`).
Since $`\det (1 - Q Q) = \det (1 - Q) \det (1 + Q)` and the orbits have opposite signs of
$`\det (1 - Q)`, this forces $`\operatorname{sign} \det (1 + Q') = \operatorname{sign} \det (1 + Q)`
({forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_sign_det_one_add`). When
$`n \ge 3`, the points of the orbits are not fixed by {forward_lean}`φ₁^[2]`, so $`p_0` and $`p_1`
are also the only points of $`U` fixed by {forward_lean}`φ₀^[2]` and {forward_lean}`φ₁^[2]`, and the
index of $`\varphi_{\tau}^2` gives
$`\operatorname{sign} \det (1 + P_1) = \operatorname{sign} \det (1 + P_0)`
({forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_of_three_le`). For
$`n = 2` this argument does not apply, since the orbit points are then fixed by
{forward_lean}`φ₁^[2]`, but none is needed: as $`\det (1 - P^2) = \det (1 - P) \det (1 + P)`, the
index of the $`n`-th iterates already gives
$`\operatorname{sign} \det (1 + P_1) = \operatorname{sign} \det (1 + P_0)`, through
{forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq` and
{forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq`. The two cases together
give {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq`, for every order
$`n`.

## Main definitions

* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation`: a homotopy of self-maps undergoing a
  resonant bifurcation of order $`n` on an open set.

## Main results

* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.setOf_apply_left`,
  {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.setOf_apply_right`: the fixed points of
  $`\varphi_0` and $`\varphi_1` in $`U` are $`p_0` and $`p_1`.
* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq_add_mul`: the index
  identity for the $`n`-th iterates.
* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq`: the fixed point keeps
  the sign of $`\det (1 - P)`.
* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq_neg`: the two new
  orbits have opposite signs.
* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq`: the fixed point
  keeps the sign of $`\det (1 - P^n)`.
* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_comp_pow_eq_add_mul`:
  the index identity for the $`2 n`-th iterates.
* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_sign_det_one_add`: the
  two new orbits have the same sign of $`\det (1 + Q)`.
* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_of_three_le`: for
  $`n \ge 3`, the fixed point keeps the sign of $`\det (1 + P)`, with no hypotheses along the two
  orbits.
* {forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq`: for every order $`n`,
  the fixed point keeps the sign of $`\det (1 + P)`.

## References

* K. R. Meyer, _Generic bifurcation of periodic points_, Trans. Amer. Math. Soc. 149 (1970),
  95–107.
* A. Dold, _Lectures on Algebraic Topology_, Springer, 1972, Chapter VII, §5.
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open Function Set TopologicalSpace

namespace ContinuousMap.Homotopy

section Basic

variable {E : Type*} [TopologicalSpace E] {φ₀ φ₁ : C(E, E)}

/-- A homotopy {lean}`H` of continuous self-maps $`\varphi_{\tau}` of {lean}`E` undergoes a
*resonant bifurcation of order {lean}`n`* on the open set {lean}`U`, from the fixed point {lean}`p₀`
of {lean}`φ₀` to the fixed point {lean}`p₁` of {lean}`φ₁` and the orbits of {lean}`φ₁` through
{lean}`q` and {lean}`q'`, when

* the points $`(\tau, z)` of $`[0, 1] \times U` with $`\varphi_{\tau}^n z = z` form a compact set,
  so that no fixed point of an {lean}`n`-th iterate escapes through the boundary of {lean}`U`;
* {lean}`p₀` is the only point of {lean}`U` fixed by $`\varphi_0^n`, and it is fixed by {lean}`φ₀`;
* the points of {lean}`U` fixed by $`\varphi_1^n` are exactly {lean}`p₁`, fixed by {lean}`φ₁`, and
  the points $`\varphi_1^i q` and $`\varphi_1^i q'`, $`i < n`, of two distinct orbits of least
  period $`n \ge 2`. -/
structure IsResonantBifurcation (H : φ₀.Homotopy φ₁) (U : Opens E) (n : ℕ) (p₀ p₁ q q' : E) :
    Prop where
  two_le : 2 ≤ n
  isCompact : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[n] p.2 = p.2}
  apply_left : φ₀ p₀ = p₀
  apply_right : φ₁ p₁ = p₁
  minimalPeriod_eq : minimalPeriod φ₁ q = n
  minimalPeriod_eq' : minimalPeriod φ₁ q' = n
  iterate_ne : ∀ i, φ₁^[i] q ≠ q'
  setOf_left : {z | z ∈ U ∧ φ₀^[n] z = z} = {p₀}
  setOf_right : {z | z ∈ U ∧ φ₁^[n] z = z} =
    insert p₁ ((φ₁^[·] q) '' Iio n ∪ (φ₁^[·] q') '' Iio n)

namespace IsResonantBifurcation

variable {H : φ₀.Homotopy φ₁} {U : Opens E} {n : ℕ} {p₀ p₁ q q' : E}

/-- The fixed point {lean}`p₀` lies in {lean}`U`. -/
theorem mem_left (hH : H.IsResonantBifurcation U n p₀ p₁ q q') : p₀ ∈ U :=
  ((Set.ext_iff.1 hH.setOf_left p₀).2 rfl).1

/-- The fixed point {lean}`p₁` lies in {lean}`U`. -/
theorem mem_right (hH : H.IsResonantBifurcation U n p₀ p₁ q q') : p₁ ∈ U :=
  ((Set.ext_iff.1 hH.setOf_right p₁).2 (mem_insert _ _)).1

/-- The fixed point {lean}`p₁` does not lie on the orbit of {lean}`q`. -/
theorem iterate_apply_ne (hH : H.IsResonantBifurcation U n p₀ p₁ q q') (i : ℕ) :
    φ₁^[i] q ≠ p₁ :=
  iterate_apply_ne_of_isFixedPt (by rw [hH.minimalPeriod_eq]; exact hH.two_le)
    hH.apply_right i

/-- The fixed point {lean}`p₁` does not lie on the orbit of {lean}`q'`. -/
theorem iterate_apply_ne' (hH : H.IsResonantBifurcation U n p₀ p₁ q q') (i : ℕ) :
    φ₁^[i] q' ≠ p₁ :=
  iterate_apply_ne_of_isFixedPt (by rw [hH.minimalPeriod_eq']; exact hH.two_le)
    hH.apply_right i

/-- The orbits of {lean}`q` and {lean}`q'` are disjoint. -/
theorem iterate_apply_ne_iterate_apply (hH : H.IsResonantBifurcation U n p₀ p₁ q q') (i j : ℕ) :
    φ₁^[i] q ≠ φ₁^[j] q' :=
  iterate_apply_ne_iterate_apply_of_mem_periodicPts (minimalPeriod_pos_iff_mem_periodicPts.1
    (by rw [hH.minimalPeriod_eq']; exact Nat.zero_lt_of_lt hH.two_le)) hH.iterate_ne i j

/-- The only point of {lean}`U` fixed by {lean}`φ₀` is {lean}`p₀`. -/
theorem setOf_apply_left (hH : H.IsResonantBifurcation U n p₀ p₁ q q') :
    {z | z ∈ U ∧ φ₀ z = z} = {p₀} :=
  setOf_mem_and_apply_eq_of_iterate hH.setOf_left hH.apply_left

/-- The only point of {lean}`U` fixed by {lean}`φ₁` is {lean}`p₁`: the points of the two orbits have
least period $`n \ge 2`, so they are not fixed. -/
theorem setOf_apply_right (hH : H.IsResonantBifurcation U n p₀ p₁ q q') :
    {z | z ∈ U ∧ φ₁ z = z} = {p₁} := by
  ext z
  refine ⟨fun ⟨hzU, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · -- A fixed point of `φ₁` is a fixed point of `φ₁^[n]`, so it is `p₁` or on an orbit.
    have hz' : z ∈ {z | z ∈ U ∧ φ₁^[n] z = z} := ⟨hzU, iterate_fixed hz n⟩
    rw [hH.setOf_right] at hz'
    rcases hz' with h | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact h
    · exact (iterate_apply_ne_of_isFixedPt (by rw [hH.minimalPeriod_eq]; exact hH.two_le)
        hz i rfl).elim
    · exact (iterate_apply_ne_of_isFixedPt (by rw [hH.minimalPeriod_eq']; exact hH.two_le)
        hz i rfl).elim
  · rw [Set.mem_singleton_iff] at hz
    exact hz ▸ ⟨hH.mem_right, hH.apply_right⟩

end IsResonantBifurcation

end Basic

namespace IsResonantBifurcation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {H : φ₀.Homotopy φ₁} {U : Opens E} {n : ℕ} {p₀ p₁ q q' : E}

/-- The index identity for the iterates $`\varphi_{\tau}^N`, for a multiple {lean}`N` of {lean}`n`
whose fixed points in {lean}`U` form a compact set along the homotopy and are, at $`\tau = 0` and
$`\tau = 1`, those of $`\varphi_{\tau}^n`. -/
private theorem sign_det_one_sub_pow_eq_add_mul_of_dvd
    (hH : H.IsResonantBifurcation U n p₀ p₁ q q') {N : ℕ} (hN : n ∣ N)
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[N] p.2 = p.2})
    (h₀ : {z | z ∈ U ∧ φ₀^[N] z = z} = {p₀})
    (h₁ : {z | z ∈ U ∧ φ₁^[N] z = z} = insert p₁ ((φ₁^[·] q) '' Iio n ∪ (φ₁^[·] q') '' Iio n))
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[N] Q q) (hQ' : HasFDerivAt φ₁^[N] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ N).det ≠ 0) (hP₁' : (1 - P₁ ^ N).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    (SignType.sign (1 - P₀ ^ N).det : ℤ) =
      SignType.sign (1 - P₁ ^ N).det +
        n * (SignType.sign (1 - Q).det + SignType.sign (1 - Q').det) := by
  have hG := ContinuousMap.fixedPointIndex_eq_of_homotopy
    ((H.iterate N).compContinuousMap U.subtypeVal) (by
      simpa only [compContinuousMap_apply, Opens.subtypeVal_apply, iterate_apply] using hK)
  -- At `τ = 0` the only fixed point is `p₀`.
  have h₀' : {z | (⟨φ₀^[N], φ₀.continuous.iterate N⟩ : C(E, E)).comp U.subtypeVal z = z} =
      {⟨p₀, hH.mem_left⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 h₀ z
  rwa [ContinuousMap.fixedPointIndex_eq_localFixedPointIndex _ h₀',
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₀^[N])
      (by simpa using iterate_fixed hH.apply_left N) (.of_forall fun _ ↦ by simp)
      (hP₀.iterate hH.apply_left N) hP₀',
    φ₁.fixedPointIndex_iterate_eq_sign_det_add_mul_add hH.two_le hN hH.apply_right
      hH.minimalPeriod_eq hH.minimalPeriod_eq' hH.iterate_ne h₁ hP₁ hd hd' hQ hQ' hP₁' hQd
      hQd'] at hG

/-- *The index identity at a resonant bifurcation.* The signs of the fixed points of the
{lean}`n`-th iterates satisfy

$`\operatorname{sign} \det (1 - P_0^n) = \operatorname{sign} \det (1 - P_1^n) + n (\operatorname{sign} \det (1 - Q) + \operatorname{sign} \det (1 - Q'))`,

where {lean}`P₀` and {lean}`P₁` are the derivatives of {lean}`φ₀` and {lean}`φ₁` at their fixed
points {lean}`p₀` and {lean}`p₁`, and {lean}`Q` and {lean}`Q'` the derivatives of $`\varphi_1^n` at
{lean}`q` and {lean}`q'`, all nondegenerate, for a map {lean}`φ₁` differentiable along the two
orbits. -/
theorem sign_det_one_sub_pow_eq_add_mul (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ n).det ≠ 0) (hP₁' : (1 - P₁ ^ n).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    (SignType.sign (1 - P₀ ^ n).det : ℤ) =
      SignType.sign (1 - P₁ ^ n).det +
        n * (SignType.sign (1 - Q).det + SignType.sign (1 - Q').det) :=
  hH.sign_det_one_sub_pow_eq_add_mul_of_dvd dvd_rfl hH.isCompact hH.setOf_left hH.setOf_right hP₀
    hP₁ hQ hQ' hd hd' hP₀' hP₁' hQd hQd'

/-- The sign arithmetic of a resonant bifurcation: if $`a = b + n(c + d)` for nonzero signs and
$`n \ge 2`, then $`d = -c` and $`b = a`. -/
private theorem signType_aux {n : ℕ} (hn : 2 ≤ n) : ∀ a b c d : SignType, a ≠ 0 → b ≠ 0 →
    c ≠ 0 → d ≠ 0 → (a : ℤ) = b + n * (c + d) → d = -c ∧ b = a := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> omega

/-- *The two orbits born at a resonant bifurcation have opposite signs*: with the derivatives of
{name}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq_add_mul`,
$`\operatorname{sign} \det (1 - Q') = -\operatorname{sign} \det (1 - Q)`. -/
theorem sign_det_one_sub_eq_neg (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ n).det ≠ 0) (hP₁' : (1 - P₁ ^ n).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    SignType.sign (1 - Q').det = -SignType.sign (1 - Q).det :=
  (signType_aux hH.two_le _ _ _ _ (sign_ne_zero.2 hP₀') (sign_ne_zero.2 hP₁')
    (sign_ne_zero.2 hQd) (sign_ne_zero.2 hQd') (hH.sign_det_one_sub_pow_eq_add_mul hP₀ hP₁ hQ hQ'
      hd hd' hP₀' hP₁' hQd hQd')).1

/-- *The fixed point traversed {lean}`n` times keeps its sign* at a resonant bifurcation: with the
derivatives of {name}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq_add_mul`,
$`\operatorname{sign} \det (1 - P_1^n) = \operatorname{sign} \det (1 - P_0^n)`. -/
theorem sign_det_one_sub_pow_eq (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ n).det ≠ 0) (hP₁' : (1 - P₁ ^ n).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    SignType.sign (1 - P₁ ^ n).det = SignType.sign (1 - P₀ ^ n).det :=
  (signType_aux hH.two_le _ _ _ _ (sign_ne_zero.2 hP₀') (sign_ne_zero.2 hP₁')
    (sign_ne_zero.2 hQd) (sign_ne_zero.2 hQd') (hH.sign_det_one_sub_pow_eq_add_mul hP₀ hP₁ hQ hQ'
      hd hd' hP₀' hP₁' hQd hQd')).2

/-- *The fixed point keeps the sign of $`\det (1 - P)`* at a resonant bifurcation: the derivatives
{lean}`P₀` and {lean}`P₁` of {lean}`φ₀` and {lean}`φ₁` at their fixed points {lean}`p₀` and
{lean}`p₁`, with $`1 - P_0` and $`1 - P_1` invertible, have
$`\operatorname{sign} \det (1 - P_1) = \operatorname{sign} \det (1 - P_0)`.
-/
theorem sign_det_one_sub_eq (hH : H.IsResonantBifurcation U n p₀ p₁ q q') {P₀ P₁ : E →L[ℝ] E}
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hP₀' : (1 - P₀).det ≠ 0)
    (hP₁' : (1 - P₁).det ≠ 0) :
    SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det :=
  -- A fixed point of `φ_τ` is a fixed point of `φ_τ^[n]`.
  H.sign_det_one_sub_eq_of_isCompact hH.isCompact (fun _ hp ↦ iterate_fixed hp n)
    hH.setOf_apply_left hH.setOf_apply_right hP₀ hP₁ hP₀' hP₁'

/-- *The index identity at a resonant bifurcation, for the iterates $`\varphi_{\tau}^{2 n}`.*
Suppose moreover that the points $`(\tau, z)` of $`[0, 1] \times U` with
$`\varphi_{\tau}^{2 n}(z) = z` form a compact set and that, at $`\tau = 0` and $`\tau = 1`, every
point of {lean}`U` fixed by $`\varphi_{\tau}^{2 n}` is fixed by $`\varphi_{\tau}^n` (no point of
{lean}`U` has a least period dividing $`2 n` but not {lean}`n`). Then, with the derivatives
{lean}`P₀` and {lean}`P₁` of {lean}`φ₀` and {lean}`φ₁` at the fixed points and {lean}`Q` and
{lean}`Q'` of $`\varphi_1^n` at {lean}`q` and {lean}`q'`, nondegenerate as fixed points of the
$`2 n`-th iterates,

$`\operatorname{sign} \det (1 - P_0^n P_0^n) = \operatorname{sign} \det (1 - P_1^n P_1^n) + n (\operatorname{sign} \det (1 - Q Q) + \operatorname{sign} \det (1 - Q' Q'))`.
-/
theorem sign_det_one_sub_pow_comp_pow_eq_add_mul (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[2 * n] p.2 = p.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * n] z = z → φ₀^[n] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * n] z = z → φ₁^[n] z = z)
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - (P₀ ^ n) ∘L (P₀ ^ n)).det ≠ 0) (hP₁' : (1 - (P₁ ^ n) ∘L (P₁ ^ n)).det ≠ 0)
    (hQd : (1 - Q ∘L Q).det ≠ 0) (hQd' : (1 - Q' ∘L Q').det ≠ 0) :
    (SignType.sign (1 - (P₀ ^ n) ∘L (P₀ ^ n)).det : ℤ) =
      SignType.sign (1 - (P₁ ^ n) ∘L (P₁ ^ n)).det +
        n * (SignType.sign (1 - Q ∘L Q).det + SignType.sign (1 - Q' ∘L Q').det) := by
  -- `φ^[2 n]` has derivative `Pⁿ Pⁿ = P²ⁿ` at a fixed point and `Q Q` at `q`.
  rw [← P₀.pow_two_mul_eq_comp] at hP₀'
  rw [← P₁.pow_two_mul_eq_comp] at hP₁'
  rw [← P₀.pow_two_mul_eq_comp, ← P₁.pow_two_mul_eq_comp]
  exact hH.sign_det_one_sub_pow_eq_add_mul_of_dvd (dvd_mul_left n 2) hK
    ((setOf_mem_and_iterate_mul_eq h₀).trans hH.setOf_left)
    ((setOf_mem_and_iterate_mul_eq h₁).trans hH.setOf_right) hP₀ hP₁
    (hQ.iterate_two_mul_of_iterate (hH.minimalPeriod_eq ▸ iterate_minimalPeriod))
    (hQ'.iterate_two_mul_of_iterate (hH.minimalPeriod_eq' ▸ iterate_minimalPeriod)) hd hd' hP₀'
    hP₁' hQd hQd'

/-- The sign arithmetic of the $`2 n`-th iterates at a resonant bifurcation: if
$`A = B + n (a b + (-a) b')` for nonzero signs and $`n \ge 2`, then $`b' = b`. -/
private theorem signType_aux_two_mul {n : ℕ} (hn : 2 ≤ n) : ∀ A B a b b' : SignType, A ≠ 0 →
    B ≠ 0 → a ≠ 0 → b ≠ 0 → b' ≠ 0 →
    (A : ℤ) = B + n * (((a * b : SignType) : ℤ) + ((-a * b' : SignType) : ℤ)) → b' = b := by
  intro A B a b b'
  cases A <;> cases B <;> cases a <;> cases b <;> cases b' <;> simp <;> omega

/-- *The two orbits born at a resonant bifurcation have the same sign of $`\det (1 + Q)`*, under the
hypotheses of
{name}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_comp_pow_eq_add_mul`:
$`\operatorname{sign} \det (1 + Q') = \operatorname{sign} \det (1 + Q)`. Since
$`\det (1 - Q Q) = \det (1 - Q) \det (1 + Q)` and the orbits have opposite signs of $`\det (1 - Q)`,
the index identity for the $`2 n`-th iterates has last term
$`n \operatorname{sign} \det (1 - Q) (\operatorname{sign} \det (1 + Q) - \operatorname{sign} \det (1 + Q'))`,
of absolute value $`2 n \ge 4` unless the two signs agree, while the difference of its first two
terms is at most $`2`. -/
theorem sign_det_one_add_eq_sign_det_one_add (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[2 * n] p.2 = p.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * n] z = z → φ₀^[n] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * n] z = z → φ₁^[n] z = z)
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - (P₀ ^ n) ∘L (P₀ ^ n)).det ≠ 0) (hP₁' : (1 - (P₁ ^ n) ∘L (P₁ ^ n)).det ≠ 0)
    (hQd : (1 - Q ∘L Q).det ≠ 0) (hQd' : (1 - Q' ∘L Q').det ≠ 0) :
    SignType.sign (1 + Q').det = SignType.sign (1 + Q).det := by
  have h₂ := hH.sign_det_one_sub_pow_comp_pow_eq_add_mul hK h₀ h₁ hP₀ hP₁ hQ hQ' hd hd' hP₀' hP₁'
    hQd hQd'
  -- The orbits have opposite signs of `det (1 - Q)`, by the index of the `n`-th iterates.
  have hneg := hH.sign_det_one_sub_eq_neg hP₀ hP₁ hQ hQ' hd hd'
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQd)
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQd')
  rw [ContinuousLinearMap.det_one_sub_comp_self Q, ContinuousLinearMap.det_one_sub_comp_self Q',
    sign_mul, sign_mul, hneg] at h₂
  exact signType_aux_two_mul hH.two_le _ _ _ _ _ (sign_ne_zero.2 hP₀') (sign_ne_zero.2 hP₁')
    (sign_ne_zero.2 (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQd))
    (sign_ne_zero.2 (ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hQd))
    (sign_ne_zero.2 (ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hQd')) h₂

/-- *The fixed point keeps the sign of $`\det (1 + P)`* at a resonant bifurcation of order
$`n \ge 3`, when the fixed points of $`\varphi_{\tau}^{2 n}` in {lean}`U` form a compact set along
the homotopy and are, at $`\tau = 0` and $`\tau = 1`, fixed by $`\varphi_{\tau}^n`: the derivatives
{lean}`P₀` and {lean}`P₁` of {lean}`φ₀` and {lean}`φ₁` at their fixed points, with $`1 - P_0 P_0`
and $`1 - P_1 P_1` invertible, have
$`\operatorname{sign} \det (1 + P_1) = \operatorname{sign} \det (1 + P_0)`. Then {lean}`p₀` and
{lean}`p₁` are also the only points of {lean}`U` fixed by {lean}`φ₀^[2]` and {lean}`φ₁^[2]`, since
the points of the two orbits have least period $`n \ge 3`, so the index of $`\varphi_{\tau}^2` gives
$`\operatorname{sign} \det (1 - P_1 P_1) = \operatorname{sign} \det (1 - P_0 P_0)`, and
$`\det (1 - P P) = \det (1 - P) \det (1 + P)`. No derivatives along the two orbits are needed here;
{forward}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq` covers every order
$`n \ge 2`. -/
theorem sign_det_one_add_eq_of_three_le (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    (hn : 3 ≤ n)
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[2 * n] p.2 = p.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * n] z = z → φ₀^[n] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * n] z = z → φ₁^[n] z = z)
    {P₀ P₁ : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0) (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) :
    SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det := by
  -- The only points of `U` fixed by `φ₀^[2]` and `φ₁^[2]` are `p₀` and `p₁`, since a point of
  -- either orbit has least period `n ≥ 3`.
  have hset₀ : {z | z ∈ U ∧ φ₀^[2] z = z} = {p₀} :=
    setOf_iterate_eq_singleton two_pos hn hH.apply_left hH.mem_left
      (fun z hz hzn ↦ .inl ((Set.ext_iff.1 hH.setOf_left z).1 ⟨hz, hzn⟩))
      fun z hz h2 ↦ h₀ z hz (IsPeriodicPt.mul_const h2 n).eq
  have hset₁ : {z | z ∈ U ∧ φ₁^[2] z = z} = {p₁} := by
    refine setOf_iterate_eq_singleton two_pos hn hH.apply_right hH.mem_right (fun z hz hzn ↦ ?_)
      fun z hz h2 ↦ h₁ z hz (IsPeriodicPt.mul_const h2 n).eq
    have hq : q ∈ periodicPts φ₁ :=
      minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [hH.minimalPeriod_eq]; omega)
    have hq' : q' ∈ periodicPts φ₁ :=
      minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [hH.minimalPeriod_eq']; omega)
    rcases (Set.ext_iff.1 hH.setOf_right z).1 ⟨hz, hzn⟩ with h | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact .inl h
    · exact .inr ((minimalPeriod_apply_iterate hq i).trans hH.minimalPeriod_eq)
    · exact .inr ((minimalPeriod_apply_iterate hq' i).trans hH.minimalPeriod_eq')
  -- The index of `φ_τ^[2]` gives `sign det (1 - P₁ P₁) = sign det (1 - P₀ P₀)`.
  have h₂ := H.sign_det_one_sub_comp_self_eq_of_isCompact hK
    (fun p hp ↦ (hp.mul_const n).eq)
    hH.apply_left hH.apply_right hset₀ hset₁ hP₀ hP₁ hP₀' hP₁'
  -- The fixed point keeps the sign of `det (1 - P)`, by the index of `φ_τ`.
  have h₁' := hH.sign_det_one_sub_eq hP₀ hP₁
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
  exact ContinuousLinearMap.sign_det_one_add_eq_of_comp_self hP₁' h₂ h₁'

/-- *The fixed point keeps the sign of $`\det (1 + P)`* at a resonant bifurcation of any order
{lean}`n`, when the fixed points of $`\varphi_{\tau}^{2 n}` in {lean}`U` form a compact set along
the homotopy and are, at $`\tau = 0` and $`\tau = 1`, fixed by $`\varphi_{\tau}^n`: the derivatives
{lean}`P₀` and {lean}`P₁` of {lean}`φ₀` and {lean}`φ₁` at their fixed points, with $`1 - P_0 P_0`
and $`1 - P_1 P_1` invertible, have
$`\operatorname{sign} \det (1 + P_1) = \operatorname{sign} \det (1 + P_0)`, for a map {lean}`φ₁`
differentiable along the two orbits, with nondegenerate derivatives {lean}`Q` and {lean}`Q'` of
$`\varphi_1^n` at {lean}`q` and {lean}`q'`. For $`n \ge 3` this is
{name}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_of_three_le`. For $`n = 2`
the index of the {lean}`n`-th iterates gives
$`\operatorname{sign} \det (1 - P_1 P_1) = \operatorname{sign} \det (1 - P_0 P_0)`
({name}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq`), and the index of
$`\varphi_{\tau}` gives $`\operatorname{sign} \det (1 - P_1) = \operatorname{sign} \det (1 - P_0)`
({name}`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq`), while
$`\det (1 - P P) = \det (1 - P) \det (1 + P)`. -/
theorem sign_det_one_add_eq (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[2 * n] p.2 = p.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * n] z = z → φ₀^[n] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * n] z = z → φ₁^[n] z = z)
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0) (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det := by
  rcases Nat.lt_or_eq_of_le hH.two_le with hn | rfl
  · exact hH.sign_det_one_add_eq_of_three_le hn hK h₀ h₁ hP₀ hP₁ hP₀' hP₁'
  · -- For `n = 2` the `n`-th iterates are the second iterates.
    have hsq (P : E →L[ℝ] E) : P ^ 2 = P ∘L P := by
      rw [sq, ContinuousLinearMap.mul_def]
    have h₂ := hH.sign_det_one_sub_pow_eq hP₀ hP₁ hQ hQ' hd hd' (hsq P₀ ▸ hP₀') (hsq P₁ ▸ hP₁')
      hQd hQd'
    rw [hsq, hsq] at h₂
    exact ContinuousLinearMap.sign_det_one_add_eq_of_comp_self hP₁' h₂
      (hH.sign_det_one_sub_eq hP₀ hP₁ (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
        (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁'))

end IsResonantBifurcation

end ContinuousMap.Homotopy
