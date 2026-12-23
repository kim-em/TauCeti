/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Coercive
public import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Analysis.Normed.Operator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The abstract Schwarz theory

Let $`V` be a real Hilbert space, whose inner product plays the role of the energy form $`a`, and
let $`\operatorname{Rt}(i)`, continuous $`\mathbb{R}`-linear maps from $`\operatorname{Vi}(i)` to
$`V`, be a finite family of extension maps from local Hilbert spaces $`\operatorname{Vi}(i)`, whose
inner products play the role of the local forms. The operator {forward}`TauCeti.schwarzOp`, with
$`\operatorname{schwarzOp}(\operatorname{Rt}, i) = \operatorname{Rt}(i) \circ \operatorname{Rt}(i)^\dagger`
is the projection-like operator of the $`i`-th space, and the additive Schwarz operator is the sum
$`\sum_i \operatorname{schwarzOp}(\operatorname{Rt}, i)`. This file bounds its quadratic form and
spectrum under the three assumptions of the abstract theory of Toselli and Widlund.

The lower bound and the minimal-energy characterisation of the inverse hold for any finite index
type. In the upper bound the family is indexed by {forward_lean}`Fin (N + 1)`: index $`0` is the
coarse space, which is exempt from the strengthened Cauchy–Schwarz inequalities.

## Main definitions

* {forward}`TauCeti.schwarzOp`: the operator
  $`\operatorname{Rt}(i) \circ \operatorname{Rt}(i)^\dagger`.
* {forward}`TauCeti.IsStableDecomposition`: every $`u` is $`\sum_i \operatorname{Rt}(i)(w(i))` with
  $`\sum_i \|w(i)\|^2 \le C_0^2 \|u\|^2`.
* {forward}`TauCeti.IsStrengthenedCauchySchwarz`: the strengthened Cauchy–Schwarz inequalities among
  the spaces $`1, \ldots, N`, with a matrix $`\varepsilon` of entries in $`[0, 1]`.
* {forward}`TauCeti.IsLocallyStable`: $`\|\operatorname{Rt}(i)(u)\|^2 \le \omega \|u\|^2` on the
  range of $`\operatorname{Rt}(i)^\dagger`, with $`\omega > 0`.

## Main results

* {forward}`TauCeti.inner_sum_apply_sq_le`: the Cauchy–Schwarz inequality
  $`\langle z, \sum_i \operatorname{Rt}(i)(w(i)) \rangle^2 \le \left(\sum_i \|w(i)\|^2\right) \langle (\sum_i \operatorname{schwarzOp}(\operatorname{Rt}, i))(z), z \rangle`.
* {forward}`TauCeti.isLeast_inner_ringInverse_sum_schwarzOp`: when the additive operator $`P` is
  invertible, $`\langle P^{-1}(u), u \rangle` is the least value of $`\sum_i \|w(i)\|^2` over the
  decompositions $`u = \sum_i \operatorname{Rt}(i)(w(i))`.
* {forward}`TauCeti.IsStableDecomposition.inv_mul_norm_sq_le`: under a stable decomposition,
  $`(C_0^2)^{-1} \|u\|^2 \le \langle P(u), u \rangle`.
* {forward}`TauCeti.norm_schwarzOp_le` and {forward}`TauCeti.norm_sum_schwarzOp_le`:
  $`\|\operatorname{schwarzOp}(\operatorname{Rt}, i)\| \le \omega`, and
  $`\|\sum_i \operatorname{schwarzOp}(\operatorname{Rt}, i)\| \le \omega \|\varepsilon\|` for a
  family satisfying the strengthened inequalities.
* {forward}`TauCeti.schwarz_upper`:
  $`\langle P(u), u \rangle \le \omega (\|\varepsilon\| + 1) \|u\|^2`.
* {forward}`TauCeti.spectrum_schwarz_subset`: the spectrum of $`P` lies in
  $`[(C_0^2)^{-1}, \omega (\|\varepsilon\| + 1)]`.

The norm $`\|\varepsilon\|` is the Euclidean operator norm of the scope Matrix.Norms.L2Operator,
which for a symmetric $`\varepsilon` is its spectral radius. The bound $`\|\varepsilon\| \le N` for
a symmetric matrix with entries in $`[0, 1]` and at most $`N` nonzero entries in each row is
{name}`Matrix.IsHermitian.l2_opNorm_le_of_card_row_support_le`.

## References

* A. Toselli, O. Widlund, _Domain Decomposition Methods — Algorithms and Theory_, Springer Series
  in Computational Mathematics 34, Springer, 2005: Assumptions 2.2–2.4 (p. 40), Lemma 2.5
  (p. 41), Lemma 2.6 (p. 42), Theorem 2.7 (p. 43) and Lemma 2.10 (p. 47).

## Provenance

Adapted from NASC/Multilevel/SchwarzAndMultigrid.lean in B. Braams,
[lean-NASC](https://github.com/bjbraams/lean-NASC) ({url}`https://github.com/bjbraams/lean-NASC`).
The finite-dimensional statements there are proved here for Hilbert spaces, with the invertibility
of the additive operator obtained from its coercivity.
-/

public section

open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {ι : Type*} {Vi : ι → Type*} [∀ i, NormedAddCommGroup (Vi i)]
  [∀ i, InnerProductSpace ℝ (Vi i)] [∀ i, CompleteSpace (Vi i)]

/-- The Schwarz projection-like operator
$`P_i = \operatorname{Rt}(i) \circ \operatorname{Rt}(i)^\dagger` of the {lean}`i`-th local space,
for extension maps {lean}`Rt i : Vi i →L[ℝ] V` (Toselli–Widlund, §2.2). -/
noncomputable def schwarzOp (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) : V →L[ℝ] V :=
  Rt i ∘L adjoint (Rt i)

/-- The operator {lean}`schwarzOp Rt i` is
$`\operatorname{Rt}(i) \circ \operatorname{Rt}(i)^\dagger`. -/
theorem schwarzOp_def (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) :
    schwarzOp Rt i = Rt i ∘L adjoint (Rt i) :=
  (rfl)

/-- The value of {lean}`schwarzOp Rt i` at {lean}`u` is {lean}`Rt i (adjoint (Rt i) u)`. -/
@[simp]
theorem schwarzOp_apply (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) (u : V) :
    schwarzOp Rt i u = Rt i (adjoint (Rt i) u) :=
  (rfl)

/-- The operator {lean}`schwarzOp Rt i` is self-adjoint. -/
theorem isSelfAdjoint_schwarzOp (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) :
    IsSelfAdjoint (schwarzOp Rt i) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', schwarzOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- The bilinear form of {lean}`schwarzOp Rt i` is the local inner product of the adjoint images:
$`\langle P_i(u), v \rangle = \langle \operatorname{Rt}(i)^\dagger(u), \operatorname{Rt}(i)^\dagger(v) \rangle`.
-/
theorem inner_schwarzOp_apply (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) (u v : V) :
    ⟪schwarzOp Rt i u, v⟫_ℝ = ⟪adjoint (Rt i) u, adjoint (Rt i) v⟫_ℝ := by
  rw [schwarzOp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The quadratic form of {lean}`schwarzOp Rt i` is $`\|\operatorname{Rt}(i)^\dagger(u)\|^2`. -/
theorem inner_schwarzOp_apply_self (Rt : ∀ i, Vi i →L[ℝ] V) (i : ι) (u : V) :
    ⟪schwarzOp Rt i u, u⟫_ℝ = ‖adjoint (Rt i) u‖ ^ 2 := by
  rw [inner_schwarzOp_apply, real_inner_self_eq_norm_sq]

/-- If $`\|\operatorname{Rt}(i)(u)\|^2 \le \omega \|u\|^2` on the range of
$`\operatorname{Rt}(i)^\dagger`, with $`\omega \ge 0`, then {lean}`‖schwarzOp Rt i‖ ≤ ω`. -/
theorem norm_schwarzOp_le {Rt : ∀ i, Vi i →L[ℝ] V} {i : ι} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ∀ u ∈ Set.range (adjoint (Rt i)), ‖Rt i u‖ ^ 2 ≤ ω * ‖u‖ ^ 2) :
    ‖schwarzOp Rt i‖ ≤ ω := by
  refine ContinuousLinearMap.opNorm_le_bound _ hω0 fun u ↦ ?_
  have h1 : ‖schwarzOp Rt i u‖ ^ 2 ≤ ω * (‖schwarzOp Rt i u‖ * ‖u‖) :=
    (hω _ ⟨u, rfl⟩).trans (mul_le_mul_of_nonneg_left
      ((inner_schwarzOp_apply_self Rt i u).symm.le.trans (real_inner_le_norm _ _)) hω0)
  rcases (norm_nonneg (schwarzOp Rt i u)).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hω0 (norm_nonneg u)
  · exact le_of_mul_le_mul_left (by linarith) hpos

section Fintype

variable [Fintype ι]

/-- The bilinear form of the additive Schwarz operator:
$`\langle (\sum_i P_i)(u), v \rangle = \sum_i \langle \operatorname{Rt}(i)^\dagger(u), \operatorname{Rt}(i)^\dagger(v) \rangle`.
-/
theorem inner_sum_schwarzOp_apply (Rt : ∀ i, Vi i →L[ℝ] V) (u v : V) :
    ⟪(∑ i, schwarzOp Rt i) u, v⟫_ℝ = ∑ i, ⟪adjoint (Rt i) u, adjoint (Rt i) v⟫_ℝ := by
  simp only [sum_apply, sum_inner, inner_schwarzOp_apply]

/-- The quadratic form of the additive Schwarz operator is
$`\sum_i \|\operatorname{Rt}(i)^\dagger(u)\|^2`. -/
theorem inner_sum_schwarzOp_apply_self (Rt : ∀ i, Vi i →L[ℝ] V) (u : V) :
    ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ = ∑ i, ‖adjoint (Rt i) u‖ ^ 2 := by
  simp only [inner_sum_schwarzOp_apply, real_inner_self_eq_norm_sq]

/-- The quadratic form of the additive Schwarz operator is nonnegative. -/
theorem inner_sum_schwarzOp_apply_self_nonneg (Rt : ∀ i, Vi i →L[ℝ] V) (u : V) :
    0 ≤ ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
  rw [inner_sum_schwarzOp_apply_self]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- *The Cauchy–Schwarz inequality of the additive Schwarz operator* $`P = \sum_i P_i`:
$`\langle z, \sum_i \operatorname{Rt}(i)(w(i)) \rangle^2 \le \left(\sum_i \|w(i)\|^2\right) \langle P(z), z \rangle`.
-/
theorem inner_sum_apply_sq_le (Rt : ∀ i, Vi i →L[ℝ] V) (z : V) (w : ∀ i, Vi i) :
    ⟪z, ∑ i, Rt i (w i)⟫_ℝ ^ 2 ≤ (∑ i, ‖w i‖ ^ 2) * ⟪(∑ i, schwarzOp Rt i) z, z⟫_ℝ := by
  have h : ⟪z, ∑ i, Rt i (w i)⟫_ℝ = ∑ i, ⟪adjoint (Rt i) z, w i⟫_ℝ := by
    simp only [inner_sum, ContinuousLinearMap.adjoint_inner_left]
  have habs : |∑ i, ⟪adjoint (Rt i) z, w i⟫_ℝ| ≤ ∑ i, ‖adjoint (Rt i) z‖ * ‖w i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
  rw [h, inner_sum_schwarzOp_apply_self, mul_comm]
  calc (∑ i, ⟪adjoint (Rt i) z, w i⟫_ℝ) ^ 2 = |∑ i, ⟪adjoint (Rt i) z, w i⟫_ℝ| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (∑ i, ‖adjoint (Rt i) z‖ * ‖w i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- *The inverse of the additive Schwarz operator as a minimal energy* (Toselli–Widlund, Lemma 2.5,
(2.12)). When $`P = \sum_i P_i` is invertible, $`\langle P^{-1}(u), u \rangle` is the least value of
$`\sum_i \|w(i)\|^2` over the decompositions $`u = \sum_i \operatorname{Rt}(i)(w(i))`; it is
attained at $`w(i) = \operatorname{Rt}(i)^\dagger(P^{-1}(u))`. -/
theorem isLeast_inner_ringInverse_sum_schwarzOp {Rt : ∀ i, Vi i →L[ℝ] V}
    (hP : IsUnit (∑ i, schwarzOp Rt i)) (u : V) :
    IsLeast {t : ℝ | ∃ w : ∀ i, Vi i, u = ∑ i, Rt i (w i) ∧ t = ∑ i, ‖w i‖ ^ 2}
      ⟪Ring.inverse (∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
  have hPz := ContinuousLinearMap.apply_ringInverse_apply hP u
  generalize Ring.inverse (∑ i, schwarzOp Rt i) u = z at hPz ⊢
  have hq : ⟪z, u⟫_ℝ = ∑ i, ‖adjoint (Rt i) z‖ ^ 2 := by
    rw [← inner_sum_schwarzOp_apply_self, hPz, real_inner_comm]
  refine ⟨⟨fun i ↦ adjoint (Rt i) z, hPz.symm.trans ?_, hq⟩, ?_⟩
  · simp only [sum_apply, schwarzOp_apply]
  · rintro t ⟨w, hu, rfl⟩
    have key := inner_sum_apply_sq_le Rt z w
    rw [← hu, hPz, real_inner_comm z u] at key
    have hq0 : 0 ≤ ⟪z, u⟫_ℝ := hq ▸ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rcases hq0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    · exact le_of_mul_le_mul_right ((sq _).ge.trans key) hpos

/-- *Stable decomposition* (Toselli–Widlund, Assumption 2.2): every $`u` has a decomposition
$`u = \sum_i \operatorname{Rt}(i)(w(i))` with $`\sum_i \|w(i)\|^2 \le C_0^2 \|u\|^2`. -/
def IsStableDecomposition (Rt : ∀ i, Vi i →L[ℝ] V) (C₀ : ℝ) : Prop :=
  ∀ u : V, ∃ w : ∀ i, Vi i, u = ∑ i, Rt i (w i) ∧ ∑ i, ‖w i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2

omit [CompleteSpace V] [∀ i, CompleteSpace (Vi i)] in
/-- The defining property of a stable decomposition. -/
theorem isStableDecomposition_iff {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ : ℝ} :
    IsStableDecomposition Rt C₀ ↔
      ∀ u : V, ∃ w : ∀ i, Vi i, u = ∑ i, Rt i (w i) ∧ ∑ i, ‖w i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2 :=
  Iff.rfl

/-- Under a stable decomposition with constant {lean}`C₀`,
$`\|u\|^2 \le C_0^2 \langle P(u), u \rangle` for the additive Schwarz operator $`P = \sum_i P_i`. -/
theorem IsStableDecomposition.norm_sq_le {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ : ℝ}
    (h : IsStableDecomposition Rt C₀) (u : V) :
    ‖u‖ ^ 2 ≤ C₀ ^ 2 * ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
  obtain ⟨w, hu, hw⟩ := h u
  have hP := inner_sum_schwarzOp_apply_self_nonneg Rt u
  have key := inner_sum_apply_sq_le Rt u w
  rw [← hu, real_inner_self_eq_norm_sq] at key
  rcases (sq_nonneg ‖u‖).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) hP
  · have h2 := key.trans (mul_le_mul_of_nonneg_right hw hP)
    exact le_of_mul_le_mul_left (by linarith) hpos

/-- *The lower bound of the additive Schwarz operator* (Toselli–Widlund, Lemma 2.5, (2.13)): under a
stable decomposition with constant {lean}`C₀`, $`(C_0^2)^{-1} \|u\|^2 \le \langle P(u), u \rangle`.
-/
theorem IsStableDecomposition.inv_mul_norm_sq_le {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ : ℝ}
    (h : IsStableDecomposition Rt C₀) (u : V) :
    (C₀ ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
  rcases eq_or_ne C₀ 0 with rfl | hC
  · rw [zero_pow two_ne_zero, inv_zero, zero_mul]
    exact inner_sum_schwarzOp_apply_self_nonneg Rt u
  · exact (inv_mul_le_iff₀ (by positivity)).2 (h.norm_sq_le u)

/-- Under a stable decomposition the additive Schwarz operator is invertible. For $`C_0 = 0` the
space {lean}`V` is trivial. -/
theorem IsStableDecomposition.isUnit_sum_schwarzOp {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ : ℝ}
    (h : IsStableDecomposition Rt C₀) : IsUnit (∑ i, schwarzOp Rt i) := by
  rcases eq_or_ne C₀ 0 with rfl | hC
  · refine ContinuousLinearMap.isUnit_of_coercive _ one_pos fun z ↦ ?_
    have hz := h.norm_sq_le z
    rw [zero_pow two_ne_zero, zero_mul] at hz
    rw [RCLike.re_to_real, one_mul]
    exact hz.trans (inner_sum_schwarzOp_apply_self_nonneg Rt z)
  · exact ContinuousLinearMap.isUnit_of_coercive _ (inv_pos.2 (by positivity)) fun z ↦
      (h.inv_mul_norm_sq_le z).trans_eq (RCLike.re_to_real).symm

/-- *Local stability* (Toselli–Widlund, Assumption 2.4): $`\omega > 0` and
$`\|\operatorname{Rt}(i)(u)\|^2 \le \omega \|u\|^2` for $`u` in the range of
$`\operatorname{Rt}(i)^\dagger`. -/
def IsLocallyStable (Rt : ∀ i, Vi i →L[ℝ] V) (ω : ℝ) : Prop :=
  0 < ω ∧ ∀ i, ∀ u ∈ Set.range (adjoint (Rt i)), ‖Rt i u‖ ^ 2 ≤ ω * ‖u‖ ^ 2

omit [Fintype ι] in
/-- The defining property of local stability. -/
theorem isLocallyStable_iff {Rt : ∀ i, Vi i →L[ℝ] V} {ω : ℝ} :
    IsLocallyStable Rt ω ↔
      0 < ω ∧ ∀ i, ∀ u ∈ Set.range (adjoint (Rt i)), ‖Rt i u‖ ^ 2 ≤ ω * ‖u‖ ^ 2 :=
  Iff.rfl

omit [Fintype ι] in
/-- Under local stability with constant {lean}`ω`, each {lean}`schwarzOp Rt i` has norm at most
{lean}`ω` (Toselli–Widlund, Lemma 2.6). -/
theorem IsLocallyStable.norm_schwarzOp_le {Rt : ∀ i, Vi i →L[ℝ] V} {ω : ℝ}
    (h : IsLocallyStable Rt ω) (i : ι) : ‖schwarzOp Rt i‖ ≤ ω :=
  TauCeti.norm_schwarzOp_le h.1.le (h.2 i)

open scoped Matrix.Norms.L2Operator

/-- If the ranges of the extension maps satisfy the strengthened Cauchy–Schwarz inequalities
$`\langle \operatorname{Rt}(i)(u), \operatorname{Rt}(j)(v) \rangle \le \varepsilon(i, j) \|\operatorname{Rt}(i)(u)\| \|\operatorname{Rt}(j)(v)\|`
and $`\|\operatorname{Rt}(i)(u)\|^2 \le \omega \|u\|^2` on the range of
$`\operatorname{Rt}(i)^\dagger`, with $`\omega \ge 0`, then
$`\|\sum_i \operatorname{schwarzOp}(\operatorname{Rt}, i)\| \le \omega \|\varepsilon\|` for the
Euclidean operator norm of {lean}`ε`. -/
theorem norm_sum_schwarzOp_le [DecidableEq ι] {Rt : ∀ i, Vi i →L[ℝ] V} {ε : Matrix ι ι ℝ}
    {ω : ℝ} (hω0 : 0 ≤ ω)
    (hε : ∀ i j (u : Vi i) (v : Vi j), ⟪Rt i u, Rt j v⟫_ℝ ≤ ε i j * ‖Rt i u‖ * ‖Rt j v‖)
    (hω : ∀ i, ∀ u ∈ Set.range (adjoint (Rt i)), ‖Rt i u‖ ^ 2 ≤ ω * ‖u‖ ^ 2) :
    ‖∑ i, schwarzOp Rt i‖ ≤ ω * ‖ε‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hω0 (norm_nonneg ε)) fun u ↦ ?_
  have h1 : ‖(∑ i, schwarzOp Rt i) u‖ ^ 2 ≤
      ω * ‖ε‖ * (‖(∑ i, schwarzOp Rt i) u‖ * ‖u‖) := by
    calc ‖(∑ i, schwarzOp Rt i) u‖ ^ 2 = ‖∑ i, schwarzOp Rt i u‖ ^ 2 := by
          rw [sum_apply]
      _ ≤ ‖ε‖ * ∑ i, ‖schwarzOp Rt i u‖ ^ 2 :=
          ε.norm_sum_sq_le_l2_opNorm_mul_of_inner_le _ fun i j ↦ hε i j _ _
      _ ≤ ‖ε‖ * ∑ i, ω * ‖adjoint (Rt i) u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hω i _ ⟨u, rfl⟩)
            (norm_nonneg ε)
      _ = ω * ‖ε‖ * ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ := by
          rw [inner_sum_schwarzOp_apply_self, ← Finset.mul_sum]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _)
          (mul_nonneg hω0 (norm_nonneg ε))
  rcases (norm_nonneg ((∑ i, schwarzOp Rt i) u)).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg hω0 (norm_nonneg ε)) (norm_nonneg u)
  · exact le_of_mul_le_mul_left (by linarith) hpos

end Fintype

section Coarse

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {Vi : Fin (N + 1) → Type*} [∀ i, NormedAddCommGroup (Vi i)]
  [∀ i, InnerProductSpace ℝ (Vi i)] [∀ i, CompleteSpace (Vi i)]

/-- *Strengthened Cauchy–Schwarz inequalities* among the local spaces $`1, \ldots, N`
(Toselli–Widlund, Assumption 2.3), with $`0 \le \varepsilon i j \le 1`. The coarse space of index
$`0` is exempt. -/
def IsStrengthenedCauchySchwarz (Rt : ∀ i, Vi i →L[ℝ] V) (ε : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j, 0 ≤ ε i j ∧ ε i j ≤ 1) ∧
    ∀ i j (u : Vi i.succ) (v : Vi j.succ),
      |⟪Rt i.succ u, Rt j.succ v⟫_ℝ| ≤ ε i j * ‖Rt i.succ u‖ * ‖Rt j.succ v‖

omit [CompleteSpace V] [∀ i, CompleteSpace (Vi i)] in
/-- The defining property of the strengthened Cauchy–Schwarz inequalities. -/
theorem isStrengthenedCauchySchwarz_iff {Rt : ∀ i, Vi i →L[ℝ] V}
    {ε : Matrix (Fin N) (Fin N) ℝ} :
    IsStrengthenedCauchySchwarz Rt ε ↔ (∀ i j, 0 ≤ ε i j ∧ ε i j ≤ 1) ∧
      ∀ i j (u : Vi i.succ) (v : Vi j.succ),
        |⟪Rt i.succ u, Rt j.succ v⟫_ℝ| ≤ ε i j * ‖Rt i.succ u‖ * ‖Rt j.succ v‖ :=
  Iff.rfl

/-- *The upper bound* (Toselli–Widlund, Lemma 2.6). Under the strengthened Cauchy–Schwarz
inequalities and local stability, the additive Schwarz operator
$`P = \sum_i P_i` satisfies $`\langle P(u), u \rangle \le \omega (\|\varepsilon\| + 1) \|u\|^2`. -/
theorem schwarz_upper {Rt : ∀ i, Vi i →L[ℝ] V} {ε : Matrix (Fin N) (Fin N) ℝ} {ω : ℝ}
    (hε : IsStrengthenedCauchySchwarz Rt ε) (hω : IsLocallyStable Rt ω) :
    ∀ u : V, ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ ≤ ω * (‖ε‖ + 1) * ‖u‖ ^ 2 := by
  intro u
  have hS : ‖∑ i : Fin N, schwarzOp Rt i.succ‖ ≤ ω * ‖ε‖ :=
    norm_sum_schwarzOp_le (Rt := fun i : Fin N ↦ Rt i.succ) hω.1.le
      (fun i j u v ↦ (le_abs_self _).trans (hε.2 i j u v)) fun i ↦ hω.2 i.succ
  have h0 := (le_abs_self _).trans ((schwarzOp Rt 0).abs_re_inner_map_self_le_opNorm u)
  have h1 := (le_abs_self _).trans
    ((∑ i : Fin N, schwarzOp Rt i.succ).abs_re_inner_map_self_le_opNorm u)
  rw [RCLike.re_to_real] at h0 h1
  rw [Fin.sum_univ_succ, add_apply, inner_add_left]
  nlinarith [mul_le_mul_of_nonneg_right (hω.norm_schwarzOp_le 0) (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right hS (sq_nonneg ‖u‖)]

/-- *The condition number bound* (Toselli–Widlund, Theorem 2.7). Under a stable decomposition,
the strengthened Cauchy–Schwarz inequalities and local stability, the spectrum of the additive
Schwarz operator lies in $`[(C_0^2)^{-1}, \omega (\|\varepsilon\| + 1)]`. -/
theorem spectrum_schwarz_subset {Rt : ∀ i, Vi i →L[ℝ] V} {C₀ ω : ℝ}
    {ε : Matrix (Fin N) (Fin N) ℝ} (h₀ : IsStableDecomposition Rt C₀)
    (hε : IsStrengthenedCauchySchwarz Rt ε) (hω : IsLocallyStable Rt ω) :
    spectrum ℝ (∑ i, schwarzOp Rt i) ⊆ Set.Icc ((C₀ ^ 2)⁻¹) (ω * (‖ε‖ + 1)) := fun _ hc ↦
  ⟨ContinuousLinearMap.spectrum_subset_Ici_of_forall_mul_norm_sq_le_inner _
      h₀.inv_mul_norm_sq_le hc,
    ContinuousLinearMap.spectrum_subset_Iic_of_forall_inner_le_mul_norm_sq _
      (schwarz_upper hε hω) hc⟩

end Coarse

end TauCeti
