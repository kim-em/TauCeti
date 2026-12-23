/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!

# Commutator and Robertson–Schrödinger uncertainty relations, and canonical eigenvector exclusion

## i. Overview

This file proves the commutator uncertainty inequality on exact operator domains via
{name}`LinearPMap` and {name}`LinearPMap.IsFormalAdjoint`, and eigenvector exclusion for canonical
pairs $`[P, Q] \psi = i \psi` on a complex inner-product space. The exclusion uses
{name}`LinearPMap.IsFormalAdjoint.inner_commutator_eq_zero_of_apply_eq_smul` from
{module}`TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint`.

It also defines expectation, centered image and standard deviation for partial linear operators
(read as statistics for unit vectors $`\|\psi\| = 1`),
and proves the Robertson–Schrödinger inequality with covariance term on $`D(AB) \cap D(BA)`,
for all real shifts.

## ii. Key results

- {forward}`LinearPMap.IsFormalAdjoint.commutator_uncertainty` :
  $`\frac{1}{2} \|\langle \psi, A(B(\psi)) - B(A(\psi)) \rangle\| \le \|A(\psi) - a \cdot \psi\| \cdot \|B(\psi) - b \cdot \psi\|`
  on $`D(AB) \cap D(BA)` for formally self-adjoint $`A, B`.
- {forward}`LinearPMap.IsFormalAdjoint.canonical_commutator_lower_bound` :
  $`\frac{1}{2} \|\psi\|^2 \le \|P(\psi) - a \cdot \psi\| \cdot \|Q(\psi) - b \cdot \psi\|` for all
  real $`a, b`, for formally self-adjoint $`P, Q` with $`P(Q(\psi)) - Q(P(\psi)) = I \cdot \psi` on
  $`D(PQ) \cap D(QP)`.
- {forward}`LinearPMap.IsFormalAdjoint.not_eigenvector_left_and_right_of_canonical_commutator` : no
  nonzero vector in $`D(PQ) \cap D(QP)` with $`[P, Q] \psi = I \cdot \psi` for formally self-adjoint
  $`P, Q` is an eigenvector of $`P` or $`Q`.
- {forward}`LinearPMap.expectation`, {forward}`LinearPMap.centeredApply`,
  {forward}`LinearPMap.stddev` : expectation, centered image and standard deviation of a partial
  linear operator (read as statistics for unit vectors), with evaluation lemmas
  {forward (full := LinearPMap.expectation_def)}`expectation_def`,
  {forward (full := LinearPMap.centeredApply_def)}`centeredApply_def`,
  {forward (full := LinearPMap.stddev_def)}`stddev_def` and
  {forward (full := LinearPMap.stddev_nonneg)}`stddev_nonneg`,
  {forward (full := LinearPMap.stddev_eq_zero_iff)}`stddev_eq_zero_iff`, and
  {forward (full := LinearPMap.stddev_sq_eq)}`stddev_sq_eq` (for $`\|\psi\| = 1`).
- {forward}`LinearPMap.IsFormalAdjoint.inner_self_apply_eq_ofReal_expectation` : for formally
  self-adjoint $`A`, the diagonal inner product $`\langle \psi, A(\psi) \rangle_{\mathbb{C}}` is the
  real expectation.
- {forward}`LinearPMap.IsFormalAdjoint.robertson_schrodinger_le` : for formally self-adjoint
  $`A, B`, partial $`\mathbb{C}`-linear maps from $`E` to $`E`,, $`\psi` in $`D(AB) \cap D(BA)` and
  real shifts $`a, b`, the squared commutator and covariance terms are bounded by
  $`(\|(A - a)\psi\| \cdot \|(B - b)\psi\|)^2`.
- {forward}`LinearPMap.IsFormalAdjoint.robertson_schrodinger_expectation_le` : the
  $`a = \langle A\rangle_{\psi}`, $`b = \langle B\rangle_{\psi}` instance, stated with
  {forward (full := LinearPMap.centeredApply)}`centeredApply` and
  {forward (full := LinearPMap.stddev)}`stddev`.

The form inequality
$`|\operatorname{Im} \langle (A - a)\psi, (B - b)\psi \rangle| \le \|(A - a)\psi\| \cdot \|(B - b)\psi\|`
for $`\psi \in D(A) \cap D(B)` and real shifts $`a, b` is {name}`TauCeti.abs_im_inner_le_norm`
applied to the two centred vectors $`A(\psi) - a \cdot \psi` and $`B(\psi) - b \cdot \psi`; equality
holds exactly in the case of {name}`TauCeti.abs_im_inner_eq_norm_iff`.

## iii. References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, Theorem 8.2.
* M. Cipollina, the module Physlib.QuantumMechanics.Operators.Uncertainty in Physlib
  (https://github.com/leanprover-community/physlib/blob/master/Physlib/QuantumMechanics/Operators/Uncertainty.lean):
  Robertson and Robertson–Schrödinger bounds for symmetric partial linear maps. This file proves the
  commutator form and the Robertson–Schrödinger form independently, over Mathlib alone.

-/

open Complex InnerProductSpace

section ComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace LinearPMap.IsFormalAdjoint

private lemma two_mul_im_inner_smul_sub_eq_norm_commutator {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    2 * |(⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩, (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ).im| =
      ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ := by
  set u := (a : ℂ) • ψ - A ⟨ψ, hψA⟩
  set v := (b : ℂ) • ψ - B ⟨ψ, hψB⟩
  have hvA : v ∈ A.domain := A.domain.sub_mem (A.domain.smul_mem _ hψA) hAB
  have huB : u ∈ B.domain := B.domain.sub_mem (B.domain.smul_mem _ hψB) hBA
  have hu : ⟪u, v⟫_ℂ = ⟪ψ, (a : ℂ) • v - A ⟨v, hvA⟩⟫_ℂ := by
    simpa only [Complex.conj_ofReal] using hA.inner_smul_sub_eq (a : ℂ) ⟨ψ, hψA⟩ ⟨v, hvA⟩
  have hv : ⟪v, u⟫_ℂ = ⟪ψ, (b : ℂ) • u - B ⟨u, huB⟩⟫_ℂ := by
    simpa only [Complex.conj_ofReal] using hB.inner_smul_sub_eq (b : ℂ) ⟨ψ, hψB⟩ ⟨u, huB⟩
  have hAv : A ⟨v, hvA⟩ = (b : ℂ) • A ⟨ψ, hψA⟩ - A ⟨B ⟨ψ, hψB⟩, hAB⟩ :=
    A.apply_smul_sub (b : ℂ) hψA hAB hvA
  have hBu : B ⟨u, huB⟩ = (a : ℂ) • B ⟨ψ, hψB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩ :=
    B.apply_smul_sub (a : ℂ) hψB hBA huB
  have hcomm : ((a : ℂ) • v - A ⟨v, hvA⟩) - ((b : ℂ) • u - B ⟨u, huB⟩) =
      A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩ := by
    rw [hAv, hBu]
    simp only [u, v]
    module
  have him : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ = ((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I := by
    rw [← inner_conj_symm v u, Complex.sub_conj]
  have hdiff : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ =
      ⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ := by
    rw [hu, hv, ← inner_sub_right, hcomm]
  have hnorm : ‖((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I‖ = 2 * |(⟪u, v⟫_ℂ).im| := by
    simp
  rw [← hnorm, ← him, hdiff]

/-- *Commutator uncertainty inequality* (Teschl, Theorem 8.2): for formally self-adjoint operators
$`A, B` and {lean}`ψ` in the common product domain $`D(AB) \cap D(BA)`,
$`\frac{1}{2} \|\langle \psi, [A, B]\psi \rangle\| \le \|A(\psi) - a \cdot \psi\| \cdot \|B(\psi) - b \cdot \psi\|`.
-/
public theorem commutator_uncertainty {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    (1 / 2 : ℝ) * ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ ≤
      ‖A ⟨ψ, hψA⟩ - (a : ℂ) • ψ‖ * ‖B ⟨ψ, hψB⟩ - (b : ℂ) • ψ‖ := by
  rw [← two_mul_im_inner_smul_sub_eq_norm_commutator hA hB a b hψA hψB hAB hBA,
    norm_sub_rev (A ⟨ψ, hψA⟩), norm_sub_rev (B ⟨ψ, hψB⟩)]
  linarith [TauCeti.abs_im_inner_le_norm ((a : ℂ) • ψ - A ⟨ψ, hψA⟩)
    ((b : ℂ) • ψ - B ⟨ψ, hψB⟩)]

/-- *Homogeneous canonical commutator bound*: if $`P, Q` are formally self-adjoint with
$`P(Q(\psi)) - Q(P(\psi)) = I \cdot \psi` on $`D(PQ) \cap D(QP)`, then for all real $`a, b`,
$`\frac{1}{2} \|\psi\|^2 \le \|P(\psi) - a \cdot \psi\| \cdot \|Q(\psi) - b \cdot \psi\|`. For a
unit vector {lean}`ψ` and $`a, b` the expectations of $`P, Q`, the right side is the uncertainty
product $`\Delta_{\psi} P \cdot \Delta_{\psi} Q`, so
$`\Delta_{\psi} P \cdot \Delta_{\psi} Q \ge \frac{1}{2}`; for a nonzero {lean}`ψ`, divide by
$`\|\psi\|^2`. -/
public theorem canonical_commutator_lower_bound {P Q : E →ₗ.[ℂ] E}
    (hP : P.IsFormalAdjoint P) (hQ : Q.IsFormalAdjoint Q) (a b : ℝ) {ψ : E}
    (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain)
    (hPQ_dom : Q ⟨ψ, hψQ⟩ ∈ P.domain) (hQP_dom : P ⟨ψ, hψP⟩ ∈ Q.domain)
    (hPQ : P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ = Complex.I • ψ) :
    (1 / 2 : ℝ) * ‖ψ‖ ^ 2 ≤ ‖P ⟨ψ, hψP⟩ - (a : ℂ) • ψ‖ * ‖Q ⟨ψ, hψQ⟩ - (b : ℂ) • ψ‖ := by
  have h := commutator_uncertainty hP hQ a b hψP hψQ hPQ_dom hQP_dom
  simpa [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul] using h

/-- *Eigenvector exclusion for canonical pairs*: a nonzero vector {lean}`ψ` in $`D(PQ) \cap D(QP)`
with $`P(Q(\psi)) - Q(P(\psi)) = I \cdot \psi` for formally self-adjoint $`P, Q` cannot be an
eigenvector of {lean}`P` or of {lean}`Q`. -/
public theorem not_eigenvector_left_and_right_of_canonical_commutator {P Q : E →ₗ.[ℂ] E}
    (hP : P.IsFormalAdjoint P) (hQ : Q.IsFormalAdjoint Q) {ψ : E}
    (hψ : ψ ≠ 0) (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain)
    (hPQ_dom : Q ⟨ψ, hψQ⟩ ∈ P.domain) (hQP_dom : P ⟨ψ, hψP⟩ ∈ Q.domain)
    (hPQ : P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ = Complex.I • ψ) :
    (¬ ∃ lam : ℂ, P ⟨ψ, hψP⟩ = lam • ψ) ∧ (¬ ∃ lam : ℂ, Q ⟨ψ, hψQ⟩ = lam • ψ) := by
  have h1 : ⟪ψ, P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩⟫_ℂ ≠ 0 := by
    rw [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K]
    exact mul_ne_zero Complex.I_ne_zero
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψ)))
  have h2 : ⟪ψ, Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ - P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩⟫_ℂ ≠ 0 := by
    rw [← neg_sub (P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩) (Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩), inner_neg_right,
      neg_ne_zero]
    exact h1
  exact ⟨fun ⟨_, h⟩ =>
      h1 (hP.inner_commutator_eq_zero_of_apply_eq_smul hψP hψQ hPQ_dom hQP_dom h),
    fun ⟨_, h⟩ =>
      h2 (hQ.inner_commutator_eq_zero_of_apply_eq_smul hψQ hψP hQP_dom hPQ_dom h)⟩

end LinearPMap.IsFormalAdjoint

namespace LinearPMap

/-! ### Expectation, standard deviation, and uncertainty inequalities -/

/-- The real expectation value $`\operatorname{Re} \langle \psi, A(\psi) \rangle_{\mathbb{C}}` of a
partial linear operator {lean}`A` in a vector {lean}`ψ ∈ A.domain`. Its reading as a mean assumes a
unit vector $`\|\psi\| = 1`. -/
public noncomputable def expectation (A : E →ₗ.[ℂ] E) (ψ : E)
    (hψA : ψ ∈ A.domain) : ℝ :=
  (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re

/-- The centered image $`(A - \langle A\rangle_{\psi} \cdot id) \psi` of a vector
{lean}`ψ ∈ A.domain`. -/
public noncomputable def centeredApply (A : E →ₗ.[ℂ] E) (ψ : E)
    (hψA : ψ ∈ A.domain) : E :=
  A ⟨ψ, hψA⟩ - (expectation A ψ hψA : ℂ) • ψ

/-- The standard deviation $`\Delta_{\psi} A = \|(A - \langle A\rangle_{\psi}) \psi\|` in a vector
{lean}`ψ ∈ A.domain`. Its reading as a standard deviation assumes a unit vector $`\|\psi\| = 1`. -/
public noncomputable def stddev (A : E →ₗ.[ℂ] E) (ψ : E)
    (hψA : ψ ∈ A.domain) : ℝ :=
  ‖centeredApply A ψ hψA‖

/-- Evaluation of {name}`expectation`. -/
public theorem expectation_def (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain) :
    expectation A ψ hψA = (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re := by
  rfl

/-- Evaluation of {name}`centeredApply`. -/
public theorem centeredApply_def (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain) :
    centeredApply A ψ hψA = A ⟨ψ, hψA⟩ - (expectation A ψ hψA : ℂ) • ψ := by
  rfl

/-- Evaluation of {name}`stddev`. -/
public theorem stddev_def (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain) :
    stddev A ψ hψA = ‖centeredApply A ψ hψA‖ := by
  rfl

/-- The standard deviation is nonnegative. -/
public theorem stddev_nonneg (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain) :
    0 ≤ stddev A ψ hψA :=
  norm_nonneg _

/-- The standard deviation vanishes exactly when {lean}`ψ` is an eigenvector for the expectation. -/
public theorem stddev_eq_zero_iff (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain) :
    stddev A ψ hψA = 0 ↔ A ⟨ψ, hψA⟩ = (expectation A ψ hψA : ℂ) • ψ := by
  rw [stddev_def, norm_eq_zero, centeredApply_def, sub_eq_zero]

/-- For a unit vector {lean}`ψ`, the squared standard deviation is
$`\|A(\psi)\|^2 - \langle A\rangle_{\psi}^2`. -/
public theorem stddev_sq_eq (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain) (hψ : ‖ψ‖ = 1) :
    stddev A ψ hψA ^ 2 = ‖A ⟨ψ, hψA⟩‖ ^ 2 - expectation A ψ hψA ^ 2 := by
  have hre : (⟪A ⟨ψ, hψA⟩, ψ⟫_ℂ).re = expectation A ψ hψA := by
    rw [expectation_def]
    exact inner_re_symm (𝕜 := ℂ) _ _
  rw [stddev_def, centeredApply_def, norm_sub_sq (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ)]
  simp [norm_smul, hψ, hre]
  ring

namespace IsFormalAdjoint

/-- For a formally self-adjoint {lean}`A`, the diagonal inner product is the real expectation. -/
public theorem inner_self_apply_eq_ofReal_expectation {A : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (ψ : E) (hψA : ψ ∈ A.domain) :
    (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ) = ((expectation A ψ hψA : ℝ) : ℂ) := by
  have him : (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).im = 0 := hA.im_inner_self_apply ⟨ψ, hψA⟩
  rw [expectation_def]
  apply Complex.ext
  · simp
  · rw [him, Complex.ofReal_im]

/-- *Robertson–Schrödinger uncertainty inequality* on exact operator domains: for formally
self-adjoint $`A, B`, partial $`\mathbb{C}`-linear maps from $`E` to $`E`,, {lean}`ψ` in
$`D(AB) \cap D(BA)` and real shifts $`a, b`,
$`\left(\frac{1}{2} \|\langle \psi, [A, B]\psi \rangle\|\right)^2 + (\operatorname{Re} \langle (A - a)\psi, (B - b)\psi \rangle)^2 \le (\|(A - a)\psi\| \cdot \|(B - b)\psi\|)^2`.
-/
public theorem robertson_schrodinger_le {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    ((1 / 2 : ℝ) * ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖) ^ 2 +
        (⟪A ⟨ψ, hψA⟩ - (a : ℂ) • ψ, B ⟨ψ, hψB⟩ - (b : ℂ) • ψ⟫_ℂ).re ^ 2 ≤
      (‖A ⟨ψ, hψA⟩ - (a : ℂ) • ψ‖ * ‖B ⟨ψ, hψB⟩ - (b : ℂ) • ψ‖) ^ 2 := by
  have hcomm := two_mul_im_inner_smul_sub_eq_norm_commutator hA hB a b hψA hψB hAB hBA
  have hrev : (⟪A ⟨ψ, hψA⟩ - (a : ℂ) • ψ, B ⟨ψ, hψB⟩ - (b : ℂ) • ψ⟫_ℂ) =
      (⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩, (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ) := by
    rw [← inner_neg_neg, neg_sub, neg_sub]
  have hsq : ∀ x : ℝ, ((1 / 2 : ℝ) * (2 * |x|)) ^ 2 = x ^ 2 := fun x => by
    rw [← sq_abs x]; ring
  rw [← hcomm, hrev, hsq, norm_sub_rev (A ⟨ψ, hψA⟩), norm_sub_rev (B ⟨ψ, hψB⟩)]
  exact TauCeti.im_inner_sq_add_re_inner_sq_le_norm_mul_norm_sq _ _

/-- *Robertson–Schrödinger inequality at the expectations*: the $`a = \langle A\rangle_{\psi}`,
$`b = \langle B\rangle_{\psi}` instance of {name}`robertson_schrodinger_le`, stated with
{name}`centeredApply` and {name}`stddev`. It holds for every {lean}`ψ` in the domain; only the
statistical reading of $`\langle A\rangle_{\psi}` and {name}`stddev` assumes $`\|\psi\| = 1`. -/
public theorem robertson_schrodinger_expectation_le {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    ((1 / 2 : ℝ) * ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖) ^ 2 +
        (⟪centeredApply A ψ hψA, centeredApply B ψ hψB⟫_ℂ).re ^ 2 ≤
      (stddev A ψ hψA * stddev B ψ hψB) ^ 2 := by
  have h := robertson_schrodinger_le hA hB
    (expectation A ψ hψA) (expectation B ψ hψB) hψA hψB hAB hBA
  simpa only [centeredApply_def, stddev_def] using h

end IsFormalAdjoint

end LinearPMap

end ComplexSpace
