/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Column reduction steps for diagonal-power matrix factorizations

Given a commutative ring $`R`, a field $`K` with an {name}`Algebra` structure over $`R` on $`K`, and
a diagonal-power factorization $`U \cdot Y = W \cdot \operatorname{diag}(\pi^k)` with $`W` an
$`\iota \times \iota` {name}`Matrix` over $`R` and $`Y \in \operatorname{SL}_{\iota}(R)`, this file
establishes the elementary column-reduction step replacing column $`i` of $`W` by $`v` (where
$`W \mathbin{*_v} a = \pi \bullet v` and $`a` is supported on columns of weight $`k(i)`), raising
$`k(i)` by $`1`, and strictly lowering $`\det W` under divisibility when {name}`Matrix.updateCol`
applied to $`1`, $`i` and $`a` lies in a prescribed submonoid $`H \le \operatorname{SL}_{\iota}(R)`.

## Main results

* {forward}`TauCeti.mul_diagonal_zpow_mul_updateCol`: elementary column step on
  $`W \cdot \operatorname{diag}(\pi^k)`.
* {forward}`IsUnit.det_ne_zero_of_mul_eq_mul_diagonal_zpow`: the integral factor $`W` in
  $`U \cdot Y = W \cdot \operatorname{diag}(\pi^k)` has nonzero determinant when $`U` is invertible
  and $`Y \in \operatorname{SL}_{\iota}(R)`.
* {forward}`TauCeti.exists_dvdNotUnit_det_mul_diagonal_zpow`: one-step descent in
  $`H \le \operatorname{SL}_{\iota}(R)` strictly lowering $`\det W` under divisibility.

## Provenance

Adapted from the source's column-update lemma for Hodge matrices, the source's determinant-descent
lemma for vectors in the kernel of $`\theta` on $`B_{\mathrm{dR}}`, and the nonzero-determinant step
of the source's existence theorem for Hodge frames in the file HodgeTateJumps.lean (under
src/Lib/PadicHodge/Crystalline) from [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from $`B_{\mathrm{dR}}^{+}` and
$`\operatorname{SL}_{\iota}(\mathbb{Q}_p^{\mathrm{alg}})` to an arbitrary commutative ring $`R`,
field $`K`, and submonoid $`H \le \operatorname{SL}_{\iota}(R)`.
-/

public section

open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Column step on a diagonal-power factorization: if {lean}`a` is supported where $`k(x) = k(i)`
and {lean}`W *ᵥ a = π • v`, right-multiplying $`W \cdot \operatorname{diag}(\pi^k)` by
{name}`Matrix.updateCol` applied to $`1`, $`i` and $`a` replaces column {lean}`i` of {lean}`W` by
{lean}`v` and raises {lean}`k i` by $`1`. -/
theorem TauCeti.mul_diagonal_zpow_mul_updateCol {K : Type*} [Field K] [Algebra R K]
    {π : R} (hπ : algebraMap R K π ≠ 0) {W : Matrix ι ι R} {k : ι → ℤ} {i : ι}
    {a v : ι → R} (h_supp : ∀ x, k x = k i ∨ a x = 0) (hv : W *ᵥ a = π • v) :
    (W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)) *
        ((1 : Matrix ι ι R).updateCol i a).map (algebraMap R K) =
      (W.updateCol i v).map (algebraMap R K) *
        Matrix.diagonal (fun j ↦ algebraMap R K π ^ Function.update k i (k i + 1) j) := by
  ext m l
  by_cases hl : l = i
  · calc ((W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)) *
            ((1 : Matrix ι ι R).updateCol i a).map (algebraMap R K)) m l
        = ∑ x, algebraMap R K (W m x) * algebraMap R K π ^ k x * algebraMap R K (a x) := by
          simp [hl, Matrix.mul_apply, Matrix.diagonal]
      _ = ∑ x, algebraMap R K π ^ k i * algebraMap R K (W m x * a x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases h_supp x with hx | hx
          · rw [hx, map_mul, mul_comm (algebraMap R K (W m x)), mul_assoc]
          · simp [hx]
      _ = algebraMap R K π ^ k i * algebraMap R K (π * v m) := by
          have hm : ∑ x, W m x * a x = π * v m := congrFun hv m
          rw [← Finset.mul_sum, ← map_sum, hm]
      _ = ((W.updateCol i v).map (algebraMap R K) *
            Matrix.diagonal (fun j ↦ algebraMap R K π ^ Function.update k i (k i + 1) j)) m l := by
          simp [hl, Matrix.mul_apply, Matrix.diagonal, zpow_add_one₀ hπ]; ring
  · simp [hl, Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]

/-- If an invertible matrix {lean}`U` over {lean}`K` satisfies
$`U \cdot Y = W \cdot \operatorname{diag}(\pi^k)` with $`Y \in \operatorname{SL}_{\iota}(R)`, then
the integral factor {lean}`W` has nonzero determinant. -/
theorem IsUnit.det_ne_zero_of_mul_eq_mul_diagonal_zpow {K : Type*} [Field K] [Algebra R K]
    {π : R} {U : Matrix ι ι K} (hU : IsUnit U)
    {Y : Matrix.SpecialLinearGroup ι R} {W : Matrix ι ι R} {k : ι → ℤ}
    (hUY : U * (Y : Matrix ι ι R).map (algebraMap R K) =
      W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)) :
    W.det ≠ 0 := by
  intro h0
  have hdet := congrArg Matrix.det hUY
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hYdet : algebraMap R K (Y : Matrix ι ι R).det = 1 := by rw [Y.prop, map_one]
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hYdet
  have hWdet : algebraMap R K W.det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hWdet
  rw [hYdet, mul_one, hWdet, zero_mul] at hdet
  exact (hU.map Matrix.detMonoidHom).ne_zero hdet

/-- Single column-reduction step in $`H \le \operatorname{SL}_{\iota}(R)`: given
$`U \cdot Y = W \cdot \operatorname{diag}(\pi^k)` with $`Y \in H`, {lean}`W.det ≠ 0`, and
$`a : \iota \to R` supported where $`k(x) = k(i)`, mapping into $`\pi \cdot R^{\iota}` under
{lean}`W`, and with {name}`Matrix.updateCol` applied to $`1`, $`i` and $`a` lying in $`H`, produces
a factorization with {lean}`∃ W' : Matrix ι ι R, DvdNotUnit W'.det W.det`. -/
theorem TauCeti.exists_dvdNotUnit_det_mul_diagonal_zpow {K : Type*} [Field K] [Algebra R K]
    {π : R} (hπ : ¬IsUnit π) (hπK : algebraMap R K π ≠ 0)
    {H : Submonoid (Matrix.SpecialLinearGroup ι R)} {U : Matrix ι ι K}
    {Y : Matrix.SpecialLinearGroup ι R} (hY : Y ∈ H) {W : Matrix ι ι R} {k : ι → ℤ}
    (hUY : U * (Y : Matrix ι ι R).map (algebraMap R K) =
      W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j))
    (hW : W.det ≠ 0) {i : ι} {a : ι → R}
    (h_supp : ∀ x, k x = k i ∨ a x = 0) (h_dvd : ∀ m, π ∣ (W *ᵥ a) m)
    (hE : ∃ E ∈ H, (E : Matrix ι ι R) = (1 : Matrix ι ι R).updateCol i a) :
    ∃ (W' : Matrix ι ι R) (Y' : Matrix.SpecialLinearGroup ι R) (k' : ι → ℤ), Y' ∈ H ∧
      U * (Y' : Matrix ι ι R).map (algebraMap R K) =
        W'.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k' j) ∧
      DvdNotUnit W'.det W.det := by
  choose v hv using h_dvd
  obtain ⟨E, hE_mem, hE_eq⟩ := hE
  have ha : a i = 1 := by
    rw [← Matrix.det_one_updateCol i a, ← hE_eq, E.prop]
  have h_det : W.det = π * (W.updateCol i v).det := by
    simpa [ha] using W.det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul (i := i) (funext hv)
  refine ⟨W.updateCol i v, Y * E, Function.update k i (k i + 1), H.mul_mem hY hE_mem, ?_,
    ⟨right_ne_zero_of_mul (h_det.symm.trans_ne hW), π, hπ, h_det.trans (mul_comm _ _)⟩⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, ← Matrix.mul_assoc, hUY, hE_eq]
  exact TauCeti.mul_diagonal_zpow_mul_updateCol hπK h_supp (funext hv)
