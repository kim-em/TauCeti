/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import scripts.DocRoles

set_option doc.verso true

/-!
# The lattice sums of $`\mathbb{Z} \tau + \mathbb{Z}` are Eisenstein series

For $`\tau` in the upper half-plane, the Eisenstein sums $`G(k) = \sum' \lambda^{-k}` of the lattice
$`\mathbb{Z} \tau + \mathbb{Z}` are Eisenstein series: $`G k = 2 \zeta(k) E_k(\tau)` for $`k \ge 3`,
by Mathlib's {name}`tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries`. As
$`\zeta(4) = \pi^4 / 90` and $`\zeta(6) = \pi^6 / 945`, the lattice invariants $`g_2 = 60 G 4` and
$`g_3 = 140 G 6` are $`(4 \pi^4 / 3) E_4(\tau)` and $`(8 \pi^6 / 27) E_6(\tau)`. In particular they
are holomorphic in $`\tau`.

## Main results

* {forward}`UpperHalfPlane.G_periodPair`:
  $`G(k)(\mathbb{Z} \tau + \mathbb{Z}) = 2 \zeta(k) E_k(\tau)` for $`k \ge 3`.
* {forward}`UpperHalfPlane.g₂_periodPair`, {forward}`UpperHalfPlane.g₃_periodPair`:
  $`g_2(\mathbb{Z} \tau + \mathbb{Z}) = (4 \pi^4 / 3) E_4(\tau)` and
  $`g_3(\mathbb{Z} \tau + \mathbb{Z}) = (8 \pi^6 / 27) E_6(\tau)`.
* {forward}`UpperHalfPlane.mdifferentiable_G_periodPair`: $`G(k)(\mathbb{Z} \tau + \mathbb{Z})` is
  holomorphic in $`\tau` for $`k \ge 3`; hence so are $`g_2(\mathbb{Z} \tau + \mathbb{Z})` and
  $`g_3(\mathbb{Z} \tau + \mathbb{Z})` ({forward}`UpperHalfPlane.mdifferentiable_g₂_periodPair`,
  {forward}`UpperHalfPlane.mdifferentiable_g₃_periodPair`).

## References

* J.-P. Serre, _A Course in Arithmetic_, Graduate Texts in Mathematics 7, Springer, 1973,
  §VII.2.3 and §VII.4.
-/

public noncomputable section

open Complex ModularForm UpperHalfPlane

open scoped Real

namespace UpperHalfPlane

/-- For $`k \ge 3` the lattice sum {lean}`τ.periodPair.G k` of $`\mathbb{Z} \tau + \mathbb{Z}` is
the Eisenstein series $`2 \zeta(k) E_k(\tau)`. -/
lemma G_periodPair (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    τ.periodPair.G k = 2 * riemannZeta k * E hk τ := by
  have h := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
  rw [PeriodPair.G,
    ← ((finTwoArrowEquiv ℤ).trans τ.periodPair.latticeEquivProd.symm.toEquiv).tsum_eq]
  -- Mathlib has no evaluation lemma for `E`, which is `(1 / 2) • eisensteinSeriesSIF` by
  -- definition; Mathlib's `EisensteinSeries.q_expansion_riemannZeta` unfolds it the same way.
  have hE : E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := rfl
  rw [hE, mul_comm 2, mul_assoc, ← mul_assoc 2, mul_one_div_cancel two_ne_zero, one_mul, ← h]
  refine tsum_congr fun v ↦ ?_
  simp [EisensteinSeries.eisSummand, PeriodPair.latticeEquiv_symm_apply]

/-- $`g_2(\mathbb{Z} \tau + \mathbb{Z}) = (4 \pi^4 / 3) E_4(\tau)`. -/
lemma g₂_periodPair (τ : ℍ) : τ.periodPair.g₂ = 4 * π ^ 4 / 3 * E₄ τ := by
  rw [PeriodPair.g₂, G_periodPair τ (by norm_num), Nat.cast_ofNat, riemannZeta_four]
  ring

/-- $`g_3(\mathbb{Z} \tau + \mathbb{Z}) = (8 \pi^6 / 27) E_6(\tau)`. -/
lemma g₃_periodPair (τ : ℍ) : τ.periodPair.g₃ = 8 * π ^ 6 / 27 * E₆ τ := by
  have hζ : riemannZeta 6 = π ^ 6 / 945 := by
    have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
    norm_num [bernoulli_six, Nat.factorial] at h
    rw [h]
    ring
  rw [PeriodPair.g₃, G_periodPair τ (by norm_num), Nat.cast_ofNat, hζ]
  ring

open scoped Manifold in
/-- For $`k \ge 3`, the lattice Eisenstein series $`G_k(\mathbb{Z} \tau + \mathbb{Z})` is
holomorphic in $`\tau`. -/
lemma mdifferentiable_G_periodPair {k : ℕ} (hk : 3 ≤ k) : MDiff fun τ : ℍ ↦ τ.periodPair.G k := by
  simp only [fun τ : ℍ ↦ G_periodPair τ hk]
  exact mdifferentiable_const.mul (ModularFormClass.holo (E hk))

open scoped Manifold in
/-- The lattice invariant $`g_2(\mathbb{Z} \tau + \mathbb{Z})` is holomorphic in $`\tau`. -/
lemma mdifferentiable_g₂_periodPair : MDiff fun τ : ℍ ↦ τ.periodPair.g₂ := by
  simp only [PeriodPair.g₂]
  exact mdifferentiable_const.mul (mdifferentiable_G_periodPair (by norm_num))

open scoped Manifold in
/-- The lattice invariant $`g_3(\mathbb{Z} \tau + \mathbb{Z})` is holomorphic in $`\tau`. -/
lemma mdifferentiable_g₃_periodPair : MDiff fun τ : ℍ ↦ τ.periodPair.g₃ := by
  simp only [PeriodPair.g₃]
  exact mdifferentiable_const.mul (mdifferentiable_G_periodPair (by norm_num))

end UpperHalfPlane
