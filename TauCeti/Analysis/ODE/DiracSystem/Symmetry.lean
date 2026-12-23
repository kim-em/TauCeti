/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Basic
import TauCeti.Analysis.ODE.DiracSystem.ChainRule
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetries of the Dirac fundamental matrix

For a potential $`q`, locally integrable on $`[0, \infty)`, the fundamental matrix
$`M_q(t, z) = [[A, B], [C, D]]` of the Dirac system $`\Omega X' = z X - Q_q X`
({name}`TauCeti.diracFundamentalMatrix`) has three symmetries, all consequences of the uniqueness of
solutions ({name}`TauCeti.IsDiracSolution.eq_diracFundamentalMatrix_mulVec`).

* *Reflection.* $`Q_q` has real entries, so $`M_q(t, \overline{z}) = \overline{M_q(t, z)}` entrywise
  for every complex potential: $`A, B, C, D` are real entire functions
  ({forward}`TauCeti.diracFundamentalMatrix_conj`,
  {forward}`TauCeti.conj_diracFundamentalMatrix_conj`,
  {forward}`TauCeti.conj_diracFundamentalMatrix_ofReal`). For $`t \ge 0` this needs $`q` integrable
  only on $`[0, t]`.
* *Sign of the potential.* $`\Omega Q_q \Omega^{-1} = -Q_q = Q_{-q}`, so conjugation by $`\Omega`
  carries solutions for $`q` to solutions for $`-q`, and $`\Omega M_q(t, z) = M_{-q}(t, z) \Omega`
  ({forward}`TauCeti.mul_diracFundamentalMatrix_neg_potential`). In entries, $`A_{-q} = D_q`,
  $`B_{-q} = -C_q`, $`C_{-q} = -B_q` and $`D_{-q} = A_q`
  ({forward}`TauCeti.diracFundamentalMatrix_neg_potential`).
* *Parity.* Conjugation by $`\operatorname{diag}(1, -1)` changes the sign of the spectral parameter
  and replaces $`q` by $`\operatorname{conj}(q)`, so
  $`M_{\overline{q}}(t, -z) = \operatorname{diag}(1, -1) M_q(t, z) \operatorname{diag}(1, -1)`
  ({forward}`TauCeti.diracFundamentalMatrix_neg_of_eqOn_conj`). For a real potential, $`A` and $`D`
  are even and $`B` and $`C` are odd in $`z`
  ({forward}`TauCeti.diracFundamentalMatrix_neg_of_im_eq_zero`).

All three are instances of a general principle: a continuous $`\mathbb{R}`-linear equivalence of
$`\mathbb{C}^2` intertwining the Dirac coefficients carries solutions to solutions
({forward}`TauCeti.IsDiracSolution.continuousLinearEquiv_comp`). In particular an invertible
constant matrix $`S` with $`S (-\Omega(z - Q_q(s))) = (-\Omega(z' - Q_{q'}(s))) S` for every
$`s \ge 0` intertwines the fundamental matrices, $`S M_q(t, z) = M_{q'}(t, z') S`
({forward}`TauCeti.mul_diracFundamentalMatrix_of_mul_eq`); if $`S S' = 1`, then
$`M_{q'}(t, z') = S M_q(t, z) S'` ({forward}`TauCeti.diracFundamentalMatrix_eq_mul_mul_of_mul_eq`).

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, _On pointwise convergence of the non-linear Fourier transform_, arXiv:2210.12286,
  §3.1.
-/

public section

open MeasureTheory Set Matrix Complex ComplexConjugate
open scoped Interval

namespace TauCeti

variable {q q' : ℝ → ℂ} {z z' : ℂ} {t : ℝ}

/-- A continuous $`\mathbb{R}`-linear equivalence {lean}`L` of $`\mathbb{C}^2` with
$`L (-\Omega(z - Q_q(s)) v) = -\Omega(z' - Q_{q'}(s)) L v` for every $`s \ge 0` carries solutions of
the Dirac system for $`(q, z)` to solutions for $`(q', z')`. -/
theorem IsDiracSolution.continuousLinearEquiv_comp {X : ℝ → Fin 2 → ℂ}
    (hX : IsDiracSolution q z X) (L : (Fin 2 → ℂ) ≃L[ℝ] (Fin 2 → ℂ))
    (h : ∀ s ∈ Ici 0, ∀ v, L (diracCoeff q z s *ᵥ v) = diracCoeff q' z' s *ᵥ L v) :
    IsDiracSolution q' z' fun t ↦ L (X t) := by
  refine isDiracSolution_iff.2 ⟨L.continuous.comp_continuousOn hX.continuousOn, fun t ht ↦ ?_⟩
  have hint : ∫ s in (0 : ℝ)..t, diracCoeff q' z' s *ᵥ L (X s) =
      ∫ s in (0 : ℝ)..t, L (diracCoeff q z s *ᵥ X s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    exact (h s hs.1 (X s)).symm
  rw [hint, L.intervalIntegral_comp_comm, hX.eq_add_integral ht, map_add]

/-- An invertible constant matrix {lean}`S` intertwining the Dirac coefficients of $`(q, z)` and
$`(q', z')` on $`[0, \infty)` carries solutions of the Dirac system for $`(q, z)` to solutions for
$`(q', z')`. -/
theorem IsDiracSolution.mulVec_of_mul_eq {X : ℝ → Fin 2 → ℂ} (hX : IsDiracSolution q z X)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : IsUnit S)
    (h : ∀ s ∈ Ici 0, S * diracCoeff q z s = diracCoeff q' z' s * S) :
    IsDiracSolution q' z' fun t ↦ S *ᵥ X t := by
  have := hS.invertible
  let L : (Fin 2 → ℂ) ≃L[ℝ] (Fin 2 → ℂ) :=
    (toLinearEquiv' S this).toContinuousLinearEquiv.restrictScalars ℝ
  have hL (v : Fin 2 → ℂ) : L v = S *ᵥ v :=
    (LinearMap.congr_fun (toLinearEquiv'_apply S this) v).trans
      ((congrArg (· v) (toLin'_apply' S)).trans (mulVecLin_apply S v))
  simpa only [hL] using
    hX.continuousLinearEquiv_comp L fun s hs v ↦ by simp only [hL, mulVec_mulVec, h s hs]

/-- *Intertwining the fundamental matrices.* If {lean}`q` and {lean}`q'` are locally integrable on
$`[0, \infty)` and an invertible constant matrix {lean}`S` satisfies
$`S (-\Omega(z - Q_q(s))) = (-\Omega(z' - Q_{q'}(s))) S` for every $`s \ge 0`, then
$`S M_q(t, z) = M_{q'}(t, z') S` for $`t \ge 0`. -/
theorem mul_diracFundamentalMatrix_of_mul_eq (hq : LocallyIntegrableOn q (Ici 0))
    (hq' : LocallyIntegrableOn q' (Ici 0)) {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : IsUnit S)
    (h : ∀ s ∈ Ici 0, S * diracCoeff q z s = diracCoeff q' z' s * S) (ht : 0 ≤ t) :
    S * diracFundamentalMatrix q t z = diracFundamentalMatrix q' t z' * S := by
  have hq't : IntegrableOn q' (Icc 0 t) :=
    hq'.integrableOn_Icc_of_Ici _
  have key (v : Fin 2 → ℂ) :
      (S * diracFundamentalMatrix q t z) *ᵥ v = (diracFundamentalMatrix q' t z' * S) *ᵥ v := by
    have := ((isDiracSolution_diracFundamentalMatrix_mulVec hq z v).mulVec_of_mul_eq hS
      h).eq_diracFundamentalMatrix_mulVec hq't ht
    simpa [mulVec_mulVec] using this
  ext i j
  simpa [mulVec_single] using congrFun (key (Pi.single j 1)) i

/-- If {lean}`q` and {lean}`q'` are locally integrable on $`[0, \infty)` and a constant matrix
{lean}`S` with right inverse {lean}`S'` satisfies
$`S (-\Omega(z - Q_q(s))) = (-\Omega(z' - Q_{q'}(s))) S` for every $`s \ge 0`, then
$`M_{q'}(t, z') = S M_q(t, z) S'` for $`t \ge 0`. -/
theorem diracFundamentalMatrix_eq_mul_mul_of_mul_eq (hq : LocallyIntegrableOn q (Ici 0))
    (hq' : LocallyIntegrableOn q' (Ici 0)) {S S' : Matrix (Fin 2) (Fin 2) ℂ} (hSS' : S * S' = 1)
    (h : ∀ s ∈ Ici 0, S * diracCoeff q z s = diracCoeff q' z' s * S) (ht : 0 ≤ t) :
    diracFundamentalMatrix q' t z' = S * diracFundamentalMatrix q t z * S' := by
  rw [mul_diracFundamentalMatrix_of_mul_eq hq hq'
    ((isUnit_iff_isUnit_det S).2 (isUnit_det_of_right_inverse hSS')) h ht, Matrix.mul_assoc,
    hSS', Matrix.mul_one]

/-- Complex conjugation of the entries of a solution of the Dirac system for $`(q, z)` gives a
solution for {lean}`(q, conj z)`: the matrix $`Q_q` has real entries. -/
theorem IsDiracSolution.star {X : ℝ → Fin 2 → ℂ} (hX : IsDiracSolution q z X) :
    IsDiracSolution q (conj z) fun t ↦ star (X t) := by
  have hc (s : ℝ) : (diracCoeff q z s).map (starRingEnd ℂ) = diracCoeff q (conj z) s := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diracCoeff_def]
  simpa only [starL'_apply] using hX.continuousLinearEquiv_comp (starL' ℝ) fun s _ v ↦ by
    ext i
    rw [starL'_apply, starL'_apply, ← hc]
    exact RingHom.map_mulVec (starRingEnd ℂ) (diracCoeff q z s) v i

/-- *Reflection symmetry.* For a potential {lean}`q` integrable on $`[0, t]` with $`t \ge 0`,
$`M_q(t, \overline{z}) = \overline{M_q(t, z)}` entrywise. In particular the entries $`A, B, C, D` of
the fundamental matrix are real entire functions, for every complex potential. -/
theorem diracFundamentalMatrix_conj (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    diracFundamentalMatrix q t (conj z) = (diracFundamentalMatrix q t z).map (starRingEnd ℂ) := by
  -- Replace `q` by its zero extension `1_{[0, t]} q`, which is locally integrable on `[0, ∞)`.
  rw [← diracFundamentalMatrix_indicator ht (conj z), ← diracFundamentalMatrix_indicator ht z]
  have hqc : LocallyIntegrableOn ((Icc 0 t).indicator q) (Ici 0) :=
    hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet
  ext i j
  have := congrFun ((isDiracSolution_diracFundamentalMatrix_mulVec hqc z
    (Pi.single j 1)).star.eq_diracFundamentalMatrix_mulVec
      (hqc.integrableOn_Icc_of_Ici t) ht) i
  rw [diracFundamentalMatrix_zero, one_mulVec, ← Pi.single_star, star_one, mulVec_single] at this
  simpa using this.symm

/-- The entries of the fundamental matrix are real entire functions: for {lean}`q` integrable on
$`[0, t]` with $`t \ge 0`, $`\overline{M_q(t, \overline{z})} = M_q(t, z)` entrywise. -/
theorem conj_diracFundamentalMatrix_conj (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (z : ℂ) (i j : Fin 2) :
    conj (diracFundamentalMatrix q t (conj z) i j) = diracFundamentalMatrix q t z i j := by
  rw [diracFundamentalMatrix_conj hq ht z, map_apply, conj_conj]

/-- On the real axis the entries of the fundamental matrix are real: for $`x : \mathbb{R}`,
$`\overline{M_q(t, x)} = M_q(t, x)` entrywise. -/
theorem conj_diracFundamentalMatrix_ofReal (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    (x : ℝ) (i j : Fin 2) :
    conj (diracFundamentalMatrix q t x i j) = diracFundamentalMatrix q t x i j := by
  simpa only [conj_ofReal] using conj_diracFundamentalMatrix_conj hq ht (x : ℂ) i j

/-- *The sign of the potential.* For {lean}`q` locally integrable on $`[0, \infty)` and $`t \ge 0`,
the fundamental matrix of $`-q` is $`M_{-q}(t, z) = \Omega M_q(t, z) \Omega^{-1}`: with
$`M_q = [[A, B], [C, D]]`, $`A_{-q} = D_q`, $`B_{-q} = -C_q`, $`C_{-q} = -B_q` and $`D_{-q} = A_q`.
Hence $`\Theta_{-q} = \Omega \Phi_q` and $`\Phi_{-q} = -\Omega \Theta_q` for the columns
$`\Theta = (A, C)` and $`\Phi = (B, D)`. -/
theorem diracFundamentalMatrix_neg_potential (hq : LocallyIntegrableOn q (Ici 0)) (ht : 0 ≤ t)
    (z : ℂ) :
    diracFundamentalMatrix (-q) t z =
      !![diracFundamentalMatrix q t z 1 1, -diracFundamentalMatrix q t z 1 0;
        -diracFundamentalMatrix q t z 0 1, diracFundamentalMatrix q t z 0 0] := by
  rw [diracFundamentalMatrix_eq_mul_mul_of_mul_eq (S := !![0, 1; -1, 0]) (S' := !![0, -1; 1, 0])
    hq hq.neg ?_ (fun s _ ↦ ?_) ht, eta_fin_two (diracFundamentalMatrix q t z)]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diracCoeff_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring

/-- *The sign of the potential, as an intertwining.* For {lean}`q` locally integrable on
$`[0, \infty)` and $`t \ge 0`, $`\Omega M_q(t, z) = M_{-q}(t, z) \Omega` with
$`\Omega = [[0, 1], [-1, 0]]`: conjugation by $`\Omega` changes the sign of the potential,
$`\Omega Q_q \Omega^{-1} = Q_{-q}`. -/
theorem mul_diracFundamentalMatrix_neg_potential (hq : LocallyIntegrableOn q (Ici 0))
    (ht : 0 ≤ t) (z : ℂ) :
    !![0, 1; -1, 0] * diracFundamentalMatrix q t z =
      diracFundamentalMatrix (-q) t z * !![0, 1; -1, 0] := by
  rw [diracFundamentalMatrix_neg_potential hq ht z, eta_fin_two (diracFundamentalMatrix q t z)]
  simp

/-- *Parity.* For {lean}`q` locally integrable on $`[0, \infty)`, a potential {lean}`q'` equal to
{lean}`conj q` on $`[0, \infty)`, and $`t \ge 0`, conjugation by $`\operatorname{diag}(1, -1)`
changes the sign of the spectral parameter:
$`M_{q'}(t, -z) = \operatorname{diag}(1, -1) M_q(t, z) \operatorname{diag}(1, -1)`. So
$`A_{q'}(t, -z) = A_q(t, z)`, $`B_{q'}(t, -z) = -B_q(t, z)`, $`C_{q'}(t, -z) = -C_q(t, z)` and
$`D_{q'}(t, -z) = D_q(t, z)`. -/
theorem diracFundamentalMatrix_neg_of_eqOn_conj (hq : LocallyIntegrableOn q (Ici 0))
    (hconj : EqOn q' (fun s ↦ conj (q s)) (Ici 0)) (ht : 0 ≤ t) (z : ℂ) :
    diracFundamentalMatrix q' t (-z) =
      !![diracFundamentalMatrix q t z 0 0, -diracFundamentalMatrix q t z 0 1;
        -diracFundamentalMatrix q t z 1 0, diracFundamentalMatrix q t z 1 1] := by
  have hqc : LocallyIntegrableOn q' (Ici 0) := by
    refine LocallyIntegrableOn.congr ((ae_restrict_mem measurableSet_Ici).mono
      fun s hs ↦ (hconj hs).symm) fun x hx ↦ ?_
    obtain ⟨U, hU, hi⟩ := hq x hx
    exact ⟨U, hU, conjCLE.toContinuousLinearMap.integrable_comp hi⟩
  rw [diracFundamentalMatrix_eq_mul_mul_of_mul_eq (S := !![1, 0; 0, -1]) (S' := !![1, 0; 0, -1])
    hq hqc ?_ (fun s hs ↦ ?_) ht, eta_fin_two (diracFundamentalMatrix q t z)]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diracCoeff_def, Matrix.mul_apply, Fin.sum_univ_two, hconj hs] <;> ring

/-- *Parity for real potentials.* For a potential {lean}`q`, locally integrable and real on
$`[0, \infty)`, and $`t \ge 0`, $`A` and $`D` are even and $`B` and $`C` are odd in {lean}`z`:
$`M_q(t, -z) = \operatorname{diag}(1, -1) M_q(t, z) \operatorname{diag}(1, -1)`. -/
theorem diracFundamentalMatrix_neg_of_im_eq_zero (hq : LocallyIntegrableOn q (Ici 0))
    (hre : ∀ s ∈ Ici 0, (q s).im = 0) (ht : 0 ≤ t) (z : ℂ) :
    diracFundamentalMatrix q t (-z) =
      !![diracFundamentalMatrix q t z 0 0, -diracFundamentalMatrix q t z 0 1;
        -diracFundamentalMatrix q t z 1 0, diracFundamentalMatrix q t z 1 1] :=
  diracFundamentalMatrix_neg_of_eqOn_conj hq (fun s hs ↦ (conj_eq_iff_im.2 (hre s hs)).symm) ht z

end TauCeti
