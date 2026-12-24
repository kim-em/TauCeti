/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Examples.Analysis.Normed.Lp.Diagonal.HarmonicDiagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: compact maps and the direct method on $`\mathcal{l}^2`

Checks of compact diagonal maps and of minimization problems with and without minimizers, on
$`\mathcal{l}^2 = \mathcal{l}^2(\mathbb{N}, \mathbb{R})` with the unit vectors $`e_n` =
{forward_lean (ns := TauCeti.DirectMethodChecks)}`(lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℝ) 2)`.

Compact maps, for the compact injective diagonal map $`j = \operatorname{diag}(1/(n + 1))`
({name}`TauCeti.Examples.HarmonicDiagonal.j`,
{name}`TauCeti.Examples.HarmonicDiagonal.isCompactOperator_j`,
{name}`TauCeti.Examples.HarmonicDiagonal.injective_j`, here over $`\mathbb{R}`):

* $`\|j e_n\| = 1/(n + 1) \to 0`
  ({forward (full := TauCeti.DirectMethodChecks.norm_j_single)}`norm_j_single`,
  {forward (full := TauCeti.DirectMethodChecks.tendsto_norm_j_single)}`tendsto_norm_j_single`);
* the unbounded sequence $`u_n = (n + 1) e_n` has $`\|j u_n\| = 1`
  ({forward (full := TauCeti.DirectMethodChecks.norm_smul_single)}`norm_smul_single`,
  {forward (full := TauCeti.DirectMethodChecks.norm_j_smul_single)}`norm_j_smul_single`);
* the identity of $`\mathcal{l}^2` is not compact: this is
  {name (scope := "TauCeti.Examples.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic")}`TauCeti.CompactFormPairExamples.not_isCompactOperator_id`
  with $`𝕜 = \mathbb{R}`.

Minimization:

* $`\|u\|^2` attains its infimum $`0` on $`\mathcal{l}^2` at $`0`
  ({forward (full := TauCeti.DirectMethodChecks.isMinOn_norm_sq)}`isMinOn_norm_sq`);
* the energy $`E(u) = \|k(u)\|^2 = \sum |u_n|^2/(n + 1)`,
  $`k = \operatorname{diag}(1/\sqrt{n + 1})`, is positive on the unit sphere $`S`
  ({forward (full := TauCeti.DirectMethodChecks.energy_pos)}`energy_pos`) with $`E(e_n) = 1/(n + 1)`
  ({forward (full := TauCeti.DirectMethodChecks.energy_single)}`energy_single`), so it has no
  minimizer on $`S`
  ({forward (full := TauCeti.DirectMethodChecks.not_exists_isMinOn_energy_sphere)}`not_exists_isMinOn_energy_sphere`),
  although $`S` is bounded;
* $`E(u) = -\langle e_0, u\rangle` is unbounded below on $`\mathcal{l}^2`
  ({forward (full := TauCeti.DirectMethodChecks.not_bddBelow_neg_inner)}`not_bddBelow_neg_inner`),
  $`\operatorname{sInf}(E '' \mathcal{l}^2)` is the junk value $`0`
  ({forward (full := TauCeti.DirectMethodChecks.sInf_neg_inner)}`sInf_neg_inner`), and $`E` has no
  minimizer
  ({forward (full := TauCeti.DirectMethodChecks.not_exists_isMinOn_neg_inner)}`not_exists_isMinOn_neg_inner`).
-/

public section

open Filter Set
open scoped lp ENNReal NNReal Topology RealInnerProductSpace

namespace TauCeti.DirectMethodChecks

open Examples.HarmonicDiagonal

/-! ## Compact maps -/

/-- $`\|j e_n\| = 1/(n + 1)`. -/
theorem norm_j_single (n : ℕ) : ‖j ℝ (e ℝ n)‖ = 1 / (n + 1) := by
  simp [e, j_single, lp.norm_single, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]

/-- $`\|j e_n\| \to 0`. -/
theorem tendsto_norm_j_single : Tendsto (fun n ↦ ‖j ℝ (e ℝ n)‖) atTop (𝓝 0) := by
  simpa only [norm_j_single] using tendsto_one_div_add_atTop_nhds_zero_nat

/-- $`u_n = (n + 1) e_n` is unbounded: $`\|u_n\| = n + 1`. -/
theorem norm_smul_single (n : ℕ) : ‖((n : ℝ) + 1) • e ℝ n‖ = n + 1 := by
  rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- $`\|j ((n + 1) e_n)\| = 1`. -/
theorem norm_j_smul_single (n : ℕ) : ‖j ℝ (((n : ℝ) + 1) • e ℝ n)‖ = 1 := by
  rw [map_smul, norm_smul, norm_j_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

/-! ### Minimization -/

/-- $`\|u\|^2` attains its infimum $`0` on $`\mathcal{l}^2` at $`0`. -/
theorem isMinOn_norm_sq : IsMinOn (fun u : L2 ℝ ↦ ‖u‖ ^ 2) univ 0 :=
  isMinOn_iff.2 fun u _ ↦ by simp

/-- The coefficients $`1/\sqrt{n + 1}` decrease. -/
theorem antitone_sqrt_inv_succ : Antitone fun n : ℕ ↦ NNReal.sqrt (1 / (n + 1)) :=
  fun _ _ h ↦ NNReal.sqrt_le_sqrt.2 (antitone_one_div_add_one h)

/-- The diagonal map $`k = \operatorname{diag}(1/\sqrt{n + 1})`, with
$`\|k(u)\|^2 = \sum |u_n|^2/(n + 1)`. -/
noncomputable def k : L2 ℝ →L[ℝ] L2 ℝ := lp.diagonalCLM (lp.ofAntitone ℝ antitone_sqrt_inv_succ)

/-- {name}`k` is injective, since no coefficient vanishes. -/
theorem injective_k : Function.Injective k :=
  (lp.injective_diagonalCLM_ofAntitone_iff ℝ _).2 fun n ↦ by positivity

/-- The energy $`E(u) = \sum |u_n|^2/(n + 1)`. -/
noncomputable def energy (u : L2 ℝ) : ℝ := ‖k u‖ ^ 2

/-- $`E(e_n) = 1/(n + 1)`. -/
theorem energy_single (n : ℕ) : energy (e ℝ n) = 1 / (n + 1) := by
  simp [energy, k, lp.norm_single, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)]

/-- $`E > 0` away from $`0`. -/
theorem energy_pos {u : L2 ℝ} (hu : u ≠ 0) : 0 < energy u := by
  have : k u ≠ 0 := (map_ne_zero_iff k injective_k).2 hu
  unfold energy
  positivity

/-- $`E` has no minimizer on the unit sphere of $`\mathcal{l}^2`: it is positive there, while
$`E(e_n) = 1/(n + 1) \to 0`. -/
theorem not_exists_isMinOn_energy_sphere :
    ¬ ∃ u ∈ Metric.sphere (0 : L2 ℝ) 1, IsMinOn energy (Metric.sphere 0 1) u := by
  rintro ⟨u, hu, hmin⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (energy_pos hu0)
  have := isMinOn_iff.1 hmin (e ℝ n) (by simp)
  rw [energy_single] at this
  exact_mod_cast (this.trans_lt hn).false

/-- $`E(u) = -\langle e_0, u\rangle` is unbounded below on $`\mathcal{l}^2`. -/
theorem not_bddBelow_neg_inner : ¬ BddBelow (range fun u : L2 ℝ ↦ -⟪e ℝ 0, u⟫) := by
  rintro ⟨m, hm⟩
  have h := hm ⟨(|m| + 1) • e ℝ 0, rfl⟩
  simp only [inner_smul_right, real_inner_self_eq_norm_sq, norm_e] at h
  linarith [le_abs_self m, neg_abs_le m]

/-- The infimum of $`E(u) = -\langle e_0, u\rangle` over $`\mathcal{l}^2` is the junk value $`0`. -/
theorem sInf_neg_inner : sInf (range fun u : L2 ℝ ↦ -⟪e ℝ 0, u⟫) = 0 :=
  Real.sInf_of_not_bddBelow not_bddBelow_neg_inner

/-- $`E(u) = -\langle e_0, u\rangle` has no minimizer on $`\mathcal{l}^2`. -/
theorem not_exists_isMinOn_neg_inner :
    ¬ ∃ u : L2 ℝ, IsMinOn (fun u : L2 ℝ ↦ -⟪e ℝ 0, u⟫) univ u := by
  rintro ⟨u, hu⟩
  exact not_bddBelow_neg_inner ⟨_, by rintro _ ⟨v, rfl⟩; exact isMinOn_iff.1 hu v (mem_univ v)⟩

end TauCeti.DirectMethodChecks
