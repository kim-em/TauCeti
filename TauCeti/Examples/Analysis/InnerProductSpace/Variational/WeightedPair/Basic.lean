/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Examples.Analysis.Normed.Lp.Diagonal.HarmonicDiagonal
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the weighted compact form pair

The *weighted pair* is a basic infinite-dimensional compact form pair, illustrating constrained
minima, empty constraint spheres and the Euler–Lagrange equation. In weighted coordinates it is
$`V = \{u \mid \sum (n+1)^2 |u_n|^2 < \infty\}`, $`H = \mathcal{l}^2`, $`j` the inclusion and
$`a(u, v) = \sum (n+1)^2 \overline{u_n} v_n`. Transported along the isometry
$`u \mapsto ((n+1) u_n)` of $`V` onto $`\mathcal{l}^2`, it is the *diagonal-map pair* built here:
$`V = H = \mathcal{l}^2(\mathbb{N}, \mathbb{k})`, the inclusion is the diagonal map
$`(j u)_n = u_n / (n+1)` and the form is the inner product of $`V`, so the energy is
$`q(u) = \|u\|^2`. The weighted vector $`e_n` corresponds to $`(n+1) e_n` here: it has energy
$`(n+1)^2` and $`\|j\cdot\| = 1`.

* {forward}`TauCeti.Examples.WeightedPair.weightedPair`: the pair, with $`c = 1` and $`\omega = 0`;
  $`j` is compact (its coefficients tend to $`0`), injective and, being self-adjoint, of dense
  range.
* {forward}`TauCeti.Examples.WeightedPair.isMinOn_energy_unitConstraint_top`: on the sphere $`S_H`
  the minimum of the energy is $`1`, attained at $`e_0`.
* {forward}`TauCeti.Examples.WeightedPair.isMinOn_energy_unitConstraint_orthogonal`: on the sphere
  of $`W = \{e_0\}^\perp` the minimum is $`4`, attained at $`2 e_1` (the weighted $`e_1`).
* {forward}`TauCeti.Examples.WeightedPair.unitConstraint_span_eq_empty`: for $`x_n = 1/(n+1)`, the
  line $`W = \operatorname{span}\{x\}` of $`\mathcal{l}^2` meets the range of $`j` only in $`0`, so
  $`S_W = \emptyset` although $`W \ne 0`.
* {forward}`TauCeti.Examples.WeightedPair.not_isClosed_toWeakSpace_unitConstraint_top`: $`S_H` is
  not weakly closed.
* {forward}`TauCeti.Examples.WeightedPair.form_e_zero` and
  {forward}`TauCeti.Examples.WeightedPair.form_two_e_one`: the Euler–Lagrange equations
  $`a(e_0, v) = v_0 = 1 \cdot \langle j(e_0), j(v) \rangle` for every $`v` and
  $`a(2 e_1, v) = 2 v_1 = 4 \langle j(2 e_1), j(v) \rangle` for $`j v \bot e_0`.
-/

public section

noncomputable section

open RCLike Set
open scoped lp ENNReal NNReal InnerProductSpace

namespace TauCeti.Examples.WeightedPair

open HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ## The pair -/

variable (𝕜) in
/-- *The weighted pair*, in its diagonal form: $`V = H = \mathcal{l}^2(\mathbb{N}, \mathbb{k})`, the
inclusion $`j = \operatorname{diag}(1/(n + 1))` and the inner product of $`V` as form, with $`c = 1`
and $`\omega = 0`. -/
def weightedPair : CompactFormPair 𝕜 (L2 𝕜) (L2 𝕜) where
  inclusion := j 𝕜
  injective := injective_j
  denseRange := denseRange_j
  isCompactOperator := isCompactOperator_j
  form := innerSL 𝕜
  hermitian u v := by simp [innerSL_apply_apply, inner_conj_symm]
  exists_shifted_coercive := ⟨1, one_pos, 0, fun u ↦ by
    simp [innerSL_apply_apply]⟩

@[simp]
theorem weightedPair_inclusion : (weightedPair 𝕜).inclusion = j 𝕜 := (rfl)

@[simp]
theorem weightedPair_form_apply (u v : L2 𝕜) : (weightedPair 𝕜).form u v = ⟪u, v⟫_𝕜 := (rfl)

/-- The energy of the weighted pair is $`q(u) = \|u\|^2`. -/
@[simp]
theorem weightedPair_energy (u : L2 𝕜) : (weightedPair 𝕜).energy u = ‖u‖ ^ 2 := by
  simp [CompactFormPair.energy_def]

/-- The shifted coercivity bound of the weighted pair holds with $`c = 1` and $`\omega = 0`. -/
theorem norm_sq_le_energy (u : L2 𝕜) :
    1 * ‖u‖ ^ 2 ≤ (weightedPair 𝕜).energy u + 0 * ‖(weightedPair 𝕜).inclusion u‖ ^ 2 := by
  simp

/-! ### Constrained minima -/

/-- $`e_0` lies on the sphere $`S_H`: $`j e_0 = e_0`. -/
theorem e_zero_mem_unitConstraint_top : e 𝕜 0 ∈ (weightedPair 𝕜).unitConstraint ⊤ := by
  rw [CompactFormPair.mem_unitConstraint, weightedPair_inclusion, j_single]
  simp [lp.norm_single]

/-- *On $`S_H` the minimum of the energy is $`1`, attained at $`e_0`*:
$`q(u) = \|u\|^2 \ge \|j(u)\|^2 = 1`.
-/
theorem isMinOn_energy_unitConstraint_top :
    IsMinOn (weightedPair 𝕜).energy ((weightedPair 𝕜).unitConstraint ⊤) (e 𝕜 0) := by
  intro u hu
  have h1 := (CompactFormPair.mem_unitConstraint.1 hu).2
  rw [weightedPair_inclusion] at h1
  simp only [mem_ofPred_eq, weightedPair_energy, norm_e]
  nlinarith [norm_j_le u, norm_nonneg (j 𝕜 u)]

/-- The energy of $`e_0` is $`1`. -/
theorem energy_e_zero : (weightedPair 𝕜).energy (e 𝕜 0) = 1 := by simp

/-- $`j u \bot e_0` exactly when $`u_0 = 0`. -/
theorem j_mem_orthogonal_iff (u : L2 𝕜) :
    j 𝕜 u ∈ (𝕜 ∙ e 𝕜 0)ᗮ ↔ u 0 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, lp.inner_single_left, j_apply]
  simp

/-- If $`u_0 = 0`, then $`4 \|j(u)\|^2 \le \|u\|^2`: every remaining coefficient of {name}`j` is at
most $`1/2`. -/
theorem four_mul_norm_j_sq_le (u : L2 𝕜) (hu : u 0 = 0) : 4 * ‖j 𝕜 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  refine hasSum_le (fun n ↦ ?_) ((lp.hasSum_norm_sq (j 𝕜 u)).mul_left 4) (lp.hasSum_norm_sq u)
  rcases n with _ | n
  · simp [j_apply, hu]
  · rw [j_apply, norm_div, div_pow]
    have h2 : (2 : ℝ) ≤ ‖((n + 1 : ℕ) : 𝕜) + 1‖ := by
      rw [← Nat.cast_succ, RCLike.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ n.zero_le)
    have hpos : 0 < ‖((n + 1 : ℕ) : 𝕜) + 1‖ ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [sq_nonneg ‖u (n + 1)‖, mul_le_mul h2 h2 zero_le_two (by linarith)]

/-- $`2 e_1` lies on the sphere of $`W = \{e_0\}^\perp`: $`j (2 e_1) = e_1`. -/
theorem two_e_one_mem_unitConstraint_orthogonal :
    (2 : 𝕜) • e 𝕜 1 ∈ (weightedPair 𝕜).unitConstraint (𝕜 ∙ e 𝕜 0)ᗮ := by
  rw [CompactFormPair.mem_unitConstraint, weightedPair_inclusion, j_mem_orthogonal_iff]
  refine ⟨by simp, ?_⟩
  rw [← lp.single_smul, j_single]
  norm_num [lp.norm_single]

/-- *On the sphere of $`W = \{e_0\}^\perp` the minimum of the energy is $`4`, attained at $`2 e_1`*:
there $`q(u) = \|u\|^2 \ge 4 \|j(u)\|^2 = 4`. -/
theorem isMinOn_energy_unitConstraint_orthogonal :
    IsMinOn (weightedPair 𝕜).energy ((weightedPair 𝕜).unitConstraint (𝕜 ∙ e 𝕜 0)ᗮ)
      ((2 : 𝕜) • e 𝕜 1) := by
  intro u hu
  obtain ⟨hW, h1⟩ := CompactFormPair.mem_unitConstraint.1 hu
  rw [weightedPair_inclusion] at hW h1
  have h4 := four_mul_norm_j_sq_le u ((j_mem_orthogonal_iff u).1 hW)
  simp only [mem_ofPred_eq, weightedPair_energy, norm_smul, norm_e, h1] at h4 ⊢
  norm_num
  linarith

/-- The energy of $`2 e_1` is $`4`. -/
theorem energy_two_e_one : (weightedPair 𝕜).energy ((2 : 𝕜) • e 𝕜 1) = 4 := by
  norm_num [norm_smul, norm_e]

/-- The vector $`x = (1/(n + 1))_n` of $`\mathcal{l}^2`. -/
def x : L2 𝕜 :=
  ⟨fun n ↦ 1 / ((n : 𝕜) + 1), by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_one]
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h.congr fun n ↦ ?_
    rw [← Nat.cast_succ, RCLike.norm_natCast]
    push_cast
    rw [div_pow, one_pow]⟩

/-- The coordinates of {name}`x` are $`x_n = 1/(n + 1)`. -/
@[simp]
theorem x_apply (n : ℕ) : (x : L2 𝕜) n = 1 / ((n : 𝕜) + 1) := (rfl)

/-- *The sphere of the line $`W = \operatorname{span}\{x\}`, $`x_n = 1/(n + 1)`, is empty* although
$`W \ne 0`: $`j(u) = c x` forces $`u_n = c` for every $`n`, which lies in $`\mathcal{l}^2` only for
$`c = 0`. -/
theorem unitConstraint_span_eq_empty : (weightedPair 𝕜).unitConstraint (𝕜 ∙ x) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun u hu ↦ ?_
  obtain ⟨hW, h1⟩ := CompactFormPair.mem_unitConstraint.1 hu
  rw [weightedPair_inclusion] at hW h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hW
  have hcoord (n : ℕ) : u n = c := by
    have h := congrArg (fun v : L2 𝕜 ↦ v n) hc
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, j_apply, x_apply] at h
    have hn : ((n : 𝕜) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    field_simp at h
    exact h.symm
  have hs : Summable fun _ : ℕ ↦ ‖c‖ ^ 2 := by
    simpa only [hcoord] using (lp.hasSum_norm_sq u).summable
  have hc0 : c = 0 := by
    simpa using (summable_const_iff (‖c‖ ^ 2)).1 hs
  have hu0 : j 𝕜 u = 0 := by rw [← hc, hc0, zero_smul]
  rw [hu0, norm_zero] at h1
  exact zero_ne_one h1

/-- $`S_H` is not weakly closed, since $`\mathcal{l}^2` is infinite dimensional. -/
theorem not_isClosed_toWeakSpace_unitConstraint_top :
    ¬ IsClosed (toWeakSpace 𝕜 (L2 𝕜) '' (weightedPair 𝕜).unitConstraint ⊤) :=
  (weightedPair 𝕜).not_isClosed_toWeakSpace_unitConstraint_top fun h ↦
    (default : HilbertBasis ℕ 𝕜 (L2 𝕜)).infinite_iff_not_finiteDimensional.1 inferInstance h

/-! ### The Euler–Lagrange equations -/

/-- *The equation at $`e_0` with $`W = H`*: $`a(e_0, v) = v_0 = q(e_0) \langle j(e_0), j(v) \rangle`
for every {lean}`v`.
-/
theorem form_e_zero (v : L2 𝕜) :
    (weightedPair 𝕜).form (e 𝕜 0) v = v 0 ∧
      (weightedPair 𝕜).form (e 𝕜 0) v =
        ((weightedPair 𝕜).energy (e 𝕜 0) : 𝕜) *
          ⟪(weightedPair 𝕜).inclusion (e 𝕜 0), (weightedPair 𝕜).inclusion v⟫_𝕜 :=
  ⟨by simp [lp.inner_single_left],
    (weightedPair 𝕜).form_apply_eq_mul_inner_of_isMinOn e_zero_mem_unitConstraint_top
      isMinOn_energy_unitConstraint_top Submodule.mem_top⟩

/-- *The equation at $`2 e_1` with $`W = \{e_0\}^\perp`*:
$`a(2 e_1, v) = 2 v_1 = q(2 e_1) \langle j(2 e_1), j(v) \rangle` for every {lean}`v` with
$`v_0 = 0`, where $`q(2 e_1) = 4`. -/
theorem form_two_e_one {v : L2 𝕜} (hv : v 0 = 0) :
    (weightedPair 𝕜).form ((2 : 𝕜) • e 𝕜 1) v = 2 * v 1 ∧
      (weightedPair 𝕜).form ((2 : 𝕜) • e 𝕜 1) v =
        ((weightedPair 𝕜).energy ((2 : 𝕜) • e 𝕜 1) : 𝕜) *
          ⟪(weightedPair 𝕜).inclusion ((2 : 𝕜) • e 𝕜 1), (weightedPair 𝕜).inclusion v⟫_𝕜 :=
  ⟨by simp [lp.inner_single_left, map_ofNat],
    (weightedPair 𝕜).form_apply_eq_mul_inner_of_isMinOn two_e_one_mem_unitConstraint_orthogonal
      isMinOn_energy_unitConstraint_orthogonal
      (by rw [weightedPair_inclusion, j_mem_orthogonal_iff]; exact hv)⟩

end TauCeti.Examples.WeightedPair
