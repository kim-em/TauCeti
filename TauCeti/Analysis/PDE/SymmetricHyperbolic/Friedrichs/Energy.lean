/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Scheme
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import scripts.DocRoles

set_option doc.verso true

/-!
# The one-step energy inequality for Friedrichs' scheme

For symmetric lattice coefficient fields $`a(i)` (standing for $`A^i(t, x_j)`) and mesh ratio
$`\mu = k/h`, the Friedrichs operator is a sum of the shifted states $`v(j \pm e_i)` with the matrix
weights $`(2n)^{-1} \mp (\mu/2) a_i(j)`, which sum to $`1`. Under the *CFL condition*
$`n \mu |\langle a_i(j) \xi, \xi \rangle| \le |\xi|^2` they are positive semidefinite
({name}`Matrix.IsSymm.posSemidef_smul_one_add`, {name}`Matrix.IsSymm.posSemidef_smul_one_sub`), and
the positive-weights inequality {name}`TauCeti.star_sum_mulVec_dotProduct_self_le` gives the
pointwise bound
{forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.friedrichsOp_apply_dotProduct_self_le)}`friedrichsOp_apply_dotProduct_self_le`.
Summing over the lattice and shifting:

* {forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNormSq_friedrichsOp_le)}`gridNormSq_friedrichsOp_le`:
  if $`\langle (a_i(j + e_i) - a_i(j - e_i)) \xi, \xi \rangle \le \ell |\xi|^2`, then
  $`\|P v\|_h^2 \le (1 + n (k/2h) \ell) \|v\|_h^2`; with $`\ell = 2hL` this is
  $`\|P v\|_h \le (1 + k nL/2) \|v\|_h`
  ({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNorm_friedrichsOp_le)}`gridNorm_friedrichsOp_le`);
* {forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNorm_friedrichsStep_le)}`gridNorm_friedrichsStep_le`,
  the *one-step inequality*: with the lattice Lipschitz bound $`\ell = 2hL` and
  $`|b(j) \xi| \le M |\xi|`, $`\|Q v\|_h \le (1 + k (nL/2 + M)) \|v\|_h + k \|g\|_h`;
* {forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNorm_friedrichsStep_le_of_lipschitz)}`gridNorm_friedrichsStep_le_of_lipschitz`:
  the same for coefficients sampled at grid points,
  $`a(i, j) = A^i(\operatorname{gridPoint}(h, j))`, from
  $`|\langle (A^i(x) - A^i(y)) \xi, \xi \rangle| \le L \|x - y\| |\xi|^2`;
* {forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.apply_friedrichsIter_le)}`apply_friedrichsIter_le`:
  by Mathlib's {name}`discrete_gronwall`, a one-step inequality
  $`\Phi(Q v) \le (1 + k c) \Phi(v) + k \Phi(g)` for a nonnegative functional $`\Phi` at every step
  gives $`\Phi(u^m) \le e^{c m k} (\Phi(u^0) + k \Sigma_{l < m} \Phi(g l))` for the iterates, and
  $`\Phi(u^m) \le e^{c T} (U + T G)` on a time interval
  ({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.apply_friedrichsIter_le_of_le)}`apply_friedrichsIter_le_of_le`);
* {forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNorm_friedrichsIter_le)}`gridNorm_friedrichsIter_le`,
  *stability*: if these hypotheses hold at every step,
  $`\|u^m\|_h \le e^{(nL/2 + M) m k} (\|u^0\|_h + k \Sigma_{l < m} \|g l\|_h)` for the iterates; on
  a time interval $`m k \le T` with $`\|g l\|_h \le G` this is
  $`\|u^m\|_h \le e^{(nL/2 + M) T} (\|u^0\|_h + T G)`
  ({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNorm_friedrichsIter_le_of_le)}`gridNorm_friedrichsIter_le_of_le`),
  and for grid restrictions of data vanishing outside a fixed box and $`0 < h \le 1` the bound is
  independent of the mesh
  ({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNorm_friedrichsIter_le_of_comp_gridPoint)}`gridNorm_friedrichsIter_le_of_comp_gridPoint`).

See Lax, _Hyperbolic Partial Differential Equations_ (2006), Theorem 8.1, p. 85, and (8.11),
p. 85; John, _Partial Differential Equations_ (1982), Ch. 5 §3 (b); compare Friedrichs,
_Symmetric hyperbolic linear differential equations_ (1954), §19, (19.18)–(19.20),
pp. 381–382.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- The Friedrichs weights $`(2n)^{-1} - c_i` and $`(2n)^{-1} + c'_i` sum to
$`1 + \Sigma_i (c'_i - c_i)`. -/
private theorem sum_inv_two_mul_smul_one_sub_add (hn : n ≠ 0)
    (c c' : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    ∑ i, ((2 * n : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) - c i + ((2 * n : ℝ)⁻¹ • 1 + c' i)) =
      1 + ∑ i, (c' i - c i) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hterm (i : Fin n) : (2 * n : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) - c i +
      ((2 * n : ℝ)⁻¹ • 1 + c' i) = (n : ℝ)⁻¹ • 1 + (c' i - c i) := by
    module
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR, one_smul]

/-- The CFL condition $`n \mu |\langle A \xi, \xi \rangle| \le |\xi|^2` bounds the quadratic form of
$`(\mu/2) A` by $`(2n)^{-1} |\xi|^2`. -/
private theorem abs_dotProduct_smul_mulVec_le_of_cfl {A : Matrix (Fin N) (Fin N) ℝ} {μ : ℝ}
    (hn : n ≠ 0) (hμ : 0 ≤ μ) (hcfl : ∀ ξ : Fin N → ℝ, n * μ * |ξ ⬝ᵥ (A *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (ξ : Fin N → ℝ) : |ξ ⬝ᵥ (((μ / 2) • A) *ᵥ ξ)| ≤ (2 * n : ℝ)⁻¹ * (ξ ⬝ᵥ ξ) := by
  have hnpos : (0 : ℝ) < 2 * n := by positivity
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity),
    le_inv_mul_iff₀ hnpos]
  calc 2 * n * (μ / 2 * |ξ ⬝ᵥ (A *ᵥ ξ)|) = n * μ * |ξ ⬝ᵥ (A *ᵥ ξ)| := by ring
    _ ≤ ξ ⬝ᵥ ξ := hcfl ξ

/-- The Friedrichs operator at a lattice point as a sum of shifted values with the matrix
weights $`(2n)^{-1} \mp (k/2h) a_i(j)`. -/
theorem friedrichsOp_apply_eq_sum_weights (h k : ℝ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) (j : Fin n → ℤ) :
    friedrichsOp h k a v j = ∑ i,
      ((((2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j) *ᵥ v (j + Pi.single i 1)) +
        (((2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j) *ᵥ v (j - Pi.single i 1))) := by
  rw [friedrichsOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_sub]
  module

/-- *The pointwise positive-weights bound* for the Friedrichs operator: under the CFL condition with
symmetric coefficients,
$`|P v (j)|^2 \le \Sigma_i (\langle W_i^+(j) v(j + e_i), v(j + e_i) \rangle + \langle W_i^-(j) v(j - e_i), v(j - e_i) \rangle)`
with $`W_i^{\pm} = (2n)^{-1} \mp (k/2h) a_i`. -/
theorem friedrichsOp_apply_dotProduct_self_le {h k : ℝ} (hn : n ≠ 0) (hμ : 0 ≤ k / h)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (v : State n N) (j : Fin n → ℤ) :
    friedrichsOp h k a v j ⬝ᵥ friedrichsOp h k a v j ≤ ∑ i,
      (v (j + Pi.single i 1) ⬝ᵥ
          (((2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j) *ᵥ v (j + Pi.single i 1)) +
        v (j - Pi.single i 1) ⬝ᵥ
          (((2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j) *ᵥ v (j - Pi.single i 1))) := by
  have hk2 : k / (2 * h) = k / h / 2 := by ring
  -- index the weights and shifted states by `Fin n ⊕ Fin n`: `inl` for `j + eᵢ`, `inr` for `j − eᵢ`
  let W : Fin n ⊕ Fin n → Matrix (Fin N) (Fin N) ℝ :=
    Sum.elim (fun i ↦ (2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j)
      (fun i ↦ (2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j)
  let w : Fin n ⊕ Fin n → Fin N → ℝ :=
    Sum.elim (fun i ↦ v (j + Pi.single i 1)) (fun i ↦ v (j - Pi.single i 1))
  have hW : ∀ p ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), (W p).PosSemidef := by
    rintro (i | i) - <;> have hb := abs_dotProduct_smul_mulVec_le_of_cfl hn hμ (hcfl i j)
    · simpa only [W, Sum.elim_inl, hk2] using ((hsymm i j).smul (k / h / 2)).posSemidef_smul_one_sub
        fun ξ ↦ (le_abs_self _).trans (hb ξ)
    · simpa only [W, Sum.elim_inr, hk2] using ((hsymm i j).smul (k / h / 2)).posSemidef_smul_one_add
        fun ξ ↦ (neg_le_abs _).trans (hb ξ)
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), W p = 1 := by
    simp only [W, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib,
      sum_inv_two_mul_smul_one_sub_add hn, sub_self, Finset.sum_const_zero, add_zero]
  rw [friedrichsOp_apply_eq_sum_weights]
  simpa only [W, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, star_trivial,
    ← Finset.sum_add_distrib] using
    TauCeti.star_sum_mulVec_dotProduct_self_le Finset.univ W hW hsum w

/-- Summing the pointwise positive-weights bound over the lattice: $`\|P v\|_h^2` is at most the sum
over $`i` of the pairings of the shifted states $`v(\cdot \pm e_i)` with the weights
$`(2n)^{-1} \mp (k/2h) a_i` applied to them. -/
private theorem gridNormSq_friedrichsOp_le_sum_gridPairing {h k : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hn : n ≠ 0) {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ) (v : State n N) :
    gridNormSq h (friedrichsOp h k a v) ≤ ∑ i,
      (gridPairing h (shift (Pi.single i 1) v)
          (fieldMulVec (fun j ↦ (2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j)
            (shift (Pi.single i 1) v)) +
        gridPairing h (shift (-Pi.single i 1) v)
          (fieldMulVec (fun j ↦ (2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j)
            (shift (-Pi.single i 1) v))) := by
  classical
  set e : Fin n → Fin n → ℤ := fun i ↦ Pi.single i 1
  -- a common finite set carrying `P v` and every shifted state
  set S : Finset (Fin n → ℤ) := (friedrichsOp h k a v).support ∪
    Finset.univ.biUnion fun i ↦ (shift (e i) v).support ∪ (shift (-e i) v).support
  have hSp (i : Fin n) : (shift (e i) v).support ⊆ S := fun j hj ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ hj⟩)
  have hSm (i : Fin n) : (shift (-e i) v).support ⊆ S := fun j hj ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_right _ hj⟩)
  calc gridNormSq h (friedrichsOp h k a v)
      = h ^ n * ∑ j ∈ S, friedrichsOp h k a v j ⬝ᵥ friedrichsOp h k a v j :=
        gridNormSq_eq_sum_of_subset h _ Finset.subset_union_left
    _ ≤ h ^ n * ∑ j ∈ S, ∑ i,
          (shift (e i) v j ⬝ᵥ (((2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j) *ᵥ shift (e i) v j) +
            shift (-e i) v j ⬝ᵥ
              (((2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j) *ᵥ shift (-e i) v j)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (pow_nonneg hh.le n)
        simpa only [shift_apply, ← sub_eq_add_neg] using
          friedrichsOp_apply_dotProduct_self_le hn (div_nonneg hk hh.le) hsymm hcfl v j
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [gridPairing_eq_sum_of_subset h _ _ (hSp i),
          gridPairing_eq_sum_of_subset h _ _ (hSm i), ← mul_add, ← Finset.sum_add_distrib]
        simp only [fieldMulVec_apply, e]

/-- The Friedrichs weights translated to the shifted states sum to
$`1 + \kappa \Sigma_i (a_i(y + e_i) - a_i(y - e_i))` at each lattice point {lean}`y`. -/
private theorem sum_translate_friedrichs_weights (hn : n ≠ 0) (κ : ℝ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (y : Fin n → ℤ) :
    ∑ i, (translate (-Pi.single i 1) (fun j ↦ (2 * n : ℝ)⁻¹ • 1 - κ • a i j) y +
        translate (Pi.single i 1) (fun j ↦ (2 * n : ℝ)⁻¹ • 1 + κ • a i j) y) =
      1 + κ • ∑ i, (a i (y + Pi.single i 1) - a i (y - Pi.single i 1)) := by
  simp only [translate_apply, ← sub_eq_add_neg]
  rw [sum_inv_two_mul_smul_one_sub_add hn, Finset.smul_sum]
  simp only [smul_sub]

/-- *The squared-norm bound for the Friedrichs operator.* Under the CFL condition with symmetric
coefficients, if $`\langle (a_i(j + e_i) - a_i(j - e_i)) \xi, \xi \rangle \le \ell |\xi|^2` for all
$`i`, $`j`, $`\xi`, then $`\|P v\|_h^2 \le (1 + n (k/2h) \ell) \|v\|_h^2`. -/
theorem gridNormSq_friedrichsOp_le {h k ℓ : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hℓ : ∀ (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a i (j + Pi.single i 1) - a i (j - Pi.single i 1)) *ᵥ ξ) ≤ ℓ * (ξ ⬝ᵥ ξ))
    (v : State n N) :
    gridNormSq h (friedrichsOp h k a v) ≤ (1 + n * (k / (2 * h)) * ℓ) * gridNormSq h v := by
  have hκ0 : 0 ≤ k / (2 * h) := div_nonneg hk (by positivity)
  calc gridNormSq h (friedrichsOp h k a v)
      ≤ _ := gridNormSq_friedrichsOp_le_sum_gridPairing hh hk hn hsymm hcfl v
    -- move the shifts onto the weights
    _ = h ^ n * ∑ y ∈ v.support, v y ⬝ᵥ ((1 + (k / (2 * h)) •
          ∑ i, (a i (y + Pi.single i 1) - a i (y - Pi.single i 1))) *ᵥ v y) := by
        simp only [gridPairing_shift_fieldMulVec_shift, neg_neg,
          gridPairing_eq_sum_of_subset h v _ subset_rfl, fieldMulVec_apply, ← mul_add,
          ← Finset.mul_sum, ← Finset.sum_add_distrib, ← sum_translate_friedrichs_weights hn]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [sum_mulVec, add_mulVec, dotProduct_sum, dotProduct_add]
    -- apply the lattice bound `hℓ` pointwise
    _ ≤ h ^ n * ∑ y ∈ v.support, (1 + n * (k / (2 * h)) * ℓ) * (v y ⬝ᵥ v y) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (pow_nonneg hh.le n)
        simp only [add_mulVec, one_mulVec, smul_mulVec, sum_mulVec, dotProduct_add,
          dotProduct_smul, dotProduct_sum, smul_eq_mul]
        have hb : ∑ i, v y ⬝ᵥ ((a i (y + Pi.single i 1) - a i (y - Pi.single i 1)) *ᵥ v y) ≤
            n * (ℓ * (v y ⬝ᵥ v y)) := by
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
            Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hℓ i y (v y)
        nlinarith [mul_le_mul_of_nonneg_left hb hκ0]
    _ = (1 + n * (k / (2 * h)) * ℓ) * gridNormSq h v := by
        rw [gridNormSq_eq_sum_of_subset h v subset_rfl, ← Finset.mul_sum]
        ring

/-- *The norm bound for the Friedrichs operator.* Under the CFL condition with symmetric
coefficients and the lattice Lipschitz bound
$`\langle (a_i(j + e_i) - a_i(j - e_i)) \xi, \xi \rangle \le 2hL |\xi|^2` with $`0 \le L`,
$`\|P v\|_h \le (1 + k nL/2) \|v\|_h`. -/
theorem gridNorm_friedrichsOp_le {h k L : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a i (j + Pi.single i 1) - a i (j - Pi.single i 1)) *ᵥ ξ) ≤ 2 * h * L * (ξ ⬝ᵥ ξ))
    (v : State n N) :
    gridNorm h (friedrichsOp h k a v) ≤ (1 + k * (n * L / 2)) * gridNorm h v := by
  have hsq := gridNormSq_friedrichsOp_le hh hk hn hsymm hcfl hL v
  have hc : n * (k / (2 * h)) * (2 * h * L) = n * k * L := by field_simp
  rw [hc] at hsq
  refine gridNorm_le_of_gridNormSq_le (mul_nonneg (by positivity) (gridNorm_nonneg h v)) ?_
  rw [mul_pow, sq_gridNorm hh.le]
  nlinarith [gridNormSq_nonneg hh.le v, sq_nonneg (n * k * L / 2)]

/-- *The one-step energy inequality for Friedrichs' scheme.* Assume $`0 < h`, $`0 \le k`,
$`n \ne 0`, symmetric coefficients $`a_i(j)`, the CFL condition
$`n (k/h) |\langle a_i(j) \xi, \xi \rangle| \le |\xi|^2`, the lattice Lipschitz bound
$`\langle (a_i(j + e_i) - a_i(j - e_i)) \xi, \xi \rangle \le 2hL |\xi|^2` with $`0 \le L`, and
$`|b(j) \xi| \le M |\xi|` with $`0 \le M`. Then one step $`Q v = P v + k (g - b v)` satisfies
$`\|Q v\|_h \le (1 + k (nL/2 + M)) \|v\|_h + k \|g\|_h`. -/
theorem gridNorm_friedrichsStep_le {h k L M : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a i (j + Pi.single i 1) - a i (j - Pi.single i 1)) *ᵥ ξ) ≤ 2 * h * L * (ξ ⬝ᵥ ξ))
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ j (ξ : Fin N → ℝ), (b j *ᵥ ξ) ⬝ᵥ (b j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ)) (g v : State n N) :
    gridNorm h (friedrichsStep h k a b g v) ≤
      (1 + k * (n * L / 2 + M)) * gridNorm h v + k * gridNorm h g := by
  have hP := gridNorm_friedrichsOp_le hh hk hn hsymm hcfl hL0 hL v
  have hB := gridNorm_fieldMulVec_le hh.le hM hb v
  rw [friedrichsStep_def]
  calc gridNorm h (friedrichsOp h k a v + k • (g - fieldMulVec b v))
      ≤ gridNorm h (friedrichsOp h k a v) + k * (gridNorm h g + gridNorm h (fieldMulVec b v)) := by
        refine (gridNorm_add_le hh.le _ _).trans ?_
        rw [gridNorm_smul, abs_of_nonneg hk]
        gcongr
        exact gridNorm_sub_le hh.le g _
    _ ≤ (1 + k * (n * L / 2)) * gridNorm h v + k * (gridNorm h g + M * gridNorm h v) := by
        gcongr
    _ = (1 + k * (n * L / 2 + M)) * gridNorm h v + k * gridNorm h g := by ring

/-- *The one-step energy inequality for sampled coefficients.* For coefficient matrices $`A^i` on
$`\mathbb{R}^n` sampled at grid points, $`a(i, j) = A^i(\operatorname{gridPoint}(h, j))`, the
Lipschitz bound $`|\langle (A^i(x) - A^i(y)) \xi, \xi \rangle| \le L \|x - y\| |\xi|^2` gives the
hypothesis of {name}`gridNorm_friedrichsStep_le`, so
$`\|Q v\|_h \le (1 + k (nL/2 + M)) \|v\|_h + k \|g\|_h`. -/
theorem gridNorm_friedrichsStep_le_of_lipschitz {h k L M : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hn : n ≠ 0) {A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ i x, (A i x).IsSymm)
    (hcfl : ∀ i x (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (A i x *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ i x y (ξ : Fin N → ℝ),
      |ξ ⬝ᵥ ((A i x - A i y) *ᵥ ξ)| ≤ L * ‖x - y‖ * (ξ ⬝ᵥ ξ))
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ j (ξ : Fin N → ℝ), (b j *ᵥ ξ) ⬝ᵥ (b j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ)) (g v : State n N) :
    gridNorm h (friedrichsStep h k (fun i j ↦ A i (gridPoint h j)) b g v) ≤
      (1 + k * (n * L / 2 + M)) * gridNorm h v + k * gridNorm h g := by
  refine gridNorm_friedrichsStep_le hh hk hn (fun i j ↦ hsymm i _) (fun i j ↦ hcfl i _) hL0
    (fun i j ξ ↦ ?_) hM hb g v
  have := (le_abs_self _).trans (hL i (gridPoint h (j + Pi.single i 1))
    (gridPoint h (j - Pi.single i 1)) ξ)
  rw [norm_gridPoint_add_single_sub_gridPoint_sub_single hh.le] at this
  exact this.trans_eq (by ring)

/-- *Discrete Gronwall for Friedrichs' scheme.* If a nonnegative functional {lean}`Φ` on states
satisfies the one-step inequality $`\Phi(Q_l v) \le (1 + k c) \Phi(v) + k \Phi(g l)` with $`c \ge 0`
for the step $`Q_l v = P_l v + k (g l - b l v)` of every time level $`l`, then the iterates satisfy
$`\Phi(u^m) \le e^{c m k} (\Phi(u^0) + k \Sigma_{l < m} \Phi(g l))`, by Mathlib's
{name}`discrete_gronwall`. -/
theorem apply_friedrichsIter_le {h k c : ℝ} {Φ : State n N → ℝ} (hΦ : ∀ v, 0 ≤ Φ v)
    (hk : 0 ≤ k) (hc : 0 ≤ c) {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → State n N}
    (hstep : ∀ l v, Φ (friedrichsStep h k (a l) (b l) (g l) v) ≤ (1 + k * c) * Φ v + k * Φ (g l))
    (u₀ : State n N) (m : ℕ) :
    Φ (friedrichsIter h k a b g u₀ m) ≤
      Real.exp (c * (m * k)) * (Φ u₀ + k * ∑ l ∈ Finset.range m, Φ (g l)) := by
  have key := discrete_gronwall (u := fun m ↦ Φ (friedrichsIter h k a b g u₀ m))
    (c := fun _ ↦ k * c) (b := fun l ↦ k * Φ (g l)) (n₀ := 0) (hΦ _)
    (fun l _ ↦ by simpa only [friedrichsIter_succ] using hstep l _)
    (fun _ _ ↦ mul_nonneg hk hc) (fun l _ ↦ mul_nonneg hk (hΦ _)) (Nat.zero_le m)
  simp only [friedrichsIter_zero, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.range_eq_Ico, Finset.card_range] at key
  refine key.trans_eq ?_
  rw [mul_comm]
  congr 2
  ring

/-- *Discrete Gronwall for Friedrichs' scheme on a time interval.* Under the hypotheses of
{name}`apply_friedrichsIter_le`, if $`\Phi(u^0) \le U`, $`\Phi(g l) \le G` for $`l < m` with
$`G \ge 0`, and $`m k \le T`, then $`\Phi(u^m) \le e^{c T} (U + T G)`. -/
theorem apply_friedrichsIter_le_of_le {h k c U G T : ℝ} {Φ : State n N → ℝ}
    (hΦ : ∀ v, 0 ≤ Φ v) (hk : 0 ≤ k) (hc : 0 ≤ c)
    {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → State n N}
    (hstep : ∀ l v, Φ (friedrichsStep h k (a l) (b l) (g l) v) ≤ (1 + k * c) * Φ v + k * Φ (g l))
    {u₀ : State n N} {m : ℕ} (hu₀ : Φ u₀ ≤ U) (hG : 0 ≤ G) (hg : ∀ l < m, Φ (g l) ≤ G)
    (hT : m * k ≤ T) :
    Φ (friedrichsIter h k a b g u₀ m) ≤ Real.exp (c * T) * (U + T * G) := by
  have hsum : k * ∑ l ∈ Finset.range m, Φ (g l) ≤ T * G :=
    calc k * ∑ l ∈ Finset.range m, Φ (g l) ≤ k * (m * G) := by
          gcongr
          simpa using Finset.sum_le_card_nsmul _ _ _ fun l hl ↦ hg l (Finset.mem_range.1 hl)
      _ = (m * k) * G := by ring
      _ ≤ T * G := by gcongr
  refine (apply_friedrichsIter_le hΦ hk hc hstep u₀ m).trans
    (mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT hc)) (by linarith)
      (add_nonneg (hΦ u₀) (mul_nonneg hk (Finset.sum_nonneg fun l _ ↦ hΦ (g l))))
      (Real.exp_pos _).le)

/-- *Stability of Friedrichs' scheme.* If at every step {lean}`m` the coefficients {lean}`a m` are
symmetric and satisfy the CFL condition and the lattice Lipschitz bound with constant $`L \ge 0`,
and $`|b m (j) \xi| \le M |\xi|` with $`M \ge 0`, then the iterates satisfy
$`\|u^m\|_h \le e^{(nL/2 + M) m k} (\|u^0\|_h + k \Sigma_{l < m} \|g l\|_h)`. -/
theorem gridNorm_friedrichsIter_le {h k L M : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ m j (ξ : Fin N → ℝ), (b m j *ᵥ ξ) ⬝ᵥ (b m j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ))
    (g : ℕ → State n N) (u₀ : State n N) (m : ℕ) :
    gridNorm h (friedrichsIter h k a b g u₀ m) ≤
      Real.exp ((n * L / 2 + M) * (m * k)) *
        (gridNorm h u₀ + k * ∑ l ∈ Finset.range m, gridNorm h (g l)) :=
  apply_friedrichsIter_le (gridNorm_nonneg h) hk (by positivity)
    (fun l ↦ gridNorm_friedrichsStep_le hh hk hn (hsymm l) (hcfl l) hL0 (hL l) hM (hb l) (g l)) u₀ m

/-- *Stability on a time interval.* Under the hypotheses of {name}`gridNorm_friedrichsIter_le`, if
$`\|u^0\|_h \le U`, $`\|g l\|_h \le G` for $`l < m` with $`G \ge 0`, and $`m k \le T`, then
$`\|u^m\|_h \le e^{(nL/2 + M) T} (U + T G)`. -/
theorem gridNorm_friedrichsIter_le_of_le {h k L M U G T : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hn : n ≠ 0) {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ m j (ξ : Fin N → ℝ), (b m j *ᵥ ξ) ⬝ᵥ (b m j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ))
    {g : ℕ → State n N} {u₀ : State n N} {m : ℕ} (hu₀ : gridNorm h u₀ ≤ U) (hG : 0 ≤ G)
    (hg : ∀ l < m, gridNorm h (g l) ≤ G) (hT : m * k ≤ T) :
    gridNorm h (friedrichsIter h k a b g u₀ m) ≤ Real.exp ((n * L / 2 + M) * T) * (U + T * G) :=
  apply_friedrichsIter_le_of_le (gridNorm_nonneg h) hk (by positivity)
    (fun l ↦ gridNorm_friedrichsStep_le hh hk hn (hsymm l) (hcfl l) hL0 (hL l) hM (hb l) (g l))
    hu₀ hG hg hT

/-- *Stability, uniformly in the mesh.* Let $`0 < h \le 1`, let the initial value $`u^0` and the
sources $`g(l)` be the grid restrictions of {lean}`f₀` and of $`F(l)`, all vanishing outside the box
$`\|x\|_{\infty} \le R` with $`|f_0|^2 \le M_0` and $`|F(l)|^2 \le M_F`, and assume the hypotheses
of {name}`gridNorm_friedrichsIter_le`. Then for $`m k \le T`,
$`\|u^m\|_h \le e^{(nL/2 + M) T} (\sqrt{(2R + 2)^n M_0} + T \sqrt{(2R + 2)^n M_F})`, a bound
independent of {lean}`h`. -/
theorem gridNorm_friedrichsIter_le_of_comp_gridPoint {h k L M R M₀ M_F T : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ m j (ξ : Fin N → ℝ), (b m j *ᵥ ξ) ⬝ᵥ (b m j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ)) (hR : 0 ≤ R)
    {f₀ : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf₀ : ∀ x, f₀ x ≠ 0 → ∀ i, |x i| ≤ R)
    (hM₀ : ∀ x, f₀ x ⬝ᵥ f₀ x ≤ M₀) {F : ℕ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hF : ∀ l x, F l x ≠ 0 → ∀ i, |x i| ≤ R) (hM_F : ∀ l x, F l x ⬝ᵥ F l x ≤ M_F) {m : ℕ}
    (hT : m * k ≤ T) :
    gridNorm h (friedrichsIter h k a b
        (fun l ↦ Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh (hF l)))
        (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf₀)) m) ≤
      Real.exp ((n * L / 2 + M) * T) *
        (√((2 * R + 2) ^ n * M₀) + T * √((2 * R + 2) ^ n * M_F)) :=
  gridNorm_friedrichsIter_le_of_le hh hk hn hsymm hcfl hL0 hL hM hb
    (gridNorm_ofSupportFinite_comp_gridPoint_le_sqrt hh hh1 hR hf₀ hM₀) (Real.sqrt_nonneg _)
    (fun l _ ↦ gridNorm_ofSupportFinite_comp_gridPoint_le_sqrt hh hh1 hR (hF l) (hM_F l)) hT

end TauCeti.SymmetricHyperbolic.LatticeGrid
