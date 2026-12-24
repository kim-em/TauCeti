/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Sobolev.Semiclassical.Basic
public import TauCeti.Analysis.Sobolev.Semiclassical.Mixed
import TauCeti.Analysis.Calculus.CoordinateDeriv.LpNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Raising semiclassical estimates by commutators

On $`\mathbb{R}^n` the semiclassical Sobolev norms
$`\|u\|_{k,h} = h^{-n/2} \sum_{i \le k} h^i \|D^i u\|_2` ({name}`TauCeti.semiclassicalSobolevNorm`)
form a scale whose steps are the semiclassical partial derivatives $`h \partial_j`:

* $`h \partial_j` lowers the order by one with norm at most one,
  $`\|h \partial_j u\|_{k,h} \le \|u\|_{k+1,h}`
  ({forward}`TauCeti.semiclassicalSobolevNorm_const_smul_coordinateDeriv_le`);
* conversely the order $`k + 1` is controlled by the order $`0` and the order $`k` of the
  $`h \partial_j u`, $`\|u\|_{k+1,h} \le \|u\|_{0,h} + \sum_j \|h \partial_j u\|_{k,h}`
  ({forward}`TauCeti.semiclassicalSobolevNorm_succ_le_add_sum`).

This file uses the two steps to lift an a priori estimate for an operator $`L` from the lowest
level of the scale to every level, the commutator induction of elliptic regularity. Suppose that
on smooth fields $`u` with all derivatives in $`L^2`

* at level zero, $`\|u\|_{1,h} \le C_0 (\|L u\|_{0,h} + \|u\|_{0,h})`, and
* the commutators of $`L` with the $`h \partial_j` lose one order:
  $`\|L (h \partial_j u) - h \partial_j (L u)\|_{k,h} \le B_k \|u\|_{k+1,h}`.

Then $`\|u\|_{k+1,h} \le C_k (\|L u\|_{k,h} + \|u\|_{0,h})` for every $`k`, with constants obeying
$`C_{k+1} \ge 1 + n C_k (1 + B_k C_k + C_0)`
({forward}`TauCeti.semiclassicalSobolevNorm_succ_le_mul_add_of_commutator_le`). The step applies the
estimate at level $`k` to the fields $`h \partial_j u` and moves $`h \partial_j` through $`L` at the
price of the commutator. The lower-order term $`\|u\|_{0,h}` is what an elliptic estimate gives on
its own; when $`L` is injective with $`\|u\|_{1,h} \le C_0 \|L u\|_{0,h}` it is absorbed, and
$`\|u\|_{k+1,h} \le C_k (1 + C_0) \|L u\|_{k,h}`
({forward}`TauCeti.semiclassicalSobolevNorm_succ_le_mul_of_commutator_le`).

The induction uses nothing about the norms but the two steps, nonnegativity, monotonicity in the
order and the triangle inequality, so it is proved once on an abstract scale with finitely many
_graph derivatives_ that lower the order by one and together control the next order
({forward}`TauCeti.apply_succ_le_mul_add_of_commutator_le`,
{forward}`TauCeti.apply_succ_le_mul_of_commutator_le`), and applied to two scales.

* The isotropic semiclassical norms above, with the graph derivatives $`h \partial_j`.
* The *mixed norms of a tube* $`\|u\|_{k,h,V}` along a normal subspace $`V`
  ({name}`Submodule.mixedSemiclassicalSobolevNorm`), in which normal derivatives carry a factor $`h`
  and horizontal ones none. For orthonormal bases $`(b_i)` of $`V` and $`(c_l)` of $`V^\perp`, the
  graph derivatives are the scaled normal derivatives $`h \partial_{b_i}` and the unscaled
  horizontal derivatives $`\partial_{c_l}`; they lower the order by one
  ({name}`Submodule.mul_mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem`,
  {name}`Submodule.mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem_orthogonal`) and control the
  next order ({name}`Submodule.mixedSemiclassicalSobolevNorm_succ_le_add_sum`). An a priori estimate
  at level zero in the tube norms, with commutators of $`L` with these graph derivatives losing one
  order, then gives every higher mixed norm
  ({forward}`Submodule.mixedSemiclassicalSobolevNorm_succ_le_mul_add_of_commutator_le`,
  {forward}`Submodule.mixedSemiclassicalSobolevNorm_succ_le_mul_of_commutator_le`), with
  $`C_{k+1} \ge 1 + \dim E \cdot C_k (1 + B_k C_k + C_0)`. Once a level-zero estimate and these
  commutator bounds are known for an operator, they give its higher unscaled horizontal regularity
  estimates in a tube around a pseudoholomorphic curve, at the scale $`h = (2r)^{-1/2}` of Taubes's
  large-parameter Seiberg–Witten equations, where the isotropic induction would weight every
  horizontal derivative by $`h`.

The constants depend only on $`C_0`, the $`B_k` and the dimension, not on the scale $`h`. For a
first-order operator $`L = \sum_l a_l h \partial_l + b` whose coefficients have semiclassical bounds
$`h^i \|D^i a_l\|, h^i \|D^i b\| \le K`, the commutator
$`[h \partial_j, L] = \sum_l h (\partial_j a_l) h \partial_l + h \partial_j b` is again of first
order with such bounds, so the multiplier estimates of
{module}`TauCeti.Analysis.Sobolev.Semiclassical.Basic` give $`B_k` independent of $`h`
({name (scope := "TauCeti.Analysis.Sobolev.Semiclassical.FirstOrder")}`TauCeti.semiclassicalSobolevNorm_semiclassicalFirstOrderOperator_sub_le`,
in {module -checked}`TauCeti.Analysis.Sobolev.Semiclassical.FirstOrder`). The linearized gauge-fixed
operators of Taubes's large-parameter Seiberg–Witten equations, written in a flat chart in the
rescaled variables, are of this form. The induction therefore runs through any finite number of
levels without a loss in $`h`. It goes upward only: an estimate at a high level gives none at a
lower one.

## Main results

* {forward}`TauCeti.semiclassicalSobolevNorm_const_smul_coordinateDeriv_le`: $`h \partial_j` is a
  contraction from order $`k + 1` to order $`k`.
* {forward}`TauCeti.memLp_iteratedFDeriv_const_smul_coordinateDeriv` and
  {forward}`TauCeti.pow_mul_norm_iteratedFDeriv_const_smul_coordinateDeriv_le`: $`h \partial_j`
  preserves square integrability of the derivatives and semiclassical pointwise bounds, losing one
  order.
* {forward}`TauCeti.semiclassicalSobolevNorm_succ_le_add_sum`: the order $`k + 1` from the order
  $`0` and the order $`k` of the semiclassical partial derivatives, through
  {name}`TauCeti.lpNorm_iteratedFDeriv_succ_le_sum_coordinateDeriv`.
* {forward}`TauCeti.apply_succ_le_mul_add_of_commutator_le`,
  {forward}`TauCeti.apply_succ_le_mul_of_commutator_le`: the commutator induction on an abstract
  scale with graph derivatives.
* {forward}`TauCeti.semiclassicalSobolevNorm_succ_le_mul_add_of_commutator_le`: the commutator
  induction.
* {forward}`TauCeti.semiclassicalSobolevNorm_succ_le_mul_of_commutator_le`: its form for an a priori
  estimate without lower-order term.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_succ_le_mul_add_of_commutator_le`,
  {forward}`Submodule.mixedSemiclassicalSobolevNorm_succ_le_mul_of_commutator_le`: the commutator
  induction for the mixed norms of a tube.

## References

* M. Zworski, _Semiclassical Analysis_, Graduate Studies in Mathematics 138, American
  Mathematical Society, 2012 (semiclassical Sobolev spaces).
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory
open scoped ContDiff

variable {n : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### The semiclassical partial derivatives -/

/-- *$`h \partial_j` lowers the order by one.* For {lean}`f` of class $`C^{k+1}` whose derivatives
of orders $`1, \ldots, k + 1` are square integrable, and $`h \ge 0`,
$`\|h \partial_j f\|_{k,h} \le \|f\|_{k+1,h}`. -/
theorem semiclassicalSobolevNorm_const_smul_coordinateDeriv_le {k : ℕ} {f : CoordinateSpace n → F}
    (hf : ContDiff ℝ (k + 1) f) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ (i + 1) f) 2) {h : ℝ}
    (hh : 0 ≤ h) (j : Fin n) :
    semiclassicalSobolevNorm k h (h • coordinateDeriv [j] f) ≤
      semiclassicalSobolevNorm (k + 1) h f := by
  rw [semiclassicalSobolevNorm_const_smul, abs_of_nonneg hh, semiclassicalSobolevNorm_succ_eq,
    semiclassicalSobolevNorm_def k, mul_left_comm, Finset.mul_sum]
  refine le_add_of_nonneg_of_le (semiclassicalSobolevNorm_nonneg 0 hh f)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (Real.rpow_nonneg hh _))
  have hi : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (lpNorm_iteratedFDeriv_coordinateDeriv_le (hf.of_le (by exact_mod_cast Nat.succ_le_succ hi))
      (hfm i hi) j) (pow_nonneg hh i)) hh

/-- A semiclassical partial derivative $`h \partial_j f` of a $`C^{k+1}` function whose derivatives
of orders $`1, \ldots, k + 1` are square integrable has square-integrable derivatives through order
{lean}`k`.
-/
theorem memLp_iteratedFDeriv_const_smul_coordinateDeriv {k : ℕ} {f : CoordinateSpace n → F}
    (hf : ContDiff ℝ (k + 1) f) (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ (i + 1) f) 2) (h : ℝ)
    (j : Fin n) : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (h • coordinateDeriv [j] f)) 2 := by
  intro i hi
  have hfi : ContDiff ℝ (i + 1) f := hf.of_le (by exact_mod_cast Nat.succ_le_succ hi)
  have hD : iteratedFDeriv ℝ i (h • coordinateDeriv [j] f) =
      h • iteratedFDeriv ℝ i (coordinateDeriv [j] f) :=
    funext fun _ ↦ iteratedFDeriv_const_smul_apply
      (hfi.coordinateDeriv_of_le [j] (by simp)).contDiffAt
  rw [hD]
  exact (memLp_iteratedFDeriv_coordinateDeriv hfi (hfm i hi) j).const_smul h

/-- Semiclassical bounds through order $`k + 1` on {lean}`c` give semiclassical bounds through order
{lean}`k` on $`h \partial_j c`, since $`h^i \|D^i (h \partial_j c)\| \le h^{i+1} \|D^{i+1} c\|`. -/
theorem pow_mul_norm_iteratedFDeriv_const_smul_coordinateDeriv_le {c : CoordinateSpace n → F}
    {k : ℕ} {h K : ℝ} (hh : 0 ≤ h) (hc : ContDiff ℝ (k + 1) c)
    (hK : ∀ i ≤ k + 1, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i c x‖ ≤ K) (j : Fin n) :
    ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i (h • coordinateDeriv [j] c) x‖ ≤ K := by
  intro i hi x
  have hci : ContDiff ℝ (i + 1) c := hc.of_le (by exact_mod_cast Nat.succ_le_succ hi)
  rw [iteratedFDeriv_const_smul_apply (hci.coordinateDeriv_of_le [j] (by simp)).contDiffAt,
    norm_smul, Real.norm_of_nonneg hh, ← mul_assoc, ← pow_succ]
  exact (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_coordinateDeriv_le hci j x)
    (pow_nonneg hh _)).trans (hK (i + 1) (by omega) x)

/-- *The order $`k + 1` from the semiclassical partial derivatives.* For {lean}`f` of class
$`C^{k+1}` and $`h \ge 0`, $`\|f\|_{k+1,h} \le \|f\|_{0,h} + \sum_j \|h \partial_j f\|_{k,h}`. No
integrability is assumed: a derivative outside $`L^2` contributes $`0` to the left side. -/
theorem semiclassicalSobolevNorm_succ_le_add_sum {k : ℕ} {f : CoordinateSpace n → F}
    (hf : ContDiff ℝ (k + 1) f) {h : ℝ} (hh : 0 ≤ h) :
    semiclassicalSobolevNorm (k + 1) h f ≤
      semiclassicalSobolevNorm 0 h f +
        ∑ j, semiclassicalSobolevNorm k h (h • coordinateDeriv [j] f) := by
  simp only [semiclassicalSobolevNorm_const_smul, abs_of_nonneg hh]
  rw [semiclassicalSobolevNorm_succ_eq]
  simp only [semiclassicalSobolevNorm_def k]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left
      (lpNorm_iteratedFDeriv_succ_le_sum_coordinateDeriv (hf.of_le ?_) one_le_two)
      (pow_nonneg hh _)) (Real.rpow_nonneg hh _)).trans_eq ?_)
  · exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-! ### The commutator induction on an abstract scale -/

section Abstract

variable {α β ι : Type*} [Fintype ι] [AddGroup β] {P : α → Prop} {Q : β → Prop}
  {M : ℕ → α → ℝ} {N : ℕ → β → ℝ} {T : ι → α → α} {S : ι → β → β} {L : α → β} {B C : ℕ → ℝ}

/-- Constants obeying $`C(k + 1) \ge 1 + d\, C(k) (1 + B(k) C(k) + C(0))` with $`C 0, B k \ge 0` are
nonnegative. -/
private theorem nonneg_of_one_add_mul_le {d : ℕ} (hB : ∀ k, 0 ≤ B k) (hC₀ : 0 ≤ C 0)
    (hC : ∀ k, 1 + d * C k * (1 + B k * C k + C 0) ≤ C (k + 1)) (k : ℕ) : 0 ≤ C k := by
  induction k with
  | zero => exact hC₀
  | succ k ih =>
    have : 0 ≤ (d : ℝ) * C k * (1 + B k * C k + C 0) := by
      have := hB k
      positivity
    linarith [hC k]

/-- *The commutator induction on an abstract scale.* Let {lean}`M k` and {lean}`N k`, for
$`k \in \mathbb{N}`, be quantities on two classes {lean}`P` and {lean}`Q` of fields, with
{lean}`M 0` and every {lean}`N k` nonnegative, {lean}`N k` increasing in {lean}`k` and satisfying
the triangle inequality $`N k w \le N k v + N k (w - v)` on {lean}`Q`. Let $`T(i)` and $`S(i)`, for
$`i` in a finite type, be _graph derivatives_ on the two classes: they preserve the classes, lower
the order by one, $`M(k, T(i, u)) \le M(k + 1, u)` and $`N(k, S(i, v)) \le N(k + 1, v)`, and control
the order $`k + 1` through the order $`0`, $`M(k + 1, u) \le M(0, u) + \sum_i M(k, T(i, u))`. Let
{lean}`L` map the class {lean}`P` to {lean}`Q`, with the estimate
$`M 1 u \le C_0 (N 0 (L u) + M 0 u)` at level zero and commutators losing one order,
$`N(k, L(T(i, u)) - S(i, L(u))) \le B(k) M(k + 1, u)`, {lean}`B k ≥ 0`. If the constants satisfy
$`C(k + 1) \ge 1 + d\, C(k) (1 + B(k) C(k) + C(0))` for the number $`d` of graph derivatives, then
at every level

$`M(k + 1, u) \le C(k) (N(k, L(u)) + M(0, u))`. -/
theorem apply_succ_le_mul_add_of_commutator_le (hM : ∀ u, P u → 0 ≤ M 0 u)
    (hN : ∀ k v, Q v → 0 ≤ N k v) (hNmono : ∀ k l v, Q v → k ≤ l → N k v ≤ N l v)
    (hNadd : ∀ k v w, Q v → Q w → N k w ≤ N k v + N k (w - v))
    (hT : ∀ i u, P u → P (T i u)) (hS : ∀ i v, Q v → Q (S i v)) (hL : ∀ u, P u → Q (L u))
    (hTle : ∀ k i u, P u → M k (T i u) ≤ M (k + 1) u)
    (hSle : ∀ k i v, Q v → N k (S i v) ≤ N (k + 1) v)
    (hMsucc : ∀ k u, P u → M (k + 1) u ≤ M 0 u + ∑ i, M k (T i u))
    (hB : ∀ k, 0 ≤ B k) (hC₀ : 0 ≤ C 0)
    (hC : ∀ k, 1 + Fintype.card ι * C k * (1 + B k * C k + C 0) ≤ C (k + 1))
    (hbase : ∀ u, P u → M 1 u ≤ C 0 * (N 0 (L u) + M 0 u))
    (hcomm : ∀ k i u, P u → N k (L (T i u) - S i (L u)) ≤ B k * M (k + 1) u)
    (k : ℕ) {u : α} (hu : P u) : M (k + 1) u ≤ C k * (N k (L u) + M 0 u) := by
  have hCk := nonneg_of_one_add_mul_le hB hC₀ hC
  -- One graph derivative through the estimate at level `k`:
  -- `M (k + 1) (T i u) ≤ C k (1 + B k C k + C 0) (N (k + 1) (L u) + M 0 u)`.
  have hstep (k : ℕ) (ih : ∀ u, P u → M (k + 1) u ≤ C k * (N k (L u) + M 0 u)) (u : α)
      (hu : P u) (i : ι) : M (k + 1) (T i u) ≤
        C k * (1 + B k * C k + C 0) * (N (k + 1) (L u) + M 0 u) := by
    set X := N (k + 1) (L u) + M 0 u
    have hmono (l : ℕ) (hl : l ≤ k + 1) : N l (L u) + M 0 u ≤ X :=
      add_le_add_left (hNmono l (k + 1) _ (hL u hu) hl) _
    -- Move `T i` through `L`, at the price of the commutator.
    have hcomm' : N k (L (T i u)) ≤ X + B k * (C k * X) :=
      (hNadd k _ _ (hS i _ (hL u hu)) (hL _ (hT i u hu))).trans (add_le_add
        ((hSle k i _ (hL u hu)).trans (le_add_of_nonneg_right (hM u hu)))
        ((hcomm k i u hu).trans (mul_le_mul_of_nonneg_left
          ((ih u hu).trans (mul_le_mul_of_nonneg_left (hmono k k.le_succ) (hCk k))) (hB k))))
    -- The lower-order term is controlled by the estimate at level zero.
    have hlow : M 0 (T i u) ≤ C 0 * X := (hTle 0 i u hu).trans
      ((hbase u hu).trans (mul_le_mul_of_nonneg_left (hmono 0 (Nat.zero_le _)) hC₀))
    calc M (k + 1) (T i u) ≤ C k * (N k (L (T i u)) + M 0 (T i u)) := ih _ (hT i u hu)
      _ ≤ C k * (X + B k * (C k * X) + C 0 * X) := by gcongr; exact hCk k
      _ = C k * (1 + B k * C k + C 0) * X := by ring
  induction k generalizing u with
  | zero => simpa using hbase u hu
  | succ k ih =>
    set X := N (k + 1) (L u) + M 0 u
    have hX : 0 ≤ X := add_nonneg (hN _ _ (hL u hu)) (hM u hu)
    calc M (k + 1 + 1) u ≤ M 0 u + ∑ i, M (k + 1) (T i u) := hMsucc (k + 1) u hu
      _ ≤ X + ∑ _i : ι, C k * (1 + B k * C k + C 0) * X :=
          add_le_add (le_add_of_nonneg_left (hN _ _ (hL u hu)))
            (Finset.sum_le_sum fun i _ ↦ hstep k (fun v hv ↦ ih hv) u hu i)
      _ = (1 + Fintype.card ι * C k * (1 + B k * C k + C 0)) * X := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ C (k + 1) * X := mul_le_mul_of_nonneg_right (hC k) hX

/-- *The abstract commutator induction for an injective estimate.* If in
{name}`TauCeti.apply_succ_le_mul_add_of_commutator_le` the estimate at level zero has no lower-order
term, $`M 1 u \le C_0 N 0 (L u)`, and {lean}`M 0 ≤ M 1`, then at every level
$`M(k + 1, u) \le C(k) (1 + C_0) N(k, L(u))`. -/
theorem apply_succ_le_mul_of_commutator_le (hM : ∀ u, P u → 0 ≤ M 0 u)
    (hN : ∀ k v, Q v → 0 ≤ N k v) (hNmono : ∀ k l v, Q v → k ≤ l → N k v ≤ N l v)
    (hNadd : ∀ k v w, Q v → Q w → N k w ≤ N k v + N k (w - v))
    (hT : ∀ i u, P u → P (T i u)) (hS : ∀ i v, Q v → Q (S i v)) (hL : ∀ u, P u → Q (L u))
    (hTle : ∀ k i u, P u → M k (T i u) ≤ M (k + 1) u)
    (hSle : ∀ k i v, Q v → N k (S i v) ≤ N (k + 1) v)
    (hMsucc : ∀ k u, P u → M (k + 1) u ≤ M 0 u + ∑ i, M k (T i u))
    (hM₀ : ∀ u, P u → M 0 u ≤ M 1 u) (hB : ∀ k, 0 ≤ B k) (hC₀ : 0 ≤ C 0)
    (hC : ∀ k, 1 + Fintype.card ι * C k * (1 + B k * C k + C 0) ≤ C (k + 1))
    (hbase : ∀ u, P u → M 1 u ≤ C 0 * N 0 (L u))
    (hcomm : ∀ k i u, P u → N k (L (T i u) - S i (L u)) ≤ B k * M (k + 1) u)
    (k : ℕ) {u : α} (hu : P u) : M (k + 1) u ≤ C k * (1 + C 0) * N k (L u) := by
  have hLk : N 0 (L u) ≤ N k (L u) := hNmono 0 k _ (hL u hu) (Nat.zero_le k)
  -- The lower-order term: `M 0 u ≤ M 1 u ≤ C₀ N 0 (L u) ≤ C₀ N k (L u)`.
  have hu₀ : M 0 u ≤ C 0 * N k (L u) :=
    (hM₀ u hu).trans ((hbase u hu).trans (mul_le_mul_of_nonneg_left hLk hC₀))
  calc M (k + 1) u ≤ C k * (N k (L u) + M 0 u) :=
        apply_succ_le_mul_add_of_commutator_le hM hN hNmono hNadd hT hS hL hTle hSle hMsucc hB hC₀
          hC (fun v hv ↦ (hbase v hv).trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (hM v hv)) hC₀)) hcomm k hu
    _ ≤ C k * (N k (L u) + C 0 * N k (L u)) := by
        gcongr
        exact nonneg_of_one_add_mul_le hB hC₀ hC k
    _ = C k * (1 + C 0) * N k (L u) := by ring

end Abstract

/-! ### The commutator induction for the semiclassical norms -/

/-- A semiclassical partial derivative of a smooth field with all derivatives in $`L^2` is again
such a field. -/
private theorem contDiff_const_smul_coordinateDeriv_and_memLp {u : CoordinateSpace n → F}
    (hu : ContDiff ℝ ∞ u) (hum : ∀ i, MemLp (iteratedFDeriv ℝ i u) 2) (h : ℝ) (j : Fin n) :
    ContDiff ℝ ∞ (h • coordinateDeriv [j] u) ∧
      ∀ i, MemLp (iteratedFDeriv ℝ i (h • coordinateDeriv [j] u)) 2 :=
  ⟨(hu.coordinateDeriv [j]).const_smul h, fun i ↦ memLp_iteratedFDeriv_const_smul_coordinateDeriv
    (hu.of_le (by exact_mod_cast le_top)) (fun i _ ↦ hum _) h j i le_rfl⟩

/-- A _scale with graph derivatives_: quantities $`M(k)`, for $`k \in \mathbb{N}`, on a class
{lean}`P` of fields that are nonnegative, increasing in $`k` and satisfy the triangle inequality,
with graph derivatives $`T(i)` that preserve the class, lower the order by one and together control
the next order. These are the properties of the two scales that
{name}`TauCeti.apply_succ_le_mul_add_of_commutator_le` uses. -/
private structure IsGraphDerivScale {α ι : Type*} [Fintype ι] [AddGroup α] (P : α → Prop)
    (M : ℕ → α → ℝ) (T : ι → α → α) : Prop where
  nonneg : ∀ k u, P u → 0 ≤ M k u
  mono : ∀ k l u, P u → k ≤ l → M k u ≤ M l u
  le_add_sub : ∀ k v w, P v → P w → M k w ≤ M k v + M k (w - v)
  mapsTo : ∀ i u, P u → P (T i u)
  apply_le_succ : ∀ k i u, P u → M k (T i u) ≤ M (k + 1) u
  succ_le_add_sum : ∀ k u, P u → M (k + 1) u ≤ M 0 u + ∑ i, M k (T i u)

/-- The semiclassical norms on smooth fields with all derivatives in $`L^2` form a scale with the
graph derivatives $`h \partial_j`. -/
private theorem semiclassicalScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 ≤ h) :
    IsGraphDerivScale
      (fun u : CoordinateSpace n → E ↦ ContDiff ℝ ∞ u ∧ ∀ i, MemLp (iteratedFDeriv ℝ i u) 2)
      (fun k ↦ semiclassicalSobolevNorm k h) (fun (j : Fin n) u ↦ h • coordinateDeriv [j] u) where
  nonneg k u _ := semiclassicalSobolevNorm_nonneg k hh u
  mono _ _ u _ hkl := semiclassicalSobolevNorm_le_semiclassicalSobolevNorm_of_le hkl hh u
  le_add_sub k v w hv hw := by
    have := semiclassicalSobolevNorm_add_le (k := k) (g := w - v)
      (hv.1.of_le (by exact_mod_cast le_top)) ((hw.1.sub hv.1).of_le (by exact_mod_cast le_top))
      (fun i _ ↦ hv.2 i) hh
    rwa [add_sub_cancel] at this
  mapsTo j u hu := contDiff_const_smul_coordinateDeriv_and_memLp hu.1 hu.2 h j
  apply_le_succ k j u hu := semiclassicalSobolevNorm_const_smul_coordinateDeriv_le
    (hu.1.of_le (by exact_mod_cast le_top)) (fun i _ ↦ hu.2 _) hh j
  succ_le_add_sum k u hu :=
    semiclassicalSobolevNorm_succ_le_add_sum (hu.1.of_le (by exact_mod_cast le_top)) hh

variable {L : (CoordinateSpace n → F) → CoordinateSpace n → G} {h : ℝ} {B C : ℕ → ℝ}

/-- *The semiclassical commutator induction.* Let {lean}`L` map smooth fields on $`\mathbb{R}^n`
with all derivatives in $`L^2` to such fields, and let $`h \ge 0`. Suppose that on these fields
{lean}`L` satisfies the estimate $`\|u\|_{1,h} \le C_0 (\|L u\|_{0,h} + \|u\|_{0,h})` at level zero,
and that its commutators with the semiclassical partial derivatives $`h \partial_j` lose one order,
$`\|L (h \partial_j u) - h \partial_j (L u)\|_{k,h} \le B_k \|u\|_{k+1,h}`, with $`B_k \ge 0`. If
the constants satisfy $`C_{k+1} \ge 1 + n C_k (1 + B_k C_k + C_0)`, then at every level

$`\|u\|_{k+1,h} \le C_k (\|L u\|_{k,h} + \|u\|_{0,h})`.

The constants $`C_k` are determined by $`C_0`, the $`B_k` and {lean}`n` alone, so the estimates are
uniform in {lean}`h` when the hypotheses are. -/
theorem semiclassicalSobolevNorm_succ_le_mul_add_of_commutator_le (hh : 0 ≤ h)
    (hB : ∀ k, 0 ≤ B k) (hC₀ : 0 ≤ C 0)
    (hC : ∀ k, 1 + n * C k * (1 + B k * C k + C 0) ≤ C (k + 1))
    (hL : ∀ u : CoordinateSpace n → F, ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      ContDiff ℝ ∞ (L u) ∧ ∀ i, MemLp (iteratedFDeriv ℝ i (L u)) 2)
    (hbase : ∀ u : CoordinateSpace n → F, ContDiff ℝ ∞ u →
      (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) → semiclassicalSobolevNorm 1 h u ≤
        C 0 * (semiclassicalSobolevNorm 0 h (L u) + semiclassicalSobolevNorm 0 h u))
    (hcomm : ∀ k (j : Fin n) (u : CoordinateSpace n → F), ContDiff ℝ ∞ u →
      (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      semiclassicalSobolevNorm k h (L (h • coordinateDeriv [j] u) - h • coordinateDeriv [j] (L u)) ≤
        B k * semiclassicalSobolevNorm (k + 1) h u)
    (k : ℕ) {u : CoordinateSpace n → F} (hu : ContDiff ℝ ∞ u)
    (hum : ∀ i, MemLp (iteratedFDeriv ℝ i u) 2) :
    semiclassicalSobolevNorm (k + 1) h u ≤
      C k * (semiclassicalSobolevNorm k h (L u) + semiclassicalSobolevNorm 0 h u) := by
  have hF := semiclassicalScale (E := F) (n := n) hh
  have hG := semiclassicalScale (E := G) (n := n) hh
  exact apply_succ_le_mul_add_of_commutator_le (fun u hu ↦ hF.nonneg 0 u hu) hG.nonneg hG.mono
    hG.le_add_sub hF.mapsTo hG.mapsTo (fun u hu ↦ hL u hu.1 hu.2) hF.apply_le_succ
    hG.apply_le_succ hF.succ_le_add_sum hB hC₀ (by simpa using hC) (fun u hu ↦ hbase u hu.1 hu.2)
    (fun k j u hu ↦ hcomm k j u hu.1 hu.2) k ⟨hu, hum⟩

/-- *The commutator induction for an injective estimate.* If in
{name}`semiclassicalSobolevNorm_succ_le_mul_add_of_commutator_le` the estimate at level zero has no
lower-order term, $`\|u\|_{1,h} \le C_0 \|L u\|_{0,h}`, then at every level
$`\|u\|_{k+1,h} \le C_k (1 + C_0) \|L u\|_{k,h}`. -/
theorem semiclassicalSobolevNorm_succ_le_mul_of_commutator_le (hh : 0 ≤ h)
    (hB : ∀ k, 0 ≤ B k) (hC₀ : 0 ≤ C 0)
    (hC : ∀ k, 1 + n * C k * (1 + B k * C k + C 0) ≤ C (k + 1))
    (hL : ∀ u : CoordinateSpace n → F, ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      ContDiff ℝ ∞ (L u) ∧ ∀ i, MemLp (iteratedFDeriv ℝ i (L u)) 2)
    (hbase : ∀ u : CoordinateSpace n → F, ContDiff ℝ ∞ u →
      (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
        semiclassicalSobolevNorm 1 h u ≤ C 0 * semiclassicalSobolevNorm 0 h (L u))
    (hcomm : ∀ k (j : Fin n) (u : CoordinateSpace n → F), ContDiff ℝ ∞ u →
      (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      semiclassicalSobolevNorm k h (L (h • coordinateDeriv [j] u) - h • coordinateDeriv [j] (L u)) ≤
        B k * semiclassicalSobolevNorm (k + 1) h u)
    (k : ℕ) {u : CoordinateSpace n → F} (hu : ContDiff ℝ ∞ u)
    (hum : ∀ i, MemLp (iteratedFDeriv ℝ i u) 2) :
    semiclassicalSobolevNorm (k + 1) h u ≤
      C k * (1 + C 0) * semiclassicalSobolevNorm k h (L u) := by
  have hF := semiclassicalScale (E := F) (n := n) hh
  have hG := semiclassicalScale (E := G) (n := n) hh
  exact apply_succ_le_mul_of_commutator_le (fun u hu ↦ hF.nonneg 0 u hu) hG.nonneg hG.mono
    hG.le_add_sub hF.mapsTo hG.mapsTo (fun u hu ↦ hL u hu.1 hu.2) hF.apply_le_succ
    hG.apply_le_succ hF.succ_le_add_sum (fun u hu ↦ hF.mono 0 1 u hu zero_le_one) hB hC₀
    (by simpa using hC) (fun u hu ↦ hbase u hu.1 hu.2) (fun k j u hu ↦ hcomm k j u hu.1 hu.2) k
    ⟨hu, hum⟩

end TauCeti

/-! ### The commutator induction for the mixed norms -/

namespace Submodule

open MeasureTheory Module
open scoped ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] (V : Submodule ℝ E) [V.HasOrthogonalProjection]

/-- The *graph derivatives* of the mixed norms along orthonormal bases $`(b_i)` of {lean}`V` and
$`(c_l)` of {lean}`Vᗮ`: the scaled normal derivatives $`h \partial_{b_i}` and the horizontal
derivatives $`\partial_{c_l}`. -/
private def mixedGraphDeriv {ι κ : Type*} [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℝ V)
    (c : OrthonormalBasis κ ℝ Vᗮ) (h : ℝ) : ι ⊕ κ → (E → F) → E → F
  | .inl i, u => h • fun y ↦ fderiv ℝ u y (b i)
  | .inr l, u => fun y ↦ fderiv ℝ u y (c l)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {V} (b : OrthonormalBasis ι ℝ V)
  (c : OrthonormalBasis κ ℝ Vᗮ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [V.HasOrthogonalProjection] in
@[simp]
private theorem mixedGraphDeriv_inl (h : ℝ) (i : ι) (u : E → F) :
    mixedGraphDeriv V b c h (.inl i) u = h • fun y ↦ fderiv ℝ u y (b i) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [V.HasOrthogonalProjection] in
@[simp]
private theorem mixedGraphDeriv_inr (h : ℝ) (l : κ) (u : E → F) :
    mixedGraphDeriv V b c h (.inr l) u = fun y ↦ fderiv ℝ u y (c l) := rfl

/-- The mixed norms on smooth fields with all derivatives in $`L^2` form a scale with the graph
derivatives $`h \partial_{b_i}` and $`\partial_{c_l}`. -/
private theorem mixedScale {h : ℝ} (hh : 0 ≤ h) :
    TauCeti.IsGraphDerivScale
      (fun u : E → F ↦ ContDiff ℝ ∞ u ∧ ∀ i, MemLp (iteratedFDeriv ℝ i u) 2)
      (fun k ↦ V.mixedSemiclassicalSobolevNorm k h) (mixedGraphDeriv V b c h) := by
  have hmixed {u : E → F} (hu : ∀ i, MemLp (iteratedFDeriv ℝ i u) 2) (j : ℕ) :
      ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a u) 2 :=
    fun n _ a _ ↦ V.memLp_mixedIteratedFDeriv (hu n) a
  refine ⟨fun k u _ ↦ V.mixedSemiclassicalSobolevNorm_nonneg k hh u,
    fun _ _ u _ hkl ↦
      V.mixedSemiclassicalSobolevNorm_le_mixedSemiclassicalSobolevNorm_of_le hkl hh u,
    fun k v w hv hw ↦ ?_, fun t u hu ↦ ?_, fun k t u hu ↦ ?_, fun k u hu ↦ ?_⟩
  · have := V.mixedSemiclassicalSobolevNorm_add_le (j := k) (g := w - v)
      (hv.1.of_le (by exact_mod_cast le_top)) ((hw.1.sub hv.1).of_le (by exact_mod_cast le_top))
      (hmixed hv.2 k) hh
    rwa [add_sub_cancel] at this
  · -- A directional derivative of a smooth field with all derivatives in `L²` is such a field.
    have hd (v : E) : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ u y v) ∧
        ∀ i, MemLp (iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ u y v)) 2 :=
      ⟨(hu.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun i ↦
        (hu.2 (i + 1)).iteratedFDeriv_fderiv_apply (hu.1.of_le (by exact_mod_cast le_top)) v⟩
    cases t with
    | inl i =>
      rw [mixedGraphDeriv_inl]
      exact ⟨(hd _).1.const_smul h, fun n ↦ ((hd _).2 n).iteratedFDeriv_const_smul h⟩
    | inr l =>
      rw [mixedGraphDeriv_inr]
      exact hd _
  · have hu' : ContDiff ℝ (k + 1) u := hu.1.of_le (by exact_mod_cast le_top)
    cases t with
    | inl i =>
      calc V.mixedSemiclassicalSobolevNorm k h (mixedGraphDeriv V b c h (.inl i) u)
          = h * V.mixedSemiclassicalSobolevNorm k h (fun y ↦ fderiv ℝ u y (b i)) := by
            rw [mixedGraphDeriv_inl, mixedSemiclassicalSobolevNorm_const_smul, abs_of_nonneg hh]
        _ ≤ ‖(b i : E)‖ * V.mixedSemiclassicalSobolevNorm (k + 1) h u :=
            V.mul_mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem hu' (hmixed hu.2 (k + 1))
              hh (b i).property
        _ = V.mixedSemiclassicalSobolevNorm (k + 1) h u := by
            rw [Submodule.norm_coe, b.norm_eq_one, one_mul]
    | inr l =>
      calc V.mixedSemiclassicalSobolevNorm k h (mixedGraphDeriv V b c h (.inr l) u)
          = V.mixedSemiclassicalSobolevNorm k h (fun y ↦ fderiv ℝ u y (c l)) := by
            rw [mixedGraphDeriv_inr]
        _ ≤ ‖(c l : E)‖ * V.mixedSemiclassicalSobolevNorm (k + 1) h u :=
            V.mixedSemiclassicalSobolevNorm_fderiv_apply_le_of_mem_orthogonal hu'
              (hmixed hu.2 (k + 1)) hh (c l).property
        _ = V.mixedSemiclassicalSobolevNorm (k + 1) h u := by
            rw [Submodule.norm_coe, c.norm_eq_one, one_mul]
  · simp only [Fintype.sum_sum_type, mixedGraphDeriv_inl, mixedGraphDeriv_inr, ← add_assoc]
    exact V.mixedSemiclassicalSobolevNorm_succ_le_add_sum b c
      (hu.1.of_le (by exact_mod_cast le_top)) hh

omit [MeasurableSpace E] [BorelSpace E] [V.HasOrthogonalProjection] in
include b c in
/-- There are $`\dim E` graph derivatives of the mixed norms. -/
private theorem card_graphDeriv : Fintype.card (ι ⊕ κ) = finrank ℝ E := by
  rw [Fintype.card_sum, ← finrank_eq_card_basis b.toBasis, ← finrank_eq_card_basis c.toBasis,
    V.finrank_add_finrank_orthogonal]

variable (V) {L : (E → F) → E → G} {h : ℝ} {B C : ℕ → ℝ}

/-- *The commutator induction for the mixed norms.* Let {lean}`b` and {lean}`c` be orthonormal bases
of {lean}`V` and {lean}`Vᗮ`. Let {lean}`L` map smooth fields on {lean}`E` with all derivatives in
$`L^2` to such fields, and let $`h \ge 0`. Suppose that on these fields {lean}`L` satisfies the
estimate $`\|u\|_{1,h,V} \le C_0 (\|L u\|_{0,h,V} + \|u\|_{0,h,V})` at level zero, and that its
commutators with the scaled normal derivatives $`h \partial_{b_i}` and the horizontal derivatives
$`\partial_{c_l}` lose one order:
$`\|L (h \partial_{b_i} u) - h \partial_{b_i} (L u)\|_{k,h,V} \le B_k \|u\|_{k+1,h,V}` and
$`\|L (\partial_{c_l} u) - \partial_{c_l} (L u)\|_{k,h,V} \le B_k \|u\|_{k+1,h,V}`, with
$`B_k \ge 0`. If the constants satisfy $`C_{k+1} \ge 1 + \dim E \cdot C_k (1 + B_k C_k + C_0)`, then
at every level

$`\|u\|_{k+1,h,V} \le C_k (\|L u\|_{k,h,V} + \|u\|_{0,h,V})`.

The constants are determined by $`C_0`, the $`B_k` and $`\dim E` alone, so the estimates are uniform
in {lean}`h` when the hypotheses are: an a priori estimate at level zero in the tube norms gives the
higher mixed norms, with the horizontal derivatives unscaled. -/
theorem mixedSemiclassicalSobolevNorm_succ_le_mul_add_of_commutator_le (hh : 0 ≤ h)
    (hB : ∀ k, 0 ≤ B k) (hC₀ : 0 ≤ C 0)
    (hC : ∀ k, 1 + finrank ℝ E * C k * (1 + B k * C k + C 0) ≤ C (k + 1))
    (hL : ∀ u : E → F, ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      ContDiff ℝ ∞ (L u) ∧ ∀ i, MemLp (iteratedFDeriv ℝ i (L u)) 2)
    (hbase : ∀ u : E → F, ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      V.mixedSemiclassicalSobolevNorm 1 h u ≤
        C 0 * (V.mixedSemiclassicalSobolevNorm 0 h (L u) + V.mixedSemiclassicalSobolevNorm 0 h u))
    (hcommV : ∀ k i (u : E → F), ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      V.mixedSemiclassicalSobolevNorm k h
          (L (h • fun y ↦ fderiv ℝ u y (b i)) - h • fun y ↦ fderiv ℝ (L u) y (b i)) ≤
        B k * V.mixedSemiclassicalSobolevNorm (k + 1) h u)
    (hcommH : ∀ k l (u : E → F), ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      V.mixedSemiclassicalSobolevNorm k h
          (L (fun y ↦ fderiv ℝ u y (c l)) - fun y ↦ fderiv ℝ (L u) y (c l)) ≤
        B k * V.mixedSemiclassicalSobolevNorm (k + 1) h u)
    (k : ℕ) {u : E → F} (hu : ContDiff ℝ ∞ u) (hum : ∀ i, MemLp (iteratedFDeriv ℝ i u) 2) :
    V.mixedSemiclassicalSobolevNorm (k + 1) h u ≤
      C k * (V.mixedSemiclassicalSobolevNorm k h (L u) +
        V.mixedSemiclassicalSobolevNorm 0 h u) := by
  have hF := mixedScale (F := F) b c hh
  have hG := mixedScale (F := G) b c hh
  exact TauCeti.apply_succ_le_mul_add_of_commutator_le (fun u hu ↦ hF.nonneg 0 u hu) hG.nonneg
    hG.mono hG.le_add_sub hF.mapsTo hG.mapsTo (fun u hu ↦ hL u hu.1 hu.2) hF.apply_le_succ
    hG.apply_le_succ hF.succ_le_add_sum hB hC₀ (by rwa [card_graphDeriv b c])
    (fun u hu ↦ hbase u hu.1 hu.2) (fun k t u hu ↦ match t with
      | .inl i => by simpa only [mixedGraphDeriv_inl] using hcommV k i u hu.1 hu.2
      | .inr l => by simpa only [mixedGraphDeriv_inr] using hcommH k l u hu.1 hu.2) k ⟨hu, hum⟩

/-- *The commutator induction for the mixed norms and an injective estimate.* If in
{name}`Submodule.mixedSemiclassicalSobolevNorm_succ_le_mul_add_of_commutator_le` the estimate at
level zero has no lower-order term, $`\|u\|_{1,h,V} \le C_0 \|L u\|_{0,h,V}`, then at every level
$`\|u\|_{k+1,h,V} \le C_k (1 + C_0) \|L u\|_{k,h,V}`. -/
theorem mixedSemiclassicalSobolevNorm_succ_le_mul_of_commutator_le (hh : 0 ≤ h)
    (hB : ∀ k, 0 ≤ B k) (hC₀ : 0 ≤ C 0)
    (hC : ∀ k, 1 + finrank ℝ E * C k * (1 + B k * C k + C 0) ≤ C (k + 1))
    (hL : ∀ u : E → F, ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      ContDiff ℝ ∞ (L u) ∧ ∀ i, MemLp (iteratedFDeriv ℝ i (L u)) 2)
    (hbase : ∀ u : E → F, ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      V.mixedSemiclassicalSobolevNorm 1 h u ≤ C 0 * V.mixedSemiclassicalSobolevNorm 0 h (L u))
    (hcommV : ∀ k i (u : E → F), ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      V.mixedSemiclassicalSobolevNorm k h
          (L (h • fun y ↦ fderiv ℝ u y (b i)) - h • fun y ↦ fderiv ℝ (L u) y (b i)) ≤
        B k * V.mixedSemiclassicalSobolevNorm (k + 1) h u)
    (hcommH : ∀ k l (u : E → F), ContDiff ℝ ∞ u → (∀ i, MemLp (iteratedFDeriv ℝ i u) 2) →
      V.mixedSemiclassicalSobolevNorm k h
          (L (fun y ↦ fderiv ℝ u y (c l)) - fun y ↦ fderiv ℝ (L u) y (c l)) ≤
        B k * V.mixedSemiclassicalSobolevNorm (k + 1) h u)
    (k : ℕ) {u : E → F} (hu : ContDiff ℝ ∞ u) (hum : ∀ i, MemLp (iteratedFDeriv ℝ i u) 2) :
    V.mixedSemiclassicalSobolevNorm (k + 1) h u ≤
      C k * (1 + C 0) * V.mixedSemiclassicalSobolevNorm k h (L u) := by
  have hF := mixedScale (F := F) b c hh
  have hG := mixedScale (F := G) b c hh
  exact TauCeti.apply_succ_le_mul_of_commutator_le (fun u hu ↦ hF.nonneg 0 u hu) hG.nonneg
    hG.mono hG.le_add_sub hF.mapsTo hG.mapsTo (fun u hu ↦ hL u hu.1 hu.2) hF.apply_le_succ
    hG.apply_le_succ hF.succ_le_add_sum (fun u hu ↦ hF.mono 0 1 u hu zero_le_one) hB hC₀
    (by rwa [card_graphDeriv b c]) (fun u hu ↦ hbase u hu.1 hu.2) (fun k t u hu ↦ match t with
      | .inl i => by simpa only [mixedGraphDeriv_inl] using hcommV k i u hu.1 hu.2
      | .inr l => by simpa only [mixedGraphDeriv_inr] using hcommH k l u hu.1 hu.2) k ⟨hu, hum⟩

end Submodule
