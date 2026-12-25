/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import scripts.DocRoles

set_option doc.verso true

/-!
# The transport cost induced by a pairing

Let $`E` and $`F` be real vector spaces paired by $`B`, a real bilinear pairing (an
$`\mathbb{R}`-linear map from $`E` to the $`\mathbb{R}`-linear maps from $`F` to $`\mathbb{R}`),
written $`\langle x, y \rangle = B(x, y)`. This file defines the transport cost
$`c(x, y) = -\langle x, y \rangle` induced by the pairing and identifies its $`c`-cyclically
monotone sets with the cyclically monotone sets of convex analysis: those sets
$`\Gamma \subseteq E \times F` for which no rearrangement of the targets of finitely many points
increases the total pairing,
$`\sum_i \langle x(i), y(\sigma(i)) \rangle \le \sum_i \langle x(i), y(i) \rangle`. The
$`c`-transform vocabulary of this cost is the Legendre–Fenchel vocabulary of the pairing with the
signs reversed; that dictionary is recorded in
{module -checked}`TauCeti.MeasureTheory.OptimalTransport.CTransform.Pairing`.

## Main definitions

* {forward}`TauCeti.pairingCost` applied to $`B` — the transport cost $`(x, y) \mapsto -B x y`
  induced by a pairing.

## Main statements

* {forward}`TauCeti.pairingCost_flip` — the pairing cost of the transposed pairing is the transposed
  pairing cost;
* {forward}`TauCeti.isCyclicallyMonotone_pairingCost_iff` — cyclical monotonicity for the pairing
  cost is the sum inequality $`\sum_i B(x(i), y(\sigma(i))) \le \sum_i B(x(i), y(i))`;
* {forward}`TauCeti.IsCyclicallyMonotone.pairingCost_smul_add_smul` — nonnegative combinations of
  the targets of two cyclically monotone sets over a common source form a cyclically monotone set.

## References

* R. T. Rockafellar, _Characterization of the subdifferentials of convex functions_, Pacific J.
  Math. 17 (1966), 497--510, where cyclically monotone sets are introduced.
* C. Villani, _Topics in Optimal Transportation_, Graduate Studies in Mathematics 58, 2003,
  §2.1 and §2.4.
-/

public section

noncomputable section

namespace TauCeti

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The transport cost $`(x, y) \mapsto -B x y` induced by a pairing {lean}`B`. Its $`c`-transform
vocabulary is the Legendre–Fenchel vocabulary of the pairing with the signs reversed. -/
def pairingCost (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (p : E × F) : ℝ := -B p.1 p.2

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

@[simp]
theorem pairingCost_apply (p : E × F) : pairingCost B p = -B p.1 p.2 := (rfl)

/-- The pairing cost of the transposed pairing is the transposed pairing cost. -/
theorem pairingCost_flip : pairingCost B.flip = fun p : F × E => pairingCost B (p.2, p.1) := by
  funext p
  simp only [pairingCost_apply, LinearMap.flip_apply]

/-- Cyclical monotonicity for the pairing cost is the classical condition: no rearrangement of
the targets of finitely many points of the set increases the total pairing. -/
theorem isCyclicallyMonotone_pairingCost_iff {Γ : Set (E × F)} :
    IsCyclicallyMonotone (pairingCost B) Γ ↔
      ∀ (n : ℕ) (x : Fin n → E) (y : Fin n → F), (∀ i, (x i, y i) ∈ Γ) →
        ∀ σ : Equiv.Perm (Fin n), ∑ i, B (x i) (y (σ i)) ≤ ∑ i, B (x i) (y i) := by
  simp only [isCyclicallyMonotone_iff, pairingCost_apply, Finset.sum_neg_distrib,
    neg_le_neg_iff]

variable {B} in
/-- *Nonnegative combinations of cyclically monotone sets.* If {lean}`Γ₀` and {lean}`Γ₁` are
cyclically monotone for the pairing cost and $`a, b \ge 0`, then so is the set of pairs
$`(x, a \cdot y_0 + b \cdot y_1)` with $`(x, y_0) \in \Gamma_0` and $`(x, y_1) \in \Gamma_1`. Read
through subdifferential graphs, this is the inclusion
$`a \partial u_0 + b \partial u_1 \subseteq \partial(a u_0 + b u_1)`. -/
theorem IsCyclicallyMonotone.pairingCost_smul_add_smul {Γ₀ Γ₁ : Set (E × F)}
    (h₀ : IsCyclicallyMonotone (pairingCost B) Γ₀) (h₁ : IsCyclicallyMonotone (pairingCost B) Γ₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsCyclicallyMonotone (pairingCost B)
      {z : E × F | ∃ y₀ y₁, (z.1, y₀) ∈ Γ₀ ∧ (z.1, y₁) ∈ Γ₁ ∧ z.2 = a • y₀ + b • y₁} := by
  rw [isCyclicallyMonotone_pairingCost_iff] at h₀ h₁ ⊢
  intro n x y hy σ
  choose y₀ y₁ hy₀ hy₁ hy using hy
  obtain rfl : y = fun i ↦ a • y₀ i + b • y₁ i := funext hy
  simp only [map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₀ n x y₀ hy₀ σ) ha)
    (mul_le_mul_of_nonneg_left (h₁ n x y₁ hy₁ σ) hb)

end TauCeti

end

end
