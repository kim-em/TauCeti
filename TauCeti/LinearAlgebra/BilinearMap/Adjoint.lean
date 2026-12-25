/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.BilinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial adjointness under bilinear pairings

If two endomorphisms $`\alpha_1`, $`\alpha_2` and two coefficient actions $`c_1`, $`c_2` are adjoint
under a $`B`-bilinear pairing $`\Psi`, a $`B`-linear map from $`M_1` to the $`B`-linear maps from
$`M_2` to $`M_3`, with $`c_2 r` commuting with $`\alpha_2`, then
$`\operatorname{eval}_2(c_1, \alpha_1, Q)` and $`\operatorname{eval}_2(c_2, \alpha_2, Q)` are
adjoint under $`\Psi` for every polynomial $`Q \in \operatorname{Polynomial}(R)`.

## Main results

* {forward}`LinearMap.eval₂_adjoint_of_pairing`: adjointness of {name}`Polynomial.eval₂` across a
  $`B`-bilinear pairing intertwining coefficient actions and endomorphisms.
-/

public section

namespace LinearMap

/-- If a {lean}`B`-bilinear pairing {lean}`Ψ` satisfies {lean}`∀ r, Ψ (c₁ r x) y = Ψ x (c₂ r y)` and
{lean}`Ψ (α₁ x) y = Ψ x (α₂ y)` with $`c_2 r` commuting with {lean}`α₂`, then
{lean}`Polynomial.eval₂ c₁ α₁ Q` and {lean}`Polynomial.eval₂ c₂ α₂ Q` are adjoint under {lean}`Ψ`
for every {lean}`Q : Polynomial R`. -/
theorem eval₂_adjoint_of_pairing {B R M₁ M₂ M₃ : Type*} [CommSemiring B] [Semiring R]
    [AddCommMonoid M₁] [Module B M₁] [AddCommMonoid M₂] [Module B M₂]
    [AddCommMonoid M₃] [Module B M₃] (Ψ : M₁ →ₗ[B] M₂ →ₗ[B] M₃)
    (c₁ : R →+* Module.End B M₁) (c₂ : R →+* Module.End B M₂)
    (α₁ : Module.End B M₁) (α₂ : Module.End B M₂)
    (hc : ∀ r x y, Ψ (c₁ r x) y = Ψ x (c₂ r y)) (hα : ∀ x y, Ψ (α₁ x) y = Ψ x (α₂ y))
    (hcomm : ∀ r, Commute (c₂ r) α₂) (Q : Polynomial R) (x : M₁) (y : M₂) :
    Ψ (Polynomial.eval₂ c₁ α₁ Q x) y = Ψ x (Polynomial.eval₂ c₂ α₂ Q y) := by
  have hpow : ∀ (n : ℕ) (u : M₁) (v : M₂), Ψ ((α₁ ^ n) u) v = Ψ u ((α₂ ^ n) v) := fun n ↦ by
    induction n with
    | zero => intro u v; simp
    | succ n ih =>
      intro u v
      rw [pow_succ', mul_apply_eq_comp, hα, ih, ← mul_apply_eq_comp, ← pow_succ]
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, LinearMap.sum_apply, map_sum,
    mul_apply_eq_comp]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hc, hpow, ← mul_apply_eq_comp, ((hcomm _).pow_right n).symm.eq, mul_apply_eq_comp]

end LinearMap
