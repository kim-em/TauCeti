/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Action.KMS.ContinuousMap
import scripts.DocRoles

set_option doc.verso true

/-!
# KMS states of the rotation of the circle

Evaluation states on $`C(S^1, \mathbb{C})` are $`0`-KMS states of every real action,
{name (full := TauCeti.CStarAction.isKMSState_zero_ofClass_evalStarAlgHom)}`isKMSState_zero_ofClass_evalStarAlgHom`,
but for the rotation action of the real line they are not invariant,
{forward (full := TauCeti.CStarAction.exists_ofClass_evalStarAlgHom_rotation_ne)}`exists_ofClass_evalStarAlgHom_rotation_ne`.
So a $`0`-KMS state need not be invariant, in contrast with
{name (full := TauCeti.CStarAction.IsKMSState.apply_action)}`IsKMSState.apply_action` for nonzero
inverse temperature.

At nonzero inverse temperature the rotation action has no KMS states at all: the β-KMS states of
{forward_lean (ns := TauCeti.CStarAction)}`rotation` are exactly the states for $`\beta = 0` and
there are none otherwise,
{forward (full := TauCeti.CStarAction.isKMSState_rotation_iff)}`isKMSState_rotation_iff`. The
coordinate function $`u(z) = z` satisfies $`\alpha_t(u) = \exp(-i(t), u)`, so it is entire analytic
with $`\alpha_{i\beta}(u) = \exp(\beta) \cdot u`. Since $`u^\star u = 1` and multiplication is
commutative, the analytic KMS identity $`\omega(u^\star \alpha_{i\beta}(u)) = \omega(u u^\star)`
reads $`\exp \beta = 1`.

## References

Bratteli--Robinson, _Operator Algebras and Quantum Statistical Mechanics 2_, second edition,
Definition 5.3.1, for the KMS condition at $`\beta = 0`.
-/

public section

open Complex
open scoped ComplexOrder

namespace TauCeti.CStarAction

open Circle (coordinate coordinate_mul_star star_coordinate_mul)

/-- Evaluation states are not invariant under the rotation action, although they are $`0`-KMS
states by {name}`isKMSState_zero_ofClass_evalStarAlgHom`. -/
theorem exists_ofClass_evalStarAlgHom_rotation_ne (x : Circle) :
    ∃ t f,
      PositiveContinuousLinearMap.ofClass (ContinuousMap.evalStarAlgHom ℂ ℂ x) (rotation t f) ≠
        PositiveContinuousLinearMap.ofClass (ContinuousMap.evalStarAlgHom ℂ ℂ x) f := by
  refine ⟨.ofAdd Real.pi, coordinate, fun h => ?_⟩
  simp [CharZero.neg_eq_self_iff] at h

/-- *KMS states of the rotation action.* A state of $`C(S^1, \mathbb{C})` is a β-KMS state of the
rotation action exactly when $`\beta = 0`: every state is tracial, and there are no β-KMS states for
$`\beta \ne 0`. -/
theorem isKMSState_rotation_iff {β : ℝ} {ω : C(Circle, ℂ) →P[ℂ] ℂ} :
    rotation.IsKMSState β ω ↔ β = 0 ∧ ‖(ω : C(Circle, ℂ) →L[ℂ] ℂ)‖ = 1 := by
  refine ⟨fun hω => ⟨?_, hω.norm_eq_one⟩, fun ⟨hβ, h⟩ => hβ ▸ isKMSState_zero_iff_of_comm.mpr h⟩
  have hω1 : ω 1 = 1 := by
    rw [← PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one, hω.norm_eq_one, ofReal_one]
  have key := hω.apply_mul_entireExtension_mul_I (star coordinate)
    (isEntireAnalytic_of_apply_eq_exp_smul rotation_coordinate)
  rw [entireExtension_eq_exp_smul rotation_coordinate] at key
  -- `u⋆ u = u u⋆ = 1` and `ω 1 = 1` reduce `key` to `exp (-i (iβ)) = 1`
  simp only [mul_smul_comm, star_coordinate_mul, coordinate_mul_star, map_smul, hω1,
    smul_eq_mul, mul_one] at key
  -- `-i (iβ) = β`
  have hexp : (Real.exp β : ℂ) = 1 := by
    rwa [show -I * (β * I) = β by linear_combination (-(β : ℂ)) * I_sq, ← ofReal_exp] at key
  exact Real.exp_eq_one_iff β |>.mp (mod_cast hexp)

end TauCeti.CStarAction
