/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-dimensionality of a space of linear maps

For vector spaces $`M` and $`N` over a field, the space of $`K`-linear maps from $`M` to $`N` is
finite-dimensional when $`M` and $`N` are (Mathlib's instance {name}`Module.Finite.linearMap`).
Conversely, if $`M` and $`N` are nonzero and the space of $`K`-linear maps from $`M` to $`N` is
finite-dimensional, then so are $`M` and $`N`: a nonzero functional $`\varphi` on $`M` embeds $`N`
into the space of $`K`-linear maps from $`M` to $`N` by $`y \mapsto \varphi(\cdot) y`, and a nonzero
vector $`y_0` of $`N` embeds the dual of $`M` by $`\psi \mapsto \psi(\cdot) y_0`, whose finiteness
gives that of $`M` ({name}`Module.finite_dual_iff`).

## Main results

* {forward}`Module.finite_linearMap_of_finrank_ne_zero_imp_finite`: a finite source and target
  finiteness conditional on nonzero source finrank make the space of linear maps finite-dimensional.
* {forward}`Module.finite_linearMap_iff`: for nonzero $`M` and $`N`, the space of $`K`-linear maps
  from $`M` to $`N` is finite-dimensional if and only if $`M` and $`N` are.
-/

public section

namespace Module

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- A finite source and target finiteness on nonzero source finrank make the space of linear
maps finite-dimensional. The target may be arbitrary when the source is zero. -/
theorem finite_linearMap_of_finrank_ne_zero_imp_finite [Module.Finite K M]
    (hN : Module.finrank K M ≠ 0 → Module.Finite K N) : Module.Finite K (M →ₗ[K] N) := by
  by_cases hM : Module.finrank K M = 0
  · have : Subsingleton M := Module.finrank_zero_iff.mp hM
    infer_instance
  · have := hN hM
    infer_instance

/-- *A space of linear maps between nonzero spaces is finite-dimensional exactly when both spaces
are.* The nontriviality hypotheses are needed: the space of $`K`-linear maps from $`M` to the zero
space and the space of $`K`-linear maps from the zero space to $`N` are zero whatever {lean}`M` and
{lean}`N` are. -/
theorem finite_linearMap_iff [Nontrivial M] [Nontrivial N] :
    Module.Finite K (M →ₗ[K] N) ↔ Module.Finite K M ∧ Module.Finite K N := by
  refine ⟨fun _ => ?_, fun ⟨_, _⟩ => inferInstance⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_ne_zero K hx
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : N)
  -- `ψ ↦ ψ(·) y₀` embeds the dual of `M`, and `y ↦ φ(·) y` embeds `N`.
  have hdual : Module.Finite K (Dual K M) :=
    Module.Finite.of_injective (LinearMap.smulRightₗ.flip y₀) fun ψ ψ' h =>
      LinearMap.ext fun x' => smul_left_injective K hy₀ <| by
        simpa only [LinearMap.flip_apply, LinearMap.smulRightₗ_apply,
          LinearMap.smulRight_apply] using LinearMap.congr_fun h x'
  refine ⟨finite_dual_iff K |>.mp hdual,
    Module.Finite.of_injective (LinearMap.smulRightₗ φ) fun y y' h => ?_⟩
  have hx' := LinearMap.congr_fun h x
  simp only [LinearMap.smulRightₗ_apply, LinearMap.smulRight_apply] at hx'
  exact smul_right_injective N hφ hx'

end Module
