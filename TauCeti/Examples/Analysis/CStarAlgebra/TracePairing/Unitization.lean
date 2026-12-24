/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.TracePairing.Unitization
public import TauCeti.Examples.Analysis.CStarAlgebra.TracePairing.Basic

set_option doc.verso true

/-!
# Checks for the trace pairing with the nonunital $`K_0`-group

Take $`A = \mathbb{C}`, regarded as a nonunital C⋆-algebra, with the identity functional
$`\tau = id`, and its unitization $`\mathbb{C}^+`. The projection
{forward}`TauCeti.UnitizationTracePairingExample.e`, the matrix $`e = \operatorname{inr}(1)` has
scalar part $`0`, so $`[e]` lies in $`K_0(A)` and pairs to $`\tau(1) = 1`. The projection $`1 - e`
has scalar part $`1`, so $`[1 - e] - [1]` lies in $`K_0(A)` and pairs to $`\tau(-1) = -1`: the
scalar part of $`1 - e` is removed by the correction $`-[1]`, and omitting it would give
$`\tau^+(1 - e) = 0` instead.
-/

public section

open Matrix Algebra
open scoped ComplexOrder

namespace TauCeti.UnitizationTracePairingExample

open TracePairingExample

/-- The $`1 \times 1` matrix {lean}`(Unitization.inr 1 : Unitization ℂ ℂ)` over $`\mathbb{C}^+`. -/
noncomputable abbrev e : Matrix (Fin 1) (Fin 1) (Unitization ℂ ℂ) :=
  (1 : Matrix (Fin 1) (Fin 1) ℂ).map (Unitization.inrNonUnitalStarAlgHom ℂ ℂ)

theorem isStarProjection_e : IsStarProjection e :=
  (IsStarProjection.one _).matrix_map
    (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ ℂ))

theorem map_fst_e : e.map (fun x ↦ x.fst) = 0 :=
  Matrix.ext fun i j ↦ by simp

theorem map_fst_one_sub_e : (1 - e).map (fun x ↦ x.fst) = 1 :=
  Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp

/-- The class $`[\operatorname{inr}(1)]` of $`K_0(\mathbb{C})` pairs to $`1`. -/
theorem unitizationKZeroPairing_e :
    idTrace.unitizationKZeroPairing
        ⟨_, UnitizationKZero.of_mk_sub_inl_of_mk_mem isStarProjection_e (.zero _) map_fst_e⟩ =
      1 := by
  rw [PositiveTracialFunctional.unitizationKZeroPairing_of_mk_sub_inl_of_mk]
  simp

/-- The class $`[1 - \operatorname{inr}(1)] - [1]` of $`K_0(\mathbb{C})` pairs to $`-1`. -/
theorem unitizationKZeroPairing_one_sub_e :
    idTrace.unitizationKZeroPairing
        ⟨_, UnitizationKZero.of_mk_sub_inl_of_mk_mem isStarProjection_e.one_sub (.one _)
          map_fst_one_sub_e⟩ =
      -1 := by
  rw [PositiveTracialFunctional.unitizationKZeroPairing_of_mk_sub_inl_of_mk]
  simp

end TauCeti.UnitizationTracePairingExample
