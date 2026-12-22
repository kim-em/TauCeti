/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Intertwining weight transfer and semilinear composition for linear maps

This file provides two general linear-algebra building blocks:

* *Eigenvalue transfer across intertwining maps*: if an injective $`K`-linear map $`J` from $`M` to
  $`T` and a $`k`-linear map $`B` from $`H` to $`T` intertwine an operator $`A : M \to M` with
  $`\tau_H : H \to H` via $`\tau : T \to T` at $`v` and $`\xi` with $`J v = B \xi`, then
  $`\tau_H(\xi) = c \cdot \xi` transfers to $`A(v) = \operatorname{algebraMap}(k, K, c) \cdot v`
  ({forward}`LinearMap.apply_eq_smul_of_injective_intertwine`). When $`J` is bijective, a family of
  operators $`A : G \to M \to M` yields a unique lift $`v` with $`J v = B \xi` and
  $`A(g, v) = \operatorname{algebraMap}(k, K, c(g)) \cdot v`
  ({forward}`LinearMap.existsUnique_apply_eq_smul_of_bijective_intertwine`).
* *Semilinear composition through a comparison equivalence*: given $`J` from $`M` to $`T`, a
  $`k`-linear equivalence $`B` from $`H` to $`T`, a $`k`-linear map $`r` from $`H` to $`P`, and a
  ring homomorphism $`\varepsilon` from $`R_0` to $`k` compatible with the scalar actions on $`K`,
  the composite $`r \circ B^{-1} \circ J` is $`\varepsilon`-semilinear
  ({forward}`LinearMap.semilinearCompSymm`, {forward}`LinearMap.semilinearCompSymm_apply`) and
  commutes with compatible pullbacks ({forward}`LinearMap.semilinearCompSymm_apply_eq`).

## Provenance

* Extracted from the abstract linear-algebra core of
  [New.Variety.exists\_hasHodgeTateWeight][PeriodMap-271] in grh-lean
  (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicComparison/HodgeTate/PeriodMap.lean][PeriodMap].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodMap]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/PeriodMap.lean
[PeriodMap-271]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/PeriodMap.lean#L271
-/

public section

namespace LinearMap

section WeightTransfer

variable {K k M T H : Type*}
  [Semiring K] [CommSemiring k] [Algebra k K]
  [AddCommMonoid M] [Module K M]
  [AddCommMonoid T] [Module K T] [Module k T] [IsScalarTower k K T]
  [AddCommMonoid H] [Module k H]

/-- If an injective {lean}`K`-linear map {lean}`J : M →ₗ[K] T` satisfies {lean}`J (A v) = τ (J v)`,
a {lean}`k`-linear map {lean}`B : H →ₗ[k] T` satisfies {lean}`B (τH ξ) = τ (B ξ)`,
{lean}`J v = B ξ`, and {lean}`τH ξ = c • ξ`, then {lean}`A v = algebraMap k K c • v`. -/
theorem apply_eq_smul_of_injective_intertwine (J : M →ₗ[K] T) (hJ_inj : Function.Injective J)
    (B : H →ₗ[k] T) (A : M → M) (τ : T → T) (τH : H → H) (c : k) (v : M) (ξ : H)
    (hJ_eq : J (A v) = τ (J v)) (hB_eq : B (τH ξ) = τ (B ξ))
    (hv : J v = B ξ) (hξ : τH ξ = c • ξ) :
    A v = algebraMap k K c • v := by
  apply hJ_inj
  rw [hJ_eq, hv, ← hB_eq, hξ, B.map_smul, ← hv, ← algebraMap_smul K c (J v), J.map_smul]

/-- For a bijective {lean}`K`-linear map {lean}`J : M →ₗ[K] T` intertwining a family
$`A : G \to M \to M` with $`\tau : G \to T \to T`, any $`\xi : H` satisfying
{lean}`∀ g, B (τH g ξ) = τ g (B ξ)` and {lean}`∀ g, τH g ξ = c g • ξ` lifts uniquely to $`v : M`
with $`J v = B \xi` and $`A(g, v) = \operatorname{algebraMap}(k, K, c(g)) \cdot v`. -/
theorem existsUnique_apply_eq_smul_of_bijective_intertwine {G : Type*}
    (J : M →ₗ[K] T) (hJ_bij : Function.Bijective J)
    (B : H →ₗ[k] T) (A : G → M → M) (τ : G → T → T) (τH : G → H → H) (c : G → k) (ξ : H)
    (hJ_eq : ∀ (g : G) (m : M), J (A g m) = τ g (J m))
    (hB_eq : ∀ g : G, B (τH g ξ) = τ g (B ξ))
    (hξ : ∀ g : G, τH g ξ = c g • ξ) :
    ∃! v : M, J v = B ξ ∧ ∀ g : G, A g v = algebraMap k K (c g) • v := by
  obtain ⟨v, hv⟩ := hJ_bij.surjective (B ξ)
  refine ⟨v, ⟨hv, fun g ↦ J.apply_eq_smul_of_injective_intertwine hJ_bij.injective B (A g) (τ g)
    (τH g) (c g) v ξ (hJ_eq g v) (hB_eq g) hv (hξ g)⟩, ?_⟩
  rintro w ⟨hw, -⟩
  exact hJ_bij.injective (hw.trans hv.symm)

end WeightTransfer

section SemilinearCompSymm

variable {R₀ K k M T H P : Type*}
  [CommSemiring R₀] [Semiring K] [Algebra R₀ K]
  [CommSemiring k] [Algebra k K]
  [AddCommMonoid M] [Module K M] [Module R₀ M] [IsScalarTower R₀ K M]
  [AddCommMonoid T] [Module K T] [Module k T] [IsScalarTower k K T]
  [AddCommMonoid H] [Module k H]
  [AddCommMonoid P] [Module k P]

/-- Given {lean}`J : M →ₗ[K] T`, {lean}`B : H ≃ₗ[k] T`, {lean}`r : H →ₗ[k] P`, and a ring
homomorphism {lean}`ε : R₀ →+* k` compatible with the algebras over {lean}`K`, the composite
$`r \circ B^{-1} \circ J` is {lean}`ε`-semilinear. -/
def semilinearCompSymm (J : M →ₗ[K] T) (B : H ≃ₗ[k] T) (r : H →ₗ[k] P)
    (ε : R₀ →+* k) (hε : ∀ z : R₀, algebraMap k K (ε z) = algebraMap R₀ K z) :
    M →ₛₗ[ε] P where
  toFun m := r (B.symm (J m))
  map_add' x y := by rw [J.map_add, B.symm.map_add, r.map_add]
  map_smul' z m := by
    rw [← algebraMap_smul K z m, J.map_smul, ← hε z, algebraMap_smul, B.symm.map_smul, r.map_smul]

@[simp]
theorem semilinearCompSymm_apply (J : M →ₗ[K] T) (B : H ≃ₗ[k] T) (r : H →ₗ[k] P)
    (ε : R₀ →+* k) (hε : ∀ z : R₀, algebraMap k K (ε z) = algebraMap R₀ K z) (m : M) :
    J.semilinearCompSymm B r ε hε m = r (B.symm (J m)) :=
  (rfl)

/-- Naturality of {name}`semilinearCompSymm`: if {lean}`J_Y v = B_Y ξ` and maps
$`u_M, u_T, u_H, u_P` intertwine $`(J_Y, J_W)`, $`(B_Y, B_W)`, and $`(r_Y, r_W)` at {lean}`v` and
{lean}`ξ`, then {lean}`semilinearCompSymm J_W B_W r_W ε hε (u_M v) = u_P (r_Y ξ)`. -/
theorem semilinearCompSymm_apply_eq {M_Y T_Y H_Y P_Y : Type*}
    (J_W : M →ₗ[K] T) (B_W : H ≃ₗ[k] T) (r_W : H →ₗ[k] P)
    (ε : R₀ →+* k) (hε : ∀ z : R₀, algebraMap k K (ε z) = algebraMap R₀ K z)
    (J_Y : M_Y → T_Y) (B_Y : H_Y → T_Y) (r_Y : H_Y → P_Y)
    (u_M : M_Y → M) (u_T : T_Y → T) (u_H : H_Y → H) (u_P : P_Y → P)
    (v : M_Y) (ξ : H_Y)
    (hv : J_Y v = B_Y ξ)
    (huJ : J_W (u_M v) = u_T (J_Y v))
    (huB : B_W (u_H ξ) = u_T (B_Y ξ))
    (hur : r_W (u_H ξ) = u_P (r_Y ξ)) :
    J_W.semilinearCompSymm B_W r_W ε hε (u_M v) = u_P (r_Y ξ) := by
  rw [semilinearCompSymm_apply, huJ, hv, ← huB, B_W.symm_apply_apply, hur]

end SemilinearCompSymm

end LinearMap
