/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RingTheory.Length
public import TauCeti.RepresentationTheory.Affine

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RingTheory.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine actions and evaluation length bounds for $`1`-cocycles

Let $`G` be a group acting distributively on an additive commutative group $`M`. Any $`1`-cocycle
$`c : G \to M` ({name}`groupCohomology.IsCocycle₁` of $`c`, i.e.,
$`c(g \cdot h) = g \cdot c(h) + c(g)`) defines a group homomorphism from $`G` to {name}`Equiv.Perm`
$`M` by the affine action $`m \mapsto g \cdot m + c g`
({forward}`groupCohomology.IsCocycle₁.affineAction`). Since $`0` maps to $`c(g)`, exponent and
vanishing properties of $`c` translate into properties of this permutation action:

* {forward}`groupCohomology.IsCocycle₁.affineAction_pow_mul_eq_one`: if $`g^m` acts trivially on
  $`M` and $`k` kills $`M`, then $`\operatorname{affineAction}_{hc}(g)^{m k} = 1`.
* {forward}`groupCohomology.IsCocycle₁.apply_eq_zero_of_affineAction_mem_zpowers`: if $`c(t) = 0`
  and
  $`\operatorname{affineAction}_{hc}(\gamma) \in \operatorname{zpowers}(\operatorname{affineAction}_{hc}(t))`,
  then $`c \gamma = 0`; in particular
  ({forward}`groupCohomology.IsCocycle₁.apply_eq_zero_of_mem_zpowers`) a cocycle vanishing at $`t`
  vanishes on {name}`Subgroup.zpowers` $`t`.

For a $`1`-cocycle vanishing at $`\gamma` and $`\varphi^{-1} \cdot \gamma \cdot \varphi`, $`\gamma`
fixes $`c \varphi` ({name}`groupCohomology.IsCocycle₁.smul_apply_eq_self_of_apply_eq_zero`, in
{module}`TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle`). Consequently, for an
$`R`-submodule $`Z \le (G \to M)` of $`1`-cocycles where vanishing at $`t` forces vanishing at
$`\gamma` and $`\varphi^{-1} \cdot \gamma \cdot \varphi` and vanishing at $`(t, \varphi)` forces
$`c = 0`, evaluating at $`t` and $`\varphi` yields
$`\operatorname{length}_R(Z) \le \operatorname{length}_R(M) + \operatorname{length}_R(\ker(\gamma - 1))`
({forward}`groupCohomology.IsCocycle₁.length_le_add_length_ker_sub_id`).

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean][TameSelmerCocycles]: the source's
affine-action definition, the source's lemma that cocycles vanishing at a tame generator vanish on
inertia, and the source's length bound for local cocycles, generalized to arbitrary
{name}`groupCohomology.IsCocycle₁` cocycles.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TameSelmerCocycles]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean
-/

public section

namespace groupCohomology.IsCocycle₁

section AffineAction

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] {c : G → M}

/-- *The affine action of a $`1`-cocycle.* For a $`1`-cocycle $`c : G \to M`, the homomorphism
{lean}`G →* Equiv.Perm M` sending $`g` to the permutation $`m \mapsto g \cdot m + c g`. It is the
permutation representation of {name}`Representation.affineMulAction` for the $`\mathbb{Z}`-linear
representation {lean}`Representation.ofDistribMulAction ℤ G M`. -/
def affineAction (hc : IsCocycle₁ c) : G →* Equiv.Perm M :=
  letI := (Representation.ofDistribMulAction ℤ G M).affineMulAction c
    fun g h ↦ by simpa using hc g h
  MulAction.toPermHom G M

@[simp]
theorem affineAction_apply (hc : IsCocycle₁ c) (g : G) (m : M) :
    hc.affineAction g m = g • m + c g := by
  simp [affineAction, Representation.affineMulAction_smul]

/-- The affine action of {lean}`g` sends $`0` to {lean}`c g`. Not a {tactic}`simp` lemma:
{name}`affineAction_apply` already simplifies the left-hand side to {lean}`c g`. -/
theorem affineAction_apply_zero (hc : IsCocycle₁ c) (g : G) :
    hc.affineAction g 0 = c g := by
  simp

/-- The affine action of {lean}`g` is the identity permutation if and only if {lean}`c g = 0` and
{lean}`g` acts trivially on {lean}`M`. -/
theorem affineAction_eq_one_iff (hc : IsCocycle₁ c) (g : G) :
    hc.affineAction g = 1 ↔ c g = 0 ∧ ∀ m : M, g • m = m := by
  refine ⟨fun h ↦ ?_, fun ⟨hc0, hact⟩ ↦ ?_⟩
  · have hc0 : c g = 0 := by simpa using congrArg (fun e : Equiv.Perm M ↦ e 0) h
    refine ⟨hc0, fun m ↦ ?_⟩
    simpa [hc0] using congrArg (fun e : Equiv.Perm M ↦ e m) h
  · ext m
    simp [hc0, hact]

/-- When {lean}`g` acts trivially on {lean}`M`, the {lean}`k`-th power of {lean}`hc.affineAction g`
translates by {lean}`k • c g`. -/
theorem affineAction_pow_apply_of_smul_eq_self (hc : IsCocycle₁ c) {g : G}
    (hg : ∀ m : M, g • m = m) (k : ℕ) (m : M) :
    (hc.affineAction g ^ k) m = m + k • c g := by
  have htrans : hc.affineAction g = Equiv.addRight (c g) := by
    ext x
    simp [hg]
  rw [htrans, Equiv.nsmul_addRight, Equiv.coe_addRight]

/-- If $`g^m` acts trivially on {lean}`M` and {lean}`k` kills {lean}`M`, then
{lean}`(hc.affineAction g) ^ (m * k) = 1`. -/
theorem affineAction_pow_mul_eq_one (hc : IsCocycle₁ c) {g : G} {m k : ℕ}
    (hg : ∀ x : M, g ^ m • x = x) (hk : ∀ x : M, k • x = 0) :
    hc.affineAction g ^ (m * k) = 1 := by
  rw [pow_mul, ← map_pow]
  ext x
  rw [hc.affineAction_pow_apply_of_smul_eq_self hg k x, hk, add_zero, Equiv.Perm.one_apply]

/-- If {lean}`c t = 0` and {lean}`hc.affineAction γ` lies in the cyclic subgroup generated by
{lean}`hc.affineAction t`, then {lean}`c γ = 0`. -/
theorem apply_eq_zero_of_affineAction_mem_zpowers (hc : IsCocycle₁ c) {t γ : G}
    (hγ : hc.affineAction γ ∈ Subgroup.zpowers (hc.affineAction t)) (ht : c t = 0) :
    c γ = 0 := by
  obtain ⟨k, hk⟩ := hγ
  have hfix : hc.affineAction t 0 = 0 := by simp [ht]
  rw [← hc.affineAction_apply_zero γ, ← hk, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix k]

/-- A $`1`-cocycle that vanishes at {lean}`t` vanishes on the cyclic subgroup generated by
{lean}`t`. -/
theorem apply_eq_zero_of_mem_zpowers (hc : IsCocycle₁ c) {t γ : G}
    (hγ : γ ∈ Subgroup.zpowers t) (ht : c t = 0) : c γ = 0 := by
  refine hc.apply_eq_zero_of_affineAction_mem_zpowers ?_ ht
  rw [← MonoidHom.map_zpowers]
  exact Subgroup.mem_map_of_mem _ hγ

end AffineAction

section LengthBound

/-- *Two-element evaluation length bound for $`1`-cocycles.* Let $`Z \le (G \to M)` be an
{lean}`R`-submodule of $`1`-cocycles for an {lean}`R`-linear action of {lean}`G` on {lean}`M`.
Suppose that for every $`c \in Z` with $`c(t) = 0`, we have $`c \gamma = 0`,
$`c(\varphi^{-1} \cdot \gamma \cdot \varphi) = 0`, and $`c \varphi = 0 \to c = 0`. Then the length
of {lean}`Z` is at most the length of {lean}`M` plus the length of $`\ker (\gamma - 1)` on
{lean}`M`. -/
theorem length_le_add_length_ker_sub_id {G R M : Type*} [Group G] [Ring R] [AddCommGroup M]
    [Module R M] [DistribSMul G M] [SMulCommClass G R M]
    {Z : Submodule R (G → M)} (hZ : ∀ c ∈ Z, IsCocycle₁ c) {t γ φ : G}
    (hγ : ∀ c ∈ Z, c t = 0 → c γ = 0)
    (hconj : ∀ c ∈ Z, c t = 0 → c (φ⁻¹ * γ * φ) = 0)
    (hdet : ∀ c ∈ Z, c t = 0 → c φ = 0 → c = 0) :
    Module.length R Z ≤
      Module.length R M +
        Module.length R (LinearMap.ker (DistribSMul.toLinearMap R M γ - LinearMap.id)) := by
  let evalT : Z →ₗ[R] M := (LinearMap.proj t).comp Z.subtype
  have hmem_ker (x : Z) : x ∈ LinearMap.ker evalT ↔ x.val t = 0 := by
    simp [evalT]
  have hrange : Module.length R (LinearMap.range evalT) ≤ Module.length R M :=
    Module.length_le_of_injective (LinearMap.range evalT).subtype Subtype.val_injective
  let evalF : LinearMap.ker evalT →ₗ[R]
      LinearMap.ker (DistribSMul.toLinearMap R M γ - LinearMap.id) :=
    { toFun x := ⟨x.val.val φ, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, DistribSMul.toLinearMap_apply,
          LinearMap.id_apply, sub_eq_zero]
        exact (hZ x.val.val x.val.property).smul_apply_eq_self_of_apply_eq_zero
          (hγ x.val.val x.val.property ((hmem_ker x.val).mp x.property))
          (hconj x.val.val x.val.property ((hmem_ker x.val).mp x.property))⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hevalF_apply (x : LinearMap.ker evalT) : (evalF x : M) = x.val.val φ := by
    simp [evalF]
  have hker : Module.length R (LinearMap.ker evalT) ≤
      Module.length R (LinearMap.ker (DistribSMul.toLinearMap R M γ - LinearMap.id)) :=
    Module.length_le_of_injective evalF fun x y hxy ↦ Subtype.ext <| Subtype.ext <| by
      have hsub : (x.val.val - y.val.val) ∈ Z := Z.sub_mem x.val.property y.val.property
      have hsub_t : (x.val.val - y.val.val) t = 0 := by
        simp [(hmem_ker x.val).mp x.property, (hmem_ker y.val).mp y.property]
      have hsub_φ : (x.val.val - y.val.val) φ = 0 := by
        rw [Pi.sub_apply, ← hevalF_apply, ← hevalF_apply, hxy, sub_self]
      exact sub_eq_zero.mp (hdet _ hsub hsub_t hsub_φ)
  rw [evalT.length_eq_length_ker_add_length_range, add_comm]
  exact add_le_add hrange hker

end LengthBound

end groupCohomology.IsCocycle₁
