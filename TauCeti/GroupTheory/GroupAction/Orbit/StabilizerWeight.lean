/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.BigOperators.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabiliser weights and equivariant orbit weights

Let a finite group $`G` act on a type $`X` and let $`c` be an element of an additive commutative
monoid $`A`. A _stabiliser weight_ is a function $`u : X \to A` whose translates add up to $`c`,
that is $`\sum_{g \in G} u (g \cdot x) = c` for every $`x`. The sum $`\sum_g u (g \cdot x)` is
$`|\operatorname{Stab}(x)|` times the sum of $`u` over the orbit of $`x`
({name}`TauCeti.MulAction.sum_smul_eq_natCard_stabilizer_nsmul`). Hence a stabiliser weight exists
exactly when $`c` is a multiple $`|\operatorname{Stab}(x)| \cdot w` for every $`x`. For the
converse, choose such a $`w` on each orbit and place it at the chosen representative of the orbit.
No finiteness of $`X` is needed. For $`A = \mathbb{N}` the condition is that every stabiliser order
divides $`c`.

Multiplication by a stabiliser weight is an operator on functions on $`X` whose conjugates under the
translation action add up to $`c`; see
{name (scope := "TauCeti.RepresentationTheory.FunLeft")}`Representation.sum_funLeft_inv_comp_piMap_comp_funLeft`.

More generally, for an arbitrary (not necessarily finite) group $`K` acting on $`X` together with
homomorphisms $`\pi` from $`K` to $`Q` and $`\psi : \Delta \to Q` from a finite group $`\Delta`,
{forward}`MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd` constructs a
$`\Delta`-indexed equivariant weight $`u : X \to \Delta \to \mathbb{N}` summing to $`c` over
$`\Delta` and satisfying the $`\pi`/$`\psi`-twisted equivariance $`u (y^{-1} \cdot x) 1 = u x d`
whenever $`\pi y = \psi d^{-1}`, under the pointwise divisibility condition
$`|\psi^{-1}(\pi(\operatorname{Stab}_K(x)))| \mid c`. This feeds the Higman averaging operator on
coinduced representations in {module -checked}`TauCeti.RepresentationTheory.Coinduced.Higman`.

## Main results

* {forward}`TauCeti.MulAction.exists_sum_smul_eq_iff`: a weight $`u : X \to A` with
  $`\sum_g u (g \cdot x) = c` for every $`x` exists if and only if $`c` is a multiple
  $`|\operatorname{Stab}(x)| \cdot w` for every $`x`.
* {forward}`TauCeti.MulAction.exists_sum_smul_eq_iff_natCard_stabilizer_dvd`: for $`A = \mathbb{N}`,
  such a weight exists if and only if every stabiliser order divides $`c`.
* {forward}`MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd`: given homomorphisms $`\pi`
  from $`K` to $`Q` and $`\psi` from $`\Delta` to $`Q` with $`\Delta` finite and $`K` acting on
  $`X`, existence of an equivariant $`\mathbb{N}`-valued weight $`u : X \to \Delta \to \mathbb{N}`
  summing to $`c` over $`\Delta` under the pointwise divisibility hypothesis
  $`|\psi^{-1}(\pi(\operatorname{Stab}_K(q)))| \mid c`.

## Provenance

The finite-group weight follows the lemma New.Patching.exists_orbit_weight of
[grh-lean](https://github.com/lsernau/grh-lean) ({url}`https://github.com/lsernau/grh-lean`, Apache
2.0, Copyright 2026 Anthropic, PBC), and the $`\Delta`-indexed equivariant weight
{forward}`MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd` is adapted and generalized
from the lemma New.Patching.BaseLevel.exists_orbit_weight in
[grh/src/Lib/GaloisRep/TaylorWiles.lean][TaylorWiles] of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[TaylorWiles]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/TaylorWiles.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti.MulAction

open _root_.MulAction

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- If {lean}`c` is a multiple $`|\operatorname{Stab}(x)| \cdot w` for every $`x`, some
$`u : X \to A` satisfies $`\sum_g u (g \cdot x) = c` for every $`x`. -/
theorem exists_sum_smul_eq_of_forall_exists_nsmul_eq {A : Type*} [AddCommMonoid A] {c : A}
    (hc : ∀ x : X, ∃ w : A, Nat.card (stabilizer G x) • w = c) :
    ∃ u : X → A, ∀ x, ∑ g : G, u (g • x) = c := by
  classical
  choose w hw using hc
  -- `u` is `w q.out` at the chosen representative `q.out` of each orbit `q` and `0` elsewhere.
  let W : orbitRel.Quotient G X → A := fun q ↦ w q.out
  let u : X → A := fun y ↦
    if y = (Quotient.mk (orbitRel G X) y).out then W (Quotient.mk (orbitRel G X) y) else 0
  refine ⟨u, fun x ↦ (sum_smul_eq_natCard_stabilizer_nsmul u x).trans ?_⟩
  have hout : orbitRel G X (Quotient.mk (orbitRel G X) x).out x := Quotient.mk_out x
  have hsum : ∑ᶠ y ∈ orbit G x, u y = W (Quotient.mk (orbitRel G X) x) :=
    finsum_mem_ite_eq_out_eq W (fun y hy ↦ Quotient.sound (orbitRel_apply.mpr hy))
      (orbitRel_apply.mp hout)
  rw [hsum, ← TauCeti.card_stabilizer_of_orbitRel hout]
  exact hw _

/-- A weight $`u : X \to A` with $`\sum_g u (g \cdot x) = c` for every $`x` exists if and only if
{lean}`c` is a multiple $`|\operatorname{Stab}(x)| \cdot w` for every $`x`. -/
theorem exists_sum_smul_eq_iff {A : Type*} [AddCommMonoid A] {c : A} :
    (∃ u : X → A, ∀ x, ∑ g : G, u (g • x) = c) ↔
      ∀ x : X, ∃ w : A, Nat.card (stabilizer G x) • w = c :=
  ⟨fun ⟨u, hu⟩ x ↦ ⟨_, (sum_smul_eq_natCard_stabilizer_nsmul u x).symm.trans (hu x)⟩,
    exists_sum_smul_eq_of_forall_exists_nsmul_eq⟩

/-- A weight $`u : X \to \mathbb{N}` with $`\sum_g u (g \cdot x) = c` for every $`x` exists if and
only if every stabiliser order divides {lean}`c`. -/
theorem exists_sum_smul_eq_iff_natCard_stabilizer_dvd {c : ℕ} :
    (∃ u : X → ℕ, ∀ x, ∑ g : G, u (g • x) = c) ↔ ∀ x : X, Nat.card (stabilizer G x) ∣ c :=
  exists_sum_smul_eq_iff.trans <| forall_congr' fun _ ↦
    ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩⟩

end TauCeti.MulAction

namespace MonoidHom

open MulAction Subgroup

/-- If {lean}`K` acts on {lean}`X`, {lean}`π : K →* Q` and {lean}`ψ : Δ →* Q` are homomorphisms with
{lean}`Δ` finite, and {lean}`c` is divisible by
{lean}`fun q : X => Nat.card (((stabilizer K q).map π).comap ψ)` at $`q` for every $`q : X`, then
there is an $`\mathbb{N}`-valued weight $`u : X \to \Delta \to \mathbb{N}` satisfying
$`u (y^{-1} \cdot q) 1 = u q d` whenever $`\pi y = \psi d^{-1}` and
$`\sum_{d \in \Delta} u(q, d) = c` for every $`q : X`. -/
theorem exists_sum_eq_of_natCard_comap_map_stabilizer_dvd {K Q Δ X : Type*} [Group K] [Group Q]
    [Group Δ] [Fintype Δ] [MulAction K X] (π : K →* Q) {ψ : Δ →* Q} {c : ℕ}
    (h_dvd : ∀ q : X, Nat.card (((stabilizer K q).map π).comap ψ) ∣ c) :
    ∃ u : X → Δ → ℕ,
      (∀ (q : X) (y : K) (d : Δ), π y = ψ d⁻¹ → u (y⁻¹ • q) 1 = u q d) ∧
      ∀ q : X, ∑ d : Δ, u q d = c := by
  classical
  have h_out : ∀ a : X, ∃ x : ψ.range.comap π,
      x • a = Quotient.out (Quotient.mk (orbitRel (ψ.range.comap π) X) a) := fun a ↦
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.mk_out (s := orbitRel (ψ.range.comap π) X) a))
  choose x hx using h_out
  let A (q : X) : Subgroup Q := (stabilizer K ((x q).val • q)).map π
  refine ⟨fun q d ↦ if π (x q).val / ψ d ∈ A q then c / Nat.card ((A q).comap ψ) else 0,
    fun q y d hy ↦ ?_, fun q ↦ ?_⟩
  · have h_point : (x (y⁻¹ • q)).val • y⁻¹ • q = (x q).val • q := by
      simp only [← Subgroup.smul_def, hx]
      have hy_mem : y ∈ ψ.range.comap π := ⟨d⁻¹, hy.symm⟩
      refine congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.mpr ?_))
      exact MulAction.mem_orbit_iff.mpr
        ⟨(⟨y, hy_mem⟩ : ψ.range.comap π)⁻¹, by simp [Subgroup.smul_def]⟩
    have hA : A (y⁻¹ • q) = A q := by
      simp only [A, h_point]
    have h_stab : (x (y⁻¹ • q)).val * y⁻¹ / (x q).val ∈ stabilizer K ((x q).val • q) := by
      simp [mul_smul, h_point, division_def]
    have h_mem : π ((x (y⁻¹ • q)).val * y⁻¹ / (x q).val) ∈ A q := mem_map_of_mem π h_stab
    have h_eq : π ((x (y⁻¹ • q)).val * y⁻¹ / (x q).val) * (π (x q).val / ψ d) =
        π (x (y⁻¹ • q)).val / ψ 1 := by
      simp [hy, div_eq_mul_inv, mul_assoc]
    have h_iff : π (x (y⁻¹ • q)).val / ψ 1 ∈ A (y⁻¹ • q) ↔ π (x q).val / ψ d ∈ A q := by
      rw [hA, ← h_eq, mul_mem_cancel_left h_mem]
    simp_rw [h_iff, hA]
  · have h_dvd' : Nat.card ((A q).comap ψ) ∣ c := h_dvd ((x q).val • q)
    obtain ⟨k, hk⟩ : ∃ k : Δ, ψ k = π (x q).val := (x q).property
    have h_cond (d : Δ) :
        π (x q).val / ψ ((Equiv.divLeft k).symm d) ∈ A q ↔ d ∈ (A q).comap ψ := by
      simp [← hk]
    rw [← (Equiv.divLeft k).symm.sum_comp]
    simp_rw [h_cond]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have h_card : (Finset.univ.filter fun d : Δ ↦ d ∈ (A q).comap ψ).card =
        Nat.card ((A q).comap ψ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h_card]
    exact Nat.mul_div_cancel' h_dvd'

end MonoidHom
