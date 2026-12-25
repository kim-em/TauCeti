/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Chain.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Group-equivariant chains of lifts

Let $`G j` be monoids acting on the stages $`M j` by representations $`\rho j`, and let
$`G j \times G (j + 1)` act on the data $`S j` by representations $`\omega j`. Bilinear steps
$`b j`, each an $`R`-linear map from $`S j` to the $`R`-linear maps from $`M j` to $`M (j + 1)`, are
_equivariant_ if $`\rho (j + 1) g' \circ b j s = b j (\omega j (g, g') s) \circ \rho j g`, as for a
theta lift with its Weil action on data. Then the chain of lifts {name}`TauCeti.TensorChain.lift` of
$`b` is equivariant: moving the factor $`i` of a tensor by $`\omega i (a i, a (i + 1))` and the
starting vector by $`\rho 0 (a 0)` moves the value of the chain of length $`m` by $`\rho m (a m)`;
this is {name}`TauCeti.TensorChain.lift_intertwine` applied to the representations.

Let $`j < m`, let the steps up to $`j` be equivariant, let $`\omega i (z i, z (i + 1)) = 1` for all
$`i \le j`, and let the tensor be fixed by $`\omega j (1, z (j + 1))` acting on its factor $`j`
alone. Then the chain takes the same value at $`x` and at $`\rho 0 (z 0) x`
({forward}`TauCeti.TensorChain.lift_rep_apply_eq_of_map_eq`): an element of the first monoid can be
moved through the chain to a stage where it fixes the data. No inverses are needed, since
$`\omega(j, (z(j), 1)) \cdot \omega(j, (1, z(j + 1))) = 1`.

## Main results

* {forward}`TauCeti.TensorChain.lift_rep_apply_eq_of_map_eq`: moving an element to the source of the
  chain.

## Provenance

Adapted from the source's lemma on the lift of kernel lifts under the Weil action and
the source's lemma on the lift under the algebraic form representation in
[grh/src/New/UpperBound/Objects/LiftChains.lean][LiftChains] of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic PBC). There the steps are the lifts of theta kernels between
algebraic modular forms on definite unitary groups, with the right translation and the Weil action;
here they are any equivariant bilinear steps.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean

[LiftChains]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section

open scoped TensorProduct

namespace TauCeti.TensorChain

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
  (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))

section Monoid

variable {G : ℕ → Type*} [∀ j, Monoid (G j)] (ρ : ∀ j : ℕ, Representation R (G j) (M j))
  (ω : ∀ j : ℕ, Representation R (G j × G (j + 1)) (S j))

/-- *Moving an element to the source of a chain.* Let $`j < m`, let the steps $`b i` with $`i \le j`
intertwine $`\omega i` and {lean}`ρ`, and let $`z i \in G i` with $`\omega i (z i, z (i + 1)) = 1`
for every $`i \le j`. If {lean}`ω j (1, z (j + 1))`, acting alone on the factor {lean}`j`, fixes the
tensor {lean}`t`, then the chain of length {lean}`m` with data {lean}`t` takes the same value at
{lean}`ρ 0 (z 0) x` and at {lean}`x`. -/
theorem lift_rep_apply_eq_of_map_eq {m j : ℕ} (hj : j < m)
    (hb : ∀ i ≤ j, ∀ (g : G i) (g' : G (i + 1)) (s : S i),
      ρ (i + 1) g' ∘ₗ b i s = b i (ω i (g, g') s) ∘ₗ ρ i g)
    {z : ∀ i : ℕ, G i} (hz : ∀ i ≤ j, ω i (z i, z (i + 1)) = 1)
    {t : ⨂[R] i : Fin m, S i}
    (h_fix : PiTensorProduct.map
      (fun i : Fin m ↦ if (i : ℕ) = j then ω i (1, z (i + 1)) else LinearMap.id) t = t)
    (x : M 0) :
    lift b (ρ 0 (z 0) x) m t = lift b x m t := by
  -- `ω j (z j, 1) * ω j (1, z (j + 1)) = ω j (z j, z (j + 1)) = 1`, so `ω j (z j, 1)` on the
  -- factor `j` also fixes `t`.
  have h_fix' : PiTensorProduct.map
      (fun i : Fin m ↦ if (i : ℕ) = j then ω i (z i, 1) else LinearMap.id) t = t := by
    have h_one : (fun i : Fin m ↦
        (if (i : ℕ) = j then ω i (z i, 1) else LinearMap.id) ∘ₗ
          (if (i : ℕ) = j then ω i (1, z (i + 1)) else LinearMap.id)) = fun _ ↦ LinearMap.id := by
      funext i
      split_ifs with h
      · rw [← Module.End.mul_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul,
          hz i h.le, Module.End.one_eq_id]
      · rfl
    have h := congrArg (PiTensorProduct.map
      (fun i : Fin m ↦ if (i : ℕ) = j then ω i (z i, 1) else LinearMap.id)) h_fix
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, h_one, PiTensorProduct.map_id,
      LinearMap.id_apply] at h
    exact h.symm
  -- Move the tuple `a` that is `z i` up to stage `j` and `1` after it through the chain.
  set a : ∀ i : ℕ, G i := fun i ↦ if i ≤ j then z i else 1 with ha
  have h_int (i : Fin m) (s : S i) :
      ρ (i + 1) (a (i + 1)) ∘ₗ b i s = b i (ω i (a i, a (i + 1)) s) ∘ₗ ρ i (a i) := by
    by_cases hi : (i : ℕ) ≤ j
    · exact hb i hi _ _ s
    · -- after stage `j` every action is trivial
      simp only [ha, hi, (Nat.lt_succ_of_lt (not_le.1 hi)).not_ge, ↓reduceIte, Prod.mk_one_one,
        map_one, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_apply]
  have h_factors : (fun i : Fin m ↦ ω i (a i, a (i + 1))) =
      fun i : Fin m ↦ if (i : ℕ) = j then ω i (z i, 1) else LinearMap.id := by
    funext i
    rcases lt_trichotomy (i : ℕ) j with h_lt | h_eq | h_gt
    · simp only [ha, h_lt.le, Nat.succ_le_of_lt h_lt, h_lt.ne, ↓reduceIte, hz i h_lt.le,
        Module.End.one_eq_id]
    · simp only [ha, h_eq, le_refl, Nat.not_succ_le_self, ↓reduceIte]
    · simp only [ha, h_gt.not_ge, (Nat.lt_succ_of_lt h_gt).not_ge, h_gt.ne', ↓reduceIte,
        Prod.mk_one_one, map_one, Module.End.one_eq_id]
  have h_eq := (lift_intertwine b b (fun i ↦ ω i (a i, a (i + 1))) (fun j ↦ ρ j (a j)) x m
    h_int t).symm
  rw [h_factors, h_fix'] at h_eq
  -- `a 0 = z 0` and `a m = 1`, since `0 ≤ j < m`
  have h0 : a 0 = z 0 := by simp only [ha, Nat.zero_le, ↓reduceIte]
  have hm : a m = 1 := by simp only [ha, hj.not_ge, ↓reduceIte]
  rw [h0, hm, map_one, one_apply_eq_self] at h_eq
  exact h_eq

end Monoid

end TauCeti.TensorChain
