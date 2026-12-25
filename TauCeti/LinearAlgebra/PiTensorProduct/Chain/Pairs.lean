/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Chain.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Pairs
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor-chain lifts and pair flattening

{name}`TauCeti.PiTensorProduct.ofPairsMap` flattens adjacent-pair tensor data from
$`\bigotimes_{R,\, i : \operatorname{Fin}(p)} \left(S(2 \cdot i) \otimes_{R} S(2 \cdot i + 1)\right)`
into $`\bigotimes_{R,\, k : \operatorname{Fin}(2 \cdot p)} S(k)`, and
{name}`TauCeti.TensorChain.liftInPairs` composes two adjacent bilinear steps $`b(2 \cdot i)` and
$`b(2 \cdot i + 1)` into a single bilinear step on $`S(2 \cdot i) \otimes_{R} S(2 \cdot i + 1)`.
This file shows that evaluating the tensor-chain lift {name}`TauCeti.TensorChain.lift` applied to
$`b`, $`x` and $`2 \cdot p` after flattening an arbitrary grouped tensor agrees with the lift
{name (full := TauCeti.TensorChain.lift)}`lift` applied to
{name (full := TauCeti.TensorChain.liftInPairs)}`liftInPairs` $`b`, $`x` and $`p` of the double
steps.

## Main results

* {forward}`TauCeti.TensorChain.lift_finSnocPair`: applying $`\operatorname{lift}(b, x)` to
  {name (full := TauCeti.PiTensorProduct.finSnocPair)}`finSnocPair` matches
  {name}`TauCeti.TensorChain.liftInPairs`.
* {forward}`TauCeti.TensorChain.lift_comp_ofPairsMap`,
  {forward}`TauCeti.TensorChain.lift_ofPairsMap_apply`: evaluating
  {name (full := TauCeti.TensorChain.lift)}`lift` applied to $`b`, $`x` and $`2 \cdot p` after
  flattening an arbitrary grouped tensor agrees with lifting the double steps
  $`\operatorname{liftInPairs}(b)`.

## Provenance

Adapted from grh-lean ([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026
Anthropic PBC), the source file grh/src/Lib/General/LinearAlgebra/TensorChains.lean (the source's
New.TensorChain and its API), rebuilt on Mathlib's {name}`PiTensorProduct` and generalized to
modules over an arbitrary commutative semiring $`R`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti.TensorChain

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]

/-- Applying {lean}`lift b x` to a double append $`\operatorname{finSnocPair}(R, S, p, \tau, r)`
equals applying the double step {lean}`liftInPairs b p τ` to {lean}`lift b x (2 * p) r`. -/
@[simp]
theorem lift_finSnocPair (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (p : ℕ)
    (τ : S (2 * p) ⊗[R] S (2 * p + 1)) (r : ⨂[R] k : Fin (2 * p), S k) :
    lift b x (2 * (p + 1)) (TauCeti.PiTensorProduct.finSnocPair R S p τ r) =
      liftInPairs b p τ (lift b x (2 * p) r) := by
  induction τ with
  | tmul s s' =>
    -- `2 * (p + 1)` is definitionally `(2 * p + 1) + 1`.
    simp only [TauCeti.PiTensorProduct.finSnocPair_tmul, liftInPairs_tmul, LinearMap.comp_apply]
    change lift b x (2 * p + 1 + 1) _ = _
    rw [lift_finSnoc, lift_finSnoc]
  | add τ₁ τ₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- Evaluating {lean}`lift b x (2 * p)` after flattening along $`\operatorname{ofPairsMap}(R, S, p)`
equals lifting the double steps {lean}`liftInPairs b` directly on
{lean}`⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))`. -/
theorem lift_comp_ofPairsMap (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (p : ℕ) :
    lift b x (2 * p) ∘ₗ TauCeti.PiTensorProduct.ofPairsMap R S p =
      lift (S := fun i ↦ S (2 * i) ⊗[R] S (2 * i + 1)) (M := fun i ↦ M (2 * i))
        (liftInPairs b) x p := by
  induction p with
  | zero =>
    apply PiTensorProduct.ext; ext τ
    -- `2 * 0` is definitionally `0`.
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      TauCeti.PiTensorProduct.ofPairsMap_zero_tprod, lift_tprod,
      TauCeti.MultilinearMap.compUpTo_zero, LinearMap.id_apply]
    exact LinearMap.congr_fun (TauCeti.MultilinearMap.compUpTo_zero b _) x
  | succ p ih =>
    apply PiTensorProduct.ext; ext τ
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      TauCeti.PiTensorProduct.ofPairsMap_succ_tprod, lift_finSnocPair, lift_tprod,
      TauCeti.MultilinearMap.compUpTo_succ, Fin.init_def]
    have hprev := LinearMap.congr_fun ih (PiTensorProduct.tprod R fun i : Fin p ↦ τ i.castSucc)
    simp only [LinearMap.comp_apply, lift_tprod] at hprev
    rw [hprev]

/-- Pointwise form of {name}`lift_comp_ofPairsMap`: evaluating {lean}`lift b x (2 * p)` on
$`\operatorname{ofPairsMap}(R, S, p, z)` equals lifting the double steps {lean}`liftInPairs b` on
{lean}`z`. -/
@[simp]
theorem lift_ofPairsMap_apply (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (x : M 0) (p : ℕ)
    (z : ⨂[R] i : Fin p, (S (2 * i) ⊗[R] S (2 * i + 1))) :
    lift b x (2 * p) (TauCeti.PiTensorProduct.ofPairsMap R S p z) =
      lift (S := fun i ↦ S (2 * i) ⊗[R] S (2 * i + 1)) (M := fun i ↦ M (2 * i))
        (liftInPairs b) x p z :=
  LinearMap.congr_fun (lift_comp_ofPairsMap b x p) z

end TauCeti.TensorChain
