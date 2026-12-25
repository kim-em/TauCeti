/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.DirectSum.Module
import TauCeti.Algebra.DirectSum.Sigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite powers of direct sums

Transports a direct-sum decomposition $`M \simeq_{A} \bigoplus_{i \in s} F(i)` to a finite power
$`\iota \to M`, producing an $`A`-linear equivalence
$`(\iota \to M) \simeq_{A} \bigoplus_{p \in \Sigma_{\iota} s} F(p_2)` without requiring the summand
index type $`s` to be finite.

## Main definitions

* {forward}`LinearEquiv.piDirectSum`: given $`d \colon M \simeq_{A} \bigoplus_{i \in s} F(i)` with
  {forward_lean}`Fintype ι`, the $`A`-linear equivalence
  $`(\iota \to M) \simeq_{A} \bigoplus_{p \in \Sigma_{\iota} s} F(p_2)`.

## Main results

* {forward}`LinearEquiv.piDirectSum_apply`: componentwise evaluation of
  {forward}`LinearEquiv.piDirectSum`.
-/

public section

open scoped DirectSum

namespace LinearEquiv

/-- Transport a direct-sum decomposition {lean}`M ≃ₗ[A] ⨁ i : s, F i` to a finite power
$`\iota \to M`, identifying $`\iota \to M` with {lean}`⨁ p : (Σ _ : ι, s), F p.snd`. -/
noncomputable def piDirectSum {A M ι s : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] [Fintype ι]
    {F : s → Type*} [∀ i, AddCommMonoid (F i)] [∀ i, Module A (F i)]
    (d : M ≃ₗ[A] ⨁ i : s, F i) : (ι → M) ≃ₗ[A] ⨁ p : (Σ _ : ι, s), F p.snd :=
  letI := Classical.decEq ι
  (LinearEquiv.piCongrRight fun _ : ι ↦ d).trans <|
    (DirectSum.linearEquivFunOnFintype A ι fun _ : ι ↦ ⨁ i : s, F i).symm.trans
      (DirectSum.sigmaLcurryEquiv A (δ := fun (_ : ι) (x : s) ↦ F x)).symm

/-- Componentwise evaluation of {name}`LinearEquiv.piDirectSum`. -/
@[simp]
theorem piDirectSum_apply {A M ι s : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] [Fintype ι]
    {F : s → Type*} [∀ i, AddCommMonoid (F i)] [∀ i, Module A (F i)]
    (d : M ≃ₗ[A] ⨁ i : s, F i) (f : ι → M) (p : Σ _ : ι, s) :
    d.piDirectSum (ι := ι) f p = d (f p.fst) p.snd := by
  rcases p with ⟨i, j⟩
  simp [piDirectSum]

end LinearEquiv
