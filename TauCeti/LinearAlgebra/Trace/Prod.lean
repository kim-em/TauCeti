/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# Traces of endomorphisms of a product

The trace of an endomorphism $`F` of $`A \times C` is the sum of the traces of its two diagonal
blocks $`\operatorname{fst} \circ F \circ \operatorname{inl}` and
$`\operatorname{snd} \circ F \circ \operatorname{inr}`; the off-diagonal blocks do not contribute.

An endomorphism $`F` of $`A \times C` that preserves the first summand, acting there as
$`\mathit{fA}`, and covers $`\mathit{fC}` on the second is _block upper triangular_: its only
off-diagonal block is the $`C \to A` map $`\operatorname{fst} \circ F \circ \operatorname{inr}`.
This file records that normal form and the resulting trace identity.

## Main results

* {forward}`LinearMap.trace_prod` — the trace of an endomorphism of $`A \times C` is the sum of the
  traces of its diagonal blocks.
* {forward}`LinearMap.eq_prodMap_add_inl_comp_snd` — the block upper triangular normal form, over an
  arbitrary semiring.
* {forward}`LinearMap.trace_prodMap_add_inl_comp_snd` — the trace of a block upper triangular
  endomorphism is the sum of the traces of its diagonal blocks.

The trace identities need free finite modules over a commutative ring, since that is what Mathlib's
{name}`LinearMap.trace_comp_comm'` requires; the normal form itself needs neither commutativity,
finiteness, nor additive inverses.
-/

public section

namespace LinearMap

/-- An endomorphism of $`A \times C` that preserves the first summand, acting there as {lean}`fA`,
and covers {lean}`fC` on the second, is block upper triangular: its only off-diagonal block is
$`C \to A`. -/
theorem eq_prodMap_add_inl_comp_snd {R A C : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid C] [Module R C]
    {fA : A →ₗ[R] A} {fC : C →ₗ[R] C} (F : (A × C) →ₗ[R] A × C)
    (hinl : F ∘ₗ inl R A C = inl R A C ∘ₗ fA)
    (hsnd : snd R A C ∘ₗ F = fC ∘ₗ snd R A C) :
    F = prodMap fA fC + inl R A C ∘ₗ (fst R A C ∘ₗ F ∘ₗ inr R A C) ∘ₗ snd R A C := by
  have hinl' (a : A) : F (a, 0) = (fA a, 0) := by simpa using congr($hinl a)
  have hsnd' (x : A × C) : (F x).2 = fC x.2 := by simpa using congr($hsnd x)
  ext <;> simp [Prod.mk_zero_zero, hinl', hsnd']

/-- The trace of an endomorphism of $`A \times C` is the sum of the traces of its diagonal blocks
$`\operatorname{fst} \circ F \circ \operatorname{inl}` and
$`\operatorname{snd} \circ F \circ \operatorname{inr}`; the off-diagonal blocks do not contribute.
-/
theorem trace_prod {R A C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    [AddCommGroup C] [Module R C] [Module.Free R C] [Module.Finite R C]
    (F : (A × C) →ₗ[R] A × C) :
    trace R (A × C) F
      = trace R A (fst R A C ∘ₗ F ∘ₗ inl R A C) + trace R C (snd R A C ∘ₗ F ∘ₗ inr R A C) := by
  -- Split `F = F ∘ (inl ∘ fst + inr ∘ snd)` and cycle each summand.
  have hF : F = (F ∘ₗ inl R A C) ∘ₗ fst R A C + (F ∘ₗ inr R A C) ∘ₗ snd R A C := by
    ext <;> simp [Prod.mk_zero_zero]
  conv_lhs => rw [hF]
  rw [map_add, trace_comp_comm' (F ∘ₗ inl R A C), trace_comp_comm' (F ∘ₗ inr R A C)]

/-- The trace of a block upper triangular endomorphism of $`A \times C` is the sum of the traces of
its diagonal blocks {lean}`fA` and {lean}`fC`; the off-diagonal block $`u : C \to A` does not
contribute. -/
theorem trace_prodMap_add_inl_comp_snd {R A C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    [AddCommGroup C] [Module R C] [Module.Free R C] [Module.Finite R C]
    (fA : A →ₗ[R] A) (fC : C →ₗ[R] C) (u : C →ₗ[R] A) :
    trace R (A × C) (prodMap fA fC + inl R A C ∘ₗ u ∘ₗ snd R A C)
      = trace R A fA + trace R C fC := by
  rw [trace_prod]
  congr 2 <;> ext <;> simp

end LinearMap
