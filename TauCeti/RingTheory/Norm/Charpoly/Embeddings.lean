/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraTower
import TauCeti.FieldTheory.Minpoly.SumAlgHom
import TauCeti.LinearAlgebra.End.MulGenerator
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of an element as a product over embeddings

Let $`L / K` be a finite separable field extension and $`E` an algebraically closed field over $`K`.
The characteristic polynomial of multiplication by $`x \in L` over $`K`, the polynomial
$`N_{L/K}(X - x)`, is $`\prod_\sigma (X - \sigma(x))`, the product running over the $`K`-embeddings
$`\sigma : L \to E` ({forward}`TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings`). Its constant
and subleading coefficients recover Mathlib's
{name (scope := "Mathlib.RingTheory.Norm.Transitivity")}`Algebra.norm_eq_prod_embeddings` and
{name (scope := "Mathlib.RingTheory.Trace.Basic")}`Algebra.trace_eq_sum_embeddings`.

As in Neukirch's proof, both sides are powers of the minimal polynomial of $`x`. The characteristic
polynomial is $`\operatorname{minpoly}_K(x)^{[L : K(x)]}`
({name}`TauCeti.charpoly_lmul_eq_minpoly_pow`). The embeddings of $`K(x)` send $`x` to the roots of
its minimal polynomial, each once, and each of them extends to $`[L : K(x)]` embeddings of $`L`
({name}`IntermediateField.prod_apply_embeddings_eq_finrank_pow`, in
{module}`TauCeti.FieldTheory.Minpoly.SumAlgHom`).

## Main results

* {forward}`TauCeti.Algebra.map_charpoly_lmul_eq_prod_embeddings`: the characteristic polynomial of
  multiplication by $`x` is $`\prod_{\sigma : L \to E} (X - \sigma x)`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, Proposition 2.6.
-/

public section

open Polynomial Module IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed E]

namespace TauCeti.Algebra

/-- *The characteristic polynomial as a product over embeddings* (Neukirch, I.2.6). For a finite
separable extension $`L / K` and $`x \in L`, the characteristic polynomial of multiplication by
{lean}`x` is $`\prod_\sigma (X - \sigma(x))` over the {lean}`K`-embeddings $`\sigma` of {lean}`L`
into an algebraically closed field: this is the polynomial $`N_{L/K}(X - x)`. -/
theorem map_charpoly_lmul_eq_prod_embeddings {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (x : L) :
    (Algebra.lmul K L x).charpoly.map (algebraMap K E) = ∏ σ : L →ₐ[K] E, (X - C (σ x)) := by
  have hx : IsIntegral K x := .of_finite K x
  -- the embeddings of `K(x)` send `x` to the roots of its minimal polynomial, each once
  have hmin : ∏ τ : K⟮x⟯ →ₐ[K] E, (X - C (τ (AdjoinSimple.gen K x))) =
      (minpoly K x).map (algebraMap K E) := by
    rw [TauCeti.prod_algHom_adjoin_apply_gen_eq_prod_map_aroots
      (Algebra.IsSeparable.isSeparable K x) fun e ↦ X - C e, aroots_def]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((minpoly.monic hx).map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hprod := IntermediateField.prod_apply_embeddings_eq_finrank_pow (E := E) K⟮x⟯
    (fun e ↦ X - C e) (AdjoinSimple.gen K x)
  rw [AdjoinSimple.coe_gen] at hprod
  rw [hprod, hmin, ← Polynomial.map_pow, charpoly_lmul_eq_minpoly_pow]

end TauCeti.Algebra
