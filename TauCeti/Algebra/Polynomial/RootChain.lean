/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Geometric root chains of polynomials

This file defines the predicate {forward}`Polynomial.HasRootChain`, asserting that a scaled
polynomial $`P(dX)` factors as a geometric chain
$`\left(\prod_{i \in \operatorname{range}(t)} (X - C(q^i))\right) \cdot S` whose cofactor $`S`
divides a bounding polynomial $`e`, and proves its basic algebraic properties over any commutative
ring.

## Main declarations

* {forward}`Polynomial.HasRootChain`: $`P(dX)` factors as
  $`\left(\prod_{i < t} (X - q^i)\right) \cdot S` with $`S \mid e`.
* {forward}`Polynomial.hasRootChain_iff`: characterization lemma for
  {forward}`Polynomial.HasRootChain`.
* {forward}`Polynomial.HasRootChain.of_dvd`: monotonicity in the bounding polynomial $`e`.
* {forward}`Polynomial.HasRootChain.zero_iff`: a length-$`0` root chain is equivalent to
  $`P(dX) \mid e`.
* {forward}`Polynomial.HasRootChain.isRoot`: every $`d \cdot q^i` ($`i < t`) is a root of $`P`.
* {forward}`Polynomial.HasRootChain.exists_eq_prod_mul_comp`: unscaling $`P(d'X)` when
  $`d \cdot d' = 1`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/LocalGL/SphericalChainLemma.lean][SphericalChainLemma] (the source's root-chain predicate).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[SphericalChainLemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/SphericalChainLemma.lean
-/

public section

open Finset

namespace Polynomial

section HasRootChain

variable {R : Type*} [CommRing R]

/-- A polynomial {lean}`P` has a root chain of length {lean}`t` at scale {lean}`d` with ratio
{lean}`q` and cofactor dividing {lean}`e` if
$`P(dX) = \left(\prod_{i \in \operatorname{range}(t)} (X - q^i)\right) \cdot S` for some
$`S \mid e`. -/
def HasRootChain (P e : R[X]) (q d : R) (t : ℕ) : Prop :=
  ∃ S : R[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e

/-- Characterization of {name}`Polynomial.HasRootChain`. -/
theorem hasRootChain_iff {P e : R[X]} {q d : R} {t : ℕ} :
    P.HasRootChain e q d t ↔
      ∃ S : R[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e :=
  .rfl

/-- Monotonicity of {name}`Polynomial.HasRootChain` in the divisor bound $`e`. -/
theorem HasRootChain.of_dvd {P e₁ e₂ : R[X]} {q d : R} {t : ℕ}
    (h : P.HasRootChain e₁ q d t) (hdvd : e₁ ∣ e₂) : P.HasRootChain e₂ q d t :=
  let ⟨S, hS, hSe⟩ := h
  ⟨S, hS, hSe.trans hdvd⟩

/-- A root chain of length $`0` is equivalent to $`P(dX) \mid e`. -/
@[simp]
theorem HasRootChain.zero_iff {P e : R[X]} {q d : R} :
    P.HasRootChain e q d 0 ↔ P.comp (C d * X) ∣ e := by
  simp [hasRootChain_iff]

/-- Every element $`d \cdot q^i` ($`i < t`) of the chain is a root of {lean}`P`. -/
theorem HasRootChain.isRoot {P e : R[X]} {q d : R} {t : ℕ}
    (h : P.HasRootChain e q d t) {i : ℕ} (hi : i < t) : P.IsRoot (d * q ^ i) := by
  obtain ⟨S, hS, -⟩ := h
  simpa [eval_prod, prod_eq_zero (f := fun x ↦ q ^ i - q ^ x) (mem_range.mpr hi) (sub_self _)]
    using congrArg (eval (q ^ i)) hS

/-- When $`d \cdot d' = 1`, a root chain {lean}`P.HasRootChain e q d' t` unscales to a factorization
$`P = \left(\prod_{i \in \operatorname{range}(t)} (C(d) X - C(q^i))\right) \cdot S(C(d) X)` with
$`S \mid e`. -/
theorem HasRootChain.exists_eq_prod_mul_comp {P e : R[X]} {q d d' : R} {t : ℕ}
    (hd : d * d' = 1) (h : P.HasRootChain e q d' t) :
    ∃ S : R[X], P = (∏ i ∈ range t, (C d * X - C (q ^ i))) * S.comp (C d * X) ∧ S ∣ e := by
  obtain ⟨S, hS, hSe⟩ := h
  refine ⟨S, ?_, hSe⟩
  have hmul : (C d' * X).comp (C d * X) = X := by
    simp [← mul_assoc, ← C_mul, mul_comm d' d, hd]
  have hcomp := congrArg (·.comp (C d * X)) hS
  simpa [comp_assoc, hmul, prod_comp] using hcomp

end HasRootChain

end Polynomial
