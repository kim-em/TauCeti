/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Valuation.Integers
import scripts.DocRoles

set_option doc.verso true

/-!
# Valuation bounds on polynomial coefficients via Lagrange interpolation

Over a field $`K` equipped with a valuation $`v`, a {name}`Valuation` on $`K` with values in
$`\Gamma_0`, if $`s`, a {name}`Finset` of $`\iota` is a finite set of integral nodes
($`v(x(i)) \le 1`) whose pairwise differences are units ($`v(x(i) - x(j)) = 1` for $`i \ne j`), then
every Lagrange basis polynomial {name}`Lagrange.basis` of $`s`, $`x`, $`i` has integral coefficients
({forward}`Valuation.coeff_lagrangeBasis_le_one`), and consequently any polynomial $`P`, a
{name}`Polynomial` over $`K` of degree strictly less than {name}`Finset.card` of $`s` satisfies
$`v(\operatorname{coeff}(P, n)) \le C` whenever $`v(\operatorname{eval}(x(i), P)) \le C` for all
$`i \in s` ({forward}`Valuation.coeff_le_of_eval_le`).

For ultrametric normed fields, the corresponding norm bound is the special case of
{name (scope := "TauCeti.Analysis.Polynomial.HermiteInterpolation")}`Polynomial.norm_coeff_le_of_norm_eval_hasseDeriv_mul_pow_le`
with all multiplicities $`1` and separation radius $`1`.

## Provenance

Adapted and generalized from
[New.norm\_coeff\_le\_one\_of\_norm\_eval\_le\_one][grh-lemma] in grh-lean
(commit [72fead1][grh-commit], file grh/src/Lib/CM/Integrality/IntegralSections.lean),
generalized from $`\mathbb{N} \to \mathbb{C}_p` with bound $`1` to arbitrary valuations
$`\operatorname{Valuation}(K, \Gamma_0)`, arbitrary finite node sets $`s`, a {name}`Finset` of
$`\iota` with $`\deg P < \#s`, and arbitrary upper bounds $`C`.

[grh-lemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean#L49
[grh-commit]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Polynomial

namespace Valuation

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- *Integrality of the Lagrange basis*: if the nodes $`x(j)` ($`j \in s`) are {lean}`v`-integral
and their pairwise differences are {lean}`v`-units, then every coefficient of the Lagrange basis
polynomial {lean}`Lagrange.basis s x i` (for $`i \in s`) is {lean}`v`-integral. -/
theorem coeff_lagrangeBasis_le_one [DecidableEq ι] (v : Valuation K Γ₀) {s : Finset ι}
    {x : ι → K} (hx : ∀ i ∈ s, v (x i) ≤ 1)
    (hsub : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (x i - x j) = 1) {i : ι} (hi : i ∈ s) (n : ℕ) :
    v ((Lagrange.basis s x i).coeff n) ≤ 1 := by
  let S : Subring (Polynomial K) := Polynomial.liftsRing v.integer.subtype
  have hC {a : K} (ha : v a ≤ 1) : Polynomial.C a ∈ S :=
    ⟨.C ⟨a, (v.mem_integer_iff a).mpr ha⟩, Polynomial.map_C _⟩
  have hX : Polynomial.X ∈ S := ⟨Polynomial.X, Polynomial.map_X _⟩
  have hmem : Lagrange.basis s x i ∈ S := by
    rw [Lagrange.basis]
    refine prod_mem fun j hj ↦ ?_
    have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hinv : v (x i - x j)⁻¹ ≤ 1 := by
      rw [map_inv₀, hsub i hi j hj_s hne, inv_one]
    exact mul_mem (hC hinv) (sub_mem hX (hC (hx j hj_s)))
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hmem) n
  rw [← hc]
  exact (v.mem_integer_iff _).mp c.property

/-- *Lagrange interpolation valuation bound*: if {lean}`s` is a finite set of {lean}`v`-integral
nodes whose pairwise differences are {lean}`v`-units, and {lean}`P` has degree less than
{lean}`s.card` with $`v(\operatorname{eval}(x(i), P)) \le C` for every $`i \in s`, then
{lean}`v (P.coeff n) ≤ C` for every {lean}`n`. -/
theorem coeff_le_of_eval_le (v : Valuation K Γ₀) {s : Finset ι} {x : ι → K}
    (hx : ∀ i ∈ s, v (x i) ≤ 1) (hsub : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (x i - x j) = 1)
    {P : Polynomial K} (hdeg : P.degree < s.card) {C : Γ₀}
    (hP : ∀ i ∈ s, v (P.eval (x i)) ≤ C) (n : ℕ) :
    v (P.coeff n) ≤ C := by
  classical
  have hinj : Set.InjOn x s := fun i hi j hj h ↦ by_contra fun hij ↦ by
    have h0 := hsub i hi j hj hij
    rw [h, sub_self, map_zero] at h0
    exact zero_ne_one h0
  rw [Lagrange.eq_interpolate hinj hdeg, Lagrange.interpolate_apply, finsetSum_coeff]
  refine v.map_sum_le fun i hi ↦ ?_
  rw [coeff_C_mul, map_mul]
  calc v (P.eval (x i)) * v ((Lagrange.basis s x i).coeff n)
      ≤ C * 1 := mul_le_mul' (hP i hi) (v.coeff_lagrangeBasis_le_one hx hsub hi n)
    _ = C := mul_one C

end Valuation
