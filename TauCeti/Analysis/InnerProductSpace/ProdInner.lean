/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of inner products

A product of inner products $`\prod_{i \in s} \langle m(i), \eta \rangle` against a fixed vector
$`\eta` is a homogeneous polynomial of degree $`\#s` in $`\eta`. This file records the
Cauchy–Schwarz bound for it, the estimate that controls the symbol
$`\prod_{i \in s} \langle m(i), \eta \rangle` of an iterated directional derivative
$`\partial_{m(i_1)} \cdots \partial_{m(i_k)}` at frequency $`\eta`.

## Main declarations

* {forward}`TauCeti.norm_prod_inner_le`:
  $`\left\| \prod_{i \in s} \langle m(i), \eta \rangle \right\| \le \left(\prod_{i \in s} \|m(i)\|\right) \|\eta\|^{\#s}`.
* {forward}`TauCeti.prod_inner_sub_right_eq_sum_powerset`: powerset expansion of
  $`\prod_{i \in s} \langle m(i), x - z \rangle` into products of $`\langle m(i), x \rangle` and
  $`-\langle m(i), z \rangle`.
-/

public section

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- *Cauchy–Schwarz for a product of inner products*: a product of $`\#s` inner products with
{lean}`η` is bounded by {lean}`(∏ i ∈ s, ‖m i‖) * ‖η‖ ^ s.card`. -/
theorem norm_prod_inner_le (s : Finset ι) (m : ι → E) (η : E) :
    ‖∏ i ∈ s, inner 𝕜 (m i) η‖ ≤ (∏ i ∈ s, ‖m i‖) * ‖η‖ ^ s.card := by
  rw [norm_prod, Finset.prod_mul_pow_card]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_inner_le_norm _ _

/-- *Powerset expansion of a product of shifted inner products*: expanding each factor
$`\langle m(i), x - z \rangle_{\Bbbk} = \langle m(i), x \rangle_{\Bbbk} + (-\langle m(i), z \rangle_{\Bbbk})`
gives a sum over subsets $`t \subseteq s`. -/
theorem prod_inner_sub_right_eq_sum_powerset [DecidableEq ι] (s : Finset ι) (m : ι → E)
    (x z : E) :
    (∏ i ∈ s, inner 𝕜 (m i) (x - z)) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, inner 𝕜 (m i) x) * ∏ i ∈ s \ t, -inner 𝕜 (m i) z := by
  simp_rw [inner_sub_right, sub_eq_add_neg]
  exact Finset.prod_add _ _ _

end TauCeti
