/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite products of series in a nonarchimedean ring

Let $`R` be a nonarchimedean commutative ring and $`f i : \beta \to R`, for $`i` in a finite type
$`\iota`, a finite family of series with sums $`s(i)`. Then the products $`\prod_i f(i)(x(i))` over
all tuples $`x : \iota \to \beta` sum to $`\prod_i s(i)`. No absolute convergence is needed: this is
the finite-family version of Mathlib's {name}`HasSum.mul_of_nonarchimedean`, which treats two
factors, and is proved from it by induction on the number of factors. For absolutely convergent
series in a normed ring the same statement is
{name (scope := "TauCeti.Analysis.Normed.Ring.InfiniteSum")}`TauCeti.hasSum_prod_of_summable_norm`.

It computes a power series in several variables whose coefficients factor over the variables, such
as $`\sum_n \left(\prod_i w_i^{n_i}\right) a_n` with $`a_n = \prod_i c_i(n_i)`, at a point $`w`, as
the product of the one-variable power series $`\sum_k w_i^k c_i(k)`.

## Main statements

* {forward}`TauCeti.hasSum_prod_of_nonarchimedean`: the products sum to the product of the sums.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]

/-- *The product of finitely many series in a nonarchimedean ring* is the sum of the products of
their terms: if $`f(i)` sums to $`s(i)` for each $`i` in a finite type {lean}`ι`, then
{lean}`fun x : ι → β ↦ ∏ i, f i (x i)` sums to {lean}`∏ i, s i` over the tuples
$`x : \iota \to \beta`. This is the finite-family version of {name}`HasSum.mul_of_nonarchimedean`.
-/
theorem hasSum_prod_of_nonarchimedean {ι β : Type*} [Fintype ι] {f : ι → β → R} {s : ι → R}
    (hf : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun x : ι → β ↦ ∏ i, f i (x i)) (∏ i, s i) := by
  -- `HasSum.mul_of_nonarchimedean` is stated for a uniform additive group; use the canonical
  -- uniformity of the topological additive group `R`, which induces its topology.
  let _ := IsTopologicalAddGroup.rightUniformSpace R
  have _ : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ (f : ι → β → R) (s : ι → R),
    (∀ i, HasSum (f i) (s i)) → HasSum (fun x : ι → β ↦ ∏ i, f i (x i)) (∏ i, s i))
    ?_ ?_ ?_ ι f s hf
  · -- Transport along an equivalence of index types.
    intro α γ _ e ih f s hf
    let _ : Fintype α := Fintype.ofEquiv γ e.symm
    have h := ih (fun i ↦ f (e i)) (fun i ↦ s (e i)) fun i ↦ hf (e i)
    rw [Fintype.prod_equiv e (fun i ↦ s (e i)) s fun _ ↦ rfl] at h
    refine ((e.arrowCongr (Equiv.refl β)).hasSum_iff
      (f := fun y : γ → β ↦ ∏ j, f j (y j))).mp (h.congr_fun fun x ↦ ?_)
    exact (Fintype.prod_equiv e _ _ fun i ↦ by simp).symm
  · -- No factors: the only tuple contributes the empty product.
    intro f s _
    simp
  · -- Split off the factor at `none`.
    intro α _ ih f s hf
    refine (Equiv.piOptionEquivProd (β := fun _ ↦ β)).symm.hasSum_iff.mp ?_
    simpa [Function.comp_def, Fintype.prod_option] using
      (hf none).mul_of_nonarchimedean (ih (fun a ↦ f (some a)) _ fun a ↦ hf (some a))

end TauCeti
