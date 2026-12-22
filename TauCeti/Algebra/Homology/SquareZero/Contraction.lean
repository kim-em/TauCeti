/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
public import TauCeti.LinearAlgebra.Finsupp.Supported
import TauCeti.Algebra.Group.Semiconj
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness from a contracting homotopy up to lower-order terms

A square-zero endomorphism $`d` of a module is exact, $`\ker d \le \operatorname{range} d`, as soon
as some $`h` makes $`dh + hd` invertible: $`dh + hd` commutes with $`d`, so its inverse sends cycles
to cycles, and every cycle $`x = (dh + hd)(y)` with $`d(y) = 0` is the boundary $`d(h(y))`
({forward}`LinearMap.ker_le_range_of_isUnit`). Invertibility holds when $`dh + hd` differs from the
identity by a locally nilpotent endomorphism, and on a free module $`\iota \to_0 S` that is the case
when the difference strictly lowers a weight on the basis whose strict order is well-founded
({name}`Module.End.exists_pow_apply_eq_zero_of_forall_mem_support_lt`,
{forward}`LinearMap.ker_le_range_of_forall_mem_support_lt`).

This is the algebraic core of the discrete Morse theory (algebraic Gaussian elimination) used to
compute grid homology: $`h` reverses a matching of generators joined by the leading part of $`d`,
and the remaining terms of $`dh + hd - 1` are of lower order for a filtration.

## Main results

* {forward}`LinearMap.ker_le_range_of_isUnit`: a square-zero endomorphism $`d` is exact if
  $`dh + hd` is a unit for some $`h`.
* {forward}`LinearMap.ker_le_range_of_forall_mem_support_lt`: a square-zero endomorphism $`d` of
  $`\iota \to_0 S` is exact if $`dh + hd - 1` strictly lowers a well-founded weight on the basis.
* {forward}`LinearMap.ker_le_range_of_matching`: a square-zero endomorphism of $`\iota \to_0 S` is
  exact if its terms of leading (well-founded) weight form a perfect matching of the generators with
  unit coefficients.

## References

The matching criterion is the case of a perfect matching in algebraic discrete Morse theory:
E. Sköldberg, _Morse theory from an algebraic viewpoint_, Trans. Amer. Math. Soc. 358 (2006),
and M. Jöllenbeck, V. Welker, _Minimal resolutions via algebraic discrete Morse theory_,
Mem. Amer. Math. Soc. 197 (2009), no. 923.
-/

public section

open Finsupp

namespace LinearMap

section Semiring

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]

/-- *A contracting homotopy up to a unit makes a square-zero endomorphism exact.* If
$`d \circ d = 0` and $`dh + hd` is invertible for some {lean}`h`, then every element of the kernel
of {lean}`d` is in its image. -/
theorem ker_le_range_of_isUnit (d : M →ₗ[S] M) (hd : d ∘ₗ d = 0) (h : M →ₗ[S] M)
    (hu : IsUnit (d * h + h * d : Module.End S M)) : ker d ≤ range d := by
  intro x hx
  rw [mem_ker] at hx
  have hd' : d * d = 0 := by rwa [Module.End.mul_eq_comp]
  have hcomm : Commute d (d * h + h * d) := by
    simp only [Commute, SemiconjBy, mul_add, add_mul, ← mul_assoc, hd', zero_mul, zero_add]
    simp only [mul_assoc, hd', mul_zero, add_zero]
  obtain ⟨u, hu⟩ := hu
  have hinv : Commute d ↑u⁻¹ := (hu ▸ hcomm).units_inv_right
  have hy : d ((↑u⁻¹ : Module.End S M) x) = 0 :=
    SemiconjBy.apply_eq_zero hinv.symm hx
  refine ⟨h ((↑u⁻¹ : Module.End S M) x), ?_⟩
  have hx' : ((u : Module.End S M) * ↑u⁻¹) x = x := by rw [Units.mul_inv, one_apply_eq_self]
  rw [hu] at hx'
  simpa only [mul_apply_eq_comp, LinearMap.add_apply, hy, map_zero, add_zero] using hx'

end Semiring

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

/-- A square-zero endomorphism {lean}`d` is exact if $`dh + hd - 1` is locally nilpotent for some
{lean}`h`. -/
theorem ker_le_range_of_forall_exists_pow_apply_eq_zero (d : M →ₗ[S] M) (hd : d ∘ₗ d = 0)
    (h : M →ₗ[S] M) (hν : ∀ x, ∃ k, ((d * h + h * d - 1 : Module.End S M) ^ k) x = 0) :
    ker d ≤ range d := by
  have hu := Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ hν
  rw [add_sub_cancel] at hu
  exact d.ker_le_range_of_isUnit hd h hu

/-- *Exactness from a contracting homotopy up to lower-order terms.* A square-zero endomorphism
{lean}`d` of {lean}`ι →₀ S` is exact if for some {lean}`h` the endomorphism $`dh + hd - 1` sends
each basis vector into the span of the basis vectors of strictly smaller weight, for a weight
{lean}`w` whose strict order $`w(j) < w(i)` is well-founded (for instance any weight when {lean}`ι`
is finite). -/
theorem ker_le_range_of_forall_mem_support_lt {ι α : Type*} [LT α]
    (d : (ι →₀ S) →ₗ[S] (ι →₀ S)) (hd : d ∘ₗ d = 0) {h : (ι →₀ S) →ₗ[S] (ι →₀ S)} (w : ι → α)
    (hw : WellFounded (InvImage (· < ·) w))
    (hlow : ∀ i, ∀ j ∈ ((d * h + h * d - 1 : Module.End S (ι →₀ S)) (Finsupp.single i 1)).support,
      w j < w i) :
    ker d ≤ range d :=
  d.ker_le_range_of_forall_exists_pow_apply_eq_zero hd h
    (Module.End.exists_pow_apply_eq_zero_of_forall_mem_support_lt _ w hw hlow)

section Matching

variable {ι α : Type*} [LT α]

variable (d : (ι →₀ S) →ₗ[S] (ι →₀ S)) (h : (ι →₀ S) →ₗ[S] (ι →₀ S)) (w : ι → α) (p : ι → ι)
  (src : ι → Prop) [DecidablePred src] (hp : Function.Involutive p) (hwp : ∀ i, w (p i) = w i)
  (hsrc : ∀ i, src i ↔ ¬src (p i))
  (hh : ∀ j x, h (Finsupp.single j x) = if src j then 0 else
    Finsupp.single (p j) (x * Ring.inverse (d (Finsupp.single (p j) 1) j)))
  (hlow : ∀ a v, v ∈ supported S S {j | w j < a} → h v ∈ supported S S {j | w j < a})
  (hcoef : ∀ i, src i → IsUnit (d (Finsupp.single i 1) (p i)))
  (hsupp : ∀ i, ∀ j ∈ (d (Finsupp.single i 1)).support, w j < w i ∨ (src i ∧ j = p i))

include hp hsrc hh hlow hcoef hsupp in
/-- At a source {lean}`i`, $`dh + hd - 1` lowers the weight: {lean}`h` kills {lean}`i` and sends
the matching term of $`d(i)` back to {lean}`i`. -/
private theorem matching_homotopy_mem_supported_of_src (i : ι) (hi : src i) :
    d (h (Finsupp.single i 1)) + h (d (Finsupp.single i 1)) - Finsupp.single i 1 ∈
      supported S S {j | w j < w i} := by
  have hpi : ¬src (p i) := (hsrc i).1 hi
  have hpair : h (Finsupp.single (p i) (d (Finsupp.single i 1) (p i))) = Finsupp.single i 1 := by
    rw [hh, ite_eq_right hpi, hp i, Ring.mul_inverse_cancel _ (hcoef i hi)]
  have heq : d (h (Finsupp.single i 1)) + h (d (Finsupp.single i 1)) - Finsupp.single i 1 =
      h (d (Finsupp.single i 1) - Finsupp.single (p i) (d (Finsupp.single i 1) (p i))) := by
    rw [map_sub, hpair]
    simp [hh, hi]
  rw [heq]
  exact hlow _ _ (Finsupp.sub_single_mem_supported S _ _
    fun j hj ↦ (hsupp i j hj).imp_right And.right)

include hp hsrc hh hlow hcoef hsupp hwp in
/-- At a non-source {lean}`i`, $`dh + hd - 1` lowers the weight: {lean}`h` sends {lean}`i` to
$`u^{-1} \cdot p i`, where $`u` is the coefficient of {lean}`i` in $`d(p(i))`, and
$`d(u^{-1} \cdot p(i))` is {lean}`i` up to lower terms. -/
private theorem matching_homotopy_mem_supported_of_not_src (i : ι) (hi : ¬src i) :
    d (h (Finsupp.single i 1)) + h (d (Finsupp.single i 1)) - Finsupp.single i 1 ∈
      supported S S {j | w j < w i} := by
  have hpi : src (p i) := by rw [hsrc (p i), hp i]; exact hi
  have hu : IsUnit (d (Finsupp.single (p i) 1) i) := by simpa only [hp i] using hcoef (p i) hpi
  have hr : d (Finsupp.single (p i) 1) - Finsupp.single i (d (Finsupp.single (p i) 1) i) ∈
      supported S S {j | w j < w i} := by
    refine Finsupp.sub_single_mem_supported S _ i fun j hj ↦ ?_
    rcases hsupp (p i) j hj with hj' | ⟨-, hj'⟩
    · exact Or.inl (hwp i ▸ hj')
    · exact Or.inr (hj'.trans (hp i))
  have hdh : d (h (Finsupp.single i 1)) =
      Ring.inverse (d (Finsupp.single (p i) 1) i) • d (Finsupp.single (p i) 1) := by
    rw [hh, ite_eq_right hi, one_mul, ← map_smul, Finsupp.smul_single_one]
  have hcancel : Ring.inverse (d (Finsupp.single (p i) 1) i) •
      Finsupp.single i (d (Finsupp.single (p i) 1) i) = Finsupp.single i 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  have heq : d (h (Finsupp.single i 1)) + h (d (Finsupp.single i 1)) - Finsupp.single i 1 =
      Ring.inverse (d (Finsupp.single (p i) 1) i) •
          (d (Finsupp.single (p i) 1) - Finsupp.single i (d (Finsupp.single (p i) 1) i)) +
        h (d (Finsupp.single i 1)) := by
    rw [hdh, smul_sub, hcancel]
    abel
  rw [heq]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ hr)
    (hlow _ _ ((mem_supported S _).2 fun j hj ↦ ?_))
  exact (hsupp i j hj).resolve_right fun h' ↦ hi h'.1

end Matching

/-- *Exactness from a weight-preserving matching of generators.* Let {lean}`d` be a square-zero
endomorphism of {lean}`ι →₀ S`, where {lean}`ι` is weighted by {lean}`w` with a well-founded strict
order $`w(j) < w(i)` (for instance any weight when {lean}`ι` is finite), and let {lean}`p` be an
involution of {lean}`ι` preserving {lean}`w` that pairs each generator marked as a _source_ with one
that is not. Suppose that every term of {lean}`d` strictly lowers the weight, except the term from
each source $`i` to its partner $`p(i)`, whose coefficient is a unit $`u`. Then {lean}`d` is exact:
the homotopy $`h` sending each non-source $`p(i)` to $`u^{-1} \cdot i` makes $`dh + hd - 1` strictly
lower the weight.

This is algebraic discrete Morse theory in its simplest form, a perfect matching of the generators
by the leading part of {lean}`d`. -/
theorem ker_le_range_of_matching {ι α : Type*} [LT α] (d : (ι →₀ S) →ₗ[S] (ι →₀ S))
    (hd : d ∘ₗ d = 0) (w : ι → α) (hw : WellFounded (InvImage (· < ·) w)) (p : ι → ι)
    (src : ι → Prop) (hp : Function.Involutive p) (hwp : ∀ i, w (p i) = w i)
    (hsrc : ∀ i, src i ↔ ¬src (p i))
    (hcoef : ∀ i, src i → IsUnit (d (Finsupp.single i 1) (p i)))
    (hsupp : ∀ i, ∀ j ∈ (d (Finsupp.single i 1)).support, w j < w i ∨ (src i ∧ j = p i)) :
    ker d ≤ range d := by
  classical
  -- `h` sends a non-source `j` to its partner `p j`, scaled by the inverse of the coefficient
  -- `d (single (p j) 1) j` of the matching term of the source `p j`.
  let h : (ι →₀ S) →ₗ[S] (ι →₀ S) := Finsupp.linearCombination S fun j ↦
    if src j then 0 else Finsupp.single (p j) (Ring.inverse (d (Finsupp.single (p j) 1) j))
  have hh : ∀ j c, h (Finsupp.single j c) = if src j then 0 else
      Finsupp.single (p j) (c * Ring.inverse (d (Finsupp.single (p j) 1) j)) := by
    intro j c
    simp only [h, Finsupp.linearCombination_single]
    split_ifs
    · exact smul_zero c
    · rw [Finsupp.smul_single, smul_eq_mul]
  -- `h` preserves the span of the basis vectors of weight below `a`.
  have hlow : ∀ a v, v ∈ supported S S {j | w j < a} → h v ∈ supported S S {j | w j < a} :=
    fun a _ hv ↦ Finsupp.map_mem_supported_of_forall_single_mem S h (fun j hj x ↦ by
      rw [hh]
      split_ifs
      · exact Submodule.zero_mem _
      · exact single_mem_supported S _ (by rw [Set.mem_ofPred_eq, hwp]; exact hj)) hv
  refine d.ker_le_range_of_forall_mem_support_lt hd (h := h) w hw fun i ↦ ?_
  suffices H : (d * h + h * d - 1 : Module.End S (ι →₀ S)) (Finsupp.single i 1) ∈
      supported S S {j | w j < w i} from fun j hj ↦ (mem_supported S _).1 H hj
  simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    one_apply_eq_self]
  by_cases hi : src i
  · exact matching_homotopy_mem_supported_of_src d h w p src hp hsrc hh hlow hcoef hsupp i hi
  · exact matching_homotopy_mem_supported_of_not_src d h w p src hp hwp hsrc hh hlow hcoef hsupp
      i hi

end LinearMap
