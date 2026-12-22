/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Submonoid.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite products and sums over an involution

When an involution $`\tau` preserves a finite set $`s`, grouping $`s` by its orbits
$`\{x, \tau(x)\}` partitions any commutative product or sum over $`s` into singletons at fixed
points and two-element pairs on free orbits. If every fixed point contributes an element of a
submonoid $`S` and every two-element orbit has its paired product (or sum) in $`S`, then the whole
product (or sum) over $`s` lies in $`S`. Unlike {name}`Finset.prod_involution`, which requires
paired factors to cancel to $`1`, this needs no inverses or quotients and applies directly to
submonoids such as squares
({name (scope := "Mathlib.Algebra.Group.Subgroup.Even")}`Submonoid.square`) and even elements
({name (scope := "Mathlib.Algebra.Group.Subgroup.Even")}`AddSubmonoid.even`).

If instead every pair $`f(x) \cdot f(\tau(x))` equals one fixed element $`c`, reindexing along
$`\tau` gives $`\left(\prod_{x \in s} f(x)\right)^2 = c^{\#s}`, fixed points included. Additively,
$`f(x) + f(\tau(x)) = c` gives $`2 \bullet \sum_{x \in s} f(x) = \#s \bullet c`; over a field with
$`2 \ne 0` and $`c = 1` this says that the sum is half the cardinality of $`s`. This is the
averaging step in Martin's proof of Chen's divisibility theorem for Markoff graphs.

## Main results

* {forward}`Finset.prod_mem_of_involution`, {forward}`Finset.sum_mem_of_involution`: submonoid (or
  additive submonoid) membership of a finite product (or sum) over a $`\tau`-invariant
  {name}`Finset`.
* {forward}`Finset.sq_prod_eq_pow_card_of_involution`,
  {forward}`Finset.two_nsmul_sum_eq_card_nsmul_of_involution`: the square of a product (twice a sum)
  over a $`\tau`-invariant {name}`Finset` whose paired values are constant.
* {forward}`Finset.prod_eq_prod_of_involution`, {forward}`Finset.sum_eq_sum_of_involution`: two
  products (or sums) over a $`\tau`-invariant {name}`Finset` are equal if they agree at the fixed
  points and on every two-element orbit.

## References

* D. E. Martin, _A new proof of Chen's theorem for Markoff graphs_, Invent. Math. 241 (2025),
  623–626, §2, equations (2.3)–(2.5).
-/

public section

namespace Finset

/-- *Submonoid membership of a product over an involution.* Let {lean}`τ` map {lean}`s` into itself
with {lean}`∀ x ∈ s, τ (τ x) = x` on {lean}`s`. If $`f x \in S` at every fixed point of {lean}`τ` in
{lean}`s` and $`f(x) \cdot f(\tau(x)) \in S` on every non-fixed element of {lean}`s`, then
{lean}`∏ x ∈ s, f x ∈ S`. -/
@[to_additive /-- *Additive-submonoid membership of a sum over an involution.* Let {lean}`τ` map
{lean}`s` into itself with {lean}`∀ x ∈ s, τ (τ x) = x` on {lean}`s`. If $`f x \in S` at every fixed
point of {lean}`τ` in {lean}`s` and $`f(x) + f(\tau(x)) \in S` on every non-fixed element of
{lean}`s`, then {lean}`∑ x ∈ s, f x ∈ S`. -/]
theorem prod_mem_of_involution {ι M B : Type*} [CommMonoid M] [SetLike B M] [SubmonoidClass B M]
    (s : Finset ι) {S : B} {f : ι → M} (τ : ι → ι)
    (hmem : ∀ x ∈ s, τ x ∈ s) (hτ : ∀ x ∈ s, τ (τ x) = x)
    (hfix : ∀ x ∈ s, τ x = x → f x ∈ S)
    (horb : ∀ x ∈ s, τ x ≠ x → f x * f (τ x) ∈ S) :
    ∏ x ∈ s, f x ∈ S := by
  classical
  let orb : ι → Finset ι := fun x ↦ {x, τ x}
  rw [← prod_fiberwise_of_maps_to (s := s) (g := orb) (fun x hx ↦ mem_image_of_mem orb hx)]
  refine prod_mem fun o ho ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ho
  have hfib : {y ∈ s | orb y = orb x} = {x, τ x} := by
    ext y
    simp only [orb, mem_filter]
    refine ⟨fun ⟨_, hy⟩ ↦ hy ▸ mem_insert_self y {τ y}, ?_⟩
    rw [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact ⟨hx, rfl⟩
    · exact ⟨hmem x hx, by rw [hτ x hx, pair_comm]⟩
  rw [hfib]
  rcases eq_or_ne (τ x) x with h | h
  · simpa [h] using hfix x hx h
  · rw [prod_pair h.symm]
    exact horb x hx h

/-- *Products over an involution with constant pairs.* Let {lean}`τ` map {lean}`s` into itself with
{lean}`∀ x ∈ s, τ (τ x) = x` on {lean}`s`. If $`f(x) \cdot f(\tau(x)) = c` for every $`x \in s`,
then {lean}`(∏ x ∈ s, f x) ^ 2 = c ^ #s`. Fixed points of {lean}`τ` are allowed: there the
hypothesis reads $`f(x) \cdot f(x) = c`. -/
@[to_additive two_nsmul_sum_eq_card_nsmul_of_involution
/-- *Sums over an involution with constant pairs.* Let `τ` map `s` into itself with
`τ (τ x) = x` on `s`. If `f x + f (τ x) = c` for every `x ∈ s`, then
`2 • ∑ x ∈ s, f x = #s • c`. Fixed points of `τ` are allowed: there the hypothesis reads
`f x + f x = c`. -/]
theorem sq_prod_eq_pow_card_of_involution {ι M : Type*} [CommMonoid M] (s : Finset ι)
    {f : ι → M} {c : M} (τ : ι → ι) (hmem : ∀ x ∈ s, τ x ∈ s) (hτ : ∀ x ∈ s, τ (τ x) = x)
    (hf : ∀ x ∈ s, f x * f (τ x) = c) :
    (∏ x ∈ s, f x) ^ 2 = c ^ #s := by
  have hcomp : ∏ x ∈ s, f (τ x) = ∏ x ∈ s, f x :=
    prod_nbij' τ τ hmem hmem hτ hτ fun _ _ ↦ rfl
  rw [sq]
  nth_rw 2 [← hcomp]
  rw [← prod_mul_distrib, prod_congr rfl hf, prod_const]

/-- *Comparing two products over an involution.* Let {lean}`τ` map {lean}`s` into itself with
{lean}`∀ x ∈ s, τ (τ x) = x` on {lean}`s`. If $`f(x) = g(x)` at every fixed point of {lean}`τ` in
{lean}`s` and $`f(x) \cdot f(\tau(x)) = g(x) \cdot g(\tau(x))` on every non-fixed element of
{lean}`s`, then {lean}`∏ x ∈ s, f x = ∏ x ∈ s, g x`. -/
@[to_additive /-- *Comparing two sums over an involution.* Let {lean}`τ` map {lean}`s` into itself
with {lean}`∀ x ∈ s, τ (τ x) = x` on {lean}`s`. If $`f(x) = g(x)` at every fixed point of {lean}`τ`
in {lean}`s` and $`f(x) + f(\tau(x)) = g(x) + g(\tau(x))` on every non-fixed element of {lean}`s`,
then {lean}`∑ x ∈ s, f x = ∑ x ∈ s, g x`. -/]
theorem prod_eq_prod_of_involution {ι M : Type*} [CommMonoid M] (s : Finset ι) {f g : ι → M}
    (τ : ι → ι) (hmem : ∀ x ∈ s, τ x ∈ s) (hτ : ∀ x ∈ s, τ (τ x) = x)
    (hfix : ∀ x ∈ s, τ x = x → f x = g x)
    (horb : ∀ x ∈ s, τ x ≠ x → f x * f (τ x) = g x * g (τ x)) :
    ∏ x ∈ s, f x = ∏ x ∈ s, g x := by
  -- The pairs `(f x, g x)` have their product in the diagonal of `M × M`.
  have h : ∏ x ∈ s, (f x, g x) ∈ (MonoidHom.fst M M).eqLocusM (MonoidHom.snd M M) :=
    prod_mem_of_involution s τ hmem hτ
      (fun x hx hfx ↦ MonoidHom.mem_eqLocusM.mpr (by simpa using hfix x hx hfx))
      (fun x hx hne ↦ MonoidHom.mem_eqLocusM.mpr (by simpa using horb x hx hne))
  simpa [Prod.fst_prod, Prod.snd_prod] using MonoidHom.mem_eqLocusM.mp h

end Finset
