/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Subalgebra
import TauCeti.Algebra.Star.Basic

set_option doc.verso true

/-!
# The idealizer of a nonunital ⋆-subalgebra

Given $`S` a {name}`NonUnitalStarSubalgebra` over $`R` in a unital ⋆-algebra $`A`, its _idealizer_
{forward}`NonUnitalStarSubalgebra.idealizer`, a {name}`StarSubalgebra` over $`R`, is
$`\{a \in A \mid \forall x \in S,\ a x \in S \wedge x a \in S\}`, the largest unital ⋆-subalgebra of
$`A` containing $`S` as a two-sided ⋆-ideal ({forward}`NonUnitalStarSubalgebra.le_idealizer`). By
{name}`star`-invariance, two-sided absorption reduces to left absorption of $`a` and $`a^\star`
({forward}`NonUnitalStarSubalgebra.mem_idealizer_iff_mul_mem_left`), and the idealizer of $`S` is
$`\top` iff $`S` absorbs ambient left multiplication
({forward}`NonUnitalStarSubalgebra.idealizer_eq_top_iff`).

## References

* Gerd K. Pedersen, _C⋆-Algebras and their Automorphism Groups_, §3.12.
* Bruce Blackadar, _Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras_, II.7.3.
-/

public section

namespace NonUnitalStarSubalgebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A] [Algebra R A]
  [StarModule R A] (S : NonUnitalStarSubalgebra R A)

/-- The _idealizer_ of a nonunital $`\star`-subalgebra {lean}`S` in a unital $`\star`-algebra
{lean}`A`: the unital $`\star`-subalgebra {lean}`{a : A | ∀ x ∈ S, a * x ∈ S ∧ x * a ∈ S}` in which
{lean}`S` sits as a two-sided ideal. -/
def idealizer : StarSubalgebra R A where
  carrier := {a : A | ∀ x ∈ S, a * x ∈ S ∧ x * a ∈ S}
  add_mem' {a b} ha hb x hx := ⟨add_mul a b x ▸ add_mem (ha x hx).1 (hb x hx).1,
    mul_add x a b ▸ add_mem (ha x hx).2 (hb x hx).2⟩
  zero_mem' _ _ := ⟨by simp, by simp⟩
  mul_mem' {a b} ha hb x hx := ⟨mul_assoc a b x ▸ (ha _ (hb x hx).1).1,
    (mul_assoc x a b).symm ▸ (hb _ (ha x hx).2).2⟩
  one_mem' _ hx := ⟨by simpa using hx, by simpa using hx⟩
  algebraMap_mem' r x hx :=
    have hrx : algebraMap R A r * x ∈ S := Algebra.smul_def r x ▸ SMulMemClass.smul_mem r hx
    ⟨hrx, Algebra.commutes r x ▸ hrx⟩
  star_mem' {a} ha x hx := ⟨by simpa [star_mul] using star_mem (ha (star x) (star_mem hx)).2,
    by simpa [star_mul] using star_mem (ha (star x) (star_mem hx)).1⟩

variable {S}

@[simp] theorem mem_idealizer {a : A} : a ∈ S.idealizer ↔ ∀ x ∈ S, a * x ∈ S ∧ x * a ∈ S := Iff.rfl

/-- Because {lean}`S` is {name}`star`-invariant, {lean}`a ∈ S.idealizer` iff {lean}`a` and
{lean}`star a` multiply {lean}`S` into itself on the left. -/
theorem mem_idealizer_iff_mul_mem_left {a : A} :
    a ∈ S.idealizer ↔ ∀ x ∈ S, a * x ∈ S ∧ star a * x ∈ S :=
  ⟨fun ha x hx => ⟨(ha x hx).1, ((star_mem ha : star a ∈ S.idealizer) x hx).1⟩,
    fun ha x hx => ⟨(ha x hx).1, by simpa [star_mul] using star_mem (ha (star x) (star_mem hx)).2⟩⟩

theorem mul_mem_of_mem_idealizer_left {a x : A} (ha : a ∈ S.idealizer) (hx : x ∈ S) : a * x ∈ S :=
  (S.mem_idealizer.mp ha x hx).1

theorem mul_mem_of_mem_idealizer_right {a x : A} (ha : a ∈ S.idealizer) (hx : x ∈ S) : x * a ∈ S :=
  (S.mem_idealizer.mp ha x hx).2

/-- Every nonunital $`\star`-subalgebra is contained in its idealizer. -/
theorem le_idealizer : S ≤ S.idealizer.toNonUnitalStarSubalgebra :=
  fun _ ha _ hx => ⟨mul_mem ha hx, mul_mem hx ha⟩

theorem subset_idealizer : (S : Set A) ⊆ S.idealizer := S.le_idealizer

@[simp] theorem idealizer_top : (⊤ : NonUnitalStarSubalgebra R A).idealizer = ⊤ :=
  StarSubalgebra.ext fun _ => by simp

/-- The idealizer of {lean}`S` is all of {lean}`A` if and only if {lean}`S` absorbs left
multiplication by {lean}`A`. -/
theorem idealizer_eq_top_iff : S.idealizer = ⊤ ↔ ∀ (a : A), ∀ x ∈ S, a * x ∈ S :=
  ⟨fun h _ _ hx => S.mul_mem_of_mem_idealizer_left (h ▸ StarSubalgebra.mem_top) hx,
    fun h => StarSubalgebra.ext fun a => ⟨fun _ => StarSubalgebra.mem_top, fun _ =>
      S.mem_idealizer.mpr fun x hx =>
        ⟨h a x hx, StarMemClass.mul_mem_right_of_mul_mem_left h a hx⟩⟩⟩

end NonUnitalStarSubalgebra
