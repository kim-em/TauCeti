/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Bi-invariant functions on tuples and conjugation-invariant functions

For a subgroup $`H` of a group $`G`, a function on $`H \times (\iota \to G)` that is invariant under
$`(h, t) \mapsto (a \cdot h \cdot b, a \cdot t \cdot b)` for $`a, b \in H` is determined by its
values on $`\{1\} \times (\iota \to G)`. These values form a function on $`\iota \to G` that is
invariant under simultaneous conjugation by $`H`. This file records that the two sets of functions
are in bijection.

## Main results

* {forward}`Subgroup.tupleBiInvariantFunctions`: the functions on $`H \times (\iota \to G)`
  invariant under diagonal left and right multiplication by $`H`.
* {forward}`Subgroup.tupleConjInvariantFunctions`: the functions on $`\iota \to G` invariant under
  simultaneous conjugation by $`H`.
* {forward}`Subgroup.tupleBiInvariantEquivTupleConjInvariant`: restriction to
  $`\{1\} \times (\iota \to G)` is a bijection from the first set onto the second.
* {forward}`Subgroup.apply_eq_apply_one_of_mem_tupleBiInvariantFunctions`: the value of a
  bi-invariant function at $`(h, t)` is its value at $`(1, h^{-1} \cdot t)`.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H : Subgroup G) (ι X : Type*)

/-- The functions $`f : H \times (\iota \to G) \to X` with
$`f(a \cdot h \cdot b, a \cdot t \cdot b) = f(h, t)` for all $`a, b, h \in H` and
$`t : \iota \to G`, where $`a` and $`b` act on each coordinate of $`t`. -/
def tupleBiInvariantFunctions : Set (H × (ι → G) → X) :=
  {f | ∀ (a b h : H) (t : ι → G),
    f (a * h * b, fun i => (a : G) * t i * (b : G)) = f (h, t)}

/-- The functions $`F : (\iota \to G) \to X` with $`F(c \cdot t \cdot c^{-1}) = F(t)` for all
$`c : H` and $`t : \iota \to G`, where $`c` conjugates each coordinate of $`t`. -/
def tupleConjInvariantFunctions : Set ((ι → G) → X) :=
  {F | ∀ (c : H) (t : ι → G), F (fun i => (c : G) * t i * (c : G)⁻¹) = F t}

variable {H ι X}

theorem mem_tupleBiInvariantFunctions_iff {f : H × (ι → G) → X} :
    f ∈ H.tupleBiInvariantFunctions ι X ↔ ∀ (a b h : H) (t : ι → G),
      f (a * h * b, fun i => (a : G) * t i * (b : G)) = f (h, t) :=
  (Iff.rfl)

theorem mem_tupleConjInvariantFunctions_iff {F : (ι → G) → X} :
    F ∈ H.tupleConjInvariantFunctions ι X ↔ ∀ (c : H) (t : ι → G),
      F (fun i => (c : G) * t i * (c : G)⁻¹) = F t :=
  (Iff.rfl)

/-- A bi-invariant function on $`H \times (\iota \to G)` is determined by its values on
$`\{1\} \times (\iota \to G)`: its value at $`(h, t)` is its value at $`(1, h^{-1} \cdot t)`. -/
theorem apply_eq_apply_one_of_mem_tupleBiInvariantFunctions {f : H × (ι → G) → X}
    (hf : f ∈ H.tupleBiInvariantFunctions ι X) (h : H) (t : ι → G) :
    f (h, t) = f (1, fun i => (h : G)⁻¹ * t i) := by
  simpa using (mem_tupleBiInvariantFunctions_iff.1 hf h⁻¹ 1 h t).symm

variable (H ι X)

/-- A bi-invariant function on $`H \times (\iota \to G)` is the same as a function on $`\iota \to G`
that is invariant under simultaneous conjugation by {lean}`H`. The forward map restricts to
$`\{1\} \times (\iota \to G)`. The backward map sends $`F` to $`(h, t) \mapsto F(h^{-1} \cdot t)`.
-/
def tupleBiInvariantEquivTupleConjInvariant :
    H.tupleBiInvariantFunctions ι X ≃ H.tupleConjInvariantFunctions ι X where
  toFun f := ⟨fun t => f.val (1, t), mem_tupleConjInvariantFunctions_iff.2 fun c t => by
    have h := mem_tupleBiInvariantFunctions_iff.1 f.property c c⁻¹ 1 t
    simpa using h⟩
  invFun F := ⟨fun p => F.val (fun i => (p.1 : G)⁻¹ * p.2 i),
    mem_tupleBiInvariantFunctions_iff.2 fun a b h t => by
      have key := mem_tupleConjInvariantFunctions_iff.1 F.property b⁻¹ (fun i => (h : G)⁻¹ * t i)
      refine Eq.trans (congrArg F.val ?_) key
      funext i
      simp [mul_assoc]⟩
  left_inv f := by
    refine Subtype.ext (funext fun p => ?_)
    obtain ⟨h, t⟩ := p
    exact (apply_eq_apply_one_of_mem_tupleBiInvariantFunctions f.property h t).symm
  right_inv F := by
    refine Subtype.ext (funext fun t => ?_)
    simp

@[simp] theorem tupleBiInvariantEquivTupleConjInvariant_apply_coe
    (f : H.tupleBiInvariantFunctions ι X) (t : ι → G) :
    (H.tupleBiInvariantEquivTupleConjInvariant ι X f).val t = f.val (1, t) :=
  (rfl)

@[simp] theorem tupleBiInvariantEquivTupleConjInvariant_symm_apply_coe
    (F : H.tupleConjInvariantFunctions ι X) (h : H) (t : ι → G) :
    ((H.tupleBiInvariantEquivTupleConjInvariant ι X).symm F).val (h, t) =
      F.val (fun i => (h : G)⁻¹ * t i) :=
  (rfl)

end Subgroup
