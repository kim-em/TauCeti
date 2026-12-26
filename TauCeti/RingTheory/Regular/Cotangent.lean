/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
import TauCeti.RingTheory.Regular.RegularSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The conormal module of a weakly regular sequence

Let $`f_1, \ldots, f_r` be a weakly regular sequence on $`R`, generating the ideal $`I`. The
conormal module $`I / I^2` (Mathlib's {name}`Ideal.Cotangent`) is free over $`R / I` with basis the
classes of $`f_1, \ldots, f_r`. A relation $`\sum_i a_i f_i \in I^2` can be rewritten as
$`\sum_i (a_i - b_i) f_i = 0` with $`b_i \in I`, so every $`a_i` lies in $`I` by
{name}`RingTheory.Sequence.IsWeaklyRegular.mem_ofList_smul_top_of_sum_eq_zero`.

## Main results

* {forward}`RingTheory.Sequence.IsWeaklyRegular.cotangentBasis`: for a weakly regular sequence on
  $`R`, the basis of $`I / I^2` over $`R / I` given by the classes of the elements of the sequence.

## References

* [The Stacks Project, Tags 062F and 062I](https://stacks.math.columbia.edu/tag/062I)
-/

public section

open RingTheory.Sequence

variable {R : Type*} [CommRing R]

namespace RingTheory.Sequence.IsWeaklyRegular

section Cotangent

variable {rs : List R}

/-- The class of the {lean}`i`-th element of {lean}`rs` in $`(rs) / (rs)^2`. -/
private noncomputable abbrev cotangentVec (rs : List R) (i : Fin rs.length) :
    (Ideal.ofList rs).Cotangent :=
  (Ideal.ofList rs).toCotangent ⟨rs[i], Ideal.subset_span (List.getElem_mem _)⟩

/-- The classes of the elements of a weakly regular sequence are linearly independent in the
conormal module. -/
private theorem linearIndependent_cotangentVec (h : IsWeaklyRegular R rs) :
    LinearIndependent (R ⧸ Ideal.ofList rs) (cotangentVec rs) := by
  -- `cotangentVec rs` unfolds to the family `i ↦ toCotangent ⟨rs[i], _⟩`.
  refine (Ideal.linearIndependent_toCotangent_iff _ _).mpr fun a hg i ↦ ?_
  -- `∑ aⱼ rsⱼ ∈ I² = I • (rs)` is also `∑ bⱼ rsⱼ` with `bⱼ ∈ I`.
  rw [sq, ← Ideal.smul_eq_mul] at hg
  nth_rw 2 [Ideal.ofList_eq_span_range_getElem] at hg
  obtain ⟨b, hb, hab⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).mp hg
  rw [Finsupp.sum_fintype _ _ (by simp)] at hab
  have hrel : ∑ j : Fin rs.length, rs[j] • (a j - b j) = 0 := by
    simp only [smul_eq_mul] at hab
    simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_comm _ (a _), mul_comm _ (b _),
      hab, sub_self]
  have := h.mem_ofList_smul_top_of_sum_eq_zero hrel i
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at this
  simpa using (sub_add_cancel (a i) (b i)) ▸ add_mem this (hb i)

/-- *The conormal module of a weakly regular sequence is free.* If {lean}`rs` is weakly regular on
{lean}`R` and $`I = (rs)`, the classes of the elements of {lean}`rs` form a basis of $`I / I^2` over
$`R / I`. -/
noncomputable def cotangentBasis (h : IsWeaklyRegular R rs) :
    Module.Basis (Fin rs.length) (R ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent :=
  .mk (linearIndependent_cotangentVec h) (Ideal.span_range_toCotangent_eq_top
    (f := fun i ↦ ⟨rs[i], Ideal.subset_span (List.getElem_mem _)⟩)
    (Ideal.ofList_eq_span_range_getElem rs).symm).ge

/-- The {lean}`i`-th vector of {name}`IsWeaklyRegular.cotangentBasis` is the class of the
{lean}`i`-th element. -/
@[simp]
theorem cotangentBasis_apply (h : IsWeaklyRegular R rs) (i : Fin rs.length) :
    h.cotangentBasis i =
      (Ideal.ofList rs).toCotangent ⟨rs[i], Ideal.subset_span (List.getElem_mem _)⟩ :=
  Module.Basis.mk_apply _ _ _

end Cotangent

end RingTheory.Sequence.IsWeaklyRegular
