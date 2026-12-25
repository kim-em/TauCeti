/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic
public import TauCeti.RepresentationTheory.Irreducible.FiniteIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimensions of the irreducible representations of the archimedean Weil groups

This file proves the dimension half of the classification of the irreducible finite-dimensional
complex representations of the archimedean Weil groups $`W_{\mathbb{C}} = \mathbb{C}^x` and
$`W_{\mathbb{R}} = \mathbb{C}^x \sqcup j\mathbb{C}^x`: those of $`W_{\mathbb{C}}` are
one-dimensional, and those of $`W_{\mathbb{R}}` have dimension at most two. No continuity is needed.

For $`W_{\mathbb{C}}` this is Mathlib's Schur's lemma for a commutative group,
{name}`Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative`, applied to $`\rho` with the
hypothesis that $`\rho` is irreducible. For $`W_{\mathbb{R}}` it is the case of the commutative
subgroup $`\mathbb{C}^x` of index two in {name}`Representation.IsIrreducible.finrank_le_index`.
Concretely, for a common eigenvector $`v` of $`\mathbb{C}^x` the span of $`v` and $`j(v)` is stable
under $`W_{\mathbb{R}}`, because $`z(j(v)) = j(\operatorname{conj}(z), v)` and $`j(j(v)) = (-1) v`;
this explicit spanning pair is what identifies a two-dimensional irreducible representation with an
induced character.

## Main results

* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.apply_mem_span_pair`: the span of a common
  eigenvector $`v` of $`\mathbb{C}^x` and of $`j(v)` is stable under $`W_{\mathbb{R}}`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.finrank_le_two_of_isIrreducible`: an irreducible
  finite-dimensional complex representation of $`W_{\mathbb{R}}` has dimension at most two.

## References

* A. W. Knapp, _Local Langlands correspondence: the archimedean case_, in _Motives_,
  Proc. Sympos. Pure Math. 55, Part 2 (1994), §3.
-/

public section

namespace TauCeti.ClassFieldTheory

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

namespace WeilGroupReal

omit [FiniteDimensional ℂ V] in
/-- The span of a vector {lean}`v` and of its image under {name}`j` is stable under
$`W_{\mathbb{R}}` when {lean}`v` is an eigenvector of every element of $`\mathbb{C}^x`. -/
theorem apply_mem_span_pair (ρ : Representation ℂ WeilGroupReal V) {v : V}
    (hv : ∀ z, ∃ c : ℂ, ρ (includeComplex z) v = c • v) (w : WeilGroupReal) {x : V}
    (hx : x ∈ Submodule.span ℂ (Set.range ![v, ρ j v])) :
    ρ w x ∈ Submodule.span ℂ (Set.range ![v, ρ j v]) := by
  set W := Submodule.span ℂ (Set.range ![v, ρ j v])
  have hv₀ : v ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hv₁ : ρ j v ∈ W := Submodule.subset_span ⟨1, rfl⟩
  -- `W` is stable under a linear map sending both generators into `W`
  have hstable (f : V →ₗ[ℂ] V) (h₀ : f v ∈ W) (h₁ : f (ρ j v) ∈ W) : ∀ y ∈ W, f y ∈ W := by
    intro y hy
    refine (Submodule.span_le (p := W.comap f)).mpr ?_ hy
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [h₀, h₁]
  have hz (z : WeilGroupComplex) : ∀ y ∈ W, ρ (includeComplex z) y ∈ W := by
    refine hstable _ ?_ ?_
    · obtain ⟨c, hc⟩ := hv z
      exact hc ▸ W.smul_mem c hv₀
    · obtain ⟨c, hc⟩ := hv (star z)
      rw [← mul_apply_eq_comp, ← map_mul, includeComplex_mul_j, map_mul, mul_apply_eq_comp,
        hc, map_smul]
      exact W.smul_mem c hv₁
  have hj : ∀ y ∈ W, ρ j y ∈ W := by
    refine hstable _ hv₁ ?_
    rw [← mul_apply_eq_comp, ← map_mul, j_mul_j]
    exact hz (-1) v hv₀
  rcases exists_includeComplex_or_j_mul w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact hz z x hx
  · rw [map_mul, mul_apply_eq_comp]
    exact hj _ (hz z x hx)

/-- *The irreducible representations of $`W_{\mathbb{R}}` have dimension at most two.* This is the
bound by the index of a commutative subgroup of finite index, for $`\mathbb{C}^x`, of index two in
$`W_{\mathbb{R}}`. -/
theorem finrank_le_two_of_isIrreducible (ρ : Representation ℂ WeilGroupReal V)
    (h : ρ.IsIrreducible) : finrank ℂ V ≤ 2 := by
  have : IsMulCommutative includeComplex.range := includeComplex.range_eq_map ▸ inferInstance
  have : includeComplex.range.FiniteIndex := ⟨by simp [index_range_includeComplex]⟩
  simpa [index_range_includeComplex] using h.finrank_le_index includeComplex.range

end WeilGroupReal

end TauCeti.ClassFieldTheory
