/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A fundamental domain for a number field acting on a product

Let a number field $`I` act by translation on a product $`V \times W` through an additive map
$`j \colon I \to V \times W` whose first component is the Minkowski embedding of $`I`, moved to $`V`
by a measure-preserving real-linear isomorphism. If the elements of $`I` whose second component lies
in a subgroup $`O` of $`W` form a fractional ideal $`J`, and $`W` is covered by $`O` and the second
components, then $`F \times O` is a fundamental domain, with $`F` the fundamental parallelotope of
$`J`. Its volume is that of $`J` in the Minkowski space, $`N(J) \cdot 2^{-r_2} \cdot \sqrt{|}d_I|`.

This is the shape of a fundamental domain for a number field in its adeles, or in parts of them
such as the self-adjoint adeles of a CM field, with $`O` a compact open subgroup of the finite
adeles.

## Main declarations

* {forward}`NumberField.mixedEmbedding.exists_existsUnique_add_mem_prod`: a fundamental domain
  $`F \times O` for a number field acting on a product, with $`F` a parallelotope of a fractional
  ideal.

## Provenance

Ported from the source's fundamental-domain lemma for products in
[src/Lib/Adelic/Adeles/AdditiveCharacter.lean][AdditiveCharacter] of
https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[AdditiveCharacter]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Adeles/AdditiveCharacter.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory
open scoped nonZeroDivisors

namespace NumberField.mixedEmbedding

open ZSpan in
open scoped Classical in
/-- Let {lean}`j : I →+ V × W` be additive on the number field {lean}`I`. Assume that the second
component of $`j(a)` lies in the subgroup {lean}`O` exactly when $`a` lies in the fractional ideal
{lean}`J`, that every $`w \in W` lies in {lean}`O` up to a second component of {lean}`j`, and that
the first component of {lean}`j` is the Minkowski embedding followed by a measure-preserving
real-linear isomorphism {lean}`e`. Then there is a bounded measurable $`F \subseteq V` of volume
$`N(J) \cdot 2^{-r_2} \cdot \sqrt{|}d_I|` such that every $`x \in V \times W` has exactly one
translate $`j(a) + x` in $`F \times O`. -/
theorem exists_existsUnique_add_mem_prod {I V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasureSpace V] [BorelSpace V] [AddCommGroup W] [Field I] [NumberField I]
    (j : I →+ V × W) (O : AddSubgroup W) (J : (FractionalIdeal (𝓞 I)⁰ I)ˣ)
    (hO : ∀ a : I, (j a).2 ∈ O ↔ a ∈ (J : FractionalIdeal (𝓞 I)⁰ I))
    (h_approx : ∀ w : W, ∃ a : I, w - (j a).2 ∈ O)
    (e : mixedSpace I ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : I, e (mixedEmbedding I a) = (j a).1) :
    ∃ F : Set V, MeasurableSet F ∧ Bornology.IsBounded F ∧
      volume F = ENNReal.ofReal (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 I)⁰ I)) *
        ((2 : ENNReal)⁻¹ ^ nrComplexPlaces I * (‖discr I‖₊.sqrt : ENNReal)) ∧
      ∀ x : V × W, ∃! a : I, j a + x ∈ F ×ˢ (O : Set W) := by
  -- `F` is the fundamental parallelotope of the lattice `J`, moved to `V` by `e`
  let b : Module.Basis (Module.Free.ChooseBasisIndex ℤ J) ℝ V :=
    (fractionalIdealLatticeBasis I J).map e
  refine ⟨fundamentalDomain b, by measurability, fundamentalDomain_isBounded b, ?_, fun x ↦ ?_⟩
  · -- `e` preserves the measure; Mathlib has the covolumes of `J` and of `𝓞 I`
    have h_preimage : e ⁻¹' fundamentalDomain b =
        fundamentalDomain (fractionalIdealLatticeBasis I J) := by
      simp [b, ← map_fundamentalDomain, e.injective.preimage_image]
    rw [← he.measure_preimage (fundamentalDomain_measurableSet b).nullMeasurableSet, h_preimage,
      volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis]
  · -- move the second component into `O` by some `j a`; the elements keeping it in `O` are those
    -- of `J`, and exactly one of them moves the first component into `F`
    obtain ⟨a, ha⟩ := h_approx x.2
    have h_span (v : V) : v ∈ Submodule.span ℤ (Set.range b) ↔ ∃ c ∈ (J : FractionalIdeal (𝓞 I)⁰ I),
        (j c).1 = v := by
      simp [b, ← ZSpan.map, ← h_emb, mem_span_fractionalIdealLatticeBasis]
    have h_inj : Function.Injective fun c : I ↦ (j c).1 := by
      simpa [← h_emb, Function.comp_def] using e.injective.comp (mixedEmbedding_injective I)
    have h_unique : ∃! c : I, (j c).1 + (x - j a).1 ∈ fundamentalDomain b ∧
        c ∈ (J : FractionalIdeal (𝓞 I)⁰ I) := by
      -- a lattice vector `v` acts on `V` by `v +ᵥ y = v + y`
      obtain ⟨⟨v, hv⟩, h_mem, h_uniq⟩ := exist_unique_vadd_mem_fundamentalDomain b (x - j a).1
      rw [Submodule.vadd_def, vadd_eq_add] at h_mem
      obtain ⟨c, hc, rfl⟩ := (h_span v).1 hv
      refine ⟨c, ⟨h_mem, hc⟩, fun d ⟨hd_mem, hd⟩ ↦ h_inj <| congrArg Subtype.val <|
        h_uniq ⟨(j d).1, (h_span _).2 ⟨d, hd, rfl⟩⟩ ?_⟩
      beta_reduce
      rwa [Submodule.vadd_def, vadd_eq_add]
    -- the translate sought is `c - a`
    refine (Equiv.subRight a).existsUnique_congr_right.1 ?_
    simpa [add_comm_sub, add_mem_cancel_right ha, hO] using h_unique

end NumberField.mixedEmbedding
