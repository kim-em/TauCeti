/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Lattice.Indexed
import scripts.DocRoles

set_option doc.verso true

/-!
# Injectivity from injectivity on a cover

A map on $`X = A \cup B` that is injective on $`A` and on $`B`, and which sends exactly the points
of $`A` to values satisfying a predicate $`P`, is injective: two points with the same image are both
in $`A` or both outside it, and a point outside $`A` lies in $`B`.

A map $`g` agreeing with a bijection $`f_0` off a set $`K` is bijective as soon as it is injective
on a set $`L \supseteq K`, maps $`K` into $`f_0 '' L` and reaches every point of $`f_0 '' K`: the
sets $`L` and $`K^c` cover the source, and a coincidence between a point of $`K` and a point off
$`K` happens inside $`L`. This is how a perturbation of a diffeomorphism supported in a compact set
is shown to be bijective.

## Main results

* {forward}`TauCeti.injective_of_injOn_of_union_eq_univ`: the statement above.
* {forward}`TauCeti.injOn_of_subset_iUnion`: injectivity on a set covered by an ordered family, when
  each piece is injective and cross-coincidences land in the shared piece.
* {forward}`Function.Bijective.bijective_of_eqOn_compl`: a map agreeing with a bijection off $`K`,
  injective on $`L \supseteq K`, mapping $`K` into $`f_0 '' L` and reaching $`f_0 '' K`, is
  bijective.
-/

public section

namespace TauCeti

open Set

variable {X Y : Type*} {A B : Set X}

/-- A map on $`X = A \cup B` that is injective on {lean}`A` and on {lean}`B`, and which sends
exactly the points of {lean}`A` to values satisfying a predicate {lean}`P`, is injective. -/
theorem injective_of_injOn_of_union_eq_univ {g : X → Y} {P : Y → Prop}
    (hAB : A ∪ B = univ) (hP : ∀ x, P (g x) ↔ x ∈ A) (hA : InjOn g A) (hB : InjOn g B) :
    Function.Injective g := by
  intro x y hxy
  have hxy' : x ∈ A ↔ y ∈ A := by rw [← hP, ← hP, hxy]
  by_cases hx : x ∈ A
  · exact hA hx (hxy'.1 hx) hxy
  · exact hB (compl_subset_iff_union.mpr hAB hx) (compl_subset_iff_union.mpr hAB (hxy'.not.1 hx))
      hxy

/-- A map {lean}`g` on a set {lean}`T ⊆ ⋃ i, S i` is injective on {lean}`T` if it is injective on
each $`S_i` and any coincidence $`g(x) = g(y)` between $`x \in S i` and $`y \in S j` ($`i < j`) puts
$`x \in S j` or $`y \in S i`. -/
theorem injOn_of_subset_iUnion {ι : Type*} [LinearOrder ι] {S : ι → Set X} {T : Set X}
    {g : X → Y} (hT : T ⊆ ⋃ i, S i) (hS : ∀ i, InjOn g (S i))
    (hcross : ∀ ⦃i j⦄, i < j → ∀ ⦃x y⦄, x ∈ S i → y ∈ S j → g x = g y → x ∈ S j ∨ y ∈ S i) :
    InjOn g T := by
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hT hx)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hT hy)
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases hcross hij hi hj hxy with h | h
    · exact hS j h hj hxy
    · exact hS i hi h hxy
  · exact hS i hi hj hxy
  · rcases hcross hij hj hi hxy.symm with h | h
    · exact (hS i h hi hxy.symm).symm
    · exact (hS j hj h hxy.symm).symm

end TauCeti

namespace Function.Bijective

open Set

/-- *A map agreeing with a bijection off a set {lean}`K` is bijective* if it is injective on a set
$`L \supseteq K`, maps {lean}`K` into $`f_0 '' L`, and reaches every point of $`f_0 '' K`. Two
points with the same image both lie in {lean}`L` unless both lie off {lean}`K`, where the map is the
injective map {lean}`f₀`; a point off $`f_0 '' K` is the image of its preimage under {lean}`f₀`,
which lies off {lean}`K`. -/
theorem bijective_of_eqOn_compl {X Y : Type*} {f₀ g : X → Y} (hf₀ : Bijective f₀)
    {K L : Set X} (hg : EqOn g f₀ Kᶜ) (hKL : K ⊆ L) (hgL : InjOn g L)
    (hgK : MapsTo g K (f₀ '' L)) (hrange : f₀ '' K ⊆ range g) : Bijective g := by
  refine ⟨TauCeti.injective_of_injOn_of_union_eq_univ (P := (· ∈ f₀ '' L))
    (eq_univ_of_subset (union_subset_union_right L (compl_subset_compl.2 hKL))
      (union_compl_self L)) (fun x ↦ ?_) hgL (hf₀.injective.injOn.congr hg.symm), fun w ↦ ?_⟩
  · by_cases hx : x ∈ K
    · exact iff_of_true (hgK hx) (hKL hx)
    · exact hg hx ▸ hf₀.injective.mem_set_image
  · obtain ⟨x, rfl⟩ := hf₀.surjective w
    by_cases hx : x ∈ K
    · exact hrange (mem_image_of_mem f₀ hx)
    · exact ⟨x, hg hx⟩

end Function.Bijective
