/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import scripts.DocRoles

set_option doc.verso true

/-!
# Equalizers as base changes of relative diagonals

Two maps $`u v : X \longrightarrow Y` that agree after $`t : Y \longrightarrow S` have as equalizer
the base change of the relative diagonal $`Y \longrightarrow Y \times_S Y` along
$`(u, v) : X \longrightarrow Y \times_S Y`
({forward}`CategoryTheory.Limits.isPullback_equalizer_diagonal`). This is the relative form of
Mathlib's
{name (scope := "Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer")}`CategoryTheory.Limits.isPullback_equalizer_prod`,
which uses the absolute diagonal $`Y \longrightarrow Y \times Y`. It transfers properties of the
diagonal of $`t`, such as being a closed immersion for a separated morphism of schemes, to the
inclusion of the equalizer.

The proof of {forward}`CategoryTheory.Limits.isPullback_equalizer_diagonal` is adapted from
Mathlib's proof of
{name (scope := "Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer")}`CategoryTheory.Limits.isPullback_equalizer_prod`,
with the projections of $`Y \times_S Y` in place of those of $`Y \times Y`.

## References

* The Stacks Project, tag 01KM, whose proof identifies the equalizer of two morphisms over $`S`
  with this base change of the diagonal.
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] {X Y S : C}

/-- The equalizer of $`u v : X \longrightarrow Y` with $`u \gg t = v \gg t` is the pullback of the
diagonal $`Y \longrightarrow Y \times_S Y` of {lean}`t` along the map
$`(u, v) : X \longrightarrow Y \times_S Y`. -/
theorem isPullback_equalizer_diagonal {u v : X ⟶ Y} (t : Y ⟶ S) [HasEqualizer u v]
    [HasPullback t t] (h : u ≫ t = v ≫ t) :
    IsPullback (equalizer.ι u v) (equalizer.ι u v ≫ u) (pullback.lift u v h)
      (pullback.diagonal t) := by
  refine ⟨⟨by ext <;> simp [equalizer.condition u v]⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · refine fun s ↦ equalizer.lift s.fst ?_
    have H₁ : s.fst ≫ u = s.snd := by simpa using congr($s.condition ≫ pullback.fst t t)
    have H₂ : s.fst ≫ v = s.snd := by simpa using congr($s.condition ≫ pullback.snd t t)
    exact H₁.trans H₂.symm
  · exact fun s ↦ by simp
  · exact fun s ↦ by simpa using congr($s.condition ≫ pullback.fst t t)
  · exact fun s m hm _ ↦ by ext; simp [*]

end CategoryTheory.Limits
