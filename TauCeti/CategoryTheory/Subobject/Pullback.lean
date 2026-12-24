/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullbacks of subobjects

Every pullback of a subobject along a morphism $`p` contains the kernel of $`p`, which is the
pullback of $`\bot`
({forward (full := CategoryTheory.Subobject.pullback_bot)}`Subobject.pullback_bot`).

A subobject $`Z` of $`A` identifies the subobjects of the object $`(Z : C)` with the subobjects of
$`A` below $`Z`, by {name (full := CategoryTheory.Subobject.map)}`Subobject.map` applied to
{name (full := CategoryTheory.Subobject.arrow)}`Subobject.arrow` of $`Z` with inverse
{name (full := CategoryTheory.Subobject.pullback)}`Subobject.pullback` applied to
{name (full := CategoryTheory.Subobject.arrow)}`Subobject.arrow` of $`Z` (Mathlib's
{name (full := CategoryTheory.Subobject.subobjectOrderIso)}`Subobject.subobjectOrderIso`). This file
records how the two functors act on a subobject $`S \le Z` of $`A`, and when the inclusion
$`S \longrightarrow Z` is the kernel of a morphism out of $`Z`.

## Main results

* {forward}`CategoryTheory.Subobject.kernelSubobject_le_pullback`: every pullback along $`p`
  contains the kernel of $`p`.
* {forward}`CategoryTheory.Subobject.pullback_arrow_of_le`: for $`S \le Z`, the pullback of $`S`
  along {name (full := CategoryTheory.Subobject.arrow)}`Subobject.arrow` of $`Z` is the subobject
  represented by the inclusion {name (full := CategoryTheory.Subobject.ofLE)}`Subobject.ofLE` of
  $`S` and $`Z`.
* {forward}`CategoryTheory.Subobject.map_pullback_arrow_of_le`: for $`S \le Z`, mapping back the
  pullback of $`S` along {name (full := CategoryTheory.Subobject.arrow)}`Subobject.arrow` of $`Z`
  gives $`S`.
* {forward}`CategoryTheory.Subobject.pullback_eq_of_comp_eq_id`: if $`g` is a retraction of $`f`,
  then $`S \le f^{-1} T` and $`T \le g^{-1} S` force $`f^{-1} T = S`.
* {forward}`CategoryTheory.Subobject.isLimitKernelForkOfLE`: if the kernel of a morphism $`g` out of
  $`Z` is the pullback of $`S \le Z`, then the inclusion $`S \longrightarrow Z` is a kernel of $`g`.
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {A : C}

/-- The pullback of a subobject $`S \le Z` along {lean}`Z.arrow` is represented by the inclusion
$`S \longrightarrow Z`. -/
lemma pullback_arrow_of_le {S Z : Subobject A} (h : S ≤ Z) :
    (pullback Z.arrow).obj S = mk (ofLE S Z h) := by
  have : S = (map Z.arrow).obj (mk (ofLE S Z h)) := by
    simp only [map_mk, ofLE_arrow, mk_arrow]
  conv_lhs => rw [this]
  exact pullback_map_self _ _

/-- Mapping back along {lean}`Z.arrow` the pullback of a subobject $`S \le Z` gives {lean}`S`. -/
lemma map_pullback_arrow_of_le {S Z : Subobject A} (h : S ≤ Z) :
    (map Z.arrow).obj ((pullback Z.arrow).obj S) = S := by
  rw [← inf_eq_map_pullback, inf_eq_right.2 h]

/-- If {lean}`g` is a retraction of {lean}`f`, a subobject {lean}`S` whose image under {lean}`f`
lies in {lean}`T` and which contains the image of {lean}`T` under {lean}`g` is the pullback of
{lean}`T` along {lean}`f`. -/
lemma pullback_eq_of_comp_eq_id {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X)
    {S : Subobject X} {T : Subobject Y} (hS : S ≤ (pullback f).obj T)
    (hT : T ≤ (pullback g).obj S) : (pullback f).obj T = S :=
  le_antisymm (((pullback f).monotone hT).trans_eq (by rw [← pullback_comp, hfg, pullback_id])) hS

section Kernel

variable [HasZeroMorphisms C]

/-- The preimage of any subobject contains the kernel. -/
lemma kernelSubobject_le_pullback {X Y : C} (p : Y ⟶ X) [HasKernel p]
    (K : Subobject X) : kernelSubobject p ≤ (pullback p).obj K :=
  le_of_factors (pullback_factors p K _ (by rw [kernelSubobject_arrow_comp]; exact factors_zero))

/-- The kernel of a morphism is the preimage of the bottom subobject. -/
@[simp]
lemma pullback_bot [HasZeroObject C] {X Y : C} (p : Y ⟶ X)
    [HasKernel p] : (pullback p).obj ⊥ = kernelSubobject p :=
  le_antisymm (le_kernelSubobject _ _ ((bot_factors_iff_zero _).1
    ((pullback_factors_iff p ⊥ _).1 (factors_self _)))) (kernelSubobject_le_pullback p ⊥)

variable {S Z : Subobject A} (h : S ≤ Z) {X : C} (g : (Z : C) ⟶ X)
  [HasKernel g] (hg : kernelSubobject g = (pullback Z.arrow).obj S)

include hg in
/-- The inclusion $`S \longrightarrow Z` composes to zero with a morphism out of {lean}`Z` whose
kernel is the pullback of {lean}`S`. -/
lemma ofLE_comp_eq_zero_of_kernelSubobject_eq : ofLE S Z h ≫ g = 0 := by
  rw [← kernelSubobject_factors_iff, hg, pullback_factors_iff, ofLE_arrow]
  exact factors_self S

/-- The inclusion $`S \longrightarrow Z` is a kernel of a morphism {lean}`g` out of {lean}`Z` whose
kernel is the pullback of {lean}`S`. -/
noncomputable def isLimitKernelForkOfLE :
    IsLimit (KernelFork.ofι (ofLE S Z h) (ofLE_comp_eq_zero_of_kernelSubobject_eq h g hg)) :=
  KernelFork.IsLimit.ofι' _ _ fun k hk ↦
    have hk' : S.Factors (k ≫ Z.arrow) := by
      rw [← pullback_factors_iff, ← hg]
      exact kernelSubobject_factors _ _ hk
    ⟨S.factorThru _ hk', by rw [← cancel_mono Z.arrow, Category.assoc, ofLE_arrow,
      factorThru_arrow]⟩

end Kernel

end CategoryTheory.Subobject
