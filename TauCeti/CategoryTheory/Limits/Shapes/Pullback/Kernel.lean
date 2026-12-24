/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels as pullbacks

In a category with zero morphisms and a zero object, the kernel of $`f : X \longrightarrow Y` is the
pullback of $`f` along $`0 \longrightarrow Y` ({forward}`CategoryTheory.IsPullback.kernel_ι`, and
{forward}`CategoryTheory.IsPullback.of_isLimit_kernelFork` for any limit kernel fork). Hence every
class of morphisms stable under base change contains $`\operatorname{kernel}(f) \longrightarrow 0`
whenever it contains $`f`; for instance the kernel of a morphism with a right lifting property
inherits that property. Conversely, a pullback of $`f` along a morphism out of a zero object is a
kernel of $`f` ({forward}`CategoryTheory.IsPullback.isLimitKernelForkOfIsZero`). That source must
itself be a zero object (an {name (full := CategoryTheory.Limits.IsZero)}`IsZero` hypothesis), but
no {name (full := CategoryTheory.Limits.HasZeroObject)}`HasZeroObject` instance on the category is
required.
-/

public section

namespace CategoryTheory.IsPullback

open Limits ZeroObject

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

/-- A limit kernel fork of $`f : X \longrightarrow Y` exhibits its point as the pullback of
{lean}`f` along $`0 \longrightarrow Y`, with the inclusion of the fork as its projection to
{lean}`X`. {forward}`kernel_ι` is the case of the chosen kernel $`\operatorname{kernel}(f)`. -/
lemma of_isLimit_kernelFork {X Y : C} {f : X ⟶ Y} {c : KernelFork f} (hc : IsLimit c) :
    IsPullback c.ι (0 : c.pt ⟶ 0) f (0 : 0 ⟶ Y) :=
  ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ hc.lift (KernelFork.ofι s.fst (by simp [s.condition])))
    (fun _ ↦ Fork.IsLimit.lift_ι hc) (fun _ ↦ (isZero_zero C).eq_of_tgt _ _)
    (fun s _ hm _ ↦ Fork.IsLimit.hom_ext hc
      (hm.trans (Fork.IsLimit.lift_ι (t := KernelFork.ofι s.fst _) hc).symm))⟩⟩

/-- The kernel of $`f : X \longrightarrow Y` is the pullback of {lean}`f` along
$`0 \longrightarrow Y`: the square exhibits {lean}`kernel f ⟶ 0` as the base change of {lean}`f`,
with {lean}`kernel.ι f` as its projection to {lean}`X`. -/
lemma kernel_ι {X Y : C} (f : X ⟶ Y) [HasKernel f] :
    IsPullback (kernel.ι f) (0 : kernel f ⟶ 0) f (0 : 0 ⟶ Y) :=
  (of_isLimit_kernelFork (kernelIsKernel f) :)

omit [HasZeroObject C] in
/-- A pullback of $`f : X \longrightarrow Z` along a morphism out of a zero object {lean}`Y` is a
kernel of {lean}`f`: the projection {lean}`fst` of the square is a limit kernel fork. -/
noncomputable def isLimitKernelForkOfIsZero {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (hY : IsZero Y) :
    IsLimit (KernelFork.ofι fst (by rw [h.w, hY.eq_zero_of_tgt snd, zero_comp]) :
      KernelFork f) :=
  KernelFork.IsLimit.ofι _ _ (fun k hk ↦ h.lift k 0 (by rw [hk, zero_comp]))
    (fun _ _ ↦ h.lift_fst _ _ _)
    (fun _ _ _ hm ↦ h.hom_ext (by rw [hm, h.lift_fst]) (hY.eq_of_tgt _ _))

end CategoryTheory.IsPullback
