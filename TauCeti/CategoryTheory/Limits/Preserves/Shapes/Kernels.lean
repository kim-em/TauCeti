/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels and cokernels under a functor preserving them

For a functor $`F` preserving the kernel of $`f`, the value of $`F` on $`\operatorname{kernel}(f)`
is the kernel of $`F(f)` (Mathlib's
{name (full := CategoryTheory.Limits.PreservesKernel.iso)}`PreservesKernel.iso`), so it vanishes
when $`F(f)` is a monomorphism; dually for cokernels. If $`F` sends a short complex $`S` to a
short exact one in a balanced preadditive category, then $`F` sends the comparison map
$`S.X_1 \to \operatorname{kernel}(S.g)` to an isomorphism.

## Main results

* {forward}`CategoryTheory.Functor.isZero_obj_kernel_of_mono_map`: $`F(\operatorname{kernel}(f))`
  vanishes if $`F(f)` is a monomorphism.
* {forward}`CategoryTheory.Functor.isZero_obj_cokernel_of_epi_map`: $`F(\operatorname{cokernel}(f))`
  vanishes if $`F(f)` is an epimorphism.
* {forward}`CategoryTheory.Functor.isIso_map_kernelLift_of_shortExact`: the image under $`F` of the
  lift of the first map of $`S` into the kernel of the second map of $`S` is an isomorphism if the
  image of $`S` under $`F` is short exact.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]

section HasZeroMorphisms

variable [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- If {lean}`F` preserves the kernel of {lean}`f` and {lean}`F.map f` is a monomorphism, then
{lean}`F` sends the kernel of {lean}`f` to a zero object. -/
lemma isZero_obj_kernel_of_mono_map {X Y : C} (f : X ⟶ Y) [HasKernel f]
    [PreservesLimit (parallelPair f 0) F] [Mono (F.map f)] : IsZero (F.obj (Limits.kernel f)) :=
  (isZero_kernel_of_mono (F.map f)).of_iso (PreservesKernel.iso F f)

/-- If {lean}`F` preserves the cokernel of {lean}`f` and {lean}`F.map f` is an epimorphism, then
{lean}`F` sends the cokernel of {lean}`f` to a zero object. -/
lemma isZero_obj_cokernel_of_epi_map {X Y : C} (f : X ⟶ Y) [HasCokernel f]
    [PreservesColimit (parallelPair f 0) F] [Epi (F.map f)] : IsZero (F.obj (cokernel f)) :=
  (isZero_cokernel_of_epi (F.map f)).of_iso (PreservesCokernel.iso F f)

end HasZeroMorphisms

variable [Preadditive D] [Balanced D] (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- If {lean}`F` preserves the kernel of {lean}`S.g` and sends the short complex {lean}`S` to a
short exact one in a balanced preadditive category, then {lean}`F` sends the comparison map
{lean}`S.X₁ ⟶ Limits.kernel S.g` to an isomorphism. -/
lemma isIso_map_kernelLift_of_shortExact {S : ShortComplex C} [HasKernel S.g]
    [PreservesLimit (parallelPair S.g 0) F] (hS : (S.map F).ShortExact) :
    IsIso (F.map (kernel.lift S.g S.f S.zero)) := by
  -- after the comparison iso, this is the comparison map of the short exact sequence `S.map F`
  have := hS.exact.hasHomology
  have : HasKernel (S.map F).g := inferInstanceAs (HasKernel (F.map S.g))
  have : Mono (S.map F).f := hS.mono_f
  have : Mono (kernel.lift (S.map F).g (S.map F).f (S.map F).zero) :=
    mono_of_mono_fac (kernel.lift_ι _ _ _)
  have : Epi (kernel.lift (S.map F).g (S.map F).f (S.map F).zero) :=
    ShortComplex.Exact.epi_kernelLift (S := S.map F) hS.exact
  have : IsIso (kernel.lift (S.map F).g (S.map F).f (S.map F).zero) := isIso_of_mono_of_epi _
  have : IsIso (F.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g F) := by
    rw [map_lift_kernelComparison S.g F S.zero]
    exact this
  exact IsIso.of_isIso_comp_right _ (kernelComparison S.g F)

end CategoryTheory.Functor
