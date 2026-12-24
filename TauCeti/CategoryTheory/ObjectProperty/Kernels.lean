/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.LeftExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Full subcategories closed under kernels or cokernels

Let $`C` be a category with zero morphisms, and let
{forward_lean (ns := CategoryTheory)}`∀ (C : Type) [Category C] (P : ObjectProperty C), P = P`. If
$`P` is closed under kernels (or under cokernels), then $`P` is closed under isomorphisms
({forward}`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isClosedUnderKernels`,
{forward}`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isClosedUnderCokernels`), since
any isomorphic object is a kernel (resp. cokernel) of a zero morphism.

When $`C` is preadditive with a zero object and finite products and $`P` contains zero and is closed
under finite products, closure under kernels implies that the inclusion functor
{name}`CategoryTheory.ObjectProperty.ι` of $`P`, from the full subcategory
{name}`CategoryTheory.ObjectProperty.FullSubcategory` of $`P` to $`C` preserves finite limits;
dually, closure under cokernels implies that {name}`CategoryTheory.ObjectProperty.ι` of $`P`
preserves finite colimits. Thus finite limits and colimits in the full subcategory are computed in
$`C`. In particular, when $`C` is abelian and $`P` is closed under kernels, cokernels and finite
products, {name}`CategoryTheory.ObjectProperty.ι` of $`P` is exact for Mathlib's inherited abelian
structure on {name}`CategoryTheory.ObjectProperty.FullSubcategory` of $`P`
({module -checked}`Mathlib.CategoryTheory.Abelian.Subcategory`).

These combine Mathlib's preservation of kernels and cokernels by
{name}`CategoryTheory.ObjectProperty.ι` of $`P`
({name (full := CategoryTheory.ObjectProperty.preservesKernels_ι)}`ObjectProperty.preservesKernels_ι`,
{name (full := CategoryTheory.ObjectProperty.preservesCokernels_ι)}`ObjectProperty.preservesCokernels_ι`)
with the fact that an additive functor preserving kernels (cokernels) preserves finite limits
(colimits),
{name (full := CategoryTheory.Functor.preservesFiniteLimits_of_preservesKernels)}`Functor.preservesFiniteLimits_of_preservesKernels`.

In any preadditive category, a retract $`X` of $`Y` is the kernel of the complementary idempotent
$`𝟙_Y` minus the composite of {name}`CategoryTheory.Retract.r` and {name}`CategoryTheory.Retract.i`
of the retraction data $`r` (via {name}`CategoryTheory.Limits.isSplitMonoEqualizes` and
{name}`CategoryTheory.Preadditive.isLimitKernelForkOfFork`), so any object property closed under
kernels is automatically stable under retracts
({forward (full := CategoryTheory.ObjectProperty.isStableUnderRetracts_of_isClosedUnderKernels)}`isStableUnderRetracts_of_isClosedUnderKernels`).
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

section IsClosedUnderIsomorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (P : ObjectProperty C)

/-- A property of objects closed under kernels is closed under isomorphisms: if $`X` lies in
{lean}`P` and $`e : X \cong Y`, then $`Y` is a kernel of the zero morphism $`X \longrightarrow X`
via {name}`CategoryTheory.Iso.inv` of $`e`. -/
instance (priority := 100) isClosedUnderIsomorphisms_of_isClosedUnderKernels
    [P.IsClosedUnderKernels] : P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX :=
    P.prop_of_isLimit_kernelFork
      (IsKernel.isoKernel (0 : X ⟶ X) e.inv (KernelFork.IsLimit.ofId (0 : X ⟶ X) rfl) e.symm
        (by simp))
      hX hX

/-- A property of objects closed under cokernels is closed under isomorphisms: if $`X` lies in
{lean}`P` and $`e : X \cong Y`, then $`Y` is a cokernel of the zero morphism $`X \longrightarrow X`
via {name}`CategoryTheory.Iso.hom` of $`e`. -/
instance (priority := 100) isClosedUnderIsomorphisms_of_isClosedUnderCokernels
    [P.IsClosedUnderCokernels] : P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX :=
    P.prop_of_isColimit_cokernelCofork
      (IsCokernel.cokernelIso (0 : X ⟶ X) e.hom (CokernelCofork.IsColimit.ofId (0 : X ⟶ X) rfl) e
        (by simp))
      hX hX

end IsClosedUnderIsomorphisms

section IsStableUnderRetracts

/-- A property of objects in a preadditive category that is closed under kernels is stable under
retracts: a retract $`X` of $`Y` is the kernel of the complementary idempotent $`𝟙_Y` minus the
composite of {name}`CategoryTheory.Retract.r` and {name}`CategoryTheory.Retract.i` of the retraction
data $`r`. -/
instance (priority := 100) isStableUnderRetracts_of_isClosedUnderKernels {C : Type*}
    [Category* C] [Preadditive C] (P : ObjectProperty C) [P.IsClosedUnderKernels] :
    P.IsStableUnderRetracts where
  of_retract r hY :=
    P.prop_of_isLimit_kernelFork
      (Preadditive.isLimitKernelForkOfFork (isSplitMonoEqualizes r.i)) hY hY

end IsStableUnderRetracts

section ExactInclusion

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasFiniteProducts C]
  (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderFiniteProducts]

/-- The inclusion of a full subcategory containing zero and closed under finite products and
kernels preserves finite limits. -/
instance preservesFiniteLimits_ι [HasKernels C] [P.IsClosedUnderKernels] :
    PreservesFiniteLimits P.ι :=
  have := P.preservesKernels_ι
  -- The source category inherits biproducts and equalizers from its products and kernels.
  have : HasBinaryBiproducts P.FullSubcategory := .of_hasBinaryProducts
  have := Preadditive.hasEqualizers_of_hasKernels (C := P.FullSubcategory)
  Functor.preservesFiniteLimits_of_preservesKernels P.ι

/-- The inclusion of a full subcategory containing zero and closed under finite products and
cokernels preserves finite colimits. -/
instance preservesFiniteColimits_ι [HasCokernels C] [P.IsClosedUnderCokernels] :
    PreservesFiniteColimits P.ι :=
  have := P.preservesCokernels_ι
  -- The source category inherits finite coproducts (as biproducts) and coequalizers from its
  -- products and cokernels.
  have : HasBinaryBiproducts P.FullSubcategory := .of_hasBinaryProducts
  have : HasFiniteBiproducts P.FullSubcategory := .of_hasFiniteProducts
  have := Preadditive.hasCoequalizers_of_hasCokernels (C := P.FullSubcategory)
  Functor.preservesFiniteColimits_of_preservesCokernels P.ι

end ExactInclusion

/-- Closure under finite coproducts and cokernels implies closure under finite colimits. -/
theorem isClosedUnderFiniteColimits_of_isClosedUnderCokernels
    {C : Type*} [Category* C] [Preadditive C] [HasFiniteCoproducts C] [HasCokernels C]
    (P : ObjectProperty C) [P.IsClosedUnderFiniteCoproducts] [P.IsClosedUnderCokernels] :
    P.IsClosedUnderFiniteColimits where
  isClosedUnderColimitsOfShape J _ _ := by
    let : HasBinaryBiproducts P.FullSubcategory := .of_hasBinaryCoproducts
    let : HasCoequalizers P.FullSubcategory := Preadditive.hasCoequalizers_of_hasCokernels
    let : HasFiniteColimits P.FullSubcategory :=
      hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
    have := P.preservesCokernels_ι
    have := Functor.preservesCoequalizers_of_preservesCokernels P.ι
    have : PreservesFiniteCoproducts P.ι := ⟨fun _ ↦ inferInstance⟩
    have := preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts P.ι
    exact P.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι J

end CategoryTheory.ObjectProperty
