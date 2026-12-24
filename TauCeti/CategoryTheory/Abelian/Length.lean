/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Data.ENat.Monoid
public import TauCeti.CategoryTheory.Subobject.Length
import TauCeti.Algebra.Homology.ShortComplex.SubquotientPresentation
import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import TauCeti.Order.ModularLattice.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Additivity of length in abelian categories

The length {name}`CategoryTheory.length` X of an object is the Krull dimension of its lattice of
subobjects ({module}`TauCeti.CategoryTheory.Subobject.Length`). In an abelian category the subobject
lattice of an object is modular, so an object has finite length exactly when it has a composition
series, whose length is then the length of the object ({name}`Order.krullDim_eq_length_of_covBy`).
This file proves that in an abelian category the length is additive on short exact sequences, and
records the consequences for monomorphisms, epimorphisms and images that the Harada–Sai lemma uses.

## Main results

* {forward}`CategoryTheory.length_eq_add_of_shortExact`: *additivity of length* on short exact
  sequences.
* {forward}`CategoryTheory.length_biprod`: length is additive on binary biproducts.
* {forward}`CategoryTheory.length_eq_add_length_cokernel` and
  {forward}`CategoryTheory.length_eq_length_kernel_add`: the length of the target of a monomorphism
  (the source of an epimorphism) splits along its cokernel (kernel).
* {forward}`CategoryTheory.length_le_of_epi`: length is antitone along epimorphisms.
* {forward}`CategoryTheory.isIso_of_mono_of_length_eq` and
  {forward}`CategoryTheory.isIso_of_epi_of_length_eq`: a monomorphism or an epimorphism between
  objects of the same finite length is an isomorphism.
* {forward}`CategoryTheory.length_image_le_left`: the image of $`f : X \longrightarrow Y` is at most
  as long as $`X`.
* {forward}`CategoryTheory.mono_of_length_image_eq` and
  {forward}`CategoryTheory.epi_of_length_image_eq`: a morphism whose image is as long as its
  finite-length source (target) is a monomorphism (epimorphism).
* {forward}`CategoryTheory.isIso_image_ι_comp_comp_factorThruImage`: $`f : X \longrightarrow Y`
  induces an isomorphism from the image of $`g : M \longrightarrow X` onto the image of
  $`h : Y \longrightarrow Z` when the image of $`g \gg f \gg h` has finite length and is at least as
  long as both.

## Implementation notes

For a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` with $`a` the
kernel of $`X_2 \longrightarrow X_3`, the subobjects of $`X_1` are the subobjects of $`X_2` below
$`a` ({name}`CategoryTheory.ShortComplex.ShortExact.subobjectIicOrderIso`) and, by the
correspondence theorem, those of $`X_3` are the subobjects of $`X_2` above $`a`
({name}`CategoryTheory.ShortComplex.ShortExact.subobjectIciOrderIso`). Additivity is then the
additivity of Krull dimension in the modular lattice {name}`CategoryTheory.Subobject` X₂
({name}`Order.krullDim_eq_krullDim_Iic_add_krullDim_Ici`). Images are Mathlib's
{name}`CategoryTheory.Limits.image`, with
{name (full := CategoryTheory.Limits.factorThruImage)}`Limits.factorThruImage` f an epimorphism and
{name (full := CategoryTheory.Limits.image.ι)}`Limits.image.ι` f a monomorphism. The statements
about isomorphisms assume finite length.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_,
  Cambridge University Press (1995), Chapter VI, Section 1.
-/

public section

namespace CategoryTheory

open Limits

universe v u

variable {C : Type u} [Category.{v} C]

section Abelian

variable [Abelian C] {X Y : C}

/-- *Length is additive on short exact sequences*: if
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` is exact, then
{lean}`length S.X₂ = length S.X₁ + length S.X₃`. -/
theorem length_eq_add_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    length S.X₂ = length S.X₁ + length S.X₃ := by
  refine WithBot.coe_injective ?_
  rw [WithBot.coe_add, coe_length, coe_length, coe_length,
    Order.krullDim_eq_krullDim_Iic_add_krullDim_Ici (kernelSubobject S.g),
    Order.krullDim_eq_of_orderIso hS.subobjectIicOrderIso,
    Order.krullDim_eq_of_orderIso hS.subobjectIciOrderIso]

/-- *Length is additive on binary biproducts.* -/
@[simp]
theorem length_biprod (X Y : C) : length (X ⊞ Y) = length X + length Y :=
  length_eq_add_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

/-- The target of a monomorphism is as long as its source plus its cokernel. -/
theorem length_eq_add_length_cokernel (f : X ⟶ Y) [Mono f] :
    length Y = length X + length (cokernel f) :=
  length_eq_add_of_shortExact (S := ShortComplex.mk f (cokernel.π f) (by simp))
    (.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance)

/-- The source of an epimorphism is as long as its kernel plus its target. -/
theorem length_eq_length_kernel_add (f : X ⟶ Y) [Epi f] :
    length X = length (kernel f) + length Y :=
  length_eq_add_of_shortExact (S := ShortComplex.mk (kernel.ι f) f (by simp))
    (.mk' (ShortComplex.exact_kernel f) inferInstance inferInstance)

/-- *Length is antitone along epimorphisms.* -/
theorem length_le_of_epi (f : X ⟶ Y) [Epi f] : length Y ≤ length X := by
  rw [length_eq_length_kernel_add f]
  exact le_add_self

/-- *A monomorphism between objects of the same finite length is an isomorphism.* -/
theorem isIso_of_mono_of_length_eq (f : X ⟶ Y) [Mono f] (h : length X = length Y)
    (hX : length X ≠ ⊤) : IsIso f := by
  have hc : length (cokernel f) = 0 := by
    have := length_eq_add_length_cokernel f
    rw [← h] at this
    exact (add_right_inj_of_ne_top hX).mp (this.symm.trans (add_zero _).symm)
  have : Epi f := (Preadditive.epi_iff_isZero_cokernel f).mpr (length_eq_zero_iff.mp hc)
  exact isIso_of_mono_of_epi f

/-- *An epimorphism between objects of the same finite length is an isomorphism.* -/
theorem isIso_of_epi_of_length_eq (f : X ⟶ Y) [Epi f] (h : length X = length Y)
    (hY : length Y ≠ ⊤) : IsIso f := by
  have hk : length (kernel f) = 0 := by
    have := length_eq_length_kernel_add f
    rw [h] at this
    exact (add_left_inj_of_ne_top hY).mp (this.symm.trans (zero_add _).symm)
  have : Mono f := (Preadditive.mono_iff_isZero_kernel f).mpr (length_eq_zero_iff.mp hk)
  exact isIso_of_mono_of_epi f

/-- *The image of a morphism is at most as long as its source.* -/
theorem length_image_le_left (f : X ⟶ Y) : length (image f) ≤ length X :=
  length_le_of_epi (factorThruImage f)

/-- *A morphism whose image is as long as its source is a monomorphism*, when the source has
finite length. -/
theorem mono_of_length_image_eq (f : X ⟶ Y) (h : length (image f) = length X)
    (hX : length X ≠ ⊤) : Mono f := by
  have := isIso_of_epi_of_length_eq (factorThruImage f) h.symm (h ▸ hX)
  rw [← image.fac f]
  infer_instance

/-- *A morphism whose image is as long as its target is an epimorphism*, when the target has
finite length. -/
theorem epi_of_length_image_eq (f : X ⟶ Y) (h : length (image f) = length Y)
    (hY : length Y ≠ ⊤) : Epi f := by
  have := isIso_of_mono_of_length_eq (image.ι f) h (h ▸ hY)
  rw [← image.fac f]
  infer_instance

/-- *{lean}`f` induces an isomorphism from the image of {lean}`g` onto the image of {lean}`h`* when
the image of $`g \gg f \gg h` has finite length and is at least as long as both. Precisely, let
$`g : M \longrightarrow X`, $`f : X \longrightarrow Y` and $`h : Y \longrightarrow Z` be morphisms.
If the image of $`g \gg f \gg h` has finite length, and is at least as long as the images of
{lean}`g` and of {lean}`h`, then the induced morphism {lean}`image.ι g ≫ f ≫ factorThruImage h` from
the image of {lean}`g` to the image of {lean}`h` is an isomorphism. -/
theorem isIso_image_ι_comp_comp_factorThruImage {M Z : C} {g : M ⟶ X} {f : X ⟶ Y} {h : Y ⟶ Z}
    (hfin : length (image (g ≫ f ≫ h)) ≠ ⊤) (hg : length (image g) ≤ length (image (g ≫ f ≫ h)))
    (hh : length (image h) ≤ length (image (g ≫ f ≫ h))) :
    IsIso (image.ι g ≫ f ≫ factorThruImage h) := by
  set θ := image.ι g ≫ f ≫ factorThruImage h
  -- `g ≫ f ≫ h` factors as `factorThruImage g ≫ θ ≫ image.ι h`, so its image is that of `θ`.
  have hV : length (image (g ≫ f ≫ h)) = length (image θ) :=
    length_image_eq_of_fac (e := factorThruImage g ≫ factorThruImage θ)
      (m := image.ι θ ≫ image.ι h) (by simp [θ])
  have hU := le_antisymm (length_image_le_left θ) (hg.trans hV.le)
  have hW := le_antisymm (length_image_le_right θ) (hh.trans hV.le)
  have := mono_of_length_image_eq θ hU (hU ▸ hV ▸ hfin)
  have := epi_of_length_image_eq θ hW (hW ▸ hV ▸ hfin)
  exact isIso_of_mono_of_epi θ

end Abelian

end CategoryTheory
