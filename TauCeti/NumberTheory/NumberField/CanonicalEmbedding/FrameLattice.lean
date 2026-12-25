/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MixedImage
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The lattice $`E^n \cap x \hat{O}^n` of an adelic matrix

Let $`E` be a number field, $`\mathbb{A}_f` its finite adeles, {forward_lean}`Ô` the integral ones
and $`n` a finite type. For $`x \in \operatorname{GL}_n(\mathbb{A}_f)` the $`\mathcal{O} E`-module
$`E^n \cap x \hat{O}^n` ({name}`Matrix.GeneralLinearGroup.frameLattice`) is finitely generated and
spans $`E^n`, so its image in $`(E \otimes \mathbb{R})^n`, the coordinatewise mixed embedding
{name}`Submodule.mixedImage`, is discrete and a full lattice. Finite generation comes from a common
denominator: if $`d \ne 0` in $`\mathcal{O} E` makes $`d \cdot x` integral, the module lies in
$`d^{-1} \mathcal{O}_E^n`, whose mixed image is discrete because $`\mathcal{O} E` is discrete in
$`E \otimes \mathbb{R}`. The matrix $`x` itself does not act on $`(E \otimes \mathbb{R})^n`.

## Main results

* {forward}`Matrix.GeneralLinearGroup.isZLattice_mixedImage_frameLattice`: the image of
  $`E^n \cap x \hat{O}^n` in $`(E \otimes \mathbb{R})^n` is a full lattice.

## References

* the folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
  [Lib/Shimura/Uniformisation/AdelicFrames](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/Lib/Shimura/Uniformisation/AdelicFrames.lean).
-/

public section
noncomputable section

open scoped NumberField NumberField.AdeleRing

namespace Matrix.GeneralLinearGroup

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

open scoped Classical in
/-- *The image of $`E^n \cap x \hat{O}^n` in $`(E \otimes \mathbb{R})^n` is a full lattice* for
every $`x \in \operatorname{GL}_n(\mathbb{A}_f)`: it is discrete because the module is finitely
generated, and spans because the module spans $`E^n`. -/
theorem isZLattice_mixedImage_frameLattice (x : GL n 𝔸ᶠ[E]) :
    IsZLattice ℝ x.frameLattice.mixedImage :=
  Submodule.isZLattice_mixedImage x.span_frameLattice_eq_top

end Matrix.GeneralLinearGroup
