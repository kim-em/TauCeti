/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.DirectSum.Finsupp
import scripts.DocRoles

set_option doc.verso true

/-!
# Coproducts of modules as direct sums

The categorical coproduct $`\coprod_\iota M` of copies of a module $`M` in {name}`ModuleCat` $`R` is
the module $`\iota \to_0 M` of finitely supported families: Mathlib identifies the coproduct with
the direct sum ({name}`ModuleCat.coprodIsoDirectSum`), and the direct sum of copies of $`M` with
$`\iota \to_0 M` ({name}`finsuppLEquivDirectSum`). The resulting linear equivalence sends the
summand inclusion of index $`i` to {name}`Finsupp.single` $`i`.

For an arbitrary family, Mathlib's identification {name}`ModuleCat.coprodIsoDirectSum` of the
coproduct with the direct sum is natural: it carries the coproduct {forward_lean}`Sigma.map φ` of a
family of morphisms to the direct sum {name}`DirectSum.lmap` of the underlying linear maps.

## Main declarations

* {forward}`ModuleCat.coprodLinearEquivFinsupp`: the linear equivalence between $`\coprod_\iota M`
  and $`\iota \to_0 M` over $`R`.
* {forward}`ModuleCat.coprodLinearEquivFinsupp_ι_apply`,
  {forward}`ModuleCat.coprodLinearEquivFinsupp_symm_single`: it sends the summand inclusion of index
  $`i` to {name}`Finsupp.single` $`i`.
* {forward}`ModuleCat.coprodIsoDirectSum_hom_naturality`: {name}`ModuleCat.coprodIsoDirectSum`
  carries {forward_lean}`Sigma.map φ` to {name}`DirectSum.lmap`.
* {forward}`ModuleCat.piIsoPi_hom_apply`, {forward}`ModuleCat.piIsoPi_hom_naturality`,
  {forward}`ModuleCat.piIsoPi_inv_naturality`: dually, the coordinates of {name}`ModuleCat.piIsoPi`
  are the product projections, and it carries {forward_lean}`Pi.map φ` to {name}`LinearMap.piMap`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v w

namespace ModuleCat

variable {R : Type u} [Ring R] (M : ModuleCat.{max v w} R) (ι : Type v)

/-- The coproduct $`\coprod_\iota M` of copies of a module {lean}`M` is the module {lean}`ι →₀ M` of
finitely supported families, the summand of index $`i` going to the families supported at $`i`. -/
def coprodLinearEquivFinsupp : (∐ fun _ : ι ↦ M : ModuleCat.{max v w} R) ≃ₗ[R] (ι →₀ M) :=
  open scoped Classical in
  (coprodIsoDirectSum fun _ : ι ↦ M).toLinearEquiv.trans
    (finsuppLEquivDirectSum R M ι).symm

variable {M ι}

/-- {name}`ModuleCat.coprodLinearEquivFinsupp` sends {lean}`x` in the summand of index {lean}`i` to
the family supported at {lean}`i` with value {lean}`x`. -/
@[simp]
theorem coprodLinearEquivFinsupp_ι_apply (i : ι) (x : M) :
    coprodLinearEquivFinsupp M ι (Sigma.ι (fun _ : ι ↦ M) i x) = Finsupp.single i x := by
  classical
  rw [coprodLinearEquivFinsupp, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    ι_coprodIsoDirectSum_hom_apply, finsuppLEquivDirectSum_symm_lof]

/-- The inverse of {name}`ModuleCat.coprodLinearEquivFinsupp` sends the family supported at
{lean}`i` with value {lean}`x` to {lean}`x` in the summand of index {lean}`i`. -/
@[simp]
theorem coprodLinearEquivFinsupp_symm_single (i : ι) (x : M) :
    (coprodLinearEquivFinsupp M ι).symm (Finsupp.single i x) = Sigma.ι (fun _ : ι ↦ M) i x := by
  rw [LinearEquiv.symm_apply_eq, coprodLinearEquivFinsupp_ι_apply]

/-- Under {name}`coprodIsoDirectSum`, the coproduct of a family of morphisms is the direct sum
{name}`DirectSum.lmap` of the underlying linear maps. -/
@[reassoc]
theorem coprodIsoDirectSum_hom_naturality [DecidableEq ι] {Z Z' : ι → ModuleCat.{max v w} R}
    (φ : ∀ i, Z i ⟶ Z' i) :
    Limits.Sigma.map φ ≫ (coprodIsoDirectSum Z').hom =
      (coprodIsoDirectSum Z).hom ≫ ofHom (DirectSum.lmap fun i ↦ (φ i).hom) := by
  ext i x : 3
  simp [ι_coprodIsoDirectSum_hom_apply]

section product

/-- The {lean}`i`-th coordinate of the image under {name}`ModuleCat.piIsoPi` of an element of the
categorical product is its {lean}`i`-th projection. -/
theorem piIsoPi_hom_apply (Z : ι → ModuleCat.{max v w} R) [HasProduct Z] (x : ↑(∏ᶜ Z)) (i : ι) :
    (piIsoPi Z).hom x i = Pi.π Z i x := by
  simpa using piIsoPi_hom_ker_subtype_apply Z i x

/-- Under {name}`piIsoPi`, the product {name}`LinearMap.piMap` of a family of linear maps is the
product {forward_lean}`Pi.map φ` of the corresponding morphisms. -/
@[reassoc]
theorem piIsoPi_inv_naturality {Z Z' : ι → ModuleCat.{max v w} R} [HasProduct Z] [HasProduct Z']
    (φ : ∀ i, Z i ⟶ Z' i) :
    (piIsoPi Z).inv ≫ Limits.Pi.map φ =
      ofHom (LinearMap.piMap fun i ↦ (φ i).hom) ≫ (piIsoPi Z').inv := by
  refine Pi.hom_ext _ _ fun i ↦ ?_
  simp only [Category.assoc, Pi.map_π, piIsoPi_inv_kernel_ι, reassoc_of% piIsoPi_inv_kernel_ι]
  ext
  simp

/-- {forward_lean}`Pi.map φ` sends the element of the categorical product with coordinates $`b(i)`
to the element with coordinates $`\varphi(i, b(i))`. -/
theorem piIsoPi_inv_naturality_apply {Z Z' : ι → ModuleCat.{max v w} R} [HasProduct Z]
    [HasProduct Z'] (φ : ∀ i, Z i ⟶ Z' i) (b : ∀ i, Z i) :
    Limits.Pi.map φ ((piIsoPi Z).inv b) = (piIsoPi Z').inv fun i ↦ φ i (b i) :=
  ConcreteCategory.congr_hom (piIsoPi_inv_naturality φ) b

/-- Under {name}`piIsoPi`, the product {forward_lean}`Pi.map φ` of a family of morphisms is the
product {name}`LinearMap.piMap` of the underlying linear maps. -/
@[reassoc]
theorem piIsoPi_hom_naturality {Z Z' : ι → ModuleCat.{max v w} R} [HasProduct Z] [HasProduct Z']
    (φ : ∀ i, Z i ⟶ Z' i) :
    Limits.Pi.map φ ≫ (piIsoPi Z').hom =
      (piIsoPi Z).hom ≫ ofHom (LinearMap.piMap fun i ↦ (φ i).hom) := by
  simp [← cancel_epi (piIsoPi Z).inv, piIsoPi_inv_naturality_assoc]

end product

end ModuleCat
