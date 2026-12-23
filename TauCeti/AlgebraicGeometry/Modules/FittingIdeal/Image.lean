/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.Modules.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import scripts.DocRoles

set_option doc.verso true

/-!
# Zeroth Fitting ideal of a cokernel in the structure sheaf

For any morphism $`\varphi : M \longrightarrow \mathcal{O}_X` from a quasi-coherent
$`\mathcal{O}_X`-module into the structure sheaf, the cokernel $`\operatorname{cokernel}(\varphi)`
is a quasi-coherent module of finite type whose sections over an affine open $`U` identify with
$`\Gamma(X, U) / \operatorname{imageIdeal}(\varphi, U)`. Since $`\operatorname{Fitt}_0(R / I) = I`,
the image ideal sheaf {forward}`AlgebraicGeometry.Scheme.Modules.Hom.imageIdealSheaf` of φ agrees
with the zeroth Fitting ideal sheaf $`\operatorname{Fitt}_0(\operatorname{cokernel}(\varphi))`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.Hom.imageIdealSheaf_eq_fittingIdeal_cokernel`:
  $`\operatorname{imageIdealSheaf}(\varphi) = \operatorname{Fitt}_0(\operatorname{cokernel}(\varphi))`
  for any morphism $`\varphi : M \longrightarrow \mathbb{1}_{\operatorname{Modules}(X)}` from a
  quasi-coherent $`\mathcal{O}_X`-module.

## References

* [The Stacks Project, Tag 0C3C](https://stacks.math.columbia.edu/tag/0C3C) (Fitting ideals of
  finite-type quasi-coherent modules).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules.Hom

universe u

noncomputable section

/-- The image ideal sheaf of a morphism {lean}`φ : M ⟶ 𝟙_ X.Modules` from a quasi-coherent
$`\mathcal{O}_X`-module equals the zeroth Fitting ideal sheaf of {lean}`cokernel φ`. -/
theorem imageIdealSheaf_eq_fittingIdeal_cokernel {X : Scheme.{u}} {M : X.Modules}
    [M.IsQuasicoherent] (φ : M ⟶ 𝟙_ X.Modules) :
    φ.imageIdealSheaf =
      (cokernel φ).fittingIdeal
        (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 := by
  apply Scheme.IdealSheafData.ext
  funext U
  have := (cokernel φ).finite_sections_of_isAffineOpen U.val U.property
  let eUnit :
      Γ(X, U.val) ≃ₗ[Γ(X, U.val)] (Scheme.Modules.sectionsFunctor U.val).obj (𝟙_ X.Modules) :=
    LinearEquiv.refl Γ(X, U.val) _
  have hI : Submodule.map eUnit.toLinearMap (φ.imageIdeal U.val) =
      LinearMap.range ((Scheme.Modules.sectionsFunctor U.val).map φ).hom := by
    ext s
    exact ⟨fun ⟨_, hx, rfl⟩ ↦ φ.mem_imageIdeal.mp hx,
      fun ⟨t, ht⟩ ↦ ⟨s, φ.mem_imageIdeal.mpr ⟨t, ht⟩, rfl⟩⟩
  let e : (Γ(X, U.val) ⧸ φ.imageIdeal U.val) ≃ₗ[Γ(X, U.val)] Γ(cokernel φ, U.val) :=
    (Submodule.Quotient.equiv _ _ eUnit hI).trans
      (TauCeti.AlgebraicGeometry.cokernelSectionsEquiv φ U)
  rw [φ.imageIdealSheaf_ideal U, Scheme.Modules.fittingIdeal_ideal]
  exact (TauCeti.fittingIdeal_quotient_zero (φ.imageIdeal U.val)).symm.trans
    (TauCeti.fittingIdeal_congr e 0)

end

end AlgebraicGeometry.Scheme.Modules.Hom
