/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars to the quotient by an ideal

For an ideal $`J` of a commutative ring $`R` and an $`R`-module $`M`, extending scalars of $`M`
along the quotient map $`R \to R / J` gives $`(R / J) \otimes_{R} M \simeq M / J \cdot M`, as
$`R / J`-modules.

## Main declarations

* {forward}`Ideal.extendScalarsMkEquivQuotSMul` applied to $`J` and $`M`: the $`R / J`-linear
  isomorphism between the extension of scalars of $`M` along {name}`Ideal.Quotient.mk` applied to
  $`J` and $`M / J \cdot M`.
* {forward}`Ideal.not_isZero_extendScalars_mk_of_ne_top`: for $`J \ne \top`, the extension of
  scalars of $`R` along $`R \to R / J` is nonzero.
* {forward}`Ideal.extendScalars_mk_map_ofHom_mulLeft_eq_zero`: for $`r \in J`, multiplication by
  $`r` on $`R` reduces to zero along $`R \to R / J`.
* {forward}`Ideal.extendScalars_mk_map_eq_zero_iff`: a linear map reduces to zero along
  $`R \to R / J` exactly when its range lies in $`J` times its target.
* {forward}`Ideal.oneTmul_mk_surjective`, {forward}`Ideal.oneTmul_mk_eq_zero_iff` and
  {forward}`Ideal.oneTmul_mk_mem_map_smul_top`: the reduction map $`m \mapsto 1 \otimes m`
  ({name}`ModuleCat.ExtendScalars.oneTmul`) along $`R \to R / J` is surjective, has kernel
  $`J \cdot M`, and sends $`I \cdot M` into the multiples of the image of $`I`.
-/

public section

open CategoryTheory

universe u v

namespace Ideal

variable {R : Type u} [CommRing R] (J : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]

/-- The extension of scalars of an {lean}`R`-module {lean}`M` along $`R \to R / J` is
$`M / J \cdot M`, as $`R / J`-modules. -/
noncomputable def extendScalarsMkEquivQuotSMul :
    (ModuleCat.extendScalars.{u, u, v} (Ideal.Quotient.mk J)).obj (ModuleCat.of R M) ≃ₗ[R ⧸ J]
      M ⧸ (J • ⊤ : Submodule R M) :=
  -- Identify the extension of scalars with `(R ⧸ J) ⊗[R] M`
  -- (`ModuleCat.extendScalarsAlgebraMapIso`), then apply `TensorProduct.quotTensorEquivQuotSMul`,
  -- which is `R ⧸ J`-linear because `R → R ⧸ J` is surjective.
  (ModuleCat.extendScalarsAlgebraMapIso (S := R ⧸ J) (ModuleCat.of R M)).toLinearEquiv ≪≫ₗ
    (TensorProduct.quotTensorEquivQuotSMul M J).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective

/-- {name}`Ideal.extendScalarsMkEquivQuotSMul` sends {lean}`Ideal.Quotient.mk J r ⊗ₜ[R] m` to the
class of $`r \cdot m`. -/
@[simp]
theorem extendScalarsMkEquivQuotSMul_mk_tmul (r : R) (m : M) :
    extendScalarsMkEquivQuotSMul J M
        (Ideal.Quotient.mk J r ⊗ₜ[R] m :
          (ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj (ModuleCat.of R M)) =
      Submodule.Quotient.mk (r • m) :=
  -- The first factor sends `r ⊗ m` to `r ⊗ m`, and the second sends that to the class of `r • m`.
  (congrArg (TensorProduct.quotTensorEquivQuotSMul M J)
    (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (S := R ⧸ J) (ModuleCat.of R M)
      (Ideal.Quotient.mk J r) m)).trans (TensorProduct.quotTensorEquivQuotSMul_mk_tmul J r m)

variable {J} in
/-- Extension of scalars along $`R \to R / J` kills a linear map {lean}`φ` exactly when the range of
{lean}`φ` lies in {lean}`J` times its target. -/
theorem extendScalars_mk_map_eq_zero_iff {N P : ModuleCat.{v} R} (φ : N ⟶ P) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk J)).map φ = 0 ↔
      LinearMap.range φ.hom ≤ J • (⊤ : Submodule R P) := by
  -- Identify the extension of scalars of `φ` with its base change `(R ⧸ J) ⊗ φ`.
  -- The ring map `algebraMap R (R ⧸ J)` is `Ideal.Quotient.mk J` by definition, so the naturality
  -- square of `ModuleCat.extendScalarsAlgebraMapIso` applies to the extension along the latter.
  rw [← LinearMap.baseChange_quotient_eq_zero_iff, ← Preadditive.IsIso.comp_right_eq_zero _
    (ModuleCat.extendScalarsAlgebraMapIso (S := R ⧸ J) P).hom]
  refine (Eq.congr_left (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality φ)).trans ?_
  rw [Preadditive.IsIso.comp_left_eq_zero]
  exact ⟨fun h ↦ by simpa using congrArg ModuleCat.Hom.hom h, fun h ↦ by simp [h]⟩

variable {J} in
/-- The extension of scalars of the regular module along $`R \to R / J` is nonzero when
$`J \ne \top`. -/
theorem not_isZero_extendScalars_mk_of_ne_top (hJ : J ≠ ⊤) :
    ¬ Limits.IsZero ((ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj (ModuleCat.of R R)) := by
  intro h
  have := ModuleCat.subsingleton_of_isZero h
  have : Subsingleton (R ⧸ (J • ⊤ : Submodule R R)) :=
    (extendScalarsMkEquivQuotSMul J R).symm.injective.subsingleton
  exact hJ (by simpa using Submodule.Quotient.subsingleton_iff.1 this)

variable {J} in
/-- For $`r \in J`, extending scalars along $`R \to R / J` sends multiplication by {lean}`r` on
{lean}`R` to the zero map. -/
@[simp]
theorem extendScalars_mk_map_ofHom_mulLeft_eq_zero {r : R} (hr : r ∈ J) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk J)).map
      (ModuleCat.ofHom (LinearMap.mulLeft R r)) = 0 := by
  have h : ModuleCat.ofHom (LinearMap.mulLeft R r) = r • 𝟙 (ModuleCat.of R R) := by
    ext; simp
  rw [h, ModuleCat.extendScalars_map_smul_id, Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_smul]

section OneTmul

variable {M' : ModuleCat.{v} R}

/-- {name}`Ideal.extendScalarsMkEquivQuotSMul` sends the reduction $`1 \otimes m` of {lean}`m` to
the class of {lean}`m`. -/
@[simp]
theorem extendScalarsMkEquivQuotSMul_oneTmul (m : M') :
    extendScalarsMkEquivQuotSMul J M' (ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk J) M' m) =
      Submodule.Quotient.mk m := by
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ← (Ideal.Quotient.mk J).map_one]
  exact (extendScalarsMkEquivQuotSMul_mk_tmul J M' 1 m).trans (congrArg _ (one_smul R m))

/-- Every element of the extension of scalars of $`M` along $`R \to R / J` is a reduction
$`1 \otimes m`. -/
theorem oneTmul_mk_surjective :
    Function.Surjective (ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk J) M') := fun z ↦ by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (extendScalarsMkEquivQuotSMul J M' z)
  exact ⟨m, (extendScalarsMkEquivQuotSMul J M').injective
    ((extendScalarsMkEquivQuotSMul_oneTmul J m).trans hm)⟩

/-- The reduction $`1 \otimes m` of {lean}`m` along $`R \to R / J` is zero exactly when
$`m \in J \cdot M`. -/
@[simp]
theorem oneTmul_mk_eq_zero_iff (m : M') :
    ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk J) M' m = 0 ↔
      m ∈ (J • ⊤ : Submodule R M') := by
  rw [← (extendScalarsMkEquivQuotSMul J M').map_eq_zero_iff, extendScalarsMkEquivQuotSMul_oneTmul,
    Submodule.Quotient.mk_eq_zero]

variable {J} in
/-- For $`m \in I \cdot M`, the reduction $`1 \otimes m` of {lean}`m` along $`R \to R / J` is a
multiple of the image of {lean}`I` in $`R / J`. -/
theorem oneTmul_mk_mem_map_smul_top {I : Ideal R} {m : M'} (hm : m ∈ (I • ⊤ : Submodule R M')) :
    ModuleCat.ExtendScalars.oneTmul (Ideal.Quotient.mk J) M' m ∈
      (I.map (Ideal.Quotient.mk J) • ⊤ :
        Submodule (R ⧸ J) ((ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj M')) := by
  refine Submodule.smul_induction_on hm (fun a ha m _ ↦ ?_) fun m m' hm hm' ↦ ?_
  · rw [map_smulₛₗ]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial
  · rw [map_add]
    exact add_mem hm hm'

end OneTmul

end Ideal
