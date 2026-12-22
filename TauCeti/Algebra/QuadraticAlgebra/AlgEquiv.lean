/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.AlgHom
public import TauCeti.FieldTheory.SquareClassGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms between the models $`R(\sqrt{d})`

For a commutative ring $`R` and a unit $`u` with $`d = u^2 e`, rescaling the generator gives an
explicit $`R`-algebra isomorphism {forward}`QuadraticAlgebra.smulOmegaEquiv` applied to $`u` and
$`h` from $`\operatorname{QuadraticAlgebra}(R, d, 0)` to
$`\operatorname{QuadraticAlgebra}(R, e, 0)`, sending $`\omega` to $`u \cdot \omega`; its inverse
sends $`\omega` to $`u^{-1} \cdot \omega`. These isomorphisms are closed under inverse and
composition. When $`2` is regular in $`R` every isomorphism between the two models is of this form,
because an isomorphism preserves traces and norms ({name}`QuadraticAlgebra.trace_algHom_omega`,
{name}`QuadraticAlgebra.norm_algHom_omega`). Over a field of characteristic other than $`2` this
recovers the classification of the models $`K(\sqrt{d})`, for nonzero $`d`, by the class of $`d` in
the square-class group $`K^x / (K^x)^2`.

The isomorphisms are the specialisation of Mathlib's change of generator
{name}`QuadraticAlgebra.changeGeneratorEquiv` to $`\omega \mapsto u \cdot \omega`. The square-class
criterion is the $`b = 0` form of Mathlib's classification of quadratic algebras by their
discriminant modulo unit squares,
{name (scope := "Mathlib.Algebra.QuadraticAlgebra.Discriminant")}`QuadraticAlgebra.nonempty_algEquiv_iff_of_invertible_two`,
read in the square-class group; its squarefree-integer form over $`\mathbb{Q}` is
{name (scope := "Mathlib.Algebra.QuadraticAlgebra.Rat")}`QuadraticAlgebra.Rat.nonempty_algEquiv_iff`.

## Main definitions and results

* {forward}`QuadraticAlgebra.smulOmegaEquiv`: the isomorphism $`R(\sqrt{d}) \simeq_{R} R(\sqrt{e})`
  as $`R`-algebras, $`\omega \mapsto u \cdot \omega`, for $`d = u^2 e`, with
  {forward (full := QuadraticAlgebra.smulOmegaEquiv_omega)}`smulOmegaEquiv_omega` and
  {forward (full := QuadraticAlgebra.smulOmegaEquiv_symm_omega)}`smulOmegaEquiv_symm_omega` giving
  its values on the generator in both directions.
* {forward}`QuadraticAlgebra.smulOmegaEquiv_symm`, {forward}`QuadraticAlgebra.smulOmegaEquiv_trans`,
  {forward}`QuadraticAlgebra.smulOmegaEquiv_one`: inverse, composition and identity.
* {forward}`QuadraticAlgebra.exists_eq_smulOmegaEquiv`: if $`2` is regular, every isomorphism
  $`R(\sqrt{d}) \simeq_{R} R(\sqrt{e})` as $`R`-algebras is
  {forward (full := QuadraticAlgebra.smulOmegaEquiv)}`smulOmegaEquiv` applied to $`u` and $`h` for
  the unit $`u = \operatorname{im}(f(\omega))`.
* {forward}`QuadraticAlgebra.nonempty_algEquiv_iff_exists_eq_sq_mul`: if $`2` is regular,
  $`R(\sqrt{d}) \simeq_{R} R(\sqrt{e})` as $`R`-algebras exactly when $`d = u^2 e` for a unit $`u`.
* {forward}`QuadraticAlgebra.nonempty_algEquiv_iff_squareClass_eq`: over a field with $`2 \ne 0`,
  for nonzero $`d` and $`e`, $`K(\sqrt{d}) \simeq_{K} K(\sqrt{e})` as $`K`-algebras exactly when
  $`d` and $`e` have the same square class.
-/

public section

namespace QuadraticAlgebra

section CommRing

variable {R : Type*} [CommRing R] {c d e : R}

/-- *Rescaling the generator.* For a unit {lean}`u` with $`d = u^2 e`, the {lean}`R`-algebra
isomorphism {lean}`QuadraticAlgebra R d 0 ≃ₐ[R] QuadraticAlgebra R e 0` sending $`\omega` to
$`u \cdot \omega`, so that $`x + y\omega \mapsto x + (u y)\omega`. -/
def smulOmegaEquiv (u : Rˣ) (h : d = u ^ 2 * e) :
    QuadraticAlgebra R d 0 ≃ₐ[R] QuadraticAlgebra R e 0 :=
  changeGeneratorEquiv e 0 u 0 (by rw [h]; ring) (by ring)

@[simp]
theorem smulOmegaEquiv_apply_re (u : Rˣ) (h : d = u ^ 2 * e) (z : QuadraticAlgebra R d 0) :
    (smulOmegaEquiv u h z).re = z.re := by
  simp [smulOmegaEquiv]

@[simp]
theorem smulOmegaEquiv_apply_im (u : Rˣ) (h : d = u ^ 2 * e) (z : QuadraticAlgebra R d 0) :
    (smulOmegaEquiv u h z).im = u * z.im := by
  simp [smulOmegaEquiv, mul_comm]

/-- {lean}`smulOmegaEquiv u h` sends the generator $`\omega` to $`u \cdot \omega`. -/
@[simp]
theorem smulOmegaEquiv_omega (u : Rˣ) (h : d = u ^ 2 * e) :
    smulOmegaEquiv u h ω = (u : R) • ω := by
  ext <;> simp

@[simp]
theorem smulOmegaEquiv_symm_apply_re (u : Rˣ) (h : d = u ^ 2 * e) (z : QuadraticAlgebra R e 0) :
    ((smulOmegaEquiv u h).symm z).re = z.re := by
  simpa using (smulOmegaEquiv_apply_re u h ((smulOmegaEquiv u h).symm z)).symm

@[simp]
theorem smulOmegaEquiv_symm_apply_im (u : Rˣ) (h : d = u ^ 2 * e) (z : QuadraticAlgebra R e 0) :
    ((smulOmegaEquiv u h).symm z).im = (u⁻¹ : Rˣ) * z.im := by
  have := smulOmegaEquiv_apply_im u h ((smulOmegaEquiv u h).symm z)
  rw [AlgEquiv.apply_symm_apply] at this
  rw [this, Units.inv_mul_cancel_left]

/-- The inverse of {lean}`smulOmegaEquiv u h` sends the generator $`\omega` to
$`u^{-1} \cdot \omega`. -/
@[simp]
theorem smulOmegaEquiv_symm_omega (u : Rˣ) (h : d = u ^ 2 * e) :
    (smulOmegaEquiv u h).symm ω = ((u⁻¹ : Rˣ) : R) • ω := by
  ext <;> simp

/-- The inverse of rescaling the generator by {lean}`u` is rescaling it by $`u^{-1}`. -/
theorem smulOmegaEquiv_symm (u : Rˣ) (h : d = u ^ 2 * e) :
    (smulOmegaEquiv u h).symm =
      smulOmegaEquiv u⁻¹ (by rw [h, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]) :=
  AlgEquiv.ext fun z => by ext <;> simp

/-- Rescaling the generator by {lean}`u` and then by {lean}`v` is rescaling it by $`u \cdot v`. -/
@[simp]
theorem smulOmegaEquiv_trans (u v : Rˣ) (h : d = u ^ 2 * e) (h' : e = v ^ 2 * c) :
    (smulOmegaEquiv u h).trans (smulOmegaEquiv v h') =
      smulOmegaEquiv (u * v) (by rw [h, h', Units.val_mul]; ring) :=
  AlgEquiv.ext fun z => by
    ext
    · simp
    · simp only [AlgEquiv.trans_apply, smulOmegaEquiv_apply_im, Units.val_mul]
      ring

/-- Rescaling the generator by $`1` is the identity. -/
@[simp]
theorem smulOmegaEquiv_one (h : d = (1 : Rˣ) ^ 2 * d) :
    smulOmegaEquiv (1 : Rˣ) h = AlgEquiv.refl :=
  AlgEquiv.ext fun z => by ext <;> simp

/-- *Every isomorphism of the models rescales the generator.* If $`2` is regular in {lean}`R`, every
{lean}`R`-algebra isomorphism {lean}`f : QuadraticAlgebra R d 0 ≃ₐ[R] QuadraticAlgebra R e 0` is
{forward (full := QuadraticAlgebra.smulOmegaEquiv)}`smulOmegaEquiv` applied to $`u` and $`h` for the
unit $`u = \operatorname{im}(f(\omega))`: the image of $`\omega` has trace $`0` and norm $`-d`, so
it is $`u \cdot \omega` with $`d = u^2 e`. -/
theorem exists_eq_smulOmegaEquiv (h2 : IsRegular (2 : R))
    (f : QuadraticAlgebra R d 0 ≃ₐ[R] QuadraticAlgebra R e 0) :
    ∃ (u : Rˣ) (h : d = u ^ 2 * e), (u : R) = (f ω).im ∧ f = smulOmegaEquiv u h := by
  set u := (isUnit_im_omega_of_algEquiv f).unit
  have hu : (u : R) = (f ω).im := IsUnit.unit_spec _
  have htr := trace_algHom_omega f.toAlgHom f.injective
  have hnm := norm_algHom_omega f.toAlgHom f.injective
  rw [AlgEquiv.toAlgHom_apply, trace_def] at htr
  rw [AlgEquiv.toAlgHom_apply, norm_def] at hnm
  have hre : (f ω).re = 0 := h2.left (by simpa using htr)
  have h : d = u ^ 2 * e := by
    rw [hu]
    linear_combination hnm - (f ω).re * hre
  refine ⟨u, h, hu, AlgEquiv.coe_toAlgHom_injective (algHom_ext ?_)⟩
  ext <;> simp [hre, hu]

/-- *Isomorphism of the models up to unit squares.* If $`2` is regular in {lean}`R`, the models
{lean}`QuadraticAlgebra R d 0` and {lean}`QuadraticAlgebra R e 0` are isomorphic exactly when
$`d = u^2 e` for a unit $`u`. -/
theorem nonempty_algEquiv_iff_exists_eq_sq_mul (h2 : IsRegular (2 : R)) :
    Nonempty (QuadraticAlgebra R d 0 ≃ₐ[R] QuadraticAlgebra R e 0) ↔
      ∃ u : Rˣ, d = u ^ 2 * e :=
  ⟨fun ⟨f⟩ => (exists_eq_smulOmegaEquiv h2 f).imp fun _ ⟨h, _⟩ => h,
    fun ⟨u, h⟩ => ⟨smulOmegaEquiv u h⟩⟩

end CommRing

section Field

open TauCeti

variable {K : Type*} [Field K] [NeZero (2 : K)] {d e : K}

/-- *The square-class classification of the models.* Over a field with $`2 \ne 0`, for nonzero
{lean}`d` and {lean}`e`, the models {lean}`QuadraticAlgebra K d 0` and
{lean}`QuadraticAlgebra K e 0` of $`K(\sqrt{d})` and $`K(\sqrt{e})` are isomorphic exactly when
{lean}`d` and {lean}`e` have the same class in $`K^x / (K^x)^2`. -/
theorem nonempty_algEquiv_iff_squareClass_eq (hd : d ≠ 0) (he : e ≠ 0) :
    Nonempty (QuadraticAlgebra K d 0 ≃ₐ[K] QuadraticAlgebra K e 0) ↔
      squareClass (Units.mk0 d hd) = squareClass (Units.mk0 e he) := by
  rw [nonempty_algEquiv_iff_exists_eq_sq_mul (.of_ne_zero two_ne_zero),
    squareClass_eq_iff_isSquare_mul]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u * Units.mk0 e he, Units.ext (by simp; ring)⟩
  · rintro ⟨r, hr⟩
    refine ⟨r * (Units.mk0 e he)⁻¹, ?_⟩
    have hr' : d * e = r * r := by simpa using congrArg Units.val hr
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    linear_combination hr'
end Field

end QuadraticAlgebra
