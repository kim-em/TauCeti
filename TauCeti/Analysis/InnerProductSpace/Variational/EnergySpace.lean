/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Normed.Operator.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy space of a coercive Hermitian form

Let $`a`, a continuous conjugate-linear map from $`V` to the continuous $`\mathbb{k}`-linear
functionals on $`V`, be a bounded sesquilinear form on a normed space $`V` over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, conjugate linear in its first argument, which is
Hermitian, $`a(u, v) = \operatorname{star}(a(v, u))`, and coercive,
$`c \|u\|^2 \le \operatorname{re}(a(u, u))` for some $`c > 0`. Such a form is an inner product on
$`V`. Its norm $`\sqrt{\operatorname{re}(a(u, u))}` is equivalent to the norm of $`V`, by

$`c \|u\|^2 \le \operatorname{re}(a(u, u)) \le \|a\| \|u\|^2`.

The *energy space* of $`a` is $`V` equipped with this inner product. It is the setting in which
variational spectral theory proves, under additional spectral hypotheses, that eigenvectors are
orthogonal for the energy inner product and that expansions in them converge in the energy norm.
Since the two norms are equivalent, the energy space has the same topology as $`V`, and it is
complete when $`V` is.

Formally, the form supplies an {name}`InnerProductSpace.Core` on the type synonym, and Mathlib's
{name}`InnerProductSpace.Core.toNormedAddCommGroup` and {name}`InnerProductSpace.ofCore` supply its
normed group and inner product space instances.

## Main declarations

In the formulas below, $`a` is a bundled {forward}`TauCeti.CoerciveHermitianForm` and
{forward}`TauCeti.CoerciveHermitianForm.form` of $`a` is its underlying sesquilinear form.

* {forward}`TauCeti.CoerciveHermitianForm` (over 𝕜, on V): a bounded Hermitian sesquilinear form on
  $`V` together with the existence of a positive coercivity constant. The existence is a proposition
  and no particular constant is stored, so the structure is determined by its form
  ({forward}`TauCeti.CoerciveHermitianForm.ext`).
* {forward}`TauCeti.CoerciveHermitianForm.EnergySpace` of $`a`: a copy of $`V` with the inner
  product {forward}`TauCeti.CoerciveHermitianForm.form` of $`a`, a {name}`NormedAddCommGroup` and an
  {forward_lean}`InnerProductSpace 𝕜`, complete when $`V` is.
* {forward}`TauCeti.CoerciveHermitianForm.toEnergySpace` of $`a`, a continuous 𝕜-linear
  equivalence from $`V` to {forward}`TauCeti.CoerciveHermitianForm.EnergySpace` of $`a`: the
  identity of $`V`, with
  $`\langle \operatorname{toEnergySpace}_a(u), \operatorname{toEnergySpace}_a(v)\rangle_𝕜 = a(u, v)`
  ({forward}`TauCeti.CoerciveHermitianForm.inner_toEnergySpace`) and the two-sided norm bounds
  {forward}`TauCeti.CoerciveHermitianForm.sqrt_mul_norm_le_norm_toEnergySpace` and
  {forward}`TauCeti.CoerciveHermitianForm.norm_toEnergySpace_le`.
* {forward}`TauCeti.CoerciveHermitianForm.sqrt_mul_norm_toEnergySpace_le`: the energy norms of two
  coercive Hermitian forms on the same space bound each other.
* {forward}`TauCeti.CoerciveHermitianForm.toEnergySpace_eq_toDual_symm_iff`: on a Banach space, $`u`
  solves $`a(u, v) = \ell(v)` for every $`v` exactly when the image of $`u` under
  {forward}`TauCeti.CoerciveHermitianForm.toEnergySpace` of $`a` is the Riesz representative, in the
  energy space, of $`\mathcal{l}` pulled back along {name}`ContinuousLinearEquiv.symm` of
  {forward}`TauCeti.CoerciveHermitianForm.toEnergySpace` of $`a`.
* {forward}`TauCeti.CoerciveHermitianForm.isUnit_continuousLinearMapOfBilin`: when $`V` is a Hilbert
  space, the Fréchet–Riesz operator of {forward}`TauCeti.CoerciveHermitianForm.form` of $`a` is
  invertible, so the Lax–Milgram solution maps of {forward}`TauCeti.CoerciveHermitianForm.form` of
  $`a` are defined.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_, Springer,
  2011, §5.3 (the Lax–Milgram theorem; for a symmetric form, $`a` is an equivalent inner product
  and the theorem reduces to the Riesz–Fréchet representation).
* J. K. Hunter, _Notes on Partial Differential Equations_, Chapter 4, Theorem 4.20.
-/

public section

noncomputable section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

/-- A *coercive Hermitian form* on a normed space {lean}`V` over {lean}`𝕜`: a bounded sesquilinear
form $`\operatorname{form}` of type {lean}`V →L⋆[𝕜] V →L[𝕜] 𝕜`, conjugate linear in its first
argument, with $`\operatorname{form}(u, v) = \operatorname{star}(\operatorname{form}(v, u))` and
$`c \|u\|^2 \le \operatorname{re}(\operatorname{form}(u, u))` for some $`c > 0`. The coercivity
constant is only asserted to exist, so a coercive Hermitian form is determined by its form. -/
@[ext]
structure CoerciveHermitianForm (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] where
  /-- The underlying bounded sesquilinear form. -/
  form : V →L⋆[𝕜] V →L[𝕜] 𝕜
  /-- The form is Hermitian. -/
  form_apply_eq_star : ∀ u v, form u v = star (form v u)
  /-- The form is coercive, with some positive constant. -/
  exists_coercive : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ re (form u u)

namespace CoerciveHermitianForm

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  (a : CoerciveHermitianForm 𝕜 V)

/-- The diagonal real part of a coercive Hermitian form is nonnegative. -/
theorem re_form_apply_self_nonneg (u : V) : 0 ≤ re (a.form u u) := by
  obtain ⟨c, hc, hcoer⟩ := a.exists_coercive
  exact InnerProductSpace.re_apply_self_nonneg_of_coercive a.form hc.le hcoer u

/-- A coercive Hermitian form vanishes on the diagonal only at $`0`. -/
@[simp]
theorem form_apply_self_eq_zero_iff {u : V} : a.form u u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
  obtain ⟨c, hc, hcoer⟩ := a.exists_coercive
  exact InnerProductSpace.eq_zero_of_re_apply_self_nonpos_of_coercive a.form hc hcoer
    (by simp [hu])

/-! ### The energy space -/

/-- The *energy space* of a coercive Hermitian form $`a` on {lean}`V`: a copy of {lean}`V` whose
inner product is $`a`. It is a {name}`NormedAddCommGroup` and an {lean}`InnerProductSpace 𝕜`,
complete when {lean}`V` is, and {forward}`TauCeti.CoerciveHermitianForm.toEnergySpace` of $`a`
identifies it with {lean}`V`. -/
def EnergySpace (_a : CoerciveHermitianForm 𝕜 V) : Type _ := V

instance : AddCommGroup a.EnergySpace := inferInstanceAs (AddCommGroup V)

instance : Module 𝕜 a.EnergySpace := inferInstanceAs (Module 𝕜 V)

/-- The identity of {lean}`V`, as a linear equivalence onto the energy space. -/
private def toEnergySpaceₗ : V ≃ₗ[𝕜] a.EnergySpace := LinearEquiv.refl 𝕜 V

/-- The inner product core of the energy space: the form {lean}`a.form`, read on the underlying
vectors of {lean}`V`. It only builds the instances below; use {forward}`inner_toEnergySpace` and
{forward}`inner_eq_form` to compute the resulting inner product. -/
@[instance_reducible]
def innerProductCore : InnerProductSpace.Core 𝕜 a.EnergySpace where
  inner x y := a.form (a.toEnergySpaceₗ.symm x) (a.toEnergySpaceₗ.symm y)
  conj_inner_symm x y := by
    rw [starRingEnd_apply, ← a.form_apply_eq_star]
  re_inner_nonneg x := a.re_form_apply_self_nonneg _
  add_left x y z := by
    rw [map_add, map_add, add_apply]
  smul_left x y r := by
    rw [LinearEquiv.map_smul, map_smulₛₗ, smul_apply, smul_eq_mul]
  definite x hx := by
    simpa using hx

/-- The energy norm on {lean}`a.EnergySpace`, {lean}`fun x : a.EnergySpace => √(re (a.form x x))`,
built from the inner product core by Mathlib's {name}`InnerProductSpace.Core.toNormedAddCommGroup`.
Under {lean}`a.toEnergySpace`, this norm is equivalent to the original norm on {lean}`V` and can
coincide with it. -/
instance : NormedAddCommGroup a.EnergySpace := a.innerProductCore.toNormedAddCommGroup

/-- The inner product of {lean}`a.EnergySpace` is the form {lean}`a.form`, transported to the type
synonym, built from the inner product core by Mathlib's {name}`InnerProductSpace.ofCore`. -/
instance : InnerProductSpace 𝕜 a.EnergySpace := InnerProductSpace.ofCore a.innerProductCore.toCore

/-- The energy norm of the image of {lean}`u` is, by definition, {lean}`√(re (a.form u u))`. -/
private theorem norm_toEnergySpaceₗ (u : V) : ‖a.toEnergySpaceₗ u‖ = √(re (a.form u u)) :=
  (rfl)

private theorem norm_toEnergySpaceₗ_le (u : V) : ‖a.toEnergySpaceₗ u‖ ≤ √‖a.form‖ * ‖u‖ := by
  rw [norm_toEnergySpaceₗ, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (a.form.abs_re_apply_self_le u))

private theorem sqrt_mul_norm_le_norm_toEnergySpaceₗ {c : ℝ} (u : V)
    (h : c * ‖u‖ ^ 2 ≤ re (a.form u u)) : √c * ‖u‖ ≤ ‖a.toEnergySpaceₗ u‖ := by
  rw [norm_toEnergySpaceₗ, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

private theorem norm_toEnergySpaceₗ_symm_le {c : ℝ} (hc : 0 < c) (x : a.EnergySpace)
    (h : c * ‖a.toEnergySpaceₗ.symm x‖ ^ 2 ≤
      re (a.form (a.toEnergySpaceₗ.symm x) (a.toEnergySpaceₗ.symm x))) :
    ‖a.toEnergySpaceₗ.symm x‖ ≤ (√c)⁻¹ * ‖x‖ := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)]
  simpa using a.sqrt_mul_norm_le_norm_toEnergySpaceₗ _ h

/-- The identity of {lean}`V`, as a continuous linear equivalence onto the energy space of
{lean}`a`. It is continuous in both directions because the energy norm is equivalent to the norm of
{lean}`V`. -/
def toEnergySpace : V ≃L[𝕜] a.EnergySpace :=
  a.toEnergySpaceₗ.toContinuousLinearEquivOfBounds √‖a.form‖ (√a.exists_coercive.choose)⁻¹
    a.norm_toEnergySpaceₗ_le
    fun x ↦ a.norm_toEnergySpaceₗ_symm_le a.exists_coercive.choose_spec.1 x
      (a.exists_coercive.choose_spec.2 _)

/-- {lean}`a.toEnergySpace` applies {name}`toEnergySpaceₗ`:
{name}`LinearEquiv.toContinuousLinearEquivOfBounds` keeps the underlying linear equivalence. -/
private theorem coe_toEnergySpace : ⇑a.toEnergySpace = a.toEnergySpaceₗ := rfl

/-- The inverse of {lean}`a.toEnergySpace` applies the inverse of {name}`toEnergySpaceₗ`. -/
private theorem coe_toEnergySpace_symm : ⇑a.toEnergySpace.symm = a.toEnergySpaceₗ.symm := rfl

/-- The inner product of the energy space, in terms of the underlying vectors of {lean}`V`. -/
theorem inner_eq_form (x y : a.EnergySpace) :
    ⟪x, y⟫_𝕜 = a.form (a.toEnergySpace.symm x) (a.toEnergySpace.symm y) := by
  rw [coe_toEnergySpace_symm]
  rfl

/-- The energy inner product of two vectors of {lean}`V` is the value of the form on them. -/
@[simp]
theorem inner_toEnergySpace (u v : V) :
    ⟪a.toEnergySpace u, a.toEnergySpace v⟫_𝕜 = a.form u v := by
  rw [inner_eq_form, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The squared energy norm of {lean}`u` is the diagonal value {lean}`re (a.form u u)`. -/
theorem norm_toEnergySpace_sq (u : V) : ‖a.toEnergySpace u‖ ^ 2 = re (a.form u u) := by
  rw [@norm_sq_eq_re_inner 𝕜, inner_toEnergySpace]

/-- The energy norm of {lean}`u` is {lean}`√(re (a.form u u))`. -/
theorem norm_toEnergySpace (u : V) : ‖a.toEnergySpace u‖ = √(re (a.form u u)) := by
  rw [coe_toEnergySpace]
  exact a.norm_toEnergySpaceₗ u

/-- *Upper energy bound.* The energy norm is at most {lean}`√‖a.form‖` times the norm of {lean}`V`.
-/
theorem norm_toEnergySpace_le (u : V) : ‖a.toEnergySpace u‖ ≤ √‖a.form‖ * ‖u‖ := by
  rw [coe_toEnergySpace]
  exact a.norm_toEnergySpaceₗ_le u

/-- *Lower energy bound.* If {lean}`c * ‖u‖ ^ 2 ≤ re (a.form u u)`, then the energy norm of
{lean}`u` is at least $`\sqrt{c}` times its norm in {lean}`V`. -/
theorem sqrt_mul_norm_le_norm_toEnergySpace {c : ℝ} (u : V)
    (h : c * ‖u‖ ^ 2 ≤ re (a.form u u)) : √c * ‖u‖ ≤ ‖a.toEnergySpace u‖ := by
  rw [coe_toEnergySpace]
  exact a.sqrt_mul_norm_le_norm_toEnergySpaceₗ u h

/-- *Comparison of two energy norms.* If {lean}`c * ‖u‖ ^ 2 ≤ re (a.form u u)`, then the energy norm
of {lean}`u` for another coercive Hermitian form {lean}`b` is controlled by its energy norm for
{lean}`a`: $`\sqrt{c}\, \|u\|_b \le \sqrt{\|b\|}\, \|u\|_a`. -/
theorem sqrt_mul_norm_toEnergySpace_le (b : CoerciveHermitianForm 𝕜 V) {c : ℝ} (u : V)
    (h : c * ‖u‖ ^ 2 ≤ re (a.form u u)) :
    √c * ‖b.toEnergySpace u‖ ≤ √‖b.form‖ * ‖a.toEnergySpace u‖ :=
  calc √c * ‖b.toEnergySpace u‖ ≤ √c * (√‖b.form‖ * ‖u‖) := by
        gcongr
        exact b.norm_toEnergySpace_le u
    _ = √‖b.form‖ * (√c * ‖u‖) := by ring
    _ ≤ √‖b.form‖ * ‖a.toEnergySpace u‖ := by
        gcongr
        exact a.sqrt_mul_norm_le_norm_toEnergySpace u h

/-- The operator norm of {lean}`a.toEnergySpace` is at most {lean}`√‖a.form‖`. -/
theorem opNorm_toEnergySpace_le : ‖(a.toEnergySpace : V →L[𝕜] a.EnergySpace)‖ ≤ √‖a.form‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) a.norm_toEnergySpace_le

/-- If {lean}`∀ u, c * ‖u‖ ^ 2 ≤ re (a.form u u)` for every $`u`, with $`c > 0`, then the inverse of
{lean}`a.toEnergySpace` has operator norm at most $`(\sqrt{c})^{-1}`. -/
theorem opNorm_toEnergySpace_symm_le {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ re (a.form u u)) :
    ‖(a.toEnergySpace.symm : a.EnergySpace →L[𝕜] V)‖ ≤ (√c)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
    rw [ContinuousLinearEquiv.coe_coe, coe_toEnergySpace_symm]
    exact a.norm_toEnergySpaceₗ_symm_le hc x (hcoer _)

/-- The energy space of a coercive Hermitian form on a Banach space is a Hilbert space. -/
instance [CompleteSpace V] : CompleteSpace a.EnergySpace :=
  (completeSpace_congr (e := a.toEnergySpace.toEquiv) a.toEnergySpace.isUniformEmbedding).mp
    inferInstance

/-- *Variational equations through the Riesz map of the energy space.* On a Banach space {lean}`V`,
{lean}`u` solves $`a(u, v) = \ell(v)` for every $`v` if and only if {lean}`a.toEnergySpace u` is the
Riesz representative, in the energy space, of {lean}`ℓ` pulled back along
{lean}`a.toEnergySpace.symm`. -/
theorem toEnergySpace_eq_toDual_symm_iff [CompleteSpace V] (ℓ : StrongDual 𝕜 V) (u : V) :
    a.toEnergySpace u = (InnerProductSpace.toDual 𝕜 a.EnergySpace).symm
        (ℓ.comp (a.toEnergySpace.symm : a.EnergySpace →L[𝕜] V)) ↔
      ∀ v, a.form u v = ℓ v := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ext_inner_right 𝕜 fun x ↦ ?_⟩
  · simp [← inner_toEnergySpace, h, InnerProductSpace.toDual_symm_apply]
  · obtain ⟨v, rfl⟩ := a.toEnergySpace.surjective x
    simp [h, InnerProductSpace.toDual_symm_apply]

/-! ### Invertibility of the Fréchet–Riesz operator on a Hilbert space -/

section LaxMilgram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  (a : CoerciveHermitianForm 𝕜 V)

/-- The Fréchet–Riesz operator of a coercive Hermitian form on a Hilbert space is invertible. -/
theorem isUnit_continuousLinearMapOfBilin :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin a.form) :=
  have ⟨_, hc, hcoer⟩ := a.exists_coercive
  InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive a.form hc hcoer

end LaxMilgram

end CoerciveHermitianForm

end TauCeti
