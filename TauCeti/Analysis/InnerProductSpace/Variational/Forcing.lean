/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.EnergySpace
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Forcing maps of a coercive Hermitian form

Let $`a` be a coercive Hermitian form on a Banach space $`V` over $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}` ({name}`TauCeti.CoerciveHermitianForm`), conjugate linear in its first argument. For
every continuous linear functional $`\mathcal{l}` on $`V` the weak equation
$`a(u, v) = \mathcal{l}(v)` for all $`v` has exactly one solution $`u = F \mathcal{l}`, the Riesz
representative of $`\mathcal{l}` in the energy space of $`a`. The *dual-forcing map* $`F` from the
strong dual of $`V` to $`V` ({forward}`TauCeti.CoerciveHermitianForm.dualForcing`) is conjugate
linear, since $`a` is conjugate linear in the slot where the solution sits, and
$`\|F \mathcal{l}\| \le c^{-1} \|\mathcal{l}\|` for every coercivity constant $`c`.

For a continuous linear map $`j : V \to H` to an inner product space, the *$`H`-forcing map* $`S`
from $`H` to $`V` ({forward}`TauCeti.CoerciveHermitianForm.hForcing`) solves
$`a(S h, v) = \langle h, j(v) \rangle`. It is $`F` applied to the functional
$`\langle h, j(\cdot) \rangle`, which is conjugate linear in $`h`, so $`S` is linear, with
$`\|S h\| \le c^{-1} \|j\| \|h\|`. Applied to
{name (scope := "TauCeti.Analysis.InnerProductSpace.Variational.Shift")}`TauCeti.CoerciveHermitianForm.ofSemibounded`,
these maps are the solution maps of a shifted semibounded form. When $`V` is itself a Hilbert space,
they are the sesquilinear Lax–Milgram solution maps {name}`InnerProductSpace.solutionOfFunctional`
and {name}`InnerProductSpace.formSolutionMap` of the underlying form
{name}`TauCeti.CoerciveHermitianForm.form`
({forward}`TauCeti.CoerciveHermitianForm.dualForcing_eq_solutionOfFunctional`,
{forward}`TauCeti.CoerciveHermitianForm.hForcing_eq_formSolutionMap`); at $`\mathbb{k} = \mathbb{R}`
the $`H`-forcing map is also the real solution map {name}`IsCoercive.formSolutionMap`
({forward}`TauCeti.CoerciveHermitianForm.hForcing_eq_isCoercive_formSolutionMap`).

## Main declarations

* {forward}`TauCeti.CoerciveHermitianForm.dualForcing`, with
  {forward (full := TauCeti.CoerciveHermitianForm.toEnergySpace_dualForcing)}`toEnergySpace_dualForcing`
  (the Riesz representative in the energy space),
  {forward (full := TauCeti.CoerciveHermitianForm.form_dualForcing_apply)}`form_dualForcing_apply`,
  {forward (full := TauCeti.CoerciveHermitianForm.eq_dualForcing_iff)}`eq_dualForcing_iff` and
  {forward (full := TauCeti.CoerciveHermitianForm.norm_dualForcing_le)}`norm_dualForcing_le`.
* {forward}`TauCeti.CoerciveHermitianForm.hForcing`, with
  {forward (full := TauCeti.CoerciveHermitianForm.form_hForcing_apply)}`form_hForcing_apply`,
  {forward (full := TauCeti.CoerciveHermitianForm.hForcing_apply_eq_dualForcing)}`hForcing_apply_eq_dualForcing`,
  {forward (full := TauCeti.CoerciveHermitianForm.eq_hForcing_iff)}`eq_hForcing_iff` and
  {forward (full := TauCeti.CoerciveHermitianForm.norm_hForcing_le)}`norm_hForcing_le`.
* {forward}`TauCeti.CoerciveHermitianForm.dualForcing_eq_solutionOfFunctional` and
  {forward}`TauCeti.CoerciveHermitianForm.hForcing_eq_formSolutionMap`: the comparison with the
  sesquilinear Lax–Milgram solution maps on a Hilbert space.
* {forward}`TauCeti.CoerciveHermitianForm.hForcing_eq_isCoercive_formSolutionMap`: the comparison
  with the real Lax–Milgram solution map at $`\mathbb{k} = \mathbb{R}`.

## References

* J. K. Hunter, _Notes on Partial Differential Equations_, Chapter 4, Theorem 4.20 (the
  Lax–Milgram theorem, proved through the Riesz representation in the energy inner product).
-/

public section

noncomputable section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CoerciveHermitianForm

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (a : CoerciveHermitianForm 𝕜 V)

/-! ### The dual-forcing map -/

/-- The *dual-forcing map* $`F`, a map {lean}`StrongDual 𝕜 V →L⋆[𝕜] V`, of a coercive Hermitian
form {lean}`a`: $`F \mathcal{l}` is the unique solution $`u` of $`a(u, v) = \mathcal{l}(v)`
for every $`v`, the Riesz representative of $`\mathcal{l}` in the energy space of {lean}`a`. It is
conjugate linear. -/
def dualForcing : StrongDual 𝕜 V →L⋆[𝕜] V :=
  (a.toEnergySpace.symm : a.EnergySpace →L[𝕜] V).comp
    (((InnerProductSpace.toDual 𝕜 a.EnergySpace).symm.toContinuousLinearEquiv :
        StrongDual 𝕜 a.EnergySpace →SL[starRingEnd 𝕜] a.EnergySpace).comp
      ((ContinuousLinearMap.compL 𝕜 a.EnergySpace V 𝕜).flip
        (a.toEnergySpace.symm : a.EnergySpace →L[𝕜] V)))

/-- *The dual-forcing map is a Riesz representative*: the image of $`F \mathcal{l}` under
{lean}`a.toEnergySpace` is the Riesz representative, in the energy space, of {lean}`ℓ` pulled back
along {lean}`a.toEnergySpace.symm`. -/
theorem toEnergySpace_dualForcing (ℓ : StrongDual 𝕜 V) :
    a.toEnergySpace (a.dualForcing ℓ) = (InnerProductSpace.toDual 𝕜 a.EnergySpace).symm
      (ℓ.comp (a.toEnergySpace.symm : a.EnergySpace →L[𝕜] V)) := by
  simp [dualForcing]

/-- *The weak equation solved by the dual-forcing map*: $`a(F \mathcal{l}, v) = \mathcal{l}(v)`. -/
@[simp]
theorem form_dualForcing_apply (ℓ : StrongDual 𝕜 V) (v : V) :
    a.form (a.dualForcing ℓ) v = ℓ v :=
  (a.toEnergySpace_eq_toDual_symm_iff ℓ _).1 (a.toEnergySpace_dualForcing ℓ) v

/-- *Uniqueness of the solution of the weak equation*: {lean}`u` solves $`a(u, v) = \mathcal{l}(v)`
for every $`v` exactly when $`u = F \mathcal{l}`. -/
theorem eq_dualForcing_iff {ℓ : StrongDual 𝕜 V} {u : V} :
    u = a.dualForcing ℓ ↔ ∀ v, a.form u v = ℓ v := by
  refine ⟨fun h v ↦ h ▸ a.form_dualForcing_apply ℓ v, fun h ↦ a.toEnergySpace.injective ?_⟩
  rw [a.toEnergySpace_dualForcing, (a.toEnergySpace_eq_toDual_symm_iff ℓ u).2 h]

/-- *The bound on the dual-forcing map*: $`\|F \mathcal{l}\| \le c^{-1} \|\mathcal{l}\|` for every
coercivity constant {lean}`c` of {lean}`a`. -/
theorem norm_dualForcing_le {c : ℝ} (hc : 0 < c) (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ re (a.form u u))
    (ℓ : StrongDual 𝕜 V) : ‖a.dualForcing ℓ‖ ≤ c⁻¹ * ‖ℓ‖ := by
  set u := a.dualForcing ℓ
  have h : c * ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ := by
    calc c * ‖u‖ ^ 2 ≤ re (a.form u u) := hcoer u
      _ = re (ℓ u) := by rw [a.form_dualForcing_apply]
      _ ≤ ‖ℓ u‖ := re_le_norm _
      _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u
  rcases (norm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  nlinarith

/-! ### The $`H`-forcing map -/

/-- The *{lean}`H`-forcing map* $`S` from $`H` to $`V` of a coercive Hermitian form {lean}`a` along
{lean}`j : V →L[𝕜] H`: $`S h` is the unique solution $`u` of $`a(u, v) = \langle h, j(v) \rangle`
for every $`v`. -/
def hForcing (j : V →L[𝕜] H) : H →L[𝕜] V :=
  a.dualForcing.comp (((ContinuousLinearMap.compL 𝕜 V H 𝕜).flip j).comp (innerSL 𝕜) :
    H →L⋆[𝕜] StrongDual 𝕜 V)

/-- The {lean}`H`-forcing map is the dual-forcing map applied to the functional
$`\langle h, j(\cdot) \rangle`. -/
theorem hForcing_apply_eq_dualForcing (j : V →L[𝕜] H) (h : H) :
    a.hForcing j h = a.dualForcing ((innerSL 𝕜 h).comp j) := by
  simp [hForcing]

/-- *The weak equation solved by the {lean}`H`-forcing map*: $`a(S h, v) = \langle h, j(v) \rangle`.
-/
@[simp]
theorem form_hForcing_apply (j : V →L[𝕜] H) (h : H) (v : V) :
    a.form (a.hForcing j h) v = ⟪h, j v⟫_𝕜 := by
  simp [hForcing_apply_eq_dualForcing]

/-- {lean}`u` solves $`a(u, v) = \langle h, j(v) \rangle` for every $`v` exactly when $`u = S h`. -/
theorem eq_hForcing_iff (j : V →L[𝕜] H) {h : H} {u : V} :
    u = a.hForcing j h ↔ ∀ v, a.form u v = ⟪h, j v⟫_𝕜 := by
  simp [hForcing_apply_eq_dualForcing, eq_dualForcing_iff]

/-- *The bound on the {lean}`H`-forcing map*: $`\|S h\| \le c^{-1} \|j\| \|h\|` for every coercivity
constant {lean}`c` of {lean}`a`. -/
theorem norm_hForcing_le {c : ℝ} (hc : 0 < c) (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ re (a.form u u))
    (j : V →L[𝕜] H) (h : H) : ‖a.hForcing j h‖ ≤ c⁻¹ * ‖j‖ * ‖h‖ := by
  rw [hForcing_apply_eq_dualForcing, mul_assoc]
  refine (a.norm_dualForcing_le hc hcoer _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ‖(innerSL 𝕜 h).comp j‖ ≤ ‖innerSL 𝕜 h‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖h‖ * ‖j‖ := by rw [innerSL_apply_norm]
    _ = ‖j‖ * ‖h‖ := mul_comm _ _

/-! ### Comparison with the Lax–Milgram solution maps on a Hilbert space -/

section LaxMilgram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  (a : CoerciveHermitianForm 𝕜 V)

/-- On a Hilbert space {lean}`V`, the dual-forcing map of a coercive Hermitian form is the
sesquilinear Lax–Milgram solution map {name}`InnerProductSpace.solutionOfFunctional` of its form. -/
theorem dualForcing_eq_solutionOfFunctional :
    a.dualForcing =
      InnerProductSpace.solutionOfFunctional a.form a.isUnit_continuousLinearMapOfBilin :=
  ContinuousLinearMap.ext fun ℓ ↦ InnerProductSpace.eq_solutionOfFunctional _ _
    (a.form_dualForcing_apply ℓ)

/-- On a Hilbert space {lean}`V`, the {lean}`H`-forcing map of a coercive Hermitian form is the
sesquilinear Lax–Milgram solution map {name}`InnerProductSpace.formSolutionMap` of its form. -/
theorem hForcing_eq_formSolutionMap (j : V →L[𝕜] H) :
    a.hForcing j =
      InnerProductSpace.formSolutionMap a.form a.isUnit_continuousLinearMapOfBilin j :=
  ContinuousLinearMap.ext fun h ↦ InnerProductSpace.eq_formSolutionMap _ _ j
    (a.form_hForcing_apply j h)

end LaxMilgram

/-- At $`\mathbb{k} = \mathbb{R}`, the {lean}`H`-forcing map of a coercive Hermitian form agrees
with the Lax–Milgram solution map {name}`IsCoercive.formSolutionMap` of any coercive bilinear form
with the same values. -/
theorem hForcing_eq_isCoercive_formSolutionMap {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : CoerciveHermitianForm ℝ V) {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (hBa : ∀ u v, B u v = a.form u v) (j : V →L[ℝ] H) :
    a.hForcing j = hB.formSolutionMap j :=
  ContinuousLinearMap.ext fun h ↦ hB.eq_formSolutionMap j fun v ↦ by
    rw [hBa, form_hForcing_apply]

end CoerciveHermitianForm

end TauCeti
