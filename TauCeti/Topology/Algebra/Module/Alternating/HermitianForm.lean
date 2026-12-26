/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Basic
import TauCeti.LinearAlgebra.Complex.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hermitian form of a real two-form on a complex vector space

Let $`E` be a complex vector space and $`\alpha` a real alternating two-form on the underlying real
space. Its *Hermitian form* is $`H_{\alpha}(u, v) = \alpha(u, i v) + i\cdot\alpha(u, v)`. It is the
form through which a real (1,1)-form on a complex manifold enters a complex Hessian equation: for a
Hermitian metric $`\omega` it is the Hermitian inner product $`h`, and the eigenvalues of
$`H_{\alpha}` relative to $`h` are the relative eigenvalues of $`\alpha`.

For every $`\alpha`, $`H_{\alpha}` is additive in both slots and complex linear in the second slot,
and its diagonal value $`H_{\alpha}(v, v) = \alpha(v, i v)` is real. It is conjugate linear in the
first slot, and Hermitian, exactly when $`\alpha` is invariant under multiplication by $`i`, that
is, when $`\alpha` has type (1,1). It is then positive definite exactly when $`\alpha` tames
multiplication by $`i`.

Tau Ceti's
{name (scope := "TauCeti.Geometry.Symplectic.Hermitian")}`TauCeti.SymplecticForm.complexAssociatedForm`
is the same formula $`\omega(u, J v) + i\cdot\omega(u, v)` for a nondegenerate symplectic form
$`\omega` and an almost complex structure $`J` on a real vector space;
{name (scope := "TauCeti.Geometry.Symplectic.Hermitian")}`TauCeti.SymplecticForm.complexAssociatedForm_eq_hermitianForm`
identifies the two when $`J` is multiplication by $`i`. Here $`\alpha` may be degenerate, as the
forms $`\alpha + i \partial\partial\operatorname{bar}(\varphi)` of complex Hessian equations are,
and $`i` acts through the complex structure of $`E`.

## Main definitions

* {forward}`ContinuousAlternatingMap.hermitianForm`: the Hermitian form $`H_{\alpha}` of a real
  two-form $`\alpha`.
* {forward}`ContinuousAlternatingMap.hermitianSesqForm`: for $`\alpha` of type (1,1), $`H_{\alpha}`
  as a sesquilinear form, conjugate linear in the first slot.
* {forward}`TauCeti.AlmostComplexStructure.realOneOneForms` of $`E`: the real two-forms of type
  (1,1), those with $`\alpha(i u, i v) = \alpha(u, v)`, as a real subspace.

## Main results

* {forward}`ContinuousAlternatingMap.hermitianForm_add`,
  {forward}`ContinuousAlternatingMap.hermitianForm_smul` and their companions: $`H_{\alpha}` is real
  linear in $`\alpha`.
* {forward}`ContinuousAlternatingMap.hermitianForm_smul_right`: $`H_{\alpha}` is complex linear in
  the second slot ({forward}`ContinuousAlternatingMap.hermitianForm_real_smul_right` for real
  scalars); {forward}`ContinuousAlternatingMap.hermitianForm_real_smul_left`: it is real linear in
  the first.
* {forward}`ContinuousAlternatingMap.hermitianForm_apply_self`:
  $`H_{\alpha}(v, v) = \alpha(v, i v)`.
* {forward}`ContinuousAlternatingMap.hermitianForm_smul_left`: for $`\alpha` of type (1,1),
  $`H_{\alpha}` is conjugate linear in the first slot.
* {forward}`ContinuousAlternatingMap.isSymm_hermitianSesqForm`: for $`\alpha` of type (1,1),
  $`H_{\alpha}` is Hermitian.
* {forward}`TauCeti.AlmostComplexStructure.hermitianSesqForm_add`,
  {forward}`TauCeti.AlmostComplexStructure.hermitianSesqForm_smul`: on real (1,1)-forms,
  $`\alpha \mapsto H_{\alpha}` is real linear as a sesquilinear form.
* {forward}`ContinuousAlternatingMap.apply_I_smul_I_smul_of_conj_hermitianForm` and
  {forward}`ContinuousAlternatingMap.apply_I_smul_I_smul_of_hermitianForm_I_smul_left`: conversely,
  if $`H_{\alpha}` is Hermitian, or conjugate linear in the first slot, then $`\alpha` has type
  (1,1).

## References

* G. Székelyhidi, _Fully non-linear elliptic equations on compact Hermitian manifolds_,
  J. Differential Geom. 109 (2018), Section 2.
-/

public section

open Complex
open scoped ComplexConjugate

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  (α : E [⋀^Fin 2]→L[ℝ] ℝ)

/-- The *Hermitian form* $`H_{\alpha}(u, v) = \alpha(u, i v) + i\cdot\alpha(u, v)` of a real
two-form {lean}`α` on a complex vector space. It is complex linear in the second slot; it is
conjugate linear in the first slot, and Hermitian, exactly when {lean}`α` is invariant under
multiplication by $`i`. -/
def hermitianForm (u v : E) : ℂ :=
  ⟨α ![u, I • v], α ![u, v]⟩

/-- Unfolding lemma for {name}`hermitianForm`. -/
theorem hermitianForm_def (u v : E) : α.hermitianForm u v = ⟨α ![u, I • v], α ![u, v]⟩ :=
  (rfl)

/-- The real part of $`H_{\alpha}(u, v)` is $`\alpha(u, i v)`. -/
@[simp]
theorem re_hermitianForm (u v : E) : (α.hermitianForm u v).re = α ![u, I • v] :=
  (rfl)

/-- The imaginary part of $`H_{\alpha}(u, v)` is $`\alpha(u, v)`. -/
@[simp]
theorem im_hermitianForm (u v : E) : (α.hermitianForm u v).im = α ![u, v] :=
  (rfl)

/-- The Hermitian form of the zero two-form vanishes. -/
@[simp]
theorem hermitianForm_zero (u v : E) : (0 : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianForm u v = 0 := by
  apply Complex.ext <;> simp [hermitianForm_def]

/-- The Hermitian form is additive in the two-form. -/
@[simp]
theorem hermitianForm_add (β : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    (α + β).hermitianForm u v = α.hermitianForm u v + β.hermitianForm u v := by
  apply Complex.ext <;> simp [hermitianForm_def]

/-- The Hermitian form of $`-\alpha` is $`-H_{\alpha}`. -/
@[simp]
theorem hermitianForm_neg (u v : E) : (-α).hermitianForm u v = -α.hermitianForm u v := by
  apply Complex.ext <;> simp [hermitianForm_def]

/-- The Hermitian form of $`\alpha - \beta` is $`H_{\alpha} - H_{\beta}`. -/
@[simp]
theorem hermitianForm_sub (β : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    (α - β).hermitianForm u v = α.hermitianForm u v - β.hermitianForm u v := by
  apply Complex.ext <;> simp [hermitianForm_def]

/-- The Hermitian form of $`r \cdot \alpha` is $`r\cdot H_{\alpha}`. -/
@[simp]
theorem hermitianForm_smul (r : ℝ) (u v : E) :
    (r • α).hermitianForm u v = r * α.hermitianForm u v := by
  apply Complex.ext <;> simp [hermitianForm_def]

variable {α}

/-- $`H_{\alpha}` is additive in the first slot. -/
@[simp]
theorem hermitianForm_add_left (u u' v : E) :
    α.hermitianForm (u + u') v = α.hermitianForm u v + α.hermitianForm u' v := by
  apply Complex.ext <;> simp [vecCons_add]

/-- $`H_{\alpha}` is additive in the second slot. -/
@[simp]
theorem hermitianForm_add_right (u v v' : E) :
    α.hermitianForm u (v + v') = α.hermitianForm u v + α.hermitianForm u v' := by
  apply Complex.ext <;> simp [smul_add, α.apply_vecCons_add_right]

/-- $`H_{\alpha}(u, i v) = i\cdot H_{\alpha}(u, v)`. -/
theorem hermitianForm_I_smul_right (u v : E) :
    α.hermitianForm u (I • v) = I * α.hermitianForm u v := by
  apply Complex.ext <;> simp [smul_smul, α.apply_vecCons_neg_right]

/-- $`H_{\alpha}` is real homogeneous in the second slot, for every real two-form {lean}`α`. -/
@[simp]
theorem hermitianForm_real_smul_right (r : ℝ) (u v : E) :
    α.hermitianForm u (r • v) = r * α.hermitianForm u v := by
  apply Complex.ext <;> simp [smul_comm (I : ℂ) r v, α.apply_vecCons_smul_right]

/-- *$`H_{\alpha}` is complex linear in the second slot*, for every real two-form {lean}`α`. -/
@[simp]
theorem hermitianForm_smul_right (c : ℂ) (u v : E) :
    α.hermitianForm u (c • v) = c * α.hermitianForm u v := by
  rw [← Complex.re_smul_add_im_smul, hermitianForm_add_right, hermitianForm_real_smul_right,
    hermitianForm_real_smul_right, hermitianForm_I_smul_right]
  conv_rhs => rw [← re_add_im c]
  ring

/-- $`H_{\alpha}` is real homogeneous in the first slot, for every real two-form {lean}`α`. -/
@[simp]
theorem hermitianForm_real_smul_left (r : ℝ) (u v : E) :
    α.hermitianForm (r • u) v = r * α.hermitianForm u v := by
  apply Complex.ext <;> simp [hermitianForm_def, vecCons_smul]

/-- $`H_{\alpha}` vanishes when its first argument does. -/
@[simp]
theorem hermitianForm_zero_left (v : E) : α.hermitianForm 0 v = 0 := by
  simpa using hermitianForm_real_smul_left (α := α) 0 0 v

/-- $`H_{\alpha}` vanishes when its second argument does. -/
@[simp]
theorem hermitianForm_zero_right (u : E) : α.hermitianForm u 0 = 0 := by
  simpa using hermitianForm_smul_right (α := α) 0 u 0

/-- $`H_{\alpha}` is odd in the first slot. -/
@[simp]
theorem hermitianForm_neg_left (u v : E) : α.hermitianForm (-u) v = -α.hermitianForm u v := by
  simpa using hermitianForm_real_smul_left (α := α) (-1) u v

/-- $`H_{\alpha}` is odd in the second slot. -/
@[simp]
theorem hermitianForm_neg_right (u v : E) : α.hermitianForm u (-v) = -α.hermitianForm u v := by
  simpa using hermitianForm_smul_right (α := α) (-1) u v

/-- $`H_{\alpha}` is subtractive in the first slot. -/
@[simp]
theorem hermitianForm_sub_left (u u' v : E) :
    α.hermitianForm (u - u') v = α.hermitianForm u v - α.hermitianForm u' v := by
  rw [sub_eq_add_neg, hermitianForm_add_left, hermitianForm_neg_left, ← sub_eq_add_neg]

/-- $`H_{\alpha}` is subtractive in the second slot. -/
@[simp]
theorem hermitianForm_sub_right (u v v' : E) :
    α.hermitianForm u (v - v') = α.hermitianForm u v - α.hermitianForm u v' := by
  rw [sub_eq_add_neg, hermitianForm_add_right, hermitianForm_neg_right, ← sub_eq_add_neg]

/-- *The diagonal of $`H_{\alpha}` is real*: $`H_{\alpha}(v, v) = \alpha(v, i v)`. -/
theorem hermitianForm_apply_self (v : E) : α.hermitianForm v v = (α ![v, I • v] : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using α.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)

/-- $`H_{\alpha}(v, v)` has positive real part exactly when $`\alpha(v, i v) > 0`. -/
theorem re_hermitianForm_apply_self_pos_iff (v : E) :
    0 < (α.hermitianForm v v).re ↔ 0 < α ![v, I • v] := by
  rw [hermitianForm_apply_self, ofReal_re]

/-- *$`H_{\alpha}` is determined by {lean}`α`*: if $`\alpha(u, v) = \operatorname{Im} B(u, v)` for a
sesquilinear form {lean}`B`, then $`H_{\alpha} = B`. -/
theorem hermitianForm_eq_of_apply_eq_im {B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    (hB : ∀ u v, α ![u, v] = (B u v).im) (u v : E) : α.hermitianForm u v = B u v := by
  apply Complex.ext
  · simp [hB, Complex.mul_im]
  · simp [hB]

section Invariant

variable (hα : ∀ u v : E, α ![I • u, I • v] = α ![u, v])
include hα

/-- For {lean}`α` of type (1,1), $`\alpha(i u, v) = -\alpha(u, i v)`. -/
theorem apply_vecCons_I_smul_left (u v : E) : α ![I • u, v] = -α ![u, I • v] := by
  have h₂ := hα u (I • v)
  simp only [smul_smul, I_mul_I, neg_one_smul, α.apply_vecCons_neg_right] at h₂
  linarith

/-- For {lean}`α` of type (1,1), $`H_{\alpha}(i u, v) = -i\cdot H_{\alpha}(u, v)`. -/
theorem hermitianForm_I_smul_left (u v : E) :
    α.hermitianForm (I • u) v = -I * α.hermitianForm u v := by
  apply Complex.ext <;> simp [hα, apply_vecCons_I_smul_left hα]

/-- *For {lean}`α` of type (1,1), $`H_{\alpha}` is conjugate linear in the first slot.* -/
theorem hermitianForm_smul_left (c : ℂ) (u v : E) :
    α.hermitianForm (c • u) v = conj c * α.hermitianForm u v := by
  have hr (r : ℝ) (w : E) : α.hermitianForm (r • w) v = r * α.hermitianForm w v :=
    hermitianForm_real_smul_left r w v
  rw [← Complex.re_smul_add_im_smul, hermitianForm_add_left, hr, hr,
    hermitianForm_I_smul_left hα]
  conv_rhs => rw [← re_add_im c]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring

/-- *For {lean}`α` of type (1,1), $`H_{\alpha}` is Hermitian*:
$`\operatorname{conj} H_{\alpha}(u, v) = H_{\alpha}(v, u)`. -/
theorem conj_hermitianForm (u v : E) : conj (α.hermitianForm u v) = α.hermitianForm v u := by
  have h₁ : α ![v, I • u] = α ![u, I • v] := by
    rw [α.apply_vecCons_swap (I • u) v, apply_vecCons_I_smul_left hα, neg_neg]
  apply Complex.ext
  · simp [h₁]
  · simp [α.apply_vecCons_swap u v]

/-- For {lean}`α` of type (1,1), the Hermitian form $`H_{\alpha}` as a sesquilinear form, conjugate
linear in the first slot. -/
def hermitianSesqForm : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) α.hermitianForm hermitianForm_add_left
    (hermitianForm_smul_left hα) hermitianForm_add_right hermitianForm_smul_right

/-- The sesquilinear form {name}`hermitianSesqForm` evaluates as $`H_{\alpha}`. -/
@[simp]
theorem hermitianSesqForm_apply (u v : E) :
    α.hermitianSesqForm hα u v = α.hermitianForm u v :=
  (rfl)

/-- For {lean}`α` of type (1,1), the sesquilinear form $`H_{\alpha}` is Hermitian. -/
theorem isSymm_hermitianSesqForm : (α.hermitianSesqForm hα).IsSymm :=
  ⟨conj_hermitianForm hα⟩

end Invariant

/-- *A real two-form with Hermitian $`H_{\alpha}` has type (1,1).* -/
theorem apply_I_smul_I_smul_of_conj_hermitianForm
    (h : ∀ u v : E, conj (α.hermitianForm u v) = α.hermitianForm v u) (u v : E) :
    α ![I • u, I • v] = α ![u, v] := by
  have h₁ := congrArg Complex.re (h v (I • u))
  simp only [conj_re, re_hermitianForm, smul_smul, I_mul_I, neg_one_smul] at h₁
  rw [α.apply_vecCons_neg_right, α.apply_vecCons_swap] at h₁
  linarith

/-- *A real two-form whose $`H_{\alpha}` is conjugate linear in the first slot has type (1,1).* -/
theorem apply_I_smul_I_smul_of_hermitianForm_I_smul_left
    (h : ∀ u v : E, α.hermitianForm (I • u) v = -I * α.hermitianForm u v) (u v : E) :
    α ![I • u, I • v] = α ![u, v] := by
  simpa using congrArg Complex.re (h u v)

end ContinuousAlternatingMap

namespace TauCeti.AlmostComplexStructure

variable (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- The real two-forms of type (1,1) on a complex vector space, those invariant under
multiplication by $`i` in both arguments: $`\alpha(i u, i v) = \alpha(u, v)`. -/
def realOneOneForms : Submodule ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) where
  carrier := {α | ∀ u v : E, α ![I • u, I • v] = α ![u, v]}
  add_mem' {α β} hα hβ u v := by
    rw [add_apply, add_apply, hα u v, hβ u v]
  zero_mem' _ _ := rfl
  smul_mem' c α hα u v := by
    rw [smul_apply, smul_apply, hα u v]

variable {E}

@[simp]
theorem mem_realOneOneForms {α : E [⋀^Fin 2]→L[ℝ] ℝ} :
    α ∈ realOneOneForms E ↔ ∀ u v : E, α ![I • u, I • v] = α ![u, v] := Iff.rfl

/-- A real (1,1)-form satisfies $`\alpha(i u, i v) = \alpha(u, v)`. -/
theorem realOneOneForms_apply_I_smul (α : realOneOneForms E) (u v : E) :
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) ![I • u, I • v] = (α : E [⋀^Fin 2]→L[ℝ] ℝ) ![u, v] :=
  mem_realOneOneForms.1 α.property u v

/-- The Hermitian form of a sum of real (1,1)-forms is the sum of their Hermitian forms:
$`H_{\alpha + \beta} = H_{\alpha} + H_{\beta}`. -/
theorem hermitianSesqForm_add (α β : realOneOneForms E) :
    ((α + β : realOneOneForms E) : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm
        (realOneOneForms_apply_I_smul (α + β)) =
      (α : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm (realOneOneForms_apply_I_smul α) +
        (β : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm (realOneOneForms_apply_I_smul β) := by
  ext u v
  simp

/-- The Hermitian form of a real multiple of a real (1,1)-form: $`H_{t \alpha} = t H_{\alpha}`. -/
theorem hermitianSesqForm_smul (t : ℝ) (α : realOneOneForms E) :
    ((t • α : realOneOneForms E) : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm
        (realOneOneForms_apply_I_smul (t • α)) =
      (t : ℂ) • (α : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm (realOneOneForms_apply_I_smul α) := by
  ext u v
  simp

end TauCeti.AlmostComplexStructure
