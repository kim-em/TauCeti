/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Hermitian
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hermitian form of a Riemann form

Let $`V` be an integral module (for a complex torus $`V_{\mathbb{R}} / \Lambda`, the period lattice
$`\Lambda`), $`J` an almost complex structure on its realification
$`V_{\mathbb{R}} = \mathbb{R} \otimes_{\mathbb{Z}} V`, and $`E` an integral bilinear form on $`V`
with real extension $`E_{\mathbb{R}}`. The map associated with $`E` is

$`H(v, w) = E_{\mathbb{R}}(J(v), w) + i E_{\mathbb{R}}(v, w)`,

the map {name}`TauCeti.AlmostComplexStructure.complexFormOfIm` with imaginary part
$`E_{\mathbb{R}}`. It is complex linear in the first variable for the complex structure
{name}`TauCeti.AlmostComplexStructure.complexModule` of $`J` in which $`i` acts by $`J`. When $`E`
is a Riemann form ({name}`TauCeti.AlmostComplexStructure.IsRiemannForm`), $`H` is the *Hermitian
form* of $`E`: conjugate linear in the second variable, conjugate symmetric and positive definite,
$`H(v, v) = E_{\mathbb{R}}(J(v), v) > 0` for $`v \ne 0`. This is the translation between Riemann
forms and positive definite Hermitian forms whose imaginary part is integral on the lattice
(Birkenhake–Lange, _Complex Abelian Varieties_, Lemma 2.1.7 and §4.1; Stanford VIGRE notes, _Complex
theory of abelian varieties_, Definitions 1.13–1.14).

The convention $`H(v, w) = E_{\mathbb{R}}(J(v), w) + i E_{\mathbb{R}}(v, w)`, linear in the first
variable, follows Birkenhake–Lange. On $`\mathbb{Z} + i\mathbb{Z} \subset \mathbb{C}` with
$`H(v, w) = v \cdot \operatorname{conj}(w)` it gives $`E(i, 1) = 1`.

## Main declarations

* {forward}`TauCeti.AlmostComplexStructure.RiemannForm.hermitian`: the map $`H` of $`(J, E)`.
* {forward}`TauCeti.AlmostComplexStructure.RiemannForm.im_hermitian`: $`\operatorname{Im} H` is the
  real extension $`E_{\mathbb{R}}`.
* {forward}`TauCeti.AlmostComplexStructure.RiemannForm.hermitian_smul_left`: $`H` is complex linear
  in the first variable for {name}`TauCeti.AlmostComplexStructure.complexModule` of $`J`.
* {forward}`TauCeti.AlmostComplexStructure.IsRiemannForm.hermitian_smul_right`: for a Riemann form,
  $`H` is conjugate linear in the second variable.
* {forward}`TauCeti.AlmostComplexStructure.IsRiemannForm.hermitian_conj_symm`: for a Riemann form,
  $`H` is conjugate symmetric.
* {forward}`TauCeti.AlmostComplexStructure.IsRiemannForm.hermitian_self_pos`: for a Riemann form,
  $`0 < H(v, v)` for $`v \ne 0`.
-/

public section

namespace TauCeti.AlmostComplexStructure

open scoped TensorProduct ComplexOrder ComplexConjugate

variable {V : Type*} [AddCommGroup V]

namespace RiemannForm

variable (J : AlmostComplexStructure (Hodge.Realification V)) (E : LinearMap.BilinForm ℤ V)

/-- The real bilinear map $`H(v, w) = E_{\mathbb{R}}(J(v), w) + i E_{\mathbb{R}}(v, w)` associated
with an integral bilinear form {lean}`E` on {lean}`V` and an almost complex structure {lean}`J` on
the realification of {lean}`V`: the map {name}`TauCeti.AlmostComplexStructure.complexFormOfIm` with
imaginary part $`E_{\mathbb{R}}`. It is complex linear in the first variable for
{lean}`J.complexModule` ({forward}`hermitian_smul_left`); when {lean}`E` is a Riemann form it is the
Hermitian form of {lean}`E`, conjugate symmetric ({forward}`IsRiemannForm.hermitian_conj_symm`) and
positive definite ({forward}`IsRiemannForm.hermitian_self_pos`). -/
noncomputable def hermitian : Hodge.Realification V →ₗ[ℝ] Hodge.Realification V →ₗ[ℝ] ℂ :=
  J.complexFormOfIm (E.baseChange ℝ)

/-- The map associated with {lean}`E` is the map with imaginary part $`E_{\mathbb{R}}`. -/
theorem hermitian_def : hermitian J E = J.complexFormOfIm (E.baseChange ℝ) := (rfl)

/-- The defining formula $`H(v, w) = E_{\mathbb{R}}(J(v), w) + i E_{\mathbb{R}}(v, w)`. -/
@[simp]
theorem hermitian_apply (v w : Hodge.Realification V) :
    hermitian J E v w = (E.baseChange ℝ (J v) w : ℂ) + Complex.I * E.baseChange ℝ v w := by
  rw [hermitian_def, complexFormOfIm_apply]

/-- *The imaginary part of $`H` is the real extension of {lean}`E`*:
$`\operatorname{Im} H = E_{\mathbb{R}}`. -/
theorem im_hermitian (v w : Hodge.Realification V) :
    (hermitian J E v w).im = E.baseChange ℝ v w := by
  simp

/-- $`H` is complex linear in the first variable for the complex structure {lean}`J.complexModule`,
in which $`i` acts by {lean}`J`. -/
theorem hermitian_smul_left (z : ℂ) (v w : Hodge.Realification V) :
    letI := J.complexModule
    hermitian J E (z • v) w = z * hermitian J E v w :=
  J.complexFormOfIm_smul_left _ z v w

end RiemannForm

namespace IsRiemannForm

variable {J : AlmostComplexStructure (Hodge.Realification V)} {E : LinearMap.BilinForm ℤ V}

/-- *The Hermitian form of a Riemann form is conjugate linear in the second variable* for the
complex structure {lean}`J.complexModule`. -/
theorem hermitian_smul_right (h : J.IsRiemannForm E) (z : ℂ) (v w : Hodge.Realification V) :
    letI := J.complexModule
    RiemannForm.hermitian J E v (z • w) = conj z * RiemannForm.hermitian J E v w :=
  complexFormOfIm_smul_right h.invariant z v w

/-- *The Hermitian form of a Riemann form is conjugate symmetric*:
$`\operatorname{conj}(H(w, v)) = H(v, w)`.
-/
theorem hermitian_conj_symm (h : J.IsRiemannForm E) (v w : Hodge.Realification V) :
    conj (RiemannForm.hermitian J E w v) = RiemannForm.hermitian J E v w :=
  complexFormOfIm_conj_symm h.isAlt.baseChange h.invariant v w

/-- *The Hermitian form of a Riemann form is positive definite*:
$`H(v, v) = E_{\mathbb{R}}(J(v), v) > 0` for every nonzero real vector {lean}`v`. -/
theorem hermitian_self_pos (h : J.IsRiemannForm E) {v : Hodge.Realification V} (hv : v ≠ 0) :
    0 < RiemannForm.hermitian J E v v :=
  complexFormOfIm_self_pos (h.isAlt.baseChange v) (h.positive v hv)

end IsRiemannForm

end TauCeti.AlmostComplexStructure
