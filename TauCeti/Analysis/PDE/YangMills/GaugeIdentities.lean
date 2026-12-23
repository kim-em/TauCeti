/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.SecondDerivative
import scripts.DocRoles

set_option doc.verso true

/-!
# Gauge identities for smooth connections

A connection on (an open subset of) a normed space $`E` with values in a normed algebra
$`\mathbb{A}` is an $`\mathbb{A}`-valued one-form $`A`, here a map
$`A : E \to (E \to_L[\Bbbk] \mathbb{A})` sending each point to a continuous $`\Bbbk`-linear map; in
coordinates $`A_j = A x e_j`. For matrix groups $`\mathbb{A}` is the matrix algebra and $`A` takes
values in the Lie algebra $`\mathfrak{g}`. This file sets up the pointwise calculus of such
connections in the conventions of Oh and Tataru, and proves the identities of smooth gauge theory:
the gauge action is a group action, curvature and covariant derivatives transform by
$`\operatorname{Ad}`, and the Ricci and Bianchi identities hold.

For a map $`O : E \to \mathbb{A}` with invertible values (a gauge transformation), write
$`O;v = (\partial_v O)\, O^{-1}` for its right Maurer–Cartan form. The gauge action is
$`O\cdot A = \operatorname{Ad}(O)\, A - O;x`, that is
$`(O\cdot A)_v = O A_v O^{-1} - (\partial_v O)\, O^{-1}`. The curvature of $`A` is the bilinear map
$`F_{vw} = \partial_v A_w - \partial_w A_v + [A_v, A_w]`, that is
$`F = dA + \tfrac{1}{2}[A \wedge A]`, and the covariant derivative of an $`\mathbb{A}`-valued
function $`B` is $`D_v B = \partial_v B + [A_v, B]`. Inverses are {name}`Ring.inverse`, so no
unit-valued type of maps is needed; the identities involving $`O^{-1}` assume that the relevant
values of $`O` are units.

All identities are pointwise: they hold at a point $`x` under differentiability hypotheses at $`x`
only, so they apply verbatim to connections on an open subset. With this sign convention the
gauge action is a left action and curvature transforms by $`\operatorname{Ad}(O)`.

## Main definitions

* {forward}`TauCeti.rightMaurerCartan`: the right Maurer–Cartan form $`O;x = (\partial O)\, O^{-1}`.
* {forward}`TauCeti.gaugeAction`: the gauge action $`O\cdot A = \operatorname{Ad}(O)\, A - O;x`.
* {forward}`TauCeti.connectionCurvature`: the curvature
  $`F_{vw} = \partial_v A_w - \partial_w A_v + [A_v, A_w]`.
* {forward}`TauCeti.connectionCovariantDerivative`: the covariant derivative
  $`D_v B = \partial_v B + [A_v, B]`.

## Main results

* {forward}`TauCeti.gaugeAction_one`, {forward}`TauCeti.gaugeAction_gaugeAction`: $`1\cdot A = A`
  and $`O\cdot(O'\cdot A) = (OO')\cdot A`.
* {forward}`TauCeti.gaugeAction_const_of_commute`: a constant unit commuting with the values of $`A`
  acts trivially.
* {forward}`TauCeti.rightMaurerCartan_mul`, {forward}`TauCeti.rightMaurerCartan_ringInverse`:
  $`(OO');x = O;x + \operatorname{Ad}(O)(O';x)` and $`(O^{-1});x = -\operatorname{Ad}(O^{-1})(O;x)`.
* {forward}`TauCeti.fderiv_mul_mul_ringInverse_apply`:
  $`\partial_v(\operatorname{Ad}(O)B) = \operatorname{Ad}(O)\partial_v B + [O;v, \operatorname{Ad}(O)B]`.
* {forward}`TauCeti.connectionCovariantDerivative_gaugeAction`:
  $`D(O\cdot A)(\operatorname{Ad}(O)B) = \operatorname{Ad}(O)(D(A)B)`.
* {forward}`TauCeti.connectionCurvature_gaugeAction`: $`F[O\cdot A] = \operatorname{Ad}(O)\, F[A]`.
* {forward}`TauCeti.connectionCovariantDerivative_sub_connectionCovariantDerivative_swap`: the Ricci
  identity $`D_v D_w B - D_w D_v B = [F_{vw}, B]`.
* {forward}`TauCeti.connectionCurvature_bianchi`: the Bianchi identity
  $`D_u F_{vw} + D_v F_{wu} + D_w F_{uv} = 0`.
* {forward}`TauCeti.gaugeAction_eq_sub`, {forward}`TauCeti.connectionCurvature_apply_of_comm`: for
  commutative coefficients, as for $`U(1)`, $`O\cdot A = A - O;x` and $`F = dA`.
* {forward}`TauCeti.contDiffOn_gaugeAction`,
  {forward}`TauCeti.contDiffOn_gaugeAction_of_mem_unitary`: $`C^m` regularity of $`O\cdot A` on an
  open set $`X` when $`A` is $`C^m` and $`O` is $`C^r` with $`m + 1 \le r`, provided $`O^{-1}` is
  $`C^m` on $`X`; in a normed star-algebra over a trivially starred field with continuous
  involution, unitarity of $`O` on $`X` replaces the inverse-regularity hypothesis.

## References

* S.-J. Oh and D. Tataru, _The Yang–Mills heat flow and the caloric gauge_, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Sections 1 and 3
  (Lemma 3.4, the Leibniz rules for gauge transformations).
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ContDiff Ring

namespace TauCeti

variable (𝕜 : Type*) {E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-! ### Definitions -/

/-- The *right Maurer–Cartan form* $`O;x = (\partial O)\, O^{-1}` of a map $`O : E \to \mathbb{A}`
at {lean}`x`: the one-form $`v \mapsto (\partial_v O)(x)\, O(x)^{-1}`. -/
def rightMaurerCartan (O : E → 𝔸) (x : E) : E →L[𝕜] 𝔸 :=
  (mul 𝕜 𝔸).flip (O x)⁻¹ʳ ∘L fderiv 𝕜 O x

/-- The *gauge action* $`O\cdot A = \operatorname{Ad}(O)\, A - O;x` of a map $`O : E \to \mathbb{A}`
on an {lean}`𝔸`-valued one-form {lean}`A`: $`(O\cdot A)_v = O A_v O^{-1} - (\partial_v O)\, O^{-1}`.
-/
def gaugeAction (O : E → 𝔸) (A : E → E →L[𝕜] 𝔸) (x : E) : E →L[𝕜] 𝔸 :=
  mulLeftRight 𝕜 𝔸 (O x) (O x)⁻¹ʳ ∘L A x - rightMaurerCartan 𝕜 O x

/-- The *curvature* $`F = dA + \tfrac{1}{2}[A \wedge A]` of an {lean}`𝔸`-valued one-form {lean}`A`,
as the bilinear map $`F_{vw} = \partial_v A_w - \partial_w A_v + [A_v, A_w]`. -/
def connectionCurvature (A : E → E →L[𝕜] 𝔸) (x : E) : E →L[𝕜] E →L[𝕜] 𝔸 :=
  fderiv 𝕜 A x - (fderiv 𝕜 A x).flip +
    ((mul 𝕜 𝔸).bilinearComp (A x) (A x) - ((mul 𝕜 𝔸).bilinearComp (A x) (A x)).flip)

/-- The *covariant derivative* $`D_v B = \partial_v B + [A_v, B]` of an {lean}`𝔸`-valued function
{lean}`B` for the connection {lean}`A`, acting on {lean}`B` through the adjoint representation
$`ad(A_v) = [A_v, \cdot]`. -/
def connectionCovariantDerivative (A : E → E →L[𝕜] 𝔸) (B : E → 𝔸) (x : E) : E →L[𝕜] 𝔸 :=
  fderiv 𝕜 B x + ((mul 𝕜 𝔸).flip (B x) - mul 𝕜 𝔸 (B x)) ∘L A x

variable {𝕜}

@[simp]
theorem rightMaurerCartan_apply (O : E → 𝔸) (x v : E) :
    rightMaurerCartan 𝕜 O x v = fderiv 𝕜 O x v * (O x)⁻¹ʳ :=
  (rfl)

@[simp]
theorem gaugeAction_apply (O : E → 𝔸) (A : E → E →L[𝕜] 𝔸) (x v : E) :
    gaugeAction 𝕜 O A x v = O x * A x v * (O x)⁻¹ʳ - rightMaurerCartan 𝕜 O x v :=
  (rfl)

@[simp]
theorem connectionCurvature_apply (A : E → E →L[𝕜] 𝔸) (x v w : E) :
    connectionCurvature 𝕜 A x v w = fderiv 𝕜 A x v w - fderiv 𝕜 A x w v + ⁅A x v, A x w⁆ := by
  simp [connectionCurvature, Ring.lie_def]

@[simp]
theorem connectionCovariantDerivative_apply (A : E → E →L[𝕜] 𝔸) (B : E → 𝔸) (x v : E) :
    connectionCovariantDerivative 𝕜 A B x v = fderiv 𝕜 B x v + ⁅A x v, B x⁆ := by
  simp [connectionCovariantDerivative, Ring.lie_def]

/-- The curvature is antisymmetric: $`F_{wv} = -F_{vw}`. -/
theorem connectionCurvature_apply_swap (A : E → E →L[𝕜] 𝔸) (x v w : E) :
    connectionCurvature 𝕜 A x w v = -connectionCurvature 𝕜 A x v w := by
  simp only [connectionCurvature_apply, Ring.lie_def]
  abel

/-! ### Constant gauge transformations -/

/-- A constant map has vanishing Maurer–Cartan form. -/
@[simp]
theorem rightMaurerCartan_const (c : 𝔸) : rightMaurerCartan 𝕜 (fun _ : E ↦ c) = 0 := by
  ext x v
  simp

/-- A constant gauge transformation {lean}`c` acts by $`\operatorname{Ad}(c)`. -/
theorem gaugeAction_const (c : 𝔸) (A : E → E →L[𝕜] 𝔸) :
    gaugeAction 𝕜 (fun _ ↦ c) A = fun x ↦ mulLeftRight 𝕜 𝔸 c c⁻¹ʳ ∘L A x := by
  ext x v
  simp

/-- The identity gauge transformation acts trivially: $`1\cdot A = A`. -/
@[simp]
theorem gaugeAction_one (A : E → E →L[𝕜] 𝔸) : gaugeAction 𝕜 (fun _ ↦ (1 : 𝔸)) A = A := by
  ext x v
  simp

/-- A constant gauge transformation by a unit {lean}`c` commuting with every value of the one-form
acts trivially. -/
theorem gaugeAction_const_of_commute {c : 𝔸} (hc : IsUnit c) {A : E → E →L[𝕜] 𝔸}
    (hA : ∀ x v, Commute c (A x v)) : gaugeAction 𝕜 (fun _ ↦ c) A = A := by
  ext x v
  simp [(hA x v).eq, mul_assoc, Ring.mul_inverse_cancel _ hc]

/-! ### Commutative coefficients -/

section Comm

variable {R : Type*} [NormedCommRing R] [NormedAlgebra 𝕜 R]

/-- For commutative coefficients, as for the structure group $`U(1)`, the adjoint action is
trivial, so a gauge transformation acts by $`A \mapsto A - O;x`. -/
theorem gaugeAction_eq_sub {O : E → R} {x : E} (hOx : IsUnit (O x)) (A : E → E →L[𝕜] R) :
    gaugeAction 𝕜 O A x = A x - rightMaurerCartan 𝕜 O x := by
  ext v
  rw [gaugeAction_apply, sub_apply, mul_comm (O x), mul_assoc, Ring.mul_inverse_cancel _ hOx,
    mul_one]

/-- For commutative coefficients the curvature is the exterior derivative,
$`F_{vw} = \partial_v A_w - \partial_w A_v`. -/
theorem connectionCurvature_apply_of_comm (A : E → E →L[𝕜] R) (x v w : E) :
    connectionCurvature 𝕜 A x v w = fderiv 𝕜 A x v w - fderiv 𝕜 A x w v := by
  simp [Ring.lie_def, mul_comm]

end Comm

/-! ### The Maurer–Cartan form of products and inverses -/

variable {O O' : E → 𝔸} {x : E}

/-- *The Maurer–Cartan form of a product*: $`(OO');x = O;x + \operatorname{Ad}(O)(O';x)`. -/
theorem rightMaurerCartan_mul (hO : DifferentiableAt 𝕜 O x) (hO' : DifferentiableAt 𝕜 O' x)
    (hO'x : IsUnit (O' x)) :
    rightMaurerCartan 𝕜 (fun y ↦ O y * O' y) x =
      rightMaurerCartan 𝕜 O x + mulLeftRight 𝕜 𝔸 (O x) (O x)⁻¹ʳ ∘L rightMaurerCartan 𝕜 O' x := by
  ext v
  simp [fderiv_fun_mul' hO hO', Ring.inverse_mul (.inr hO'x), add_mul, mul_assoc,
    Ring.mul_inverse_cancel_left _ _ hO'x]
  abel

/-- *The gauge action is a left action*: $`O\cdot(O'\cdot A) = (OO')\cdot A`. Only the first
derivatives of {lean}`O` and {lean}`O'` at {lean}`x` enter; the one-form {lean}`A` is not
differentiated. -/
theorem gaugeAction_gaugeAction (hO : DifferentiableAt 𝕜 O x) (hO' : DifferentiableAt 𝕜 O' x)
    (hO'x : IsUnit (O' x)) (A : E → E →L[𝕜] 𝔸) :
    gaugeAction 𝕜 O (gaugeAction 𝕜 O' A) x = gaugeAction 𝕜 (fun y ↦ O y * O' y) A x := by
  ext v
  rw [gaugeAction_apply, gaugeAction_apply, gaugeAction_apply,
    rightMaurerCartan_mul hO hO' hO'x, Ring.inverse_mul (.inr hO'x)]
  simp only [add_apply, comp_apply, mulLeftRight_apply, mul_sub, sub_mul, mul_assoc]
  abel

variable [HasSummableGeomSeries 𝔸]

/-- *The Maurer–Cartan form of the inverse*: $`(O^{-1});x = -\operatorname{Ad}(O^{-1})(O;x)`. -/
theorem rightMaurerCartan_ringInverse (hO : DifferentiableAt 𝕜 O x) (hOx : IsUnit (O x)) :
    rightMaurerCartan 𝕜 (fun y ↦ (O y)⁻¹ʳ) x =
      -(mulLeftRight 𝕜 𝔸 (O x)⁻¹ʳ (O x) ∘L rightMaurerCartan 𝕜 O x) := by
  ext v
  have h := (hO.hasFDerivAt.ringInverse hOx).fderiv
  rw [rightMaurerCartan_apply, h, Ring.inverse_inverse hOx]
  simp [mul_assoc, Ring.inverse_mul_cancel _ hOx]

/-- *The Leibniz rule for the adjoint action*:
$`\partial_v(\operatorname{Ad}(O)B) = \operatorname{Ad}(O)\partial_v B + [O;v, \operatorname{Ad}(O)B]`.
The second term is $`[O;v, \operatorname{Ad}(O)B]`, not $`\operatorname{Ad}(O)[O;v, B]` as in
Oh–Tataru (2019), Lemma 3.4(3). -/
theorem fderiv_mul_mul_ringInverse_apply {B : E → 𝔸} (hO : DifferentiableAt 𝕜 O x)
    (hOx : IsUnit (O x)) (hB : DifferentiableAt 𝕜 B x) (v : E) :
    fderiv 𝕜 (fun y ↦ O y * B y * (O y)⁻¹ʳ) x v =
      O x * fderiv 𝕜 B x v * (O x)⁻¹ʳ + ⁅rightMaurerCartan 𝕜 O x v, O x * B x * (O x)⁻¹ʳ⁆ := by
  have h := ((hO.hasFDerivAt.fun_mul' hB.hasFDerivAt).fun_mul'
    (hO.hasFDerivAt.ringInverse hOx)).fderiv
  rw [h]
  simp [Ring.lie_def, mul_assoc, Ring.inverse_mul_cancel_left _ _ hOx]
  abel

/-- *Covariance of the covariant derivative*:
$`D(O\cdot A)(\operatorname{Ad}(O)B) = \operatorname{Ad}(O)(D(A)B)`. -/
theorem connectionCovariantDerivative_gaugeAction {B : E → 𝔸} (hO : DifferentiableAt 𝕜 O x)
    (hOx : IsUnit (O x)) (hB : DifferentiableAt 𝕜 B x) (A : E → E →L[𝕜] 𝔸) :
    connectionCovariantDerivative 𝕜 (gaugeAction 𝕜 O A) (fun y ↦ O y * B y * (O y)⁻¹ʳ) x =
      mulLeftRight 𝕜 𝔸 (O x) (O x)⁻¹ʳ ∘L connectionCovariantDerivative 𝕜 A B x := by
  ext v
  rw [connectionCovariantDerivative_apply, fderiv_mul_mul_ringInverse_apply hO hOx hB]
  simp [Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    Ring.inverse_mul_cancel_left _ _ hOx]
  abel

/-- The gauge transform of a differentiable one-form by a map with differentiable derivative and
invertible value at {lean}`x` is differentiable at {lean}`x`. -/
theorem differentiableAt_gaugeAction {A : E → E →L[𝕜] 𝔸} (hO : DifferentiableAt 𝕜 O x)
    (hdO : DifferentiableAt 𝕜 (fderiv 𝕜 O) x) (hOx : IsUnit (O x))
    (hA : DifferentiableAt 𝕜 A x) : DifferentiableAt 𝕜 (gaugeAction 𝕜 O A) x := by
  unfold gaugeAction rightMaurerCartan
  fun_prop (disch := assumption)

/-- *Curvature transforms by the adjoint action*: $`F[O\cdot A] = \operatorname{Ad}(O)\, F[A]`, for
a gauge transformation {lean}`O` that is twice continuously differentiable at {lean}`x`. -/
theorem connectionCurvature_gaugeAction {n : ℕ∞ω} {A : E → E →L[𝕜] 𝔸} (hO : ContDiffAt 𝕜 n O x)
    (hn : minSmoothness 𝕜 2 ≤ n) (hOx : IsUnit (O x)) (hA : DifferentiableAt 𝕜 A x) (v w : E) :
    connectionCurvature 𝕜 (gaugeAction 𝕜 O A) x v w =
      O x * connectionCurvature 𝕜 A x v w * (O x)⁻¹ʳ := by
  have hn2 : (2 : ℕ∞ω) ≤ n := le_minSmoothness.trans hn
  have hO1 : DifferentiableAt 𝕜 O x := hO.differentiableAt (zero_lt_two.trans_le hn2).ne'
  have hG := differentiableAt_gaugeAction hO1 (hO.hasFDerivAt_fderiv hn2).differentiableAt hOx hA
  have hfun (u : E) : (fun y ↦ gaugeAction 𝕜 O A y u) =
      fun y ↦ O y * A y u * (O y)⁻¹ʳ - fderiv 𝕜 O y u * (O y)⁻¹ʳ := by
    funext y
    simp
  have hP := hO1.hasFDerivAt.ringInverse hOx
  have hderiv (u : E) :=
    (((hO1.hasFDerivAt.fun_mul' (hA.hasFDerivAt.clm_apply (hasFDerivAt_const u x))).fun_mul'
      hP).fun_sub ((hO.hasFDerivAt_fderiv_apply hn2 u).fun_mul' hP)).fderiv
  rw [connectionCurvature_apply, ← fderiv_clm_apply_const_apply hG w v,
    ← fderiv_clm_apply_const_apply hG v w, hfun, hfun, hderiv, hderiv]
  -- The second derivatives of `O` cancel by symmetry; the remaining terms cancel after `O⁻¹ O = 1`.
  simp [hO.isSymmSndFDerivAt hn w v, Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
    Ring.inverse_mul_cancel_left _ _ hOx]
  abel

/-! ### The Ricci and Bianchi identities -/

omit [HasSummableGeomSeries 𝔸]

/-- *The Ricci identity*: covariant derivatives commute up to curvature,
$`D_v(D_w B) - D_w(D_v B) = [F_{vw}, B]`, for {lean}`B` twice continuously differentiable at
{lean}`x`. -/
theorem connectionCovariantDerivative_sub_connectionCovariantDerivative_swap {n : ℕ∞ω}
    {A : E → E →L[𝕜] 𝔸} {B : E → 𝔸} (hB : ContDiffAt 𝕜 n B x) (hn : minSmoothness 𝕜 2 ≤ n)
    (hA : DifferentiableAt 𝕜 A x) (v w : E) :
    connectionCovariantDerivative 𝕜 A (fun y ↦ connectionCovariantDerivative 𝕜 A B y w) x v -
        connectionCovariantDerivative 𝕜 A (fun y ↦ connectionCovariantDerivative 𝕜 A B y v) x w =
      ⁅connectionCurvature 𝕜 A x v w, B x⁆ := by
  have hn2 : (2 : ℕ∞ω) ≤ n := le_minSmoothness.trans hn
  have hB1 : HasFDerivAt B (fderiv 𝕜 B x) x :=
    (hB.differentiableAt (zero_lt_two.trans_le hn2).ne').hasFDerivAt
  have hAu (u : E) := hA.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  have hderiv (u : E) := ((hB.hasFDerivAt_fderiv_apply hn2 u).fun_add
    (((hAu u).fun_mul' hB1).fun_sub (hB1.fun_mul' (hAu u)))).fderiv
  simp only [connectionCovariantDerivative_apply, connectionCurvature_apply, Ring.lie_def]
  rw [hderiv, hderiv]
  -- The second derivatives of `B` cancel by symmetry; the rest is the Jacobi identity.
  simp [hB.isSymmSndFDerivAt hn w v, mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
  abel

/-- *The Bianchi identity* $`D_u F_{vw} + D_v F_{wu} + D_w F_{uv} = 0`, for a one-form {lean}`A`
that is twice continuously differentiable at {lean}`x`. -/
theorem connectionCurvature_bianchi {n : ℕ∞ω} {A : E → E →L[𝕜] 𝔸} (hA : ContDiffAt 𝕜 n A x)
    (hn : minSmoothness 𝕜 2 ≤ n) (u v w : E) :
    connectionCovariantDerivative 𝕜 A (fun y ↦ connectionCurvature 𝕜 A y v w) x u +
        connectionCovariantDerivative 𝕜 A (fun y ↦ connectionCurvature 𝕜 A y w u) x v +
        connectionCovariantDerivative 𝕜 A (fun y ↦ connectionCurvature 𝕜 A y u v) x w = 0 := by
  have hn2 : (2 : ℕ∞ω) ≤ n := le_minSmoothness.trans hn
  have hA1 : HasFDerivAt A (fderiv 𝕜 A x) x :=
    (hA.differentiableAt (zero_lt_two.trans_le hn2).ne').hasFDerivAt
  have hAa (a : E) := hA1.clm_apply (hasFDerivAt_const a x)
  have hdA (a b : E) :=
    ((hA.hasFDerivAt_fderiv hn2).clm_apply (hasFDerivAt_const a x)).clm_apply
      (hasFDerivAt_const b x)
  have hderiv (a b : E) := (((hdA a b).fun_sub (hdA b a)).fun_add
    (((hAa a).fun_mul' (hAa b)).fun_sub ((hAa b).fun_mul' (hAa a)))).fderiv
  have hS (a b : E) : fderiv 𝕜 (fderiv 𝕜 A) x a b = fderiv 𝕜 (fderiv 𝕜 A) x b a :=
    hA.isSymmSndFDerivAt hn a b
  simp only [connectionCovariantDerivative_apply, connectionCurvature_apply, Ring.lie_def]
  rw [hderiv, hderiv, hderiv]
  -- The second derivatives of `A` cancel by symmetry; the rest is the Jacobi identity.
  simp [hS v u, hS w u, hS w v, mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
  abel

/-! ### Higher regularity of the gauge action -/

/-- *Higher regularity of the gauge action on an open set.* If {lean}`A` and $`O^{-1}` are $`C^m` on
an open set {lean}`X` and {lean}`O` is $`C^r` on {lean}`X` with $`m + 1 \le r`, then $`O\cdot A` is
$`C^m` on {lean}`X`. -/
theorem contDiffOn_gaugeAction {m r : WithTop ℕ∞} (hmr : m + 1 ≤ r) {X : Set E} (hX : IsOpen X)
    {A : E → E →L[𝕜] 𝔸} (hA : ContDiffOn 𝕜 m A X) {O : E → 𝔸} (hO : ContDiffOn 𝕜 r O X)
    (hOinv : ContDiffOn 𝕜 m (fun y ↦ (O y)⁻¹ʳ) X) :
    ContDiffOn 𝕜 m (gaugeAction 𝕜 O A) X := by
  have hm_le : m ≤ r := le_trans (by simp) hmr
  have hOm : ContDiffOn 𝕜 m O X := hO.of_le hm_le
  have hfderiv : ContDiffOn 𝕜 m (fderiv 𝕜 O) X := hO.fderiv_of_isOpen hX hmr
  have hO_mul : ContDiffOn 𝕜 m (fun y ↦ mul 𝕜 𝔸 (O y)) X :=
    (mul 𝕜 𝔸).contDiff.comp_contDiffOn hOm
  have hinv_mul : ContDiffOn 𝕜 m (fun y ↦ (mul 𝕜 𝔸).flip (O y)⁻¹ʳ) X :=
    (mul 𝕜 𝔸).flip.contDiff.comp_contDiffOn hOinv
  have h1 : ContDiffOn 𝕜 m
      (fun y ↦ ((mul 𝕜 𝔸).flip (O y)⁻¹ʳ).comp ((mul 𝕜 𝔸 (O y)).comp (A y))) X :=
    hinv_mul.clm_comp (hO_mul.clm_comp hA)
  have h2 : ContDiffOn 𝕜 m (fun y ↦ ((mul 𝕜 𝔸).flip (O y)⁻¹ʳ).comp (fderiv 𝕜 O y)) X :=
    hinv_mul.clm_comp hfderiv
  refine (h1.sub h2).congr fun y _ ↦ ?_
  ext v
  simp [gaugeAction_apply, rightMaurerCartan_apply]

/-- *Higher regularity of the gauge action for unitary-valued maps.* In a normed star-algebra with
continuous involution over a trivially starred field {lean}`𝕜`, if {lean}`A` is $`C^m` on an open
set {lean}`X`, {lean}`O` is $`C^r` on {lean}`X` with $`m + 1 \le r`, and {lean}`O` takes values in
{lean}`unitary 𝔸` on {lean}`X`, then $`O\cdot A` is $`C^m` on {lean}`X`. -/
theorem contDiffOn_gaugeAction_of_mem_unitary [StarRing 𝕜] [TrivialStar 𝕜] [StarRing 𝔸]
    [StarModule 𝕜 𝔸] [ContinuousStar 𝔸] {m r : WithTop ℕ∞} (hmr : m + 1 ≤ r) {X : Set E}
    (hX : IsOpen X) {A : E → E →L[𝕜] 𝔸} (hA : ContDiffOn 𝕜 m A X) {O : E → 𝔸}
    (hO : ContDiffOn 𝕜 r O X) (hOmem : ∀ x ∈ X, O x ∈ unitary 𝔸) :
    ContDiffOn 𝕜 m (gaugeAction 𝕜 O A) X := by
  have hm_le : m ≤ r := le_trans (by simp) hmr
  have hstar : ContDiffOn 𝕜 m (fun y ↦ star (O y)) X :=
    (starL' 𝕜 (A := 𝔸)).toContinuousLinearMap.contDiff.comp_contDiffOn (hO.of_le hm_le)
  have hOinv : ContDiffOn 𝕜 m (fun y ↦ (O y)⁻¹ʳ) X :=
    hstar.congr fun y hy ↦ Unitary.ringInverse_coe ⟨O y, hOmem y hy⟩
  exact contDiffOn_gaugeAction hmr hX hA hO hOinv

end TauCeti
