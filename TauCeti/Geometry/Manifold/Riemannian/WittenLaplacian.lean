/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
public import TauCeti.Geometry.Manifold.DifferentialForm.Tensoriality
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Witten codifferential and the Witten Laplacian

Let $`M` be an oriented Riemannian manifold of dimension $`m`, $`f` a smooth function on $`M` and
$`t` a real parameter. Witten's deformation $`d_t = e^{-t f} \circ d \circ e^{t f}` of the exterior
derivative ({name}`TauCeti.wittenExtDerivₗ`) has the formal adjoint

$`d_t^* = e^{t f} \circ d^* \circ e^{-t f}`

({forward}`TauCeti.wittenCodifferential`), conjugating the codifferential $`d^*`
({name}`TauCeti.SmoothForm.codifferential`) the other way. On a boundaryless manifold, for smooth
forms $`\alpha` of degree $`k` and $`\beta` of degree $`k + 1`, one of them compactly supported,

$`\int_M \langle d_t \alpha, \beta\rangle \operatorname{vol} = \int_M \langle \alpha, d_t^* \beta\rangle \operatorname{vol}`

({forward}`TauCeti.integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential`), because
multiplication by the positive function $`e^{\pm t f}` is symmetric for the pointwise inner product
of forms and does not change supports. Like $`d^*`, the operator $`d_t^*` squares to zero, and like
$`d_t = d + t df \land \cdot` it is a local operator:
$`d_t^* = d^* + t \iota_{\operatorname{grad}(f)}` for the contraction
$`\iota_{\operatorname{grad}(f)}` with the gradient of $`f`
({forward}`TauCeti.wittenCodifferential_eq_add_smul_gradInteriorₗ`). Classically
$`\iota_{\operatorname{grad}(f)}` is the pointwise adjoint of $`df \land \cdot`; that adjointness is
not proved here. In terms of the Hodge star
$`d_t^* \beta = d^* \beta + t (-1)^{m (k + 2)} \star(df \land \star\beta)` on $`(k + 1)`-forms
({forward}`TauCeti.wittenCodifferential_eq_add_smul`).

The *Witten Laplacian* $`\Delta_t = d_t^* d_t + d_t d_t^*` ({forward}`TauCeti.wittenLaplacian`, with
only $`d_t^* d_t` in degree $`0` and only $`d_t d_t^*` in the top degree) is, for a Morse function
$`f`, the operator whose low-lying spectrum concentrates near the critical points of $`f` as
$`t \to \infty`; this is how Witten compares de Rham cohomology with the Morse complex. Unlike
$`d_t` and $`d_t^*`, it is not conjugate to the Hodge Laplacian, since the two conjugations go in
opposite directions. At $`t = 0` it is the Hodge Laplacian
({forward}`TauCeti.wittenLaplacian_zero`), and in general it is the Hodge Laplacian perturbed by a
potential:

$`\Delta_t \alpha = \Delta\alpha + t K_f \alpha + t^2 |df|^2 \alpha`

({forward}`TauCeti.wittenLaplacian_apply`). Expanding the Laplacian of the pair
$`(d + t\, df \land \cdot, d^* + t \iota_{\operatorname{grad}(f)})` gives the coefficient
$`\iota_{\operatorname{grad}(f)}(df \land \cdot) + df \land \iota_{\operatorname{grad}(f)} \cdot` of
$`t^2`, which the Koszul identity turns into multiplication by $`|df|^2`, and the coefficient of
$`t`, the *Hessian term*
$`K_f = (\iota_{\operatorname{grad}(f)} d + d \iota_{\operatorname{grad}(f)}) + (d^* (df \land \cdot) + df \land d^* \cdot)`
({forward}`TauCeti.wittenHessianTerm`). The Hessian term is a zeroth-order operator: it is linear
over smooth functions ({forward}`TauCeti.wittenHessianTerm_funSMulₗ`), since the first-order terms
produced by the Leibniz rules for $`d` and $`d^*` cancel. On functions it is multiplication by
$`\Delta f` ({forward}`TauCeti.wittenHessianTerm_ofFunction`) and on top-degree forms multiplication
by $`-\Delta f` ({forward}`TauCeti.wittenHessianTerm_apply_top`). For $`f = x^2` on the line these
are the harmonic oscillators $`-\partial^2 + 4 t^2 x^2 - 2 t` on functions and
$`-\partial^2 + 4 t^2 x^2 + 2 t` on one-forms. Being linear over smooth functions, the Hessian term
acts pointwise (on a Hausdorff manifold): there is an endomorphism $`K_f(x)` of the alternating
$`k`-forms on the tangent space at each point $`x` ({forward}`TauCeti.wittenHessianEnd`) with
$`(K_f \alpha)(x) = K_f(x) (\alpha(x))`
({forward}`TauCeti.wittenHessianTerm_apply_eq_wittenHessianEnd`), so that in
$`(\Delta_t \alpha)(x) = (\Delta\alpha)(x) + t K_f(x) (\alpha(x)) + t^2 |df(x)|^2 \alpha(x)` only
the Hodge Laplacian involves derivatives of $`\alpha`
({forward}`TauCeti.wittenLaplacian_apply_eq_wittenHessianEnd`). It is multiplication by
$`(\Delta f)(x)` in degree $`0` and by $`-(\Delta f)(x)` in the top degree
({forward}`TauCeti.wittenHessianEnd_zero`, {forward}`TauCeti.wittenHessianEnd_top`). In an
orthonormal frame $`(e_i)` the Hessian term is classically
$`\sum_{i,j} \operatorname{Hess} f(e_i, e_j) [e^i \land \cdot, \iota_{e_j}]`; this frame formula is
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Frame")}`TauCeti.wittenHessianEnd_apply`
(in {module -checked}`TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Frame`).

This file proves the formal properties of $`\Delta_t` on smooth forms. Since $`\Delta_t` is the
Laplacian {name}`TauCeti.SmoothForm.laplacian` of the pair $`(d_t, d_t^*)`, they follow, exactly as
for the Hodge Laplacian, from the adjointness of $`d_t^*` and $`d_t` and from the preservation of
compact support. By Green's formulas
$`\int_M \langle d_t^* d_t \alpha, \beta\rangle \operatorname{vol} = \int_M \langle d_t \alpha, d_t \beta\rangle \operatorname{vol}`
and
$`\int_M \langle d_t d_t^* \alpha, \beta\rangle \operatorname{vol} = \int_M \langle d_t^* \alpha, d_t^* \beta\rangle \operatorname{vol}`,
the Witten Laplacian is formally self-adjoint and nonnegative, and a compactly supported form of
positive degree lies in its kernel exactly when it is annihilated by both $`d_t` and $`d_t^*`. A
compactly supported function $`g` lies in it exactly when $`d_t g = 0`, that is, when $`e^{t f} g`
is locally constant. Every function annihilated by $`d_t` is Witten-harmonic, so
$`\Delta_t e^{-t f} = 0`, and on a compact preconnected boundaryless manifold the Witten-harmonic
functions are exactly the multiples of $`e^{-t f}`. For $`f = x^2` on the line and $`t > 0` this
ground state is the Gaussian $`e^{-t x^2}` of the harmonic oscillator.

The realization of $`\Delta_t` as a self-adjoint operator on square-integrable forms is in
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Basic`, for which
this file also provides $`d_t^*` and $`\Delta_t` on compactly supported forms
({forward}`TauCeti.compactlySupportedForms.wittenCodifferential`,
{forward}`TauCeti.compactlySupportedForms.wittenLaplacian`); its spectral analysis as
$`t \to \infty` is not treated here.

## Main definitions

* {forward}`TauCeti.wittenCodifferential`: the Witten codifferential
  $`d_t^* = e^{t f} d^* e^{-t f}`.
* {forward}`TauCeti.wittenLaplacian`: the Witten Laplacian $`\Delta_t = d_t^* d_t + d_t d_t^*`.
* {forward}`TauCeti.wittenHessianTerm`: the Hessian term $`K_f`, the coefficient of $`t` in
  $`\Delta_t`.
* {forward}`TauCeti.wittenHessianEnd`: the Hessian term at a point, an endomorphism of the
  alternating forms on the tangent space there.
* {forward}`TauCeti.compactlySupportedForms.wittenCodifferential`,
  {forward}`TauCeti.compactlySupportedForms.wittenLaplacian`: $`d_t^*` and $`\Delta_t` on compactly
  supported forms.

## Main results

* {forward}`TauCeti.integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential`: $`d_t^*`
  is the formal adjoint of $`d_t`.
* {forward}`TauCeti.wittenCodifferential_comp_wittenCodifferential`: $`d_t^* \circ d_t^* = 0`.
* {forward}`TauCeti.wittenCodifferential_eq_smul_hodgeStar`:
  $`d_t^* = (-1)^{m (k + 2) + 1} \star d_{-t} \star`.
* {forward}`TauCeti.wittenCodifferential_eq_add_smul`:
  $`d_t^* \beta = d^* \beta + t (-1)^{m (k + 2)} \star(df \land \star\beta)`.
* {forward}`TauCeti.wittenCodifferential_eq_add_smul_gradInteriorₗ`:
  $`d_t^* = d^* + t \iota_{\operatorname{grad}(f)}`.
* {forward}`TauCeti.wittenLaplacian_zero`: at $`t = 0` the Witten Laplacian is the Hodge Laplacian.
* {forward}`TauCeti.wittenLaplacian_wittenExtDerivₗ`,
  {forward}`TauCeti.wittenLaplacian_wittenCodifferential`: $`\Delta_t` commutes with $`d_t` and with
  $`d_t^*`.
* {forward}`TauCeti.wittenLaplacian_eq_add_smul_add_smul`, {forward}`TauCeti.wittenLaplacian_apply`:
  Witten's expansion $`\Delta_t = \Delta + t K_f + t^2 |df|^2`.
* {forward}`TauCeti.wittenHessianTerm_funSMulₗ`: the Hessian term is linear over smooth functions.
* {forward}`TauCeti.wittenHessianTerm_ofFunction`, {forward}`TauCeti.wittenHessianTerm_apply_top`:
  on functions the Hessian term is multiplication by $`\Delta f`, and on top-degree forms by
  $`-\Delta f`.
* {forward}`TauCeti.wittenHessianTerm_apply_eq_wittenHessianEnd`,
  {forward}`TauCeti.wittenLaplacian_apply_eq_wittenHessianEnd`: the Hessian term acts pointwise, and
  Witten's expansion with the pointwise Hessian term.
* {forward}`TauCeti.wittenHessianEnd_zero`, {forward}`TauCeti.wittenHessianEnd_top`: in degree $`0`
  and in the top degree the Hessian term at $`x` is multiplication by $`(\Delta f)(x)` and by
  $`-(\Delta f)(x)`.
* {forward}`TauCeti.integralTopForm_inner_wittenCodifferential_wittenExtDerivₗ`,
  {forward}`TauCeti.integralTopForm_inner_wittenExtDerivₗ_wittenCodifferential`: Green's formulas
  for $`d_t^* d_t` and $`d_t d_t^*`.
* {forward}`TauCeti.integralTopForm_inner_wittenLaplacian_eq_inner_wittenLaplacian`: $`\Delta_t` is
  formally self-adjoint.
* {forward}`TauCeti.integralTopForm_inner_wittenLaplacian_self_nonneg`:
  $`0 \le \int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol}`.
* {forward}`TauCeti.wittenLaplacian_eq_zero_iff`: a compactly supported form of positive degree is
  Witten-harmonic exactly when $`d_t \alpha = 0` and $`d_t^* \alpha = 0`.
* {forward}`TauCeti.wittenLaplacian_eq_zero_iff_wittenExtDerivₗ_eq_zero`: a compactly supported
  function is Witten-harmonic exactly when $`d_t g = 0`.
* {forward}`TauCeti.wittenLaplacian_expSMulEquiv_neg_ofFunction_one`: $`\Delta_t e^{-t f} = 0`.
* {forward}`TauCeti.wittenLaplacian_eq_zero_iff_exists_eq_smul`: on a compact preconnected
  boundaryless manifold, $`\Delta_t g = 0` exactly when $`g` is a constant multiple of $`e^{-t f}`.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692,
  Section 2 (the deformed differential $`d_t`, its adjoint $`d_t^*`, the Laplacian
  $`d_t d_t^* + d_t^* d_t` and its expansion in powers of $`t`).
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, _Schrödinger Operators_, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Multiplication by $`e^{t f}` is symmetric for the pointwise inner product of forms. -/
private theorem alternatingFormInner_expSMulEquiv (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (α β : SmoothForm I M ℝ k) (x : M) :
    alternatingFormInner (TangentSpace I x) k ((expSMulEquiv k f t α).val x) (β.val x) =
      alternatingFormInner (TangentSpace I x) k (α.val x) ((expSMulEquiv k f t β).val x) := by
  simp only [coe_expSMulEquiv, LinearMap.map_smul, LinearMap.smul_apply]

/-- The Hodge star commutes with multiplication by $`e^{t f}`. -/
theorem hodgeStar_expSMulEquiv (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + l = m) (φ : SmoothForm I M ℝ k) :
    SmoothForm.hodgeStar o hkl (expSMulEquiv k f t φ) =
      expSMulEquiv l f t (SmoothForm.hodgeStar o hkl φ) := by
  apply Subtype.ext
  funext x
  simp only [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, coe_expSMulEquiv, map_smul]

/-! ### The Witten codifferential -/

/-- *The Witten codifferential* $`d_t^* = e^{t f} \circ d^* \circ e^{-t f}` of smooth
$`(k + 1)`-forms on an oriented Riemannian manifold of dimension $`m = k + 1 + l`, the formal
adjoint of the Witten differential $`d_t = e^{-t f} \circ d \circ e^{t f}`
({forward}`TauCeti.integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential`). -/
def wittenCodifferential (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + l = m) : SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k :=
  (expSMulEquiv k f t).toLinearMap ∘ₗ SmoothForm.codifferential o hkl ∘ₗ
    (expSMulEquiv (k + 1) f (-t)).toLinearMap

/-- The defining conjugation formula $`d_t^* \beta = e^{t f} d^* (e^{-t f} \beta)`. -/
theorem wittenCodifferential_def (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) :
    wittenCodifferential o f t hkl β =
      expSMulEquiv k f t (SmoothForm.codifferential o hkl (expSMulEquiv (k + 1) f (-t) β)) :=
  (rfl)

/-- *Multiplication by $`e^{-t f}` intertwines $`d_t^*` with $`d^*`:*
$`e^{-t f} d_t^* \beta = d^* (e^{-t f} \beta)`. -/
theorem expSMulEquiv_neg_wittenCodifferential (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) :
    expSMulEquiv k f (-t) (wittenCodifferential o f t hkl β) =
      SmoothForm.codifferential o hkl (expSMulEquiv (k + 1) f (-t) β) := by
  rw [wittenCodifferential_def, ← expSMulEquiv_symm, LinearEquiv.symm_apply_apply]

/-- At $`t = 0` the Witten codifferential is the codifferential. -/
@[simp]
theorem wittenCodifferential_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + 1 + l = m) :
    wittenCodifferential o f 0 hkl = SmoothForm.codifferential o hkl := by
  ext β : 1
  simp [wittenCodifferential_def]

/-- The Witten codifferential does not depend on the orientation. -/
@[simp]
theorem wittenCodifferential_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    wittenCodifferential (-o) f t hkl = wittenCodifferential o f t hkl := by
  ext β : 1
  simp [wittenCodifferential_def]

/-- *The Witten codifferential squares to zero*: $`d_t^* d_t^* \beta = 0`, since it is conjugate to
the codifferential. -/
@[simp]
theorem wittenCodifferential_wittenCodifferential {l' : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m)
    (hkl' : k + 1 + 1 + l' = m) (β : SmoothForm I M ℝ (k + 1 + 1)) :
    wittenCodifferential o f t hkl (wittenCodifferential o f t hkl' β) = 0 := by
  rw [wittenCodifferential_def (hkl := hkl), expSMulEquiv_neg_wittenCodifferential,
    SmoothForm.codifferential_codifferential, map_zero]

/-- The Witten codifferential squares to zero as a linear map: $`d_t^* \circ d_t^* = 0`. -/
@[simp]
theorem wittenCodifferential_comp_wittenCodifferential {l' : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m)
    (hkl' : k + 1 + 1 + l' = m) :
    wittenCodifferential o f t hkl ∘ₗ wittenCodifferential o f t hkl' = 0 :=
  LinearMap.ext (wittenCodifferential_wittenCodifferential o f t hkl hkl')

/-- The Witten codifferential is $`d_t^* = (-1)^{m (k + 2) + 1} \star d_{-t} \star`, the formula
$`d^* = (-1)^{m (k + 2) + 1} \star d \star` of the codifferential with $`d` replaced by $`d_{-t}`.
-/
theorem wittenCodifferential_eq_smul_hodgeStar (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (hlk : l + 1 + k = m)
    (β : SmoothForm I M ℝ (k + 1)) :
    wittenCodifferential o f t hkl β =
      (-1 : ℝ) ^ (m * (k + 2) + 1) •
        SmoothForm.hodgeStar o hlk (wittenExtDerivₗ f (-t) l (SmoothForm.hodgeStar o hkl β)) := by
  -- `e^{t f} (±⋆ d (e^{-t f} ⋆β)) = e^{t f} (±⋆ e^{-t f} d_{-t} ⋆β) = ±⋆ d_{-t} ⋆β`.
  rw [wittenCodifferential_def, SmoothForm.codifferential_apply o hkl hlk, hodgeStar_expSMulEquiv,
    ← expSMulEquiv_wittenExtDerivₗ, hodgeStar_expSMulEquiv, map_smul, ← expSMulEquiv_symm,
    LinearEquiv.apply_symm_apply]

/-- *The Witten codifferential is the local operator
$`d_t^* \beta = d^* \beta + t (-1)^{m (k + 2)} \star(df \land \star\beta)`* on $`(k + 1)`-forms,
where $`df \land \cdot` is exterior multiplication by the differential of {lean}`f`
({name}`TauCeti.SmoothForm.extDerivWedgeₗ`). The zeroth-order operator
$`(-1)^{m (k + 2)} \star(df \land \star\cdot)` is the contraction with the gradient of {lean}`f`
({forward}`TauCeti.wittenCodifferential_eq_add_smul_gradInteriorₗ`). -/
theorem wittenCodifferential_eq_add_smul (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (hlk : l + 1 + k = m)
    (β : SmoothForm I M ℝ (k + 1)) :
    wittenCodifferential o f t hkl β =
      SmoothForm.codifferential o hkl β + (t * (-1 : ℝ) ^ (m * (k + 2))) •
        SmoothForm.hodgeStar o hlk
          (SmoothForm.extDerivWedgeₗ f l (SmoothForm.hodgeStar o hkl β)) := by
  rw [wittenCodifferential_eq_smul_hodgeStar o f t hkl hlk, wittenExtDerivₗ_eq_add_smul,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_add,
    ← SmoothForm.codifferential_apply o hkl hlk, smul_smul, pow_succ]
  congr 2
  ring

/-- The Witten codifferential does not enlarge supports. -/
theorem tsupport_wittenCodifferential_subset (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (wittenCodifferential o f t hkl β).val ⊆
      _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ) β.val := by
  rw [wittenCodifferential_def, tsupport_expSMulEquiv, ← tsupport_expSMulEquiv f (-t) β]
  exact SmoothForm.tsupport_codifferential_subset o hkl _

/-- The Witten codifferential of a compactly supported form is compactly supported. -/
theorem wittenCodifferential_mem_compactlySupportedForms (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) {β : SmoothForm I M ℝ (k + 1)}
    (hβ : β ∈ compactlySupportedForms I M (k + 1)) :
    wittenCodifferential o f t hkl β ∈ compactlySupportedForms I M k := by
  rw [wittenCodifferential_def, expSMulEquiv_mem_compactlySupportedForms_iff]
  exact SmoothForm.codifferential_mem_compactlySupportedForms o hkl
    ((expSMulEquiv_mem_compactlySupportedForms_iff f (-t)).2 hβ)

/-! ### The Witten Laplacian -/

/-- *The Witten Laplacian* $`\Delta_t = d_t^* d_t + d_t d_t^*` of smooth {lean}`k`-forms on an
oriented Riemannian manifold of dimension $`m = k + l`, the Laplacian
{name}`TauCeti.SmoothForm.laplacian` of the Witten differential $`d_t = e^{-t f} d e^{t f}` and the
Witten codifferential $`d_t^* = e^{t f} d^* e^{-t f}`. As for the Hodge Laplacian, in degree $`0`
only $`d_t^* d_t` is present and in the top degree only $`d_t d_t^*`. It is formally self-adjoint
and nonnegative ({forward}`TauCeti.integralTopForm_inner_wittenLaplacian_eq_inner_wittenLaplacian`,
{forward}`TauCeti.integralTopForm_inner_wittenLaplacian_self_nonneg`), and at $`t = 0` it is the
Hodge Laplacian ({forward}`TauCeti.wittenLaplacian_zero`). -/
def wittenLaplacian (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) :
    ∀ {k l : ℕ}, k + l = m → SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  SmoothForm.laplacian (wittenExtDerivₗ f t) fun hkl ↦ wittenCodifferential o f t hkl

/-- The Witten Laplacian is the Laplacian of the pair $`(d_t, d_t^*)`. -/
theorem wittenLaplacian_def (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + l = m) :
    wittenLaplacian o f t hkl =
      SmoothForm.laplacian (wittenExtDerivₗ f t) (fun hkl ↦ wittenCodifferential o f t hkl) hkl :=
  (rfl)

/-- On a zero-dimensional manifold the Witten Laplacian of functions is zero. -/
@[simp]
theorem wittenLaplacian_zero_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : 0 + 0 = m) (g : SmoothForm I M ℝ 0) : wittenLaplacian o f t hkl g = 0 :=
  SmoothForm.laplacian_zero_zero _ _ hkl g

/-- In positive dimension the Witten Laplacian of functions is $`\Delta_t g = d_t^* d_t g`. -/
theorem wittenLaplacian_zero_add_one (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : 0 + (l + 1) = m) (hkl' : 0 + 1 + l = m) (g : SmoothForm I M ℝ 0) :
    wittenLaplacian o f t hkl g = wittenCodifferential o f t hkl' (wittenExtDerivₗ f t 0 g) :=
  SmoothForm.laplacian_zero_add_one _ _ hkl hkl' g

/-- In the top degree the Witten Laplacian is $`\Delta_t \alpha = d_t d_t^* \alpha`. -/
theorem wittenLaplacian_add_one_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + 0 = m) (α : SmoothForm I M ℝ (k + 1)) :
    wittenLaplacian o f t hkl α = wittenExtDerivₗ f t k (wittenCodifferential o f t hkl α) :=
  SmoothForm.laplacian_add_one_zero _ _ hkl α

/-- Strictly between degree $`0` and the top degree the Witten Laplacian is
$`\Delta_t \alpha = d_t^* d_t \alpha + d_t d_t^* \alpha`. -/
theorem wittenLaplacian_add_one_add_one (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m)
    (α : SmoothForm I M ℝ (k + 1)) :
    wittenLaplacian o f t hkl α =
      wittenCodifferential o f t hkl' (wittenExtDerivₗ f t (k + 1) α) +
        wittenExtDerivₗ f t k (wittenCodifferential o f t hkl α) :=
  SmoothForm.laplacian_add_one_add_one _ _ hkl hkl' α

/-- *The Witten Laplacian commutes with the Witten differential*:
$`\Delta_t (d_t \alpha) = d_t (\Delta_t \alpha)`, both sides being $`d_t d_t^* d_t \alpha`. -/
theorem wittenLaplacian_wittenExtDerivₗ (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (α : SmoothForm I M ℝ k) :
    wittenLaplacian o f t hkl (wittenExtDerivₗ f t k α) =
      wittenExtDerivₗ f t k (wittenLaplacian o f t hkl' α) :=
  SmoothForm.laplacian_D (wittenExtDerivₗ_wittenExtDerivₗ f t) hkl hkl' α

/-- *The Witten Laplacian commutes with the Witten codifferential*:
$`\Delta_t (d_t^* \beta) = d_t^* (\Delta_t \beta)`, both sides being $`d_t^* d_t d_t^* \beta`. -/
theorem wittenLaplacian_wittenCodifferential (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (β : SmoothForm I M ℝ (k + 1)) :
    wittenLaplacian o f t hkl' (wittenCodifferential o f t hkl β) =
      wittenCodifferential o f t hkl (wittenLaplacian o f t hkl β) :=
  SmoothForm.laplacian_δ
    (fun hkl hkl' β ↦ wittenCodifferential_wittenCodifferential o f t hkl hkl' β) hkl hkl' β

/-- *At $`t = 0` the Witten Laplacian is the Hodge Laplacian.* -/
@[simp]
theorem wittenLaplacian_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + l = m) : wittenLaplacian o f 0 hkl = SmoothForm.hodgeLaplacian o hkl := by
  simp only [wittenLaplacian_def, SmoothForm.hodgeLaplacian_def, wittenCodifferential_zero,
    show wittenExtDerivₗ (I := I) f 0 = mextDerivₗ I from funext (wittenExtDerivₗ_zero f)]

/-- The Witten Laplacian does not depend on the orientation. -/
@[simp]
theorem wittenLaplacian_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) :
    wittenLaplacian (-o) f t hkl = wittenLaplacian o f t hkl := by
  simp only [wittenLaplacian_def, wittenCodifferential_neg_orientation]

/-- The Witten Laplacian does not enlarge supports. -/
theorem tsupport_wittenLaplacian_subset (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (wittenLaplacian o f t hkl α).val ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val :=
  SmoothForm.tsupport_laplacian_subset (tsupport_wittenExtDerivₗ_subset f t)
    (tsupport_wittenCodifferential_subset o f t) hkl α

/-- The Witten Laplacian of a compactly supported form is compactly supported. -/
theorem wittenLaplacian_mem_compactlySupportedForms (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) :
    wittenLaplacian o f t hkl α ∈ compactlySupportedForms I M k :=
  SmoothForm.laplacian_mem_compactlySupportedForms (wittenExtDerivₗ_mem_compactlySupportedForms f t)
    (wittenCodifferential_mem_compactlySupportedForms o f t) hkl hα

namespace compactlySupportedForms

/-- The Witten codifferential $`d_t^*` of compactly supported smooth forms, which does not enlarge
supports. -/
def wittenCodifferential (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + l = m) :
    compactlySupportedForms I M (k + 1) →ₗ[ℝ] compactlySupportedForms I M k :=
  (TauCeti.wittenCodifferential o f t hkl).restrict fun _ ↦
    wittenCodifferential_mem_compactlySupportedForms o f t hkl

/-- The Witten codifferential of a compactly supported form is its Witten codifferential as a
smooth form. -/
@[simp]
theorem coe_wittenCodifferential (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + l = m) (β : compactlySupportedForms I M (k + 1)) :
    (wittenCodifferential o f t hkl β : SmoothForm I M ℝ k) =
      TauCeti.wittenCodifferential o f t hkl β :=
  (rfl)

/-- At $`t = 0` the Witten codifferential of compactly supported forms is the codifferential. -/
@[simp]
theorem wittenCodifferential_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + 1 + l = m) : wittenCodifferential o f 0 hkl = codifferential o hkl := by
  ext β : 2
  simp

/-- The Witten codifferential of compactly supported forms does not depend on the orientation. -/
@[simp]
theorem wittenCodifferential_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    wittenCodifferential (-o) f t hkl = wittenCodifferential o f t hkl := by
  ext β : 2
  simp

/-- The Witten Laplacian $`\Delta_t` of compactly supported smooth forms, which does not enlarge
supports. -/
def wittenLaplacian (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + l = m) : compactlySupportedForms I M k →ₗ[ℝ] compactlySupportedForms I M k :=
  (TauCeti.wittenLaplacian o f t hkl).restrict fun _ ↦
    wittenLaplacian_mem_compactlySupportedForms o f t hkl

/-- The Witten Laplacian of a compactly supported form is its Witten Laplacian as a smooth
form. -/
@[simp]
theorem coe_wittenLaplacian (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + l = m) (α : compactlySupportedForms I M k) :
    (wittenLaplacian o f t hkl α : SmoothForm I M ℝ k) = TauCeti.wittenLaplacian o f t hkl α :=
  (rfl)

/-- At $`t = 0` the Witten Laplacian of compactly supported forms is the Hodge Laplacian. -/
@[simp]
theorem wittenLaplacian_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + l = m) : wittenLaplacian o f 0 hkl = hodgeLaplacian o hkl := by
  ext α : 2
  simp

/-- The Witten Laplacian of compactly supported forms does not depend on the orientation. -/
@[simp]
theorem wittenLaplacian_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) :
    wittenLaplacian (-o) f t hkl = wittenLaplacian o f t hkl := by
  ext α : 2
  simp

end compactlySupportedForms

/-- *$`e^{-t f}` is Witten-harmonic*: $`\Delta_t e^{-t f} = 0`, since $`d_t` annihilates
$`e^{-t f}`. For $`f = x^2` on the line and $`t > 0` this is the Gaussian ground state $`e^{-t x^2}`
of the harmonic oscillator. -/
theorem wittenLaplacian_expSMulEquiv_neg_ofFunction_one (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hl : 0 + l = m) :
    wittenLaplacian o f t hl
      (expSMulEquiv 0 f (-t) (SmoothForm.ofFunction (ContMDiffMap.const 1))) = 0 := by
  rcases l with _ | l
  · simp
  · rw [wittenLaplacian_zero_add_one o f t hl (by omega),
      wittenExtDerivₗ_expSMulEquiv_neg_ofFunction_one, map_zero]

/-! ### The expansion $`\Delta_t = \Delta + t K_f + t^2 |df|^2` -/

/-- *The Witten codifferential is $`d_t^* = d^* + t \iota_{\operatorname{grad}(f)}`*, for the
contraction with the gradient of {lean}`f` ({name}`TauCeti.SmoothForm.gradInteriorₗ`), just as
$`d_t = d + t df \land \cdot` ({name}`TauCeti.wittenExtDerivₗ_eq_add_smul`). -/
theorem wittenCodifferential_eq_add_smul_gradInteriorₗ (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m) :
    wittenCodifferential o f t hkl =
      SmoothForm.codifferential o hkl + t • SmoothForm.gradInteriorₗ f k := by
  -- `e^{-t f} β = h β` for the smooth function `h = ContMDiffMap.expMul f (-t) = e^{-t f}`,
  -- whose gradient is `-t e^{-t f} grad f`; then `d^*(h β) = h d^*β + t e^{-t f} ι_(grad f) β`.
  have hgrad : Manifold.mgradient I (ContMDiffMap.expMul f (-t)) =
      fun x ↦ (-t * Real.exp (-t * f x)) • Manifold.mgradient I f x := by
    simp_rw [← Manifold.mgradient_exp_const_mul (-t) (f.contMDiff.mdifferentiableAt (by simp)),
      ← ContMDiffMap.expMul_apply f (-t)]
  ext β : 1
  have h1 := ContMDiffMap.expMul_mul_expMul_neg f t
  simp only [ContMDiffMap.expMul_apply] at h1
  have he := LinearMap.congr_fun (expSMulEquiv_eq_funSMulₗ (k := k + 1) f (-t)) β
  rw [LinearEquiv.coe_toLinearMap] at he
  rw [wittenCodifferential_def, he, SmoothForm.codifferential_funSMulₗ]
  apply Subtype.ext
  funext x
  simp only [coe_expSMulEquiv, Submodule.coe_sub, SmoothForm.coe_funSMulₗ,
    SmoothForm.coe_gradInteriorₗ, hgrad, RoughForm.interior_smul_field, LinearMap.add_apply,
    LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_sub, smul_smul, ContMDiffMap.expMul_apply]
  rw [h1 x,
    show Real.exp (t * f x) * (-t * Real.exp (-t * f x)) = -t by linear_combination -t * h1 x,
    one_smul, neg_smul, sub_neg_eq_add]

/-- *The Hessian term of the Witten Laplacian* on smooth {lean}`k`-forms of an oriented Riemannian
manifold of dimension $`m = k + l`,

$`K_f = (\iota_{\operatorname{grad}(f)} d + d \iota_{\operatorname{grad}(f)}) + (d^* (df \land \cdot) + df \land d^* \cdot)`,

with only the first summand of each pair in degree $`0` and only the second in the top degree. It is
the coefficient of $`t` in $`\Delta_t = \Delta + t K_f + t^2 |df|^2`
({forward}`TauCeti.wittenLaplacian_eq_add_smul_add_smul`), and it is a zeroth-order operator, linear
over smooth functions ({forward}`TauCeti.wittenHessianTerm_funSMulₗ`): the derivatives of $`\alpha`
in $`K_f \alpha` cancel. On functions it is multiplication by the Hodge Laplacian $`\Delta f` of
{lean}`f` ({forward}`TauCeti.wittenHessianTerm_ofFunction`). Classically, in an orthonormal frame
$`(e_i)`, $`K_f = \sum_{i,j} \operatorname{Hess} f(e_i, e_j) [e^i \land \cdot, \iota_{e_j}]`; this
frame formula is
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Frame")}`TauCeti.wittenHessianEnd_apply`,
and
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Frame")}`TauCeti.wittenHessianTerm_apply`
gives $`K_f` in closed form (both in
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Frame`). -/
def wittenHessianTerm (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) :
    ∀ {k l : ℕ}, k + l = m → SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k :=
  fun hkl ↦
    SmoothForm.laplacian (mextDerivₗ I) (fun {k _} _ ↦ SmoothForm.gradInteriorₗ f k) hkl +
      SmoothForm.laplacian (SmoothForm.extDerivWedgeₗ f)
        (fun hkl ↦ SmoothForm.codifferential o hkl) hkl

/-- The Hessian term is the sum of the Laplacians of the pairs
$`(d, \iota_{\operatorname{grad}(f)})` and $`(df \land \cdot, d^*)`. -/
theorem wittenHessianTerm_def (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + l = m) :
    wittenHessianTerm o f hkl =
      SmoothForm.laplacian (mextDerivₗ I) (fun {k _} _ ↦ SmoothForm.gradInteriorₗ f k) hkl +
        SmoothForm.laplacian (SmoothForm.extDerivWedgeₗ f)
          (fun hkl ↦ SmoothForm.codifferential o hkl) hkl :=
  (rfl)

/-- The Hessian term does not depend on the orientation. -/
@[simp]
theorem wittenHessianTerm_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = m) :
    wittenHessianTerm (-o) f hkl = wittenHessianTerm o f hkl := by
  simp only [wittenHessianTerm_def, SmoothForm.codifferential_neg_orientation]

/-- *The expansion of the Witten Laplacian* in powers of {lean}`t`:
$`\Delta_t = \Delta + t K_f + t^2 (\iota_{\operatorname{grad}(f)} (df \land \cdot) + df \land \iota_{\operatorname{grad}(f)} \cdot)`,
where $`\Delta` is the Hodge Laplacian and $`K_f` the Hessian term
{name}`TauCeti.wittenHessianTerm`. The last operator is multiplication by $`|df|^2`
({name}`TauCeti.SmoothForm.laplacian_extDerivWedgeₗ_gradInteriorₗ_apply`), which gives the pointwise
form {forward}`TauCeti.wittenLaplacian_apply`. -/
theorem wittenLaplacian_eq_add_smul_add_smul (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) :
    wittenLaplacian o f t hkl =
      SmoothForm.hodgeLaplacian o hkl + t • wittenHessianTerm o f hkl +
        t ^ 2 • SmoothForm.laplacian (SmoothForm.extDerivWedgeₗ f)
          (fun {k _} _ ↦ SmoothForm.gradInteriorₗ f k) hkl := by
  have hD : wittenExtDerivₗ (I := I) f t =
      fun k ↦ mextDerivₗ I k + t • SmoothForm.extDerivWedgeₗ f k :=
    funext (wittenExtDerivₗ_eq_add_smul f t)
  simp only [wittenLaplacian_def, hD, wittenCodifferential_eq_add_smul_gradInteriorₗ,
    SmoothForm.laplacian_add_smul, wittenHessianTerm_def, SmoothForm.hodgeLaplacian_def]

/-- *Witten's formula $`\Delta_t \alpha = \Delta \alpha + t K_f \alpha + t^2 |df|^2 \alpha`*,
pointwise, for the Hodge Laplacian $`\Delta`, the zeroth-order Hessian term $`K_f`
({name}`TauCeti.wittenHessianTerm`) and the norm of the gradient of {lean}`f`. -/
theorem wittenLaplacian_apply (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + l = m) (α : SmoothForm I M ℝ k) (x : M) :
    (wittenLaplacian o f t hkl α).val x =
      (SmoothForm.hodgeLaplacian o hkl α).val x + t • (wittenHessianTerm o f hkl α).val x +
        (t ^ 2 * ‖Manifold.mgradient I f x‖ ^ 2) • α.val x := by
  have hP := SmoothForm.laplacian_extDerivWedgeₗ_gradInteriorₗ_apply (I := I)
    (o.fact_finrank_tangentSpace x).out f hkl α x
  simp only [wittenLaplacian_eq_add_smul_add_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, hP, smul_smul]

/-- *The Hessian term is a zeroth-order operator*: it is linear over smooth functions,
$`K_f (g \alpha) = g K_f \alpha`. The first-order terms $`dg \land \cdot` and
$`\iota_{\operatorname{grad}(g)}` produced by the Leibniz rules for $`d` and $`d^*` combine into
$`\langle \operatorname{grad}(f), \operatorname{grad}(g)\rangle - \langle \operatorname{grad}(g), \operatorname{grad}(f)\rangle = 0`,
by the Koszul identity {name}`TauCeti.SmoothForm.extDerivWedgeₗ_gradInteriorₗ_add_apply`. -/
@[simp]
theorem wittenHessianTerm_funSMulₗ (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + l = m) (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k) :
    wittenHessianTerm o f hkl (SmoothForm.funSMulₗ g α) =
      SmoothForm.funSMulₗ g (wittenHessianTerm o f hkl α) := by
  apply Subtype.ext
  funext x
  have hm : Module.finrank ℝ E = m := (o.fact_finrank_tangentSpace x).out
  have hgf := real_inner_comm (Manifold.mgradient I f x) (Manifold.mgradient I g x)
  rcases k with _ | k <;> rcases l with _ | l
  · simp [wittenHessianTerm_def]
  · have h : 0 + 1 + l = m := by omega
    simp only [wittenHessianTerm_def, LinearMap.add_apply,
      SmoothForm.laplacian_zero_add_one _ _ hkl h,
      SmoothForm.mextDerivₗ_funSMulₗ, SmoothForm.extDerivWedgeₗ_funSMulₗ,
      SmoothForm.codifferential_funSMulₗ, map_add, SmoothForm.gradInteriorₗ_funSMulₗ,
      Submodule.coe_add, Submodule.coe_sub, SmoothForm.coe_funSMulₗ, Pi.add_apply, Pi.sub_apply,
      SmoothForm.gradInteriorₗ_extDerivWedgeₗ_zero_apply, hgf]
    abel
  · -- In the top degree the Koszul identity reads `dg ∧ ι_(grad f) α = ⟪grad f, grad g⟫ α`,
    -- and symmetrically.
    have hm' : Module.finrank ℝ E = k + 1 := by omega
    simp only [wittenHessianTerm_def, LinearMap.add_apply, SmoothForm.laplacian_add_one_zero,
      SmoothForm.mextDerivₗ_funSMulₗ, SmoothForm.extDerivWedgeₗ_funSMulₗ,
      SmoothForm.codifferential_funSMulₗ, map_add, map_sub, SmoothForm.gradInteriorₗ_funSMulₗ,
      Submodule.coe_add, Submodule.coe_sub, SmoothForm.coe_funSMulₗ, Pi.add_apply, Pi.sub_apply,
      SmoothForm.extDerivWedgeₗ_gradInteriorₗ_apply_top hm', hgf]
    abel
  · have h : k + 1 + 1 + l = m := by omega
    simp only [wittenHessianTerm_def, LinearMap.add_apply,
      SmoothForm.laplacian_add_one_add_one _ _ hkl h, SmoothForm.mextDerivₗ_funSMulₗ,
      SmoothForm.extDerivWedgeₗ_funSMulₗ, SmoothForm.codifferential_funSMulₗ, map_add, map_sub,
      SmoothForm.gradInteriorₗ_funSMulₗ, Submodule.coe_add, Submodule.coe_sub,
      SmoothForm.coe_funSMulₗ, Pi.add_apply, Pi.sub_apply]
    linear_combination (norm := module)
      SmoothForm.extDerivWedgeₗ_gradInteriorₗ_add_apply g f α x -
        SmoothForm.extDerivWedgeₗ_gradInteriorₗ_add_apply f g α x - hgf • α.val x

/-- *On functions the Hessian term is multiplication by $`\Delta f`*: $`K_f g = (\Delta f) g` for
the Hodge Laplacian $`\Delta f = d^* df` of {lean}`f`. Together with
{name}`TauCeti.wittenLaplacian_apply` this is the Schrödinger form
$`\Delta_t g = \Delta g + t (\Delta f) g + t^2 |df|^2 g` of the Witten Laplacian on functions; for
$`f = x^2` on the line it is the harmonic oscillator $`-g'' - 2 t g + 4 t^2 x^2 g`. -/
theorem wittenHessianTerm_ofFunction (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hl : 0 + l = m) (g : C^∞⟮I, M; ℝ⟯) :
    wittenHessianTerm o f hl (SmoothForm.ofFunction g) =
      SmoothForm.funSMulₗ g (SmoothForm.hodgeLaplacian o hl (SmoothForm.ofFunction f)) := by
  -- `g = g · 1`, and `K_f 1 = ι_(grad f) (d 1) + d^* (df ∧ 1) = d^* df`.
  set one := SmoothForm.ofFunction (I := I) (M := M) (ContMDiffMap.const (1 : ℝ))
  have hd1 : mextDerivₗ I 0 one = 0 := mextDerivₗ_ofFunction_const I 1
  rw [SmoothForm.ofFunction_eq_funSMulₗ_one g, wittenHessianTerm_funSMulₗ]
  congr 1
  rcases l with _ | l
  · simp [wittenHessianTerm_def]
  · have hε : SmoothForm.extDerivWedgeₗ f 0 one = mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
      rw [SmoothForm.ofFunction_eq_funSMulₗ_one f, SmoothForm.mextDerivₗ_funSMulₗ, hd1, map_zero]
      exact (add_zero _).symm
    rw [wittenHessianTerm_def, LinearMap.add_apply, SmoothForm.laplacian_zero_add_one _ _ hl
      (by omega), SmoothForm.laplacian_zero_add_one _ _ hl (by omega), hd1, hε,
      SmoothForm.hodgeLaplacian_zero_add_one_eq_comp o hl (by omega)]
    simp only [map_zero, zero_add, LinearMap.comp_apply]

/-- *On top-degree forms the Hessian term is multiplication by $`-\Delta f`*:
$`K_f \alpha = -(\Delta f) \alpha` for the Hodge Laplacian
$`\Delta f = -\operatorname{div} \operatorname{grad}(f)` of {lean}`f`. Indeed $`d^*` annihilates the
volume form, and
$`d \iota_{\operatorname{grad}(f)} \operatorname{vol} = (\operatorname{div} \operatorname{grad}(f)) \operatorname{vol}`.
Together with {name}`TauCeti.wittenLaplacian_apply` this gives
$`\Delta_t \alpha = \Delta\alpha - t (\Delta f) \alpha + t^2 |df|^2 \alpha` in the top degree; for
$`f = x^2` on the line it is the operator $`-g'' + 2 t g + 4 t^2 x^2 g` on $`g\, dx`. -/
theorem wittenHessianTerm_apply_top (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + 0 = m) (hl : 0 + m = m) (α : SmoothForm I M ℝ k) (x : M) :
    (wittenHessianTerm o f hkl α).val x =
      (-(SmoothForm.hodgeLaplacian o hl (SmoothForm.ofFunction f)).val x 0) • α.val x := by
  rcases k with _ | k
  · obtain rfl : m = 0 := by omega
    simp [wittenHessianTerm_def]
  obtain rfl : m = k + 1 := by omega
  -- Write `α = g vol` for a smooth function `g` and the volume form `vol = ⋆1`.
  obtain ⟨g, hα⟩ := SmoothForm.exists_eq_funSMulₗ_hodgeStar_ofFunction_one o hkl hl α
  set one := SmoothForm.ofFunction (I := I) (M := M) (ContMDiffMap.const (1 : ℝ))
  set vol := SmoothForm.hodgeStar o hl one
  have hvol : (vol : RoughForm I M ℝ (k + 1)) = riemannianVolumeForm o :=
    SmoothForm.coe_hodgeStar_ofFunction_one o hl
  -- `K_f vol = d ι_(grad f) vol + df ∧ d^* vol`, and `d^* vol = 0`.
  have hK : (wittenHessianTerm o f hkl vol : RoughForm I M ℝ (k + 1)) =
      fun y ↦ Manifold.divergence I (Manifold.mgradient I f) y • riemannianVolumeForm o y := by
    rw [wittenHessianTerm_def, LinearMap.add_apply, SmoothForm.laplacian_add_one_zero,
      SmoothForm.laplacian_add_one_zero, SmoothForm.codifferential_hodgeStar_ofFunction_const]
    simp only [map_zero, add_zero, mextDerivₗ_apply, SmoothForm.coe_gradInteriorₗ, hvol]
    exact mextDeriv_interior_riemannianVolumeForm o
      (Manifold.mdifferentiable_mgradient (f.contMDiff.of_le (by simp)))
  -- `Δf = -div grad f`.
  have hΔ := congrFun (SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o hl
    (SmoothForm.ofFunction f)) x
  have hΔ0 : (SmoothForm.hodgeLaplacian o hl (SmoothForm.ofFunction f)).val x 0 =
      -Manifold.divergence I (Manifold.mgradient I f) x := by
    simp only [hΔ, RoughForm.ofFunction_apply, Pi.neg_apply, Manifold.laplaceBeltrami_def,
      SmoothForm.ofFunction_apply_zero]
  conv_lhs => rw [hα, wittenHessianTerm_funSMulₗ, SmoothForm.coe_funSMulₗ]
  rw [hK, hΔ0, neg_neg, hα, SmoothForm.coe_funSMulₗ, hvol, smul_comm]

/-! ### The Hessian term at a point -/

section Pointwise

variable [T2Space M]

/-- *The Hessian term at a point*: the endomorphism of the alternating {lean}`k`-forms on the
tangent space at {lean}`x` by which the Hessian term $`K_f` ({name}`TauCeti.wittenHessianTerm`) acts
at {lean}`x`, $`(K_f \alpha)(x) = K_f(x) (\alpha(x))`
({forward}`TauCeti.wittenHessianTerm_apply_eq_wittenHessianEnd`). It exists because $`K_f` is linear
over smooth functions ({name}`TauCeti.wittenHessianTerm_funSMulₗ`), and it is the only linear map
with this property ({name}`TauCeti.SmoothForm.fiberMap_eq_of_forall`). Classically it is
$`\sum_{i,j} \operatorname{Hess} f(e_i, e_j) [e^i \land \cdot, \iota_{e_j}]` in an orthonormal basis
$`(e_i)` of the tangent space at {lean}`x`; this formula is
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Frame")}`TauCeti.wittenHessianEnd_apply`
(in {module -checked}`TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Frame`). -/
def wittenHessianEnd (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = m)
    (x : M) : (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
  SmoothForm.fiberMap x (wittenHessianTerm o f hkl) (wittenHessianTerm_funSMulₗ o f hkl)

/-- *The Hessian term acts pointwise*: $`(K_f \alpha)(x) = K_f(x) (\alpha(x))`, so
$`(K_f \alpha)(x)` only depends on the value of {lean}`α` at {lean}`x`. -/
theorem wittenHessianTerm_apply_eq_wittenHessianEnd (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = m) (α : SmoothForm I M ℝ k) (x : M) :
    (wittenHessianTerm o f hkl α).val x = wittenHessianEnd o f hkl x (α.val x) :=
  SmoothForm.apply_eq_fiberMap (wittenHessianTerm_funSMulₗ o f hkl) α x

/-- *Witten's formula with a pointwise Hessian term*:
$`(\Delta_t \alpha)(x) = (\Delta\alpha)(x) + t K_f(x) (\alpha(x)) + t^2 |df(x)|^2 \alpha(x)`. Only
the Hodge Laplacian $`\Delta\alpha` involves derivatives of {lean}`α`; the other two terms are
endomorphisms of the fibre at {lean}`x` applied to $`\alpha(x)`. -/
theorem wittenLaplacian_apply_eq_wittenHessianEnd (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) (α : SmoothForm I M ℝ k) (x : M) :
    (wittenLaplacian o f t hkl α).val x =
      (SmoothForm.hodgeLaplacian o hkl α).val x + t • wittenHessianEnd o f hkl x (α.val x) +
        (t ^ 2 * ‖Manifold.mgradient I f x‖ ^ 2) • α.val x := by
  rw [wittenLaplacian_apply, wittenHessianTerm_apply_eq_wittenHessianEnd]

/-- *In degree $`0` the Hessian term at a point is multiplication by $`(\Delta f)(x)`*, for the
Hodge Laplacian $`\Delta f = d^* df` of {lean}`f`. -/
theorem wittenHessianEnd_zero (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hl : 0 + l = m) (x : M) :
    wittenHessianEnd o f hl x =
      ((SmoothForm.hodgeLaplacian o hl (SmoothForm.ofFunction f)).val x 0) • LinearMap.id := by
  refine SmoothForm.fiberMap_eq_smul_id_of_forall _ fun α ↦ ?_
  -- A smooth `0`-form is the `0`-form of a function `g`, and `K_f g = (Δf) g`.
  set g : C^∞⟮I, M; ℝ⟯ := ⟨_, α.contMDiff_apply_zero⟩
  have hα : α = SmoothForm.ofFunction g := SmoothForm.eq_ofFunction α
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [Subsingleton.elim v 0]
  conv_lhs => rw [hα, wittenHessianTerm_ofFunction, SmoothForm.coe_funSMulₗ]
  -- `g x` is `α(x)` at the empty tuple, by `ContMDiffMap.coeFn_mk`.
  have hg : g x = α.val x 0 := congrFun (ContMDiffMap.coeFn_mk _ α.contMDiff_apply_zero) x
  simp only [smul_apply, smul_eq_mul, hg, mul_comm]

/-- *In the top degree the Hessian term at a point is multiplication by $`-(\Delta f)(x)`*, for the
Hodge Laplacian $`\Delta f = -\operatorname{div} \operatorname{grad}(f)` of {lean}`f`. -/
theorem wittenHessianEnd_top (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + 0 = m) (x : M) :
    wittenHessianEnd o f hkl x =
      (-(SmoothForm.hodgeLaplacian o (zero_add m) (SmoothForm.ofFunction f)).val x 0) •
        LinearMap.id :=
  SmoothForm.fiberMap_eq_smul_id_of_forall _ fun α ↦
    wittenHessianTerm_apply_top o f hkl (zero_add m) α x

end Pointwise

/-! ### Green's formulas -/

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- *The Witten codifferential is the formal adjoint of the Witten differential*: on an oriented
boundaryless Riemannian manifold, for smooth forms {lean}`α` of degree {lean}`k` and {lean}`β` of
degree $`k + 1`, one of them compactly supported,
$`\int_M \langle d_t \alpha, \beta\rangle \operatorname{vol} = \int_M \langle \alpha, d_t^* \beta\rangle \operatorname{vol}`,
where $`\langle \cdot, \cdot \rangle` is the pointwise inner product of forms and
$`\operatorname{vol}` the Riemannian volume form. -/
theorem integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m)
    (α : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((wittenExtDerivₗ f t k α).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) ((wittenCodifferential o f t hkl β).val x) • riemannianVolumeForm o x) := by
  -- Move `e^{-t f}` from `d (e^{t f} α)` onto `β`, use that `d^*` is the adjoint of `d`, and
  -- move `e^{t f}` from `e^{t f} α` onto `d^* (e^{-t f} β)`.
  simp_rw [wittenExtDerivₗ_def, alternatingFormInner_expSMulEquiv, wittenCodifferential_def,
    ← alternatingFormInner_expSMulEquiv f t α]
  exact SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential o hkl _ _
    (h.imp (expSMulEquiv_mem_compactlySupportedForms_iff f t).2
      (expSMulEquiv_mem_compactlySupportedForms_iff f (-t)).2)

/-- *Green's formula for $`d_t^* d_t`*: on an oriented boundaryless Riemannian manifold,
$`\int_M \langle d_t^* d_t \alpha, \beta\rangle \operatorname{vol} = \int_M \langle d_t \alpha, d_t \beta\rangle \operatorname{vol}`
for smooth {lean}`k`-forms {lean}`α` and {lean}`β`, one of them compactly supported. -/
theorem integralTopForm_inner_wittenCodifferential_wittenExtDerivₗ
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m)
    (α β : SmoothForm I M ℝ k)
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenCodifferential o f t hkl (wittenExtDerivₗ f t k α)).val x) (β.val x) •
          riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((wittenExtDerivₗ f t k α).val x) ((wittenExtDerivₗ f t k β).val x) •
          riemannianVolumeForm o x) :=
  SmoothForm.integralTopForm_inner_codiff_diff o (wittenExtDerivₗ_mem_compactlySupportedForms f t)
    (integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t) hkl α β h

/-- *Green's formula for $`d_t d_t^*`*: on an oriented boundaryless Riemannian manifold,
$`\int_M \langle d_t d_t^* \alpha, \beta\rangle \operatorname{vol} = \int_M \langle d_t^* \alpha, d_t^* \beta\rangle \operatorname{vol}`
for smooth $`(k + 1)`-forms {lean}`α` and {lean}`β`, one of them compactly supported. -/
theorem integralTopForm_inner_wittenExtDerivₗ_wittenCodifferential
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + 1 + l = m)
    (α β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M (k + 1) ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((wittenExtDerivₗ f t k (wittenCodifferential o f t hkl α)).val x) (β.val x) •
          riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenCodifferential o f t hkl α).val x) ((wittenCodifferential o f t hkl β).val x) •
          riemannianVolumeForm o x) :=
  SmoothForm.integralTopForm_inner_diff_codiff o
    (wittenCodifferential_mem_compactlySupportedForms o f t)
    (integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t) hkl α β h

/-- *The Dirichlet pairing of the Witten Laplacian*: on an oriented boundaryless Riemannian
manifold, strictly between degree $`0` and the top degree,
$`\int_M \langle \Delta_t \alpha, \beta\rangle \operatorname{vol} = \int_M \langle d_t \alpha, d_t \beta\rangle \operatorname{vol} + \int_M \langle d_t^* \alpha, d_t^* \beta\rangle \operatorname{vol}`
for smooth forms {lean}`α` and {lean}`β`, one of them compactly supported. -/
theorem integralTopForm_inner_wittenLaplacian_add_one_add_one
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + (l + 1) = m) (α β : SmoothForm I M ℝ (k + 1))
    (h : α ∈ compactlySupportedForms I M (k + 1) ∨ β ∈ compactlySupportedForms I M (k + 1)) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((wittenLaplacian o f t hkl α).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1 + 1)
        ((wittenExtDerivₗ f t (k + 1) α).val x) ((wittenExtDerivₗ f t (k + 1) β).val x) •
          riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenCodifferential o f t hkl α).val x) ((wittenCodifferential o f t hkl β).val x) •
          riemannianVolumeForm o x) :=
  SmoothForm.integralTopForm_inner_laplacian_add_one_add_one o
    (wittenExtDerivₗ_mem_compactlySupportedForms f t)
    (wittenCodifferential_mem_compactlySupportedForms o f t)
    (integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t) hkl α β h

/-- *The Witten Laplacian is formally self-adjoint*: on an oriented boundaryless Riemannian
manifold,
$`\int_M \langle\Delta_t \alpha, \beta\rangle \operatorname{vol} = \int_M \langle\alpha, \Delta_t \beta\rangle \operatorname{vol}`
for smooth {lean}`k`-forms {lean}`α` and {lean}`β`, one of them compactly supported. -/
theorem integralTopForm_inner_wittenLaplacian_eq_inner_wittenLaplacian
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m)
    (α β : SmoothForm I M ℝ k)
    (h : α ∈ compactlySupportedForms I M k ∨ β ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (β.val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) ((wittenLaplacian o f t hkl β).val x) • riemannianVolumeForm o x) :=
  SmoothForm.integralTopForm_inner_laplacian_eq_inner_laplacian o
    (wittenExtDerivₗ_mem_compactlySupportedForms f t)
    (wittenCodifferential_mem_compactlySupportedForms o f t)
    (integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t) hkl α β h

/-- *The Witten Laplacian is nonnegative*: on an oriented boundaryless Riemannian manifold,
$`0 \le \int_M \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol}` for every compactly
supported smooth form {lean}`α`. -/
theorem integralTopForm_inner_wittenLaplacian_self_nonneg (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) :
    0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) :=
  SmoothForm.integralTopForm_inner_laplacian_self_nonneg o
    (integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t) hkl hα

/-! ### Witten-harmonic forms -/

/-- *Witten-harmonic functions*: on an oriented boundaryless Riemannian manifold, a compactly
supported smooth function {lean}`g` satisfies $`\Delta_t g = 0` exactly when $`d_t g = 0`. -/
theorem wittenLaplacian_eq_zero_iff_wittenExtDerivₗ_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hl : 0 + l = m)
    {g : SmoothForm I M ℝ 0} (hg : g ∈ compactlySupportedForms I M 0) :
    wittenLaplacian o f t hl g = 0 ↔ wittenExtDerivₗ f t 0 g = 0 :=
  SmoothForm.laplacian_eq_zero_iff_apply_eq_zero o
    (wittenExtDerivₗ_mem_compactlySupportedForms f t)
    (integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t) hl hg

/-- *Witten-harmonic forms are $`d_t`-closed and $`d_t^*`-closed*: on an oriented boundaryless
Riemannian manifold, a compactly supported smooth form {lean}`α` of positive degree satisfies
$`\Delta_t \alpha = 0` exactly when $`d_t \alpha = 0` and $`d_t^* \alpha = 0`. -/
theorem wittenLaplacian_eq_zero_iff (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + l = m) {α : SmoothForm I M ℝ (k + 1)}
    (hα : α ∈ compactlySupportedForms I M (k + 1)) :
    wittenLaplacian o f t hkl α = 0 ↔
      wittenExtDerivₗ f t (k + 1) α = 0 ∧ wittenCodifferential o f t hkl α = 0 :=
  SmoothForm.laplacian_eq_zero_iff o
    (wittenExtDerivₗ_mem_compactlySupportedForms f t)
    (wittenCodifferential_mem_compactlySupportedForms o f t)
    (integralTopForm_inner_wittenExtDerivₗ_eq_inner_wittenCodifferential o f t) hkl hα

omit [SigmaCompactSpace M] in
/-- *Witten-harmonic functions on a closed preconnected manifold*: on a compact preconnected
oriented boundaryless Riemannian manifold, a smooth function {lean}`g` satisfies $`\Delta_t g = 0`
exactly when it is a constant multiple of $`e^{-t f}`. -/
theorem wittenLaplacian_eq_zero_iff_exists_eq_smul [CompactSpace M] [PreconnectedSpace M]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hl : 0 + l = m)
    (g : SmoothForm I M ℝ 0) :
    wittenLaplacian o f t hl g = 0 ↔
      ∃ c : ℝ, g = c • expSMulEquiv 0 f (-t) (SmoothForm.ofFunction (ContMDiffMap.const 1)) :=
  (wittenLaplacian_eq_zero_iff_wittenExtDerivₗ_eq_zero o f t hl (by simp)).trans
    (wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul g)

end TauCeti
