/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# The Witten differential, codifferential and Laplacian of forms in an orthonormal frame

Let $`V` be an oriented finite-dimensional real inner product space, $`f : V \to \mathbb{R}` a
function and $`t` a real parameter. On differential $`k`-forms $`\omega`, functions from $`V`
to continuous alternating maps $`V^k \to \mathbb{R}` ({name}`ContinuousAlternatingMap`), Witten's
deformation of the exterior derivative and its formal adjoint are

* $`d_t \omega = d\omega + t\, df \wedge \omega` ({forward}`TauCeti.wittenExtDeriv`), where
  $`df \land \cdot` is the exterior multiplication {name}`TauCeti.wedgeCovector` applied to
  $`\nabla f(x)` by the gradient, and
* $`\delta_t \omega = \delta\omega + t\, \iota_{\nabla f} \omega`
  ({forward}`Orientation.wittenCodifferential`), where $`\delta = \pm \star d \star` is the
  codifferential {name}`Orientation.codifferential` built from the Hodge star and the interior
  product $`\iota_u \alpha` is {name}`ContinuousAlternatingMap.curryLeft` applied to $`\alpha` and
  $`u`.

They are the conjugates $`d_t = e^{-t f} d e^{t f}`
({forward}`TauCeti.wittenExtDeriv_apply_eq_exp_smul`) and $`\delta_t = e^{t f} \delta e^{-t f}`
({forward}`Orientation.wittenCodifferential_apply_eq_exp_smul`), so $`\delta_t` is the formal
adjoint of $`d_t`:
$`\int \langle d_t \varphi, \psi \rangle = \int \langle \varphi, \delta_t \psi \rangle` for
compactly supported $`\psi`
({forward}`Orientation.integral_alternatingFormInner_wittenExtDeriv_eq_wittenCodifferential`). In an
orthonormal frame $`(e_i)`, with $`\partial_i` the derivative in the direction $`e_i` and
$`\varepsilon_{e_i}` exterior multiplication by $`e^i`, they read
$`d_t \omega = \sum_i \varepsilon_{e_i} (\partial_i \omega + t\, \partial_i f\, \omega)`
({forward}`TauCeti.wittenExtDeriv_eq_sum`) and
$`\delta_t \omega = \sum_i \iota_{e_i} (-\partial_i \omega + t\, \partial_i f\, \omega)`
({forward}`Orientation.wittenCodifferential_eq_sum`).

The main result is *Witten's frame formula* for the Witten Laplacian
$`\Delta_t = \delta_t d_t + d_t \delta_t`
({forward}`Orientation.wittenCodifferential_wittenExtDeriv_add_wittenExtDeriv_wittenCodifferential`):
for $`f` and a form $`\omega` of intermediate degree that are $`C^2` at $`x`,

$`\Delta_t \omega = -\Delta\omega + t^2 |\nabla f|^2 \omega + t \sum_{i,j} \operatorname{Hess} f(e_i, e_j) [\varepsilon_{e_i}, \iota_{e_j}] \omega`,

where $`\Delta = \sum_i \partial_i^2` is Mathlib's Laplacian of $`\omega` as a vector-valued
function (so $`-\Delta` is the Hodge Laplacian of Euclidean space,
{name}`Orientation.codifferential_extDeriv_add_extDeriv_codifferential_eq_neg_laplacian`) and
$`[\varepsilon_{e_i}, \iota_{e_j}] = \varepsilon_{e_i} \iota_{e_j} - \iota_{e_j} \varepsilon_{e_i}`.
In degree zero only $`\delta_t d_t` occurs and the Hessian term is multiplication by $`-t \Delta f`
({forward}`Orientation.wittenCodifferential_wittenExtDeriv_of_degree_zero`); in the top degree only
$`d_t \delta_t` occurs and it is multiplication by $`t \Delta f`
({forward}`Orientation.wittenExtDeriv_wittenCodifferential_of_eq_finrank`). For $`f = x^2` on the
line these two formulas specialize to the harmonic oscillators $`-\partial^2 + 4 t^2 x^2 - 2 t` on
functions and $`-\partial^2 + 4 t^2 x^2 + 2 t` on one-forms.

These are the flat, chart-level versions of the Witten operators of a Riemannian manifold built from
the Hodge star, and the frame formula is the local model of the Witten Laplacian near a critical
point where the metric is Euclidean. The computation has the same shape as the frame formula
{name (scope := "TauCeti.Analysis.Calculus.WittenLaplacian.Basic")}`TauCeti.euclideanWittenLaplacian_apply`
for the coordinate operators acting on coefficient families; here the operators are those of the
Hodge star and act on the forms themselves. The proof expands $`\delta_t d_t` and $`d_t \delta_t` as
double sums over the frame and uses the anticommutation relation
$`\iota_{e_j} \varepsilon_{e_i} + \varepsilon_{e_i} \iota_{e_j} = \langle e_j, e_i \rangle`
({name}`TauCeti.curryLeftFlipL_wedgeCovector_add`) together with the symmetry of second derivatives.
The two versions are identified, in the coordinates of an orthonormal frame, in
{module -checked}`TauCeti.Analysis.Calculus.WittenLaplacian.Coordinates`.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340, §2.
-/

public section

noncomputable section

open Module Laplacian InnerProductSpace
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {k : ℕ}

namespace TauCeti

/-- *The Witten differential* $`d_t \omega = d\omega + t\, df \wedge \omega` of differential
{lean}`k`-forms on a finite-dimensional real inner product space, where $`df \land \cdot` is
exterior multiplication by the covector $`\langle \nabla f(x), \cdot \rangle = df(x)`. -/
def wittenExtDeriv (f : V → ℝ) (t : ℝ) (ω : V → V [⋀^Fin k]→L[ℝ] ℝ) (x : V) :
    V [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  extDeriv ω x + t • wedgeCovector (gradient f x) k (ω x)

theorem wittenExtDeriv_apply (f : V → ℝ) (t : ℝ) (ω : V → V [⋀^Fin k]→L[ℝ] ℝ) (x : V) :
    wittenExtDeriv f t ω x = extDeriv ω x + t • wedgeCovector (gradient f x) k (ω x) :=
  (rfl)

/-- At $`t = 0` the Witten differential is the exterior derivative. -/
@[simp]
theorem wittenExtDeriv_zero (f : V → ℝ) (ω : V → V [⋀^Fin k]→L[ℝ] ℝ) :
    wittenExtDeriv f 0 ω = extDeriv ω := by
  funext x
  simp [wittenExtDeriv_apply]

/-- *The Witten differential in an orthonormal frame*:
$`d_t \omega = \sum_i \varepsilon_{e_i} (\partial_i \omega + t\, \partial_i f\, \omega)`. -/
theorem wittenExtDeriv_eq_sum (b : OrthonormalBasis ι ℝ V) (f : V → ℝ) (t : ℝ)
    (ω : V → V [⋀^Fin k]→L[ℝ] ℝ) (x : V) :
    wittenExtDeriv f t ω x =
      ∑ i, wedgeCovector (b i) k (fderiv ℝ ω x (b i) + (t * fderiv ℝ f x (b i)) • ω x) := by
  rw [wittenExtDeriv_apply, extDeriv_eq_sum_wedgeCovector b, wedgeCovector_eq_sum b,
    sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_gradient_left, smul_apply, map_add, map_smul, smul_smul]

/-- *The Witten differential is the conjugate $`d_t = e^{-t f} d e^{t f}` of the exterior
derivative*: for {lean}`f` and {lean}`ω` differentiable at {lean}`x`,
$`d_t \omega = e^{-t f} d(e^{t f} \omega)` at {lean}`x`. -/
theorem wittenExtDeriv_apply_eq_exp_smul {f : V → ℝ} {ω : V → V [⋀^Fin k]→L[ℝ] ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hω : DifferentiableAt ℝ ω x) (t : ℝ) :
    wittenExtDeriv f t ω x =
      Real.exp (-(t * f x)) • extDeriv (fun y ↦ Real.exp (t * f y) • ω y) x := by
  have hc : HasFDerivAt (fun y ↦ Real.exp (t * f y))
      (innerSL ℝ ((Real.exp (t * f x) * t) • gradient f x)) x :=
    (hf.hasFDerivAt.const_mul t).exp.congr_fderiv <| by
      ext v
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, inner_gradient_left,
        smul_eq_mul]
      ring
  -- `extDeriv_function_smul` is stated for the pointwise product `c • ω` of the two functions.
  rw [← Pi.smul_def', extDeriv_function_smul hc.differentiableAt hω, hc.fderiv,
    alternatizeUncurryFin_innerSL_smulRight, wedgeCovector_smul, wittenExtDeriv_apply]
  simp only [smul_apply, smul_add, smul_smul, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul, one_smul]

/-! ### Witten's frame formula -/

section FrameFormula

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The part
$`-\partial_i \partial_j \omega + t\, \partial_j f\, \partial_i \omega - t\, \partial_i f\, \partial_j \omega + t^2\, \partial_i f\, \partial_j f\, \omega`
of the double frame sums of $`d_t \delta_t \omega` and $`\delta_t d_t \omega` that does not involve
the Hessian of {lean}`f`. -/
private def frameTerm (b : OrthonormalBasis ι ℝ V) (f : V → ℝ) (ω : V → F) (x : V) (t : ℝ)
    (i j : ι) : F :=
  -fderiv ℝ (fderiv ℝ ω) x (b i) (b j) + (t * fderiv ℝ f x (b j)) • fderiv ℝ ω x (b i) -
    (t * fderiv ℝ f x (b i)) • fderiv ℝ ω x (b j) +
      (t ^ 2 * fderiv ℝ f x (b i) * fderiv ℝ f x (b j)) • ω x

/-- The diagonal of {name}`frameTerm` sums to $`-\Delta\omega + t^2 |\nabla f|^2 \omega`. -/
private theorem sum_frameTerm_self (b : OrthonormalBasis ι ℝ V) (f : V → ℝ) (ω : V → F) (x : V)
    (t : ℝ) : ∑ i, frameTerm b f ω x t i i = -Δ ω x + (t ^ 2 * ‖gradient f x‖ ^ 2) • ω x := by
  rw [laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b, ← b.sum_sq_inner_left, Finset.mul_sum,
    Finset.sum_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [frameTerm, inner_gradient_left]
  module

end FrameFormula

end TauCeti

namespace Orientation

open TauCeti
open ContinuousAlternatingMap (curryLeftFlipL curryLeftFlipL_apply_apply)

variable {n : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) {l : ℕ}

/-- *The Witten codifferential* $`\delta_t \omega = \delta\omega + t\, \iota_{\nabla f} \omega` of
differential $`(k + 1)`-forms on an oriented inner product space of dimension $`k + 1 + l`, the
formal adjoint of the Witten differential {name}`TauCeti.wittenExtDeriv`. Here $`\delta` is the
codifferential {name}`Orientation.codifferential` and the interior product $`\iota_u \alpha` is
{name}`ContinuousAlternatingMap.curryLeft` applied to $`\alpha` and $`u`. -/
def wittenCodifferential (hkl : k + 1 + l = finrank ℝ V) (f : V → ℝ) (t : ℝ)
    (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : V) : V [⋀^Fin k]→L[ℝ] ℝ :=
  o.codifferential hkl ω x + t • (ω x).curryLeft (gradient f x)

theorem wittenCodifferential_apply (hkl : k + 1 + l = finrank ℝ V) (f : V → ℝ) (t : ℝ)
    (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : V) :
    o.wittenCodifferential hkl f t ω x =
      o.codifferential hkl ω x + t • (ω x).curryLeft (gradient f x) :=
  (rfl)

/-- At $`t = 0` the Witten codifferential is the codifferential. -/
@[simp]
theorem wittenCodifferential_zero (hkl : k + 1 + l = finrank ℝ V) (f : V → ℝ)
    (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    o.wittenCodifferential hkl f 0 ω = o.codifferential hkl ω := by
  funext x
  simp [wittenCodifferential_apply]

/-- *The Witten codifferential in an orthonormal frame*:
$`\delta_t \omega = \sum_i \iota_{e_i} (-\partial_i \omega + t\, \partial_i f\, \omega)`. -/
theorem wittenCodifferential_eq_sum (b : OrthonormalBasis ι ℝ V) (hkl : k + 1 + l = finrank ℝ V)
    (f : V → ℝ) (t : ℝ) (ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : V) :
    o.wittenCodifferential hkl f t ω x =
      ∑ i, (-fderiv ℝ ω x (b i) + (t * fderiv ℝ f x (b i)) • ω x).curryLeft (b i) := by
  rw [wittenCodifferential_apply, o.codifferential_eq_neg_sum_curryLeft b,
    ← b.sum_repr' (gradient f x), map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_gradient_left]
  simp only [← curryLeftFlipL_apply_apply, map_add, map_neg, map_smul, smul_smul]

/-- *The Witten codifferential is the conjugate $`\delta_t = e^{t f} \delta e^{-t f}` of the
codifferential*: for {lean}`f` and {lean}`ω` differentiable at {lean}`x`,
$`\delta_t \omega = e^{t f} \delta(e^{-t f} \omega)` at {lean}`x`. -/
theorem wittenCodifferential_apply_eq_exp_smul (hkl : k + 1 + l = finrank ℝ V) {f : V → ℝ}
    {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hω : DifferentiableAt ℝ ω x) (t : ℝ) :
    o.wittenCodifferential hkl f t ω x =
      Real.exp (t * f x) • o.codifferential hkl (fun y ↦ Real.exp (-(t * f y)) • ω y) x := by
  have hc : HasGradientAt (fun y ↦ Real.exp (-(t * f y)))
      ((Real.exp (-(t * f x)) * -t) • gradient f x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr <| (hf.hasFDerivAt.const_mul t).neg.exp.congr_fderiv <| by
      ext v
      simp only [smul_apply, neg_apply, Pi.neg_apply, toDual_apply_apply, real_inner_smul_left,
        inner_gradient_left, smul_eq_mul]
      ring
  rw [o.codifferential_function_smul hkl hc.differentiableAt hω, hc.gradient,
    wittenCodifferential_apply]
  simp only [map_smul, smul_sub, smul_smul, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul, one_smul]
  module

/-- *The Witten codifferential is the formal adjoint of the Witten differential*:
$`\int \langle d_t \varphi, \psi \rangle = \int \langle \varphi, \delta_t \psi \rangle` for a $`C^1`
function {lean}`f`, a $`C^1` form {lean}`φ` of degree {lean}`k` and a compactly supported $`C^1`
form {lean}`ψ` of degree $`k + 1`, with the Gram inner product of forms integrated against the
volume measure. -/
theorem integral_alternatingFormInner_wittenExtDeriv_eq_wittenCodifferential [MeasurableSpace V]
    [BorelSpace V] (hkl : k + 1 + l = finrank ℝ V) {f : V → ℝ} {φ : V → V [⋀^Fin k]→L[ℝ] ℝ}
    {ψ : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (t : ℝ) :
    ∫ x, alternatingFormInner V (k + 1) (wittenExtDeriv f t φ x) (ψ x) =
      ∫ x, alternatingFormInner V k (φ x) (o.wittenCodifferential hkl f t ψ x) := by
  have hE : ContDiff ℝ 1 fun y ↦ Real.exp (t * f y) := (contDiff_const.mul hf).exp
  have hE' : ContDiff ℝ 1 fun y ↦ Real.exp (-(t * f y)) := (contDiff_const.mul hf).neg.exp
  -- Move the weights `e^{± t f}` across the pairing and apply the adjointness of `d` and `δ`.
  have h := o.integral_alternatingFormInner_extDeriv_eq_codifferential hkl (hE.smul hφ)
    (hE'.smul hψ) (hc.smul_left (f := fun y ↦ Real.exp (-(t * f y))))
  -- Spell the weighted forms `c • φ` of `h` pointwise, as `fun y ↦ c y • φ y`.
  simp only [Pi.smul_def'] at h
  convert h using 2 <;> funext x
  · rw [wittenExtDeriv_apply_eq_exp_smul (hf.differentiable one_ne_zero x)
      (hφ.differentiable one_ne_zero x)]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  · rw [o.wittenCodifferential_apply_eq_exp_smul hkl (hf.differentiable one_ne_zero x)
      (hψ.differentiable one_ne_zero x)]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-! ### Witten's frame formula -/

section FrameFormula

variable {f : V → ℝ} {x : V}

/-- $`d_t \delta_t \omega` as a double frame sum:
$`\sum_i \sum_j \varepsilon_{e_i} \iota_{e_j} (Z_{ij} + t \operatorname{Hess} f(e_i, e_j) \omega)`,
with $`Z_{ij}` the Hessian-free part {name}`TauCeti.frameTerm`. -/
private theorem wittenExtDeriv_wittenCodifferential_eq_sum (b : OrthonormalBasis ι ℝ V)
    (hkl : k + 1 + l = finrank ℝ V) {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hω : ContDiffAt ℝ 2 ω x) (t : ℝ) :
    wittenExtDeriv f t (o.wittenCodifferential hkl f t ω) x =
      ∑ i, ∑ j, wedgeCovector (b i) k (curryLeftFlipL (n := k) (b j)
        (frameTerm b f ω x t i j + (t * fderiv ℝ (fderiv ℝ f) x (b i) (b j)) • ω x)) := by
  have hcod : o.wittenCodifferential hkl f t ω = fun y ↦ ∑ j, curryLeftFlipL (n := k) (b j)
      ((-1 : ℝ) • fderiv ℝ ω y (b j) + (t * fderiv ℝ f y (b j)) • ω y) := by
    funext y
    rw [o.wittenCodifferential_eq_sum b]
    -- `rw [neg_one_smul]` does not see the literal `(-1 : ℝ)` here; `neg_one_smul ℝ` unifies it.
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [curryLeftFlipL_apply_apply, (neg_one_smul ℝ (fderiv ℝ ω y (b j)) :)]
  rw [wittenExtDeriv_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcod, fderiv_sum_comp_smul_fderiv_add_mul_fderiv_smul_apply _ _ hf hω t (-1) (b i),
    ← hcod, o.wittenCodifferential_eq_sum b, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [frameTerm, ← curryLeftFlipL_apply_apply, map_add, map_sub, map_smul, map_neg]
  module

/-- $`\delta_t d_t \omega` as a double frame sum:
$`\sum_i \sum_j \iota_{e_j} \varepsilon_{e_i} (Z_{ij} - t \operatorname{Hess} f(e_i, e_j) \omega)`,
with $`Z_{ij}` the Hessian-free part {name}`TauCeti.frameTerm`. -/
private theorem wittenCodifferential_wittenExtDeriv_eq_sum (b : OrthonormalBasis ι ℝ V)
    (hkl : k + 1 + l = finrank ℝ V) {ω : V → V [⋀^Fin k]→L[ℝ] ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hω : ContDiffAt ℝ 2 ω x) (t : ℝ) :
    o.wittenCodifferential hkl f t (wittenExtDeriv f t ω) x =
      ∑ i, ∑ j, curryLeftFlipL (n := k) (b j) (wedgeCovector (b i) k
        (frameTerm b f ω x t i j - (t * fderiv ℝ (fderiv ℝ f) x (b i) (b j)) • ω x)) := by
  have hS (i j : ι) : fderiv ℝ (fderiv ℝ ω) x (b j) (b i) = fderiv ℝ (fderiv ℝ ω) x (b i) (b j) :=
    (hω.isSymmSndFDerivAt (by simp)) _ _
  have hH (i j : ι) : fderiv ℝ (fderiv ℝ f) x (b j) (b i) = fderiv ℝ (fderiv ℝ f) x (b i) (b j) :=
    (hf.isSymmSndFDerivAt (by simp)) _ _
  have hdiff : wittenExtDeriv f t ω = fun y ↦ ∑ i, wedgeCovector (b i) k
      ((1 : ℝ) • fderiv ℝ ω y (b i) + (t * fderiv ℝ f y (b i)) • ω y) := by
    funext y
    simp only [wittenExtDeriv_eq_sum b, one_smul]
  rw [o.wittenCodifferential_eq_sum b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← curryLeftFlipL_apply_apply, hdiff,
    fderiv_sum_comp_smul_fderiv_add_mul_fderiv_smul_apply (fun i ↦ wedgeCovector (b i) k) b hf
      hω t 1 (b j),
    ← hdiff, wittenExtDeriv_eq_sum b, Finset.smul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hS i j, hH i j]
  simp only [frameTerm, map_add, map_sub, map_smul, map_neg]
  module

/-- *Witten's frame formula* for the Witten Laplacian $`\Delta_t = \delta_t d_t + d_t \delta_t` on
forms of intermediate degree $`0 < k + 1 < n`: for {lean}`f` and a $`(k + 1)`-form {lean}`ω` that
are $`C^2` at {lean}`x`, and an orthonormal frame $`(e_i)`,

$`\Delta_t \omega = -\Delta\omega + t^2 |\nabla f|^2 \omega + t \sum_{i,j} \operatorname{Hess} f(e_i, e_j) (\varepsilon_{e_i} \iota_{e_j} - \iota_{e_j} \varepsilon_{e_i}) \omega`

at {lean}`x`, where $`\Delta` is the Laplacian of {lean}`ω` as a vector-valued function,
$`\varepsilon_u` is exterior multiplication {name}`TauCeti.wedgeCovector` applied to $`u` and
$`\iota_u \alpha` is {name}`ContinuousAlternatingMap.curryLeft` applied to $`\alpha` and $`u`.
-/
theorem wittenCodifferential_wittenExtDeriv_add_wittenExtDeriv_wittenCodifferential
    (b : OrthonormalBasis ι ℝ V) {l' : ℕ} (hkl : k + 1 + l = finrank ℝ V)
    (hkl' : k + 1 + 1 + l' = finrank ℝ V) {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hω : ContDiffAt ℝ 2 ω x) (t : ℝ) :
    o.wittenCodifferential hkl' f t (wittenExtDeriv f t ω) x +
        wittenExtDeriv f t (o.wittenCodifferential hkl f t ω) x =
      -Δ ω x + (t ^ 2 * ‖gradient f x‖ ^ 2) • ω x +
        t • ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) x (b i) (b j) •
          (wedgeCovector (b i) k ((ω x).curryLeft (b j)) -
            (wedgeCovector (b i) (k + 1) (ω x)).curryLeft (b j)) := by
  rw [o.wittenCodifferential_wittenExtDeriv_eq_sum b hkl' hf hω,
    o.wittenExtDeriv_wittenCodifferential_eq_sum b hkl hf hω, ← Finset.sum_add_distrib,
    ← sum_frameTerm_self b f ω x t, ← b.orthonormal.sum_sum_inner_smul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- The anticommutation relation turns the `Zᵢⱼ` parts into `⟪eⱼ, eᵢ⟫ Zᵢⱼ`.
  rw [← curryLeftFlipL_wedgeCovector_add (b j) (b i) k (frameTerm b f ω x t i j)]
  simp only [← curryLeftFlipL_apply_apply, map_add, map_sub, map_smul, smul_sub, smul_smul]
  abel

/-- *Witten's frame formula on functions*: for {lean}`f` and a $`0`-form {lean}`ω` that are $`C^2`
at {lean}`x`, $`\delta_t d_t \omega = -\Delta\omega + (t^2 |\nabla f|^2 - t \Delta f) \omega` at
{lean}`x`. -/
theorem wittenCodifferential_wittenExtDeriv_of_degree_zero (hkl : 0 + 1 + l = finrank ℝ V)
    {ω : V → V [⋀^Fin 0]→L[ℝ] ℝ} (hf : ContDiffAt ℝ 2 f x) (hω : ContDiffAt ℝ 2 ω x) (t : ℝ) :
    o.wittenCodifferential hkl f t (wittenExtDeriv f t ω) x =
      -Δ ω x + (t ^ 2 * ‖gradient f x‖ ^ 2 - t * Δ f x) • ω x := by
  set b := stdOrthonormalBasis ℝ V
  rw [o.wittenCodifferential_wittenExtDeriv_eq_sum b hkl hf hω,
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      curryLeftFlipL_wedgeCovector_zero (b j) (b i) _, b.orthonormal.sum_sum_inner_smul fun i j ↦
        frameTerm b f ω x t i j - (t * fderiv ℝ (fderiv ℝ f) x (b i) (b j)) • ω x,
    Finset.sum_sub_distrib, sum_frameTerm_self b f ω x t,
    laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b f, Finset.mul_sum, ← Finset.sum_smul]
  module

/-- *Witten's frame formula in the top degree*: for {lean}`f` and a form {lean}`ω` of degree
$`k + 1 = \dim V` that are $`C^2` at {lean}`x`,
$`d_t \delta_t \omega = -\Delta\omega + (t^2 |\nabla f|^2 + t \Delta f) \omega` at {lean}`x`. -/
theorem wittenExtDeriv_wittenCodifferential_of_eq_finrank (hkl : k + 1 + 0 = finrank ℝ V)
    {ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hf : ContDiffAt ℝ 2 f x) (hω : ContDiffAt ℝ 2 ω x)
    (t : ℝ) :
    wittenExtDeriv f t (o.wittenCodifferential hkl f t ω) x =
      -Δ ω x + (t ^ 2 * ‖gradient f x‖ ^ 2 + t * Δ f x) • ω x := by
  set b := stdOrthonormalBasis ℝ V
  rw [o.wittenExtDeriv_wittenCodifferential_eq_sum b hkl hf hω,
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      wedgeCovector_curryLeftFlipL_of_eq_finrank (b j) (b i) hkl _,
      b.orthonormal.sum_sum_inner_smul fun i j ↦
        frameTerm b f ω x t i j + (t * fderiv ℝ (fderiv ℝ f) x (b i) (b j)) • ω x,
    Finset.sum_add_distrib, sum_frameTerm_self b f ω x t,
    laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b f, Finset.mul_sum, ← Finset.sum_smul]
  module

end FrameFormula

end Orientation
