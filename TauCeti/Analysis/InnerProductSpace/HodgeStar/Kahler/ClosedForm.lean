/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Topology.Algebra.Module.Alternating.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian of a closed $`J`-invariant two-form

Let $`V` be a finite-dimensional real inner product space with an orthogonal almost complex
structure $`J`, and let $`G` be a field of real two-forms on $`V` that is closed, $`dG = 0`, and
$`J`-invariant, $`G(J p, J q) = G(p, q)`: a closed real $`(1,1)`-form, such as the curvature of a
connection whose self-dual part is a multiple of the Kähler form. Its trace is the function
$`\operatorname{tr} G = \sum_i G(f_i, J f_i)`, for any orthonormal basis $`f`.

On a Kähler manifold the Kähler identities express the Hodge Laplacian of such a form through its
trace, $`\Delta G = d d^c (\operatorname{tr} G)` up to sign and normalization conventions. On flat
$`V` with constant $`J` this reads, on the pair $`(v, J v)`,

$`\Delta (G(v, J v)) = (D^2 tr G(v, v) + D^2 tr G(J v, J v)) / 2`

for every vector $`v`, with $`\Delta` the Euclidean Laplacian and $`D^2` the second derivative
({forward}`TauCeti.AlmostComplexStructure.laplacian_apply_eq_of_extDeriv_eq_zero`). The value
$`G(v, J v)` is the Hermitian part of $`G` on $`v`, so this computes the Laplacian of the Hermitian
part of a closed $`(1,1)`-form from the second derivatives of a single function, its trace. For the
curvature of solutions of the flat large-parameter limit equations of Seiberg–Witten theory, the
curvature equation expresses this trace through the modulus of the spinor, so the identity computes
the Laplacian of the Hermitian part of the curvature from that modulus. On a symplectic
four-manifold, the spinor component off the canonical line, a non-constant $`J`, background
curvature and forcing add further terms, which are not treated here.

The proof is linear algebra on the second derivative $`T = D^2G(x)`. Closedness gives
$`T(u, a)(p, q) - T(u, p)(a, q) + T(u, q)(a, p) = 0`, $`J`-invariance passes to $`T`, and the
symmetry of second derivatives gives $`T(u, a) = T(a, u)`. Moving $`J` across the sum over an
orthonormal basis, $`\sum_i \beta(J f_i, f_i) = -\sum_i \beta(f_i, J f_i)` for every bilinear form
$`\beta` ({name}`TauCeti.AlmostComplexStructure.sum_apply_apply_left_eq_neg`), these turn the
divergence of each first derivative into a derivative of the trace. The closedness relation for $`T`
is {name}`TauCeti.fderiv_fderiv_apply_sub_add_eq_zero`.

## Main results

* {forward}`TauCeti.AlmostComplexStructure.laplacian_apply_eq_of_extDeriv_eq_zero`: the Laplacian of
  $`G(v, J v)` for a closed $`J`-invariant two-form $`G`, $`C^2` at the point.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0, §7 (the
  Kähler identities).
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3.
-/

public section

open InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (J : AlmostComplexStructure V)

/-- The divergence of the derivative {lean}`S` of a closed {lean}`J`-invariant two-form is a
derivative of its trace: if {lean}`∀ a p q, S a ![p, q] - S p ![a, q] + S q ![a, p] = 0` and
{lean}`∀ a p q, S a ![J p, J q] = S a ![p, q]`, then
$`\sum_i S(w)(f_i, J f_i) = 2 \sum_i S(f_i)(f_i, J w)`. -/
private theorem sum_apply_eq_two_mul_sum (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (S : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ)
    (hS : ∀ a p q, S a ![p, q] - S p ![a, q] + S q ![a, p] = 0)
    (hSJ : ∀ a p q, S a ![J p, J q] = S a ![p, q]) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (w : V) :
    ∑ i, S w ![f i, J (f i)] = 2 * ∑ i, S (f i) ![f i, J w] := by
  let β : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ (fun p q ↦ S p ![w, q])
    (fun p p' q ↦ by simp) (fun c p q ↦ by simp)
    (fun p q q' ↦ (S p).apply_vecCons_add_right w q q')
    (fun c p q ↦ (S p).apply_vecCons_smul_right c w q)
  have hswap := J.sum_apply_apply_left_eq_neg hJ β f
  simp only [β, LinearMap.mk₂_apply] at hswap
  have hcl (i : ι) : S w ![f i, J (f i)] = S (f i) ![w, J (f i)] - S (J (f i)) ![w, f i] := by
    linear_combination hS w (f i) (J (f i))
  have hrot (i : ι) : S (f i) ![w, J (f i)] = S (f i) ![f i, J w] := by
    rw [← hSJ (f i) w (J (f i)), J.apply_apply, (S (f i)).apply_vecCons_neg_right,
      (S (f i)).apply_vecCons_swap, neg_neg]
  simp only [hcl, Finset.sum_sub_distrib, hswap, ← hrot]
  ring

variable {J}

/-- If a two-form field {lean}`G`, $`C^2` at {lean}`x`, is {lean}`J`-invariant near {lean}`x`, then
so is each second derivative of {lean}`G` at {lean}`x`. -/
private theorem fderiv_fderiv_apply_apply_apply_eq {G : V → V [⋀^Fin 2]→L[ℝ] ℝ} {x : V}
    (hG : ContDiffAt ℝ 2 G x) (hGJ : ∀ᶠ y in 𝓝 x, ∀ p q, G y ![J p, J q] = G y ![p, q])
    (u a p q : V) :
    fderiv ℝ (fderiv ℝ G) x u a ![J p, J q] = fderiv ℝ (fderiv ℝ G) x u a ![p, q] := by
  have h₁ := (ContinuousAlternatingMap.apply ℝ V ℝ ![J p, J q]).fderiv_fderiv_comp_apply hG u a
  have h₂ := (ContinuousAlternatingMap.apply ℝ V ℝ ![p, q]).fderiv_fderiv_comp_apply hG u a
  have hev : (fun y ↦ G y ![J p, J q]) =ᶠ[𝓝 x] fun y ↦ G y ![p, q] := hGJ.mono fun y hy ↦ hy p q
  simp only [ContinuousAlternatingMap.apply_apply] at h₁ h₂
  rw [← h₁, ← h₂, hev.fderiv.fderiv_eq]

variable [FiniteDimensional ℝ V]

/-- *The Laplacian of the Hermitian part of a closed $`(1,1)`-form.* Let {lean}`J` be an almost
complex structure preserving the inner product, and let {lean}`G` be a field of two-forms, $`C^2` at
{lean}`x`, closed and {lean}`J`-invariant near {lean}`x`. Then, for every vector {lean}`v` and every
orthonormal basis {lean}`f`, with the trace $`\operatorname{tr} G = \sum_i G(f_i, J f_i)`,

$`\Delta (G(v, J v)) = (D^2 tr G(v, v) + D^2 tr G(J v, J v)) / 2`

at {lean}`x`. This is the flat form of the Kähler identity for closed $`(1,1)`-forms. -/
theorem laplacian_apply_eq_of_extDeriv_eq_zero (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    {G : V → V [⋀^Fin 2]→L[ℝ] ℝ} {x : V} (hG : ContDiffAt ℝ 2 G x)
    (hdG : ∀ᶠ y in 𝓝 x, extDeriv G y = 0)
    (hGJ : ∀ᶠ y in 𝓝 x, ∀ p q, G y ![J p, J q] = G y ![p, q])
    {ι : Type*} [Fintype ι] (f : OrthonormalBasis ι ℝ V) (v : V) :
    Δ (fun y ↦ G y ![v, J v]) x =
      (fderiv ℝ (fderiv ℝ fun y ↦ ∑ i, G y ![f i, J (f i)]) x v v +
        fderiv ℝ (fderiv ℝ fun y ↦ ∑ i, G y ![f i, J (f i)]) x (J v) (J v)) / 2 := by
  set T := fderiv ℝ (fderiv ℝ G) x
  have hTc := fderiv_fderiv_apply_sub_add_eq_zero
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) hdG
  have hTJ := fderiv_fderiv_apply_apply_apply_eq hG hGJ
  have hsymm (u a : V) : T u a = T a u := hG.isSymmSndFDerivAt (by simp) u a
  -- The second derivatives of `G(v, J v)` and of the trace.
  have hLap : Δ (fun y ↦ G y ![v, J v]) x = ∑ k, T (f k) (f k) ![v, J v] := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ f]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    exact (ContinuousAlternatingMap.apply ℝ V ℝ ![v, J v]).fderiv_fderiv_comp_apply hG _ _
  have htr (u : V) : fderiv ℝ (fderiv ℝ fun y ↦ ∑ i, G y ![f i, J (f i)]) x u u =
      ∑ i, T u u ![f i, J (f i)] := by
    have h := (∑ i, ContinuousAlternatingMap.apply ℝ V ℝ ![f i, J (f i)]).fderiv_fderiv_comp_apply
      hG u u
    simpa only [_root_.sum_apply, ContinuousAlternatingMap.apply_apply] using h
  -- The divergence of each `T u` is a derivative of the trace.
  have hdiv (u w : V) := sum_apply_eq_two_mul_sum J hJ (T u) (hTc u) (hTJ u) f w
  have hk (k : ι) : T (f k) (f k) ![v, J v] =
      T v (f k) ![f k, J v] - T (J v) (f k) ![f k, v] := by
    rw [hsymm v (f k), hsymm (J v) (f k)]
    linear_combination hTc (f k) (f k) v (J v)
  have h₁ := hdiv v v
  have e₁ : J (J (J v)) = -J v := J.apply_apply (J v)
  have e₂ : J (J (J (J v))) = v := by rw [J.apply_apply (J (J v)), J.apply_apply v, neg_neg]
  have h₂ := hdiv (J v) (J (J (J v)))
  rw [e₂, e₁] at h₂
  simp only [map_neg, _root_.neg_apply, Finset.sum_neg_distrib] at h₂
  rw [hLap, htr, htr, Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_sub_distrib]
  linear_combination (-1 / 2 : ℝ) * h₁ + (1 / 2 : ℝ) * h₂

end TauCeti.AlmostComplexStructure
