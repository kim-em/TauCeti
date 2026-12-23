/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.WittenLaplacian.Quadratic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.CoordinatePlane
import TauCeti.Analysis.SpecialFunctions.Gaussian.Pi
import TauCeti.Data.Fintype.Lattice
import TauCeti.LinearAlgebra.ExtendByZero
import scripts.DocRoles

set_option doc.verso true

/-!
# The Witten integration map on a coordinate plane

Helffer and Sjöstrand compare the low-lying spectral subcomplex of the Witten Laplacian with the
Morse cochain complex through the integration map $`I_t(\omega)(p) = \int_{D(p)} e^{tf} \omega`,
which integrates a form of degree $`\operatorname{ind}(p)` against the weight $`e^{tf}` over the
descending manifold $`D(p)` of the critical point $`p`. This file studies that map in the
coordinates of $`\mathbb{R}^{\iota}`, where the descending manifold of the local model is a
coordinate plane.

For a point $`p`, an index set $`s` and a form $`\varphi` on $`\mathbb{R}^{\iota}`, written in the
coordinates of the exterior basis as in {name}`TauCeti.euclideanWittenExtDeriv`, the integral
$`I_t(\varphi) = \int_{y \in \mathbb{R}^s} e^{t f(p + y)} \varphi(p + y)_s dy`
({forward}`TauCeti.euclideanWittenIntegral`) integrates the $`dx^s`-coefficient of $`e^{tf} \varphi`
over the affine coordinate plane $`p + \mathbb{R}^s`, with $`\mathbb{R}^s` included in
$`\mathbb{R}^{\iota}` by extension by zero ({name}`Function.ExtendByZero.linearMap`) and oriented by
$`dx^s`. For the model $`f = b + \sum_i a_i (y_i - p_i)^2 / 2` with every $`a_i \ne 0` and the
Euclidean metric, the negative gradient flow is $`y_i - p_i \mapsto e^{-a_i \tau} (y_i - p_i)`, so
the descending manifold of $`p` is the plane $`p + \mathbb{R}^{s_0}` spanned by the directions
{forward_lean}`s₀ = {i | aᵢ < 0}`, of dimension the Morse index.

* *The cochain identity.* Since $`e^{tf} d_t \varphi = d (e^{tf} \varphi)`
  ({name}`TauCeti.euclideanWittenExtDeriv_apply_eq_exp_smul`), the integrand of $`I_t(d_t \varphi)`
  is the $`dx^s`-coefficient of an exact form, a signed sum of derivatives $`\partial_i` in the
  directions $`i \in s` of the plane ({name}`TauCeti.exp_mul_euclideanWittenExtDeriv_apply`). For
  $`f` and $`\varphi` of class $`C^1` with $`\varphi` compactly supported each of them integrates to
  zero ({name}`TauCeti.integral_fderiv_add_extendByZero_apply_single_eq_zero`), so
  $`I_t(d_t \varphi) = 0` ({forward}`TauCeti.euclideanWittenIntegral_euclideanWittenExtDeriv`). This
  is the local case of the cochain identity $`I_t \circ d_t = \delta \circ I_t`: the plane has no
  boundary, as the Morse coboundary of a single critical point vanishes.
* *The cochain identity on a cube.* Over the cube $`p + [-1, 1]^s` instead of the plane, the
  integral {forward}`TauCeti.euclideanWittenCubeIntegral` of $`e^{tf} d_t \varphi` is, by Stokes'
  theorem on a coordinate box ({name}`TauCeti.integral_Icc_fderiv_add_extendByZero_apply_single`),
  the signed sum of the integrals of $`e^{tf} \varphi` over the faces
  $`p \pm e_i + [-1, 1]^{s \setminus \{i\}}`, $`i \in s`, with the incidences of the boundary
  orientation ({forward}`TauCeti.euclideanWittenCubeIntegral_euclideanWittenExtDeriv`). For the
  Euclidean quartic these faces are the closed descending cells, and this is the cochain identity
  with its boundary terms
  ({module -checked}`TauCeti.Analysis.Calculus.Morse.Quartic.WittenIntegration`).
* *The ground state.* For $`t \ge 0` the integration map sends the ground state
  $`\Psi = \pi^{-n/4} e^{-t \sum_i |a_i| (x_i - p_i)^2 / 2} dx^{s_0}` of the harmonic-oscillator
  model ({name}`TauCeti.diagonalQuadraticWittenEigenform_zero_apply`) to the Gaussian integral
  $`e^{tb} \pi^{-n/4} \prod_{i \in s_0} \sqrt{\pi / (t |a_i|)}`
  ({forward}`TauCeti.euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero`), positive for
  $`t > 0`. On the plane the weight $`e^{tf}` and the ground state together give
  $`e^{-t \sum_{i \in s_0} |a_i| y_i^2}`: the weight exactly doubles the decay of the ground state
  along the descending directions. When every $`|a_i|`, $`i \in s_0`, equals $`\kappa` the value is
  $`e^{tb} \pi^{-n/4} (\pi / (t \kappa))^{\lambda / 2}`, with $`\lambda` the Morse index
  ({forward}`TauCeti.euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero_of_abs_eq`):
  $`\kappa = 2` for the standard model $`f(p) - |x^-|^2 + |x^+|^2` and $`\kappa = 1` for the
  half-quadratic model $`f(p) - |x^-|^2 / 2 + |x^+|^2 / 2`.
* *Cut-off ground states.* The quasimodes of the Witten Laplacian are the ground states cut off near
  $`p`
  ({name (scope := "TauCeti.Analysis.Calculus.WittenLaplacian.Quasimode")}`TauCeti.exists_forall_integral_sum_euclideanWittenLaplacian_smul_mul_le`).
  If $`\theta` is measurable, equal to $`1` on the ball of radius $`\rho` around $`p`, with
  $`|1 - \theta| \le 1`, and $`f` is the model wherever $`\theta \ne 0`, then the integration map of
  $`\theta \Psi` differs from that of $`\Psi` by at most $`\sqrt{2}^{\lambda} e^{-t c \rho^2 / 2}`
  times the latter, for any $`c \le |a_i|`, $`i \in s_0`
  ({forward}`TauCeti.abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le`).
  So their ratio tends to $`1` as $`t \to \infty`
  ({forward}`TauCeti.tendsto_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_div`):
  the integration map over the descending plane of $`p` does not degenerate on the quasimode of
  $`p`.

For a minimum, $`s_0 = \emptyset`, the plane is the point $`p` and
$`I_t(\varphi) = e^{t f(p)} \varphi(p)_\emptyset`
({forward}`TauCeti.euclideanWittenIntegral_empty`).

## Main definitions

* {forward}`TauCeti.euclideanWittenIntegral`: the integration map
  $`\varphi \mapsto \int_{p + \mathbb{R}^s} e^{tf} \varphi`.
* {forward}`TauCeti.euclideanWittenCubeIntegral`: the integration map
  $`\varphi \mapsto \int_{p + [-1, 1]^s} e^{tf} \varphi`.

## Main results

* {forward}`TauCeti.euclideanWittenIntegral_euclideanWittenExtDeriv`: the cochain identity
  $`I_t(d_t \varphi) = 0` for compactly supported $`C^1` forms.
* {forward}`TauCeti.euclideanWittenCubeIntegral_euclideanWittenExtDeriv`: the cochain identity on a
  cube, with its boundary terms.
* {forward}`TauCeti.euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero`: the integral of
  the ground state of the harmonic-oscillator model over its descending plane.
* {forward}`TauCeti.abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le`,
  {forward}`TauCeti.tendsto_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_div`:
  the integral of a cut-off ground state is exponentially close to that of the ground state.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340 (the
  comparison of the low-lying spectral subcomplex with the Morse complex by integration over the
  descending manifolds).
-/

public section

noncomputable section

namespace TauCeti

open Filter Function MeasureTheory Metric Real Topology

variable {ι : Type*}

/-- *The Witten integration map* on the coordinate plane through {lean}`p` in the directions
{lean}`s`: $`I_t(\varphi) = \int_{y \in \mathbb{R}^s} e^{t f(p + y)} \varphi(p + y)_s dy`, the
integral of the $`dx^s`-coefficient of $`e^{tf} \varphi` over the affine plane $`p + \mathbb{R}^s`,
with $`\mathbb{R}^s` included in $`\mathbb{R}^{\iota}` by extension by zero and oriented by $`dx^s`.
When $`p + \mathbb{R}^s` is the descending manifold of a critical point {lean}`p`, this is the
integration map $`I_t(\varphi)(p) = \int_{D(p)} e^{tf} \varphi` of the Witten complex. -/
def euclideanWittenIntegral (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι)
    (φ : (ι → ℝ) → Finset ι → ℝ) : ℝ :=
  ∫ y : s → ℝ, Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
    φ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s

theorem euclideanWittenIntegral_def (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι)
    (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenIntegral f t p s φ =
      ∫ y : s → ℝ, Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
        φ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s :=
  (rfl)

@[simp]
theorem euclideanWittenIntegral_zero_right (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι) :
    euclideanWittenIntegral f t p s 0 = 0 := by
  simp [euclideanWittenIntegral_def]

theorem euclideanWittenIntegral_const_smul (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι)
    (c : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenIntegral f t p s (c • φ) = c * euclideanWittenIntegral f t p s φ := by
  simp only [euclideanWittenIntegral_def, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1 with y
  ring

/-- The integration map is additive on forms whose weighted $`dx^s`-coefficients are integrable
over the plane. -/
theorem euclideanWittenIntegral_add {f : (ι → ℝ) → ℝ} {t : ℝ} {p : ι → ℝ} {s : Finset ι}
    {φ ψ : (ι → ℝ) → Finset ι → ℝ}
    (hφ : Integrable fun y : s → ℝ ↦
      Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
        φ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s)
    (hψ : Integrable fun y : s → ℝ ↦
      Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
        ψ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s) :
    euclideanWittenIntegral f t p s (φ + ψ) =
      euclideanWittenIntegral f t p s φ + euclideanWittenIntegral f t p s ψ := by
  simp only [euclideanWittenIntegral_def, Pi.add_apply, mul_add]
  exact integral_add hφ hψ

/-- For a minimum, the plane $`p + \mathbb{R}^\emptyset` is the point {lean}`p`, and the integration
map is the evaluation $`I_t(\varphi) = e^{t f(p)} \varphi(p)_\emptyset`. -/
@[simp]
theorem euclideanWittenIntegral_empty (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ)
    (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenIntegral f t p ∅ φ = Real.exp (t * f p) * φ p ∅ := by
  have h : ∀ y, ExtendByZero.linearMap ℝ ℝ ((↑) : (∅ : Finset ι) → ι) y = 0 := fun y ↦ by
    ext i
    exact ExtendByZero.linearMap_apply_of_notMem_range ℝ y (by simp)
  rw [euclideanWittenIntegral_def, integral_unique, h, add_zero]
  simp [Measure.real, volume_pi]

/-- *The Witten integration map on a coordinate cube* through {lean}`p` in the directions {lean}`s`:
$`\int_{y \in [-1, 1]^s} e^{t f(p + y)} \varphi(p + y)_s dy`, the integral of the
$`dx^s`-coefficient of $`e^{tf} \varphi` over the cube $`p + [-1, 1]^s`, oriented by $`dx^s`. When
the cube is the closure of the descending manifold of a critical point {lean}`p`, as for the
Euclidean quartic, this is the integration map $`I_t(\varphi)(p) = \int_{D(p)} e^{tf} \varphi` of
the Witten complex. -/
def euclideanWittenCubeIntegral (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι)
    (φ : (ι → ℝ) → Finset ι → ℝ) : ℝ :=
  ∫ y in Set.Icc (-1 : s → ℝ) 1,
    Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
      φ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s

theorem euclideanWittenCubeIntegral_def (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι)
    (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenCubeIntegral f t p s φ =
      ∫ y in Set.Icc (-1 : s → ℝ) 1,
        Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
          φ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s :=
  (rfl)

@[simp]
theorem euclideanWittenCubeIntegral_zero_right (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ)
    (s : Finset ι) : euclideanWittenCubeIntegral f t p s 0 = 0 := by
  simp [euclideanWittenCubeIntegral_def]

theorem euclideanWittenCubeIntegral_const_smul (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ)
    (s : Finset ι) (c : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenCubeIntegral f t p s (c • φ) = c * euclideanWittenCubeIntegral f t p s φ := by
  simp only [euclideanWittenCubeIntegral_def, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1 with y
  ring

/-- The integration map on a cube is additive on forms whose weighted $`dx^s`-coefficients are
integrable over the cube. -/
theorem euclideanWittenCubeIntegral_add {f : (ι → ℝ) → ℝ} {t : ℝ} {p : ι → ℝ} {s : Finset ι}
    {φ ψ : (ι → ℝ) → Finset ι → ℝ}
    (hφ : IntegrableOn (fun y : s → ℝ ↦
      Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
        φ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s) (Set.Icc (-1) 1))
    (hψ : IntegrableOn (fun y : s → ℝ ↦
      Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
        ψ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s) (Set.Icc (-1) 1)) :
    euclideanWittenCubeIntegral f t p s (φ + ψ) =
      euclideanWittenCubeIntegral f t p s φ + euclideanWittenCubeIntegral f t p s ψ := by
  simp only [euclideanWittenCubeIntegral_def, Pi.add_apply, mul_add]
  exact integral_add hφ hψ

/-- On the vertex $`p + [-1, 1]^\emptyset = \{p\}` the integration map is the evaluation
$`e^{t f(p)} \varphi(p)_\emptyset`. -/
@[simp]
theorem euclideanWittenCubeIntegral_empty (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ)
    (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenCubeIntegral f t p ∅ φ = Real.exp (t * f p) * φ p ∅ := by
  have h : ∀ y, ExtendByZero.linearMap ℝ ℝ ((↑) : (∅ : Finset ι) → ι) y = 0 := fun y ↦ by
    ext i
    exact ExtendByZero.linearMap_apply_of_notMem_range ℝ y (by simp)
  have hI : Set.Icc (-1 : (∅ : Finset ι) → ℝ) 1 = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ ⟨fun j ↦ (Finset.notMem_empty _ j.property).elim,
      fun j ↦ (Finset.notMem_empty _ j.property).elim⟩
  rw [euclideanWittenCubeIntegral_def, hI, Measure.restrict_univ, integral_unique, h, add_zero]
  simp [Measure.real, volume_pi]

variable [Fintype ι] [LinearOrder ι]

/-- *The cochain identity of the Witten integration map.* For {lean}`f` and {lean}`φ` of class
$`C^1` with {lean}`φ` compactly supported,
$`I_t(d_t \varphi) = \int_{p + \mathbb{R}^s} e^{tf} d_t \varphi = 0`: the integrand is the
$`dx^s`-coefficient of the exact form $`d (e^{tf} \varphi)`, a signed sum of derivatives in the
directions of the plane. -/
theorem euclideanWittenIntegral_euclideanWittenExtDeriv {f : (ι → ℝ) → ℝ}
    {φ : (ι → ℝ) → Finset ι → ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (t : ℝ) (p : ι → ℝ) (s : Finset ι) :
    euclideanWittenIntegral f t p s (euclideanWittenExtDeriv f t φ) = 0 := by
  have hGu : ∀ u, ContDiff ℝ 1 fun x ↦ Real.exp (t * f x) * φ x u := fun u ↦
    ((contDiff_const.mul hf).exp).mul (contDiff_pi.1 hφ u)
  have hGcu : ∀ u, HasCompactSupport fun x ↦ Real.exp (t * f x) * φ x u := fun u ↦
    (hφc.comp_left (g := fun v : Finset ι → ℝ ↦ v u) rfl).mul_left
  simp_rw [euclideanWittenIntegral_def, exp_mul_euclideanWittenExtDeriv_apply
    ((hf.differentiable one_ne_zero) _) ((hφ.differentiable one_ne_zero) _)]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_const_mul, integral_fderiv_add_extendByZero_apply_single_eq_zero (hGu _)
      (hGcu _) Subtype.val_injective p ⟨i, hi⟩, mul_zero]
  · intro i hi
    exact (integrable_fderiv_add_extendByZero_apply_single (hGu _) (hGcu _)
      Subtype.val_injective p ⟨i, hi⟩).const_mul _

/-- *The cochain identity of the Witten integration map on a cube.* For {lean}`f` and {lean}`φ` of
class $`C^1`, the integral of $`e^{tf} d_t \varphi = d (e^{tf} \varphi)` over the cube
$`p + [-1, 1]^s` is the signed sum of the integrals of $`e^{tf} \varphi` over its codimension-one
faces $`p \pm e_i + [-1, 1]^{s \setminus \{i\}}`, $`i \in s`, each oriented by
$`dx^{s \setminus \{i\}}`. The sign $`\varepsilon(i, s) \cdot (\pm1)` is the incidence of the face
with the boundary orientation of the cube, outward normal first:
$`dx^s = \varepsilon(i, s) dx_i \wedge dx^{s \setminus \{i\}}` with $`\varepsilon(i, s)` the shuffle
sign {name}`ExteriorAlgebra.basisEraseSign` applied to $`i` and {lean}`s`, and the outward normal
of the face $`p \pm e_i + [-1, 1]^{s \setminus \{i\}}` is $`\pm e_i`. -/
theorem euclideanWittenCubeIntegral_euclideanWittenExtDeriv {f : (ι → ℝ) → ℝ}
    {φ : (ι → ℝ) → Finset ι → ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ) (t : ℝ)
    (p : ι → ℝ) (s : Finset ι) :
    euclideanWittenCubeIntegral f t p s (euclideanWittenExtDeriv f t φ) =
      ∑ i ∈ s, ((ExteriorAlgebra.basisEraseSign i s : ℤ) : ℝ) *
        (euclideanWittenCubeIntegral f t (p + Pi.single i 1) (s.erase i) φ -
          euclideanWittenCubeIntegral f t (p - Pi.single i 1) (s.erase i) φ) := by
  have hGu : ∀ u, ContDiff ℝ 1 fun x ↦ Real.exp (t * f x) * φ x u := fun u ↦
    ((contDiff_const.mul hf).exp).mul (contDiff_pi.1 hφ u)
  have hint : ∀ (u : Finset ι) (q : ι → ℝ) (g : (ι → ℝ) → ℝ), Continuous g →
      IntegrableOn (fun y : u → ℝ ↦ g (q + ExtendByZero.linearMap ℝ ℝ ((↑) : u → ι) y))
        (Set.Icc (-1) 1) := fun u q g hg ↦
    (hg.comp (continuous_const.add
      (LinearMap.continuous_of_finiteDimensional _))).continuousOn.integrableOn_compact
      isCompact_Icc
  simp_rw [euclideanWittenCubeIntegral_def, exp_mul_euclideanWittenExtDeriv_apply
    ((hf.differentiable one_ne_zero) _) ((hφ.differentiable one_ne_zero) _)]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_const_mul, integral_Icc_fderiv_add_extendByZero_apply_single (hGu _) p hi
      (a := -1) (b := 1) (by norm_num),
      ← integral_sub (hint _ _ _ (hGu _).continuous) (hint _ _ _ (hGu _).continuous)]
    -- The faces of the unit cube are unit cubes.
    simp only [Pi.one_apply, Pi.neg_apply, one_smul, neg_smul, ← sub_eq_add_neg]
    rw [Pi.neg_def, Pi.one_def]
  · intro i _
    exact (hint _ _ _ (((hGu _).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).const_mul _

section GroundState

variable {a p : ι → ℝ} {b t : ℝ}

/-- On the descending plane of the model $`b + \sum_i a_i (y_i - p_i)^2 / 2`, the weight times the
ground state is the Gaussian $`e^{tb} \pi^{-n/4} e^{-t \sum_{i \in s_0} |a_i| y_i^2}`. -/
private theorem exp_mul_diagonalQuadraticWittenEigenform_zero_add_extendByZero (ht : 0 ≤ t)
    (y : (Finset.univ.filter fun i ↦ a i < 0) → ℝ) :
    Real.exp (t * (b + diagonalQuadratic a
        (p + ExtendByZero.linearMap ℝ ℝ ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y - p))) *
      diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
        (p + ExtendByZero.linearMap ℝ ℝ ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y - p)
        (Finset.univ.filter fun i ↦ a i < 0) =
      Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        Real.exp (-∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2) := by
  simp only [diagonalQuadraticWittenEigenform_zero_apply a ht, add_sub_cancel_left, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, diagonalQuadratic_apply]
  rw [ExtendByZero.sum_linearMap_val_apply ℝ (F := fun i x ↦ a i * x ^ 2 / 2) (fun i ↦ by simp),
    ExtendByZero.sum_linearMap_val_apply ℝ (F := fun i x ↦ |a i| * x ^ 2) (fun i ↦ by simp)]
  set S := ∑ i : (Finset.univ.filter fun i ↦ a i < 0), |a i| * y i ^ 2 with hSdef
  -- Along the descending directions `aᵢ = -|aᵢ|`.
  have hS : ∑ i : (Finset.univ.filter fun i ↦ a i < 0), a i * y i ^ 2 / 2 = -S / 2 := by
    rw [hSdef, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_neg (Finset.mem_filter.1 i.property).2]
    ring
  have hT : ∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2 = t * S := by
    rw [hSdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  -- The exponents of the weight and of the ground state add up to that of the Gaussian.
  have hexp : t * (b + -S / 2) + -(t * S) / 2 = t * b + -(t * S) := by ring
  rw [hS, hT]
  calc _ = Real.exp (t * (b + -S / 2) + -(t * S) / 2) / √(√π) ^ Fintype.card ι := by
        rw [Real.exp_add]
        ring
    _ = _ := by
        rw [hexp, Real.exp_add]
        ring

omit [LinearOrder ι] in
/-- The integral over the descending plane $`\mathbb{R}^{s_0}`, {forward_lean}`s₀ = {i | aᵢ < 0}`,
of {lean}`C` times the Gaussian $`e^{-t \sum_{i \in s_0} |a_i| y_i^2}` is
$`C \prod_{i \in s_0} \sqrt{\pi / (t |a_i|)}`. -/
private theorem integral_const_mul_exp_neg_sum_abs_mul_sq (C : ℝ) :
    ∫ y : (Finset.univ.filter fun i ↦ a i < 0) → ℝ,
        C * Real.exp (-∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2) =
      C * ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|)) := by
  rw [integral_const_mul,
    integral_exp_neg_sum_mul_sq fun i : (Finset.univ.filter fun i ↦ a i < 0) ↦ t * |a i|,
    Finset.prod_coe_sort _ fun i ↦ √(π / (t * |a i|))]

/-- *The integral of the ground state over its descending plane.* For $`t \ge 0`, the integration
map of the model $`b + \sum_i a_i (y_i - p_i)^2 / 2` over the plane $`p + \mathbb{R}^{s_0}`,
{forward_lean}`s₀ = {i | aᵢ < 0}`, sends the translated ground state
$`\Psi_{0,s_0}(\cdot - p) = \pi^{-n/4} e^{-t \sum_i |a_i| (x_i - p_i)^2 / 2} dx^{s_0}` to
$`e^{tb} \pi^{-n/4} \prod_{i \in s_0} \sqrt{\pi / (t |a_i|)}`, with $`n` the dimension. -/
theorem euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero (a p : ι → ℝ) (b : ℝ)
    (ht : 0 ≤ t) :
    euclideanWittenIntegral (fun y ↦ b + diagonalQuadratic a (y - p)) t p
        (Finset.univ.filter fun i ↦ a i < 0)
        (fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) =
      Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|)) := by
  simp_rw [euclideanWittenIntegral_def,
    exp_mul_diagonalQuadraticWittenEigenform_zero_add_extendByZero ht]
  exact integral_const_mul_exp_neg_sum_abs_mul_sq _

/-- *The factor of two.* If the descending eigenvalues all have the same modulus, $`|a_i| = \kappa`
for $`i \in s_0 = \{i \mid a_i < 0\}`, the integral of the ground state over its descending plane is
$`e^{tb} \pi^{-n/4} (\pi / (t \kappa))^{\lambda / 2}`, with $`\lambda = |s_0|` the Morse index. The
standard model $`f(p) - |x^-|^2 + |x^+|^2` has Hessian eigenvalues $`\pm2`, so $`\kappa = 2`, while
the half-quadratic model $`f(p) - |x^-|^2 / 2 + |x^+|^2 / 2` has $`\kappa = 1`: the two conventions
differ by the factor $`2^{-\lambda/2}`. -/
theorem euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero_of_abs_eq (a p : ι → ℝ)
    (b : ℝ) {κ : ℝ} (hκ : ∀ i, a i < 0 → |a i| = κ) (ht : 0 ≤ t) :
    euclideanWittenIntegral (fun y ↦ b + diagonalQuadratic a (y - p)) t p
        (Finset.univ.filter fun i ↦ a i < 0)
        (fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) =
      Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        √(π / (t * κ)) ^ (Finset.univ.filter fun i ↦ a i < 0).card := by
  rw [euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero a p b ht, ← Finset.prod_const]
  exact congr_arg _ (Finset.prod_congr rfl fun i hi ↦ by rw [hκ i (Finset.mem_filter.1 hi).2])

omit [LinearOrder ι] in
/-- The value $`e^{tb} \pi^{-n/4} \prod_{i \in s_0} \sqrt{\pi / (t |a_i|)}` is positive for
$`t > 0`. -/
private theorem groundStateIntegral_pos (a : ι → ℝ) (b : ℝ) (ht : 0 < t) :
    0 < Real.exp (t * b) / √(√π) ^ Fintype.card ι *
      ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|)) := by
  refine mul_pos (div_pos (Real.exp_pos _) (by positivity)) (Finset.prod_pos fun i hi ↦ ?_)
  exact Real.sqrt_pos.2 (div_pos Real.pi_pos
    (mul_pos ht (abs_pos.2 (Finset.mem_filter.1 hi).2.ne)))

/-- The integral of the ground state over its descending plane is positive. -/
theorem euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero_pos (a p : ι → ℝ) (b : ℝ)
    (ht : 0 < t) :
    0 < euclideanWittenIntegral (fun y ↦ b + diagonalQuadratic a (y - p)) t p
        (Finset.univ.filter fun i ↦ a i < 0)
        (fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) := by
  rw [euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero a p b ht.le]
  exact groundStateIntegral_pos a b ht

omit [LinearOrder ι] in
/-- Away from the ball of radius {lean}`ρ` around {lean}`p`, the Gaussian of the ground state on the
descending plane is at most $`e^{-t c \rho^2 / 2}` times the Gaussian of half its rate. -/
private theorem exp_neg_sum_le_of_add_extendByZero_notMem_ball {ρ c : ℝ} (ht : 0 < t)
    (hρ : 0 < ρ) (hc : ∀ i, a i < 0 → c ≤ |a i|) {y : (Finset.univ.filter fun i ↦ a i < 0) → ℝ}
    (hy : p + ExtendByZero.linearMap ℝ ℝ ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y ∉
      ball p ρ) :
    Real.exp (-∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2) ≤
      Real.exp (-(t * c * ρ ^ 2) / 2) *
        Real.exp (-∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| / 2 * y i ^ 2) := by
  -- Extension by zero does not increase the sup norm, so `y` lies outside the ball in `ℝ^{s₀}`.
  have hy0 : y ∉ ball 0 ρ := fun h ↦ hy <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 h)
    calc ‖ExtendByZero.linearMap ℝ ℝ ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y‖
        = ‖extend ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y 0‖ :=
          congrArg (‖·‖) (funext fun j ↦ by rw [ExtendByZero.linearMap_apply])
      _ ≤ ‖y‖ := (Pi.norm_extend_le _ y 0).trans (max_le le_rfl (by simp))
  exact exp_neg_sum_mul_sq_le_of_notMem_ball
    (w := fun i : (Finset.univ.filter fun i ↦ a i < 0) ↦ t * |a i|) hρ.le (fun i ↦ by positivity)
    (fun i ↦ mul_le_mul_of_nonneg_left (hc i (Finset.mem_filter.1 i.property).2) ht.le) hy0

/-- Where $`\theta \ne 0` the function {lean}`f` is the model, so on the descending plane the
weighted cut-off ground state is {lean}`θ` times the weighted ground state of the model. -/
private theorem exp_mul_smul_diagonalQuadraticWittenEigenform_zero_add_extendByZero
    {f θ : (ι → ℝ) → ℝ} (ht : 0 ≤ t) (hf : ∀ x, θ x ≠ 0 → f x = b + diagonalQuadratic a (x - p))
    (y : (Finset.univ.filter fun i ↦ a i < 0) → ℝ) :
    Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ
        ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y)) *
      (θ • fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
        (x - p)) (p + ExtendByZero.linearMap ℝ ℝ
          ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y) (Finset.univ.filter fun i ↦ a i < 0) =
      θ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y) *
        (Real.exp (t * b) / √(√π) ^ Fintype.card ι *
          Real.exp (-∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2)) := by
  rw [Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
  by_cases h0 : θ (p + ExtendByZero.linearMap ℝ ℝ
      ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y) = 0
  · rw [h0, zero_mul, mul_zero, zero_mul]
  · rw [hf _ h0, mul_left_comm, exp_mul_diagonalQuadraticWittenEigenform_zero_add_extendByZero ht]

/-- *The integral of a cut-off ground state over its descending plane.* Let {lean}`θ` be measurable,
equal to $`1` on the ball of radius $`\rho > 0` around {lean}`p`, with $`|1 - \theta| \le 1`, and
let {lean}`f` agree with the model $`b + \sum_i a_i (y_i - p_i)^2 / 2` wherever $`\theta \ne 0`. For
$`t > 0` and any $`c \le |a_i|` for every $`i \in s_0 = \{i \mid a_i < 0\}`, the integration map
over $`p + \mathbb{R}^{s_0}` of the cut-off ground state $`\theta \Psi_{0,s_0}(\cdot - p)` differs
from the integral $`G = e^{tb} \pi^{-n/4} \prod_{i \in s_0} \sqrt{\pi / (t |a_i|)}` of the ground
state by at most $`\sqrt{2}^{|s_0|} e^{-t c \rho^2 / 2} G`. -/
theorem abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le
    {f θ : (ι → ℝ) → ℝ} {ρ c : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hθ : Measurable θ)
    (hθ1 : ∀ x ∈ ball p ρ, θ x = 1) (hθb : ∀ x, |1 - θ x| ≤ 1)
    (hf : ∀ x, θ x ≠ 0 → f x = b + diagonalQuadratic a (x - p))
    (hc : ∀ i, a i < 0 → c ≤ |a i|) :
    |euclideanWittenIntegral f t p (Finset.univ.filter fun i ↦ a i < 0)
        (θ • fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) -
      Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|))| ≤
    √2 ^ (Finset.univ.filter fun i ↦ a i < 0).card * Real.exp (-(t * c * ρ ^ 2) / 2) *
      (Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|))) := by
  set s₀ := Finset.univ.filter fun i ↦ a i < 0
  set C := Real.exp (t * b) / √(√π) ^ Fintype.card ι
  set E := ExtendByZero.linearMap ℝ ℝ ((↑) : s₀ → ι)
  have hC : 0 ≤ C := by positivity
  have hpos : ∀ i ∈ s₀, 0 < t * |a i| := fun i hi ↦
    mul_pos ht (abs_pos.2 (Finset.mem_filter.1 hi).2.ne)
  have hg := (integrable_exp_neg_sum_mul_sq fun i : s₀ ↦ hpos i i.property).const_mul C
  have hm : Measurable fun y : s₀ → ℝ ↦ θ (p + E y) :=
    hθ.comp (E.continuous_of_finiteDimensional.measurable.const_add p)
  have hθI := hg.bdd_mul (c := 2) hm.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
    have := abs_le.1 (hθb (p + E y))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith)
  -- Both sides are integrals over the plane: of `θ C g` and `C g`, and of `e^{-t c ρ² / 2} C g₂`
  -- with `g₂` the Gaussian of half the rate.
  have hG : C * ∏ i ∈ s₀, √(π / (t * |a i|)) =
      ∫ y : s₀ → ℝ, C * Real.exp (-∑ i : s₀, t * |a i| * y i ^ 2) :=
    (integral_const_mul_exp_neg_sum_abs_mul_sq C).symm
  have hG₂ : √2 ^ s₀.card * Real.exp (-(t * c * ρ ^ 2) / 2) * (C * ∏ i ∈ s₀, √(π / (t * |a i|))) =
      ∫ y : s₀ → ℝ, Real.exp (-(t * c * ρ ^ 2) / 2) *
        (C * Real.exp (-∑ i : s₀, t * |a i| / 2 * y i ^ 2)) := by
    rw [integral_const_mul, integral_const_mul,
      integral_exp_neg_sum_div_two_mul_sq (fun i : s₀ ↦ t * |a i|), Fintype.card_coe,
      Finset.prod_coe_sort s₀ fun i ↦ √(π / (t * |a i|))]
    ring
  rw [euclideanWittenIntegral_def, integral_congr_ae (Eventually.of_forall
      (exp_mul_smul_diagonalQuadraticWittenEigenform_zero_add_extendByZero ht.le hf)), hG₂, hG,
    ← integral_sub hθI hg, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((integrable_exp_neg_sum_mul_sq fun i : s₀ ↦
    half_pos (hpos i i.property)).const_mul C).const_mul _) (Eventually.of_forall fun y ↦ ?_)
  rw [← sub_one_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by positivity : 0 ≤ C * Real.exp (-∑ i : s₀, t * |a i| * y i ^ 2))]
  by_cases hy : p + E y ∈ ball p ρ
  · rw [hθ1 _ hy, sub_self, abs_zero, zero_mul]
    positivity
  calc |1 - θ (p + E y)| * (C * Real.exp (-∑ i : s₀, t * |a i| * y i ^ 2))
      ≤ 1 * (C * Real.exp (-∑ i : s₀, t * |a i| * y i ^ 2)) :=
        mul_le_mul_of_nonneg_right (hθb _) (by positivity)
    _ ≤ _ := by
        rw [one_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (exp_neg_sum_le_of_add_extendByZero_notMem_ball ht hρ hc hy) hC

/-- *The integration map does not degenerate on the quasimodes.* Under the hypotheses of
{name}`TauCeti.abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le`, the
ratio of the integration map of the cut-off ground state $`\theta \Psi_{0,s_0}(\cdot - p)` to the
integral $`e^{tb} \pi^{-n/4} \prod_{i \in s_0} \sqrt{\pi / (t |a_i|)}` of the ground state tends to
$`1` as $`t \to \infty`. -/
theorem tendsto_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_div
    {f θ : (ι → ℝ) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hθ : Measurable θ)
    (hθ1 : ∀ x ∈ ball p ρ, θ x = 1) (hθb : ∀ x, |1 - θ x| ≤ 1)
    (hf : ∀ x, θ x ≠ 0 → f x = b + diagonalQuadratic a (x - p)) :
    Tendsto (fun t ↦ euclideanWittenIntegral f t p (Finset.univ.filter fun i ↦ a i < 0)
        (θ • fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) /
      (Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|)))) atTop (𝓝 1) := by
  -- A positive lower bound `c` for the `|aᵢ|` along the descending directions.
  obtain ⟨c, hc, hca⟩ := Finite.exists_pos_forall_le_of_pos fun i ↦ |a i|
  have hlim : Tendsto (fun t : ℝ ↦ √2 ^ (Finset.univ.filter fun i ↦ a i < 0).card *
      Real.exp (-(t * c * ρ ^ 2) / 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ -(t * c * ρ ^ 2) / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (r := c * ρ ^ 2 / 2)
        (by positivity))).congr fun t ↦ by simp only [comp_apply, id]; ring
    simpa only [mul_zero, comp_def] using
      tendsto_const_nhds (x := √2 ^ (Finset.univ.filter fun i ↦ a i < 0).card).mul
        (Real.tendsto_exp_atBot.comp h)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun t ht ↦ ?_) hlim
  have hG := groundStateIntegral_pos a b ht
  rw [Real.norm_eq_abs, ← div_self hG.ne', ← sub_div, abs_div, abs_of_pos hG,
    div_le_iff₀ hG]
  exact abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le ht hρ hθ
    hθ1 hθb hf fun i hi ↦ hca i (abs_pos.2 hi.ne)

end GroundState

end TauCeti
