/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Quaternion.Basic
public import TauCeti.Analysis.Quaternion.Kernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Quaternion.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Fueter regular functions are harmonic

Write $`e = (1, i, j, k)` for the standard orthonormal basis
{name}`Quaternion.orthonormalBasisOneIJK` of $`\mathbb{H}`. The conjugate of the left Fueter
operator $`\partial_t + i \partial_x + j \partial_y + k \partial_z` is
$`\partial_t - i \partial_x - j \partial_y - k \partial_z`, and their composite is the Laplacian:

$`(\partial_t - i \partial_x - j \partial_y - k \partial_z)(\partial_t + i \partial_x + j \partial_y + k \partial_z) = \partial_t^2 + \partial_x^2 + \partial_y^2 + \partial_z^2`.

The square terms give $`-i \cdot i = 1` and so on, and the mixed terms cancel in pairs, such as
$`-i \cdot j \, \partial_x \partial_y - j \cdot i \, \partial_y \partial_x = 0`, once the mixed
partial derivatives commute. The same holds on the right, with the units multiplying from the right.
At the level of second derivatives this is an identity for every symmetric real bilinear map $`B` of
type {lean}`Quaternion ℝ →L[ℝ] Quaternion ℝ →L[ℝ] Quaternion ℝ`:

$`\sum_n \operatorname{star}(e_n) \cdot \operatorname{fueterLeft}(B(e_n)) = \sum_n B(e_n)(e_n)`,

and its right counterpart with
$`\operatorname{fueterRight}(B(e(n))) \cdot \operatorname{star}(e(n))`.

Because every function that is left or right Fueter regular on a neighbourhood of $`q` is real
analytic and hence smooth at $`q`
({name (full := TauCeti.LeftFueterOn.contDiffAt)}`LeftFueterOn.contDiffAt`,
{name (full := TauCeti.RightFueterOn.contDiffAt)}`RightFueterOn.contDiffAt`), its derivative is
differentiable at $`q` with symmetric second derivative without any auxiliary $`C^2` assumption.
Applying the identity above to
$`\operatorname{fderiv}(\mathbb{R}, \operatorname{fderiv}(\mathbb{R}, f), q)` shows that the left
side vanishes, because the Fueter operator applied to the first derivative vanishes near $`q`, while
the right side is the Euclidean Laplacian $`\Delta f q` computed in the orthonormal basis $`e`. The
converse does not hold: $`q \mapsto \operatorname{re}(q)^2 - \operatorname{imI}(q)^2` has vanishing
Laplacian everywhere on $`\mathbb{H}`, whereas its left and right Fueter operators both equal
{lean}`fun q : Quaternion ℝ => (⟨2 * q.re, -2 * q.imI, 0, 0⟩ : Quaternion ℝ)`, so it satisfies
neither Fueter equation outside {lean}`{q : Quaternion ℝ | q.re = 0 ∧ q.imI = 0}` and is Fueter
regular on no nonempty open set.

## Main declarations

* {forward}`TauCeti.sum_star_orthonormalBasisOneIJK_mul_fueterLeft`,
  {forward}`TauCeti.sum_fueterRight_mul_star_orthonormalBasisOneIJK`: the conjugate operators
  compose with the Fueter operators to the trace of a symmetric bilinear map.
* {forward}`TauCeti.LeftFueterOn.laplacian_eq_zero`,
  {forward}`TauCeti.RightFueterOn.laplacian_eq_zero`: a function that is left or right Fueter
  regular on a neighbourhood of $`q` has vanishing Laplacian at $`q`.
* {forward}`TauCeti.LeftFueterOn.laplacian_eq_zero_of_isOpen`,
  {forward}`TauCeti.RightFueterOn.laplacian_eq_zero_of_isOpen`: a function that is left or right
  Fueter regular on an open set has vanishing Laplacian at every point of that set.
* {forward}`TauCeti.LeftFueterOn.harmonicAt`, {forward}`TauCeti.LeftFueterOn.harmonicOnNhd` (and
  right counterparts): Fueter regular functions are harmonic in the sense of
  {name}`InnerProductSpace.HarmonicAt`.
* {forward}`TauCeti.laplacian_cauchyFueterKernel`: the Cauchy–Fueter kernel is harmonic away from
  its pole.

## References

* Igor Frenkel and Matvei Libine, _Quaternionic analysis, representation theory and physics_,
  Adv. Math. 218 (2008), arXiv:0711.2699v5, §2.2, equation (17) and the remark after Theorem 9.
* A. Sudbery, _Quaternionic analysis_, Math. Proc. Cambridge Philos. Soc. 85 (1979), 199–225.
-/

public section

open Quaternion Filter Topology
open scoped Laplacian

namespace TauCeti

variable {f : ℍ → ℍ} {s : Set ℍ} {q : ℍ}

/-- For a symmetric real bilinear map {lean}`B`, such as a second derivative, the conjugate operator
$`\partial_t - i \partial_x - j \partial_y - k \partial_z` applied to
{lean}`fun v => fueterLeft (B v)` is the trace of {lean}`B`:
$`\sum_n \operatorname{star}(e_n) \cdot \operatorname{fueterLeft}(B(e_n)) = \sum_n B(e_n)(e_n)` for
the basis $`e = (1, i, j, k)`. -/
theorem sum_star_orthonormalBasisOneIJK_mul_fueterLeft {B : ℍ →L[ℝ] ℍ →L[ℝ] ℍ}
    (hB : ∀ v w, B v w = B w v) :
    ∑ n : Fin 4, star (orthonormalBasisOneIJK n) *
        fueterLeft (B (orthonormalBasisOneIJK n)) =
      ∑ n : Fin 4, B (orthonormalBasisOneIJK n)
        (orthonormalBasisOneIJK n) := by
  simp only [Fin.sum_univ_four, coe_orthonormalBasisOneIJK, Matrix.cons_val, fueterLeft_apply]
  rw [hB ⟨0, 1, 0, 0⟩ 1, hB ⟨0, 0, 1, 0⟩ 1, hB ⟨0, 0, 0, 1⟩ 1, hB ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩,
    hB ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩, hB ⟨0, 0, 0, 1⟩ ⟨0, 0, 1, 0⟩]
  ext <;> simp <;> ring

/-- For a symmetric real bilinear map {lean}`B`, such as a second derivative, the conjugate operator
$`\partial_t - \partial_x i - \partial_y j - \partial_z k` applied to
{lean}`fun v => fueterRight (B v)` is the trace of {lean}`B`:
$`\sum_n \operatorname{fueterRight}(B(e_n)) \cdot \operatorname{star}(e_n) = \sum_n B(e_n)(e_n)` for
the basis $`e = (1, i, j, k)`. -/
theorem sum_fueterRight_mul_star_orthonormalBasisOneIJK {B : ℍ →L[ℝ] ℍ →L[ℝ] ℍ}
    (hB : ∀ v w, B v w = B w v) :
    ∑ n : Fin 4, fueterRight (B (orthonormalBasisOneIJK n)) *
        star (orthonormalBasisOneIJK n) =
      ∑ n : Fin 4, B (orthonormalBasisOneIJK n)
        (orthonormalBasisOneIJK n) := by
  simp only [Fin.sum_univ_four, coe_orthonormalBasisOneIJK, Matrix.cons_val, fueterRight_apply]
  rw [hB ⟨0, 1, 0, 0⟩ 1, hB ⟨0, 0, 1, 0⟩ 1, hB ⟨0, 0, 0, 1⟩ 1, hB ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩,
    hB ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩, hB ⟨0, 0, 0, 1⟩ ⟨0, 0, 1, 0⟩]
  ext <;> simp <;> ring

/-- A function that is left Fueter regular on a neighbourhood of {lean}`q` has vanishing Laplacian
at {lean}`q`. -/
theorem LeftFueterOn.laplacian_eq_zero (hf : LeftFueterOn f s) (hs : s ∈ 𝓝 q) : Δ f q = 0 := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (((hf.contDiffAt hs (n := 2)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hev : ∀ᶠ x in 𝓝 q, LeftFueterAt f x := eventually_of_mem hs (leftFueterOn_iff.1 hf)
  have hB := second_derivative_symmetric_of_eventually
    (hev.mono fun _ hx ↦ hx.differentiableAt.hasFDerivAt) h.hasFDerivAt
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f orthonormalBasisOneIJK]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← sum_star_orthonormalBasisOneIJK_mul_fueterLeft hB]
  have hL (w : ℍ) : fueterLeft (fderiv ℝ (fderiv ℝ f) q w) = 0 := by
    simpa using clm_apply_fderiv_eq_zero (𝕜 := ℝ) (L := LinearMap.toContinuousLinearMap fueterLeft)
      (g := fderiv ℝ f) (hev.mono fun _ hx ↦ by simpa using hx.fueterLeft_fderiv) w
  simp [hL]

/-- A function that is right Fueter regular on a neighbourhood of {lean}`q` has vanishing Laplacian
at {lean}`q`. -/
theorem RightFueterOn.laplacian_eq_zero (hf : RightFueterOn f s) (hs : s ∈ 𝓝 q) : Δ f q = 0 := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (((hf.contDiffAt hs (n := 2)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hev : ∀ᶠ x in 𝓝 q, RightFueterAt f x := eventually_of_mem hs (rightFueterOn_iff.1 hf)
  have hB := second_derivative_symmetric_of_eventually
    (hev.mono fun _ hx ↦ hx.differentiableAt.hasFDerivAt) h.hasFDerivAt
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f orthonormalBasisOneIJK]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← sum_fueterRight_mul_star_orthonormalBasisOneIJK hB]
  have hL (w : ℍ) : fueterRight (fderiv ℝ (fderiv ℝ f) q w) = 0 := by
    simpa using clm_apply_fderiv_eq_zero (𝕜 := ℝ) (L := LinearMap.toContinuousLinearMap fueterRight)
      (g := fderiv ℝ f) (hev.mono fun _ hx ↦ by simpa using hx.fueterRight_fderiv) w
  simp [hL]

/-- A left Fueter regular function on an open set has vanishing Laplacian at every point of that
set. -/
theorem LeftFueterOn.laplacian_eq_zero_of_isOpen (hf : LeftFueterOn f s) (hs : IsOpen s)
    (hq : q ∈ s) : Δ f q = 0 :=
  hf.laplacian_eq_zero (hs.mem_nhds hq)

/-- A right Fueter regular function on an open set has vanishing Laplacian at every point of that
set. -/
theorem RightFueterOn.laplacian_eq_zero_of_isOpen (hf : RightFueterOn f s) (hs : IsOpen s)
    (hq : q ∈ s) : Δ f q = 0 :=
  hf.laplacian_eq_zero (hs.mem_nhds hq)

/-- A function that is left Fueter regular on a neighbourhood of {lean}`q` is harmonic at {lean}`q`
in the sense of {name}`InnerProductSpace.HarmonicAt`. -/
theorem LeftFueterOn.harmonicAt (hf : LeftFueterOn f s) (hs : s ∈ 𝓝 q) :
    InnerProductSpace.HarmonicAt f q :=
  ⟨hf.contDiffAt hs, (eventually_mem_nhds_iff.2 hs).mono fun _ hy ↦ hf.laplacian_eq_zero hy⟩

/-- A function that is right Fueter regular on a neighbourhood of {lean}`q` is harmonic at {lean}`q`
in the sense of {name}`InnerProductSpace.HarmonicAt`. -/
theorem RightFueterOn.harmonicAt (hf : RightFueterOn f s) (hs : s ∈ 𝓝 q) :
    InnerProductSpace.HarmonicAt f q :=
  ⟨hf.contDiffAt hs, (eventually_mem_nhds_iff.2 hs).mono fun _ hy ↦ hf.laplacian_eq_zero hy⟩

/-- A left Fueter regular function on an open set is harmonic in a neighbourhood of that set. -/
theorem LeftFueterOn.harmonicOnNhd (hf : LeftFueterOn f s) (hs : IsOpen s) :
    InnerProductSpace.HarmonicOnNhd f s :=
  fun _ hq ↦ hf.harmonicAt (hs.mem_nhds hq)

/-- A right Fueter regular function on an open set is harmonic in a neighbourhood of that set. -/
theorem RightFueterOn.harmonicOnNhd (hf : RightFueterOn f s) (hs : IsOpen s) :
    InnerProductSpace.HarmonicOnNhd f s :=
  fun _ hq ↦ hf.harmonicAt (hs.mem_nhds hq)

/-- The Cauchy–Fueter kernel is harmonic away from its pole. -/
theorem laplacian_cauchyFueterKernel {q q₀ : ℍ} (hq : q ≠ q₀) :
    Δ (fun x ↦ cauchyFueterKernel x q₀) q = 0 :=
  (leftFueterOn_cauchyFueterKernel (Set.notMem_compl_iff.mpr rfl)).laplacian_eq_zero
    (isOpen_compl_singleton.mem_nhds hq)

end TauCeti
