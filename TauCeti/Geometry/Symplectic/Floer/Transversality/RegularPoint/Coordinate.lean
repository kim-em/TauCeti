/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.RegularPoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation.StdComplexLine
import scripts.DocRoles

set_option doc.verso true

/-!
# The cylindrical coordinate Floer equation: zeros of $`\partial_s u` and competitors on slices

Let $`F` be a normed space, $`J` a function from $`\mathbb{R} \times F` to the continuous
$`\mathbb{R}`-linear maps from $`F` to $`F` a time-dependent field of endomorphisms and
$`X : \mathbb{R} \times F \to F` a time-dependent vector field. This file studies solutions
$`u : \mathbb{R} \times \mathbb{R} \to F` of the cylindrical coordinate Floer equation

$`\partial_t u - X(t, u) = J(t, u)\, \partial_s u`,

which is what the Floer equation $`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0` of a
cylinder in a manifold becomes in a chart, with $`J` and the Hamiltonian vector field read in the
chart. Its data depend on $`t` and on the point of $`F`, but not on $`s`. For a constant symplectic
form these are the statements on {name}`TauCeti.SymplecticForm.floerOperator` used for the regular
points of Floer, Hofer and Salamon in
{module}`TauCeti.Geometry.Symplectic.Floer.Transversality.RegularPoint`; here the data are arbitrary
$`C^1` fields, as in a chart of the atlas of a manifold.

* *The zeros of $`\partial_s u`.* Differentiating the equation along $`s`, where the data are
  invariant, the derivative $`\xi = \partial_s u` of a $`C^2` solution satisfies

  $`\partial_s \xi + J(t, u)\, \partial_t \xi = J(t, u) (dX(t, u)(0, \xi)) + J(t, u) (dJ(t, u)(0, \xi)\, \xi)`

  ({forward}`TauCeti.Floer.fderiv_fderiv_stdComplexLineReal_add_of_fderiv_stdComplexLineImag_sub`),
  so that $`\|\partial_s \xi + J(t, u)\, \partial_t \xi\| \le M \|\xi\|` near every point
  ({forward}`TauCeti.Floer.exists_eventually_norm_fderiv_fderiv_stdComplexLineReal_add_le`). By
  unique continuation for this Cauchy–Riemann inequality, on a connected open set the zeros of
  $`\partial_s u` are isolated unless $`\partial_s u` vanishes identically
  ({forward (full := TauCeti.Floer.setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub)}`Floer.setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub`).
* *Competitors on slices.* If $`u(\varphi(w), w_2) = u(w)` near $`z` for a function $`\varphi`
  continuous at $`z`, with $`\partial_s u(\varphi(z), z_2) \ne 0`, then $`\varphi` has derivative
  $`(s, t) \mapsto s` at $`z`
  ({forward}`TauCeti.Floer.hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub`): the equations at $`z`
  and at $`(\varphi(z), z_2)` have the same data, since $`u` takes the same value at the same time
  there, so the differences of the partial derivatives satisfy
  $`\Delta \partial_t u = J\, \Delta \partial_s u`, and
  {name}`TauCeti.Floer.hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub_eq` applies.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. *80* (1995), 251–292.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 2.3 (unique continuation).
-/

public section

open Filter Set Topology

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {J : ℝ × F → F →L[ℝ] F} {X : ℝ × F → F} {u : ℝ × ℝ → F} {Ω : Set (ℝ × ℝ)}

/-- *The derivative $`\partial_s u` of a solution of the cylindrical coordinate Floer equation
solves its linearization.* Let {lean}`u` be $`C^2` at {lean}`z` and solve
$`\partial_t u - X(t, u) = J(t, u)\, \partial_s u` near {lean}`z`, with {lean}`J` and {lean}`X`
differentiable at {lean}`(z.2, u z)` and $`J(z_2, u(z))^2 = -1`. Then $`\xi = \partial_s u`
satisfies $`\partial_s \xi + J\, \partial_t \xi = J (dX(0, \xi)) + J (dJ(0, \xi)\, \xi)` at
{lean}`z`, the data and their derivatives being taken at {lean}`(z.2, u z)`. -/
theorem fderiv_fderiv_stdComplexLineReal_add_of_fderiv_stdComplexLineImag_sub {z : ℝ × ℝ}
    (hJ : DifferentiableAt ℝ J (z.2, u z)) (hX : DifferentiableAt ℝ X (z.2, u z))
    (hJJ : J (z.2, u z) ∘L J (z.2, u z) = -ContinuousLinearMap.id ℝ F) (hu : ContDiffAt ℝ 2 u z)
    (hF : ∀ᶠ w in 𝓝 z, fderiv ℝ u w stdComplexLineImag - X (w.2, u w) =
      J (w.2, u w) (fderiv ℝ u w stdComplexLineReal)) :
    fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z stdComplexLineReal +
        J (z.2, u z) (fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z stdComplexLineImag) =
      J (z.2, u z) (fderiv ℝ X (z.2, u z) (0, fderiv ℝ u z stdComplexLineReal)) +
        J (z.2, u z) (fderiv ℝ J (z.2, u z) (0, fderiv ℝ u z stdComplexLineReal)
          (fderiv ℝ u z stdComplexLineReal)) := by
  set D2 := fderiv ℝ (fderiv ℝ u) z
  have hdu : HasFDerivAt (fderiv ℝ u) D2 z :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hu1 : HasFDerivAt u (fderiv ℝ u z) z :=
    (hu.differentiableAt (by norm_num)).hasFDerivAt
  -- The derivatives of `ξ = ∂ₛu` and of `∂ₜu`, read off the second derivative of `u`.
  have hξ := hdu.clm_apply (hasFDerivAt_const stdComplexLineReal z)
  have hη := hdu.clm_apply (hasFDerivAt_const stdComplexLineImag z)
  have hξ' (v : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z v = D2 v stdComplexLineReal := by
    simp [hξ.fderiv]
  have hsymm : D2 stdComplexLineReal stdComplexLineImag =
      D2 stdComplexLineImag stdComplexLineReal :=
    hu.isSymmSndFDerivAt (by simp) _ _
  -- Differentiate the equation `∂ₜu - X(Φ) - J(Φ) ξ = 0` along the graph `Φ(w) = (w.2, u w)`.
  have hΦ : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.2, u w))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ u z)) z :=
    hasFDerivAt_snd.prodMk hu1
  have hXΦ := hX.hasFDerivAt.comp z hΦ
  have hJξ := (hJ.hasFDerivAt.comp z hΦ).clm_apply hξ
  have hG := (hη.sub hXΦ).sub hJξ
  have h0 : HasFDerivAt (fun w ↦ fderiv ℝ u w stdComplexLineImag - X (w.2, u w) -
      J (w.2, u w) (fderiv ℝ u w stdComplexLineReal)) (0 : ℝ × ℝ →L[ℝ] F) z :=
    (hasFDerivAt_const (0 : F) z).congr_of_eventuallyEq
      (hF.mono fun w hw ↦ by simp only [hw, sub_self])
  have hkey := congr($(hG.unique h0) stdComplexLineReal)
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', stdComplexLineReal_snd,
    Function.comp_apply] at hkey
  -- With `A = J(Φ z)`, the identity reads `∂ₜξ - p - (A ∂ₛξ + q) = 0`; apply `A` and use `A² = -1`.
  set A := J (z.2, u z)
  have hA (w : F) : A (A w) = -w := by simpa using congr($hJJ w)
  rw [hξ', hξ', ← hsymm]
  have h' := congr(A $hkey)
  simp only [map_sub, map_add, hA, map_zero] at h'
  linear_combination (norm := module) h'

/-- *$`\partial_s u` obeys a Cauchy–Riemann inequality.* Let {lean}`u` be $`C^2` on an open set
{lean}`Ω` and solve the cylindrical coordinate Floer equation
$`\partial_t u - X(t, u) = J(t, u)\, \partial_s u` there, with {lean}`J` and {lean}`X` of class
$`C^1` near the graph $`\{(z_2, u(z))\}` and $`J(z_2, u(z))^2 = -1` on {lean}`Ω`. Near every point
of {lean}`Ω`, the derivative $`\xi = \partial_s u` satisfies
$`\|\partial_s \xi + J(t, u)\, \partial_t \xi\| \le M \|\xi\|` for some constant $`M`. -/
theorem exists_eventually_norm_fderiv_fderiv_stdComplexLineReal_add_le (hΩ : IsOpen Ω)
    (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 1 J (z.2, u z)) (hX : ∀ z ∈ Ω, ContDiffAt ℝ 1 X (z.2, u z))
    (hJJ : ∀ z ∈ Ω, J (z.2, u z) ∘L J (z.2, u z) = -ContinuousLinearMap.id ℝ F)
    (hu : ContDiffOn ℝ 2 u Ω)
    (hF : ∀ z ∈ Ω, fderiv ℝ u z stdComplexLineImag - X (z.2, u z) =
      J (z.2, u z) (fderiv ℝ u z stdComplexLineReal)) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Ω) :
    ∃ M, ∀ᶠ z in 𝓝 z₀,
      ‖fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z stdComplexLineReal +
          J (z.2, u z) (fderiv ℝ (fun w ↦ fderiv ℝ u w stdComplexLineReal) z stdComplexLineImag)‖ ≤
        M * ‖fderiv ℝ u z stdComplexLineReal‖ := by
  have hΩz₀ := hΩ.mem_nhds hz₀
  have huc : ContinuousAt u z₀ := hu.continuousOn.continuousAt hΩz₀
  have hΦ : ContinuousAt (fun w : ℝ × ℝ ↦ (w.2, u w)) z₀ := continuousAt_snd.prodMk huc
  -- The structure, the derivatives of the data along the graph and `ξ` are bounded near `z₀`.
  have hJc : ContinuousAt (fun w : ℝ × ℝ ↦ J (w.2, u w)) z₀ :=
    ContinuousAt.comp (g := J) (hJ z₀ hz₀).continuousAt hΦ
  have hdJ : ContinuousAt (fun w : ℝ × ℝ ↦ ‖fderiv ℝ J (w.2, u w)‖) z₀ :=
    ContinuousAt.comp (g := fun p ↦ ‖fderiv ℝ J p‖)
      ((hJ z₀ hz₀).fderiv_right (m := 0) (by norm_num)).continuousAt.norm hΦ
  have hdX : ContinuousAt (fun w : ℝ × ℝ ↦ fderiv ℝ X (w.2, u w)) z₀ :=
    ContinuousAt.comp (g := fderiv ℝ X)
      ((hX z₀ hz₀).fderiv_right (m := 0) (by norm_num)).continuousAt hΦ
  have hξ : ContinuousAt (fun w ↦ fderiv ℝ u w stdComplexLineReal) z₀ :=
    (((hu.contDiffAt hΩz₀).fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply
      continuousAt_const
  set cJ := ‖J (z₀.2, u z₀)‖ + 1
  set cX := ‖fderiv ℝ X (z₀.2, u z₀)‖ + 1
  set cdJ := ‖fderiv ℝ J (z₀.2, u z₀)‖ + 1
  set cξ := ‖fderiv ℝ u z₀ stdComplexLineReal‖ + 1
  refine ⟨cJ * cX + cJ * (cdJ * cξ), ?_⟩
  filter_upwards [hΩz₀, hJc.norm.eventually (gt_mem_nhds (lt_add_one _)),
    hdJ.eventually (gt_mem_nhds (lt_add_one _)),
    hdX.norm.eventually (gt_mem_nhds (lt_add_one _)),
    hξ.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz hJz hdJz hdXz hξz
  set ξ := fderiv ℝ u z stdComplexLineReal
  have hJd : DifferentiableAt ℝ J (z.2, u z) :=
    (hJ z hz).differentiableAt one_ne_zero
  have hXd : DifferentiableAt ℝ X (z.2, u z) :=
    (hX z hz).differentiableAt one_ne_zero
  rw [fderiv_fderiv_stdComplexLineReal_add_of_fderiv_stdComplexLineImag_sub hJd hXd (hJJ z hz)
    (hu.contDiffAt (hΩ.mem_nhds hz)) (eventually_of_mem (hΩ.mem_nhds hz) hF)]
  -- The vector `(0, ξ)` has the norm of `ξ`.
  have h0ξ : ‖((0 : ℝ), ξ)‖ = ‖ξ‖ := by simp [Prod.norm_def]
  calc _ ≤ ‖J (z.2, u z)‖ * (‖fderiv ℝ X (z.2, u z)‖ * ‖ξ‖) +
          ‖J (z.2, u z)‖ * (‖fderiv ℝ J (z.2, u z)‖ * ‖ξ‖ * ‖ξ‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
          ((ContinuousLinearMap.le_opNorm _ _).trans ?_))
        · gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [h0ξ])
        · gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [h0ξ])
    _ ≤ cJ * (cX * ‖ξ‖) + cJ * (cdJ * cξ * ‖ξ‖) := by
        gcongr
    _ = (cJ * cX + cJ * (cdJ * cξ)) * ‖ξ‖ := by ring

variable [FiniteDimensional ℝ F]

/-- *The zeros of $`\partial_s u` are isolated.* Let {lean}`u` be $`C^2` on a connected open set
{lean}`Ω` and solve the cylindrical coordinate Floer equation
$`\partial_t u - X(t, u) = J(t, u)\, \partial_s u` there, with {lean}`J` and {lean}`X` of class
$`C^1` near the graph $`\{(z_2, u(z))\}` and $`J(z_2, u(z))^2 = -1` on {lean}`Ω`. If $`\partial_s u`
does not vanish identically on {lean}`Ω`, its zeros form a discrete subset of {lean}`Ω`. -/
theorem setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 1 J (z.2, u z))
    (hX : ∀ z ∈ Ω, ContDiffAt ℝ 1 X (z.2, u z))
    (hJJ : ∀ z ∈ Ω, J (z.2, u z) ∘L J (z.2, u z) = -ContinuousLinearMap.id ℝ F)
    (hu : ContDiffOn ℝ 2 u Ω)
    (hF : ∀ z ∈ Ω, fderiv ℝ u z stdComplexLineImag - X (z.2, u z) =
      J (z.2, u z) (fderiv ℝ u z stdComplexLineReal))
    (hne : ∃ z ∈ Ω, fderiv ℝ u z stdComplexLineReal ≠ 0) :
    {z | fderiv ℝ u z stdComplexLineReal ≠ 0} ∈ codiscreteWithin Ω := by
  have hJΩ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ J (z.2, u z)) Ω := fun z hz ↦
    ((hJ z hz).comp z (contDiffAt_snd.prodMk
      ((hu.contDiffAt (hΩ.mem_nhds hz)).of_le one_le_two))).contDiffWithinAt
  have hξ : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z stdComplexLineReal) Ω :=
    (hu.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  exact setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn_of_norm_fderiv_le hΩ hΩc hJΩ hJJ hξ
    (fun z hz _ ↦ exists_eventually_norm_fderiv_fderiv_stdComplexLineReal_add_le hΩ hJ hX hJJ hu
      hF hz) hne

/-- *A competitor on the slices of a solution is a translate to first order.* Let {lean}`u` solve
the cylindrical coordinate Floer equation $`\partial_t u - X(t, u) = J(t, u)\, \partial_s u` at
{lean}`z` and at $`(\varphi(z), z_2)`, with $`J(z_2, u(z))^2 = -1`. Suppose that {lean}`φ` is
continuous at {lean}`z`, that $`u(\varphi(w), w_2) = u(w)` for all $`w` near {lean}`z`, and that
$`\partial_s u(\varphi(z), z_2) \ne 0`. Then {lean}`φ` is differentiable at {lean}`z` with
derivative $`(s, t) \mapsto s`. -/
theorem hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub {φ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hJJ : J (z.2, u z) ∘L J (z.2, u z) = -ContinuousLinearMap.id ℝ F)
    (huz : DifferentiableAt ℝ u z) (huφ : DifferentiableAt ℝ u (φ z, z.2))
    (hFz : fderiv ℝ u z stdComplexLineImag - X (z.2, u z) =
      J (z.2, u z) (fderiv ℝ u z stdComplexLineReal))
    (hFφ : fderiv ℝ u (φ z, z.2) stdComplexLineImag - X (z.2, u (φ z, z.2)) =
      J (z.2, u (φ z, z.2)) (fderiv ℝ u (φ z, z.2) stdComplexLineReal))
    (hφ : ContinuousAt φ z) (heq : ∀ᶠ w in 𝓝 z, u (φ w, w.2) = u w)
    (hd : fderiv ℝ u (φ z, z.2) stdComplexLineReal ≠ 0) :
    HasFDerivAt φ (ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
  refine hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub_eq hJJ huz huφ hφ heq hd ?_
  -- The equations at `z` and at `(φ z, z.2)` have the same data; subtract them.
  rw [heq.self_of_nhds] at hFφ
  rw [map_sub, ← hFz, ← hFφ]
  abel

end TauCeti.Floer
