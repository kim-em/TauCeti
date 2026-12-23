/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
public import TauCeti.Analysis.Convex.Conjugate.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Analysis.Convex.Bregman
import TauCeti.Analysis.Convex.SecondDeriv
import TauCeti.Topology.Algebra.Module.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth Legendre transform

Let $`\eta` be a real function on a real normed space $`E` whose second derivative is positive
definite on a convex set $`U`: $`0 < D^2\eta(u)(v, v)` for every $`u \in U` and every $`v \ne 0`.
Its derivative $`D\eta : E \to \operatorname{StrongDual}_{\mathbb{R}}(E)` is then strictly monotone,
hence injective, on $`U` ({name}`TauCeti.injOn_fderiv_of_fderiv_fderiv_pos`), and when $`\eta` is
differentiable on $`U`, its Bregman divergence $`\eta(a) - \eta(b) - D\eta(b)(a - b)` is positive
for $`a \ne b` ({name}`TauCeti.bregmanDiv_pos_of_fderiv_fderiv_pos`). If moreover $`E` is
finite-dimensional, $`U` is open and $`\eta` is $`C^{n+1}` with $`n \ne 0`, then each $`D^2\eta(u)`
is invertible, and by the inverse function theorem $`D\eta` is a $`C^n` change of variables from
$`U` onto the open set $`D\eta(U)` of the dual.

The *Legendre transform* of $`\eta` on $`U` is $`\eta\cdot(w) = w(u) - \eta(u)` for $`w = D\eta(u)`,
$`u \in U` ({forward}`TauCeti.legendreTransformOn`). If $`\eta` is convex on $`U` and differentiable
at every point of $`U`, it is the largest value of $`a \mapsto w(a) - \eta(a)` on $`U`, attained at
$`u`: the Legendre–Fenchel conjugate ({name}`TauCeti.fenchelConjugate`) of the restriction of
$`\eta` to $`U`, evaluated at the slopes of $`\eta`. Its calculus needs no convexity: for $`\eta` of
class $`C^{n+1}`, $`n \ne 0`, on an open subset $`U` of a Banach space, with $`D\eta` injective on
$`U` and every $`D^2\eta(u)` invertible, $`\eta^*` is $`C^{n+1}` on $`D\eta(U)`, its derivative at
$`D\eta(u)` is $`u` seen in the double dual, $`D\eta^*(D\eta(u))(w) = w(u)`, and its second
derivative there is $`D^2\eta(u)^{-1}`, positive definite when $`D^2\eta(u)` is. The first
derivative at $`D\eta(u)` only needs $`\eta` to be $`C^2` near $`u`, $`D\eta` injective near $`u`
and $`D^2\eta(u)` invertible.

For a system of conservation laws with a strictly convex entropy $`\eta`, the slopes $`w = D\eta(u)`
are the _entropy variables_. In them the system takes Godunov's symmetric form
$`\partial_t \nabla\eta^*(w) + \sum_j \partial_j \nabla\psi_j(w) = 0`, whose time potential is the
Legendre transform $`\eta^*`.

## Main results

* {forward}`TauCeti.exists_openPartialHomeomorph_fderiv`: $`D\eta` is an open partial homeomorphism
  from $`U` onto $`D\eta(U)` with $`C^n` inverse.
* {forward}`TauCeti.legendreTransformOn_fderiv`, {forward}`TauCeti.isGreatest_legendreTransformOn`:
  the value of the Legendre transform at a slope, and its characterization as a maximum.
* {forward}`TauCeti.legendreTransformOn_fderiv_eq_fenchelConjugate`: at a slope, the Legendre
  transform is the Legendre–Fenchel conjugate of $`\eta` restricted to $`U`.
* {forward}`TauCeti.hasFDerivAt_legendreTransformOn`,
  {forward}`TauCeti.hasFDerivAt_fderiv_legendreTransformOn`,
  {forward}`TauCeti.fderiv_fderiv_legendreTransformOn_apply_self_pos`,
  {forward}`TauCeti.contDiffOn_legendreTransformOn`: the derivatives and regularity of $`\eta^*`.

## References

* R. T. Rockafellar, _Convex Analysis_, Princeton University Press, 1970, §26 (Theorem 26.5: the
  gradient of a convex function of Legendre type is a homeomorphism onto the interior of the domain
  of the conjugate, whose gradient is its inverse).
* S. K. Godunov, _An interesting class of quasilinear systems_, Dokl. Akad. Nauk SSSR 139 (1961).
* C. M. Dafermos, _Hyperbolic Conservation Laws in Continuum Physics_, 4th ed., Springer, 2016,
  Chapter 3 (entropy variables and the symmetric form of Godunov and Mock).
-/

public section

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : E → ℝ} {U : Set E}

section Inverse

/-- *The derivative of a strictly convex function is a change of variables.* If {lean}`η` is
$`C^{n+1}`, $`n \ne 0`, on a convex open subset {lean}`U` of a finite-dimensional space, with
positive definite second derivative, then $`D\eta` is an open partial homeomorphism from {lean}`U`
onto the open set $`D\eta(U)`, with $`C^n` inverse. -/
theorem exists_openPartialHomeomorph_fderiv [FiniteDimensional ℝ E] {n : WithTop ℕ∞}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hη : ContDiffOn ℝ (n + 1) η U) (hn : n ≠ 0)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) :
    ∃ e : OpenPartialHomeomorph E (StrongDual ℝ E), ⇑e = fderiv ℝ η ∧ e.source = U ∧
      ContDiffOn ℝ n e.symm e.target :=
  (hη.fderiv_of_isOpen hU le_rfl).exists_openPartialHomeomorph_source_eq hn hU
    (injOn_fderiv_of_fderiv_fderiv_pos hUc hpos)
    fun u hu ↦ ContinuousLinearMap.isInvertible_of_pos (hpos u hu)

end Inverse

section Legendre

/-- The *Legendre transform* of {lean}`η` on {lean}`U`: at a slope $`w = D\eta(u)` with $`u \in U`,
it is $`w(u) - \eta(u)`, where $`u` is recovered as {lean}`invFunOn (fderiv ℝ η) U w`. Off the set
of slopes $`D\eta(U)` its value carries no meaning. When {lean}`η` is convex on {lean}`U` and
differentiable at every point of {lean}`U`, this is the largest value of $`a \mapsto w(a) - \eta(a)`
on {lean}`U` ({forward}`TauCeti.isGreatest_legendreTransformOn`). -/
def legendreTransformOn (η : E → ℝ) (U : Set E) (w : StrongDual ℝ E) : ℝ :=
  w (invFunOn (fderiv ℝ η) U w) - η (invFunOn (fderiv ℝ η) U w)

theorem legendreTransformOn_def (η : E → ℝ) (U : Set E) (w : StrongDual ℝ E) :
    legendreTransformOn η U w =
      w (invFunOn (fderiv ℝ η) U w) - η (invFunOn (fderiv ℝ η) U w) :=
  (rfl)

/-- The Legendre transform at the slope $`D\eta(u)` is $`D\eta(u)(u) - \eta(u)`, when $`D\eta` is
injective on {lean}`U`. -/
theorem legendreTransformOn_fderiv (hinj : InjOn (fderiv ℝ η) U) {u : E} (hu : u ∈ U) :
    legendreTransformOn η U (fderiv ℝ η u) = fderiv ℝ η u u - η u := by
  rw [legendreTransformOn_def, hinj.leftInvOn_invFunOn hu]

/-- *The Legendre transform is a maximum.* If {lean}`η` is convex on {lean}`U` and differentiable at
every point of {lean}`U`, then at the slope $`D\eta(b)`, $`b \in U`, the Legendre transform is the
largest value of $`a \mapsto D\eta(b)(a) - \eta(a)` on {lean}`U`. -/
theorem isGreatest_legendreTransformOn (hη : ConvexOn ℝ U η)
    (hd : ∀ u ∈ U, DifferentiableAt ℝ η u) {b : E} (hb : b ∈ U) :
    IsGreatest ((fun a ↦ fderiv ℝ η b a - η a) '' U) (legendreTransformOn η U (fderiv ℝ η b)) := by
  -- `invFunOn` picks some `u ∈ U` with `Dη(u) = Dη(b)`; `u` maximizes `a ↦ Dη(u)(a) − η(a)`.
  obtain ⟨hu, hDu⟩ := invFunOn_pos (f := fderiv ℝ η) ⟨b, hb, rfl⟩
  set u := invFunOn (fderiv ℝ η) U (fderiv ℝ η b)
  refine ⟨⟨u, hu, by rw [legendreTransformOn_def]⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have h := hη.bregmanDiv_nonneg ha hu (hd u hu)
  rw [bregmanDiv_def, map_sub, hDu] at h
  rw [legendreTransformOn_def]
  dsimp only
  linarith

/-- *The Legendre transform is the Legendre–Fenchel conjugate* of the restriction of {lean}`η` to
{lean}`U`, extended by {lean}`(⊤ : EReal)` off {lean}`U`, at the slope $`D\eta(b)`, $`b \in U`, when
{lean}`η` is convex on {lean}`U` and differentiable at every point of {lean}`U`. -/
theorem legendreTransformOn_fderiv_eq_fenchelConjugate [DecidablePred (· ∈ U)]
    (hη : ConvexOn ℝ U η) (hd : ∀ u ∈ U, DifferentiableAt ℝ η u) {b : E} (hb : b ∈ U) :
    (legendreTransformOn η U (fderiv ℝ η b) : EReal) =
      fenchelConjugate (topDualPairing ℝ E).flip (fun a ↦ if a ∈ U then (η a : EReal) else ⊤)
        (fderiv ℝ η b) := by
  have h := isGreatest_legendreTransformOn hη hd hb
  refine le_antisymm ?_ (fenchelConjugate_le (topDualPairing ℝ E).flip
    (f := fun a ↦ if a ∈ U then (η a : EReal) else ⊤) fun a ↦ ?_)
  · obtain ⟨u, hu, hL⟩ := h.1
    rw [← hL]
    simpa [hu] using sub_le_fenchelConjugate (topDualPairing ℝ E).flip
      (fun a ↦ if a ∈ U then (η a : EReal) else ⊤) u (fderiv ℝ η b)
  · by_cases ha : a ∈ U
    · simp only [ha, ite_true]
      exact_mod_cast h.2 (mem_image_of_mem _ ha)
    · simp [ha]

variable [CompleteSpace E]

/-- *The derivative of the Legendre transform inverts $`D\eta`.* Let {lean}`η` be $`C^2` near a
point {lean}`u` of a Banach space, with $`D\eta` injective on a neighbourhood {lean}`U` of {lean}`u`
and $`D^2\eta(u)` invertible. At the slope $`D\eta(u)`, the derivative of the Legendre transform is
{lean}`u`, seen in the double dual: $`D\eta^*(D\eta(u))(w) = w(u)`. -/
theorem hasFDerivAt_legendreTransformOn {u : E} (hU : U ∈ 𝓝 u) (hη : ContDiffAt ℝ 2 η u)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : (fderiv ℝ (fderiv ℝ η) u).IsInvertible) :
    HasFDerivAt (legendreTransformOn η U) (ContinuousLinearMap.apply ℝ ℝ u) (fderiv ℝ η u) := by
  have hgu : invFunOn (fderiv ℝ η) U (fderiv ℝ η u) = u :=
    hinj.leftInvOn_invFunOn (mem_of_mem_nhds hU)
  obtain ⟨L, hL⟩ := hinv
  have hD : HasStrictFDerivAt (fderiv ℝ η) (L : E →L[ℝ] StrongDual ℝ E) u := by
    rw [hL]
    exact (hη.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt_fderiv one_ne_zero
  have hg := (hD.hasStrictFDerivAt_invFunOn hU hinj).hasFDerivAt
  have hηu : HasFDerivAt η (fderiv ℝ η u) (invFunOn (fderiv ℝ η) U (fderiv ℝ η u)) := by
    rw [hgu]
    exact (hη.differentiableAt two_ne_zero).hasFDerivAt
  have h := ((hasFDerivAt_id (fderiv ℝ η u)).clm_apply hg).sub (hηu.comp _ hg)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  · ext w'
    simp [hgu]
  · exact legendreTransformOn_def η U w

/-- At the slope $`D\eta(u)`, the derivative of the Legendre transform is {lean}`u`, seen in the
double dual. -/
theorem fderiv_legendreTransformOn {u : E} (hU : U ∈ 𝓝 u) (hη : ContDiffAt ℝ 2 η u)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : (fderiv ℝ (fderiv ℝ η) u).IsInvertible) :
    fderiv ℝ (legendreTransformOn η U) (fderiv ℝ η u) = ContinuousLinearMap.apply ℝ ℝ u :=
  (hasFDerivAt_legendreTransformOn hU hη hinj hinv).fderiv

/-- On the set of slopes, the derivative of the Legendre transform is the inverse of $`D\eta`, seen
in the double dual. -/
theorem eqOn_fderiv_legendreTransformOn (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible) :
    EqOn (fderiv ℝ (legendreTransformOn η U))
      (fun w ↦ ContinuousLinearMap.apply ℝ ℝ (invFunOn (fderiv ℝ η) U w)) (fderiv ℝ η '' U) := by
  rintro _ ⟨u, hu, rfl⟩
  simp only [fderiv_legendreTransformOn (hU.mem_nhds hu) (hη.contDiffAt (hU.mem_nhds hu)) hinj
    (hinv u hu), hinj.leftInvOn_invFunOn hu]

/-- *The second derivative of the Legendre transform is the inverse of the second derivative of
{lean}`η`.* At the slope $`D\eta(u)`, the derivative of $`D\eta^*` is $`D^2\eta(u)^{-1}`, followed
by the inclusion of {lean}`E` in its double dual. -/
theorem hasFDerivAt_fderiv_legendreTransformOn (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U)
    (hinj : InjOn (fderiv ℝ η) U) (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible)
    {u : E} (hu : u ∈ U) :
    HasFDerivAt (fderiv ℝ (legendreTransformOn η U))
      ((ContinuousLinearMap.apply ℝ ℝ).comp (fderiv ℝ (fderiv ℝ η) u).inverse)
      (fderiv ℝ η u) := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ η) U := hη.fderiv_of_isOpen hU (by norm_num)
  have hW := hD.isOpen_image_of_isInvertible one_ne_zero hU hinv
  obtain ⟨L, hL⟩ := hinv u hu
  have hDu : HasStrictFDerivAt (fderiv ℝ η) (L : E →L[ℝ] StrongDual ℝ E) u := by
    rw [hL]
    exact (hD.contDiffAt (hU.mem_nhds hu)).hasStrictFDerivAt_fderiv one_ne_zero
  rw [← hL, ContinuousLinearMap.inverse_equiv]
  refine ((ContinuousLinearMap.apply ℝ ℝ).hasFDerivAt.comp _
    (hDu.hasStrictFDerivAt_invFunOn (hU.mem_nhds hu) hinj).hasFDerivAt).congr_of_eventuallyEq ?_
  exact eventually_of_mem (hW.mem_nhds (mem_image_of_mem _ hu))
    (eqOn_fderiv_legendreTransformOn hU hη hinj hinv)

/-- *The second derivative of the Legendre transform is positive definite at $`D\eta(u)`* when that
of {lean}`η` is at {lean}`u`. -/
theorem fderiv_fderiv_legendreTransformOn_apply_self_pos (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) (hinj : InjOn (fderiv ℝ η) U)
    (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible) {u : E} (hu : u ∈ U)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) u v v) {w : StrongDual ℝ E} (hw : w ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (legendreTransformOn η U)) (fderiv ℝ η u) w w := by
  rw [(hasFDerivAt_fderiv_legendreTransformOn hU hη hinj hinv hu).fderiv]
  obtain ⟨H, hH⟩ := hinv u hu
  have h := hpos (H.symm w) (by simpa using hw)
  rw [← hH] at h
  rw [← hH, ContinuousLinearMap.inverse_equiv]
  simpa using h

/-- *The Legendre transform is as smooth as {lean}`η`.* Let {lean}`η` be $`C^{n+1}`, $`n \ne 0`, on
an open set {lean}`U` of a Banach space, with $`D\eta` injective on {lean}`U` and $`D^2\eta`
invertible at every point of {lean}`U`. Then its Legendre transform is $`C^{n+1}` on the open set of
slopes $`D\eta(U)`. -/
theorem contDiffOn_legendreTransformOn {n : WithTop ℕ∞} (hU : IsOpen U)
    (hη : ContDiffOn ℝ (n + 1) η U) (hn : n ≠ 0) (hinj : InjOn (fderiv ℝ η) U)
    (hinv : ∀ u ∈ U, (fderiv ℝ (fderiv ℝ η) u).IsInvertible) :
    ContDiffOn ℝ (n + 1) (legendreTransformOn η U) (fderiv ℝ η '' U) := by
  have h2 : (2 : WithTop ℕ∞) ≤ n + 1 := by
    rw [← one_add_one_eq_two]
    gcongr
    exact ENat.one_le_iff_ne_zero_withTop.2 hn
  have hη2 : ContDiffOn ℝ 2 η U := hη.of_le h2
  have hD : ContDiffOn ℝ n (fderiv ℝ η) U := hη.fderiv_of_isOpen hU le_rfl
  have hW := hD.isOpen_image_of_isInvertible hn hU hinv
  have hg := hD.contDiffOn_invFunOn hn hU hinj hinv
  have hincl : ContDiffOn ℝ n
      (fun w ↦ ContinuousLinearMap.apply ℝ ℝ (invFunOn (fderiv ℝ η) U w)) (fderiv ℝ η '' U) := by
    have hA : ContDiff ℝ n fun x : E ↦ (ContinuousLinearMap.apply ℝ ℝ x : StrongDual ℝ E →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    exact hA.comp_contDiffOn hg
  have hfD : ContDiffOn ℝ n (fderiv ℝ (legendreTransformOn η U)) (fderiv ℝ η '' U) :=
    hincl.congr (eqOn_fderiv_legendreTransformOn hU hη2 hinj hinv)
  rcases eq_or_ne n ω with rfl | hω
  · -- In the analytic case `ω + 1 = ω`, and the formula `η*(w) = w(g w) − η(g w)` suffices.
    have hmaps : MapsTo (invFunOn (fderiv ℝ η) U) (fderiv ℝ η '' U) U := by
      rintro _ ⟨u, hu, rfl⟩
      exact invFunOn_apply_mem hu
    have h : ContDiffOn ℝ ω (legendreTransformOn η U) (fderiv ℝ η '' U) :=
      ((contDiffOn_id.clm_apply hg).sub ((hη.of_le le_self_add).comp hg hmaps)).congr
        fun w _ ↦ legendreTransformOn_def η U w
    simpa using h
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hW).2 ⟨?_, fun h ↦ absurd h hω, hfD⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (hasFDerivAt_legendreTransformOn (hU.mem_nhds hu) (hη2.contDiffAt (hU.mem_nhds hu)) hinj
    (hinv u hu)).differentiableAt.differentiableWithinAt

end Legendre

end TauCeti
