/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.Matrix.Hermitian.Signature.Crossing
import TauCeti.Analysis.Fredholm.Spectral.Crossing
import TauCeti.Analysis.InnerProductSpace.Symmetric.Signature
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.Interval.Jumps
import scripts.DocRoles

set_option doc.verso true

/-!
# The regular-crossing formula on a compactly embedded common domain

Let $`\iota : D \to L H` be a compact operator from a real Banach space $`D` into a real Hilbert
space $`H`, and let $`A : \mathbb{R} \to (D \to L H)` be a continuous path of operators symmetric
through $`\iota`, $`\langle A(t)(x), \iota(y) \rangle = \langle \iota(x), A(t)(y) \rangle`, each
with some invertible shift $`c_0 \iota - A t`. This is how a path of unbounded self-adjoint
operators with common domain and compact resolvent is given, such as the asymptotic operators
$`J_0 \partial_t + S(t)` of the Floer equation with $`D = H^1` and $`H = L^2`. Its spectral flow is
$`\operatorname{domainSpectralFlow}(\iota, A, a, b)`.

A _crossing_ is a time $`t` at which $`A(t)` is not injective. If $`A` has a derivative $`A'` at
$`t`, the *crossing form* at $`t` is the quadratic form $`x \mapsto \langle A'(x), \iota(x) \rangle`
on the kernel of $`A(t)` ({forward}`ContinuousLinearMap.domainCrossingForm` applied to $`\iota`,
$`A(t)` and $`A'`), and the crossing is _regular_ when this form is nondegenerate. This file
proves *Robbin and Salamon's regular-crossing formula* for this spectral flow: if the endpoints
$`A(a)` and $`A(b)` are injective and every crossing is regular, there are finitely many crossings,
and

$`\operatorname{domainSpectralFlow}(\iota, A, a, b) = \sum_{t \in (a, b)} (\operatorname{sigPos}(\Gamma_t) - \operatorname{sigNeg}(\Gamma_t))`

({forward}`TauCeti.domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm`), where
$`\Gamma_t` is the crossing form at $`t`. Positive crossings count positively.

The formula is reduced to the regular-crossing formula for bounded paths
({module -checked}`TauCeti.Analysis.Fredholm.Spectral.RegularCrossings`) through the shifted
resolvent transforms $`\tau_c (A t) = c A t (c \iota - A t)^{-1}` that define the spectral flow. At
a shift $`c \ne 0` with $`c \iota - A t_0` invertible:

* the kernel of $`\tau_c(A(t_0))` is $`\iota(\ker(A, t_0))`
  ({name}`ContinuousLinearMap.ker_shiftedResolventTransform`);
* the transforms have derivative $`c^2 \iota R A' R` at $`t_0`, for $`R = (c \iota - A t_0)^{-1}`
  ({name}`HasDerivAt.shiftedResolventTransform`);
* $`x \mapsto \iota x` identifies the crossing form of $`A` at $`t_0` with the crossing form of the
  transforms, $`y \mapsto \langle (c^2 \iota R A' R)(y), y \rangle` on $`\ker(\tau_c, A(t_0))`
  ({forward}`ContinuousLinearMap.domainCrossingForm_equivalent_crossingForm_shiftedResolventTransform`).
  For $`A(x) = 0` one has $`R(\iota(x)) = c^{-1} x`, and for $`w = R(A'(x))` the symmetry of
  $`A t_0` gives
  $`c \langle \iota(w), \iota(x) \rangle = \langle (c \iota - A(t_0))(w), \iota(x) \rangle = \langle A'(x), \iota(x) \rangle`.

So a regular crossing of $`A` is a regular crossing of the transforms, and near it the spectral flow
of $`A` jumps by the signature of its crossing form
({forward}`TauCeti.eventually_domainSpectralFlow_eq_sigPos_sub_sigNeg_domainCrossingForm`). Regular
crossings are isolated
({forward}`TauCeti.eventually_ker_eq_bot_of_domainCrossingForm_nondegenerate`), and an injective
$`A(t)` is invertible, since its shifts are invertible exactly when they are injective; so a path
without crossings has no spectral flow
({forward}`TauCeti.domainSpectralFlow_eq_zero_of_forall_ker_eq_bot`), and the crossings in $`[a, b]`
are finitely many ({forward}`TauCeti.finite_setOf_ker_ne_bot_of_domainCrossingForm`). Since the
spectral flow is additive under concatenation, it is the sum of its jumps at the crossings
({name}`TauCeti.eq_finsum_of_eventually_eq_of_add`).

## Main definitions

* {forward}`ContinuousLinearMap.domainCrossingForm` applied to $`\iota`, $`A` and $`A'`: the
  crossing form $`x \mapsto \langle A'(x), \iota(x) \rangle` on the kernel of $`A`.

## Main results

* {forward}`ContinuousLinearMap.domainCrossingForm_equivalent_crossingForm_shiftedResolventTransform`:
  the crossing form of $`A` is equivalent to that of its shifted resolvent transforms.
* {forward}`ContinuousLinearMap.sigPos_sub_sigNeg_domainCrossingForm_eq_zero_of_ker_eq_bot`: the
  crossing form of an injective operator has signature $`0`.
* {forward}`TauCeti.eventually_domainSpectralFlow_eq_sigPos_sub_sigNeg_domainCrossingForm`: the
  spectral flow across a regular crossing is the signature of its crossing form.
* {forward}`TauCeti.eventually_ker_eq_bot_of_domainCrossingForm_nondegenerate`: regular crossings
  are isolated.
* {forward}`TauCeti.domainSpectralFlow_eq_zero_of_forall_ker_eq_bot`: a path without crossings has
  no spectral flow.
* {forward}`TauCeti.finite_setOf_ker_ne_bot_of_domainCrossingForm`: a path with regular crossings
  has finitely many crossings.
* {forward}`TauCeti.domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm`: the
  regular-crossing formula.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1--33, Theorem 4.21 (the spectral flow as a sum of crossing signatures) and
  Section 4 (paths of self-adjoint operators on a compactly embedded common domain).
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

namespace ContinuousLinearMap

/-- The *crossing form* of an operator $`A : D \to L H` on a common domain {lean}`D`, embedded in
{lean}`H` by {lean}`ι`, with respect to a derivative {lean}`A'`: the quadratic form
$`x \mapsto \langle A'(x), \iota(x) \rangle` on the kernel of {lean}`A`. For a path {lean}`A` of
operators symmetric through {lean}`ι` with derivative {lean}`A'` at a crossing $`t_0`, the crossing
form of $`A t_0` and {lean}`A'` governs how the eigenvalues of $`A(t)` cross $`0` as $`t` passes
$`t_0`. -/
noncomputable def domainCrossingForm (ι A A' : D →L[ℝ] H) : QuadraticForm ℝ A.ker :=
  ((innerSL ℝ).bilinearComp A' ι).toBilinForm.toQuadraticMap.restrict A.ker

/-- The crossing form evaluates {lean}`⟪A' x, ι x⟫_ℝ` on the kernel. -/
@[simp]
theorem domainCrossingForm_apply (ι A A' : D →L[ℝ] H) (x : A.ker) :
    ι.domainCrossingForm A A' x = ⟪A' x, ι x⟫_ℝ := by
  simp [domainCrossingForm]

/-- The crossing form of an injective operator lives on the zero space, so its signature
vanishes. -/
theorem sigPos_sub_sigNeg_domainCrossingForm_eq_zero_of_ker_eq_bot {ι A : D →L[ℝ] H}
    (hA : A.ker = ⊥) (A' : D →L[ℝ] H) :
    (sigPos (ι.domainCrossingForm A A') : ℤ) - sigNeg (ι.domainCrossingForm A A') = 0 := by
  have h₀ : Module.finrank ℝ A.ker = 0 := by rw [hA, finrank_bot]
  simp [QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ h₀,
    QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ h₀]

variable {ι A A' : D →L[ℝ] H} {c : ℝ}

/-- At an invertible shift $`c \iota - A` with $`c \ne 0`, $`x \mapsto \iota x` is a linear
equivalence from the kernel of {lean}`A` onto the kernel of the bilinear form of the shifted
resolvent transform. -/
private noncomputable def kerEquivKerShiftedResolventTransform (h : (c • ι - A).IsInvertible)
    (hc : c ≠ 0) :
    A.ker ≃ₗ[ℝ] (((innerSL ℝ).comp (ι.shiftedResolventTransform A c) : H →L[ℝ] H →L[ℝ] ℝ) :
      H →ₗ[ℝ] H →L[ℝ] ℝ).ker :=
  (LinearEquiv.ofInjective _ (injective_comp_subtype_ker_of_injective_smul_sub h.injective)).trans
    (LinearEquiv.ofEq _ _ <| by
      rw [ker_innerSL_comp, ker_shiftedResolventTransform (isInvertible_ofReal_smul_sub_iff.2 h) hc,
        LinearMap.range_comp, Submodule.range_subtype])

private theorem kerEquivKerShiftedResolventTransform_apply (h : (c • ι - A).IsInvertible)
    (hc : c ≠ 0) (x : A.ker) :
    (kerEquivKerShiftedResolventTransform h hc x : H) = ι x :=
  rfl

/-- *The crossing form of the shifted resolvent transforms.* Let {lean}`A` be symmetric through
{lean}`ι`, with $`c \iota - A` invertible at a shift $`c \ne 0`, and let $`R = (c \iota - A)^{-1}`.
Then $`x \mapsto \iota x` is an isometry from the crossing form
$`x \mapsto \langle A'(x), \iota(x) \rangle` on the kernel of {lean}`A` onto the crossing form
$`y \mapsto \langle (c^2 \iota R A' R)(y), y \rangle` on the kernel of the shifted resolvent
transform $`\tau_c A`. Here $`c^2 \iota R A' R` is the derivative of the transforms along a path
with derivative {lean}`A'` ({name}`HasDerivAt.shiftedResolventTransform`). -/
theorem domainCrossingForm_equivalent_crossingForm_shiftedResolventTransform (hc : c ≠ 0)
    (h : (c • ι - A).IsInvertible) (hsymm : ∀ x y, ⟪A x, ι y⟫_ℝ = ⟪ι x, A y⟫_ℝ) :
    (ι.domainCrossingForm A A').Equivalent
      (crossingForm ((innerSL ℝ).comp (ι.shiftedResolventTransform A c))
        ((innerSL ℝ).comp (c ^ 2 • (ι ∘L (c • ι - A).inverse ∘L A' ∘L (c • ι - A).inverse)))) := by
  refine ⟨⟨kerEquivKerShiftedResolventTransform h hc, fun ⟨x, hx⟩ ↦ ?_⟩⟩
  have hAx : A x = 0 := hx
  set R := (c • ι - A).inverse
  -- `R (ι x) = c⁻¹ x`, since `c ι - A` sends `c⁻¹ x` to `ι x`.
  have hRι : R (ι x) = c⁻¹ • x := by
    refine h.injective ?_
    rw [h.self_apply_inverse]
    simp [hAx, smul_smul, inv_mul_cancel₀ hc]
  -- With `w = R (A' x)`, `c ⟪ι w, ι x⟫ = ⟪(c ι - A) w, ι x⟫ = ⟪A' x, ι x⟫` by symmetry.
  have hw : c * ⟪ι (R (A' x)), ι x⟫_ℝ = ⟪A' x, ι x⟫_ℝ := by
    calc c * ⟪ι (R (A' x)), ι x⟫_ℝ = ⟪(c • ι - A) (R (A' x)), ι x⟫_ℝ := by
          rw [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left, hsymm, hAx,
            inner_zero_right, sub_zero]
      _ = ⟪A' x, ι x⟫_ℝ := by rw [h.self_apply_inverse]
  simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, crossingForm_apply,
    kerEquivKerShiftedResolventTransform_apply, comp_apply, innerSL_apply_apply, smul_apply, hRι,
    map_smul, domainCrossingForm_apply, smul_eq_mul, ← hw]
  field_simp

end ContinuousLinearMap

namespace TauCeti

open ContinuousLinearMap

variable [CompleteSpace D] [CompleteSpace H] {ι : D →L[ℝ] H} {A : ℝ → D →L[ℝ] H}
  {A' : D →L[ℝ] H} {t₀ : ℝ}

omit [CompleteSpace H] in
/-- Around a time {lean}`t₀` at which {lean}`A` is continuous nearby, symmetric nearby and has an
invertible shift, a single shift $`c \ne 0` is admissible on a whole ball around {lean}`t₀`, on
which {lean}`A` is continuous and symmetric. -/
private theorem exists_ball_isInvertible_smul_sub (hι : IsCompactOperator ι)
    (hA : ∀ᶠ t in 𝓝 t₀, ContinuousAt A t)
    (hsymm : ∀ᶠ t in 𝓝 t₀, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (h₀ : ∃ c₀ : ℝ, (c₀ • ι - A t₀).IsInvertible) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ ε > 0, ∀ t ∈ ball t₀ ε, ContinuousAt A t ∧ (c • ι - A t).IsInvertible ∧
      ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ := by
  obtain ⟨c₀, hc₀⟩ := h₀
  obtain ⟨c, hc, hinv⟩ := ι.exists_mem_Ioo_eventually_isInvertible_ofReal_smul_sub hι
    (s := univ) hA.self_of_nhds.continuousWithinAt hc₀ zero_lt_one
  rw [nhdsWithin_univ] at hinv
  replace hinv := hinv.mono fun _ ↦ isInvertible_ofReal_smul_sub_iff.1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and (hinv.and hsymm))
  exact ⟨c, hc.1.ne', ε, hε, fun t ht ↦ ⟨(hball t ht).1, (hball t ht).2.1, (hball t ht).2.2⟩⟩

/-- At a regular crossing {lean}`t₀` of a path continuous and symmetric near {lean}`t₀` with an
invertible shift at {lean}`t₀`, a single shift $`c \ne 0` is admissible on a ball around {lean}`t₀`,
on which {lean}`A` is continuous and symmetric. The crossing form of {lean}`A` at {lean}`t₀` is
equivalent to that of the shifted resolvent transforms at $`c`, which is therefore nondegenerate,
and these transforms are continuous and self-adjoint near {lean}`t₀` and Fredholm at {lean}`t₀`. -/
private theorem exists_ball_domainCrossingForm_equivalent (hι : IsCompactOperator ι)
    (hA : ∀ᶠ t in 𝓝 t₀, ContinuousAt A t)
    (hsymm : ∀ᶠ t in 𝓝 t₀, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (h₀ : ∃ c₀ : ℝ, (c₀ • ι - A t₀).IsInvertible)
    (hreg : (ι.domainCrossingForm (A t₀) A').Nondegenerate) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ ε > 0, (∀ t ∈ ball t₀ ε, ContinuousAt A t ∧ (c • ι - A t).IsInvertible ∧
      ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ) ∧
      (ι.domainCrossingForm (A t₀) A').Equivalent
        (crossingForm ((innerSL ℝ).comp (ι.shiftedResolventTransform (A t₀) c))
          ((innerSL ℝ).comp
            (c ^ 2 • (ι ∘L (c • ι - A t₀).inverse ∘L A' ∘L (c • ι - A t₀).inverse)))) ∧
      (crossingForm ((innerSL ℝ).comp (ι.shiftedResolventTransform (A t₀) c))
          ((innerSL ℝ).comp (c ^ 2 •
            (ι ∘L (c • ι - A t₀).inverse ∘L A' ∘L (c • ι - A t₀).inverse)))).Nondegenerate ∧
      (∀ᶠ t in 𝓝 t₀, ContinuousAt (fun t ↦ ι.shiftedResolventTransform (A t) c) t) ∧
      (∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (ι.shiftedResolventTransform (A t) c)) ∧
      (ι.shiftedResolventTransform (A t₀) c).IsFredholm := by
  obtain ⟨c, hc, ε, hε, hball⟩ := exists_ball_isInvertible_smul_sub hι hA hsymm h₀
  have h₀' := hball t₀ (mem_ball_self hε)
  obtain ⟨e⟩ := domainCrossingForm_equivalent_crossingForm_shiftedResolventTransform (A' := A') hc
    h₀'.2.1 h₀'.2.2
  obtain ⟨hτc, hτsa, hτF⟩ := regular_shiftedResolventTransform hι
    (fun t ht ↦ (hball t ht).1.continuousWithinAt) (fun t ht ↦ (hball t ht).2.2) hc
    fun t ht ↦ isInvertible_ofReal_smul_sub_iff.2 (hball t ht).2.1
  exact ⟨c, hc, ε, hε, hball, ⟨e⟩, e.nondegenerate_iff.1 hreg,
    eventually_of_mem (ball_mem_nhds t₀ hε) (isOpen_ball.continuousOn_iff.1 hτc),
    eventually_of_mem (ball_mem_nhds t₀ hε) hτsa, hτF t₀ (mem_ball_self hε)⟩

/-- *The spectral flow across a regular crossing.* Let {lean}`ι` be compact, and let {lean}`A` be
continuous and symmetric through {lean}`ι` near {lean}`t₀`, with an invertible shift at {lean}`t₀`
and a derivative {lean}`A'` at {lean}`t₀` whose crossing form
$`x \mapsto \langle A'(x), \iota(x) \rangle` on the kernel of {lean}`A t₀` is nondegenerate. Then
for $`a` just below and $`b` just above {lean}`t₀`, the spectral flow of {lean}`A` from $`a` to $`b`
is the signature of the crossing form. -/
theorem eventually_domainSpectralFlow_eq_sigPos_sub_sigNeg_domainCrossingForm
    (hι : IsCompactOperator ι) (hA : ∀ᶠ t in 𝓝 t₀, ContinuousAt A t)
    (hsymm : ∀ᶠ t in 𝓝 t₀, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (h₀ : ∃ c₀ : ℝ, (c₀ • ι - A t₀).IsInvertible) (hd : HasDerivAt A A' t₀)
    (hreg : (ι.domainCrossingForm (A t₀) A').Nondegenerate) :
    ∀ᶠ a in 𝓝[<] t₀, ∀ᶠ b in 𝓝[>] t₀, domainSpectralFlow ι A a b =
      (sigPos (ι.domainCrossingForm (A t₀) A') : ℤ) - sigNeg (ι.domainCrossingForm (A t₀) A') := by
  obtain ⟨c, hc, ε, hε, hball, ⟨e⟩, hτreg, hτc, hτsa, hτF⟩ :=
    exists_ball_domainCrossingForm_equivalent hι hA hsymm h₀ hreg
  -- The transforms cross regularly at `t₀`, and their spectral flow jumps by the signature.
  filter_upwards [eventually_spectralFlow_eq_sigPos_sub_sigNeg_crossingForm hτc hτsa hτF
      (hd.shiftedResolventTransform (hball t₀ (mem_ball_self hε)).2.1) hτreg,
    Ioo_mem_nhdsLT (show t₀ - ε < t₀ by linarith)] with a ha haε
  filter_upwards [ha, Ioo_mem_nhdsGT (show t₀ < t₀ + ε by linarith)] with b hb hbε
  -- On `[a, b]` the shift `c` is admissible, so the spectral flow is that of the transforms.
  have hsub : Icc a b ⊆ ball t₀ ε := by
    rw [Real.ball_eq_Ioo]
    exact Icc_subset_Ioo haε.1 hbε.2
  rw [domainSpectralFlow_eq_spectralFlow_shiftedResolventTransform hι (haε.2.trans hbε.1).le
    (fun t ht ↦ (hball t (hsub ht)).1.continuousWithinAt) (fun t ht ↦ (hball t (hsub ht)).2.2) hc
    (fun t ht ↦ isInvertible_ofReal_smul_sub_iff.2 (hball t (hsub ht)).2.1), hb,
    (QuadraticMap.Equivalent.sigPos_eq ⟨e⟩), (QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩)]

/-- *Regular crossings are isolated.* Under the hypotheses of
{name}`TauCeti.eventually_domainSpectralFlow_eq_sigPos_sub_sigNeg_domainCrossingForm`, $`A(t)` is
injective for every $`t \ne t_0` near {lean}`t₀`. -/
theorem eventually_ker_eq_bot_of_domainCrossingForm_nondegenerate (hι : IsCompactOperator ι)
    (hA : ∀ᶠ t in 𝓝 t₀, ContinuousAt A t)
    (hsymm : ∀ᶠ t in 𝓝 t₀, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (h₀ : ∃ c₀ : ℝ, (c₀ • ι - A t₀).IsInvertible) (hd : HasDerivAt A A' t₀)
    (hreg : (ι.domainCrossingForm (A t₀) A').Nondegenerate) :
    ∀ᶠ t in 𝓝[≠] t₀, (A t).ker = ⊥ := by
  obtain ⟨c, hc, ε, hε, hball, -, hτreg, hτc, hτsa, hτF⟩ :=
    exists_ball_domainCrossingForm_equivalent hι hA hsymm h₀ hreg
  filter_upwards [eventually_ker_eq_bot_of_crossingForm_nondegenerate hτc hτsa hτF
      (hd.shiftedResolventTransform (hball t₀ (mem_ball_self hε)).2.1) hτreg,
    nhdsWithin_le_nhds (ball_mem_nhds t₀ hε)] with t hτ ht
  -- `ker τ_c (A t) = ι (ker A t)`, and `ι` is injective on `ker A t`.
  have hinv := (hball t ht).2.1
  rw [ker_shiftedResolventTransform (isInvertible_ofReal_smul_sub_iff.2 hinv) hc] at hτ
  rw [eq_bot_iff]
  intro x hx
  have hιx : ι x = 0 := by
    have hmem := Submodule.mem_map_of_mem (f := (ι : D →ₗ[ℝ] H)) hx
    rwa [hτ, Submodule.mem_bot] at hmem
  simpa using injective_comp_subtype_ker_of_injective_smul_sub hinv.injective
    (a₁ := ⟨x, hx⟩) (a₂ := 0) (by simp [hιx])

/-- *A path without crossings has no spectral flow.* If every $`A(t)` with $`t \in [a, b]` is
injective, the spectral flow of {lean}`A` from {lean}`a` to {lean}`b` vanishes. -/
theorem domainSpectralFlow_eq_zero_of_forall_ker_eq_bot (hι : IsCompactOperator ι) {a b : ℝ}
    (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (hsymm : ∀ t ∈ Icc a b, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (h₀ : ∀ t ∈ Icc a b, ∃ c₀ : ℝ, (c₀ • ι - A t).IsInvertible)
    (hker : ∀ t ∈ Icc a b, (A t).ker = ⊥) : domainSpectralFlow ι A a b = 0 :=
  domainSpectralFlow_eq_zero_of_forall_isInvertible hι hab hA hsymm fun t ht ↦ by
    obtain ⟨c₀, hc₀⟩ := h₀ t ht
    exact (isInvertible_iff_injective_of_isInvertible_smul_sub hι hc₀).2
      (LinearMap.ker_eq_bot.1 (hker t ht))

/-- *A path with regular crossings has finitely many crossings.* Let {lean}`ι` be compact and
{lean}`A` a continuous path of operators symmetric through {lean}`ι` over $`[a, b]`, each with an
invertible shift, and injective at both endpoints. If at every crossing $`t \in (a, b)`, where
$`A(t)` is not injective, the path has a derivative $`A'(t)` with nondegenerate crossing form, then
the crossings in $`[a, b]` form a finite set. -/
theorem finite_setOf_ker_ne_bot_of_domainCrossingForm (hι : IsCompactOperator ι) {a b : ℝ}
    {A' : ℝ → D →L[ℝ] H} (hA : ContinuousOn A (Icc a b))
    (hsymm : ∀ t ∈ Icc a b, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (h₀ : ∀ t ∈ Icc a b, ∃ c₀ : ℝ, (c₀ • ι - A t).IsInvertible) (ha : (A a).ker = ⊥)
    (hb : (A b).ker = ⊥) (hderiv : ∀ t ∈ Ioo a b, (A t).ker ≠ ⊥ → HasDerivAt A (A' t) t)
    (hreg : ∀ t ∈ Ioo a b, (A t).ker ≠ ⊥ → (ι.domainCrossingForm (A t) (A' t)).Nondegenerate) :
    {t ∈ Icc a b | (A t).ker ≠ ⊥}.Finite := by
  refine finite_setOf_not_of_eventually (p := fun t ↦ (A t).ker = ⊥) ha hb (fun z hz hnz ↦ ?_)
    fun z hz' hnz ↦ ?_
  · -- `A z` is invertible, and so is `A t` for every `t ∈ [a, b]` near `z`.
    obtain ⟨c₀, hc₀⟩ := h₀ z hz
    have hinv := (isInvertible_iff_injective_of_isInvertible_smul_sub hι hc₀).2
      (LinearMap.ker_eq_bot.1 hnz)
    exact ((hA z hz).eventually hinv.eventually_nhds).mono fun t ht ↦
      LinearMap.ker_eq_bot.2 ht.injective
  · -- Regular crossings are isolated.
    obtain ⟨hcont, hsymm'⟩ := hA.eventually_continuousAt_and_eventually_of_mem_Ioo hsymm hz'
    exact eventually_ker_eq_bot_of_domainCrossingForm_nondegenerate hι hcont hsymm'
      (h₀ z (Ioo_subset_Icc_self hz')) (hderiv z hz' hnz) (hreg z hz' hnz)

/-- *The regular-crossing formula for the spectral flow on a common domain* (Robbin–Salamon). Let
$`\iota : D \to L H` be a compact operator from a real Banach space into a real Hilbert space, and
{lean}`A` a continuous path of operators $`D \to L H` over $`[a, b]`, symmetric through {lean}`ι`,
each with an invertible shift $`c_0 \iota - A t`, and injective (hence invertible) at both
endpoints. Suppose that every crossing $`t \in (a, b)`, a time at which $`A(t)` is not injective, is
regular: {lean}`A` has a derivative $`A'(t)` at $`t`, and the crossing form
$`\Gamma_t : x \mapsto \langle A'(t)(x), \iota(x) \rangle` on the kernel of $`A(t)` is
nondegenerate. Then the spectral flow of {lean}`A` is the sum over the crossings of the signatures
$`\operatorname{sigPos}(\Gamma_t) - \operatorname{sigNeg}(\Gamma_t)`. Times at which $`A(t)` is
injective contribute zero to the sum, and there are only finitely many crossings
({name}`TauCeti.finite_setOf_ker_ne_bot_of_domainCrossingForm`). -/
theorem domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm
    (hι : IsCompactOperator ι) {a b : ℝ} {A' : ℝ → D →L[ℝ] H} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b))
    (hsymm : ∀ t ∈ Icc a b, ∀ x y, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (h₀ : ∀ t ∈ Icc a b, ∃ c₀ : ℝ, (c₀ • ι - A t).IsInvertible) (ha : (A a).ker = ⊥)
    (hb : (A b).ker = ⊥) (hderiv : ∀ t ∈ Ioo a b, (A t).ker ≠ ⊥ → HasDerivAt A (A' t) t)
    (hreg : ∀ t ∈ Ioo a b, (A t).ker ≠ ⊥ → (ι.domainCrossingForm (A t) (A' t)).Nondegenerate) :
    domainSpectralFlow ι A a b = ∑ᶠ t ∈ Ioo a b,
      ((sigPos (ι.domainCrossingForm (A t) (A' t)) : ℤ) -
        sigNeg (ι.domainCrossingForm (A t) (A' t))) := by
  refine eq_finsum_of_eventually_eq_of_add (p := fun t ↦ (A t).ker = ⊥) hab
    (finite_setOf_ker_ne_bot_of_domainCrossingForm hι hA hsymm h₀ ha hb hderiv hreg) ha hb
    (fun s m t has hsm hmt htb ↦ ?_) (fun s t has hst htb hker ↦ ?_) (fun s hs hns ↦ ?_)
    fun t _ ht ↦ sigPos_sub_sigNeg_domainCrossingForm_eq_zero_of_ker_eq_bot ht _
  · -- The spectral flow is additive.
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
    exact domainSpectralFlow_add_adjacent_intervals hι hsm hmt (hA.mono hsub)
      (fun u hu ↦ hsymm u (hsub hu)) fun u hu ↦ h₀ u (hsub hu)
  · -- Over an interval without crossings there is no spectral flow.
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
    exact domainSpectralFlow_eq_zero_of_forall_ker_eq_bot hι hst (hA.mono hsub)
      (fun u hu ↦ hsymm u (hsub hu)) (fun u hu ↦ h₀ u (hsub hu)) hker
  · -- Across a crossing the spectral flow jumps by the signature of its crossing form.
    obtain ⟨hcont, hsymm'⟩ := hA.eventually_continuousAt_and_eventually_of_mem_Ioo hsymm hs
    exact eventually_domainSpectralFlow_eq_sigPos_sub_sigNeg_domainCrossingForm hι hcont hsymm'
      (h₀ s (Ioo_subset_Icc_self hs)) (hderiv s hs hns) (hreg s hs hns)

end TauCeti
