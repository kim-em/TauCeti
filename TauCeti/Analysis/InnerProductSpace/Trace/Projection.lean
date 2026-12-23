/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.Projection.LinearMap
import TauCeti.LinearAlgebra.Trace.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Traces of compressions to subspaces

The compression of an operator $`T` on an inner product space $`E` to a subspace $`W` with an
orthogonal projection is the operator $`P_W \circ T \circ \iota_W` on $`W`. Along an orthonormal
basis of $`W` its trace is the sum of the diagonal entries of $`T` along that basis.

This lets conditions on the diagonal sums $`\sum_i \langle w_i, T w_i \rangle` along orthonormal
families of $`k` vectors, such as $`k`-nonnegativity and $`k`-positivity of an operator, be restated
as basis-independent conditions on the traces of the compressions of $`T` to $`k`-dimensional
subspaces, without assuming that $`E` itself is finite-dimensional.

For a rectangular $`\Bbbk`-linear map $`\Delta : E \to F` between finite-dimensional inner
product spaces, the tangent–normal split $`\Delta = (\Delta - P_W \Delta P_K) + P_W \Delta P_K` is
orthogonal for the Hilbert–Schmidt trace pairing $`\operatorname{tr}(A^\dagger B)`.

## Main statements

* {forward}`LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner`: the trace of
  the compression of $`T` to $`W` is its diagonal sum along an orthonormal basis of $`W`.
* {forward}`LinearMap.re_trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_re_inner`: the same
  identity for real parts, written with the diagonal entries
  $`\operatorname{re} \langle T b_i, b_i \rangle`.
* {forward}`LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner_of_span_eq`: the
  same identity along a finite orthonormal family that spans $`W`.
* {forward}`Orthonormal.sum_inner_apply_self_eq_of_span_eq`: two finite orthonormal families with
  the same span give the same diagonal sum $`\sum_i \langle T x_i, x_i \rangle`.
* {forward}`LinearMap.trace_eq_trace_orthogonalProjectionOnto_comp_comp_subtype_add_orthogonal`: on
  a finite-dimensional space, the trace of $`T` is the sum of the traces of its compressions to a
  subspace and to its orthogonal complement.
* {forward}`LinearMap.forall_orthonormal_sum_inner_iff_forall_trace`: a condition on the diagonal
  sums $`\sum_i \langle w_i, T w_i \rangle` along all orthonormal families of $`k` vectors is the
  same condition on the traces of the compressions of $`T` to all $`k`-dimensional subspaces.
* {forward}`LinearMap.forall_orthonormal_sum_re_inner_iff_forall_re_trace`: the same statement for a
  condition on the real parts $`\sum_i \operatorname{re} \langle T w_i, w_i \rangle` of the diagonal
  sums and the real parts of the traces.
* {forward}`LinearMap.trace_adjoint_comp_starProjection_comp_comm`,
  {forward}`LinearMap.trace_adjoint_sub_starProjection_comp_eq_zero`,
  {forward}`LinearMap.trace_adjoint_sub_normalPart_comp_normalPart_eq_zero`: self-adjointness and
  trace orthogonality of the tangent–normal projection split.
-/

public section

open Module Finset

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Along an orthonormal basis {lean}`b` of a subspace {lean}`W`, the trace of the compression
$`P_W \circ T \circ \iota_W` of {lean}`T` to {lean}`W` is the sum of the diagonal entries
$`\langle b_i, T b_i \rangle` of {lean}`T` along {lean}`b`. -/
theorem trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner (T : E →ₗ[𝕜] E)
    (W : Submodule 𝕜 E) [W.HasOrthogonalProjection] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 W) :
    trace 𝕜 W ((W.orthogonalProjectionOnto : E →ₗ[𝕜] W) ∘ₗ T ∘ₗ W.subtype) =
      ∑ i, ⟪(b i : E), T (b i)⟫ := by
  rw [trace_eq_sum_inner _ b]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [coe_comp, Function.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- Along an orthonormal basis {lean}`b` of a subspace {lean}`W`, the real part of the trace of the
compression of {lean}`T` to {lean}`W` is the sum of the real diagonal entries
$`\operatorname{re} \langle T b_i, b_i \rangle` of {lean}`T` along {lean}`b`. -/
theorem re_trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_re_inner (T : E →ₗ[𝕜] E)
    (W : Submodule 𝕜 E) [W.HasOrthogonalProjection] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 W) :
    RCLike.re (trace 𝕜 W ((W.orthogonalProjectionOnto : E →ₗ[𝕜] W) ∘ₗ T ∘ₗ W.subtype)) =
      ∑ i, RCLike.re ⟪T (b i), b i⟫ := by
  rw [trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner T W b, map_sum]
  exact sum_congr rfl fun i _ ↦ inner_re_symm _ _

/-- For a finite orthonormal family {lean}`w` that spans a subspace {lean}`W`, the trace of the
compression $`P_W \circ T \circ \iota_W` of {lean}`T` to {lean}`W` is the sum of the diagonal
entries $`\langle w_i, T w_i \rangle` of {lean}`T` along {lean}`w`. -/
theorem trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner_of_span_eq
    (T : E →ₗ[𝕜] E) {W : Submodule 𝕜 E} [W.HasOrthogonalProjection] {ι : Type*} [Fintype ι]
    {w : ι → E} (hw : Orthonormal 𝕜 w) (hW : Submodule.span 𝕜 (Set.range w) = W) :
    trace 𝕜 W ((W.orthogonalProjectionOnto : E →ₗ[𝕜] W) ∘ₗ T ∘ₗ W.subtype) =
      ∑ i, ⟪w i, T (w i)⟫ := by
  subst hW
  -- The family `w` itself is an orthonormal basis of its span.
  let b : OrthonormalBasis ι 𝕜 (Submodule.span 𝕜 (Set.range w)) :=
    (Basis.span hw.linearIndependent).toOrthonormalBasis (by
      convert orthonormal_span hw
      simp [Basis.span_apply])
  have hb (i : ι) : (b i : E) = w i := by simp [b, Basis.span_apply]
  simp [trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner T _ b, hb]

/-- Two finite orthonormal families {lean}`v` and {lean}`w` with the same span give the same sum of
diagonal entries $`\langle T x, x \rangle` of a linear map {lean}`T`. -/
theorem _root_.Orthonormal.sum_inner_apply_self_eq_of_span_eq {ι κ : Type*} [Fintype ι]
    [Fintype κ] {v : ι → E} {w : κ → E} (hv : Orthonormal 𝕜 v) (hw : Orthonormal 𝕜 w)
    (h : Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range w)) (T : E →ₗ[𝕜] E) :
    ∑ i, ⟪T (v i), v i⟫ = ∑ j, ⟪T (w j), w j⟫ := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range w)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range w)
  have hvw := (T.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner_of_span_eq hv
    h).symm.trans
    (T.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner_of_span_eq hw rfl)
  simpa [map_sum] using congrArg (starRingEnd 𝕜) hvw

/-- On a finite-dimensional space, the trace of {lean}`T` is the sum of the traces of its
compressions $`P_K \circ T \circ \iota_K` and $`P_{K^\perp} \circ T \circ \iota_{K^\perp}` to a
subspace {lean}`K` and to its orthogonal complement. -/
theorem trace_eq_trace_orthogonalProjectionOnto_comp_comp_subtype_add_orthogonal
    [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) :
    trace 𝕜 E T =
      trace 𝕜 K ((K.orthogonalProjectionOnto : E →ₗ[𝕜] K) ∘ₗ T ∘ₗ K.subtype) +
        trace 𝕜 Kᗮ ((Kᗮ.orthogonalProjectionOnto : E →ₗ[𝕜] Kᗮ) ∘ₗ T ∘ₗ Kᗮ.subtype) := by
  -- Conjugate by the splitting `K × Kᗮ ≃ E` and take the traces of the diagonal blocks.
  let e := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  rw [← trace_conj' T e.symm, trace_prod]
  congr 2 <;> ext <;>
    simp [e, K.prodEquivOfIsCompl_orthogonal_symm_apply, Submodule.coe_prodEquivOfIsCompl']

/-- A condition on the diagonal sums $`\sum_i \langle w_i, T w_i \rangle` of {lean}`T` along all
orthonormal families of {lean}`k` vectors is the same condition on the traces of the compressions of
{lean}`T` to all {lean}`k`-dimensional subspaces. -/
theorem forall_orthonormal_sum_inner_iff_forall_trace (T : E →ₗ[𝕜] E) {k : ℕ} (P : 𝕜 → Prop) :
    (∀ w : Fin k → E, Orthonormal 𝕜 w → P (∑ i, ⟪w i, T (w i)⟫)) ↔
      ∀ (W : Submodule 𝕜 E) [FiniteDimensional 𝕜 W], finrank 𝕜 W = k →
        P (trace 𝕜 W ((W.orthogonalProjectionOnto : E →ₗ[𝕜] W) ∘ₗ T ∘ₗ W.subtype)) := by
  refine ⟨fun h W _ hW ↦ ?_, fun h w hw ↦ ?_⟩
  · let b := (stdOrthonormalBasis 𝕜 W).reindex (finCongr hW)
    rw [trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner T W b]
    exact h _ (b.orthonormal.comp_linearIsometry W.subtypeₗᵢ)
  · -- Test the hypothesis on the span of `w`.
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range w)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range w)
    have := h _ ((finrank_span_eq_card hw.linearIndependent).trans (Fintype.card_fin k))
    rwa [trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner_of_span_eq T hw rfl] at this

/-- A condition on the real parts $`\sum_i \operatorname{re} \langle T w_i, w_i \rangle` of the
diagonal sums of {lean}`T` along all orthonormal families of {lean}`k` vectors is the same condition
on the real parts of the traces of the compressions of {lean}`T` to all {lean}`k`-dimensional
subspaces. -/
theorem forall_orthonormal_sum_re_inner_iff_forall_re_trace (T : E →ₗ[𝕜] E) {k : ℕ}
    (P : ℝ → Prop) :
    (∀ w : Fin k → E, Orthonormal 𝕜 w → P (∑ i, RCLike.re ⟪T (w i), w i⟫)) ↔
      ∀ (W : Submodule 𝕜 E) [FiniteDimensional 𝕜 W], finrank 𝕜 W = k →
        P (RCLike.re (trace 𝕜 W ((W.orthogonalProjectionOnto : E →ₗ[𝕜] W) ∘ₗ T ∘ₗ W.subtype))) := by
  have h (w : Fin k → E) :
      ∑ i, RCLike.re ⟪T (w i), w i⟫ = RCLike.re (∑ i, ⟪w i, T (w i)⟫) := by
    rw [map_sum]
    exact sum_congr rfl fun i _ ↦ inner_re_symm _ _
  simp only [h]
  exact T.forall_orthonormal_sum_inner_iff_forall_trace fun z ↦ P (RCLike.re z)

section NormalPart

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- Two-sided projection compression $`B \mapsto P_W B P_K` is self-adjoint for the Hilbert–Schmidt
trace pairing:
$`\operatorname{tr}(A^\dagger (P_W B P_K)) = \operatorname{tr}((P_W A P_K)^\dagger B)`. -/
theorem trace_adjoint_comp_starProjection_comp_comm (A B : E →ₗ[𝕜] F)
    (W : Submodule 𝕜 F) (K : Submodule 𝕜 E) :
    trace 𝕜 E
        (adjoint A ∘ₗ (W.starProjection.toLinearMap ∘ₗ B ∘ₗ K.starProjection.toLinearMap)) =
      trace 𝕜 E
        (adjoint (W.starProjection.toLinearMap ∘ₗ A ∘ₗ K.starProjection.toLinearMap) ∘ₗ B) := by
  calc trace 𝕜 E
          (adjoint A ∘ₗ (W.starProjection.toLinearMap ∘ₗ B ∘ₗ K.starProjection.toLinearMap))
      = trace 𝕜 E
          ((adjoint A ∘ₗ W.starProjection.toLinearMap ∘ₗ B) ∘ₗ K.starProjection.toLinearMap) := by
        simp only [comp_assoc]
    _ = trace 𝕜 E
          (K.starProjection.toLinearMap ∘ₗ (adjoint A ∘ₗ W.starProjection.toLinearMap ∘ₗ B)) :=
        trace_comp_comm' _ _
    _ = trace 𝕜 E
          (adjoint (W.starProjection.toLinearMap ∘ₗ A ∘ₗ K.starProjection.toLinearMap) ∘ₗ B) := by
        simp only [adjoint_comp, W.starProjection_isSymmetric.adjoint_eq,
          K.starProjection_isSymmetric.adjoint_eq, comp_assoc]

/-- The tangent part $`\Delta - P_W \Delta P_K` and the normal part $`P_W \Delta P_K` are orthogonal
for the Hilbert–Schmidt trace pairing:
$`\operatorname{tr}((\Delta - P_W \Delta P_K)^\dagger (P_W \Delta P_K)) = 0`. -/
theorem trace_adjoint_sub_starProjection_comp_eq_zero (Δ : E →ₗ[𝕜] F) (W : Submodule 𝕜 F)
    (K : Submodule 𝕜 E) :
    trace 𝕜 E
      (adjoint (Δ - W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap) ∘ₗ
        (W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap)) = 0 := by
  set Δ₂ : E →ₗ[𝕜] F := W.starProjection.toLinearMap ∘ₗ Δ ∘ₗ K.starProjection.toLinearMap
  have htr : trace 𝕜 E (adjoint Δ ∘ₗ Δ₂) = trace 𝕜 E (adjoint Δ₂ ∘ₗ Δ₂) := by
    calc trace 𝕜 E (adjoint Δ ∘ₗ Δ₂)
        = trace 𝕜 E (adjoint Δ ∘ₗ
            (W.starProjection.toLinearMap ∘ₗ Δ₂ ∘ₗ K.starProjection.toLinearMap)) := by
          dsimp only [Δ₂]
          rw [W.starProjection_comp_comp_starProjection_idem K Δ]
      _ = trace 𝕜 E (adjoint Δ₂ ∘ₗ Δ₂) :=
          trace_adjoint_comp_starProjection_comp_comm Δ Δ₂ W K
  rw [map_sub, sub_comp, map_sub, htr, sub_self]

/-- The canonical tangent part {lean}`Δ - Θ.normalPart Δ` and normal part {lean}`Θ.normalPart Δ` are
orthogonal for the Hilbert–Schmidt trace pairing:
$`\operatorname{tr}((\Delta - \operatorname{normalPart}(\Theta, \Delta))^\dagger (\operatorname{normalPart}(\Theta, \Delta))) = 0`.
-/
theorem trace_adjoint_sub_normalPart_comp_normalPart_eq_zero (Θ Δ : E →ₗ[𝕜] F) :
    trace 𝕜 E (adjoint (Δ - Θ.normalPart Δ) ∘ₗ Θ.normalPart Δ) = 0 := by
  rw [normalPart_def]
  exact Δ.trace_adjoint_sub_starProjection_comp_eq_zero (range Θ)ᗮ (ker Θ)

end NormalPart

end LinearMap
