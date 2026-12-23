/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Compress
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectrumOf
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral measure of a reduced restriction

Let $`A` be a self-adjoint partial linear map on a complex Hilbert space $`H` with spectral measure
$`P_A`, and let $`U` be a closed subspace of $`H` with orthogonal projection $`Q`. Then $`U` reduces
$`A` exactly when $`Q` commutes with every spectral projection $`P_A(B)`
({forward}`IsSelfAdjoint.isReducing_iff_forall_commute_spectralPVM_proj`). In that case the reduced
restriction $`A|_U` is self-adjoint ({name}`LinearPMap.IsReducing.isSelfAdjoint_restrict`), and its
spectral measure is the compression $`B \mapsto P_A(B)|_U` of $`P_A` to $`U`
({forward}`IsSelfAdjoint.spectralPVM_restrict`): the resolvent of $`A|_U` is the restriction of the
resolvent of $`A`, so the compression satisfies the resolvent formula of $`A|_U`, which
characterizes its spectral measure. Consequently the vector spectral measures of $`A|_U` are those
of $`A` ({forward}`IsSelfAdjoint.spectralPVM_restrict_diag`), and the spectrum of $`A|_U` is the
support of $`P_A` on $`U`: a real $`t` lies in it exactly when
$`P_A((t - \varepsilon, t + \varepsilon)) Q \ne 0` for every $`\varepsilon > 0`
({forward}`IsSelfAdjoint.ofReal_mem_spectrum_restrict_iff`), that is, when every interval around
$`t` is charged by the spectral measure of some vector of $`U`
({forward}`IsSelfAdjoint.spectrum_restrict_eq_image_spectrumOf`).

## Main results

* {forward}`IsSelfAdjoint.isReducing_iff_forall_commute_spectralPVM_proj`: $`U` reduces $`A` exactly
  when its orthogonal projection commutes with every spectral projection of $`A`.
* {forward}`IsSelfAdjoint.spectralPVM_restrict`: the spectral measure of $`A|_U` is the compression
  of $`P_A` to $`U`.
* {forward}`IsSelfAdjoint.spectralPVM_restrict_diag`: $`\mu^{A|_U}_u = \mu^A_u` for $`u \in U`.
* {forward}`IsSelfAdjoint.ofReal_mem_spectrum_restrict_iff`: $`t \in \sigma(A|_U)` exactly when
  $`P_A((t - \varepsilon, t + \varepsilon)) Q \ne 0` for every $`\varepsilon > 0`.
* {forward}`IsSelfAdjoint.spectrum_restrict_eq_image_spectrumOf`: $`\sigma(A|_U)` is the support of
  $`P_A` on the vectors of $`U`.

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, Graduate Studies in Mathematics 99,
  AMS 2009, Lemma 2.24 (reduction by a projection commuting with the resolvent), Theorem 3.7
  (uniqueness of the spectral measure) and Corollary 4.6.
-/

public section

noncomputable section

open TauCeti
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- *Reducing subspaces of a self-adjoint operator.* A subspace {lean}`U` with an orthogonal
projection reduces a self-adjoint partial linear map {lean}`A` exactly when its orthogonal
projection commutes with every spectral projection of {lean}`A`. -/
theorem _root_.IsSelfAdjoint.isReducing_iff_forall_commute_spectralPVM_proj
    (hA : IsSelfAdjoint A) (U : Submodule ℂ H) [U.HasOrthogonalProjection] :
    A.IsReducing U ↔ ∀ B hB, Commute ((A.spectralPVM hA).proj B hB) U.starProjection := by
  rw [isReducing_iff_intertwines_starProjection, hA.intertwines_iff_forall_commute_spectralPVM_proj]

variable {U : Submodule ℂ H} [CompleteSpace U]

/-- *The spectral measure of a reduced restriction.* If a closed subspace {lean}`U` reduces a
self-adjoint partial linear map {lean}`A`, the spectral measure of the reduced restriction $`A|_U`
is the compression $`B \mapsto P_A(B)|_U` of the spectral measure of {lean}`A` to {lean}`U`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_restrict (hA : IsSelfAdjoint A) (hR : A.IsReducing U) :
    (A.restrict hR.isInvariant.apply_mem).spectralPVM (hR.isSelfAdjoint_restrict hA) =
      (A.spectralPVM hA).compress U
        ((hA.isReducing_iff_forall_commute_spectralPVM_proj U).1 hR) := by
  symm
  refine ((hR.isSelfAdjoint_restrict hA).eq_spectralPVM_iff _).2 fun z hz u ↦ ?_
  have hzA : z ∈ A.continuousResolventSet := hA.mem_continuousResolventSet_of_im_ne_zero hz.ne'
  -- The resolvent of the reduced restriction is the restriction of the resolvent of `A`.
  rw [resolvent_eq_of_isResolventAt (hR.isResolventAt_restrict (isResolventAt_resolvent hzA)),
    ProjValMeasure.compress_diag, Submodule.coe_inner, ContinuousLinearMap.coe_restrict_apply]
  exact hA.inner_resolvent_apply_eq_integral hzA u

/-- The spectral projections of a reduced restriction $`A|_U` are the restrictions to {lean}`U` of
the spectral projections of {lean}`A`. -/
theorem _root_.IsSelfAdjoint.coe_spectralPVM_restrict_proj_apply (hA : IsSelfAdjoint A)
    (hR : A.IsReducing U) (B : Set ℝ) (hB : MeasurableSet B) (u : U) :
    (((A.restrict hR.isInvariant.apply_mem).spectralPVM (hR.isSelfAdjoint_restrict hA)).proj B hB
      u : H) = (A.spectralPVM hA).proj B hB u := by
  rw [hA.spectralPVM_restrict hR, ProjValMeasure.coe_compress_proj_apply]

/-- *Vector spectral measures of a reduced restriction.* For {lean}`u` in a closed subspace
{lean}`U` reducing a self-adjoint partial linear map {lean}`A`, the spectral measure of {lean}`u`
for the reduced restriction $`A|_U` is its spectral measure for {lean}`A`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_restrict_diag (hA : IsSelfAdjoint A)
    (hR : A.IsReducing U) (u : U) :
    ((A.restrict hR.isInvariant.apply_mem).spectralPVM (hR.isSelfAdjoint_restrict hA)).diag u =
      (A.spectralPVM hA).diag u := by
  rw [hA.spectralPVM_restrict hR, ProjValMeasure.compress_diag]

/-- *The spectrum of a reduced restriction.* If a closed subspace {lean}`U` with orthogonal
projection $`Q` reduces a self-adjoint partial linear map {lean}`A`, a real number {lean}`t` lies in
the spectrum of the reduced restriction $`A|_U` exactly when
$`P_A((t - \varepsilon, t + \varepsilon)) Q \ne 0` for every $`\varepsilon > 0`. -/
theorem _root_.IsSelfAdjoint.ofReal_mem_spectrum_restrict_iff (hA : IsSelfAdjoint A)
    (hR : A.IsReducing U) (t : ℝ) :
    (t : ℂ) ∈ (A.restrict hR.isInvariant.apply_mem).spectrum ↔
      ∀ ε > 0, (A.spectralPVM hA).proj (Set.Ioo (t - ε) (t + ε)) measurableSet_Ioo *
        U.starProjection ≠ 0 := by
  rw [(hR.isSelfAdjoint_restrict hA).ofReal_mem_spectrum_iff, hA.spectralPVM_restrict hR]
  simp only [ne_eq, ProjValMeasure.compress_proj_eq_zero_iff]

/-- *The spectrum of a reduced restriction is the support of the spectral measure on the subspace.*
If a closed subspace {lean}`U` reduces a self-adjoint partial linear map {lean}`A`, the spectrum of
the reduced restriction $`A|_U` consists of the real points $`t` every neighbourhood of which is
charged by the spectral measure $`\mu^A_f` of some $`f \in U`. -/
theorem _root_.IsSelfAdjoint.spectrum_restrict_eq_image_spectrumOf (hA : IsSelfAdjoint A)
    (hR : A.IsReducing U) :
    (A.restrict hR.isInvariant.apply_mem).spectrum =
      ((↑) : ℝ → ℂ) '' (A.spectralPVM hA).spectrumOf (· ∈ U) := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have him : z.im = 0 := (hR.isSelfAdjoint_restrict hA).spectrum_subset_im_eq_zero hz
    rw [← Complex.re_add_im z, him, Complex.ofReal_zero, zero_mul, add_zero] at hz ⊢
    exact ⟨z.re, ProjValMeasure.mem_spectrumOf_mem_iff_forall_Ioo.2
      ((hA.ofReal_mem_spectrum_restrict_iff hR z.re).1 hz), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact (hA.ofReal_mem_spectrum_restrict_iff hR t).2
      (ProjValMeasure.mem_spectrumOf_mem_iff_forall_Ioo.1 ht)

end LinearPMap
