/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectrumOf
import scripts.DocRoles

set_option doc.verso true

/-!
# The absolutely continuous spectrum of a projection-valued measure

Let $`P` be a projection-valued measure on a topological measurable space $`X`, for instance the
spectral measure of a self-adjoint operator on $`\mathbb{R}`, and let $`\nu` be a reference measure,
for instance Lebesgue measure. A vector $`f` is of absolutely continuous type when its diagonal
measure $`\mu_f = \operatorname{diag}_P(f)` is absolutely continuous with respect to $`\nu`. The
*absolutely continuous spectrum* $`\sigma_{\mathrm{ac}}(P)` is the support of $`P` on these vectors:
$`t \in \sigma_{\mathrm{ac}}(P)` when every neighbourhood of $`t` is charged by $`\mu_f` for some
$`f` of absolutely continuous type. For the spectral measure of a self-adjoint operator $`A` and
$`\nu` Lebesgue measure, this is expected to be the spectrum of the absolutely continuous part of
$`A`; that identification is not proved here.

No separability of the Hilbert space and no maximal spectral vector are assumed. The vectors of
absolutely continuous type need not be the range of a spectral projection, and the definition
quantifies over them directly.

## Main results

* {forward}`TauCeti.ProjValMeasure.acSpectrum`: the absolutely continuous spectrum, an instance of
  {name}`TauCeti.ProjValMeasure.spectrumOf`. Its closedness, emptiness criterion and neighbourhood
  basis tests are the general {name}`TauCeti.ProjValMeasure.isClosed_spectrumOf`,
  {name}`TauCeti.ProjValMeasure.spectrumOf_eq_empty_iff`, {name}`Filter.HasBasis.mem_spectrumOf_iff`
  and {name}`TauCeti.ProjValMeasure.mem_spectrumOf_iff_forall_Ioo`.
* {forward}`TauCeti.ProjValMeasure.mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv`: for
  $`\sigma`-finite $`\nu`, $`t \in \sigma_{\mathrm{ac}}(P)` exactly when every neighbourhood of $`t`
  carries absolutely continuous mass $`\frac{d\mu_f}{d\nu}\,\nu` of some vector $`f`.
* {forward}`TauCeti.ProjValMeasure.mem_acSpectrum_iff_exists_mem_support` and
  {forward}`TauCeti.ProjValMeasure.mem_acSpectrum_iff_exists_mem_support_withDensity_rnDeriv`: on a
  first countable $`T_1` opens-measurable space a single vector witnesses membership; if moreover
  $`\nu` is $`\sigma`-finite, $`\sigma_{\mathrm{ac}}(P)` is the union of the supports of the
  absolutely continuous parts of the diagonal measures.
* {forward}`TauCeti.ProjValMeasure.perfect_acSpectrum`: on a hereditarily Lindelöf space, if $`\nu`
  has zero singleton masses, $`\sigma_{\mathrm{ac}}(P)` is closed with no isolated points.
* {forward}`TauCeti.ProjValMeasure.subset_acSpectrum_iff_of_isOpen`,
  {forward}`TauCeti.ProjValMeasure.disjoint_acSpectrum_iff_of_isOpen` and
  {forward}`TauCeti.ProjValMeasure.Icc_subset_acSpectrum_iff`: for $`\sigma`-finite $`\nu`, criteria
  for an open set or a closed interval to lie in, or (on a hereditarily Lindelöf space) to avoid,
  $`\sigma_{\mathrm{ac}}(P)` in terms of the absolutely continuous parts of the diagonal measures.

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, Lemma 3.15 and (3.85).
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_,
  Section VII.2.
-/

public section

open MeasureTheory Measure Filter Set Function Topology
open scoped ENNReal

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The *absolutely continuous spectrum* of a projection-valued measure {lean}`P` relative to a
reference measure {lean}`ν`: the points $`t` every neighbourhood of which is charged by the diagonal
measure {lean}`P.diag` applied to $`f` of some vector $`f` whose diagonal measure is absolutely
continuous with respect to {lean}`ν`. -/
abbrev acSpectrum (P : ProjValMeasure X H) (ν : Measure X) : Set X :=
  P.spectrumOf fun f ↦ P.diag f ≪ ν

variable {P : ProjValMeasure X H} {ν : Measure X} {t : X}

/-! ### Absolutely continuous parts -/

/-- The support of the absolutely continuous part of any diagonal measure lies in the absolutely
continuous spectrum. -/
theorem support_withDensity_rnDeriv_diag_subset_acSpectrum (f : H) :
    (ν.withDensity ((P.diag f).rnDeriv ν)).support ⊆ P.acSpectrum ν := by
  obtain ⟨g, hg⟩ := P.exists_diag_eq_withDensity_rnDeriv ν f
  rw [← hg]
  exact support_diag_subset_spectrumOf (hg ▸ withDensity_absolutelyContinuous _ _)

/-- For $`\sigma`-finite {lean}`ν`, a point lies in the absolutely continuous spectrum exactly when
every neighbourhood of it carries absolutely continuous mass of some diagonal measure. -/
theorem mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv [SigmaFinite ν] :
    t ∈ P.acSpectrum ν ↔
      ∀ U ∈ 𝓝 t, ∃ f : H, 0 < ν.withDensity ((P.diag f).rnDeriv ν) U := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ mem_spectrumOf_iff.2 fun U hU ↦ ?_⟩
  · obtain ⟨f, hf, hpos⟩ := mem_spectrumOf_iff.1 h U hU
    exact ⟨f, by rwa [Measure.withDensity_rnDeriv_eq _ _ hf]⟩
  · obtain ⟨f, hpos⟩ := h U hU
    obtain ⟨g, hg⟩ := P.exists_diag_eq_withDensity_rnDeriv ν f
    exact ⟨g, hg ▸ withDensity_absolutelyContinuous _ _, hg ▸ hpos⟩

/-! ### Perfectness and interval criteria -/

/-- On a hereditarily Lindelöf space, if the reference measure has zero singleton masses, the
absolutely continuous spectrum is a perfect set: it is closed and has no isolated points. -/
theorem perfect_acSpectrum [HereditarilyLindelofSpace X] [NullSingletonClass ν] :
    Perfect (P.acSpectrum ν) :=
  perfect_spectrumOf fun _ hf x ↦ hf (measure_singleton x)

/-- For $`\sigma`-finite {lean}`ν`, an open set lies in the absolutely continuous spectrum exactly
when each of its nonempty open subsets carries absolutely continuous mass of some diagonal measure.
-/
theorem subset_acSpectrum_iff_of_isOpen [SigmaFinite ν] {U : Set X} (hU : IsOpen U) :
    U ⊆ P.acSpectrum ν ↔ ∀ J : Set X, IsOpen J → J.Nonempty → J ⊆ U →
      ∃ f : H, 0 < ν.withDensity ((P.diag f).rnDeriv ν) J := by
  refine ⟨fun h J hJ ⟨s, hs⟩ hJU ↦ ?_, fun h t htU ↦ ?_⟩
  · exact mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv.1 (h (hJU hs)) J (hJ.mem_nhds hs)
  · refine mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv.2 fun W hW ↦ ?_
    obtain ⟨f, hf⟩ := h (interior W ∩ U) (isOpen_interior.inter hU)
      ⟨t, mem_interior_iff_mem_nhds.2 hW, htU⟩ inter_subset_right
    exact ⟨f, hf.trans_le (measure_mono (inter_subset_left.trans interior_subset))⟩

/-- On a hereditarily Lindelöf space, for $`\sigma`-finite {lean}`ν`, an open set avoids the
absolutely continuous spectrum exactly when it carries no absolutely continuous mass of any diagonal
measure. -/
theorem disjoint_acSpectrum_iff_of_isOpen [HereditarilyLindelofSpace X] [SigmaFinite ν]
    {U : Set X} (hU : IsOpen U) :
    Disjoint (P.acSpectrum ν) U ↔ ∀ f : H, ν.withDensity ((P.diag f).rnDeriv ν) U = 0 := by
  refine ⟨fun h f ↦ ?_, fun h ↦ disjoint_left.2 fun t ht htU ↦ ?_⟩
  · by_contra hf
    obtain ⟨y, hyU, hy⟩ := nonempty_inter_support_of_pos (pos_iff_ne_zero.2 hf)
    exact disjoint_left.1 h (support_withDensity_rnDeriv_diag_subset_acSpectrum f hy) hyU
  · obtain ⟨f, hf⟩ :=
      mem_acSpectrum_iff_forall_exists_withDensity_rnDeriv.1 ht U (hU.mem_nhds htU)
    exact hf.ne' (h f)

/-! ### A single witnessing vector -/

section SingleVector

variable [OpensMeasurableSpace X]

/-- On a first countable $`T_1` opens-measurable space a single vector witnesses membership in the
absolutely continuous spectrum: $`t \in \sigma_{\mathrm{ac}}(P)` exactly when {lean}`t` lies in the
support of {lean}`P.diag` applied to $`f` for some $`f` whose diagonal measure is absolutely
continuous. -/
theorem mem_acSpectrum_iff_exists_mem_support [FirstCountableTopology X] [T1Space X] :
    t ∈ P.acSpectrum ν ↔ ∃ f : H, P.diag f ≪ ν ∧ t ∈ (P.diag f).support :=
  mem_spectrumOf_iff_exists_mem_support fun _ _ hg hf ↦ hf.trans (absolutelyContinuous_sum_left hg)

/-- On a first countable $`T_1` opens-measurable space, for $`\sigma`-finite {lean}`ν`,
$`t \in \sigma_{\mathrm{ac}}(P)` exactly when {lean}`t` lies in the support of the absolutely
continuous part $`\frac{d\mu_f}{d\nu}\,\nu` of a single diagonal measure. -/
theorem mem_acSpectrum_iff_exists_mem_support_withDensity_rnDeriv [FirstCountableTopology X]
    [T1Space X] [SigmaFinite ν] :
    t ∈ P.acSpectrum ν ↔ ∃ f : H, t ∈ (ν.withDensity ((P.diag f).rnDeriv ν)).support := by
  refine ⟨fun ht ↦ ?_, fun ⟨f, hf⟩ ↦ support_withDensity_rnDeriv_diag_subset_acSpectrum f hf⟩
  obtain ⟨f, hf, hft⟩ := mem_acSpectrum_iff_exists_mem_support.1 ht
  exact ⟨f, by rwa [Measure.withDensity_rnDeriv_eq _ _ hf]⟩

end SingleVector

/-! ### Spectral measures on the real line -/

section Real

variable {P : ProjValMeasure ℝ H} {ν : Measure ℝ}

/-- The interval criterion: for $`\sigma`-finite {lean}`ν` and $`a < b`, the closed interval
$`[a, b]` lies in the absolutely continuous spectrum exactly when every nonempty open subset of
$`(a, b)` carries absolutely continuous mass of some diagonal measure. -/
theorem Icc_subset_acSpectrum_iff [SigmaFinite ν] {a b : ℝ} (hab : a < b) :
    Icc a b ⊆ P.acSpectrum ν ↔ ∀ J : Set ℝ, IsOpen J → J.Nonempty → J ⊆ Ioo a b →
      ∃ f : H, 0 < ν.withDensity ((P.diag f).rnDeriv ν) J := by
  rw [← subset_acSpectrum_iff_of_isOpen isOpen_Ioo, ← closure_Ioo hab.ne,
    (isClosed_spectrumOf P _).closure_subset_iff]

end Real

end ProjValMeasure
end TauCeti
