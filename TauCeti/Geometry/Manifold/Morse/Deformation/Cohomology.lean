/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import TauCeti.Geometry.Manifold.Morse.Deformation.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative cohomology of bands with regular collars

Let $`f` be a smooth real function on a boundaryless finite-dimensional manifold $`M`, and let
$`a \le b` be such that the band $`f^{-1}[a, b]` is compact and contains no critical point of $`f`.
The sublevel $`\{f \le a\}` is a strong deformation retract of $`\{f \le b\}`
({name}`TauCeti.exists_sublevelDeformation`), so the relative singular cohomology of the sublevel
pair $`(\{f \le b\}, \{f \le a\})` vanishes in every degree, with arbitrary coefficients
({forward}`TauCeti.isZero_singularCohomology_sublevelPair_of_mfderiv_ne_zero`).

Consequently, regular collars can be cut off a band. If $`a \le s \le t \le b` and the bands
$`f^{-1}[a, s]` and $`f^{-1}[t, b]` are compact and free of critical points, the long exact
sequences of the triples $`\{f \le a\} \subseteq \{f \le t\} \subseteq \{f \le b\}` and
$`\{f \le a\} \subseteq \{f \le s\} \subseteq \{f \le t\}` identify the relative cohomology of
$`(\{f \le b\}, \{f \le a\})` with that of $`(\{f \le t\}, \{f \le s\})`, both by restriction to
$`(\{f \le t\}, \{f \le a\})` ({forward}`TauCeti.singularCohomologySublevelPairIsoOfCollars`,
{forward}`TauCeti.singularCohomologySublevelPairIsoOfCollars_hom_comp_singularCohomologyMap_totalToOuter`).
In particular a compact band $`f^{-1}[a, b]` around an isolated critical value $`c` can be narrowed
to any $`f^{-1}[c - \varepsilon, c + \varepsilon]` inside it
({forward}`TauCeti.singularCohomologySublevelPairIsoSymmetricBand`), which is where the relative
cohomology across a critical level is computed, for instance from the attachment of the negative
disc bundles of Morse–Bott critical submanifolds. These are the cohomology forms of
{name}`TauCeti.isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero`,
{name}`TauCeti.singularHomologySublevelPairIsoOfCollars` and
{name}`TauCeti.singularHomologySublevelPairIsoSymmetricBand`.

## Main results

* {forward}`TauCeti.isZero_singularCohomology_sublevelPair_of_mfderiv_ne_zero`: a compact band
  without critical points carries no relative cohomology.
* {forward}`TauCeti.singularCohomologySublevelPairIsoOfCollars`: regular collars can be cut off a
  band without changing the relative cohomology of the sublevel pair.
* {forward}`TauCeti.singularCohomologySublevelPairIsoSymmetricBand`: in particular a compact band
  around an isolated critical value $`c` can be narrowed to any
  $`f^{-1}[c - \varepsilon, c + \varepsilon]` inside it.
-/

public section

noncomputable section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {a b s t : ℝ}
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (k : Type*) [Ring k]
  [Linear k C] (N : C)

/-- *A band without critical points carries no relative cohomology.* If the band $`f^{-1}[a, b]` is
compact and contains no critical point of the smooth function {lean}`f`, the relative singular
cohomology of the sublevel pair $`(\{f \le b\}, \{f \le a\})` vanishes in every degree, with
arbitrary coefficients. This is the cohomology form of
{name}`TauCeti.isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero`. -/
theorem isZero_singularCohomology_sublevelPair_of_mfderiv_ne_zero (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) (n : ℕ) :
    IsZero ((sublevelPair f hab).singularCohomology R k N n) := by
  obtain ⟨r, -, ⟨G⟩⟩ := exists_sublevelDeformation hf hab hcompact hreg
  have e : sublevelInclusion f a b hab = .inclusion (sublevel_mono f hab) := by ext; simp
  rw [e] at G
  exact TopPair.isZero_singularCohomology_ofInclusion_of_homotopyRel (X := TopCat.of M)
    (sublevel_mono f hab) r G R k N n

/-- *Removing regular collars from a band, in cohomology.* If the bands $`f^{-1}[a, s]` and
$`f^{-1}[t, b]` are compact and contain no critical points, then the relative cohomology of
$`(\{f \le b\}, \{f \le a\})` is that of $`(\{f \le t\}, \{f \le s\})`, with arbitrary coefficients:
both are identified with the relative cohomology of $`(\{f \le t\}, \{f \le a\})` by restriction,
through the long exact sequences of the triples
$`\{f \le a\} \subseteq \{f \le t\} \subseteq \{f \le b\}` and
$`\{f \le a\} \subseteq \{f \le s\} \subseteq \{f \le t\}`. This is the cohomology form of
{name}`TauCeti.singularHomologySublevelPairIsoOfCollars`. -/
def singularCohomologySublevelPairIsoOfCollars (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hcompact₁ : IsCompact (f ⁻¹' Icc a s))
    (hcompact₂ : IsCompact (f ⁻¹' Icc t b))
    (hreg₁ : ∀ x, a ≤ f x → f x ≤ s → mfderiv I 𝓘(ℝ) f x ≠ 0)
    (hreg₂ : ∀ x, t ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) (n : ℕ) :
    (sublevelPair f (has.trans (hst.trans htb))).singularCohomology R k N n ≅
      (sublevelPair f hst).singularCohomology R k N n :=
  have h₁ :=
    isZero_singularCohomology_sublevelPair_of_mfderiv_ne_zero R k N hf has hcompact₁ hreg₁
  have h₂ :=
    isZero_singularCohomology_sublevelPair_of_mfderiv_ne_zero R k N hf htb hcompact₂ hreg₂
  @asIso _ _ _ _ _ ((TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f (has.trans hst))
      (sublevel_mono f htb)).isIso_singularCohomologyMap_innerToTotal_of_isZero R k N n (h₂ n)
        (h₂ (n + 1))) ≪≫
    (@asIso _ _ _ _ _ ((TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f has)
      (sublevel_mono f hst)).isIso_singularCohomologyMap_totalToOuter_of_isZero R k N n (h₁ n)
        fun m _ ↦ h₁ m)).symm

/-- The identification {name}`TauCeti.singularCohomologySublevelPairIsoOfCollars` of
$`H^n(\{f \le b\}, \{f \le a\})` with $`H^n(\{f \le t\}, \{f \le s\})` is induced by inclusions of
pairs: followed by the restriction along
$`(\{f \le t\}, \{f \le a\}) \to (\{f \le t\}, \{f \le s\})`, it is the restriction along
$`(\{f \le t\}, \{f \le a\}) \to (\{f \le b\}, \{f \le a\})`. -/
@[reassoc]
lemma singularCohomologySublevelPairIsoOfCollars_hom_comp_singularCohomologyMap_totalToOuter
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hcompact₁ : IsCompact (f ⁻¹' Icc a s)) (hcompact₂ : IsCompact (f ⁻¹' Icc t b))
    (hreg₁ : ∀ x, a ≤ f x → f x ≤ s → mfderiv I 𝓘(ℝ) f x ≠ 0)
    (hreg₂ : ∀ x, t ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) (n : ℕ) :
    (singularCohomologySublevelPairIsoOfCollars R k N hf has hst htb hcompact₁ hcompact₂ hreg₁
        hreg₂ n).hom ≫
      TopPair.singularCohomologyMap (R := R) (k := k) (M := N) (TopTriple.totalToOuter.app
        (TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f has) (sublevel_mono f hst)))
        n =
      TopPair.singularCohomologyMap (R := R) (k := k) (M := N) (TopTriple.innerToTotal.app
        (TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f (has.trans hst))
          (sublevel_mono f htb))) n := by
  simp [singularCohomologySublevelPairIsoOfCollars]

/-- *Narrowing a band around an isolated critical value, in cohomology.* Let $`a < c < b`, with the
band $`f^{-1}[a, b]` compact and every critical point of {lean}`f` in it on the level {lean}`c`. For
$`0 < \varepsilon \le \min (c - a) (b - c)`, $`H^n(\{f \le b\}, \{f \le a\})` is identified with
$`H^n(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})` by cutting off the regular collars
$`f^{-1}[a, c - \varepsilon]` and $`f^{-1}[c + \varepsilon, b]`
({forward}`TauCeti.singularCohomologySublevelPairIsoSymmetricBand_def`). This is the cohomology form
of {name}`TauCeti.singularHomologySublevelPairIsoSymmetricBand`. -/
def singularCohomologySublevelPairIsoSymmetricBand (hf : ContMDiff I 𝓘(ℝ) ∞ f) {c ε : ℝ}
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c)
    (hε : 0 < ε) (hεδ : ε ≤ min (c - a) (b - c)) (n : ℕ) :
    (sublevelPair f (hac.trans hcb).le).singularCohomology R k N n ≅
      (sublevelPair f (a := c - ε) (b := c + ε) (by linarith)).singularCohomology R k N n :=
  have ha : a ≤ c - ε := by linarith [hεδ.trans (min_le_left _ _)]
  have hb : c + ε ≤ b := by linarith [hεδ.trans (min_le_right _ _)]
  -- The collars below `c - ε` and above `c + ε` are compact and hold no critical point.
  singularCohomologySublevelPairIsoOfCollars R k N hf ha (by linarith) hb
    (isCompact_preimage_Icc_of_subset hf.continuous hcompact le_rfl (by linarith))
    (isCompact_preimage_Icc_of_subset hf.continuous hcompact (by linarith) le_rfl)
    (mfderiv_ne_zero_of_notMem_Icc hcrit le_rfl (by linarith) fun h ↦ by linarith [h.2])
    (mfderiv_ne_zero_of_notMem_Icc hcrit (by linarith) le_rfl fun h ↦ by linarith [h.1]) n

/-- The narrowed-band identification {name}`TauCeti.singularCohomologySublevelPairIsoSymmetricBand`
cuts off the regular collars $`f^{-1}[a, c - \varepsilon]` and $`f^{-1}[c + \varepsilon, b]` by
{name}`TauCeti.singularCohomologySublevelPairIsoOfCollars`, so its compatibility lemma
{name}`TauCeti.singularCohomologySublevelPairIsoOfCollars_hom_comp_singularCohomologyMap_totalToOuter`
applies. -/
lemma singularCohomologySublevelPairIsoSymmetricBand_def (hf : ContMDiff I 𝓘(ℝ) ∞ f) {c ε : ℝ}
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c)
    (hε : 0 < ε) (hεδ : ε ≤ min (c - a) (b - c)) (n : ℕ) :
    singularCohomologySublevelPairIsoSymmetricBand R k N hf hac hcb hcompact hcrit hε hεδ n =
      singularCohomologySublevelPairIsoOfCollars R k N hf (le_sub_comm.1 (hεδ.trans
          (min_le_left _ _))) (by linarith) (le_sub_iff_add_le'.1 (hεδ.trans (min_le_right _ _)))
        (isCompact_preimage_Icc_of_subset hf.continuous hcompact le_rfl (by linarith))
        (isCompact_preimage_Icc_of_subset hf.continuous hcompact (by linarith) le_rfl)
        (mfderiv_ne_zero_of_notMem_Icc hcrit le_rfl (by linarith) fun h ↦ by linarith [h.2])
        (mfderiv_ne_zero_of_notMem_Icc hcrit (by linarith) le_rfl fun h ↦ by linarith [h.1]) n :=
  (rfl)

end TauCeti
