/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.PreAdicSpace
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.WittVector.Window.Localization

import TauCeti.RingTheory.WittVector.IntervalRing.StronglyNoetherian
import scripts.DocRoles

set_option doc.verso true

/-!
# Windows of $`\mathcal{Y}` are the affinoid spectra $`\operatorname{Spa}(B^I, B^{I,+})`

Let $`O` be the ring of integers of a valuation $`v \colon K \to \mathbb{R}_{\ge 0}` on a field
$`K`, perfect of characteristic $`p`, and let $`\varpi \in O` be a pseudouniformiser,
$`0 < v(\varpi) < 1`; for instance $`O = \mathcal{O}_F` for a perfect nonarchimedean field $`F` of
characteristic $`p`, so that $`\mathbb{W} O = A_{\mathrm{inf}}`. Give $`\mathbb{W} O` its
$`(p, [\varpi])`-adic topology. For nonnegative rationals $`q = a / b \ne 0` and $`q' = a' / b'` in
lowest terms, the window $`W = \{v \in \mathcal{Y} : q \le \kappa(v) \le q'\}` of the
Fargues–Fontaine curve is a rational subset of $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`,
and this file identifies the pre-adic space it carries with the affinoid pre-adic space of the
interval ring $`B^I`, for the radii $`\rho_1 = v(\varpi)^{1 / q}` and
$`\rho_2 = v(\varpi)^{1 / q'}`:

```
W ≅ Spa(B^I, B^{I,+}).
```

The Frobenius windows $`U_n` and $`V_n` are the windows $`q = p^n`, $`q' = c p^n` and
$`q = c p^n`, $`q' = p^{n + 1}`, with $`c = (p + 1) / 2`.

* The window is the rational subset $`R(T/s)` presented by $`T = \{[\varpi]^{b + b'}, p^{a + a'}\}`
  and $`s = p^a [\varpi]^{b'}` ({name}`TauCeti.WittVector.windowNumerators`,
  {name}`TauCeti.WittVector.windowDenominator`): over $`s`, the two numerators give the fractions
  $`[\varpi]^b / p^a` and $`p^{a'} / [\varpi]^{b'}`, which are at most $`1` exactly on the window.
  Hence the open embedding
  $`j \colon \operatorname{Spa}(\mathbb{W} O\langle T/s\rangle, A_U^+) \to \operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`
  induced by the rational localisation has image $`W`.
* Wedhorn's Remark 8.8 ({name}`TauCeti.ValuationSpectrum.presentationLimitPreAdicSpaceLocIso`)
  identifies the restriction of $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` along $`j` with
  $`\operatorname{Spa}(\mathbb{W} O\langle T/s\rangle, A_U^+)`.
* The isomorphism $`\mathbb{W} O\langle T/s\rangle \simeq_{+*} B^I` of complete topological rings
  ({name}`TauCeti.WittVector.completionLocRingEquivIntervalRing`) carries $`A_U^+` onto
  $`B^{I,+}` ({name}`TauCeti.WittVector.map_completedPlusSubring_windowNumerators`), so it is an
  isomorphism of Huber pairs and induces an isomorphism of pre-adic spaces
  ({name}`TauCeti.ValuationSpectrum.presentationLimitPreAdicSpaceComapIso`). Neither step needs a
  sheaf condition.

The pair of definition of $`B^I` used to form its pre-adic space is arbitrary; any one of them gives
the same space up to this isomorphism.

Sheafiness transfers along the isomorphism. The interval ring $`B^I` is strongly noetherian
({name}`TauCeti.WittVector.isStronglyNoetherian_intervalRing`, Kedlaya's Theorem 4.10), so by
Wedhorn's Theorem 8.28(b) the pair $`(B^I, B^{I,+})` is sheafy and, by Wedhorn's Corollary 8.35,
$`B^I` is stably sheafy. Hence the window is an adic space, and the structure presheaf
$`\mathcal{O}_{\mathcal{Y}}` of $`\mathcal{Y}` is a sheaf on every open of $`\mathcal{Y}` contained
in the window. The sheaf property of $`\mathcal{Y}`, and so of the Fargues–Fontaine curve
$`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}`, is assembled from these charts.

## Main results

* {forward}`TauCeti.FarguesFontaine.rationalSubset_windowNumerators` : the window
  $`\{q \le \kappa \le q'\}` is the rational subset $`R(T/s)`.
* {forward}`TauCeti.FarguesFontaine.range_spaComapLoc_windowNumerators` : the open embedding
  $`j \colon \operatorname{Spa}(\mathbb{W} O\langle T/s\rangle, A_U^+) \to \operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`
  has image the window.
* {forward}`TauCeti.FarguesFontaine.spaYInclusion_mem_range_spaComapLocHom` : a point of
  $`\mathcal{Y}` in the window lies in the image of $`j`.
* {forward}`TauCeti.FarguesFontaine.windowPreAdicSpaceIso` : the restriction of
  $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` along $`j` is isomorphic in
  $`\mathcal{V}^{\mathrm{pre}}` to $`\operatorname{Spa}(B^I, B^{I,+})`; on points it is pullback
  along $`B^I \simeq_{+*} \mathbb{W} O\langle T/s\rangle`
  ({forward (full := TauCeti.FarguesFontaine.windowPreAdicSpaceIso_hom_base_apply)}`windowPreAdicSpaceIso_hom_base_apply`).
* {forward}`TauCeti.WittVector.isStablySheafyRing_intervalRing` : the interval ring $`B^I` is stably
  sheafy.
* {forward}`TauCeti.FarguesFontaine.isAdic_spaPreAdicSpace_restrict_windowNumerators` : the
  restriction of $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` along $`j` is an adic space.
* {forward}`TauCeti.FarguesFontaine.isSheafy_spaYPreAdicSpace_restrict` : the restriction of
  $`\mathcal{Y}` to any open inside the window is sheafy.

## References

* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, lecture notes, Arizona Winter School 2017,
  §3.1, for the interval rings $`B^I` and the windows.
* K. S. Kedlaya, _Noetherian properties of Fargues–Fontaine curves_, IMRN 2016, no. 8,
  2544–2567; arXiv:1410.5160v3, Theorem 4.10, for the strong noetherianness of $`B^I`.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Remark 8.8, Definition
  8.22, Theorem 8.28(b) and Corollary 8.35.
-/

public noncomputable section

universe u w

namespace TauCeti.FarguesFontaine

open scoped NNReal
open _root_.WittVector TauCeti.Huber TauCeti.Localization TauCeti.ValuationSpectrum
  TauCeti.WittVector
open _root_.CategoryTheory _root_.TopologicalSpace Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### The window as a rational subset -/

section Rational

variable {R : Type u} [CommRing R] [TopologicalSpace (WittVector p R)] {ϖ : R} {q q' : ℚ≥0}

/-- *The window $`\{v \in \mathcal{Y} : q \le \kappa(v) \le q'\}` is the rational subset $`R(T/s)`*,
for $`q \ne 0`, where $`T = \{[\varpi]^{b + b'}, p^{a + a'}\}` and $`s = p^a [\varpi]^{b'}` for
$`q = a / b` and $`q' = a' / b'` in lowest terms. Off the support of $`s`, the inequalities
$`v([\varpi]^{b + b'}) \le v(s)` and $`v(p^{a + a'}) \le v(s)` are the radius bounds
$`v([\varpi])^b \le v(p)^a` and $`v(p)^{a'} \le v([\varpi])^{b'}`. -/
theorem rationalSubset_windowNumerators (hq : q ≠ 0) :
    rationalSubset (⊤ : Subring (WittVector p R)) (windowNumerators p ϖ q q')
        (windowDenominator p ϖ q q') =
      {v | v ∈ spaY p ϖ ∧ IsRadiusLowerBound p ϖ q v ∧ IsRadiusUpperBound p ϖ q' v} := by
  ext v
  let _ := v.toValuativeRel
  have ha := NNRat.num_ne_zero.mpr hq
  -- a positive power of `x` has positive valuation exactly when `x` is off the support
  have hpos {x : WittVector p R} {k : ℕ} (hk : k ≠ 0) : 0 <ᵥ x ^ k ↔ x ∉ v.supp := by
    rw [← ValuativeRel.not_vle, vle_pow_zero_iff v x hk, mem_supp_iff]
  -- `s = p ^ a [ϖ] ^ b'` has positive valuation exactly when both factors do
  have hs : 0 <ᵥ windowDenominator p ϖ q q' ↔
      0 <ᵥ (p : WittVector p R) ^ q.num ∧ 0 <ᵥ teichmuller p ϖ ^ q'.den := by
    rw [windowDenominator_def, ← not_iff_not, ValuativeRel.not_vlt, not_and_or,
      ValuativeRel.not_vlt, ValuativeRel.not_vlt, ← mem_supp_iff, ← mem_supp_iff, ← mem_supp_iff]
    exact Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance
  rw [mem_rationalSubset_iff]
  simp only [Set.mem_ofPred_eq]
  rw [mem_spaY_iff,
    isRadiusLowerBound_iff_of_eq_div q.den_ne_zero (NNRat.num_div_den q).symm,
    isRadiusUpperBound_iff_of_eq_div q'.den_ne_zero (NNRat.num_div_den q').symm,
    ValuativeRel.not_vle, hs, hpos ha, hpos q'.den_ne_zero]
  simp only [mem_windowNumerators_iff, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨hv, ⟨h₁, h₂⟩, hp, hϖ⟩ ↦ ⟨⟨hv, hp, hϖ⟩, ?_, ?_⟩,
    fun ⟨⟨hv, hp, hϖ⟩, h₁, h₂⟩ ↦ ⟨hv, ⟨?_, ?_⟩, hp, hϖ⟩⟩
  · rwa [pow_add, windowDenominator_def,
      ValuativeRel.mul_vle_mul_iff_left ((hpos q'.den_ne_zero).mpr hϖ)] at h₁
  · rwa [pow_add, windowDenominator_def,
      ValuativeRel.mul_vle_mul_iff_right ((hpos ha).mpr hp)] at h₂
  · rwa [pow_add, windowDenominator_def,
      ValuativeRel.mul_vle_mul_iff_left ((hpos q'.den_ne_zero).mpr hϖ)]
  · rwa [pow_add, windowDenominator_def,
      ValuativeRel.mul_vle_mul_iff_right ((hpos ha).mpr hp)]

/-- *The rational localisation at the window has image the window*: for $`q \ne 0`, the open
embedding
$`j \colon \operatorname{Spa}(\mathbb{W} R\langle T/s\rangle, A_U^+) \to \operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`
induced by the structure map has image $`\{v \in \mathcal{Y} : q \le \kappa(v) \le q'\}`. -/
theorem range_spaComapLoc_windowNumerators [IsTopologicalRing (WittVector p R)]
    (P : PairOfDefinition (WittVector p R)) (S : Type u) [CommRing S] [Algebra (WittVector p R) S]
    [IsLocalization.Away (windowDenominator p ϖ q q') S]
    (hden : P.HasDenominatorPower (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') S)
    (hq : q ≠ 0) :
    letI := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') S hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ S hden
    letI := P.isTopologicalRing_locUniformSpace _ _ S hden
    Set.range (spaComapLoc P ⊤ (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') S hden) =
      Subtype.val ⁻¹'
        {v | v ∈ spaY p ϖ ∧ IsRadiusLowerBound p ϖ q v ∧ IsRadiusUpperBound p ϖ q' v} := by
  rw [range_spaComapLoc P ⊤ le_top, ← rationalSubset_windowNumerators hq]
  exact Set.ext fun _ ↦ mem_spaBasicOpen

/-- *Points of $`\mathcal{Y}` in the window lie in the image of $`j`*: for $`q \ne 0`, a point of
$`\mathcal{Y}` with $`q \le \kappa \le q'` lies in the image of the open embedding
$`j \colon \operatorname{Spa}(\mathbb{W} R\langle T/s\rangle, A_U^+) \to \operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`
({name}`range_spaComapLoc_windowNumerators`). -/
theorem spaYInclusion_mem_range_spaComapLocHom [IsTopologicalRing (WittVector p R)]
    (P : PairOfDefinition (WittVector p R)) (S : Type u) [CommRing S] [Algebra (WittVector p R) S]
    [IsLocalization.Away (windowDenominator p ϖ q q') S]
    (hden : P.HasDenominatorPower (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') S)
    (hq : q ≠ 0) {x : spaY p ϖ}
    (hx : IsRadiusLowerBound p ϖ q x.val ∧ IsRadiusUpperBound p ϖ q' x.val) :
    letI := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') S hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ S hden
    letI := P.isTopologicalRing_locUniformSpace _ _ S hden
    spaYInclusion p ϖ x ∈ Set.range (spaComapLocHom P ⊤ (windowNumerators p ϖ q q')
      (windowDenominator p ϖ q q') S hden) := by
  rw [coe_spaComapLocHom, range_spaComapLoc_windowNumerators P S hden hq, Set.mem_preimage,
    spaYInclusion_apply_val]
  exact ⟨x.property, hx⟩

end Rational

/-! ### Stable sheafiness of the interval rings -/

section IntervalRing

variable {O : Type u} [CommRing O] {ϖ : O} {K : Type*} [Field K] [Algebra O K]
  {v : Valuation K ℝ≥0} [CharP O p] [PerfectRing O p]

variable (p) in
/-- *The interval ring $`B^I` is stably sheafy* for all radii $`0 < \rho_1 \le \rho_2 < 1`: every
complete Hausdorff Huber ring topologically of finite type over $`B^I` is sheafy. The ring $`B^I` is
a complete Hausdorff Tate ring that is strongly noetherian by Kedlaya's Theorem 4.10
({name}`TauCeti.WittVector.isStronglyNoetherian_intervalRing`), so this is Wedhorn's Corollary 8.35
({name}`TauCeti.Huber.isStablySheafyRing_of_isStronglyNoetherian`). In particular $`B^I` is sheafy
({name}`TauCeti.Huber.IsStablySheafyRing.isSheafyRing`). -/
theorem _root_.TauCeti.WittVector.isStablySheafyRing_intervalRing (hv : v.Integers O)
    (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap O K ϖ) < 1) {ρ₁ ρ₂ : ℝ≥0} (hρ₁ : ρ₁ ∈ Set.Ioo 0 1)
    (hρ₂ : ρ₂ ∈ Set.Ioo 0 1) (hρ : ρ₁ ≤ ρ₂) :
    IsStablySheafyRing.{u, w} (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) :=
  have := isStronglyNoetherian_intervalRing p hv hϖ hϖ' hρ₁ hρ₂ hρ
  isStablySheafyRing_of_isStronglyNoetherian

end IntervalRing

/-! ### The window as an affinoid pre-adic space -/

section Chart

variable {O : Type u} [CommRing O] {ϖ : O} {q q' : ℚ≥0} {K : Type*} [Field K] [Algebra O K]
  {v : Valuation K ℝ≥0} [CharP O p] [PerfectRing O p]
  (hv : v.Integers O) (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap O K ϖ) < 1) {ρ₁ ρ₂ : ℝ≥0}
  (hρ₁ : ρ₁ ∈ Set.Ioo 0 1) (hρ₂ : ρ₂ ∈ Set.Ioo 0 1)
  [TopologicalSpace (WittVector p O)] [IsTopologicalRing (WittVector p O)]
  (hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ}))
  (P : PairOfDefinition (WittVector p O))
  [IsLocalization.Away (windowDenominator p ϖ q q') (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂)]
  (hden : P.HasDenominatorPower (windowNumerators p ϖ q q') (windowDenominator p ϖ q q')
    (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂))

local notation "L" => IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂

/-- *A window of $`\mathcal{Y}` is the affinoid pre-adic space $`\operatorname{Spa}(B^I, B^{I,+})`*:
the restriction of $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` along the open embedding
$`j \colon \operatorname{Spa}(\mathbb{W} O\langle T/s\rangle, A_U^+) \to \operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`,
whose image is the window $`\{q \le \kappa \le q'\}` ({name}`range_spaComapLoc_windowNumerators`),
is isomorphic in $`\mathcal{V}^{\mathrm{pre}}` to the pre-adic space of the interval ring $`B^I`
with plus ring $`B^{I,+} = (B^I)^\circ`, for the radii $`\rho_1^a = v(\varpi)^b`,
$`\rho_2^{a'} = v(\varpi)^{b'}`, $`\rho_1 \le \rho_2` matching the window. It is Wedhorn's Remark
8.8 for the window followed by the isomorphism of Huber pairs
$`(\mathbb{W} O\langle T/s\rangle, A_U^+) \cong (B^I, B^{I,+})`. Here {lean}`P'` is any pair of
definition of $`B^I`. The hypothesis that $`\mathbb{W} O[1/(p [\varpi])]` is a localisation away
from $`s = p^a [\varpi]^{b'}` holds when $`q \ne 0`
({name}`TauCeti.WittVector.isLocalization_away_windowDenominator`). -/
def windowPreAdicSpaceIso (h₁ : ρ₁ ^ q.num = v (algebraMap O K ϖ) ^ q.den)
    (h₂ : ρ₂ ^ q'.num = v (algebraMap O K ϖ) ^ q'.den) (h₁₂ : ρ₁ ≤ ρ₂)
    (P' : PairOfDefinition (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)) :
    letI := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') L hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ L hden
    letI := P.isTopologicalRing_locUniformSpace _ _ L hden
    (spaPreAdicSpace P hI).restrict
        (isOpenEmbedding_spaComapLocHom P ⊤ le_top (windowNumerators p ϖ q q')
          (windowDenominator p ϖ q q') L hden) ≅
      presentationLimitPreAdicSpace P' (powerBoundedSubring (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂))
        (fun _ ha ↦ mem_powerBoundedSubring.mp ha) P'.le_powerBoundedSubring :=
  letI := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') L hden
  letI := P.isUniformAddGroup_locUniformSpace _ _ L hden
  letI := P.isTopologicalRing_locUniformSpace _ _ L hden
  have hplus := map_completedPlusSubring_windowNumerators hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂
  have hpb : ∀ ⦃a⦄, a ∈ (⊤ : Subring (WittVector p O)) → IsPowerBounded a :=
    fun _ _ ↦ haveI := hI.isLinearTopology
      isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _)
  presentationLimitPreAdicSpaceLocIso P ⊤ (windowNumerators p ϖ q q')
      (windowDenominator p ϖ q q') L hden hpb le_top (isOpen_span_windowNumerators hI) ≪≫
    presentationLimitPreAdicSpaceComapIso (P := P') (Aplus := powerBoundedSubring _)
      (P' := P.completionLocalization _ _ L hden) (Bplus := P.completedPlusSubring ⊤ _ _ L hden)
      ((completionLocRingEquivIntervalRing hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂).symm :
        IntervalRing p hv hϖ hϖ' hρ₁ hρ₂ →+* _)
      (continuous_completionLocRingEquivIntervalRing_symm hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂)
      (fun b hb ↦ by
        rw [← hplus] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        rwa [RingHom.coe_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply])
      (completionLocRingEquivIntervalRing hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂ : _ →+* _)
      (continuous_completionLocRingEquivIntervalRing hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂)
      (completionLocRingEquivIntervalRing hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂).apply_symm_apply
      (completionLocRingEquivIntervalRing hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂).symm_apply_apply
      (fun a ha ↦ hplus ▸ Subring.mem_map.mpr ⟨a, ha, rfl⟩)
      (fun _ ha ↦ mem_powerBoundedSubring.mp ha)
      (PairOfDefinition.isPowerBounded_of_mem_completedPlusSubring P ⊤ hpb _ _ L hden)
      P'.le_powerBoundedSubring
      (PairOfDefinition.completionLocalization_ringOfDefinition_le_completedPlusSubring P ⊤ le_top
        _ _ L hden)

/-- *On points, {name}`windowPreAdicSpaceIso` is pullback along
$`B^I \simeq_{+*} \mathbb{W} O\langle T/s\rangle`*: a point {lean}`x` of
$`\operatorname{Spa}(\mathbb{W} O\langle T/s\rangle, A_U^+)`, the source of $`j`, goes to the
valuation $`x \circ e^{-1}` of $`B^I`, where
$`e \colon \mathbb{W} O\langle T/s\rangle \simeq_{+*} B^I` is
{name}`completionLocRingEquivIntervalRing`. -/
theorem windowPreAdicSpaceIso_hom_base_apply (h₁ : ρ₁ ^ q.num = v (algebraMap O K ϖ) ^ q.den)
    (h₂ : ρ₂ ^ q'.num = v (algebraMap O K ϖ) ^ q'.den) (h₁₂ : ρ₁ ≤ ρ₂)
    (P' : PairOfDefinition (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)) :
    letI := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') L hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ L hden
    letI := P.isTopologicalRing_locUniformSpace _ _ L hden
    ∀ x : spa (P.completedPlusSubring ⊤ (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') L
      hden),
    ((windowPreAdicSpaceIso hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂ P').hom.base x).val =
      comap ((completionLocRingEquivIntervalRing hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂).symm :
        IntervalRing p hv hϖ hϖ' hρ₁ hρ₂ →+* _) x.val := by
  intro x
  let _ := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') L hden
  have _ := P.isUniformAddGroup_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') L hden
  have _ := P.isTopologicalRing_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') L hden
  rw [windowPreAdicSpaceIso, _root_.CategoryTheory.Iso.trans_hom, PreAdicSpace.comp_base,
    presentationLimitPreAdicSpaceLocIso_hom_base]
  -- the carrier of the restriction is `spa A_U⁺` only after unfolding `spaPreAdicSpace`, so the
  -- remaining composite is matched up to that unfolding
  erw [presentationLimitPreAdicSpaceComapIso_hom_base, _root_.CategoryTheory.Category.id_comp]
  exact spaComap_val ..

/-- On points, the inverse window chart is pullback along
$`\mathbb{W} O\langle T/s\rangle \simeq_{+*} B^I`. This is the inverse formula to
{name}`windowPreAdicSpaceIso_hom_base_apply`. -/
@[simp]
theorem windowPreAdicSpaceIso_inv_base_apply
    (h₁ : ρ₁ ^ q.num = v (algebraMap O K ϖ) ^ q.den)
    (h₂ : ρ₂ ^ q'.num = v (algebraMap O K ϖ) ^ q'.den) (h₁₂ : ρ₁ ≤ ρ₂)
    (P' : PairOfDefinition (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)) :
    letI := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') L hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ L hden
    letI := P.isTopologicalRing_locUniformSpace _ _ L hden
    ∀ y : spa (powerBoundedSubring (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)),
    ((windowPreAdicSpaceIso hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂ P').inv.base y).val =
      comap (completionLocRingEquivIntervalRing hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂ :
        _ →+* IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) y.val := by
  let _ := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') L hden
  have _ := P.isUniformAddGroup_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') L hden
  have _ := P.isTopologicalRing_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') L hden
  intro y
  -- Evaluate the forward formula at `inv y`, then cancel the inverse ring pullbacks.
  set f := windowPreAdicSpaceIso hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂ P'
  have hy : f.hom.base (f.inv.base y) = y :=
    congrArg (fun φ => φ.base y) f.inv_hom_id
  have hforward := windowPreAdicSpaceIso_hom_base_apply hv hϖ hϖ' hρ₁ hρ₂ hI P hden
    h₁ h₂ h₁₂ P' (f.inv.base y)
  -- The forward formula uses the full chart term; `f` abbreviates exactly that term.
  -- This changes only its spelling, so the pointwise inverse identity `hy` can rewrite it.
  change (f.hom.base (f.inv.base y)).val = _ at hforward
  rw [hy] at hforward
  have h := congrArg (comap
    (completionLocRingEquivIntervalRing hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂).toRingHom)
    hforward
  simpa only [RingEquiv.toRingHom_eq_coe, ← Function.comp_apply (f := comap _),
    ← comap_comp, RingEquiv.symm_comp, comap_id, id_eq] using h.symm

/-- *A window of $`\mathcal{Y}` is an adic space*: the window $`\{q \le \kappa \le q'\}` of
$`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`, the restriction along the open embedding
$`j \colon \operatorname{Spa}(\mathbb{W} O\langle T/s\rangle, A_U^+) \to \operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`,
is isomorphic to $`\operatorname{Spa}(B^I, B^{I,+})` ({name}`windowPreAdicSpaceIso`), for the
interval ring $`B^I` with its plus ring $`B^{I,+} = (B^I)^\circ`. The structure presheaf of
$`\operatorname{Spa}(B^I, B^{I,+})` is a sheaf by Wedhorn's Theorem 8.28(b)
({name}`TauCeti.ValuationSpectrum.isSheaf_presentationLimitPresheaf_of_isStronglyNoetherian`), since
$`B^I` is a strongly noetherian Tate ring
({name}`TauCeti.WittVector.isStronglyNoetherian_intervalRing`).
-/
theorem isAdic_spaPreAdicSpace_restrict_windowNumerators
    (h₁ : ρ₁ ^ q.num = v (algebraMap O K ϖ) ^ q.den)
    (h₂ : ρ₂ ^ q'.num = v (algebraMap O K ϖ) ^ q'.den) (h₁₂ : ρ₁ ≤ ρ₂) :
    letI := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') L hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ L hden
    letI := P.isTopologicalRing_locUniformSpace _ _ L hden
    PreAdicSpace.isAdic ((spaPreAdicSpace P hI).restrict
      (isOpenEmbedding_spaComapLocHom P ⊤ le_top (windowNumerators p ϖ q q')
        (windowDenominator p ϖ q q') L hden)) :=
  let P' : PairOfDefinition (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) :=
    IsHuberRing.nonempty_pairOfDefinition.some
  have := isStronglyNoetherian_intervalRing p hv hϖ hϖ' hρ₁ hρ₂ h₁₂
  ObjectProperty.prop_of_iso PreAdicSpace.isAdic
    (windowPreAdicSpaceIso hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂ h₁₂ P').symm
    (isAdic_presentationLimitPreAdicSpace P' _ _ _
      (isSheaf_presentationLimitPresheaf_of_isStronglyNoetherian P' P'.le_powerBoundedSubring
        fun _ ha ↦ mem_powerBoundedSubring.mp ha))

end Chart

/-! ### Sheafiness of $`\mathcal{Y}` over a window -/

section Sheafy

variable {O : Type u} [CommRing O] {ϖ : O} {q q' : ℚ≥0} {K : Type*} [Field K] [Algebra O K]
  {v : Valuation K ℝ≥0} [CharP O p] [PerfectRing O p]
  (hv : v.Integers O) (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap O K ϖ) < 1) {ρ₁ ρ₂ : ℝ≥0}
  (hρ₁ : ρ₁ ∈ Set.Ioo 0 1) (hρ₂ : ρ₂ ∈ Set.Ioo 0 1)
  [TopologicalSpace (WittVector p O)] [IsTopologicalRing (WittVector p O)]
  {hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})}
  {P : PairOfDefinition (WittVector p O)}

include hv hϖ hϖ' hρ₁ hρ₂ in
/-- *$`\mathcal{O}_{\mathcal{Y}}` is a sheaf over every open contained in a window*: let
$`q = a / b` and $`q' = a' / b'` in lowest terms, with radii $`\rho_1^a = v(\varpi)^b`,
$`\rho_2^{a'} = v(\varpi)^{b'}` and $`\rho_1 \le \rho_2`. Then the restriction of the pre-adic space
$`\mathcal{Y}` along any open embedding whose image lies in the window $`\{q \le \kappa \le q'\}` is
sheafy. The window is an adic space ({name}`isAdic_spaPreAdicSpace_restrict_windowNumerators`), and
sheafiness passes to its open subspaces. -/
theorem isSheafy_spaYPreAdicSpace_restrict {U : TopCat.{u}}
    {f : U ⟶ (spaYPreAdicSpace P hI).toTopCat} (hf : IsOpenEmbedding f)
    (h₁ : ρ₁ ^ q.num = v (algebraMap O K ϖ) ^ q.den)
    (h₂ : ρ₂ ^ q'.num = v (algebraMap O K ϖ) ^ q'.den) (h₁₂ : ρ₁ ≤ ρ₂)
    (hfW : ∀ x, IsRadiusLowerBound p ϖ q (f x).val ∧ IsRadiusUpperBound p ϖ q' (f x).val) :
    PreAdicSpace.isSheafy ((spaYPreAdicSpace P hI).restrict hf) := by
  -- `q ≠ 0`, as otherwise `h₁` reads `1 = v(ϖ)`
  have hq : q ≠ 0 := by
    rintro rfl
    simp only [NNRat.num_zero, pow_zero, NNRat.den_zero, pow_one] at h₁
    exact hϖ'.ne h₁.symm
  have := isLocalization_away_windowDenominator (p := p) (ϖ := ϖ) (q' := q')
    (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) hq
  have hden := hasDenominatorPower_windowNumerators (q := q) (q' := q')
    (B := IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) hI P
  let _ := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') _ hden
  have _ := P.isUniformAddGroup_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') _ hden
  have _ := P.isTopologicalRing_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') _ hden
  have hj := isOpenEmbedding_spaComapLocHom P ⊤ le_top (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') _ hden
  have hW := (isAdic_spaPreAdicSpace_restrict_windowNumerators hv hϖ hϖ' hρ₁ hρ₂ hI P hden h₁ h₂
    h₁₂).isSheafy
  -- the window, as an open of `𝒴`, is the preimage of the image of `j`
  let W : Opens (spaYPreAdicSpace P hI) :=
    ⟨spaYInclusion p ϖ ⁻¹' Set.range (spaComapLocHom P ⊤ (windowNumerators p ϖ q q')
      (windowDenominator p ϖ q q') _ hden), hj.isOpenMap.isOpen_range.preimage
        (spaYInclusion p ϖ).hom.continuous_toFun⟩
  refine PreAdicSpace.isSheafy_restrict_of_range_subset hf W.isOpenEmbedding ?_
    (ObjectProperty.prop_of_iso PreAdicSpace.isSheafy
      (PreAdicSpace.restrictRestrictIso _ (isOpenEmbedding_spaYInclusion p ϖ) W).symm
      (PreAdicSpace.isSheafy_restrict_of_range_subset _ hj ?_ hW))
  · rintro _ ⟨x, rfl⟩
    rw [Opens.set_range_inclusion']
    exact spaYInclusion_mem_range_spaComapLocHom P _ hden hq (hfW x)
  · rw [Opens.set_range_inclusion']
    rintro _ ⟨y, hy, rfl⟩
    exact hy

end Sheafy

end TauCeti.FarguesFontaine
