/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.W1p
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import scripts.DocRoles

set_option doc.verso true

/-!
# Global $`L^1` compactness of BV functions and sets of finite perimeter on bounded Lipschitz
domains

Local compactness in $`L^1_{\mathrm{loc}}(\Omega)`
({module}`TauCeti.Analysis.BoundedVariation.Compactness`) holds on every open subset $`\Omega` of a
finite-dimensional real inner product space, without any assumption on the boundary of $`\Omega`.
Global compactness in $`L^1(\Omega)` fails on arbitrary bounded open sets (for instance on a
countable union of disjoint open intervals accumulating at $`0`), because variations can vanish
while values jump freely across components.

On a bounded Lipschitz domain $`\Omega`, however, the Rellich–Kondrachov theorem makes the Sobolev
value projection $`W^{1,1}(\Omega) \to L^1(\Omega)` a compact operator
({name}`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomainWith`), and strict $`W^{1,1}`
approximation transfers compactness from $`W^{1,1}(\Omega)` to $`\operatorname{BV}(\Omega)`
({name}`TauCeti.BV.isCompactOperator_toL1CLM_iff_isCompactOperator_value`). Combined with the
domain-independent consequences of {name}`IsCompactOperator` for {name}`TauCeti.BV.toL1CLM` in
{module}`TauCeti.Analysis.BoundedVariation.Compactness` and isometric transport in
{module}`TauCeti.Analysis.BoundedVariation.Isometry`, this file proves global $`L^1(\Omega)`
compactness for bounded Lipschitz domains with respect to any additive Haar measure $`\mu`:

* for bounded {name (full := Set.IsLipschitzDomainWith)}`IsLipschitzDomainWith` domains in the model
  space {forward_lean}`WithLp 2 (ℝ × E)`;
* for bounded open sets in any finite-dimensional real inner product space $`F` whose affine
  isometric image in the model space is
  {name (full := Set.IsLipschitzDomainWith)}`IsLipschitzDomainWith`;
* intrinsically for any bounded $`\Omega \subseteq F` satisfying {name}`Set.IsLipschitzDomain` with
  model space $`E`, together with the resulting global sequential compactness, total boundedness,
  and perimeter-compactness corollaries; and
* concretely for open Euclidean balls.

## Main declarations

* {forward}`TauCeti.BV.isCompactOperator_toL1CLM_of_isLipschitzDomainWith`,
  {forward}`TauCeti.BV.isCompactOperator_toL1CLM_of_isLipschitzDomainWith_image`, and
  {forward}`TauCeti.BV.isCompactOperator_toL1CLM_of_isLipschitzDomain`: global $`L^1` compactness of
  {name}`TauCeti.BV` on bounded Lipschitz domains.
* {forward}`TauCeti.BV.exists_subseq_tendsto_toL1_of_isLipschitzDomain`,
  {forward}`TauCeti.totallyBounded_of_setLIntegral_le_of_totalVariationOn_le_of_isLipschitzDomain`,
  {forward}`TauCeti.isCompact_closure_of_setLIntegral_le_of_totalVariationOn_le_of_isLipschitzDomain`,
  {forward}`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_isLipschitzDomain`, and
  {forward}`TauCeti.exists_subseq_tendsto_measure_symmDiff_inter_of_isLipschitzDomain`: global
  compactness corollaries on bounded Lipschitz domains.
* {forward}`TauCeti.BV.isCompactOperator_toL1CLM_ball`: compactness of
  {name (full := TauCeti.BV.toL1CLM)}`BV.toL1CLM` on open Euclidean balls.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Theorem 3.23 and Remark 3.24.
* L. C. Evans, R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, §5.2.3,
  Theorem 4.
* W. P. Ziemer, _Weakly Differentiable Functions_, Corollary 5.3.4.
-/

public section

namespace TauCeti

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology symmDiff

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure (WithLp 2 (ℝ × E))} [μ.IsAddHaarMeasure]
  {L : ℝ≥0}

/-- *Global $`L^1` compactness of {name}`BV` on bounded Lipschitz domains of the model space.* If
{lean}`Ω`, an open subset of {lean}`WithLp 2 (ℝ × E)`, is a bounded Lipschitz domain with constant
{lean}`L` and {lean}`μ` is an additive Haar measure, the inclusion
{lean}`BV.toL1CLM : BV μ Ω →L[ℝ] _` is a compact operator. -/
theorem BV.isCompactOperator_toL1CLM_of_isLipschitzDomainWith
    {Ω : Opens (WithLp 2 (ℝ × E))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsCompactOperator (BV.toL1CLM (μ := μ) (Ω := Ω)) := by
  rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  exact BV.isCompactOperator_toL1CLM_smul_measure _
    (BV.isCompactOperator_toL1CLM_iff_isCompactOperator_value.mpr
      (W1p.isCompactOperator_value_of_isLipschitzDomainWith hΩ hb))

end ModelSpace

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens F}

/-- *Global $`L^1` compactness of {name}`BV` on isometric copies of bounded Lipschitz domains.* Let
{lean}`f : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` be an affine isometry equivalence and $`\Omega \subseteq F` a
bounded open set whose image $`f '' \Omega` is a Lipschitz domain with constant {lean}`L`. Then
{name}`BV.toL1CLM` on {lean}`Ω` is a compact operator for every additive Haar measure {lean}`μ` on
{lean}`F`. No inner-product, finite-dimensionality, or measurability instances are assumed on
{lean}`E`, as {lean}`f.linearIsometryEquiv.symm` embeds {lean}`E` linearly and isometrically into
{lean}`F`. -/
theorem BV.isCompactOperator_toL1CLM_of_isLipschitzDomainWith_image {L : ℝ≥0}
    (f : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩ : (f '' (Ω : Set F)).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set F)) :
    IsCompactOperator (BV.toL1CLM (μ := μ) (Ω := Ω)) := by
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) := f.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry e.symmInr
  have _ : FiniteDimensional ℝ E := e.finiteDimensional_snd
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have heΩ : (e '' (Ω : Set F)).IsLipschitzDomainWith L := by
    have himg : AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (ℝ × E)) (-f 0) '' (f '' (Ω : Set F)) =
        e '' (Ω : Set F) := by
      rw [← Set.image_comp]
      refine Set.image_congr fun x _ => ?_
      have hfx : f x = e x + f 0 := by simpa [e] using f.map_vadd 0 x
      simp [hfx]
    exact himg ▸ hΩ.image_affineIsometryEquiv
      (AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (ℝ × E)) (-f 0))
  let W : Opens (WithLp 2 (ℝ × E)) := ⟨e '' (Ω : Set F), ((isLipschitzDomainWith_iff _ _).1 heΩ).1⟩
  have hOW : (Ω : Set F) = e ⁻¹' W := (e.toEquiv.preimage_image _).symm
  have hvol : IsCompactOperator (BV.toL1CLM (μ := volume) (Ω := Ω)) :=
    e.toAffineIsometryEquiv.isCompactOperator_toL1CLM e.measurePreserving
      e.symm.continuous.measurable hOW
      (BV.isCompactOperator_toL1CLM_of_isLipschitzDomainWith heΩ
        (e.lipschitzWith.isBounded_image hb))
  rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  exact BV.isCompactOperator_toL1CLM_smul_measure _ hvol

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On a bounded open set with empty frontier ($`\Omega = \emptyset`, or {forward_lean}`Ω = univ`
when {lean}`F` is zero-dimensional), $`\operatorname{closure}(\Omega) \subseteq \Omega` is compact,
so local Rellich–Kondrachov compactness makes {name}`BV.toL1CLM` compact. -/
private theorem isCompactOperator_toL1CLM_of_frontier_eq_empty
    (hb : IsBounded (Ω : Set F)) (hfr : frontier (Ω : Set F) = ∅) :
    IsCompactOperator (BV.toL1CLM (μ := μ) (Ω := Ω)) := by
  have hcl : closure (Ω : Set F) ⊆ (Ω : Set F) :=
    (isClopen_iff_frontier_eq_empty.mpr hfr).isClosed.closure_subset
  have hW1 : IsCompactOperator
      ((W1p.value (mu := μ) (Omega := Ω) (p := 1)).comp (W1p.restrictL le_rfl)) :=
    W1p.isCompactOperator_value_restrictL hb.isCompact_closure hcl
  have heq : W1p.value (mu := μ) (Omega := Ω) (p := 1) =
      (W1p.value (mu := μ) (Omega := Ω) (p := 1)).comp (W1p.restrictL le_rfl) := by
    ext1 u
    simp
  exact BV.isCompactOperator_toL1CLM_iff_isCompactOperator_value.mpr (heq ▸ hW1)

/-- *Global $`L^1` compactness of {name}`BV` on bounded Lipschitz domains.* Let {lean}`F` be a
finite-dimensional real inner product space, {lean}`μ` an additive Haar measure on {lean}`F`, and
$`\Omega \subseteq F` a bounded open set satisfying the intrinsic Lipschitz-domain condition
{lean}`(Ω : Set F).IsLipschitzDomain E` for some normed tangential model space {lean}`E`. Then
{lean}`BV.toL1CLM : BV μ Ω →L[ℝ] _` is a compact operator.

No inner-product, finite-dimensionality, or measurability instances are assumed on {lean}`E`: when
$`\operatorname{frontier}(\Omega)` is empty $`\operatorname{closure}(\Omega) \subseteq \Omega` is
already compact, and when $`\operatorname{frontier}(\Omega)` is nonempty any boundary chart embeds
{lean}`E` linearly and isometrically into {lean}`F`. -/
theorem BV.isCompactOperator_toL1CLM_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    IsCompactOperator (BV.toL1CLM (μ := μ) (Ω := Ω)) := by
  rcases (frontier (Ω : Set F)).eq_empty_or_nonempty with hfr | hne
  · exact isCompactOperator_toL1CLM_of_frontier_eq_empty hb hfr
  obtain ⟨g, L, hL⟩ := hΩ.exists_isLipschitzDomainWith_image hb hne
  exact BV.isCompactOperator_toL1CLM_of_isLipschitzDomainWith_image g hL hb

/-- *Sequential $`L^1` compactness for bounded sequences in {name}`BV` on a bounded Lipschitz
domain.* -/
theorem BV.exists_subseq_tendsto_toL1_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {u : ℕ → BV μ Ω} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (v : BV μ Ω) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => (u (φ k)).toL1) atTop (𝓝 v.toL1) ∧
      totalVariationOn μ Ω v ≤ liminf (fun k => totalVariationOn μ Ω (u (φ k))) atTop ∧
      ‖v‖ ≤ R :=
  BV.exists_subseq_tendsto_toL1_of_isCompactOperator
    (BV.isCompactOperator_toL1CLM_of_isLipschitzDomain hΩ hb) hu

/-- *Global total boundedness in $`L^1(\Omega)` on a bounded Lipschitz domain.* A family {lean}`S`
of functions on a bounded Lipschitz domain {lean}`Ω` with $`\int_{\Omega} |u| \le M` and
$`|Du|(\Omega) \le M` ($`M < \infty`) gives a totally bounded subset of $`L^1(\Omega)`. -/
theorem totallyBounded_of_setLIntegral_le_of_totalVariationOn_le_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {S : Set (F → ℝ)} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbdd : ∀ u ∈ S, ∫⁻ x in Ω, ‖u x‖ₑ ∂μ ≤ M)
    (hvar : ∀ u ∈ S, totalVariationOn μ Ω u ≤ M) :
    TotallyBounded {f : Lp ℝ 1 (μ.restrict (Ω : Set F)) |
      ∃ u ∈ S, f =ᵐ[μ.restrict (Ω : Set F)] u} :=
  totallyBounded_of_isCompactOperator_toL1CLM
    (BV.isCompactOperator_toL1CLM_of_isLipschitzDomain hΩ hb) hM hbdd hvar

/-- *Global relative compactness in $`L^1(\Omega)` on a bounded Lipschitz domain.* -/
theorem isCompact_closure_of_setLIntegral_le_of_totalVariationOn_le_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {S : Set (F → ℝ)} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbdd : ∀ u ∈ S, ∫⁻ x in Ω, ‖u x‖ₑ ∂μ ≤ M)
    (hvar : ∀ u ∈ S, totalVariationOn μ Ω u ≤ M) :
    IsCompact (closure {f : Lp ℝ 1 (μ.restrict (Ω : Set F)) |
      ∃ u ∈ S, f =ᵐ[μ.restrict (Ω : Set F)] u}) :=
  isCompact_closure_of_isCompactOperator_toL1CLM
    (BV.isCompactOperator_toL1CLM_of_isLipschitzDomain hΩ hb) hM hbdd hvar

/-- *Global $`L^1(\Omega)` sequential compactness of unbundled BV sequences on a bounded Lipschitz
domain.* -/
theorem exists_subseq_tendsto_setLIntegral_enorm_sub_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {u : ℕ → F → ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hmeas : ∀ n, AEStronglyMeasurable (u n) (μ.restrict (Ω : Set F)))
    (hbdd : ∀ n, ∫⁻ x in Ω, ‖u n x‖ₑ ∂μ ≤ M)
    (hvar : ∀ n, totalVariationOn μ Ω (u n) ≤ M) :
    ∃ v : F → ℝ, MemBV μ Ω v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => ∫⁻ x in Ω, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) ∧
      totalVariationOn μ Ω v ≤ liminf (fun j => totalVariationOn μ Ω (u (φ j))) atTop :=
  exists_subseq_tendsto_setLIntegral_enorm_sub_of_isCompactOperator_toL1CLM
    (BV.isCompactOperator_toL1CLM_of_isLipschitzDomain hΩ hb) hM hmeas hbdd hvar

/-- *Global compactness for sets of bounded perimeter on a bounded Lipschitz domain.* Every sequence
of null-measurable sets with uniformly bounded perimeter in a bounded Lipschitz domain {lean}`Ω` has
a subsequence converging globally in measure on {lean}`Ω` to a measurable set $`t` with
$`\operatorname{perimeter}(\mu, \Omega, t) \le \liminf_j \operatorname{perimeter}(\mu, \Omega, s(\varphi(j)))`.
-/
theorem exists_subseq_tendsto_measure_symmDiff_inter_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {s : ℕ → Set F} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hs : ∀ n, NullMeasurableSet (s n) (μ.restrict (Ω : Set F)))
    (hP : ∀ n, perimeter μ Ω (s n) ≤ M) :
    ∃ t : Set F, MeasurableSet t ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => μ ((s (φ j) ∆ t) ∩ Ω)) atTop (𝓝 0) ∧
      perimeter μ Ω t ≤ liminf (fun j => perimeter μ Ω (s (φ j))) atTop :=
  exists_subseq_tendsto_measure_symmDiff_inter_of_isCompactOperator_toL1CLM
    (BV.isCompactOperator_toL1CLM_of_isLipschitzDomain hΩ hb) hb.measure_lt_top.ne hM hs hP

end Intrinsic

section Ball

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]

/-- *Global $`L^1` compactness of {name}`BV` on an open Euclidean ball.* On any open ball
{lean}`Metric.ball c r` of a finite-dimensional real inner product space {lean}`F` equipped with an
additive Haar measure {lean}`μ`, {name}`BV.toL1CLM` is a compact operator. -/
theorem BV.isCompactOperator_toL1CLM_ball (c : F) (r : ℝ) :
    IsCompactOperator (BV.toL1CLM (μ := μ) (Ω := ⟨ball c r, isOpen_ball⟩)) := by
  rcases le_or_gt r 0 with hr | hr
  · exact isCompactOperator_toL1CLM_of_frontier_eq_empty isBounded_ball
      (by simp [ball_eq_empty.mpr hr])
  rcases subsingleton_or_nontrivial F with hsub | _
  · exact isCompactOperator_toL1CLM_of_frontier_eq_empty isBounded_ball
      (by simp [Subsingleton.eq_univ_of_nonempty (nonempty_ball.mpr hr)])
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let ν : F := ‖v‖⁻¹ • v
  have hν : ‖ν‖ = 1 := by simp [ν, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ ν)ᗮ) := (ℝ ∙ ν).orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton ν hν).symm
      (LinearIsometryEquiv.refl ℝ (ℝ ∙ ν)ᗮ))
  have hball : (e.toAffineIsometryEquiv ''
      (⟨ball c r, isOpen_ball⟩ : Opens F)).IsLipschitzDomainWith 1 := by
    rw [Opens.coe_mk, LinearIsometryEquiv.coe_toAffineIsometryEquiv, e.image_ball]
    exact isLipschitzDomainWith_ball (e c) hr one_pos
  exact BV.isCompactOperator_toL1CLM_of_isLipschitzDomainWith_image e.toAffineIsometryEquiv hball
    isBounded_ball

end Ball

end TauCeti
