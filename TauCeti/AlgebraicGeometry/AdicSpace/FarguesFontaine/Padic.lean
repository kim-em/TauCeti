/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Padic
public import TauCeti.RingTheory.WittVector.IntervalRing.Padic

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms
import TauCeti.RingTheory.WittVector.IntervalRing.StronglyNoetherian
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathcal{Y}` and $`\mathcal{X}` lie over $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`

Let $`O` be the ring of integers of a valuation $`v : K \to \mathbb{R}_{\ge 0}` on a field $`K`,
perfect of characteristic $`p`, let $`\varpi \in O` be a pseudouniformiser, $`0 < v(\varpi) < 1`,
and give $`\mathbb{W} O` the $`(p, [\varpi])`-adic topology; for $`O = \mathcal{O}_F` this is
$`A_{\inf}`. This file constructs the structure morphisms of the period domain
$`\mathcal{Y} = D(p) \cap D([\varpi]) \subseteq \operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` and
of the Fargues–Fontaine curve $`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` to
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, and shows that they are unique and compatible
with Frobenius and with the projection $`q : \mathcal{Y} \to \mathcal{X}`.

* On a window $`W = \{q \le \kappa \le q'\}` of $`\mathcal{Y}` the chart
  $`W \cong \operatorname{Spa}(B^I, B^{I,+})` of
  {name}`TauCeti.FarguesFontaine.windowPreAdicSpaceIso` is followed by the morphism
  $`\operatorname{Spa}(B^I, B^{I,+}) \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` induced by
  the structure map $`\mathbb{Q}_p \to B^I`, which is continuous and carries $`\mathbb{Z}_p` into
  $`B^{I,+}` ({name}`TauCeti.WittVector.continuous_algebraMap_padic_intervalRing`,
  {name}`TauCeti.WittVector.algebraMap_padic_coe_mem_powerBoundedSubring_intervalRing`). So every
  open of $`\mathcal{Y}` inside a window lies over
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* The windows $`W_n = \{p^{-n} \le \kappa \le p^n\}` cover $`\mathcal{Y}`, and a sheafy pre-adic
  space has at most one morphism to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`
  ({name}`TauCeti.PreAdicSpace.subsingleton_hom_spaPadic`), so the morphisms on the windows agree on
  the overlaps and glue ({name}`TauCeti.PreAdicSpace.nonempty_hom_of_iSup_eq_top`) to the structure
  morphism $`\mathcal{Y} \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* By uniqueness, Frobenius on $`\mathcal{Y}` is a morphism over
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, so the structure morphism descends along $`q`
  to $`\mathcal{X} \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.

Consequently every morphism from $`\mathcal{Y}` or $`\mathcal{X}` to
$`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)` factors uniquely through
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, and $`p` is a unit in the rings of global
sections of $`\mathcal{Y}` and of $`\mathcal{X}`.

## Main definitions

* {forward}`TauCeti.FarguesFontaine.intervalRingToSpaPadic`: the morphism
  $`\operatorname{Spa}(B^I, B^{I,+}) \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` of an
  interval chart.
* {forward}`TauCeti.FarguesFontaine.spaYToSpaPadic`: the structure morphism
  $`\mathcal{Y} \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.FarguesFontaine.spaXToSpaPadic`: the structure morphism
  $`\mathcal{X} \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.

## Main results

* {forward}`TauCeti.FarguesFontaine.presentationLimitHomRingHom_intervalRingToSpaPadic`: the
  morphism of an interval chart is induced by the structure map $`\mathbb{Q}_p \to B^I` on global
  sections.
* {forward}`TauCeti.FarguesFontaine.nonempty_hom_spaYPreAdicSpace_restrict_spaPadic`: an open of
  $`\mathcal{Y}` inside a window lies over $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.FarguesFontaine.eq_spaYToSpaPadic`,
  {forward}`TauCeti.FarguesFontaine.eq_spaXToSpaPadic`: the structure morphisms are the only
  morphisms to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.FarguesFontaine.spaYFrobenius_comp_spaYToSpaPadic`: Frobenius is a morphism over
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.FarguesFontaine.quotientPreAdicHom_comp_spaXToSpaPadic`: the projection
  $`q : \mathcal{Y} \to \mathcal{X}` is a morphism over
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.FarguesFontaine.existsUnique_spaY_comp_spaPadicToSpaPadicInt_eq` and its
  $`\mathcal{X}` analogue: every morphism to $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`
  factors uniquely through $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.FarguesFontaine.isUnit_natCast_spaY` and its $`\mathcal{X}` analogue: $`p` is a
  unit in the ring of global sections.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  §§II.1.1, II.1.15–II.1.16.
* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, Arizona Winter School 2017 notes, §3.1.
-/

public section

open scoped NNReal

namespace TauCeti.FarguesFontaine

open _root_.WittVector TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.WittVector
open _root_.CategoryTheory _root_.TopologicalSpace Topology

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {ϖ : O} {K : Type*} [Field K]
  [Algebra O K] {v : Valuation K ℝ≥0} [CharP O p] [PerfectRing O p]
  (hv : v.Integers O) (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap O K ϖ) < 1)
  [TopologicalSpace (WittVector p O)] [IsTopologicalRing (WittVector p O)]
  {P : PairOfDefinition (WittVector p O)}
  {hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})}

/-! ### The interval charts over $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` -/

section IntervalRing

variable {ρ₁ ρ₂ : ℝ≥0} (hρ₁ : ρ₁ ∈ Set.Ioo 0 1) (hρ₂ : ρ₂ ∈ Set.Ioo 0 1)

/-- *The interval chart $`\operatorname{Spa}(B^I, B^{I,+})` lies over
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*: the morphism induced by the structure map
$`\mathbb{Q}_p \to B^I`, which is continuous and carries $`\mathbb{Z}_p` into $`B^{I,+}`, for
$`I = [\rho_1, \rho_2]` with $`\rho_1 \le \rho_2` and any pair of definition {lean}`P'` of $`B^I`.
The structure presheaf of $`\operatorname{Spa}(B^I, B^{I,+})` is a sheaf because $`B^I` is a
strongly noetherian Tate ring. -/
noncomputable def intervalRingToSpaPadic (hρ : ρ₁ ≤ ρ₂)
    (P' : PairOfDefinition (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)) :
    presentationLimitPreAdicSpace P' (powerBoundedSubring (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂))
        (fun _ ha ↦ mem_powerBoundedSubring.mp ha) P'.le_powerBoundedSubring ⟶
      PreAdicSpace.spaPadic p :=
  have := isStronglyNoetherian_intervalRing p hv hϖ hϖ' hρ₁ hρ₂ hρ
  presentationLimitPreAdicSpaceComap (P := Padic.pairOfDefinition)
    (Aplus := powerBoundedSubring ℚ_[p]) (P' := P')
    (Bplus := powerBoundedSubring (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂))
    (algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)) continuous_algebraMap_padic_intervalRing
    (fun a ha ↦ algebraMap_padic_coe_mem_powerBoundedSubring_intervalRing
      ⟨a, isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp ha)⟩)
    (fun _ ha ↦ mem_powerBoundedSubring.mp ha) (fun _ ha ↦ mem_powerBoundedSubring.mp ha)
    Padic.pairOfDefinition.le_powerBoundedSubring P'.le_powerBoundedSubring
    (isSheaf_presentationLimitPresheaf_of_isStronglyNoetherian P' P'.le_powerBoundedSubring
      fun _ ha ↦ mem_powerBoundedSubring.mp ha)

omit [TopologicalSpace (WittVector p O)] [IsTopologicalRing (WittVector p O)] in
/-- *The global-sections map of
$`\operatorname{Spa}(B^I, B^{I,+}) \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`* is the
structure map $`\mathbb{Q}_p \to B^I`. -/
@[simp]
theorem presentationLimitHomRingHom_intervalRingToSpaPadic (hρ : ρ₁ ≤ ρ₂)
    (P' : PairOfDefinition (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)) :
    presentationLimitHomRingHom _ _ _ _ _ _ _ _ (intervalRingToSpaPadic hv hϖ hϖ' hρ₁ hρ₂ hρ P') =
      algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) :=
  presentationLimitHomRingHom_presentationLimitPreAdicSpaceComap ..

end IntervalRing

/-! ### Windows of $`\mathcal{Y}` over $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` -/

include hv hϖ hϖ' in
/-- *Opens of $`\mathcal{Y}` inside a window lie over
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*: for $`0 < q \le q'`, the restriction of
$`\mathcal{Y}` along an open embedding whose image lies in the window $`\{q \le \kappa \le q'\}` has
a morphism to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`. It factors through the window chart
$`\operatorname{Spa}(B^I, B^{I,+})`, for the interval
$`I = [v(\varpi)^{1 / q}, v(\varpi)^{1 / q'}]`, and the morphism
$`\operatorname{Spa}(B^I, B^{I,+}) \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` of the
$`\mathbb{Q}_p`-algebra $`B^I`. -/
theorem nonempty_hom_spaYPreAdicSpace_restrict_spaPadic {q q' : ℚ≥0} (hq : q ≠ 0) (hqq' : q ≤ q')
    {U : TopCat.{0}} {f : U ⟶ (spaYPreAdicSpace P hI).toTopCat} (hf : IsOpenEmbedding f)
    (hfW : ∀ x, IsRadiusLowerBound p ϖ q (f x).val ∧ IsRadiusUpperBound p ϖ q' (f x).val) :
    Nonempty ((spaYPreAdicSpace P hI).restrict hf ⟶ PreAdicSpace.spaPadic p) := by
  have hq' : q' ≠ 0 := ((pos_iff_ne_zero.mpr hq).trans_le hqq').ne'
  -- the radius `v(ϖ) ^ (1 / r)` of the interval matching the radius bound `r`
  have hρ {r : ℚ≥0} (hr : r ≠ 0) : v (algebraMap O K ϖ) ^ ((r : ℝ)⁻¹) ∈ Set.Ioo 0 1 :=
    NNReal.rpow_inv_nnratCast_mem_Ioo ⟨hv.valuation_pos_iff_ne_zero.mpr hϖ, hϖ'⟩ hr
  have h₁₂ := NNReal.rpow_inv_nnratCast_le_rpow_inv_nnratCast hϖ'.le hq hqq'
  have := isLocalization_away_windowDenominator (p := p) (ϖ := ϖ) (q' := q')
    (IntervalLocalization p hv hϖ hϖ' (hρ hq) (hρ hq')) hq
  have hden := hasDenominatorPower_windowNumerators (q := q) (q' := q')
    (B := IntervalLocalization p hv hϖ hϖ' (hρ hq) (hρ hq')) hI P
  let _ := P.locUniformSpace (windowNumerators p ϖ q q') (windowDenominator p ϖ q q') _ hden
  have _ := P.isUniformAddGroup_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') _ hden
  have _ := P.isTopologicalRing_locUniformSpace (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') _ hden
  have hj := isOpenEmbedding_spaComapLocHom P ⊤ le_top (windowNumerators p ϖ q q')
    (windowDenominator p ϖ q q') _ hden
  let P' : PairOfDefinition (IntervalRing p hv hϖ hϖ' (hρ hq) (hρ hq')) :=
    IsHuberRing.nonempty_pairOfDefinition.some
  -- the open of `𝒴` maps into the window chart of `Spa(𝕎 O, 𝕎 O)`
  have H : Set.range ((spaYPreAdicSpace P hI).ofRestrict hf ≫
      (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ)).base ⊆
        Set.range ((spaPreAdicSpace P hI).ofRestrict hj).base := by
    rintro _ ⟨x, rfl⟩
    -- on points the two restrictions are `spaYInclusion ∘ f` and `j`, by `ofRestrict_base`, up to
    -- the unfolding of the carrier of `Spa(𝕎 O, 𝕎 O)` to `spa ⊤` that `rw` does not perform
    exact spaYInclusion_mem_range_spaComapLocHom P _ hden hq (hfW x)
  -- `j` is typed into `spa ⊤` rather than into the underlying space of `Spa(𝕎 O, 𝕎 O)`, so the
  -- open-immersion instance of the restriction along it is supplied by hand
  have := PreAdicSpace.IsOpenImmersion.ofRestrict (spaPreAdicSpace P hI) hj
  exact ⟨PreAdicSpace.IsOpenImmersion.lift _ _ H ≫
    (windowPreAdicSpaceIso hv hϖ hϖ' (hρ hq) (hρ hq') hI P hden
      (NNReal.rpow_inv_nnratCast_pow_num _ hq) (NNReal.rpow_inv_nnratCast_pow_num _ hq') h₁₂
      P').hom ≫ intervalRingToSpaPadic hv hϖ hϖ' (hρ hq) (hρ hq') h₁₂ P'⟩

/-! ### The structure morphisms of $`\mathcal{Y}` and $`\mathcal{X}` -/

include hv hϖ hϖ' in
/-- *$`\mathcal{Y}` lies over $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*: the period domain
$`\mathcal{Y}` has a morphism to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`. The windows
$`W_n = \{p^{-n} \le \kappa \le p^n\}` cover $`\mathcal{Y}` and lie over
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`
({name}`nonempty_hom_spaYPreAdicSpace_restrict_spaPadic`), and morphisms from sheafy pre-adic spaces
to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` are unique, so the morphisms on the windows
glue. -/
theorem nonempty_hom_spaYPreAdicSpace_spaPadic :
    Nonempty (spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadic p) := by
  have hp : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : (1 : ℚ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine PreAdicSpace.nonempty_hom_of_iSup_eq_top (isSheaf_spaYPresheaf hI hv hϖ hϖ')
    (fun n ↦ (spaYWindow ϖ hI n : Opens (spaYPreAdicSpace P hI))) (iSup_spaYWindow hI)
    (fun _ ↦ PreAdicSpace.subsingleton_hom_spaPadic) fun n ↦ ?_
  exact nonempty_hom_spaYPreAdicSpace_restrict_spaPadic hv hϖ hϖ' (zpow_ne_zero _ hp)
    (zpow_le_zpow_right₀ h1 (by omega)) _ fun x ↦ (mem_spaYWindow_iff hI).mp x.property

variable (P hI)

/-- *The structure morphism $`\mathcal{Y} \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`* of
the period domain, the unique morphism of pre-adic spaces from $`\mathcal{Y}` to
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` ({forward}`eq_spaYToSpaPadic`). On a window chart
$`\operatorname{Spa}(B^I, B^{I,+})` it is induced by the structure map $`\mathbb{Q}_p \to B^I`. -/
noncomputable def spaYToSpaPadic : spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadic p :=
  (nonempty_hom_spaYPreAdicSpace_spaPadic hv hϖ hϖ').some

/-- *The structure morphism $`\mathcal{X} \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`* of
the Fargues–Fontaine curve, the unique morphism of pre-adic spaces from $`\mathcal{X}` to
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` ({forward}`eq_spaXToSpaPadic`). It is the descent
of {name}`spaYToSpaPadic` along the projection $`q : \mathcal{Y} \to \mathcal{X}`
({forward}`quotientPreAdicHom_comp_spaXToSpaPadic`). -/
noncomputable def spaXToSpaPadic (h : (spaYPresheaf P ϖ).IsSheaf) :
    spaXPreAdicSpace P hI h ⟶ PreAdicSpace.spaPadic p :=
  quotientPreAdicDesc (spaYToSpaPadic hv hϖ hϖ' P hI) h
    ((PreAdicSpace.subsingleton_hom_spaPadic (X := spaYPreAdicSpace P hI)
      (isSheaf_spaYPresheaf hI hv hϖ hϖ')).elim _ _)

variable {P hI}

/-- *Uniqueness of the structure morphism of $`\mathcal{Y}`*: every morphism of pre-adic spaces from
$`\mathcal{Y}` to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` is {name}`spaYToSpaPadic`. -/
theorem eq_spaYToSpaPadic (f : spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadic p) :
    f = spaYToSpaPadic hv hϖ hϖ' P hI :=
  (PreAdicSpace.subsingleton_hom_spaPadic (X := spaYPreAdicSpace P hI)
    (isSheaf_spaYPresheaf hI hv hϖ hϖ')).elim _ _

/-- *Uniqueness of the structure morphism of $`\mathcal{X}`*: every morphism of pre-adic spaces from
$`\mathcal{X}` to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` is {name}`spaXToSpaPadic`. -/
theorem eq_spaXToSpaPadic (h : (spaYPresheaf P ϖ).IsSheaf)
    (f : spaXPreAdicSpace P hI h ⟶ PreAdicSpace.spaPadic p) :
    f = spaXToSpaPadic hv hϖ hϖ' P hI h :=
  (PreAdicSpace.subsingleton_hom_spaPadic (isSheafy_spaXPreAdicSpace h)).elim _ _

/-- *Frobenius is a morphism over $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*: the
Witt-vector Frobenius $`\varphi` of $`\mathcal{Y}` commutes with the structure morphism. -/
@[reassoc (attr := simp)]
theorem spaYFrobenius_comp_spaYToSpaPadic :
    spaYFrobenius P hI ≫ spaYToSpaPadic hv hϖ hϖ' P hI = spaYToSpaPadic hv hϖ hϖ' P hI :=
  eq_spaYToSpaPadic hv hϖ hϖ' _

/-- *The projection $`q : \mathcal{Y} \to \mathcal{X}` is a morphism over
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*: the structure morphism of $`\mathcal{Y}` is that
of $`\mathcal{X}` composed with $`q`. -/
@[reassoc (attr := simp)]
theorem quotientPreAdicHom_comp_spaXToSpaPadic (h : (spaYPresheaf P ϖ).IsSheaf) :
    quotientPreAdicHom P hI h ≫ spaXToSpaPadic hv hϖ hϖ' P hI h =
      spaYToSpaPadic hv hϖ hϖ' P hI :=
  quotientPreAdicHom_comp_quotientPreAdicDesc h _

include hv hϖ hϖ' in
/-- *The structure morphism of $`\mathcal{Y}` to $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`
factors uniquely through $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*: every morphism of
pre-adic spaces $`\mathcal{Y} \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)` is the composite
of a unique morphism $`\mathcal{Y} \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, namely
{name}`spaYToSpaPadic`, with
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p) \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`.
-/
theorem existsUnique_spaY_comp_spaPadicToSpaPadicInt_eq
    (f : spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadicInt p) :
    ∃! g : spaYPreAdicSpace P hI ⟶ PreAdicSpace.spaPadic p,
      g ≫ PreAdicSpace.spaPadicToSpaPadicInt p = f :=
  PreAdicSpace.existsUnique_comp_spaPadicToSpaPadicInt_eq (X := spaYPreAdicSpace P hI)
    (isSheaf_spaYPresheaf hI hv hϖ hϖ') (spaYToSpaPadic hv hϖ hϖ' P hI) f

include hv hϖ hϖ' in
/-- *The structure morphism of $`\mathcal{X}` to $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`
factors uniquely through $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*: every morphism of
pre-adic spaces $`\mathcal{X} \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)` is the composite
of a unique morphism $`\mathcal{X} \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, namely
{name}`spaXToSpaPadic`, with
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p) \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`.
-/
theorem existsUnique_spaX_comp_spaPadicToSpaPadicInt_eq (h : (spaYPresheaf P ϖ).IsSheaf)
    (f : spaXPreAdicSpace P hI h ⟶ PreAdicSpace.spaPadicInt p) :
    ∃! g : spaXPreAdicSpace P hI h ⟶ PreAdicSpace.spaPadic p,
      g ≫ PreAdicSpace.spaPadicToSpaPadicInt p = f :=
  PreAdicSpace.existsUnique_comp_spaPadicToSpaPadicInt_eq (isSheafy_spaXPreAdicSpace h)
    (spaXToSpaPadic hv hϖ hϖ' P hI h) f

include hv hϖ hϖ' in
/-- *{lean}`p` is invertible on $`\mathcal{Y}`*: {lean}`p` is a unit in the ring
$`\mathcal{O}_{\mathcal{Y}}(\mathcal{Y})` of global sections of the period domain. -/
theorem isUnit_natCast_spaY :
    IsUnit (p : ((spaYPreAdicSpace P hI).toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj) :=
  PreAdicSpace.isUnit_natCast_of_hom_spaPadic (spaYToSpaPadic hv hϖ hϖ' P hI)

include hv hϖ hϖ' in
/-- *{lean}`p` is invertible on $`\mathcal{X}`*: {lean}`p` is a unit in the ring
$`\mathcal{O}_{\mathcal{X}}(\mathcal{X})` of global sections of the Fargues–Fontaine curve. -/
theorem isUnit_natCast_spaX (h : (spaYPresheaf P ϖ).IsSheaf) :
    IsUnit (p : ((spaXPreAdicSpace P hI h).toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj) :=
  PreAdicSpace.isUnit_natCast_of_hom_spaPadic (spaXToSpaPadic hv hϖ hϖ' P hI h)

end TauCeti.FarguesFontaine
