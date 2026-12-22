/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.IntervalChart
public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.PreAdicSpace
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate
public import TauCeti.Analysis.SpecialFunctions.Pow.NNRat
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius orbit space as an adic space

Let $`R` be a perfect ring of characteristic $`p` and give the Witt vectors $`\mathbb{W} R` the
$`(p, [\varpi])`-adic topology; for $`R = \mathcal{O}_F` this is $`A_{\mathrm{inf}}`. The pre-adic
spaces $`\mathcal{Y} = D(p) \cap D([\varpi])` and
$`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` of
{name}`TauCeti.FarguesFontaine.spaYPreAdicSpace` and
{name}`TauCeti.FarguesFontaine.spaXPreAdicSpace` are adic spaces as soon as the structure presheaf
$`\mathcal{O}_{\mathcal{Y}}` is a sheaf, and $`\mathcal{X}` is then the quotient of $`\mathcal{Y}`
by Frobenius in the category $`(\mathrm{Adic})` of adic spaces. When $`R` is the ring of integers of
a valuation on a field, $`\mathcal{O}_{\mathcal{Y}}` is a sheaf
({forward (full := TauCeti.FarguesFontaine.isSheaf_spaYPresheaf)}`isSheaf_spaYPresheaf`), so
$`\mathcal{Y}` and $`\mathcal{X}` are adic spaces with no further hypothesis.

* $`\mathcal{Y}` is an open subspace of the pre-adic space
  $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`, so it is locally affinoid with no further
  hypothesis, and it is an adic space exactly when $`\mathcal{O}_{\mathcal{Y}}` is a sheaf.
* $`\mathcal{X}` is covered by the charts $`V \to \mathcal{X}` on the wandering opens
  $`V \subseteq \mathcal{Y}`, such as the Frobenius windows. These charts are open immersions, so
  each open affinoid subspace of $`\mathcal{Y}` inside a wandering open is carried onto an open
  affinoid subspace of $`\mathcal{X}`, and $`\mathcal{X}` is locally affinoid. Its structure
  presheaf is a sheaf because $`\mathcal{O}_{\mathcal{Y}}` is
  ({name (full := TauCeti.FarguesFontaine.isSheafy_spaXPreAdicSpace)}`isSheafy_spaXPreAdicSpace`):
  the sheaf property of $`\mathcal{X}` descends from $`\mathcal{Y}`, not from the affinoid charts.

For a general perfect ring $`R`, the sheaf condition on $`\mathcal{O}_{\mathcal{Y}}` is a hypothesis
of the results on $`\mathcal{X}`, as it is for the pre-adic space $`\mathcal{X}` itself. This file
reduces it to windows: $`\mathcal{Y}` is a pre-adic space, exhausted by the increasing windows
$`W_n = \{v \in \mathcal{Y} : p^{-n} \le \kappa(v) \le p^n\}`, and every open affinoid subspace of
$`\mathcal{Y}` is quasi-compact, so lies in one of them. Hence $`\mathcal{O}_{\mathcal{Y}}` is a
sheaf as soon as its restriction to each $`W_n` is
({forward (full := TauCeti.FarguesFontaine.isSheaf_spaYPresheaf_of_isSheafy_restrict)}`isSheaf_spaYPresheaf_of_isSheafy_restrict`).
When $`R` is the ring of integers of a valuation $`v` on a field and $`0 < v(\varpi) < 1`,
{name}`TauCeti.FarguesFontaine.windowPreAdicSpaceIso` identifies $`W_n` with
$`\operatorname{Spa}(B^I, B^{I,+})` for the interval ring $`B^I` of
$`I = [v(\varpi)^{p^n}, v(\varpi)^{p^{-n}}]`. The ring $`B^I` is strongly noetherian (Kedlaya's
Theorem 4.10), so the pair $`(B^I, B^{I,+})` is sheafy, and $`\mathcal{O}_{\mathcal{Y}}` is a sheaf
({forward (full := TauCeti.FarguesFontaine.isSheaf_spaYPresheaf)}`isSheaf_spaYPresheaf`).

## Main definitions

* {forward}`TauCeti.FarguesFontaine.spaYAdicSpace` and
  {forward}`TauCeti.FarguesFontaine.spaXAdicSpace`: $`\mathcal{Y}` and $`\mathcal{X}` as objects of
  $`(\mathrm{Adic})`, when $`\mathcal{O}_{\mathcal{Y}}` is a sheaf.
* {forward}`TauCeti.FarguesFontaine.spaYAdicFrobenius` and
  {forward}`TauCeti.FarguesFontaine.quotientAdicHom`: Frobenius on $`\mathcal{Y}` and the projection
  $`\mathcal{Y} \to \mathcal{X}` as morphisms of adic spaces.

## Main results

* {forward}`TauCeti.FarguesFontaine.isLocallyAffinoid_spaYPreAdicSpace`: $`\mathcal{Y}` is locally
  affinoid.
* {forward}`TauCeti.FarguesFontaine.isPreAdic_spaYPreAdicSpace`: $`\mathcal{Y}` is a pre-adic space.
* {forward}`TauCeti.FarguesFontaine.isSheaf_spaYPresheaf_of_isSheafy_restrict`:
  $`\mathcal{O}_{\mathcal{Y}}` is a sheaf if its restriction to every window $`W_n` is.
* {forward}`TauCeti.FarguesFontaine.isSheaf_spaYPresheaf`: $`\mathcal{O}_{\mathcal{Y}}` is a sheaf
  when $`R` is the ring of integers of a valuation on a field.
* {forward}`TauCeti.FarguesFontaine.isAdic_spaYPreAdicSpace_iff`: $`\mathcal{Y}` is an adic space
  exactly when $`\mathcal{O}_{\mathcal{Y}}` is a sheaf.
* {forward}`TauCeti.FarguesFontaine.isLocallyAffinoid_spaXPreAdicSpace`: $`\mathcal{X}` is locally
  affinoid.
* {forward}`TauCeti.FarguesFontaine.isAdic_spaXPreAdicSpace`: $`\mathcal{X}` is an adic space.
* {forward}`TauCeti.FarguesFontaine.isAnalytic_spaYAdicSpace` and
  {forward}`TauCeti.FarguesFontaine.isAnalytic_spaXAdicSpace`: $`\mathcal{Y}` and $`\mathcal{X}` are
  analytic when $`\mathcal{O}_{\mathcal{Y}}` is a sheaf, by the pointwise criterion on
  $`\mathcal{Y}` and the wandering-open cover of $`\mathcal{X}`.
* {forward}`TauCeti.FarguesFontaine.isColimitQuotientAdicCofork`: $`\mathcal{X}` is the coequalizer
  of the identity and Frobenius on $`\mathcal{Y}` in $`(\mathrm{Adic})`.

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, Definition 8.22, Remark 8.27 and
  Theorem 8.28.
* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, Arizona Winter School 2017 notes, §3.1.
* K. S. Kedlaya, _Noetherian properties of Fargues–Fontaine curves_, IMRN 2016, no. 8,
  2544–2567; arXiv:1410.5160v3, Theorem 4.10.
* L. Fargues and J.-M. Fontaine, _Courbes et fibrés vectoriels en théorie de Hodge p-adique_,
  Astérisque 406 (2018), Chapter 1.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace
open TauCeti.Huber TauCeti.ValuationSpectrum _root_.WittVector
open scoped NNReal

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] [TopologicalSpace (WittVector p R)]
  [IsTopologicalRing (WittVector p R)] {ϖ : R}
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-! ### $`\mathcal{Y}` as an adic space -/

/-- *$`\mathcal{Y}` is locally affinoid*, as an open subspace of the pre-adic space
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`. No sheaf condition is needed. -/
theorem isLocallyAffinoid_spaYPreAdicSpace :
    PreAdicSpace.isLocallyAffinoid (spaYPreAdicSpace P hI) :=
  PreAdicSpace.isLocallyAffinoid_restrict _
    (isPreAdic_presentationLimitPreAdicSpace P _ _ le_top).isLocallyAffinoid

/-- *$`\mathcal{Y}` is a pre-adic space*, as the restriction of the pre-adic space
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` to an open. -/
theorem isPreAdic_spaYPreAdicSpace : PreAdicSpace.isPreAdic (spaYPreAdicSpace P hI) :=
  PreAdicSpace.isPreAdic_restrict _ (isPreAdic_presentationLimitPreAdicSpace P _ _ le_top)

/-- *$`\mathcal{O}_{\mathcal{Y}}` is a sheaf if it is one on every window*: if the restriction of
$`\mathcal{Y}` to each window $`W_n = \{v \in \mathcal{Y} : p^{-n} \le \kappa(v) \le p^n\}` is
sheafy, then $`\mathcal{O}_{\mathcal{Y}}` is a sheaf. The windows are a directed family of opens
exhausting the pre-adic space $`\mathcal{Y}`, so every open affinoid subspace of $`\mathcal{Y}`,
being quasi-compact, lies in one of them. -/
theorem isSheaf_spaYPresheaf_of_isSheafy_restrict
    (h : ∀ n, PreAdicSpace.isSheafy ((spaYPreAdicSpace P hI).restrict
      (spaYWindow ϖ hI n : Opens (spaYPreAdicSpace P hI)).isOpenEmbedding)) :
    (spaYPresheaf P ϖ).IsSheaf :=
  (isPreAdic_spaYPreAdicSpace P hI).isSheafy_of_directed (monotone_spaYWindow hI).directed_le
    (iSup_spaYWindow hI) h

/-- *$`\mathcal{Y}` is an adic space exactly when $`\mathcal{O}_{\mathcal{Y}}` is a sheaf*, since it
is locally affinoid. -/
theorem isAdic_spaYPreAdicSpace_iff :
    PreAdicSpace.isAdic (spaYPreAdicSpace P hI) ↔ (spaYPresheaf P ϖ).IsSheaf :=
  ⟨fun h ↦ h.isSheafy,
    fun h ↦ PreAdicSpace.isAdic_iff.mpr ⟨h, isLocallyAffinoid_spaYPreAdicSpace P hI⟩⟩

-- The object is exposed, as `spaYPreAdicSpace` is: its underlying pre-adic space must be `𝒴` by
-- definition for the morphisms out of it to typecheck.
@[expose] public section SpaYAdicDef

/-- *$`\mathcal{Y}` as an adic space*, an object of $`(\mathrm{Adic})`, when
$`\mathcal{O}_{\mathcal{Y}}` is a sheaf. -/
def spaYAdicSpace (h : (spaYPresheaf P ϖ).IsSheaf) : AdicSpace.{v} :=
  ⟨spaYPreAdicSpace P hI, (isAdic_spaYPreAdicSpace_iff P hI).mpr h⟩

end SpaYAdicDef

variable {P hI} in
/-- The pre-adic space underlying the adic space $`\mathcal{Y}` is {name}`spaYPreAdicSpace`. -/
@[simp]
theorem spaYAdicSpace_obj (h : (spaYPresheaf P ϖ).IsSheaf) :
    (spaYAdicSpace P hI h).obj = spaYPreAdicSpace P hI :=
  (rfl)

variable {P} in
/-- The adic space $`\mathcal{Y}` is analytic whenever $`\mathcal{O}_{\mathcal{Y}}` is a sheaf. -/
theorem isAnalytic_spaYAdicSpace (h : (spaYPresheaf P ϖ).IsSheaf) :
    (spaYAdicSpace P hI h).IsAnalytic := by
  rw [AdicSpace.isAnalytic_iff_analyticPoints_eq_univ, spaYAdicSpace_obj, Set.eq_univ_iff_forall]
  intro y
  have hy : spaYInclusion p ϖ y ∈ (spaPreAdicSpace P hI).analyticPoints := by
    rw [analyticPoints_presentationLimitPreAdicSpace]
    exact Set.mem_preimage.mpr ((spaYInclusion_apply_val ϖ y).symm ▸
      spaY_subset_spaAnalytic hI y.property)
  exact PreAdicSpace.preimage_analyticPoints_subset
    ((spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ)) hy

/-! ### Sheafiness of $`\mathcal{O}_{\mathcal{Y}}` -/

section IntervalRing

variable [CharP R p] [PerfectRing R p] {K : Type*} [Field K] [Algebra R K] {v : Valuation K ℝ≥0}
  {P}

include hI in
/-- *$`\mathcal{O}_{\mathcal{Y}}` is a sheaf*: let {lean}`R` be the ring of integers of a valuation
{lean}`v` on a field {lean}`K`, perfect of characteristic {lean}`p`, and $`\varpi \in R` with
$`0 < v(\varpi) < 1`; for $`R = \mathcal{O}_F` this is the Fargues–Fontaine space
$`\mathcal{Y} \subseteq \operatorname{Spa}(A_{\mathrm{inf}}, A_{\mathrm{inf}})`. Then the structure
presheaf $`\mathcal{O}_{\mathcal{Y}}` is a sheaf, so $`\mathcal{Y}` and
$`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` are adic spaces
({name}`isAdic_spaYPreAdicSpace_iff`, {forward}`isAdic_spaXPreAdicSpace`). The window
$`W_n = \{p^{-n} \le \kappa \le p^n\}` is $`\operatorname{Spa}(B^I, B^{I,+})` for
$`I = [v(\varpi)^{p^n}, v(\varpi)^{p^{-n}}]`
({name}`TauCeti.FarguesFontaine.windowPreAdicSpaceIso`), and this pair is sheafy because $`B^I` is
strongly noetherian (Kedlaya's Theorem 4.10), so $`\mathcal{O}_{\mathcal{Y}}` is sheafy on each
window ({name}`isSheafy_spaYPreAdicSpace_restrict`), and hence a sheaf
({name}`isSheaf_spaYPresheaf_of_isSheafy_restrict`). -/
theorem isSheaf_spaYPresheaf (hv : v.Integers R) (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap R K ϖ) < 1) :
    (spaYPresheaf P ϖ).IsSheaf := by
  -- the radius of `κ = q` is `v(ϖ) ^ (1 / q)`, which lies in `(0, 1)` for `q ≠ 0`
  have hρ {q : ℚ≥0} (hq : q ≠ 0) : v (algebraMap R K ϖ) ^ ((q : ℝ)⁻¹) ∈ Set.Ioo 0 1 :=
    NNReal.rpow_inv_nnratCast_mem_Ioo ⟨hv.valuation_pos_iff_ne_zero.mpr hϖ, hϖ'⟩ hq
  have hp : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine isSheaf_spaYPresheaf_of_isSheafy_restrict P hI fun n ↦ ?_
  have hq : (p : ℚ≥0) ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ hp
  have hq' : (p : ℚ≥0) ^ (n : ℤ) ≠ 0 := zpow_ne_zero _ hp
  have h1 : (1 : ℚ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h₁₂ := NNReal.rpow_inv_nnratCast_le_rpow_inv_nnratCast hϖ'.le hq
    (zpow_le_zpow_right₀ h1 (by omega : -(n : ℤ) ≤ n))
  exact isSheafy_spaYPreAdicSpace_restrict hv hϖ hϖ' (hρ hq) (hρ hq') _
    (NNReal.rpow_inv_nnratCast_pow_num _ hq) (NNReal.rpow_inv_nnratCast_pow_num _ hq') h₁₂
    fun x ↦ (mem_spaYWindow_iff hI).mp x.property

end IntervalRing

/-! ### $`\mathcal{X}` as an adic space -/

variable [CharP R p] [PerfectRing R p] {P hI}

/-- *$`\mathcal{X}` is locally affinoid* when $`\mathcal{O}_{\mathcal{Y}}` is a sheaf: every point
of $`\mathcal{X}` lies in the image of an open affinoid subspace of $`\mathcal{Y}` contained in a
wandering open, and that image is an open affinoid subspace of $`\mathcal{X}`, since the chart on a
wandering open is an open immersion. -/
theorem isLocallyAffinoid_spaXPreAdicSpace (h : (spaYPresheaf P ϖ).IsSheaf) :
    PreAdicSpace.isLocallyAffinoid (spaXPreAdicSpace P hI h) := by
  choose V y himm hbase using exists_isOpenImmersion_ofRestrict_comp_quotientPreAdicHom h
  let U (x : spaXPreAdicSpace P hI h) :=
    (spaYPreAdicSpace P hI).restrict (V x).isOpenEmbedding
  let f (x : spaXPreAdicSpace P hI h) : U x ⟶ spaXPreAdicSpace P hI h :=
    (spaYPreAdicSpace P hI).ofRestrict (V x).isOpenEmbedding ≫ quotientPreAdicHom P hI h
  let (x : spaXPreAdicSpace P hI h) : PreAdicSpace.IsOpenImmersion (f x) := himm x
  exact PreAdicSpace.isLocallyAffinoid_of_jointly_surjective f
    (fun x ↦ PreAdicSpace.isLocallyAffinoid_restrict (V x).isOpenEmbedding
      (isLocallyAffinoid_spaYPreAdicSpace P hI))
    (fun x ↦ ⟨x, y x, hbase x⟩)

/-- *$`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` is an adic space* when
$`\mathcal{O}_{\mathcal{Y}}` is a sheaf: it is sheafy ({name}`isSheafy_spaXPreAdicSpace`) and
locally affinoid ({name}`isLocallyAffinoid_spaXPreAdicSpace`). -/
theorem isAdic_spaXPreAdicSpace (h : (spaYPresheaf P ϖ).IsSheaf) :
    PreAdicSpace.isAdic (spaXPreAdicSpace P hI h) :=
  PreAdicSpace.isAdic_iff.mpr ⟨isSheafy_spaXPreAdicSpace h, isLocallyAffinoid_spaXPreAdicSpace h⟩

/-! ### The quotient in $`(\mathrm{Adic})` -/

-- The object is exposed, as `spaXPreAdicSpace` is: its underlying pre-adic space must be `𝒳` by
-- definition for the morphisms into it to typecheck.
@[expose] public section SpaXAdicDef

variable (P hI) in
/-- *$`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` as an adic space*, an object of
$`(\mathrm{Adic})`, when $`\mathcal{O}_{\mathcal{Y}}` is a sheaf. -/
def spaXAdicSpace (h : (spaYPresheaf P ϖ).IsSheaf) : AdicSpace.{v} :=
  ⟨spaXPreAdicSpace P hI h, isAdic_spaXPreAdicSpace h⟩

end SpaXAdicDef

/-- The pre-adic space underlying the adic space $`\mathcal{X}` is {name}`spaXPreAdicSpace`. -/
@[simp]
theorem spaXAdicSpace_obj (h : (spaYPresheaf P ϖ).IsSheaf) :
    (spaXAdicSpace P hI h).obj = spaXPreAdicSpace P hI h :=
  (rfl)

/-- The quotient $`\mathcal{X}` is analytic when $`\mathcal{O}_{\mathcal{Y}}` is a sheaf and
{lean}`R` is perfect of characteristic {lean}`p`. -/
theorem isAnalytic_spaXAdicSpace (h : (spaYPresheaf P ϖ).IsSheaf) :
    (spaXAdicSpace P hI h).IsAnalytic := by
  classical
  choose V y himm hbase using exists_isOpenImmersion_ofRestrict_comp_quotientPreAdicHom h
  let U (x : spaXPreAdicSpace P hI h) := (spaYAdicSpace P hI h).restrict (V x)
  let f (x : spaXPreAdicSpace P hI h) : U x ⟶ spaXAdicSpace P hI h :=
    ObjectProperty.homMk
      ((spaYPreAdicSpace P hI).ofRestrict (V x).isOpenEmbedding ≫ quotientPreAdicHom P hI h)
  let (x : spaXPreAdicSpace P hI h) : PreAdicSpace.IsOpenImmersion (f x).hom := himm x
  exact AdicSpace.IsAnalytic.of_jointly_surjective f
    (fun x ↦ by
      let W : TopologicalSpace.Opens (spaYAdicSpace P hI h).obj := V x
      exact AdicSpace.IsAnalytic.of_isOpenImmersion
        ((spaYAdicSpace P hI h).ofRestrict W) (isAnalytic_spaYAdicSpace hI h))
    (fun x ↦ ⟨x, y x, hbase x⟩)

variable (P hI) in
/-- *Witt Frobenius as an endomorphism of the adic space $`\mathcal{Y}`*: the morphism of pre-adic
spaces {name}`spaYFrobenius`, read in the full subcategory $`(\mathrm{Adic})`. -/
def spaYAdicFrobenius (h : (spaYPresheaf P ϖ).IsSheaf) :
    spaYAdicSpace P hI h ⟶ spaYAdicSpace P hI h :=
  ObjectProperty.homMk (spaYFrobenius P hI)

variable (P hI) in
/-- *The projection $`\mathcal{Y} \to \mathcal{X}` as a morphism of adic spaces*: the morphism of
pre-adic spaces {name}`quotientPreAdicHom`, read in the full subcategory $`(\mathrm{Adic})`. -/
def quotientAdicHom (h : (spaYPresheaf P ϖ).IsSheaf) :
    spaYAdicSpace P hI h ⟶ spaXAdicSpace P hI h :=
  ObjectProperty.homMk (quotientPreAdicHom P hI h)

/-- The morphism of pre-adic spaces underlying Frobenius on the adic space $`\mathcal{Y}` is
{name}`spaYFrobenius`. -/
@[simp]
theorem spaYAdicFrobenius_hom (h : (spaYPresheaf P ϖ).IsSheaf) :
    (spaYAdicFrobenius P hI h).hom = spaYFrobenius P hI :=
  (rfl)

/-- The morphism of pre-adic spaces underlying the projection of adic spaces is
{name}`quotientPreAdicHom`. -/
@[simp]
theorem quotientAdicHom_hom (h : (spaYPresheaf P ϖ).IsSheaf) :
    (quotientAdicHom P hI h).hom = quotientPreAdicHom P hI h :=
  (rfl)

/-- *The projection to $`\mathcal{X}` is Frobenius-invariant* as a morphism of adic spaces. -/
@[reassoc (attr := simp)]
theorem spaYAdicFrobenius_comp_quotientAdicHom (h : (spaYPresheaf P ϖ).IsSheaf) :
    spaYAdicFrobenius P hI h ≫ quotientAdicHom P hI h = quotientAdicHom P hI h :=
  ObjectProperty.hom_ext _ (spaYFrobenius_comp_quotientPreAdicHom h)

variable (P hI) in
/-- *$`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` is the quotient of $`\mathcal{Y}` by
Frobenius in $`(\mathrm{Adic})`*: when $`\mathcal{O}_{\mathcal{Y}}` is a sheaf, the adic space
$`\mathcal{X}` is the coequalizer of the identity and Frobenius on the adic space $`\mathcal{Y}`,
with the projection $`q` as coprojection. The inclusion of $`(\mathrm{Adic})` into
$`\mathcal{V}^{\mathrm{pre}}` is fully faithful, so this is the universal property of $`\mathcal{X}`
in $`\mathcal{V}^{\mathrm{pre}}` ({name}`isColimitQuotientPreAdicCofork`) restricted to adic spaces.
-/
def isColimitQuotientAdicCofork (h : (spaYPresheaf P ϖ).IsSheaf) :
    IsColimit (Cofork.ofπ (f := 𝟙 _) (g := spaYAdicFrobenius P hI h) (quotientAdicHom P hI h)
      ((Category.id_comp _).trans (spaYAdicFrobenius_comp_quotientAdicHom h).symm)) :=
  Cofork.IsColimit.mk _
    (fun s ↦ ObjectProperty.homMk (quotientPreAdicDesc s.π.hom h (by
      have hs := congrArg InducedCategory.Hom.hom s.condition
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.id_hom, Category.id_comp, spaYAdicFrobenius_hom] at hs
      exact hs.symm)))
    (fun s ↦ ObjectProperty.hom_ext _ (quotientPreAdicHom_comp_quotientPreAdicDesc h _))
    (fun s m hm ↦ ObjectProperty.hom_ext _ (quotientPreAdicHom_hom_ext
      ((congrArg InducedCategory.Hom.hom hm).trans
        (quotientPreAdicHom_comp_quotientPreAdicDesc h _).symm)))

end TauCeti.FarguesFontaine
