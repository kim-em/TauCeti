/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Adic
public import TauCeti.RingTheory.WittVector.AdicTopology
public import TauCeti.Topology.Algebra.Valued.NormedValued
import scripts.DocRoles

set_option doc.verso true

/-!
# Independence of the pseudouniformiser

The space
$`\mathcal{Y} = D(p) \cap D([\varpi]) \subseteq \operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`, its
Frobenius action and the orbit space $`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` are defined
in terms of a chosen element $`\varpi : R`, which for $`R = \mathcal{O}_F` is a pseudouniformiser of
a complete perfect nonarchimedean field $`F` of characteristic $`p`. None of these depends on that
choice. Let $`\varpi, \varpi' : R` generate ideals with the same radical, as any two
pseudouniformisers of $`\mathcal{O}_F` do
({name}`Valuation.Integers.radical_span_singleton_eq_of_norm_lt_one`). Then the ideals
$`(p, [\varpi])` and $`(p, [\varpi'])` define the same adic topology on $`\mathbb{W} R`
({name}`TauCeti.WittVector.isAdic_span_p_teichmuller_iff`), and this file shows the following.

* The subsets $`\mathcal{Y}` defined by $`\varpi` and by $`\varpi'` coincide, since a prime ideal
  contains $`[\varpi]` exactly when it contains $`[\varpi']`.
* The Frobenius actions on them agree, since both are pullback along the Witt-vector Frobenius.
* Consequently the two orbit spaces $`\mathcal{X}` are homeomorphic, compatibly with the projections
  from $`\mathcal{Y}`.
* As pre-adic spaces, the two restrictions $`\mathcal{Y}` of
  $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` are isomorphic in $`\mathcal{V}^{\mathrm{pre}}`,
  compatibly with their Frobenius endomorphisms. When $`\mathcal{O}_{\mathcal{Y}}` is a sheaf, so
  that $`\mathcal{X}` is a pre-adic space, this descends through the universal property of the
  quotient ({name}`TauCeti.FarguesFontaine.isColimitQuotientPreAdicCofork`) to an isomorphism in
  $`\mathcal{V}^{\mathrm{pre}}` of the two pre-adic spaces $`\mathcal{X}`, which on points is the
  homeomorphism of orbit spaces.
* Both isomorphisms lift to the category $`(\mathrm{Adic})` of adic spaces, where they identify the
  adic spaces $`\mathcal{Y}` compatibly with Frobenius and the adic spaces $`\mathcal{X}` compatibly
  with the projections $`\mathcal{Y} \to \mathcal{X}`. When $`R` is perfect of characteristic $`p`
  and is the ring of integers of a valuation $`v` on a field, and $`0 < v(\varpi) < 1`,
  $`\mathcal{O}_{\mathcal{Y}}` is a sheaf ({name}`TauCeti.FarguesFontaine.isSheaf_spaYPresheaf`), so
  the adic Fargues–Fontaine curve $`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` does not
  depend on the pseudouniformiser.

## Main results

* {forward}`TauCeti.FarguesFontaine.spaY_eq_of_radical_eq` : $`\mathcal{Y}` depends only on the
  radical of $`(\varpi)`.
* {forward}`TauCeti.FarguesFontaine.frobeniusHomeomorph_zpow_apply_val_eq` : the integer powers of
  Frobenius on $`\mathcal{Y}` do not depend on the element used to define $`\mathcal{Y}`.
* {forward}`TauCeti.FarguesFontaine.spaXCongr` : the homeomorphism between the orbit spaces defined
  by two elements with the same $`\mathcal{Y}`.
* {forward}`TauCeti.FarguesFontaine.spaYPreAdicSpaceCongr` and
  {forward}`TauCeti.FarguesFontaine.spaYPreAdicSpaceCongr_hom_comp_spaYFrobenius` : the isomorphism
  of the pre-adic spaces $`\mathcal{Y}`, which intertwines Frobenius.
* {forward}`TauCeti.FarguesFontaine.isSheaf_spaYPresheaf_of_spaY_eq` : the sheaf condition on
  $`\mathcal{O}_{\mathcal{Y}}` depends only on the subset $`\mathcal{Y}`.
* {forward}`TauCeti.FarguesFontaine.spaXPreAdicSpaceCongr` : the isomorphism in
  $`\mathcal{V}^{\mathrm{pre}}` of the pre-adic spaces $`\mathcal{X}`, with
  {forward (full := TauCeti.FarguesFontaine.quotientPreAdicHom_comp_spaXPreAdicSpaceCongr_hom)}`quotientPreAdicHom_comp_spaXPreAdicSpaceCongr_hom`
  and
  {forward (full := TauCeti.FarguesFontaine.spaXPreAdicSpaceCongr_hom_base)}`spaXPreAdicSpaceCongr_hom_base`
  describing it.
* {forward}`TauCeti.FarguesFontaine.spaYAdicSpaceCongr` and
  {forward}`TauCeti.FarguesFontaine.spaYAdicSpaceCongr_hom_comp_spaYAdicFrobenius` : the isomorphism
  of the adic spaces $`\mathcal{Y}`, which intertwines Frobenius.
* {forward}`TauCeti.FarguesFontaine.spaXAdicSpaceCongr` : the isomorphism of the adic spaces
  $`\mathcal{X}`, with
  {forward (full := TauCeti.FarguesFontaine.quotientAdicHom_comp_spaXAdicSpaceCongr_hom)}`quotientAdicHom_comp_spaXAdicSpaceCongr_hom`
  describing it.

## References

* L. Fargues and J.-M. Fontaine, _Courbes et fibrés vectoriels en théorie de Hodge p-adique_,
  Astérisque 406 (2018).
* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, lecture notes, Arizona Winter School 2017, §3.1.
* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, §8.1 and Definition 8.22, for the categories
  $`\mathcal{V}^{\mathrm{pre}}` and $`(\mathrm{Adic})`.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open TauCeti.Huber TauCeti.ValuationSpectrum _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] {ϖ ϖ' : R}

/-- If {lean}`ϖ` lies in the radical of $`(\varpi')`, then every prime ideal of $`\mathbb{W} R`
containing $`[\varpi']` contains $`[\varpi]`. -/
private theorem teichmuller_mem_supp_of_mem_radical (h : ϖ ∈ (Ideal.span {ϖ'}).radical)
    {v : Spv (WittVector p R)} (hv : teichmuller p ϖ' ∈ v.supp) : teichmuller p ϖ ∈ v.supp :=
  (Ideal.IsPrime.radical_le_iff inferInstance).mpr ((Ideal.span_singleton_le_iff_mem _).mpr hv)
    (teichmuller_mem_radical_span_singleton h)

variable [TopologicalSpace (WittVector p R)]

/-- *$`\mathcal{Y}` depends only on the radical of $`(\varpi)`.* If {lean}`ϖ` and {lean}`ϖ'`
generate ideals with the same radical, for instance if they are two pseudouniformisers of
$`\mathcal{O}_F`, then $`D(p) \cap D([\varpi]) = D(p) \cap D([\varpi'])` in
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`. -/
theorem spaY_eq_of_radical_eq (h : (Ideal.span {ϖ}).radical = (Ideal.span {ϖ'}).radical) :
    spaY p ϖ = spaY p ϖ' := by
  have hϖ : ϖ ∈ (Ideal.span {ϖ'}).radical :=
    h.le (Ideal.le_radical (Ideal.mem_span_singleton_self ϖ))
  have hϖ' : ϖ' ∈ (Ideal.span {ϖ}).radical :=
    h.ge (Ideal.le_radical (Ideal.mem_span_singleton_self ϖ'))
  ext v
  simp only [mem_spaY_iff]
  exact and_congr_right' <| and_congr_right' <|
    not_congr ⟨teichmuller_mem_supp_of_mem_radical hϖ', teichmuller_mem_supp_of_mem_radical hϖ⟩

section SpaYPreAdic

open AlgebraicGeometry _root_.CategoryTheory

/-- The range of the inclusion of $`\mathcal{Y}` into
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` consists of the points of $`\mathcal{Y}`. -/
private theorem range_spaYInclusion (ϖ : R) :
    Set.range (spaYInclusion p ϖ) = {w | w.val ∈ spaY p ϖ} := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨⟨w.val, hw⟩, Subtype.ext (spaYInclusion_apply_val ϖ _)⟩⟩
  rintro ⟨v, rfl⟩
  rw [Set.mem_ofPred_eq, spaYInclusion_apply_val]
  exact v.property

/-- The inclusions into $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` of the subsets
$`\mathcal{Y}` defined by {lean}`ϖ` and by {lean}`ϖ'` have the same range when the two subsets
agree. -/
private theorem range_spaYInclusion_eq (h : spaY p ϖ = spaY p ϖ') :
    Set.range (spaYInclusion p ϖ) = Set.range (spaYInclusion p ϖ') := by
  rw [range_spaYInclusion, range_spaYInclusion, h]

variable [IsTopologicalRing (WittVector p R)] (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))

/-- *$`\mathcal{Y}` as a pre-adic space depends only on the subset $`\mathcal{Y}`.* If {lean}`ϖ` and
{lean}`ϖ'` define the same subset $`\mathcal{Y}` of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`, the two restrictions of the pre-adic space
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` to it are isomorphic in
$`\mathcal{V}^{\mathrm{pre}}`, compatibly with the inclusions into
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` ({forward}`spaYPreAdicSpaceCongr_hom_ofRestrict`).
-/
def spaYPreAdicSpaceCongr (h : spaY p ϖ = spaY p ϖ') :
    spaYPreAdicSpace P hI ≅ spaYPreAdicSpace P hI' :=
  (spaPreAdicSpace P hI).restrictIsoOfRangeEq (isOpenEmbedding_spaYInclusion p ϖ)
    (isOpenEmbedding_spaYInclusion p ϖ') (range_spaYInclusion_eq h)

/-- The isomorphism {name}`spaYPreAdicSpaceCongr` commutes with the inclusions into
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`. -/
@[simp, reassoc]
theorem spaYPreAdicSpaceCongr_hom_ofRestrict (h : spaY p ϖ = spaY p ϖ') :
    (spaYPreAdicSpaceCongr P hI hI' h).hom ≫
        (spaPreAdicSpace P hI').ofRestrict (isOpenEmbedding_spaYInclusion p ϖ') =
      (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ) :=
  PreAdicSpace.restrictIsoOfRangeEq_hom_ofRestrict ..

/-- On points, {name}`spaYPreAdicSpaceCongr` does not change the underlying valuation. -/
@[simp]
theorem spaYPreAdicSpaceCongr_hom_base_val (h : spaY p ϖ = spaY p ϖ') (v : spaY p ϖ) :
    ((spaYPreAdicSpaceCongr P hI hI' h).hom.base v : spaY p ϖ').val = v.val := by
  -- both sides are the image in `Spa(𝕎 R, 𝕎 R)`, read off from the compatibility with the
  -- inclusions; the inclusion of a restriction is the given open embedding
  have hc := congrArg (fun f ↦ (f.base v).val) (spaYPreAdicSpaceCongr_hom_ofRestrict P hI hI' h)
  have hι (ϖ₀ : R) (hI₀ : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ₀}))
      (w : spaY p ϖ₀) :
      (((spaPreAdicSpace P hI₀).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ₀)).base w).val =
        w.val :=
    (congrArg (fun f ↦ (ConcreteCategory.hom f w).val) (PreAdicSpace.ofRestrict_base
      (spaPreAdicSpace P hI₀) (isOpenEmbedding_spaYInclusion p ϖ₀))).trans
      (spaYInclusion_apply_val ϖ₀ w)
  exact (hι ϖ' hI' _).symm.trans (hc.trans (hι ϖ hI v))

/-- *The sheaf condition on $`\mathcal{O}_{\mathcal{Y}}` depends only on the subset $`\mathcal{Y}`.*
Both presheaves restrict the structure presheaf of $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`
to the same open subset. -/
theorem isSheaf_spaYPresheaf_of_spaY_eq (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) : (spaYPresheaf P ϖ').IsSheaf :=
  -- `Spa(𝕎 R, 𝕎 R)` with its structure presheaf, as a presheafed space
  let X : PresheafedSpace CompleteSeparatedTopCommRingCat :=
    ⟨TopCat.of (spa (⊤ : Subring (WittVector p R))), presentationLimitPresheaf P ⊤⟩
  (PresheafedSpace.IsOpenImmersion.isSheaf_iff_of_range_eq
    (X.ofRestrict (isOpenEmbedding_spaYInclusion p ϖ))
    (X.ofRestrict (isOpenEmbedding_spaYInclusion p ϖ')) (range_spaYInclusion_eq h)).mp hY

end SpaYPreAdic

/-! ### The adic spaces $`\mathcal{Y}` -/

section SpaYAdic

open _root_.CategoryTheory

variable [IsTopologicalRing (WittVector p R)] (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))

/-- *The adic spaces $`\mathcal{Y}` for two pseudouniformisers are isomorphic.* If {lean}`ϖ` and
{lean}`ϖ'` define the same subset $`\mathcal{Y}` of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` and $`\mathcal{O}_{\mathcal{Y}}` is a sheaf, the
isomorphism {name}`spaYPreAdicSpaceCongr` of pre-adic spaces is an isomorphism in the full
subcategory $`(\mathrm{Adic})`. For perfect {lean}`R` it intertwines Frobenius
({forward}`spaYAdicSpaceCongr_hom_comp_spaYAdicFrobenius`). -/
def spaYAdicSpaceCongr (h : spaY p ϖ = spaY p ϖ') (hY : (spaYPresheaf P ϖ).IsSheaf) :
    spaYAdicSpace P hI hY ≅
      spaYAdicSpace P hI' (isSheaf_spaYPresheaf_of_spaY_eq P h hY) :=
  ObjectProperty.isoMk _ (spaYPreAdicSpaceCongr P hI hI' h)

/-- The morphism of pre-adic spaces underlying {name}`spaYAdicSpaceCongr` is
{name}`spaYPreAdicSpaceCongr`. -/
@[simp]
theorem spaYAdicSpaceCongr_hom_hom (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) :
    (spaYAdicSpaceCongr P hI hI' h hY).hom.hom = (spaYPreAdicSpaceCongr P hI hI' h).hom :=
  (rfl)

/-- The morphism of pre-adic spaces underlying the inverse of {name}`spaYAdicSpaceCongr` is the
inverse of {name}`spaYPreAdicSpaceCongr`. -/
@[simp]
theorem spaYAdicSpaceCongr_inv_hom (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) :
    (spaYAdicSpaceCongr P hI hI' h hY).inv.hom = (spaYPreAdicSpaceCongr P hI hI' h).inv :=
  (rfl)

end SpaYAdic

variable [CharP R p] [PerfectRing R p]

/-- *The Frobenius actions on $`\mathcal{Y}` do not depend on the pseudouniformiser.* For points of
the subsets $`\mathcal{Y}` defined by {lean}`ϖ` and by {lean}`ϖ'` with the same underlying
valuation, every integer power of Frobenius gives the same valuation: on either subset, Frobenius is
pullback along the Witt-vector Frobenius. -/
theorem frobeniusHomeomorph_zpow_apply_val_eq
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'})) (n : ℤ)
    {v : spaY p ϖ} {w : spaY p ϖ'} (h : v.val = w.val) :
    ((frobeniusHomeomorph hI ^ n) v).val = ((frobeniusHomeomorph hI' ^ n) w).val := by
  induction n using Int.induction_on generalizing v w with
  | zero => simpa using h
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply]
    exact ih (by simp [h])
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply]
    exact ih (by simp [h])

/-- The map of orbit spaces induced by the identity of $`\mathcal{Y}`, when {lean}`ϖ` and {lean}`ϖ'`
define the same subset $`\mathcal{Y}`. It is well defined because the two Frobenius actions agree.
-/
private def spaXMap (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))
    (h : spaY p ϖ = spaY p ϖ') : spaX hI → spaX hI' :=
  spaX.lift hI (fun v ↦ quotientMap hI' ⟨v.val, h ▸ v.property⟩) fun n _ ↦
    (quotientMap_eq_iff hI' _ _).mpr
      ⟨n, Subtype.ext (frobeniusHomeomorph_zpow_apply_val_eq hI' hI n rfl)⟩

private theorem spaXMap_quotientMap
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))
    (h : spaY p ϖ = spaY p ϖ') (v : spaY p ϖ) :
    spaXMap hI hI' h (quotientMap hI v) = quotientMap hI' ⟨v.val, h ▸ v.property⟩ :=
  spaX.lift_quotientMap hI _ _ v

private theorem continuous_spaXMap
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))
    (h : spaY p ϖ = spaY p ϖ') : Continuous (spaXMap hI hI' h) := by
  rw [(isOpenQuotientMap_quotientMap hI).isQuotientMap.continuous_iff]
  have : spaXMap hI hI' h ∘ quotientMap hI =
      fun v ↦ quotientMap hI' ⟨v.val, h ▸ v.property⟩ :=
    funext (spaXMap_quotientMap hI hI' h)
  rw [this]
  exact (isOpenQuotientMap_quotientMap hI').continuous.comp
    (continuous_subtypeVal.subtype_mk _)

private theorem spaXMap_spaXMap
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))
    (h : spaY p ϖ = spaY p ϖ') (x : spaX hI) :
    spaXMap hI' hI h.symm (spaXMap hI hI' h x) = x := by
  induction x using spaX.inductionOn with
  | h v => rw [spaXMap_quotientMap, spaXMap_quotientMap]

/-- *The orbit spaces $`\mathcal{Y} / \varphi^{\mathbb{Z}}` for two pseudouniformisers are
homeomorphic.* If {lean}`ϖ` and {lean}`ϖ'` define the same subset $`\mathcal{Y}` of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`, as they do when they generate ideals with the
same radical ({name}`spaY_eq_of_radical_eq`), then the identity of $`\mathcal{Y}` descends to a
homeomorphism of the Frobenius orbit spaces, because the two Frobenius actions agree. -/
def spaXCongr (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))
    (h : spaY p ϖ = spaY p ϖ') : spaX hI ≃ₜ spaX hI' where
  toFun := spaXMap hI hI' h
  invFun := spaXMap hI' hI h.symm
  left_inv := spaXMap_spaXMap hI hI' h
  right_inv := spaXMap_spaXMap hI' hI h.symm
  continuous_toFun := continuous_spaXMap hI hI' h
  continuous_invFun := continuous_spaXMap hI' hI h.symm

/-- The homeomorphism of orbit spaces sends the orbit of a point of $`\mathcal{Y}` to its orbit. -/
@[simp]
theorem spaXCongr_quotientMap
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))
    (h : spaY p ϖ = spaY p ϖ') (v : spaY p ϖ) :
    spaXCongr hI hI' h (quotientMap hI v) = quotientMap hI' ⟨v.val, h ▸ v.property⟩ :=
  spaXMap_quotientMap hI hI' h v

/-- The inverse of the homeomorphism of orbit spaces is the homeomorphism in the other direction. -/
@[simp]
theorem spaXCongr_symm
    (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
    (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))
    (h : spaY p ϖ = spaY p ϖ') : (spaXCongr hI hI' h).symm = spaXCongr hI' hI h.symm := (rfl)

/-! ### The pre-adic spaces $`\mathcal{X}` -/

section SpaXPreAdic

open _root_.CategoryTheory

variable [IsTopologicalRing (WittVector p R)] (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))

/-- *The identification of the two pre-adic spaces $`\mathcal{Y}` intertwines their Frobenius
endomorphisms*: both are restrictions of the automorphism of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` induced by $`\varphi`.
-/
@[reassoc]
theorem spaYPreAdicSpaceCongr_hom_comp_spaYFrobenius (h : spaY p ϖ = spaY p ϖ') :
    (spaYPreAdicSpaceCongr P hI hI' h).hom ≫ spaYFrobenius P hI' =
      spaYFrobenius P hI ≫ (spaYPreAdicSpaceCongr P hI hI' h).hom := by
  -- the codomain of the inclusion of `𝒴` is not syntactically the space of `Spa(𝕎 R, 𝕎 R)`, so the
  -- monomorphism instance of the inclusion is supplied by hand
  have : Mono ((spaPreAdicSpace P hI').ofRestrict (isOpenEmbedding_spaYInclusion p ϖ')) :=
    @PreAdicSpace.IsOpenImmersion.mono _ _ _ (PreAdicSpace.IsOpenImmersion.ofRestrict _ _)
  -- after composing with the inclusion `ι'` of `𝒴` into `Spa(𝕎 R, 𝕎 R)`, both sides are the
  -- inclusion followed by Frobenius on `Spa(𝕎 R, 𝕎 R)`; the two Frobenius automorphisms defined
  -- from `ϖ` and from `ϖ'` differ only in proofs of continuity
  refine (cancel_mono ((spaPreAdicSpace P hI').ofRestrict (isOpenEmbedding_spaYInclusion p ϖ'))).mp
    ((Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (spaYFrobenius_comp_ofRestrict P hI')).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (spaYPreAdicSpaceCongr_hom_ofRestrict P hI hI' h)).trans <|
          (spaYFrobenius_comp_ofRestrict P hI).symm.trans <|
            (congrArg (_ ≫ ·) (spaYPreAdicSpaceCongr_hom_ofRestrict P hI hI' h).symm).trans
              (Category.assoc _ _ _).symm)

/-- The inverse of {name}`spaYPreAdicSpaceCongr` also intertwines the Frobenius endomorphisms. -/
@[reassoc]
theorem spaYPreAdicSpaceCongr_inv_comp_spaYFrobenius (h : spaY p ϖ = spaY p ϖ') :
    (spaYPreAdicSpaceCongr P hI hI' h).inv ≫ spaYFrobenius P hI =
      spaYFrobenius P hI' ≫ (spaYPreAdicSpaceCongr P hI hI' h).inv := by
  rw [Iso.inv_comp_eq, spaYPreAdicSpaceCongr_hom_comp_spaYFrobenius_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- *The pre-adic spaces $`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` for two
pseudouniformisers are isomorphic.* If {lean}`ϖ` and {lean}`ϖ'` define the same subset
$`\mathcal{Y}` of $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`, as they do when they generate
ideals with the same radical ({name}`spaY_eq_of_radical_eq`), and $`\mathcal{O}_{\mathcal{Y}}` is a
sheaf, then the identification {name}`spaYPreAdicSpaceCongr` of the two pre-adic spaces
$`\mathcal{Y}` descends to an isomorphism in $`\mathcal{V}^{\mathrm{pre}}` of the Frobenius
quotients, by their universal property ({name}`isColimitQuotientPreAdicCofork`). On points it is the
homeomorphism {name}`spaXCongr` ({forward}`spaXPreAdicSpaceCongr_hom_base`). -/
def spaXPreAdicSpaceCongr (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) :
    spaXPreAdicSpace P hI hY ≅
      spaXPreAdicSpace P hI' (isSheaf_spaYPresheaf_of_spaY_eq P h hY) where
  hom := quotientPreAdicDesc ((spaYPreAdicSpaceCongr P hI hI' h).hom ≫ quotientPreAdicHom P hI' _)
    hY (by rw [← spaYPreAdicSpaceCongr_hom_comp_spaYFrobenius_assoc,
      spaYFrobenius_comp_quotientPreAdicHom])
  inv := quotientPreAdicDesc ((spaYPreAdicSpaceCongr P hI hI' h).inv ≫ quotientPreAdicHom P hI hY)
    _ (by rw [← spaYPreAdicSpaceCongr_inv_comp_spaYFrobenius_assoc,
      spaYFrobenius_comp_quotientPreAdicHom])
  hom_inv_id := quotientPreAdicHom_hom_ext (by simp)
  inv_hom_id := quotientPreAdicHom_hom_ext (by simp)

/-- The isomorphism of the pre-adic spaces $`\mathcal{X}` is induced by the identification of the
pre-adic spaces $`\mathcal{Y}`. -/
@[reassoc (attr := simp)]
theorem quotientPreAdicHom_comp_spaXPreAdicSpaceCongr_hom (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) :
    quotientPreAdicHom P hI hY ≫ (spaXPreAdicSpaceCongr P hI hI' h hY).hom =
      (spaYPreAdicSpaceCongr P hI hI' h).hom ≫ quotientPreAdicHom P hI' _ :=
  quotientPreAdicHom_comp_quotientPreAdicDesc ..

/-- On points, the isomorphism of the pre-adic spaces $`\mathcal{X}` is the homeomorphism
{name}`spaXCongr` of the orbit spaces. -/
@[simp]
theorem spaXPreAdicSpaceCongr_hom_base (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) (x : spaX hI) :
    (spaXPreAdicSpaceCongr P hI hI' h hY).hom.base x = spaXCongr hI hI' h x := by
  induction x using spaX.inductionOn with
  | h v =>
    have hc := congrArg (fun f ↦ f.base v)
      (quotientPreAdicHom_comp_spaXPreAdicSpaceCongr_hom P hI hI' h hY)
    rw [spaXCongr_quotientMap]
    exact (congrArg _ (quotientPreAdicHom_base_eq_quotientMap hY v)).symm.trans
      (hc.trans ((quotientPreAdicHom_base_eq_quotientMap _ _).trans
        (congrArg (quotientMap hI')
          (Subtype.ext (spaYPreAdicSpaceCongr_hom_base_val P hI hI' h v)))))

end SpaXPreAdic

/-! ### Frobenius on the adic spaces $`\mathcal{Y}`, and the adic spaces $`\mathcal{X}` -/

section Adic

open _root_.CategoryTheory

variable [IsTopologicalRing (WittVector p R)] (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  (hI' : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}))

/-- *The identification of the two adic spaces $`\mathcal{Y}` intertwines Frobenius.* -/
@[reassoc]
theorem spaYAdicSpaceCongr_hom_comp_spaYAdicFrobenius (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) :
    (spaYAdicSpaceCongr P hI hI' h hY).hom ≫ spaYAdicFrobenius P hI' _ =
      spaYAdicFrobenius P hI hY ≫ (spaYAdicSpaceCongr P hI hI' h hY).hom :=
  ObjectProperty.hom_ext _ (by
    simp only [ObjectProperty.FullSubcategory.comp_hom, spaYAdicFrobenius_hom,
      spaYAdicSpaceCongr_hom_hom]
    exact spaYPreAdicSpaceCongr_hom_comp_spaYFrobenius P hI hI' h)

/-- The inverse of {name}`spaYAdicSpaceCongr` also intertwines Frobenius. -/
@[reassoc]
theorem spaYAdicSpaceCongr_inv_comp_spaYAdicFrobenius (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) :
    (spaYAdicSpaceCongr P hI hI' h hY).inv ≫ spaYAdicFrobenius P hI hY =
      spaYAdicFrobenius P hI' _ ≫ (spaYAdicSpaceCongr P hI hI' h hY).inv := by
  rw [Iso.inv_comp_eq, spaYAdicSpaceCongr_hom_comp_spaYAdicFrobenius_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- *The adic Fargues–Fontaine curves $`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` for two
pseudouniformisers are isomorphic.* If {lean}`ϖ` and {lean}`ϖ'` define the same subset
$`\mathcal{Y}` of $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`, as they do when they generate
ideals with the same radical ({name}`spaY_eq_of_radical_eq`), and $`\mathcal{O}_{\mathcal{Y}}` is a
sheaf, then the isomorphism {name}`spaXPreAdicSpaceCongr` of pre-adic spaces is an isomorphism in
the full subcategory $`(\mathrm{Adic})`. It is the isomorphism induced by {name}`spaYAdicSpaceCongr`
on the quotients by Frobenius ({forward}`quotientAdicHom_comp_spaXAdicSpaceCongr_hom`), and on
points it is the homeomorphism {name}`spaXCongr` of orbit spaces
({name}`spaXPreAdicSpaceCongr_hom_base`). When {lean}`R` is perfect of characteristic {lean}`p` and
is the ring of integers of a valuation $`v` on a field, and $`0 < v(\varpi) < 1`,
$`\mathcal{O}_{\mathcal{Y}}` is a sheaf by {name}`isSheaf_spaYPresheaf`. -/
def spaXAdicSpaceCongr (h : spaY p ϖ = spaY p ϖ') (hY : (spaYPresheaf P ϖ).IsSheaf) :
    spaXAdicSpace P hI hY ≅
      spaXAdicSpace P hI' (isSheaf_spaYPresheaf_of_spaY_eq P h hY) :=
  ObjectProperty.isoMk _ (spaXPreAdicSpaceCongr P hI hI' h hY)

/-- The morphism of pre-adic spaces underlying {name}`spaXAdicSpaceCongr` is
{name}`spaXPreAdicSpaceCongr`. -/
@[simp]
theorem spaXAdicSpaceCongr_hom_hom (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) :
    (spaXAdicSpaceCongr P hI hI' h hY).hom.hom = (spaXPreAdicSpaceCongr P hI hI' h hY).hom :=
  (rfl)

/-- The morphism of pre-adic spaces underlying the inverse of {name}`spaXAdicSpaceCongr` is the
inverse of {name}`spaXPreAdicSpaceCongr`. -/
@[simp]
theorem spaXAdicSpaceCongr_inv_hom (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) :
    (spaXAdicSpaceCongr P hI hI' h hY).inv.hom = (spaXPreAdicSpaceCongr P hI hI' h hY).inv :=
  (rfl)

/-- *The isomorphism of the adic spaces $`\mathcal{X}` is induced by the identification of the adic
spaces $`\mathcal{Y}`*: it commutes with the projections $`\mathcal{Y} \to \mathcal{X}`. Together
with the universal property of $`\mathcal{X}` ({name}`isColimitQuotientAdicCofork`) this determines
it. -/
@[reassoc (attr := simp)]
theorem quotientAdicHom_comp_spaXAdicSpaceCongr_hom (h : spaY p ϖ = spaY p ϖ')
    (hY : (spaYPresheaf P ϖ).IsSheaf) :
    quotientAdicHom P hI hY ≫ (spaXAdicSpaceCongr P hI hI' h hY).hom =
      (spaYAdicSpaceCongr P hI hI' h hY).hom ≫ quotientAdicHom P hI' _ :=
  ObjectProperty.hom_ext _ (by
    simp only [ObjectProperty.FullSubcategory.comp_hom, quotientAdicHom_hom,
      spaXAdicSpaceCongr_hom_hom, spaYAdicSpaceCongr_hom_hom]
    exact quotientPreAdicHom_comp_spaXPreAdicSpaceCongr_hom P hI hI' h hY)

/-- Over the ring of integers `𝒪_F` of a nonarchimedean normed field `F`, perfect of characteristic
`p`, any two pseudouniformisers `ϖ` and `ϖ'` give isomorphic adic spaces `𝒳`, with no sheaf
hypothesis: `𝒪_𝒴` is a sheaf by `isSheaf_spaYPresheaf`, and `ϖ` and `ϖ'` define the same `𝒴`. -/
example {F : Type*} [NormedField F] [IsUltrametricDist F] [Algebra R F]
    (hv : (NormedField.valuation (K := F)).Integers R) (hϖ₀ : ϖ ≠ 0)
    (hϖ : ‖algebraMap R F ϖ‖ < 1) (hϖ'₀ : ϖ' ≠ 0) (hϖ' : ‖algebraMap R F ϖ'‖ < 1) :
    spaXAdicSpace P hI (isSheaf_spaYPresheaf hI hv hϖ₀ (by simpa [← NNReal.coe_lt_coe] using hϖ)) ≅
      spaXAdicSpace P hI' (isSheaf_spaYPresheaf hI' hv hϖ'₀
        (by simpa [← NNReal.coe_lt_coe] using hϖ')) :=
  spaXAdicSpaceCongr P hI hI'
    (spaY_eq_of_radical_eq (hv.radical_span_singleton_eq_of_norm_lt_one hϖ₀ hϖ hϖ'₀ hϖ')) _

end Adic

end TauCeti.FarguesFontaine
