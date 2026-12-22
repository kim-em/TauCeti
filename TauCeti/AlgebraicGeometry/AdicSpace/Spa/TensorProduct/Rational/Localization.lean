/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.BaseChange
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedRationalSubset
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Rational.Basic
public import TauCeti.RingTheory.Huber.TensorProduct.Rational.Base.Pair
public import TauCeti.RingTheory.Huber.TensorProduct.Rational.Pair
public import TauCeti.RingTheory.Huber.TensorProduct.Rational.Presentation
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.PlusComparison
import TauCeti.Topology.Homeomorph.SetCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational localisations and adic spectra of completed tensor products

Let $`f : (A, A^+) \to (B, B^+)` and $`g : (A, A^+) \to (C, C^+)` be adic morphisms of Huber pairs,
$`(D, D^+) = (B, B^+) \hat{\otimes}_A (C, C^+)` their completed tensor product, and $`p_B`, $`p_C`
the maps on $`\operatorname{Spa}` induced by
{forward_lean (ns := TauCeti.Huber.Pair.completedTensor)}`inl` and
{forward_lean (ns := TauCeti.Huber.Pair.completedTensor)}`inr`. Given rational subsets
$`W = R(T_0/s_0) \subseteq \operatorname{Spa}(A, A^+)`,
$`U = R(T/s) \subseteq \operatorname{Spa}(B, B^+)` and
$`V = R(T'/s') \subseteq \operatorname{Spa}(C, C^+)` with $`\operatorname{Spa}(f)(U) \subseteq W`
and $`\operatorname{Spa}(g)(V) \subseteq W`, this file establishes (without completeness,
Hausdorffness or sheafiness hypotheses):

1. *Comparison of completed rational-localisation pairs*
   ({forward (full := TauCeti.Huber.Pair.completedTensor.rationalRingEquiv)}`completedTensor.rationalRingEquiv`,
   {forward (full := TauCeti.Huber.Pair.completedTensor.isHomeomorph_rationalRingEquiv)}`completedTensor.isHomeomorph_rationalRingEquiv`,
   {forward (full := TauCeti.Huber.Pair.completedTensor.map_plus_rationalRingEquiv)}`completedTensor.map_plus_rationalRingEquiv`,
   {forward (full := TauCeti.Huber.Pair.completedTensor.rationalRingEquiv_toCompletion_tmul)}`completedTensor.rationalRingEquiv_toCompletion_tmul`):
   along $`O(W) \to O(U)` and $`O(W) \to O(V)`, for presentations $`b` on $`B` and $`c` on $`C`
   whose numerator finsets $`\operatorname{num}(b)` and $`\operatorname{num}(c)` generate open
   ideals, and any presentation $`d` of $`p_B^{-1}(U) \cap p_C^{-1}(V)` on $`D`,
   $`O(U) \hat{\otimes}_{O(W)} O(V) \simeq_{+*} O_D(d)` topologically and on rings of integral
   elements, sending $`\rho_B(b) \otimes \rho_C(c)` to $`\rho_D(b \otimes c)`.
2. *Homeomorphism and rational-subset bijection on $`\operatorname{Spa}`*
   ({forward (full := TauCeti.Huber.Pair.completedTensor.rationalSpaHomeomorph)}`completedTensor.rationalSpaHomeomorph`,
   {forward (full := TauCeti.Huber.Pair.completedTensor.rationalSpaHomeomorph_val)}`completedTensor.rationalSpaHomeomorph_val`,
   {forward (full := TauCeti.Huber.Pair.completedTensor.bijOn_preimage_rationalSpaHomeomorph_spaRationalFamily)}`completedTensor.bijOn_preimage_rationalSpaHomeomorph_spaRationalFamily`):
   $`\operatorname{Spa}(O(U) \hat{\otimes}_{O(W)} O(V)) \simeq_{t} p_B^{-1}(U) \cap p_C^{-1}(V)`,
   bijecting rational subsets of $`\operatorname{Spa}(D, D^+)` inside
   $`p_B^{-1}(U) \cap p_C^{-1}(V)` onto
   {name (full := TauCeti.ValuationSpectrum.spaRationalFamily)}`spaRationalFamily`.

See {module}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Rational.Basic` for the preimage
and rational-intersection formulas.

## Main definitions

* {forward}`TauCeti.Huber.Pair.completedTensor.rationalRingEquiv`: topological ring equivalence
  $`O(U) \hat{\otimes}_{O(W)} O(V) \simeq_{+*} O_D(d)`.
* {forward}`TauCeti.Huber.Pair.completedTensor.rationalSpaHomeomorph`: induced homeomorphism
  $`\operatorname{Spa}(O(U) \hat{\otimes}_{O(W)} O(V)) \simeq_{t} p_B^{-1}(U) \cap p_C^{-1}(V)`.

## Main results

* {forward}`TauCeti.Huber.Pair.completedTensor.isHomeomorph_rationalRingEquiv`,
  {forward (full := TauCeti.Huber.Pair.completedTensor.map_plus_rationalRingEquiv)}`map_plus_rationalRingEquiv`,
  {forward (full := TauCeti.Huber.Pair.completedTensor.rationalRingEquiv_inl_toCompletionLoc)}`rationalRingEquiv_inl_toCompletionLoc`,
  {forward (full := TauCeti.Huber.Pair.completedTensor.rationalRingEquiv_inr_toCompletionLoc)}`rationalRingEquiv_inr_toCompletionLoc`,
  {forward (full := TauCeti.Huber.Pair.completedTensor.rationalRingEquiv_symm_toCompletionLoc_inl)}`rationalRingEquiv_symm_toCompletionLoc_inl`,
  {forward (full := TauCeti.Huber.Pair.completedTensor.rationalRingEquiv_symm_toCompletionLoc_inr)}`rationalRingEquiv_symm_toCompletionLoc_inr`,
  {forward (full := TauCeti.Huber.Pair.completedTensor.rationalRingEquiv_toCompletion_tmul)}`rationalRingEquiv_toCompletion_tmul`,
  and
  {forward (full := TauCeti.Huber.Pair.completedTensor.rationalSubset_interPresentation_eq)}`rationalSubset_interPresentation_eq`:
  topological, plus-ring, generator, pure-tensor, and presentation-comparison properties of
  {forward (full := TauCeti.Huber.Pair.completedTensor.rationalRingEquiv)}`rationalRingEquiv`.
* {forward}`TauCeti.Huber.Pair.completedTensor.rationalSpaHomeomorph_eq_trans`,
  {forward (full := TauCeti.Huber.Pair.completedTensor.rationalSpaHomeomorph_val)}`rationalSpaHomeomorph_val`,
  and
  {forward (full := TauCeti.Huber.Pair.completedTensor.bijOn_preimage_rationalSpaHomeomorph_spaRationalFamily)}`bijOn_preimage_rationalSpaHomeomorph_spaRationalFamily`:
  decomposition, valuation pullback formula, and rational-subset bijection for
  {forward (full := TauCeti.Huber.Pair.completedTensor.rationalSpaHomeomorph)}`rationalSpaHomeomorph`.

## References

* K. S. Kedlaya and R. Liu, _Relative p-adic Hodge theory: foundations_, Astérisque 371 (2015),
  §2.4, after Definition 2.4.12.
* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217 (1994),
  §1, Lemma 1.5(ii) and §3, Proposition 3.7.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §7.5, Lemma 7.46(3) and
  §8.1, Lemma 8.1 and Proposition 8.2.
-/

public section

open UniformSpace TensorProduct

namespace TauCeti.Huber.Pair

open CompletedTensor PairOfDefinition ValuationSpectrum
open scoped Pointwise

open UniformSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition in
local macro "withLoc " P:term:max T:term:max s:term:max S:term:max hden:term:max
    " in " t:term : term =>
  `(letI := locUniformSpace $P $T $s $S $hden
    letI := isUniformAddGroup_locUniformSpace $P $T $s $S $hden
    letI := isTopologicalRing_locUniformSpace $P $T $s $S $hden
    $t)

open UniformSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition in
local macro "withLocPres " P:term:max p:term:max " in " t:term : term =>
  `(withLoc $P ($p).num ($p).den _ ($p).hasDenominatorPower in
    letI := isHuberRing_completion_locTopology $P ($p).num ($p).den _ ($p).hasDenominatorPower
    $t)

open UniformSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition in
local macro "withFourPres " PA:term:max a:term:max PB:term:max b:term:max
    PC:term:max c:term:max PD:term:max d:term:max " in " t:term : term =>
  `(withLocPres $PA $a in withLocPres $PB $b in withLocPres $PC $c in
    withLoc $PD ($d).num ($d).den _ ($d).hasDenominatorPower in $t)

open UniformSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition in
local macro "withRationalCtx "
    PA:term:max UA:term:max hPA:term:max a:term:max
    PB:term:max UB:term:max hPB:term:max b:term:max
    PC:term:max UC:term:max hPC:term:max c:term:max
    PD:term:max d:term:max f:term:max g:term:max
    hf_alg:term:max hg_alg:term:max hf:term:max hg:term:max " in " t:term : term =>
  `(withFourPres $PA $a $PB $b $PC $c $PD $d in
    haveI : IsAdicHom ($f).toRingHom := $hf_alg ▸ inferInstance
    haveI : IsAdicHom ($g).toRingHom := $hg_alg ▸ inferInstance
    let f₀ := pairHomOfSpaComapImageSubset $PA $UA $hPA ($a).num ($a).den _
      ($a).hasDenominatorPower $PB $UB $hPB ($b).num ($b).den _ ($b).hasDenominatorPower $f $hf
    let g₀ := pairHomOfSpaComapImageSubset $PA $UA $hPA ($a).num ($a).den _
      ($a).hasDenominatorPower $PC $UC $hPC ($c).num ($c).den _ ($c).hasDenominatorPower $g $hg
    letI := f₀.toRingHom.toAlgebra
    letI := g₀.toRingHom.toAlgebra
    haveI : IsAdicHom (algebraMap (Completion (Localization.Away ($a).den))
        (Completion (Localization.Away ($b).den))) :=
      isAdicHom_pairHomOfSpaComapImageSubset $PA $UA $hPA ($a).num ($a).den _
        ($a).hasDenominatorPower $PB $UB $hPB ($b).num ($b).den _ ($b).hasDenominatorPower $f $hf
    haveI : IsAdicHom (algebraMap (Completion (Localization.Away ($a).den))
        (Completion (Localization.Away ($c).den))) :=
      isAdicHom_pairHomOfSpaComapImageSubset $PA $UA $hPA ($a).num ($a).den _
        ($a).hasDenominatorPower $PC $UC $hPC ($c).num ($c).den _ ($c).hasDenominatorPower $g $hg
    $t)

open UniformSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition in
open scoped Pointwise in
local macro "withInterLoc " A:term:max B:term:max C:term:max
    PB:term:max b:term:max hb:term:max PC:term:max c:term:max hc:term:max PD:term:max
    d₀:ident " in " t:term : term =>
  `(letI := Classical.decEq (CompletedTensor $A $B $C)
    let $d₀ := CompletedTensor.interPresentation $PD ($b).den ($c).den $hb $hc
    withLocPres $PB $b in withLocPres $PC $c in
    letI : Algebra $A (Completion (Localization.Away ($b).den)) :=
      ((toCompletionLoc $PB ($b).num ($b).den _ ($b).hasDenominatorPower).comp
        (algebraMap $A $B)).toAlgebra
    letI : Algebra $A (Completion (Localization.Away ($c).den)) :=
      ((toCompletionLoc $PC ($c).num ($c).den _ ($c).hasDenominatorPower).comp
        (algebraMap $A $C)).toAlgebra
    haveI : IsAdicHom (algebraMap $A (Completion (Localization.Away ($b).den))) :=
      IsAdicHom.comp (isAdicHom_toCompletionLoc $PB ($b).num ($b).den _ ($b).hasDenominatorPower)
        (inferInstanceAs (IsAdicHom (algebraMap $A $B)))
    haveI : IsAdicHom (algebraMap $A (Completion (Localization.Away ($c).den))) :=
      IsAdicHom.comp (isAdicHom_toCompletionLoc $PC ($c).num ($c).den _ ($c).hasDenominatorPower)
        (inferInstanceAs (IsAdicHom (algebraMap $A $C)))
    withLoc $PD _ _ _ ($d₀).hasDenominatorPower in
    letI := isHuberRing_completion_locTopology $PD _ _ _ ($d₀).hasDenominatorPower
    $t)

open TauCeti.Huber.PairOfDefinition in
local macro "locPairPres " P:term:max U:term:max hP:term:max p:term:max : term =>
  `(rationalLocalizationPair $P $U $hP ($p).num ($p).den _ ($p).hasDenominatorPower)

open TauCeti.Huber.Pair TauCeti.ValuationSpectrum in
local macro "interPreimage " A:term:max UB:term:max UC:term:max b:term:max c:term:max : term =>
  `((completedTensor.inl $A $UB $UC).spaComap ⁻¹'
      (Subtype.val ⁻¹' rationalSubset ($UB).plus ($b).num ($b).den) ∩
    (completedTensor.inr $A $UB $UC).spaComap ⁻¹'
      (Subtype.val ⁻¹' rationalSubset ($UC).plus ($c).num ($c).den))

section RationalEquiv

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [IsHuberRing A] [IsHuberRing B] [IsHuberRing C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
  (PA : PairOfDefinition A) (UA : Pair A) (hPA : PA.ringOfDefinition ≤ UA.plus)
  (a : PA.Presentation)
  (PB : PairOfDefinition B) (UB : Pair B) (hPB : PB.ringOfDefinition ≤ UB.plus)
  (b : PB.Presentation) (hb : IsOpen (Ideal.span (b.num : Set B) : Set B))
  (PC : PairOfDefinition C) (UC : Pair C) (hPC : PC.ringOfDefinition ≤ UC.plus)
  (c : PC.Presentation) (hc : IsOpen (Ideal.span (c.num : Set C) : Set C))
  (PD : PairOfDefinition (CompletedTensor A B C))
  (hPD : PD.ringOfDefinition ≤ (UB.completedTensor A UC).plus) (d : PD.Presentation)
  (hd_open : IsOpen (Ideal.span (d.num : Set (CompletedTensor A B C)) :
    Set (CompletedTensor A B C)))
  (f : Hom UA UB) (g : Hom UA UC)
  (hf_alg : f.toRingHom = algebraMap A B) (hg_alg : g.toRingHom = algebraMap A C)
  (hf : f.spaComap '' (Subtype.val ⁻¹' rationalSubset UB.plus b.num b.den) ⊆
    Subtype.val ⁻¹' rationalSubset UA.plus a.num a.den)
  (hg : g.spaComap '' (Subtype.val ⁻¹' rationalSubset UC.plus c.num c.den) ⊆
    Subtype.val ⁻¹' rationalSubset UA.plus a.num a.den)
  (hd : (Subtype.val ⁻¹' rationalSubset (UB.completedTensor A UC).plus d.num d.den :
      Set (spa (UB.completedTensor A UC).plus)) = interPreimage A UB UC b c)

omit [IsHuberRing A] in
include hb hc hd in
/-- The rational subset presented by {name}`interPresentation` equals that of any presentation
{lean}`d` of $`p_B^{-1}(U) \cap p_C^{-1}(V)`. -/
theorem completedTensor.rationalSubset_interPresentation_eq
    [inst : DecidableEq (CompletedTensor A B C)] :
    rationalSubset (UB.completedTensor A UC).plus
        (interPresentation PD b.den c.den hb hc).num
        (interPresentation PD b.den c.den hb hc).den =
      rationalSubset (UB.completedTensor A UC).plus d.num d.den := by
  refine rationalSubset_eq_of_spaBasicOpen_eq (SetLike.ext fun v ↦ ?_)
  have h := Set.ext_iff.mp
    ((completedTensor.inl_preimage_inter_inr_preimage_rationalSubset UB UC b.num b.den
      c.num c.den).symm.trans hd.symm) v
  -- `inl_preimage_inter_inr_preimage_rationalSubset` uses `Classical.propDecidable` for `Finset`
  -- operations on `CompletedTensor A B C`, whereas `interPresentation` takes
  -- `[inst : DecidableEq _]`.
  have hdec : inst = fun x y ↦ Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hdec
  simpa only [mem_spaBasicOpen, Set.mem_preimage, interPresentation_num,
    interPresentation_den] using h

include hb hc hd in
/-- *Topological ring isomorphism $`O(U) \hat{\otimes}_{O(W)} O(V) \simeq_{+*} O_D(d)`* for
presentations {lean}`a`, {lean}`b`, {lean}`c` of $`W \subseteq \operatorname{Spa}(A, A^+)`,
$`U \subseteq \operatorname{Spa}(B, B^+)`, $`V \subseteq \operatorname{Spa}(C, C^+)` with
{lean}`b.num` and {lean}`c.num` generating open ideals in {lean}`B` and {lean}`C`,
$`\operatorname{Spa}(f)(U) \subseteq W`, $`\operatorname{Spa}(g)(V) \subseteq W`, and any
presentation {lean}`d` on $`D = B \hat{\otimes}_A C` representing $`p_B^{-1}(U) \cap p_C^{-1}(V)`.
-/
noncomputable def completedTensor.rationalRingEquiv :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    CompletedTensor (Completion (Localization.Away a.den))
      (Completion (Localization.Away b.den))
      (Completion (Localization.Away c.den)) ≃+* Completion (Localization.Away d.den) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
  withInterLoc A B C PB b hb PC c hc PD d₀ in
  ((completionLocBaseEquiv PA a.num a.den _ a.hasDenominatorPower _ _
      (pairHomOfSpaComapImageSubset PA UA hPA a.num a.den _ a.hasDenominatorPower
        PB UB hPB b.num b.den _ b.hasDenominatorPower f hf).continuous_toRingHom
      (pairHomOfSpaComapImageSubset PA UA hPA a.num a.den _ a.hasDenominatorPower
        PC UC hPC c.num c.den _ c.hasDenominatorPower g hg).continuous_toRingHom
      (by rw [toRingHom_pairHomOfSpaComapImageSubset_comp_toCompletionLoc, hf_alg,
        RingHom.algebraMap_toAlgebra])
      (by rw [toRingHom_pairHomOfSpaComapImageSubset_comp_toCompletionLoc, hg_alg,
        RingHom.algebraMap_toAlgebra])).trans
    (completionLocEquiv PB b.num b.den _ b.hasDenominatorPower
      PC c.num c.den _ c.hasDenominatorPower PD _ d₀.hasDenominatorPower)).trans
    (presentationRingEquivOfEq PD (UB.completedTensor A UC).plus
      (UB.completedTensor A UC).isRingOfIntegralElements.isPowerBounded_of_mem
      d₀.num d₀.den _ d₀.hasDenominatorPower d.num d.den _ d.hasDenominatorPower
      (completedTensor.rationalSubset_interPresentation_eq PB UB b hb PC UC c hc PD d hd))

/-- {name}`completedTensor.rationalRingEquiv` is continuous. -/
theorem completedTensor.continuous_rationalRingEquiv :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    Continuous (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc
      PD d f g hf_alg hg_alg hf hg hd) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
  withInterLoc A B C PB b hb PC c hc PD d₀ in by
    dsimp only [completedTensor.rationalRingEquiv]
    rw [RingEquiv.coe_trans, RingEquiv.coe_trans]
    exact (continuous_presentationRingEquivOfEq PD (UB.completedTensor A UC).plus _
        d₀.num d₀.den _ d₀.hasDenominatorPower d.num d.den _ d.hasDenominatorPower _).comp
      ((continuous_completionLocEquiv PB b.num b.den _ b.hasDenominatorPower
          PC c.num c.den _ c.hasDenominatorPower PD _ d₀.hasDenominatorPower).comp
        (continuous_completionLocBaseEquiv PA a.num a.den _ a.hasDenominatorPower _ _ _ _ _ _))

/-- The inverse of {name}`completedTensor.rationalRingEquiv` is continuous. -/
theorem completedTensor.continuous_rationalRingEquiv_symm :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    Continuous (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc
      PD d f g hf_alg hg_alg hf hg hd).symm :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
  withInterLoc A B C PB b hb PC c hc PD d₀ in by
    dsimp only [completedTensor.rationalRingEquiv]
    rw [RingEquiv.symm_trans, RingEquiv.symm_trans, RingEquiv.coe_trans, RingEquiv.coe_trans]
    exact ((continuous_completionLocBaseEquiv_symm PA a.num a.den _ a.hasDenominatorPower _ _ _ _ _
        _).comp
      (continuous_completionLocEquiv_symm PB b.num b.den _ b.hasDenominatorPower
        PC c.num c.den _ c.hasDenominatorPower PD _ d₀.hasDenominatorPower)).comp
      (continuous_presentationRingEquivOfEq_symm PD (UB.completedTensor A UC).plus _
        d₀.num d₀.den _ d₀.hasDenominatorPower d.num d.den _ d.hasDenominatorPower _)

/-- {name}`completedTensor.rationalRingEquiv` is a homeomorphism. -/
theorem completedTensor.isHomeomorph_rationalRingEquiv :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    IsHomeomorph (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc
      PD d f g hf_alg hg_alg hf hg hd) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
      hf_alg hg_alg hf hg hd).toEquiv.isHomeomorph_iff.mpr
      ⟨completedTensor.continuous_rationalRingEquiv ..,
        completedTensor.continuous_rationalRingEquiv_symm PA UA hPA a PB UB hPB b hb PC UC hPC c hc
          PD d f g hf_alg hg_alg hf hg hd⟩

include hPD in
/-- {name}`completedTensor.rationalRingEquiv` carries the completed tensor plus ring of $`O(U)` and
$`O(V)` over $`O(W)` onto {name}`completedPlusSubring` of {lean}`d`. -/
theorem completedTensor.map_plus_rationalRingEquiv :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    (((locPairPres PB UB hPB b).completedTensor (Completion (Localization.Away a.den))
        (locPairPres PC UC hPC c)).plus.map
      (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
        hf_alg hg_alg hf hg hd : _ →+* _)) =
      completedPlusSubring PD (UB.completedTensor A UC).plus d.num d.den _ d.hasDenominatorPower :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
  withInterLoc A B C PB b hb PC c hc PD d₀ in by
    dsimp only [completedTensor.rationalRingEquiv]
    rw [← RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_trans', RingEquiv.toRingHom_trans',
      ← Subring.map_map, ← Subring.map_map,
      completedTensor.map_plus_completionLocBaseEquiv PA a.num a.den _ a.hasDenominatorPower,
      completedTensor.map_plus_completionLocEquiv PB UB b.num b.den _ b.hasDenominatorPower
        PC UC c.num c.den _ c.hasDenominatorPower PD _ d₀.hasDenominatorPower hPB hPC hPD,
      rationalLocalizationPair_plus]
    exact map_completedPlusSubring_presentationRingEquivOfEq PD (UB.completedTensor A UC).plus
      (fun j _ ↦ hPD j.property)
      (UB.completedTensor A UC).isRingOfIntegralElements.isPowerBounded_of_mem
      d₀.num d₀.den _ d₀.hasDenominatorPower d.num d.den _ d.hasDenominatorPower _

/-- {name}`completedTensor.rationalRingEquiv` sends $`\operatorname{inl}(\rho_B(x))` to
$`\rho_D(\operatorname{inl}(x))`. -/
@[simp] theorem completedTensor.rationalRingEquiv_inl_toCompletionLoc (x : B) :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
        hf_alg hg_alg hf hg hd
        (CompletedTensor.inl (Completion (Localization.Away a.den))
          (Completion (Localization.Away b.den)) (Completion (Localization.Away c.den))
          (algebraMap B (Localization.Away b.den) x : Completion (Localization.Away b.den))) =
      (algebraMap (CompletedTensor A B C) (Localization.Away d.den)
          (CompletedTensor.inl A B C x) :
        Completion (Localization.Away d.den)) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
  withInterLoc A B C PB b hb PC c hc PD d₀ in by
    dsimp only [completedTensor.rationalRingEquiv]
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, completionLocBaseEquiv_inl,
      completionLocEquiv_inl_toCompletionLoc, ← toCompletionLoc_apply PD d₀.num d₀.den]
    simpa only [RingHom.comp_apply, RingHom.coe_coe, toCompletionLoc_apply] using
      RingHom.congr_fun
        (presentationRingEquivOfEq_coe_comp_toCompletionLoc PD (UB.completedTensor A UC).plus _
          d₀.num d₀.den _ d₀.hasDenominatorPower d.num d.den _ d.hasDenominatorPower _) _

/-- {name}`completedTensor.rationalRingEquiv` sends $`\operatorname{inr}(\rho_C(y))` to
$`\rho_D(\operatorname{inr}(y))`. -/
@[simp] theorem completedTensor.rationalRingEquiv_inr_toCompletionLoc (y : C) :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
        hf_alg hg_alg hf hg hd
        (CompletedTensor.inr (Completion (Localization.Away a.den))
          (Completion (Localization.Away b.den)) (Completion (Localization.Away c.den))
          (algebraMap C (Localization.Away c.den) y : Completion (Localization.Away c.den))) =
      (algebraMap (CompletedTensor A B C) (Localization.Away d.den)
          (CompletedTensor.inr A B C y) :
        Completion (Localization.Away d.den)) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
  withInterLoc A B C PB b hb PC c hc PD d₀ in by
    dsimp only [completedTensor.rationalRingEquiv]
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, completionLocBaseEquiv_inr,
      completionLocEquiv_inr_toCompletionLoc, ← toCompletionLoc_apply PD d₀.num d₀.den]
    simpa only [RingHom.comp_apply, RingHom.coe_coe, toCompletionLoc_apply] using
      RingHom.congr_fun
        (presentationRingEquivOfEq_coe_comp_toCompletionLoc PD (UB.completedTensor A UC).plus _
          d₀.num d₀.den _ d₀.hasDenominatorPower d.num d.den _ d.hasDenominatorPower _) _

/-- The inverse of {name}`completedTensor.rationalRingEquiv` sends $`\rho_D(\operatorname{inl}(x))`
to $`\operatorname{inl}(\rho_B(x))`.
-/
@[simp] theorem completedTensor.rationalRingEquiv_symm_toCompletionLoc_inl (x : B) :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
        hf_alg hg_alg hf hg hd).symm
        (algebraMap (CompletedTensor A B C) (Localization.Away d.den)
            (CompletedTensor.inl A B C x) :
          Completion (Localization.Away d.den)) =
      CompletedTensor.inl (Completion (Localization.Away a.den))
        (Completion (Localization.Away b.den)) (Completion (Localization.Away c.den))
        (algebraMap B (Localization.Away b.den) x : Completion (Localization.Away b.den)) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
  withInterLoc A B C PB b hb PC c hc PD d₀ in by
    dsimp only [completedTensor.rationalRingEquiv]
    rw [RingEquiv.symm_trans, RingEquiv.symm_trans, RingEquiv.trans_apply, RingEquiv.trans_apply]
    have hpres := RingHom.congr_fun
      (presentationRingEquivOfEq_symm_coe_comp_toCompletionLoc PD (UB.completedTensor A UC).plus
        (UB.completedTensor A UC).isRingOfIntegralElements.isPowerBounded_of_mem
        d₀.num d₀.den _ d₀.hasDenominatorPower d.num d.den _ d.hasDenominatorPower
        (completedTensor.rationalSubset_interPresentation_eq PB UB b hb PC UC c hc PD d hd))
      (CompletedTensor.inl A B C x)
    simp only [RingHom.comp_apply, RingHom.coe_coe, toCompletionLoc_apply] at hpres
    rw [hpres, completionLocEquiv_symm_toCompletionLoc_inl, completionLocBaseEquiv_symm_inl]

/-- The inverse of {name}`completedTensor.rationalRingEquiv` sends $`\rho_D(\operatorname{inr}(y))`
to $`\operatorname{inr}(\rho_C(y))`.
-/
@[simp] theorem completedTensor.rationalRingEquiv_symm_toCompletionLoc_inr (y : C) :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
        hf_alg hg_alg hf hg hd).symm
        (algebraMap (CompletedTensor A B C) (Localization.Away d.den)
            (CompletedTensor.inr A B C y) :
          Completion (Localization.Away d.den)) =
      CompletedTensor.inr (Completion (Localization.Away a.den))
        (Completion (Localization.Away b.den)) (Completion (Localization.Away c.den))
        (algebraMap C (Localization.Away c.den) y : Completion (Localization.Away c.den)) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
  withInterLoc A B C PB b hb PC c hc PD d₀ in by
    dsimp only [completedTensor.rationalRingEquiv]
    rw [RingEquiv.symm_trans, RingEquiv.symm_trans, RingEquiv.trans_apply, RingEquiv.trans_apply]
    have hpres := RingHom.congr_fun
      (presentationRingEquivOfEq_symm_coe_comp_toCompletionLoc PD (UB.completedTensor A UC).plus
        (UB.completedTensor A UC).isRingOfIntegralElements.isPowerBounded_of_mem
        d₀.num d₀.den _ d₀.hasDenominatorPower d.num d.den _ d.hasDenominatorPower
        (completedTensor.rationalSubset_interPresentation_eq PB UB b hb PC UC c hc PD d hd))
      (CompletedTensor.inr A B C y)
    simp only [RingHom.comp_apply, RingHom.coe_coe, toCompletionLoc_apply] at hpres
    rw [hpres, completionLocEquiv_symm_toCompletionLoc_inr, completionLocBaseEquiv_symm_inr]

/-- *Pure-tensor coefficient formula for {name}`completedTensor.rationalRingEquiv`*:
$`e(\rho_B(x) \otimes \rho_C(y)) = \rho_D(x \otimes y)`. -/
theorem completedTensor.rationalRingEquiv_toCompletion_tmul (x : B) (y : C) :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
        hf_alg hg_alg hf hg hd
        (CompletedTensor.toCompletion (Completion (Localization.Away a.den))
          (Completion (Localization.Away b.den)) (Completion (Localization.Away c.den))
          (toCompletionLoc PB b.num b.den _ b.hasDenominatorPower x ⊗ₜ
            toCompletionLoc PC c.num c.den _ c.hasDenominatorPower y)) =
      toCompletionLoc PD d.num d.den _ d.hasDenominatorPower
        (CompletedTensor.toCompletion A B C (x ⊗ₜ y)) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in by
    simp only [toCompletion_tmul, map_mul, toCompletionLoc_apply,
      completedTensor.rationalRingEquiv_inl_toCompletionLoc,
      completedTensor.rationalRingEquiv_inr_toCompletionLoc, ← Completion.coe_mul]

include hb hc hPD hd in
/-- *Homeomorphism
$`\operatorname{Spa}(O(U) \hat{\otimes}_{O(W)} O(V)) \simeq_{t} p_B^{-1}(U) \cap p_C^{-1}(V)`*
pulling valuations back along $`e^{-1} \circ \rho_D` (Huber 1994, Lemma 1.5(ii); Wedhorn,
Proposition 8.2(2)). -/
noncomputable def completedTensor.rationalSpaHomeomorph :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    spa ((locPairPres PB UB hPB b).completedTensor (Completion (Localization.Away a.den))
        (locPairPres PC UC hPC c)).plus ≃ₜ ↥(interPreimage A UB UC b c) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    ((spaHomeomorphOfRingEquiv
        (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
          hf_alg hg_alg hf hg hd)
        (completedTensor.continuous_rationalRingEquiv ..)
        (completedTensor.continuous_rationalRingEquiv_symm ..)
        (completedTensor.map_plus_rationalRingEquiv (hPD := hPD) ..)).trans
      (spaCompletedLocalizationHomeomorph PD (UB.completedTensor A UC).plus hPD d.num d.den _
        d.hasDenominatorPower)).trans
      (Homeomorph.setCongr hd)

/-- {name}`completedTensor.rationalSpaHomeomorph` is the composite of
{name}`spaHomeomorphOfRingEquiv`, {name}`spaCompletedLocalizationHomeomorph`, and
{name}`Homeomorph.setCongr`. -/
theorem completedTensor.rationalSpaHomeomorph_eq_trans :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    completedTensor.rationalSpaHomeomorph PA UA hPA a PB UB hPB b hb PC UC hPC c hc
        PD hPD d f g hf_alg hg_alg hf hg hd =
      ((spaHomeomorphOfRingEquiv
          (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
            hf_alg hg_alg hf hg hd)
          (completedTensor.continuous_rationalRingEquiv ..)
          (completedTensor.continuous_rationalRingEquiv_symm ..)
          (completedTensor.map_plus_rationalRingEquiv (hPD := hPD) ..)).trans
        (spaCompletedLocalizationHomeomorph PD (UB.completedTensor A UC).plus hPD d.num d.den _
          d.hasDenominatorPower)).trans
        (Homeomorph.setCongr hd) := (rfl)

/-- {name}`completedTensor.rationalSpaHomeomorph` pulls valuations back along
$`e^{-1} \circ \rho_D`. -/
@[simp] theorem completedTensor.rationalSpaHomeomorph_val :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    ∀ v : spa ((locPairPres PB UB hPB b).completedTensor (Completion (Localization.Away a.den))
        (locPairPres PC UC hPC c)).plus,
      ((completedTensor.rationalSpaHomeomorph PA UA hPA a PB UB hPB b hb PC UC hPC c hc
          PD hPD d f g hf_alg hg_alg hf hg hd v).val : Spv (CompletedTensor A B C)) =
        ValuationSpectrum.comap
          ((completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc
              PD d f g hf_alg hg_alg hf hg hd).symm.toRingHom.comp
            (toCompletionLoc PD d.num d.den _ d.hasDenominatorPower)) v.val :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in by
    rw [completedTensor.rationalSpaHomeomorph_eq_trans]
    simp only [Homeomorph.trans_apply, Homeomorph.setCongr_apply,
      spaCompletedLocalizationHomeomorph_apply, spaLocToRationalSubset_val, spaComapLoc_val,
      spaHomeomorphOfRingEquiv_val, ← RingEquiv.toRingHom_eq_coe]
    intro v
    rw [← Function.comp_apply
        (f := ValuationSpectrum.comap (toCompletionLoc PD d.num d.den _ d.hasDenominatorPower)),
      ← ValuationSpectrum.comap_comp]

include hd_open in
/-- Preimage under {name}`completedTensor.rationalSpaHomeomorph` bijects rational subsets of
$`\operatorname{Spa}(D, D^+)` contained in $`p_B^{-1}(U) \cap p_C^{-1}(V)` onto
{name}`spaRationalFamily` of $`\operatorname{Spa}(O(U) \hat{\otimes}_{O(W)} O(V))`. -/
theorem completedTensor.bijOn_preimage_rationalSpaHomeomorph_spaRationalFamily :
    withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in
    Set.BijOn (fun Z : Set (spa (UB.completedTensor A UC).plus) ↦
        completedTensor.rationalSpaHomeomorph PA UA hPA a PB UB hPB b hb PC UC hPC c hc
          PD hPD d f g hf_alg hg_alg hf hg hd ⁻¹' (Subtype.val ⁻¹' Z))
      {Z ∈ spaRationalFamily (UB.completedTensor A UC).plus | Z ⊆ interPreimage A UB UC b c}
      (spaRationalFamily ((locPairPres PB UB hPB b).completedTensor
        (Completion (Localization.Away a.den)) (locPairPres PC UC hPC c)).plus) :=
  withRationalCtx PA UA hPA a PB UB hPB b PC UC hPC c PD d f g hf_alg hg_alg hf hg in by
    have hbij₁ := bijOn_preimage_spaHomeomorphOfRingEquiv_spaRationalFamily
      (completedTensor.rationalRingEquiv PA UA hPA a PB UB hPB b hb PC UC hPC c hc PD d f g
        hf_alg hg_alg hf hg hd)
      (completedTensor.continuous_rationalRingEquiv ..)
      (completedTensor.continuous_rationalRingEquiv_symm ..)
      (completedTensor.map_plus_rationalRingEquiv (hPD := hPD) ..)
    have hbij₂ := bijOn_preimage_spaCompletedLocalizationHomeomorph_spaRationalFamily
      PD (UB.completedTensor A UC).plus hPD d.num d.den hd_open _ d.hasDenominatorPower
    have hdom : {W ∈ spaRationalFamily (UB.completedTensor A UC).plus |
          W ⊆ Subtype.val ⁻¹' rationalSubset (UB.completedTensor A UC).plus d.num d.den} =
        {Z ∈ spaRationalFamily (UB.completedTensor A UC).plus |
          Z ⊆ interPreimage A UB UC b c} := by
      simp only [hd]
    rw [hdom] at hbij₂
    exact (hbij₁.comp hbij₂).congr fun Z _ ↦ by
      rw [completedTensor.rationalSpaHomeomorph_eq_trans]
      ext x
      simp only [Function.comp_apply, Set.mem_preimage, Homeomorph.trans_apply,
        Homeomorph.setCongr_apply]

end RationalEquiv

end TauCeti.Huber.Pair
