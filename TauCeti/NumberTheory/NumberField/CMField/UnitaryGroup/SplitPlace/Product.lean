/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Monoid
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite adelic unitary group at finitely many split places

Let $`E` be a CM field, $`G_f = U(1_n)(\mathbb{A}_f)` its finite adelic unitary group and
$`w : \sigma \to \operatorname{HeightOneSpectrum}(\mathcal{O}_E)` a finite family of finite places
that are pairwise distinct and pairwise non-conjugate: $`w_i \ne w_j` for $`i \ne j` and
$`\operatorname{conj}(w_i) \ne w_j` for all $`i, j` (so every $`w_i` is split). The split-place
embeddings $`\iota_{w_i} : \operatorname{GL}_n(E_{w_i}) \to G_f`
({name}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) have disjoint supports
$`\{w_i, \operatorname{conj}(w_i)\}`, so their images commute, and together they give the
homomorphism

$`\iota_w : \prod_i \operatorname{GL}_n(E_{w_i}) \to G_f`,
$`(g_i)_i \mapsto \prod_i \iota_{w_i}(g_i)`.

It is a continuous injective homomorphism onto the elements supported on
$`\bigcup_i \{w_i, \operatorname{conj}(w_i)\}`, and $`\iota_w(g) \in K_0` exactly when every $`g_i`
lies in $`\operatorname{GL}_n(\mathcal{O}_{w_i})`.

## Main definitions

* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces` applied to E, ι, hw and hconj: the
  homomorphism $`\iota_w : \prod_i \operatorname{GL}_n(E_{w_i}) \to G_f`.

## Main results

* {forward}`TauCeti.finiteAdelicUnitaryGroup.pairwise_commute_ofSplitPlace`: the embeddings
  $`\iota_{w_i}` pairwise commute.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces_apply`:
  $`\iota_w(g) = \prod_i \iota_{w_i}(g_i)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlaces`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_ofSplitPlaces`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitPlaces_of_notMem`: the components of
  $`\iota_w(g)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces_injective`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.continuous_ofSplitPlaces`: $`\iota_w` is injective and
  continuous.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.range_ofSplitPlaces_eq_supportedOn`: the image of
  $`\iota_w` is
  $`\operatorname{supportedOn}(E, \iota, \bigcup_i \{w_i, \operatorname{conjPlace}(w_i)\})`, and
  {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces_proj_of_mem_supportedOn`: an element $`x`
  of it is the image of the tuple $`(x_{w_i})_i` of its components.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces_mem_integralAdelicUnitaryGroup_iff`:
  $`\iota_w(g) \in K_0` exactly when $`g_i \in \operatorname{GL}_n(\mathcal{O}_{w_i})` for every
  $`i`.

## References

* B. H. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), 61–93.

## Provenance

Adapted from Tau Ceti PR #50096 by sqrt-of-2. Adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean][ComponentsAndBlockSums],
declarations [New.ofSplitPlaces][CABS-291], [New.atPlace\_ofSplitPlaces][CABS-301],
[New.ofSplitPlaces\_mem\_supportedOn][CABS-317] and [New.ofSplitPlaces\_mem\_stdLevel][CABS-327].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ComponentsAndBlockSums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean
[CABS-291]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean#L291
[CABS-301]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean#L301
[CABS-317]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean#L317
[CABS-327]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean#L327
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}

variable (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)

include hw hconj

/-- The embeddings $`\iota_{w_i}` at pairwise distinct, pairwise non-conjugate places commute. -/
theorem pairwise_commute_ofSplitPlace :
    Pairwise fun i j ↦ ∀ (g : GL ι ((w i).adicCompletion E)) (h : GL ι ((w j).adicCompletion E)),
      Commute (ofSplitPlace E ι (w i) (hconj i i) g) (ofSplitPlace E ι (w j) (hconj j j) h) :=
  fun i j hij g h ↦ commute_ofSplitPlace_of_ne (hconj i i) (hconj j j) (fun e ↦ hij (hw e).symm)
    (hconj i j).symm g h

variable [Fintype σ]

variable (E ι) in
/-- The *embedding $`\iota_w : \prod_i \operatorname{GL}_n(E_{w_i}) \to G_f` at finitely many split
places* $`w_i`, pairwise distinct ({lean}`hw`) and pairwise non-conjugate ({lean}`hconj`): the
product of the commuting elements $`\iota_{w_i}(g_i)` ({name}`ofSplitPlace`). -/
def ofSplitPlaces : (∀ i, GL ι ((w i).adicCompletion E)) →* finiteAdelicUnitaryGroup E ι :=
  MonoidHom.noncommPiCoprod (fun i ↦ ofSplitPlace E ι (w i) (hconj i i))
    (pairwise_commute_ofSplitPlace hw hconj)

/-- $`\iota_w(g)` is the product of the commuting elements $`\iota_{w_i}(g_i)`. -/
theorem ofSplitPlaces_apply (g : ∀ i, GL ι ((w i).adicCompletion E)) :
    ofSplitPlaces E ι hw hconj g = Finset.univ.noncommProd
      (fun i ↦ ofSplitPlace E ι (w i) (hconj i i) (g i))
      (Pairwise.set_pairwise (fun _ _ hij ↦ pairwise_commute_ofSplitPlace hw hconj hij _ _) _) :=
  MonoidHom.noncommPiCoprod_apply _ g

/-- On a tuple with a single nontrivial entry {lean}`g` at {lean}`i`, $`\iota_w` is
$`\iota_{w_i}(g)`. -/
@[simp]
theorem ofSplitPlaces_mulSingle [DecidableEq σ] (i : σ) (g : GL ι ((w i).adicCompletion E)) :
    ofSplitPlaces E ι hw hconj (Pi.mulSingle i g) = ofSplitPlace E ι (w i) (hconj i i) g := by
  rw [ofSplitPlaces]
  exact MonoidHom.noncommPiCoprod_mulSingle (N := fun i ↦ GL ι ((w i).adicCompletion E)) _ i g

/-- The component of $`\iota_w(g)` at $`w_i` is $`g_i`. -/
@[simp]
theorem proj_ofSplitPlaces (g : ∀ i, GL ι ((w i).adicCompletion E)) (i : σ) :
    proj E ι (w i) (ofSplitPlaces E ι hw hconj g) = g i := by
  classical
  have h : (proj E ι (w i)).comp (ofSplitPlaces E ι hw hconj) = Pi.evalMonoidHom _ i := by
    refine MonoidHom.pi_ext fun j x ↦ ?_
    rw [MonoidHom.comp_apply, ofSplitPlaces_mulSingle, Pi.evalMonoidHom_apply]
    rcases eq_or_ne j i with rfl | hji
    · rw [proj_ofSplitPlace_self, Pi.mulSingle_eq_same]
    · rw [proj_ofSplitPlace_of_ne _ (fun e ↦ hji (hw e).symm) (hconj j i).symm,
        Pi.mulSingle_eq_of_ne hji.symm]
  simpa only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply] using DFunLike.congr_fun h g

/-- The component of $`\iota_w(g)` at $`\operatorname{conj}(w_i)` is $`(\sigma(g_i)^{-1})^T`, for
the isomorphism $`\sigma : E_{w_i} \simeq E_{\operatorname{conj}(w_i)}` extending the conjugation of
{lean}`E`. -/
@[simp]
theorem proj_conjPlace_ofSplitPlaces (g : ∀ i, GL ι ((w i).adicCompletion E)) (i : σ) :
    proj E ι (w i).conjPlace (ofSplitPlaces E ι hw hconj g) =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (adicCompletionCongr (w i) (w i).conjPlace (complexConj E).toRingEquiv
          (valuation_conjPlace (w i)) : (w i).adicCompletion E →+* (w i).conjPlace.adicCompletion E)
        (g i)) := by
  rw [proj_conjPlace, proj_ofSplitPlaces]

/-- *$`\iota_w(g)` is supported on $`\bigcup_i \{w_i, \operatorname{conj}(w_i)\}`.* -/
@[simp]
theorem ofSplitPlaces_mem_supportedOn (g : ∀ i, GL ι ((w i).adicCompletion E)) :
    ofSplitPlaces E ι hw hconj g ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) := by
  suffices h : (ofSplitPlaces E ι hw hconj).range ≤
      supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) from h ⟨g, rfl⟩
  rw [ofSplitPlaces, MonoidHom.noncommPiCoprod_range]
  exact iSup_le fun i ↦ (range_ofSplitPlace_eq_supportedOn (hconj i i)).le.trans <|
    supportedOn_mono (Set.subset_iUnion (fun j ↦ ({w j, (w j).conjPlace} : Set _)) i)

/-- The component of $`\iota_w(g)` at a place outside $`\bigcup_i \{w_i, \operatorname{conj}(w_i)\}`
is $`1`. -/
@[simp]
theorem proj_ofSplitPlaces_of_notMem {u : HeightOneSpectrum (𝓞 E)}
    (hu : u ∉ ⋃ i, ({w i, (w i).conjPlace} : Set (HeightOneSpectrum (𝓞 E))))
    (g : ∀ i, GL ι ((w i).adicCompletion E)) : proj E ι u (ofSplitPlaces E ι hw hconj g) = 1 :=
  mem_supportedOn_iff.mp (ofSplitPlaces_mem_supportedOn hw hconj g) u hu

/-- $`\iota_w` is injective. -/
theorem ofSplitPlaces_injective : Function.Injective (ofSplitPlaces E ι hw hconj) :=
  fun g h hgh ↦ funext fun i ↦ by
    simpa only [proj_ofSplitPlaces] using congrArg (proj E ι (w i)) hgh

/-- $`\iota_w` is continuous. -/
@[fun_prop]
theorem continuous_ofSplitPlaces : Continuous (ofSplitPlaces E ι hw hconj) :=
  MonoidHom.continuous_noncommPiCoprod _ fun i ↦ continuous_ofSplitPlace (hconj i i)

/-- An element {lean}`x` supported on $`\bigcup_i \{w_i, \operatorname{conj}(w_i)\}` is the image
under $`\iota_w` of the tuple of its components at the $`w_i`. -/
theorem ofSplitPlaces_proj_of_mem_supportedOn {x : finiteAdelicUnitaryGroup E ι}
    (hx : x ∈ supportedOn E ι (⋃ i, {w i, (w i).conjPlace})) :
    ofSplitPlaces E ι hw hconj (fun i ↦ proj E ι (w i) x) = x :=
  ext_proj_of_mem_supportedOn_iUnion_pair (ofSplitPlaces_mem_supportedOn hw hconj _) hx
    (proj_ofSplitPlaces hw hconj _)

/-- *The image of $`\iota_w`* is {lean}`supportedOn E ι (⋃ i, {w i, (w i).conjPlace})`. -/
theorem range_ofSplitPlaces_eq_supportedOn :
    (ofSplitPlaces E ι hw hconj).range = supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) :=
  le_antisymm (by rintro _ ⟨g, rfl⟩; exact ofSplitPlaces_mem_supportedOn hw hconj g)
    fun _ hx ↦ ⟨_, ofSplitPlaces_proj_of_mem_supportedOn hw hconj hx⟩

/-- *$`\iota_w(g)` lies in $`K_0` exactly when $`g_i \in \operatorname{GL}_n(\mathcal{O}_{w_i})` for
every $`i`.* -/
theorem ofSplitPlaces_mem_integralAdelicUnitaryGroup_iff {g : ∀ i, GL ι ((w i).adicCompletion E)} :
    ofSplitPlaces E ι hw hconj g ∈ integralAdelicUnitaryGroup E ι ↔ ∀ i,
      g i ∈ (GeneralLinearGroup.map (n := ι) ((w i).adicCompletionIntegers E).subtype).range := by
  simp only [mem_integralAdelicUnitaryGroup_iff_of_mem_supportedOn_iUnion_pair
    (ofSplitPlaces_mem_supportedOn hw hconj g), proj_ofSplitPlaces]

end TauCeti.finiteAdelicUnitaryGroup
