/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.IndexTwo.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Normal
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugate class at index two, in every degree

Let $`U` be an open subgroup of index two in a profinite group $`G`. On $`H^n(U, \mathbb{F}_2)` the
composite $`\operatorname{res} \circ \operatorname{cor}` of corestriction and restriction is
$`1 + s` for either element $`s` of the nontrivial coset of $`U`, so
$`\operatorname{res} \circ \operatorname{cor} - \operatorname{id}` is the conjugation action of that
coset, and it is defined without choosing $`s`. This file defines it in every degree, on Mathlib's
canonical continuous cohomology with trivial $`\mathbb{F}_2` coefficients, as
{forward}`OpenSubgroup.evensConj`. It is the conjugate class $`\alpha \mapsto s \cdot \alpha` in the
identities of the index-two Evens norm, such as
$`\operatorname{res} N(\alpha) = \alpha \smile (s \cdot \alpha)`.

Its basic laws follow from $`\operatorname{cor} \circ \operatorname{res} = [G : U] = 2`
({name}`TauCeti.trivialF2ResMap_comp_trivialF2CorMap`) alone: it is an involution, it fixes every
class restricted from $`G`, and corestriction does not see it. In degree one it is the explicit
conjugation {name}`TauCeti.ContCohomology.evensConj1` read through the degree-one comparison
{name}`TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology`. In every degree it is
pullback along conjugation $`u \mapsto s^{-1} u s` by any element $`s` outside $`U`: index two makes
$`U` normal with transversal $`\{1, s\}`, and restriction of corestriction from a normal subgroup is
the sum of the conjugations over a transversal
({name}`TauCeti.trivialF2CorMap_comp_trivialF2ResMap_eq_sum`).

## Main definitions

* {forward}`OpenSubgroup.evensConj`: the endomorphism
  $`\operatorname{res} \circ \operatorname{cor} - \operatorname{id}` of $`H^n(U, \mathbb{F}_2)` for
  an open subgroup $`U` of index two.

## Main results

* {forward}`OpenSubgroup.trivialF2CorMap_comp_trivialF2ResMap`,
  {forward}`OpenSubgroup.trivialF2ResMap_trivialF2CorMap`:
  $`\operatorname{res} \circ \operatorname{cor} = \operatorname{id} + \operatorname{evensConj}`.
* {forward}`OpenSubgroup.evensConj_comp_evensConj`:
  {forward (full := OpenSubgroup.evensConj)}`evensConj` is an involution.
* {forward}`OpenSubgroup.trivialF2ResMap_comp_evensConj`:
  {forward (full := OpenSubgroup.evensConj)}`evensConj` fixes restricted classes.
* {forward}`OpenSubgroup.evensConj_comp_trivialF2CorMap`: corestriction is invariant under
  {forward (full := OpenSubgroup.evensConj)}`evensConj`.
* {forward}`OpenSubgroup.evensConj_explicitH1AddEquivContinuousCohomology`: in degree one,
  {forward (full := OpenSubgroup.evensConj)}`evensConj` is the explicit conjugation
  {name}`TauCeti.ContCohomology.evensConj1`.
* {forward}`OpenSubgroup.evensConj_eq_trivialF2Map`:
  {forward (full := OpenSubgroup.evensConj)}`evensConj` is pullback along conjugation by any element
  outside $`U`, in every degree.
* {forward}`OpenSubgroup.evensConj_eq_trivialF2Map_conjNormal`: the same, through the canonical
  conjugation $`\operatorname{conjNormal}(s^{-1})` of $`U`.

## References

* L. Evens, _A generalization of the transfer map in the cohomology of groups_, Trans. Amer.
  Math. Soc. *108* (1963), 54–65.
* A. Kozlowski, _The Evens–Kahn formula for the total Stiefel–Whitney class_, Proc. Amer. Math.
  Soc. *91* (1984), 309–313, Lemma 2.4.
-/

public section

noncomputable section

namespace OpenSubgroup

open CategoryTheory TauCeti TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (U : OpenSubgroup G)
  (hU : U.toSubgroup.index = 2)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- *The conjugation of the nontrivial coset on $`H^n(U, \mathbb{F}_2)`*, for an open subgroup
{lean}`U` of index two, defined choice-free as
$`\operatorname{res} \circ \operatorname{cor} - \operatorname{id}`. At index two
$`\operatorname{res} \circ \operatorname{cor}` is $`1 + s` for every $`s \notin U`, so this is
conjugation by any such $`s`, while depending on {lean}`U` alone; in degree one this identification
is {forward}`evensConj_explicitH1AddEquivContinuousCohomology`. -/
def evensConj (n : ℕ) :
    continuousCohomology n (trivialF2 U.toSubgroup) ⟶
      continuousCohomology n (trivialF2 U.toSubgroup) :=
  haveI : U.toSubgroup.FiniteIndex := ⟨by omega⟩
  trivialF2CorMap G U.toSubgroup U.isOpen n ≫ trivialF2ResMap G U.toSubgroup n - 𝟙 _

/-- The definition of {name}`evensConj` as corestriction followed by restriction, minus the
identity. -/
theorem evensConj_def (n : ℕ) :
    letI : U.toSubgroup.FiniteIndex := ⟨by omega⟩
    U.evensConj hU n =
      trivialF2CorMap G U.toSubgroup U.isOpen n ≫ trivialF2ResMap G U.toSubgroup n - 𝟙 _ :=
  (rfl)

/-- *$`\operatorname{res} \circ \operatorname{cor} = \operatorname{id} + \operatorname{evensConj}`*
on $`H^n(U, \mathbb{F}_2)` at index two, the definition of {name}`evensConj` solved for
$`\operatorname{res} \circ \operatorname{cor}`. -/
theorem trivialF2CorMap_comp_trivialF2ResMap (n : ℕ) :
    letI : U.toSubgroup.FiniteIndex := ⟨by omega⟩
    trivialF2CorMap G U.toSubgroup U.isOpen n ≫ trivialF2ResMap G U.toSubgroup n =
      𝟙 _ + U.evensConj hU n := by
  rw [evensConj_def, add_sub_cancel]

/-- *$`\operatorname{res}(\operatorname{cor}(y)) = y + \operatorname{evensConj}(y)`* for every class
$`y \in H^n(U, \mathbb{F}_2)`, at index two. -/
@[simp]
theorem trivialF2ResMap_trivialF2CorMap (n : ℕ)
    (y : continuousCohomology n (trivialF2 U.toSubgroup)) :
    letI : U.toSubgroup.FiniteIndex := ⟨by omega⟩
    trivialF2ResMap G U.toSubgroup n (trivialF2CorMap G U.toSubgroup U.isOpen n y) =
      y + U.evensConj hU n y := by
  have h := ConcreteCategory.congr_hom (U.trivialF2CorMap_comp_trivialF2ResMap hU n) y
  simp only [ConcreteCategory.comp_apply] at h
  exact h

/-- At index two, $`\operatorname{cor} \circ \operatorname{res} = 2`. -/
private theorem trivialF2ResMap_comp_trivialF2CorMap_eq_two (n : ℕ) :
    letI : U.toSubgroup.FiniteIndex := ⟨by omega⟩
    trivialF2ResMap G U.toSubgroup n ≫ trivialF2CorMap G U.toSubgroup U.isOpen n =
      2 • 𝟙 (continuousCohomology n (trivialF2 G)) := by
  have : U.toSubgroup.FiniteIndex := ⟨by omega⟩
  -- Not `rw [hU]` after the general identity: the index also occurs in the proof of the
  -- `FiniteIndex` instance, so the rewrite motive would not be type correct.
  exact (trivialF2ResMap_comp_trivialF2CorMap G U.toSubgroup U.isOpen n).trans (by rw [hU])

/-- At index two,
$`\operatorname{res} \circ \operatorname{cor} \circ \operatorname{res} \circ \operatorname{cor} = 2 \bullet (\operatorname{res} \circ \operatorname{cor})`.
-/
private theorem cor_res_cor_res (n : ℕ) :
    letI : U.toSubgroup.FiniteIndex := ⟨by omega⟩
    trivialF2CorMap G U.toSubgroup U.isOpen n ≫ trivialF2ResMap G U.toSubgroup n ≫
        trivialF2CorMap G U.toSubgroup U.isOpen n ≫ trivialF2ResMap G U.toSubgroup n =
      2 • (trivialF2CorMap G U.toSubgroup U.isOpen n ≫ trivialF2ResMap G U.toSubgroup n) := by
  rw [reassoc_of% (trivialF2ResMap_comp_trivialF2CorMap_eq_two U hU n),
    Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul]

/-- *{name}`evensConj` is an involution*: conjugating twice by the nontrivial coset is the
identity. -/
theorem evensConj_comp_evensConj (n : ℕ) :
    U.evensConj hU n ≫ U.evensConj hU n = 𝟙 _ := by
  simp only [evensConj_def, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
    Category.id_comp, Category.comp_id, cor_res_cor_res U hU]
  abel

/-- *{lean}`U.evensConj hU n (U.evensConj hU n y) = y`* for every class
$`y \in H^n(U, \mathbb{F}_2)`. -/
@[simp]
theorem evensConj_evensConj (n : ℕ) (y : continuousCohomology n (trivialF2 U.toSubgroup)) :
    U.evensConj hU n (U.evensConj hU n y) = y := by
  have h := ConcreteCategory.congr_hom (U.evensConj_comp_evensConj hU n) y
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
  exact h

/-- *{name}`evensConj` fixes restricted classes*: restriction from {lean}`G` followed by
{name}`evensConj` is restriction. -/
theorem trivialF2ResMap_comp_evensConj (n : ℕ) :
    trivialF2ResMap G U.toSubgroup n ≫ U.evensConj hU n = trivialF2ResMap G U.toSubgroup n := by
  rw [evensConj_def, Preadditive.comp_sub, Category.comp_id,
    reassoc_of% (trivialF2ResMap_comp_trivialF2CorMap_eq_two U hU n), Preadditive.nsmul_comp,
    Category.id_comp, two_nsmul, add_sub_cancel_right]

/-- *$`\operatorname{evensConj}(\operatorname{res}(x)) = \operatorname{res}(x)`* for every class
$`x \in H^n(G, \mathbb{F}_2)`. -/
@[simp]
theorem evensConj_trivialF2ResMap (n : ℕ) (x : continuousCohomology n (trivialF2 G)) :
    U.evensConj hU n (trivialF2ResMap G U.toSubgroup n x) =
      trivialF2ResMap G U.toSubgroup n x := by
  have h := ConcreteCategory.congr_hom (U.trivialF2ResMap_comp_evensConj hU n) x
  simp only [ConcreteCategory.comp_apply] at h
  exact h

/-- *Corestriction is invariant under {name}`evensConj`*: {name}`evensConj` followed by
corestriction to {lean}`G` is corestriction. -/
theorem evensConj_comp_trivialF2CorMap (n : ℕ) :
    letI : U.toSubgroup.FiniteIndex := ⟨by omega⟩
    U.evensConj hU n ≫ trivialF2CorMap G U.toSubgroup U.isOpen n =
      trivialF2CorMap G U.toSubgroup U.isOpen n := by
  rw [evensConj_def, Preadditive.sub_comp, Category.id_comp, Category.assoc,
    trivialF2ResMap_comp_trivialF2CorMap_eq_two U hU n, Preadditive.comp_nsmul, Category.comp_id,
    two_nsmul, add_sub_cancel_right]

/-- *$`\operatorname{cor}(\operatorname{evensConj}(y)) = \operatorname{cor}(y)`* for every class
$`y \in H^n(U, \mathbb{F}_2)`. -/
@[simp]
theorem trivialF2CorMap_evensConj (n : ℕ)
    (y : continuousCohomology n (trivialF2 U.toSubgroup)) :
    letI : U.toSubgroup.FiniteIndex := ⟨by omega⟩
    trivialF2CorMap G U.toSubgroup U.isOpen n (U.evensConj hU n y) =
      trivialF2CorMap G U.toSubgroup U.isOpen n y := by
  have h := ConcreteCategory.congr_hom (U.evensConj_comp_trivialF2CorMap hU n) y
  simp only [ConcreteCategory.comp_apply] at h
  exact h

/-- *In degree one, {name}`evensConj` is the explicit conjugation {name}`evensConj1`.* A class of
$`H^1(U, \mathbb{F}_2)` presented by an explicit cocycle valued in the carrier of
{lean}`trivialF2 G` is sent to the class of its image under
{name}`TauCeti.ContCohomology.evensConj1`, both read in continuous cohomology through the
identification of the coefficient object with {lean}`trivialF2 U`. Hence {name}`evensConj` in degree
one is conjugation by every element outside {lean}`U`
({name}`TauCeti.ContCohomology.evensConj1_eq_explicitConj1`). -/
theorem evensConj_explicitH1AddEquivContinuousCohomology
    (x : H1 U.toSubgroup (trivialF2 G).V) :
    U.evensConj hU 1
        ((eqToHom (congrArg (continuousCohomology 1)
          (ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup))).hom
          (explicitH1AddEquivContinuousCohomology U.toSubgroup (trivialF2 G).V x)) =
      (eqToHom (congrArg (continuousCohomology 1)
          (ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup))).hom
        (explicitH1AddEquivContinuousCohomology U.toSubgroup (trivialF2 G).V
          (evensConj1 G (trivialF2 G).V U.toSubgroup hU U.isOpen x)) := by
  have : U.toSubgroup.FiniteIndex := ⟨by omega⟩
  rw [evensConj1_apply, map_sub, map_sub,
    ← trivialF2ResMap_explicitH1AddEquivContinuousCohomology,
    ← trivialF2CorMap_explicitH1AddEquivContinuousCohomology, trivialF2ResMap_trivialF2CorMap,
    add_sub_cancel_left]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
/-- *{name}`evensConj` is conjugation by every element outside {lean}`U`*, in every degree. For
$`s \notin U` and a continuous endomorphism {lean}`κ` of {lean}`U` with $`\kappa u = s^{-1} u s`,
{name}`evensConj` is pullback along {lean}`κ`, which is the conjugation $`(s)_*` of
$`H^n(U, \mathbb{F}_2)`. So the choice-free
$`\operatorname{res} \circ \operatorname{cor} - \operatorname{id}` is the conjugation of the
nontrivial coset, read through any of its elements. -/
theorem evensConj_eq_trivialF2Map (s : G) (hs : s ∉ U) (κ : U.toSubgroup →ₜ* U.toSubgroup)
    (hκ : ∀ u : U.toSubgroup, (κ u : G) = s⁻¹ * u * s) (n : ℕ) :
    U.evensConj hU n = trivialF2Map κ n := by
  have : U.toSubgroup.FiniteIndex := ⟨by omega⟩
  have : U.toSubgroup.Normal := Subgroup.normal_of_index_eq_two hU
  -- `κ` is the conjugation `u ↦ s⁻¹ u s` underlying `conjNormalMap`.
  obtain rfl : κ = ContinuousMonoidHom.ofClass
      (ContinuousAut.conjNormal s⁻¹ : ContinuousAut U.toSubgroup) :=
    ContinuousMonoidHom.ext fun u => Subtype.ext ((hκ u).trans (by simp))
  -- Conjugation by `1⁻¹` is the identity of `U` as a continuous homomorphism (the form
  -- `trivialF2Map_id` rewrites).
  have hid : ContinuousMonoidHom.ofClass
      (ContinuousAut.conjNormal (1 : G)⁻¹ : ContinuousAut U.toSubgroup) =
        ContinuousMonoidHom.id _ :=
    ContinuousMonoidHom.ext fun u => Subtype.ext (by simp)
  -- `res ∘ cor` is the sum of the pullbacks along conjugation by `1` and by `s`, computed on the
  -- transversal `{1, s}`.
  rw [evensConj_def, trivialF2CorMap_comp_trivialF2ResMap_eq_sum U.toSubgroup U.isOpen
      (U.toSubgroup.indexTwoTransversal s) (Subgroup.indexTwoTransversal_mk hU hs) n,
    sum_quotient_eq_add_of_index_two hU hs, Subgroup.indexTwoTransversal_mk_one,
    Subgroup.indexTwoTransversal_of_ne s (mk_ne_mk_one_of_notMem hs), hid, trivialF2Map_id,
    add_sub_cancel_left]

/-- *{name}`evensConj` is the conjugation $`(s)_*` by any $`s \notin U`*, in every degree, stated
with the canonical conjugation {lean}`(ContinuousAut.conjNormal s⁻¹ : ContinuousAut U.toSubgroup)`,
$`u \mapsto s^{-1} u s`, of the normal subgroup {lean}`U`. -/
theorem evensConj_eq_trivialF2Map_conjNormal [U.toSubgroup.Normal] (s : G) (hs : s ∉ U) (n : ℕ) :
    U.evensConj hU n = trivialF2Map (ContinuousMonoidHom.ofClass
      (ContinuousAut.conjNormal s⁻¹ : ContinuousAut U.toSubgroup)) n :=
  evensConj_eq_trivialF2Map U hU s hs _ (fun u => by simp) n

end OpenSubgroup
