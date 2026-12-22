/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Quotient
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Transport

import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# The structure presheaf of the Frobenius orbit space

Let $`R` be a perfect ring of characteristic $`p`, give the Witt vectors $`\mathbb{W} R` the
$`(p, [\varpi])`-adic topology, and let $`\mathcal{O}` be the presentation-limit structure presheaf
of $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` for a pair of definition $`P`. For
$`R = \mathcal{O}_F` this is $`\operatorname{Spa}(A_{\mathrm{inf}}, A_{\mathrm{inf}})`. The adic
Fargues–Fontaine curve is the orbit space $`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}` of the
open subset $`\mathcal{Y} = D(p) \cap D([\varpi])` under Witt Frobenius, and its structure presheaf
is

```
𝒪_𝒳(U) = 𝒪_𝒴(q⁻¹U)^{φ=1},
```

the Frobenius-invariant sections of $`\mathcal{O}_{\mathcal{Y}}` over the preimage of $`U` under the
projection $`q : \mathcal{Y} \to \mathcal{X}`. This file constructs it.

* $`\mathcal{O}_{\mathcal{Y}}` is the restriction of $`\mathcal{O}` to the open subset
  $`\mathcal{Y}`.
* Witt Frobenius is an automorphism of the pair $`(\mathbb{W} R, \mathbb{W} R)`, continuous in both
  directions, so it acts on $`\mathcal{O}`
  ({name}`TauCeti.ValuationSpectrum.presentationLimitPresheafIsoPushforward`). Since $`\mathcal{Y}`
  is Frobenius-stable this restricts to a morphism
  $`\mathcal{O}_{\mathcal{Y}} \to \varphi_* \mathcal{O}_{\mathcal{Y}}`, whose component on
  $`V \subseteq \mathcal{Y}` is $`\mathcal{O}(V) \to \mathcal{O}(\varphi^{-1}V)`.
* Since $`q \circ \varphi = q`, pushing it forward along $`q` gives an endomorphism of
  $`q_* \mathcal{O}_{\mathcal{Y}}`, and $`\mathcal{O}_{\mathcal{X}}` is its equalizer with the
  identity, taken in presheaves of complete separated topological rings.

The sections of $`\mathcal{O}_{\mathcal{X}}` over $`U` form the closed subring of
Frobenius-invariant sections of $`\mathcal{O}_{\mathcal{Y}}` over $`q^{-1}U`, with the subspace
topology. Equalizers and pushforwards of sheaves are sheaves, so $`\mathcal{O}_{\mathcal{X}}` is a
sheaf as soon as $`\mathcal{O}_{\mathcal{Y}}` is one. Sheafiness of $`\mathcal{O}_{\mathcal{Y}}` is
not proved here. In characteristic $`p` with $`\varpi` not a unit, $`\mathbb{W} R` is not a Tate
ring, so it is not an instance of Tate acyclicity for
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`; since the sheaf condition is local and the
Frobenius windows are rational subsets covering $`\mathcal{Y}`, it suffices to know that
$`\mathcal{O}` is a sheaf on each window. This is how
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Adic")}`TauCeti.FarguesFontaine.isSheaf_spaYPresheaf`
proves it when $`R` is the ring of integers of a valuation on a field.

## Main definitions

* {forward}`TauCeti.FarguesFontaine.spaYPresheaf` : the structure presheaf
  $`\mathcal{O}_{\mathcal{Y}}` of $`\mathcal{Y}`.
* {forward}`TauCeti.FarguesFontaine.presentationLimitPresheafFrobeniusIso` : the Frobenius action
  $`\mathcal{O} \cong \varphi_* \mathcal{O}` on the structure presheaf of
  $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`.
* {forward}`TauCeti.FarguesFontaine.presentationLimitPreAdicSpaceFrobeniusIso` : Frobenius as an
  automorphism of the pre-adic space $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`, compatible
  with the stalk valuations.
* {forward}`TauCeti.FarguesFontaine.spaYPresheafFrobenius` : its restriction
  $`\mathcal{O}_{\mathcal{Y}} \to \varphi_* \mathcal{O}_{\mathcal{Y}}`.
* {forward}`TauCeti.FarguesFontaine.pushforwardSpaYPresheafFrobenius` : the induced endomorphism of
  $`q_* \mathcal{O}_{\mathcal{Y}}`.
* {forward}`TauCeti.FarguesFontaine.spaXPresheaf` : the structure presheaf
  $`\mathcal{O}_{\mathcal{X}}` of the orbit space, with its inclusion
  {forward}`TauCeti.FarguesFontaine.spaXPresheafι` into $`q_* \mathcal{O}_{\mathcal{Y}}`.

## Main results

* {forward}`TauCeti.FarguesFontaine.isIso_spaYPresheafFrobenius_app` : each component
  $`\mathcal{O}_{\mathcal{Y}}(V) \to \mathcal{O}_{\mathcal{Y}}(\varphi^{-1}V)` of Frobenius is an
  isomorphism, since $`\mathcal{Y}` is stable under Frobenius in both directions
  ({forward}`TauCeti.FarguesFontaine.functor_obj_map_frobeniusTopHom`).
* {forward}`TauCeti.FarguesFontaine.isLimitSpaXPresheafFork` : $`\mathcal{O}_{\mathcal{X}}` is the
  equalizer of the identity and Frobenius on $`q_* \mathcal{O}_{\mathcal{Y}}`.
* {forward}`TauCeti.FarguesFontaine.isClosedEmbedding_spaXPresheafι_app` and
  {forward}`TauCeti.FarguesFontaine.range_spaXPresheafι_app` : on each open
  $`U \subseteq \mathcal{X}`, the inclusion
  $`\mathcal{O}_{\mathcal{X}}(U) \to \mathcal{O}_{\mathcal{Y}}(q^{-1}U)` is a closed embedding onto
  the Frobenius-invariant sections, and {forward}`TauCeti.FarguesFontaine.mono_spaXPresheafι_app`
  records that it is a monomorphism.
* {forward}`TauCeti.FarguesFontaine.isSheaf_spaXPresheaf` : $`\mathcal{O}_{\mathcal{X}}` is a sheaf
  when $`\mathcal{O}_{\mathcal{Y}}` is.

## References

* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, Arizona Winter School 2017 notes, §3.1.
* P. Scholze and J. Weinstein, _Berkeley lectures on p-adic geometry_, Lecture 12.
* L. Fargues and J.-M. Fontaine, _Courbes et fibrés vectoriels en théorie de Hodge p-adique_,
  Astérisque 406 (2018).
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open CategoryTheory CategoryTheory.Limits Opposite _root_.TopologicalSpace Topology
open TauCeti.Huber TauCeti.ValuationSpectrum _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] [TopologicalSpace (WittVector p R)]

/-! ### The structure presheaf of $`\mathcal{Y}` -/

section SpaY

variable (p) in
/-- $`\mathcal{Y}` is contained in $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`. -/
theorem spaY_subset_spa (ϖ : R) : spaY p ϖ ⊆ spa (⊤ : Subring (WittVector p R)) :=
  fun v hv ↦ ((mem_spaY_iff p ϖ v).mp hv).1

variable (p) in
/-- The inclusion of $`\mathcal{Y}` into $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`, as a
morphism of topological spaces. -/
def spaYInclusion (ϖ : R) :
    TopCat.of (spaY p ϖ) ⟶ TopCat.of (spa (⊤ : Subring (WittVector p R))) :=
  TopCat.ofHom ⟨Set.inclusion (spaY_subset_spa p ϖ), continuous_inclusion _⟩

/-- The inclusion of $`\mathcal{Y}` into $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` does not
change the underlying valuation.
-/
@[simp]
theorem spaYInclusion_apply_val (ϖ : R) (v : spaY p ϖ) : (spaYInclusion p ϖ v).val = v.val :=
  (rfl)

variable (p) in
/-- The inclusion of $`\mathcal{Y}` into $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` is an
open embedding. -/
theorem isOpenEmbedding_spaYInclusion (ϖ : R) : IsOpenEmbedding (spaYInclusion p ϖ) :=
  IsOpenEmbedding.inclusion (spaY_subset_spa p ϖ) (isOpen_val_preimage_spaY p ϖ)

variable [IsTopologicalRing (WittVector p R)]

/-- *The structure presheaf $`\mathcal{O}_{\mathcal{Y}}` of $`\mathcal{Y}`*: the restriction to the
open subset $`\mathcal{Y}` of the presentation-limit structure presheaf of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` for the pair of definition {lean}`P`. Its sections
over an open $`V \subseteq \mathcal{Y}` are those of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` over $`V`. -/
-- The body is exposed: it is the presheaf of the restriction of the pre-adic space
-- `Spa(𝕎 R, 𝕎 R)` to `𝒴`, `TauCeti.FarguesFontaine.spaYPreAdicSpace`, and morphisms of presheafed
-- spaces out of that restriction are built from maps out of `spaYPresheaf`.
@[expose]
def spaYPresheaf (P : PairOfDefinition (WittVector p R)) (ϖ : R) :
    (TopCat.of (spaY p ϖ)).Presheaf CompleteSeparatedTopCommRingCat.{v} :=
  (isOpenEmbedding_spaYInclusion p ϖ).functor.op ⋙
    presentationLimitPresheaf P (⊤ : Subring (WittVector p R))

/-- The sections of $`\mathcal{O}_{\mathcal{Y}}` over {lean}`V` are the sections of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` over {lean}`V`. -/
theorem spaYPresheaf_obj (P : PairOfDefinition (WittVector p R)) (ϖ : R)
    (V : (Opens (spaY p ϖ))ᵒᵖ) :
    (spaYPresheaf P ϖ).obj V = (presentationLimitPresheaf P ⊤).obj
      (op ((isOpenEmbedding_spaYInclusion p ϖ).functor.obj V.unop)) :=
  (rfl)

end SpaY

/-! ### Frobenius on $`\mathcal{O}_{\mathcal{Y}}` -/

section TopHom

variable [CharP R p] [PerfectRing R p] {ϖ : R}
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-- The Frobenius homeomorphism of $`\mathcal{Y}`, as a morphism of topological spaces. -/
abbrev frobeniusTopHom : TopCat.of (spaY p ϖ) ⟶ TopCat.of (spaY p ϖ) :=
  TopCat.ofHom (frobeniusHomeomorph hI).toContinuousMap

/-- The projection $`q : \mathcal{Y} \to \mathcal{X}`, as a morphism of topological spaces. -/
abbrev quotientTopHom : TopCat.of (spaY p ϖ) ⟶ TopCat.of (spaX hI) :=
  TopCat.ofHom ⟨quotientMap hI, (isOpenQuotientMap_quotientMap hI).continuous⟩

/-- Frobenius followed by the projection to $`\mathcal{X}` is the projection. -/
theorem frobeniusTopHom_comp_quotientTopHom :
    frobeniusTopHom hI ≫ quotientTopHom hI = quotientTopHom hI := by
  ext v
  simpa using quotientMap_zpow hI 1 v

/-- The image in $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` of $`\varphi^{-1}V` lies in the
preimage under Frobenius of the image of {lean}`V`. -/
theorem functor_obj_map_frobeniusTopHom_le (V : Opens (spaY p ϖ)) :
    (isOpenEmbedding_spaYInclusion p ϖ).functor.obj
        ((Opens.map (frobeniusTopHom hI)).obj V) ≤
      (Opens.map (spaComapTopHom frobenius (TauCeti.WittVector.continuous_frobenius hI)
        (fun _ _ ↦ Subring.mem_top _))).obj
        ((isOpenEmbedding_spaYInclusion p ϖ).functor.obj V) := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨frobeniusHomeomorph hI v, hv, Subtype.ext (by
    simp only [ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk, spaComap_val]
    exact frobeniusHomeomorph_apply_val hI v)⟩

/-- The image in $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` of $`\varphi^{-1}V` is the
preimage under Frobenius of the image of {lean}`V`: $`\mathcal{Y}` is stable under Frobenius in both
directions. -/
theorem functor_obj_map_frobeniusTopHom (V : Opens (spaY p ϖ)) :
    (isOpenEmbedding_spaYInclusion p ϖ).functor.obj
        ((Opens.map (frobeniusTopHom hI)).obj V) =
      (Opens.map (spaComapTopHom frobenius (TauCeti.WittVector.continuous_frobenius hI)
        (fun _ _ ↦ Subring.mem_top _))).obj
        ((isOpenEmbedding_spaYInclusion p ϖ).functor.obj V) := by
  refine le_antisymm (functor_obj_map_frobeniusTopHom_le hI V) ?_
  rintro w ⟨v, hv, hvw⟩
  have hvw' : v.val = comap frobenius w.val := by
    simpa [spaYInclusion_apply_val ϖ v] using congrArg Subtype.val hvw
  have hw : w.val ∈ spaY p ϖ := (comap_frobenius_mem_spaY_iff hI _).mp (hvw' ▸ v.property)
  refine ⟨⟨w.val, hw⟩, ?_, Subtype.ext (spaYInclusion_apply_val ϖ _)⟩
  have : frobeniusHomeomorph hI ⟨w.val, hw⟩ = v :=
    Subtype.ext ((frobeniusHomeomorph_apply_val hI _).trans hvw'.symm)
  exact Opens.mem_map.mpr (this ▸ hv)

end TopHom

section Frobenius

variable [IsTopologicalRing (WittVector p R)] [CharP R p] [PerfectRing R p] {ϖ : R}
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-- *Witt Frobenius acting on the structure presheaf of
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`*: the isomorphism
$`\mathcal{O} \cong \varphi_* \mathcal{O}` obtained by transporting the presentation-limit presheaf
along the automorphism $`\varphi` of the pair $`(\mathbb{W} R, \mathbb{W} R)`, where $`\varphi` acts
on points by $`v \mapsto v \circ \varphi`. -/
abbrev presentationLimitPresheafFrobeniusIso :=
  presentationLimitPresheafIsoPushforward (P := P) (P' := P)
    (Aplus := (⊤ : Subring (WittVector p R))) (Bplus := ⊤) frobenius
    (TauCeti.WittVector.continuous_frobenius hI) (fun _ _ ↦ Subring.mem_top _)
    ((frobeniusEquiv p R).symm : WittVector p R →+* WittVector p R)
    (TauCeti.WittVector.continuous_frobeniusEquiv_symm hI)
    (fun a ↦ (frobeniusEquiv p R).symm_apply_apply a)
    (fun b ↦ (frobeniusEquiv p R).apply_symm_apply b) (fun _ _ ↦ Subring.mem_top _)

/-- *Witt Frobenius as an automorphism of the pre-adic space
$`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)`*: the isomorphism in $`\mathcal{V}^{\mathrm{pre}}`
induced by the automorphism $`\varphi` of the pair $`(\mathbb{W} R, \mathbb{W} R)`. On points it is
$`v \mapsto v \circ \varphi`, on sections it is {name}`presentationLimitPresheafFrobeniusIso`, and
it matches the stalk valuations: through the Frobenius map of stalks
$`\mathcal{O}_{v \circ \varphi} \to \mathcal{O}_v`, the stalk valuation at $`v \circ \varphi` is the
pullback of the stalk valuation at $`v` ({name}`TauCeti.PreAdicSpace.Hom.stalkValuation_eq_comap`).
No sheaf condition on $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` is needed. -/
abbrev presentationLimitPreAdicSpaceFrobeniusIso :=
  presentationLimitPreAdicSpaceComapIso (P := P) (P' := P)
    (Aplus := (⊤ : Subring (WittVector p R))) (Bplus := ⊤) frobenius
    (TauCeti.WittVector.continuous_frobenius hI) (fun _ _ ↦ Subring.mem_top _)
    ((frobeniusEquiv p R).symm : WittVector p R →+* WittVector p R)
    (TauCeti.WittVector.continuous_frobeniusEquiv_symm hI)
    (fun a ↦ (frobeniusEquiv p R).symm_apply_apply a)
    (fun b ↦ (frobeniusEquiv p R).apply_symm_apply b) (fun _ _ ↦ Subring.mem_top _)
    -- every element of the `(p, [ϖ])`-adic ring `𝕎 R` is power-bounded
    (fun _ _ ↦ haveI := hI.isLinearTopology
      isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _))
    (fun _ _ ↦ haveI := hI.isLinearTopology
      isPowerBounded_iff.mpr (isBounded_of_isLinearTopology _)) le_top le_top

/-- *Frobenius acting on $`\mathcal{O}_{\mathcal{Y}}`*: the morphism
$`\mathcal{O}_{\mathcal{Y}} \to \varphi_* \mathcal{O}_{\mathcal{Y}}` whose component on an open
$`V \subseteq \mathcal{Y}` is the map $`\mathcal{O}(V) \to \mathcal{O}(\varphi^{-1}V)` induced by
the Witt-vector Frobenius $`\varphi`, an automorphism of the pair $`(\mathbb{W} R, \mathbb{W} R)`.
Here $`\varphi` acts on points by $`v \mapsto v \circ \varphi`. -/
def spaYPresheafFrobenius :
    spaYPresheaf P ϖ ⟶ (TopCat.Presheaf.pushforward _ (frobeniusTopHom hI)).obj
      (spaYPresheaf P ϖ) where
  app V := (presentationLimitPresheafFrobeniusIso P hI).hom.app
      (op ((isOpenEmbedding_spaYInclusion p ϖ).functor.obj V.unop)) ≫
    (presentationLimitPresheaf P ⊤).map (homOfLE (functor_obj_map_frobeniusTopHom_le hI V.unop)).op
  naturality V W f := by
    have h := (presentationLimitPresheafFrobeniusIso P hI).hom.naturality
      ((isOpenEmbedding_spaYInclusion p ϖ).functor.op.map f)
    dsimp only [spaYPresheaf, Functor.comp_map, Functor.op_obj, Functor.op_map,
      TopCat.Presheaf.pushforward_obj_map] at h ⊢
    simp only [Category.assoc, reassoc_of% h, ← Functor.map_comp]
    rfl

/-- The component of {name}`spaYPresheafFrobenius` on $`V \subseteq \mathcal{Y}` is that of
{name}`presentationLimitPresheafFrobeniusIso` on {lean}`V`, followed by restriction from
$`\varphi^{-1}V` computed in $`\operatorname{Spa}(\mathbb{W} R, \mathbb{W} R)` to $`\varphi^{-1}V`
computed in $`\mathcal{Y}`. -/
theorem spaYPresheafFrobenius_app (V : (Opens (spaY p ϖ))ᵒᵖ) :
    (spaYPresheafFrobenius P hI).app V =
      eqToHom (spaYPresheaf_obj P ϖ V) ≫
        (presentationLimitPresheafFrobeniusIso P hI).hom.app
          (op ((isOpenEmbedding_spaYInclusion p ϖ).functor.obj V.unop)) ≫
        (presentationLimitPresheaf P ⊤).map
          (homOfLE (functor_obj_map_frobeniusTopHom_le hI V.unop)).op ≫
        eqToHom (spaYPresheaf_obj P ϖ (op ((Opens.map (frobeniusTopHom hI)).obj V.unop))).symm :=
  (rfl)

/-- *Frobenius acts on the sections of $`\mathcal{O}_{\mathcal{Y}}` by isomorphisms*: each component
$`\mathcal{O}_{\mathcal{Y}}(V) \to \mathcal{O}_{\mathcal{Y}}(\varphi^{-1}V)` of
{name}`spaYPresheafFrobenius` is an isomorphism of complete separated topological rings. -/
instance isIso_spaYPresheafFrobenius_app (V : (Opens (spaY p ϖ))ᵒᵖ) :
    IsIso ((spaYPresheafFrobenius P hI).app V) := by
  rw [spaYPresheafFrobenius_app,
    Subsingleton.elim (homOfLE (functor_obj_map_frobeniusTopHom_le hI V.unop))
      (eqToHom (functor_obj_map_frobeniusTopHom hI V.unop)), eqToHom_op, eqToHom_map]
  infer_instance

/-- *Frobenius acting on $`q_* \mathcal{O}_{\mathcal{Y}}`*: the pushforward along
$`q : \mathcal{Y} \to \mathcal{X}` of {name}`spaYPresheafFrobenius`, an endomorphism because
$`q \circ \varphi = q`. Its component on an open $`U \subseteq \mathcal{X}` is the map
$`\mathcal{O}_{\mathcal{Y}}(q^{-1}U) \to \mathcal{O}_{\mathcal{Y}}(\varphi^{-1}q^{-1}U) = \mathcal{O}_{\mathcal{Y}}(q^{-1}U)`
induced by Frobenius. -/
def pushforwardSpaYPresheafFrobenius :
    (TopCat.Presheaf.pushforward _ (quotientTopHom hI)).obj (spaYPresheaf P ϖ) ⟶
      (TopCat.Presheaf.pushforward _ (quotientTopHom hI)).obj (spaYPresheaf P ϖ) :=
  (TopCat.Presheaf.pushforward _ (quotientTopHom hI)).map (spaYPresheafFrobenius P hI) ≫
    (TopCat.Presheaf.Pushforward.comp _ _ _).inv ≫
    (TopCat.Presheaf.pushforwardEq (frobeniusTopHom_comp_quotientTopHom hI) _).hom

/-- The component of {name}`pushforwardSpaYPresheafFrobenius` on $`U \subseteq \mathcal{X}` is the
component of {name}`spaYPresheafFrobenius` on $`q^{-1}U`, followed by the identification
$`\varphi^{-1}q^{-1}U = q^{-1}U`. -/
@[simp]
theorem pushforwardSpaYPresheafFrobenius_app (U : (Opens (spaX hI))ᵒᵖ) :
    (pushforwardSpaYPresheafFrobenius P hI).app U =
      (spaYPresheafFrobenius P hI).app (op ((Opens.map (quotientTopHom hI)).obj U.unop)) ≫
        (spaYPresheaf P ϖ).map (eqToHom (congrArg op
          (by rw [← Opens.map_comp_obj, frobeniusTopHom_comp_quotientTopHom] :
            (Opens.map (frobeniusTopHom hI)).obj ((Opens.map (quotientTopHom hI)).obj U.unop) =
              (Opens.map (quotientTopHom hI)).obj U.unop))) := by
  simp [pushforwardSpaYPresheafFrobenius]

end Frobenius

/-! ### The structure presheaf of $`\mathcal{X}` -/

section SpaX

variable [IsTopologicalRing (WittVector p R)] [CharP R p] [PerfectRing R p] {ϖ : R}
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-- *The structure presheaf $`\mathcal{O}_{\mathcal{X}}` of the Frobenius orbit space
$`\mathcal{X} = \mathcal{Y} / \varphi^{\mathbb{Z}}`*, given on an open $`U \subseteq \mathcal{X}` by
the Frobenius-invariant sections $`\mathcal{O}_{\mathcal{Y}}(q^{-1}U)^{\varphi=1}`: the equalizer of
the identity and Frobenius on $`q_* \mathcal{O}_{\mathcal{Y}}`, in presheaves of complete separated
topological rings. The characterizing API is {forward}`spaXPresheafι` with
{forward}`isLimitSpaXPresheafFork`, and on sections {forward}`isClosedEmbedding_spaXPresheafι_app`
with {forward}`range_spaXPresheafι_app`. -/
def spaXPresheaf : (TopCat.of (spaX hI)).Presheaf CompleteSeparatedTopCommRingCat.{v} :=
  equalizer (𝟙 _) (pushforwardSpaYPresheafFrobenius P hI)

/-- The inclusion $`\mathcal{O}_{\mathcal{X}} \to q_* \mathcal{O}_{\mathcal{Y}}` of the
Frobenius-invariant sections. -/
def spaXPresheafι :
    spaXPresheaf P hI ⟶
      (TopCat.Presheaf.pushforward _ (quotientTopHom hI)).obj (spaYPresheaf P ϖ) :=
  equalizer.ι _ _

/-- Sections of $`\mathcal{O}_{\mathcal{X}}` are Frobenius-invariant. -/
@[reassoc (attr := simp)]
theorem spaXPresheafι_comp_pushforwardSpaYPresheafFrobenius :
    spaXPresheafι P hI ≫ pushforwardSpaYPresheafFrobenius P hI = spaXPresheafι P hI :=
  (equalizer.condition _ _).symm.trans (Category.comp_id _)

/-- *The universal property of $`\mathcal{O}_{\mathcal{X}}`*: with its inclusion into
$`q_* \mathcal{O}_{\mathcal{Y}}`, it is the equalizer of the identity and Frobenius. -/
def isLimitSpaXPresheafFork :
    IsLimit (Fork.ofι (f := 𝟙 _) (g := pushforwardSpaYPresheafFrobenius P hI)
      (spaXPresheafι P hI) (by simp)) :=
  equalizerIsEqualizer _ _

/-- On the sections over {lean}`U`, the inclusion
$`\mathcal{O}_{\mathcal{X}}(U) \to \mathcal{O}_{\mathcal{Y}}(q^{-1}U)` is a homeomorphism onto the
agreement subring of the identity and Frobenius, followed by the inclusion of that subring. -/
private theorem exists_homeomorph_eqLocus (U : (Opens (spaX hI))ᵒᵖ) :
    ∃ e : (spaXPresheaf P hI).obj U ≃ₜ RingHom.eqLocus (RingHom.id _)
        ((pushforwardSpaYPresheafFrobenius P hI).app U).hom.val,
      ⇑((spaXPresheafι P hI).app U).hom.val = Subtype.val ∘ e := by
  -- Evaluation at `U` followed by the inclusion into `TopCommRingCat` preserves the equalizer,
  -- which in `TopCommRingCat` is the agreement subring `equalizerFork`.
  let G := (evaluation (Opens (spaX hI))ᵒᵖ CompleteSeparatedTopCommRingCat.{v}).obj U ⋙
    TopCommRingCat.isCompleteSeparated.ι
  let hl := isLimitMapConeForkEquiv G _ (isLimitOfPreserves G (isLimitSpaXPresheafFork P hI))
  let e := hl.conePointUniqueUpToIso (TopCommRingCat.equalizerForkIsLimit _ _)
  have he := hl.conePointUniqueUpToIso_hom_comp (TopCommRingCat.equalizerForkIsLimit _ _)
    WalkingParallelPair.zero
  refine ⟨TopCat.homeoOfIso ((forget₂ _root_.TopCommRingCat TopCat).mapIso e), funext fun x ↦ ?_⟩
  exact (ConcreteCategory.congr_hom he x).symm

/-- On each open $`U \subseteq \mathcal{X}`, the inclusion
$`\mathcal{O}_{\mathcal{X}}(U) \to \mathcal{O}_{\mathcal{Y}}(q^{-1}U)` is a monomorphism: evaluation
at {lean}`U` preserves the equalizer defining $`\mathcal{O}_{\mathcal{X}}`. -/
instance mono_spaXPresheafι_app (U : (Opens (spaX hI))ᵒᵖ) :
    Mono ((spaXPresheafι P hI).app U) :=
  Fork.IsLimit.mono (isLimitMapConeForkEquiv _ _
    (isLimitOfPreserves ((evaluation _ CompleteSeparatedTopCommRingCat.{v}).obj U)
      (isLimitSpaXPresheafFork P hI)))

/-- *The sections of $`\mathcal{O}_{\mathcal{X}}` embed in those of $`\mathcal{O}_{\mathcal{Y}}`*:
on each open $`U \subseteq \mathcal{X}`, the inclusion
$`\mathcal{O}_{\mathcal{X}}(U) \to \mathcal{O}_{\mathcal{Y}}(q^{-1}U)` is a closed embedding. -/
theorem isClosedEmbedding_spaXPresheafι_app (U : (Opens (spaX hI))ᵒᵖ) :
    IsClosedEmbedding ((spaXPresheafι P hI).app U).hom.val := by
  obtain ⟨e, he⟩ := exists_homeomorph_eqLocus P hI U
  have hcl : IsClosed {s | s = ((pushforwardSpaYPresheafFrobenius P hI).app U).hom.val s} :=
    isClosed_eq continuous_id ((pushforwardSpaYPresheafFrobenius P hI).app U).hom.property
  rw [he]
  -- membership in `RingHom.eqLocus f g` is `f s = g s` by definition (`RingHom.mem_eqLocus` is
  -- proved by `Iff.rfl`), so the agreement subring is the closed set `hcl` as a subtype
  exact hcl.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

/-- *The sections of $`\mathcal{O}_{\mathcal{X}}` are the Frobenius-invariant sections of
$`\mathcal{O}_{\mathcal{Y}}`*: on each open $`U \subseteq \mathcal{X}`, the image of
$`\mathcal{O}_{\mathcal{X}}(U)` in $`\mathcal{O}_{\mathcal{Y}}(q^{-1}U)` consists of the sections
fixed by Frobenius. -/
theorem range_spaXPresheafι_app (U : (Opens (spaX hI))ᵒᵖ) :
    Set.range ((spaXPresheafι P hI).app U).hom.val =
      {s | ((pushforwardSpaYPresheafFrobenius P hI).app U).hom.val s = s} := by
  obtain ⟨e, he⟩ := exists_homeomorph_eqLocus P hI U
  rw [he, Set.range_comp, e.range_coe, Set.image_univ, Subtype.range_coe_subtype]
  ext s
  exact eq_comm

/-- *$`\mathcal{O}_{\mathcal{X}}` is a sheaf when $`\mathcal{O}_{\mathcal{Y}}` is*: pushforwards and
equalizers of sheaves are sheaves. -/
theorem isSheaf_spaXPresheaf (h : (spaYPresheaf P ϖ).IsSheaf) : (spaXPresheaf P hI).IsSheaf :=
  TopCat.limit_isSheaf _ fun j ↦ by
    cases j <;> exact TopCat.Sheaf.pushforward_sheaf_of_sheaf _ h

end SpaX

end TauCeti.FarguesFontaine
