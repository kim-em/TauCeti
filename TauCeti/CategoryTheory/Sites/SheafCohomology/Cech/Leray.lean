/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.ShortComplex.Injective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import scripts.DocRoles

set_option doc.verso true

/-!
# Leray's acyclicity theorem for a covering of a site

Let $`(C, J)` be a site with finite products and a terminal object $`T`, let $`U` be a family of
objects covering the terminal object ({name}`CategoryTheory.GrothendieckTopology.CoversTop`), and
let $`F` be an abelian sheaf with no cohomology in positive degrees on any finite product
$`U(a(0)) \times \cdots \times U(a(m))` of members of $`U` (a _Leray covering_ for $`F`). Then the
Čech cohomology $`H^n(U, F)`, the cohomology of the Čech complex $`\check{C}(U, F)`, is isomorphic
to the sheaf cohomology $`H^n(F)` in every degree, naturally in $`F`
({forward}`TauCeti.CategoryTheory.homologyCechComplexIsoH`).

For a covering $`\{U_i \longrightarrow V\}` of an object $`V` of a site with fibre products, it can
be applied to the site $`C/V`, whose products are the fibre products over $`V`. For an open cover of
a topological space it is
{name (scope := "TauCeti.Topology.Sheaves.Leray.Basic")}`TauCeti.Topology.homologyCechComplexIsoH`,
which is derived from it.

The proof is by dimension shifting. Embed $`F` into an injective sheaf $`I`, with cokernel $`Q`.

* On every finite product $`V` of members of $`U`, the sequence of sections
  $`0 \longrightarrow F(V) \longrightarrow I(V) \longrightarrow Q(V) \longrightarrow 0` is exact,
  because $`H^1(V, F) = 0`; so the Čech complexes form a short exact sequence
  $`0 \longrightarrow \check{C}(U, F) \longrightarrow \check{C}(U, I) \longrightarrow \check{C}(U, Q) \longrightarrow 0`.
* $`\check{C}(U, I)` has no cohomology in positive degrees, as for every injective abelian sheaf
  ({name}`TauCeti.CategoryTheory.exactAt_cechComplexFunctor_obj_obj_of_injective`). This holds on
  any site, so the argument uses it in place of the flasqueness of injective sheaves on a
  topological space. Nor has $`I` sheaf cohomology in positive degrees. The two long exact sequences
  then give $`H^{n+1}(U, F) \cong H^n(U, Q)` and $`H^{n+1}(F) \cong H^n(Q)` for $`n \ge 1`, while in
  degree one both $`H^1(U, F)` and $`H^1(F)` are the cokernel of $`I(T) \longrightarrow Q(T)`, since
  $`H^0(U, -)` and $`H^0(-)` are both global sections.
* $`Q` is again acyclic on the finite products, as $`H^k(V, Q) \cong H^{k+1}(V, F)` for $`k \ge 1`.

Induction on the degree, for all sheaves at once, concludes.

## Main results

* {forward}`TauCeti.CategoryTheory.cechInjectiveCokernelSequence`: the sequence of Čech complexes of
  the chosen injective cokernel sequence
  $`0 \longrightarrow F \longrightarrow I \longrightarrow Q \longrightarrow 0`, with its maps
  {forward}`TauCeti.CategoryTheory.cechInjectiveCokernelSequenceMap` induced by morphisms of sheaves
  and {forward}`TauCeti.CategoryTheory.cechInjectiveCokernelSequenceRefinement` induced by
  refinements of families; it is left exact
  ({forward}`TauCeti.CategoryTheory.cechInjectiveCokernelSequence_exact`), and short exact when $`F`
  has no first cohomology on the finite products of members of $`U`
  ({forward}`TauCeti.CategoryTheory.cechInjectiveCokernelSequence_shortExact`);
* {forward}`TauCeti.CategoryTheory.homologyCechComplexIsoH`: for a Leray covering $`U`,
  $`H^n(U, F) \cong H^n(F)` for every $`n`;
* {forward}`TauCeti.CategoryTheory.homologyMap_comp_homologyCechComplexIsoH_hom`: this isomorphism
  is natural in $`F`;
* {forward}`TauCeti.CategoryTheory.homologyCechComplexIsoH_zero`: in degree $`0` it is the
  identification of both groups with the global sections
  ({name}`TauCeti.CategoryTheory.homologyZeroCechIso`);
* {forward}`TauCeti.CategoryTheory.δ_comp_homologyCechComplexIsoH_one_hom` and
  {forward}`TauCeti.CategoryTheory.δ_comp_homologyCechComplexIsoH_succ_hom`: it intertwines the
  connecting maps of the Čech and sheaf injective cokernel sequences;
* {forward}`TauCeti.CategoryTheory.homologyMap_cechComplexMap_comp_homologyCechComplexIsoH_hom`: it
  is compatible with refinement of Leray coverings.

## References

The formalization is adapted from split 6 of the [lookahead
development](https://github.com/roed-math/TauCeti-w2-fresh/tree/lookahead/SchemeAndStackFoundations/leray-spectral-sequence),
at commit [877ee62][TauCetiw2fresh-877ee62]
({url}`https://github.com/roed-math/TauCeti-w2-fresh/tree/877ee6253118ae038b46aca137f48841db354fe9`).
The degree $`0` part of that development is in
{module}`TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero`.

* [Stacks: Tag 03AV](https://stacks.math.columbia.edu/tag/03AV), Section 21.10 on Čech cohomology
  and cohomology, and [Stacks: Tag 03OW](https://stacks.math.columbia.edu/tag/03OW), for Leray's
  acyclicity theorem.
* R. Hartshorne, _Algebraic Geometry_, Exercise III.4.11, for an open cover of a topological space.

[TauCetiw2fresh-877ee62]: https://github.com/roed-math/TauCeti-w2-fresh/tree/877ee6253118ae038b46aca137f48841db354fe9
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w' v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] {ι : Type v} (U : ι → C) {T : C} (hT : IsTerminal T)
  (hU : J.CoversTop U)

/-! ### The Čech complexes of an injective cokernel sequence -/

variable [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]

/-- The sequence of Čech complexes
$`0 \longrightarrow \check{C}(U, F) \longrightarrow \check{C}(U, I) \longrightarrow \check{C}(U, Q) \longrightarrow 0`
of the chosen injective cokernel sequence
$`0 \longrightarrow F \longrightarrow I \longrightarrow Q \longrightarrow 0`
({name}`TauCeti.injectiveCokernelSequence`) for the family {lean}`U`. It is short exact when
{lean}`F` has no first cohomology on the finite products of members of {lean}`U`. -/
abbrev cechInjectiveCokernelSequence (F : Sheaf J AddCommGrpCat.{v}) :
    ShortComplex (CochainComplex AddCommGrpCat.{v} ℕ) :=
  -- this is `((injectiveCokernelSequence F).map (sheafToPresheaf _ _)).map (cechComplexFunctor U)`,
  -- restated so that its objects are syntactically the Čech complexes of `F`, `I` and `Q`
  ShortComplex.mk ((cechComplexFunctor U).map (Injective.ι F).hom)
    ((cechComplexFunctor U).map (cokernel.π (Injective.ι F)).hom)
    (((injectiveCokernelSequence F).map (sheafToPresheaf _ AddCommGrpCat.{v})).map
      (cechComplexFunctor U)).zero

/-- A morphism $`F \longrightarrow G` induces a morphism of the sequences of Čech complexes of the
chosen injective cokernel sequences, through
{name}`CategoryTheory.ShortComplex.ShortExact.homOfInjective`. -/
def cechInjectiveCokernelSequenceMap {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) :
    cechInjectiveCokernelSequence U F ⟶ cechInjectiveCokernelSequence U G :=
  (sheafToPresheaf J AddCommGrpCat.{v} ⋙ cechComplexFunctor U).mapShortComplex.map
    ((injectiveCokernelSequence_shortExact F).homOfInjective
      (T := injectiveCokernelSequence G) f)

/-- On the first term, the map of Čech sequences is induced by the original morphism. -/
@[simp]
theorem cechInjectiveCokernelSequenceMap_τ₁ {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) :
    (cechInjectiveCokernelSequenceMap U f).τ₁ = (cechComplexFunctor U).map f.hom := by
  simp [cechInjectiveCokernelSequenceMap]

/-- On the injective term, the map of Čech sequences is induced by the chosen injective lift. -/
@[simp]
theorem cechInjectiveCokernelSequenceMap_τ₂ {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) :
    (cechInjectiveCokernelSequenceMap U f).τ₂ =
      (cechComplexFunctor U).map
        ((injectiveCokernelSequence_shortExact F).homOfInjective
          (T := injectiveCokernelSequence G) f).τ₂.hom :=
  (rfl)

/-- On the quotient term, the map of Čech sequences is induced by the chosen quotient map. -/
@[simp]
theorem cechInjectiveCokernelSequenceMap_τ₃ {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) :
    (cechInjectiveCokernelSequenceMap U f).τ₃ =
      (cechComplexFunctor U).map
        ((injectiveCokernelSequence_shortExact F).homOfInjective
          (T := injectiveCokernelSequence G) f).τ₃.hom :=
  (rfl)

/-- The sequence of Čech complexes of the chosen injective cokernel sequence is left exact: it is
exact at $`\check{C}(U, I)`. -/
theorem cechInjectiveCokernelSequence_exact (F : Sheaf J AddCommGrpCat.{v}) :
    (cechInjectiveCokernelSequence U F).Exact :=
  (injectiveCokernelSequence_shortExact F).exact.map_of_mono_of_preservesKernel
    (sheafToPresheaf _ AddCommGrpCat.{v} ⋙ cechComplexFunctor U) inferInstance inferInstance

/-- The sequence of Čech complexes of the chosen injective cokernel sequence is left exact: the
map $`\check{C}(U, F) \longrightarrow \check{C}(U, I)` is a monomorphism. -/
instance mono_cechInjectiveCokernelSequence_f (F : Sheaf J AddCommGrpCat.{v}) :
    Mono (cechInjectiveCokernelSequence U F).f :=
  Functor.map_mono (sheafToPresheaf _ AddCommGrpCat.{v} ⋙ cechComplexFunctor U) (Injective.ι F)

/-- A morphism of families $`U \longrightarrow V` induces a morphism from the sequence of Čech
complexes of the chosen injective cokernel sequence for {lean}`V` to that for {lean}`U`, through
{name}`cechComplexMap`. -/
def cechInjectiveCokernelSequenceRefinement {κ : Type v} (V : κ → C)
    (F : Sheaf J AddCommGrpCat.{v}) (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechInjectiveCokernelSequence V F ⟶ cechInjectiveCokernelSequence U F where
  τ₁ := cechComplexMap F.obj φ
  τ₂ := cechComplexMap (Injective.under F).obj φ
  τ₃ := cechComplexMap (cokernel (Injective.ι F)).obj φ
  comm₁₂ := (cechComplexMap_naturality F.obj (Injective.ι F).hom φ).symm
  comm₂₃ := (cechComplexMap_naturality (Injective.under F).obj
    (cokernel.π (Injective.ι F)).hom φ).symm

/-- On the first term, the refinement map of Čech sequences is the refinement map of {lean}`F`. -/
@[simp]
theorem cechInjectiveCokernelSequenceRefinement_τ₁ {κ : Type v} (V : κ → C)
    (F : Sheaf J AddCommGrpCat.{v}) (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    (cechInjectiveCokernelSequenceRefinement U V F φ).τ₁ = cechComplexMap F.obj φ :=
  (rfl)

/-- On the injective term, the refinement map of Čech sequences is the refinement map of $`I`. -/
@[simp]
theorem cechInjectiveCokernelSequenceRefinement_τ₂ {κ : Type v} (V : κ → C)
    (F : Sheaf J AddCommGrpCat.{v}) (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    (cechInjectiveCokernelSequenceRefinement U V F φ).τ₂ =
      cechComplexMap (Injective.under F).obj φ :=
  (rfl)

/-- On the quotient term, the refinement map of Čech sequences is the refinement map of $`Q`. -/
@[simp]
theorem cechInjectiveCokernelSequenceRefinement_τ₃ {κ : Type v} (V : κ → C)
    (F : Sheaf J AddCommGrpCat.{v}) (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    (cechInjectiveCokernelSequenceRefinement U V F φ).τ₃ =
      cechComplexMap (cokernel (Injective.ι F)).obj φ :=
  (rfl)

/-- If {lean}`F` has no first cohomology on the finite products
$`U(a(0)) \times \cdots \times U(a(m))` of members of the family, the sections of
$`0 \longrightarrow F \longrightarrow I \longrightarrow Q \longrightarrow 0` on them are short
exact, so the sequence of Čech complexes
$`0 \longrightarrow \check{C}(U, F) \longrightarrow \check{C}(U, I) \longrightarrow \check{C}(U, Q) \longrightarrow 0`
is short exact. -/
theorem cechInjectiveCokernelSequence_shortExact [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
    {F : Sheaf J AddCommGrpCat.{v}}
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι), Subsingleton (F.H'.{w'} 1 (∏ᶜ fun j ↦ U (a j)))) :
    (cechInjectiveCokernelSequence U F).ShortExact :=
  shortExact_map_cechComplexFunctor U
    ((injectiveCokernelSequence F).map (sheafToPresheaf _ AddCommGrpCat.{v})) fun m a ↦
      _root_.CategoryTheory.Sheaf.H'.shortExact_map_sheafSections
        (injectiveCokernelSequence_shortExact F) _ (hF m a)

/-! ### Dimension shifting -/

variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- The Leray condition: {lean}`F` has no cohomology in positive degrees on the finite products
$`U(a(0)) \times \cdots \times U(a(m))` of members of the family. -/
private def IsLerayProd (F : Sheaf J AddCommGrpCat.{v}) : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ), Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j)))

variable {U}

/-- The Čech complexes of the injective cokernel sequence of a Leray sheaf form a short exact
sequence. -/
private lemma cechSeq_shortExact {F : Sheaf J AddCommGrpCat.{v}} (hF : IsLerayProd U F) :
    (cechInjectiveCokernelSequence U F).ShortExact :=
  cechInjectiveCokernelSequence_shortExact U fun m a ↦ hF m a 0

/-- The cokernel $`Q` of the chosen injective embedding of a Leray sheaf is again Leray. -/
private lemma isLerayProd_cokernel {F : Sheaf J AddCommGrpCat.{v}} (hF : IsLerayProd U F) :
    IsLerayProd U (cokernel (Injective.ι F)) :=
  fun m a k ↦ _root_.CategoryTheory.Sheaf.H'.subsingleton_X₃
    (injectiveCokernelSequence_shortExact F) _ (k + 1)
    (Abelian.Ext.subsingleton_of_injective _ _ _) (hF m a (k + 1))

variable (U)

omit [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
/-- The injective sheaf {lean}`Injective.under F` has no Čech cohomology in positive degrees. -/
private lemma isZero_homology_cechComplex_under (F : Sheaf J AddCommGrpCat.{v}) (k : ℕ) :
    IsZero (((cechComplexFunctor U).obj (Injective.under F).obj).homology (k + 1)) :=
  (exactAt_cechComplexFunctor_obj_obj_of_injective U (Injective.under F) k).isZero_homology

/-- The Čech connecting map $`H^n(U, Q) \longrightarrow H^{n+1}(U, F)` is onto. -/
private lemma epi_δ_cechSeq {F : Sheaf J AddCommGrpCat.{v}} (hF : IsLerayProd U F) (n : ℕ) :
    Epi ((cechSeq_shortExact hF).δ n (n + 1) rfl) :=
  (cechSeq_shortExact hF).epi_δ n (n + 1) _ (isZero_homology_cechComplex_under U F n)

omit [HasFiniteProducts C] in
/-- The connecting map $`H^0(Q) \longrightarrow H^1(F)` is onto, since $`H^1` of the injective sheaf
vanishes. -/
private lemma epi_ofHom_δ_zero (F : Sheaf J AddCommGrpCat.{v}) :
    Epi (AddCommGrpCat.ofHom
      (_root_.CategoryTheory.Sheaf.H.δ (injectiveCokernelSequence_shortExact F) 0 1 rfl)) :=
  (AddCommGrpCat.epi_iff_surjective _).2 (_root_.CategoryTheory.Sheaf.H.δ_surjective
    (injectiveCokernelSequence_shortExact F) 0 1 rfl inferInstance)

include hU

/-- In degree one, Čech cohomology and sheaf cohomology of a Leray sheaf {lean}`F` are both the
cokernel of the degree $`0` map induced by $`I \longrightarrow Q`, through their connecting maps. -/
private def cechIsoOne (F : Sheaf J AddCommGrpCat.{v}) (hF : IsLerayProd U F) :
    ((cechComplexFunctor U).obj F.obj).homology 1 ≅
      AddCommGrpCat.of (_root_.CategoryTheory.Sheaf.H.{v} F 1) :=
  have := epi_δ_cechSeq U hF 0
  have := epi_ofHom_δ_zero F
  CokernelCofork.mapIsoOfIsColimit
    ((cechSeq_shortExact hF).homology_exact₃ 0 1 rfl).gIsCokernel
    (_root_.CategoryTheory.Sheaf.H.longSequence_exact₃'
      (injectiveCokernelSequence_shortExact F) 0 1 rfl).gIsCokernel
    (Arrow.isoMk (homologyZeroCechIso U hT hU (Injective.under F))
      (homologyZeroCechIso U hT hU (cokernel (Injective.ι F)))
      (homologyMap_comp_homologyZeroCechIso_hom U hT hU (cokernel.π (Injective.ι F))).symm)

/-- The degree-one comparison commutes with the Čech connecting map
$`H^0(U, Q) \longrightarrow H^1(U, F)` and $`H^0(Q) \longrightarrow H^1(F)`. -/
private lemma δ_comp_cechIsoOne_hom (F : Sheaf J AddCommGrpCat.{v}) (hF : IsLerayProd U F) :
    (cechSeq_shortExact hF).δ 0 1 rfl ≫ (cechIsoOne U hT hU F hF).hom =
      (homologyZeroCechIso U hT hU _).hom ≫ AddCommGrpCat.ofHom
        (_root_.CategoryTheory.Sheaf.H.δ (injectiveCokernelSequence_shortExact F) 0 1 rfl) := by
  have := epi_δ_cechSeq U hF 0
  exact CokernelCofork.π_mapOfIsColimit _
    ((cechSeq_shortExact hF).homology_exact₃ 0 1 rfl).gIsCokernel _

/-- *Leray's theorem, in the form constructed by induction.* The comparison is defined by dimension
shifting along the chosen injective cokernel sequence
$`0 \longrightarrow F \longrightarrow I \longrightarrow Q \longrightarrow 0`: in degree $`0` both
groups are the global sections, in degree $`1` both are the cokernel of the degree $`0` map induced
by $`I \longrightarrow Q`, and in degree $`n + 2` both are identified with degree $`n + 1` of $`Q`
by the connecting maps. -/
private def cechIsoAux :
    (n : ℕ) → (F : Sheaf J AddCommGrpCat.{v}) → IsLerayProd U F →
      (((cechComplexFunctor U).obj F.obj).homology n ≅
        AddCommGrpCat.of (_root_.CategoryTheory.Sheaf.H.{v} F n))
  | 0, F, _ => homologyZeroCechIso U hT hU F
  | 1, F, hF => cechIsoOne U hT hU F hF
  | n + 1 + 1, F, hF =>
    ((cechSeq_shortExact hF).δIso (n + 1) (n + 1 + 1) rfl
        (isZero_homology_cechComplex_under U F n)
        (isZero_homology_cechComplex_under U F (n + 1))).symm ≪≫
      cechIsoAux (n + 1) _ (isLerayProd_cokernel hF) ≪≫
      (AddEquiv.ofBijective _ (_root_.CategoryTheory.Sheaf.H.δ_bijective
        (injectiveCokernelSequence_shortExact F) (n + 1) (n + 1 + 1) rfl
        inferInstance inferInstance)).toAddCommGrpIso

/-- In positive degrees the comparison commutes with the connecting maps of the chosen injective
cokernel sequence $`0 \longrightarrow F \longrightarrow I \longrightarrow Q \longrightarrow 0`. -/
@[reassoc]
private lemma δ_comp_cechIsoAux_hom (n : ℕ) (F : Sheaf J AddCommGrpCat.{v})
    (hF : IsLerayProd U F) :
    (cechSeq_shortExact hF).δ n (n + 1) rfl ≫ (cechIsoAux U hT hU (n + 1) F hF).hom =
      (cechIsoAux U hT hU n _ (isLerayProd_cokernel hF)).hom ≫ AddCommGrpCat.ofHom
        (_root_.CategoryTheory.Sheaf.H.δ (injectiveCokernelSequence_shortExact F) n (n + 1)
          rfl) := by
  rcases n with _ | n
  · exact δ_comp_cechIsoOne_hom U hT hU F hF
  · have := (cechSeq_shortExact hF).isIso_δ (n + 1) (n + 1 + 1) rfl
      (isZero_homology_cechComplex_under U F n)
      (isZero_homology_cechComplex_under U F (n + 1))
    simp only [cechIsoAux, Iso.trans_hom, Iso.symm_hom, ShortComplex.ShortExact.δIso, asIso_inv,
      IsIso.hom_inv_id_assoc, AddEquiv.toAddCommGrpIso_hom]
    -- `AddEquiv.ofBijective δ _` has underlying homomorphism `δ` by construction; Mathlib states
    -- no lemma for its `toAddMonoidHom`
    rfl

/-- The comparison is natural in the sheaf. -/
private lemma cechIsoAux_naturality (n : ℕ) :
    ∀ {F G : Sheaf J AddCommGrpCat.{v}} (hF : IsLerayProd U F) (hG : IsLerayProd U G)
      (f : F ⟶ G),
      HomologicalComplex.homologyMap ((cechComplexFunctor U).map f.hom) n ≫
          (cechIsoAux U hT hU n G hG).hom =
        (cechIsoAux U hT hU n F hF).hom ≫
          AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map f n) := by
  induction n with
  | zero =>
    intro F G _ _ f
    exact homologyMap_comp_homologyZeroCechIso_hom U hT hU f
  | succ n ih =>
    intro F G hF hG f
    have := epi_δ_cechSeq U hF n
    rw [← cancel_epi ((cechSeq_shortExact hF).δ n (n + 1) rfl)]
    -- `f` extends to a morphism of the chosen injective cokernel sequences, with last component `g`
    let g : cokernel (Injective.ι F) ⟶ cokernel (Injective.ι G) :=
      ((injectiveCokernelSequence_shortExact F).homOfInjective
        (T := injectiveCokernelSequence G) f).τ₃
    have hδC : (cechSeq_shortExact hF).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor U).map f.hom) (n + 1) =
          HomologicalComplex.homologyMap ((cechComplexFunctor U).map g.hom) n ≫
            (cechSeq_shortExact hG).δ n (n + 1) rfl := by
      simpa only [cechInjectiveCokernelSequenceMap_τ₁, cechInjectiveCokernelSequenceMap_τ₃] using
        HomologicalComplex.HomologySequence.δ_naturality
          (cechInjectiveCokernelSequenceMap U f) (cechSeq_shortExact hF) (cechSeq_shortExact hG)
          n (n + 1) rfl
    have hδH : AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map g n) ≫
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.δ
          (injectiveCokernelSequence_shortExact G) n (n + 1) rfl) =
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.δ
          (injectiveCokernelSequence_shortExact F) n (n + 1) rfl) ≫
          AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map f (n + 1)) := by
      ext x
      simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
        Function.comp_apply]
      have h := _root_.CategoryTheory.Sheaf.H.δ_naturality n (n + 1) rfl
        (injectiveCokernelSequence_shortExact F) (injectiveCokernelSequence_shortExact G)
        ((injectiveCokernelSequence_shortExact F).homOfInjective
          (T := injectiveCokernelSequence G) f) x
      rwa [ShortComplex.ShortExact.homOfInjective_τ₁] at h
    rw [reassoc_of% hδC, δ_comp_cechIsoAux_hom,
      reassoc_of% (ih (isLerayProd_cokernel hF) (isLerayProd_cokernel hG) g), hδH,
      ← δ_comp_cechIsoAux_hom_assoc]

/-- The comparison is compatible with refinement of Leray families. -/
private lemma cechIsoAux_refinement {κ : Type v} (V : κ → C) (hV : J.CoversTop V) (n : ℕ) :
    ∀ {F : Sheaf J AddCommGrpCat.{v}} (hFU : IsLerayProd U F) (hFV : IsLerayProd V F)
      (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V),
      HomologicalComplex.homologyMap (cechComplexMap F.obj φ) n ≫
          (cechIsoAux U hT hU n F hFU).hom = (cechIsoAux V hT hV n F hFV).hom := by
  induction n with
  | zero =>
    intro F _ _ φ
    exact homologyMap_cechComplexMap_comp_homologyZeroCechIso_hom U hT hU V hV F φ
  | succ n ih =>
    intro F hFU hFV φ
    have := epi_δ_cechSeq V hFV n
    rw [← cancel_epi ((cechSeq_shortExact hFV).δ n (n + 1) rfl)]
    have hδ : (cechSeq_shortExact hFV).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap (cechComplexMap F.obj φ) (n + 1) =
          HomologicalComplex.homologyMap (cechComplexMap (cokernel (Injective.ι F)).obj φ) n ≫
            (cechSeq_shortExact hFU).δ n (n + 1) rfl :=
      HomologicalComplex.HomologySequence.δ_naturality
        (cechInjectiveCokernelSequenceRefinement U V F φ) _ _ n (n + 1) rfl
    rw [reassoc_of% hδ, δ_comp_cechIsoAux_hom,
      reassoc_of% (ih (isLerayProd_cokernel hFU) (isLerayProd_cokernel hFV) φ),
      δ_comp_cechIsoAux_hom]

/-! ### Leray's theorem -/

/-- *Leray's acyclicity theorem.* Let {lean}`U` be a family of objects of a site with finite
products whose maps to the terminal object {lean}`T` generate a covering sieve, and let {lean}`F` be
an abelian sheaf with no cohomology in positive degrees on any finite product
$`U(a(0)) \times \cdots \times U(a(m))` of members of {lean}`U`. Then the Čech cohomology
$`H^n(U, F)`, the cohomology of the Čech complex of {lean}`F` for {lean}`U`, is isomorphic to the
sheaf cohomology $`H^n(F)`, for every {lean}`n`, naturally in {lean}`F`
({forward}`TauCeti.CategoryTheory.homologyMap_comp_homologyCechComplexIsoH_hom`). -/
def homologyCechComplexIsoH (F : Sheaf J AddCommGrpCat.{v})
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j)))) (n : ℕ) :
    ((cechComplexFunctor U).obj F.obj).homology n ≅
      AddCommGrpCat.of (_root_.CategoryTheory.Sheaf.H.{v} F n) :=
  cechIsoAux U hT hU n F hF

/-- In degree $`0`, the comparison of Leray's theorem is the identification of both groups with
the global sections. -/
@[simp]
lemma homologyCechComplexIsoH_zero (F : Sheaf J AddCommGrpCat.{v})
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j)))) :
    homologyCechComplexIsoH U hT hU F hF 0 = homologyZeroCechIso U hT hU F :=
  (rfl)

/-- In degree one, the comparison of Leray's theorem intertwines the connecting maps
$`H^0(U, Q) \longrightarrow H^1(U, F)` and $`H^0(Q) \longrightarrow H^1(F)` of the chosen injective
cokernel sequence $`0 \longrightarrow F \longrightarrow I \longrightarrow Q \longrightarrow 0`. The
short exactness witness of its Čech complexes may be any one. -/
@[reassoc]
lemma δ_comp_homologyCechComplexIsoH_one_hom (F : Sheaf J AddCommGrpCat.{v})
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (hS : (cechInjectiveCokernelSequence U F).ShortExact) :
    hS.δ 0 1 rfl ≫ (homologyCechComplexIsoH U hT hU F hF 1).hom =
      (homologyZeroCechIso U hT hU (cokernel (Injective.ι F))).hom ≫
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.δ
          (injectiveCokernelSequence_shortExact F) 0 1 rfl) :=
  δ_comp_cechIsoOne_hom U hT hU F hF

/-- In positive degrees, the comparison of Leray's theorem intertwines the connecting maps
$`H^n(U, Q) \longrightarrow H^{n+1}(U, F)` and $`H^n(Q) \longrightarrow H^{n+1}(F)` of the chosen
injective cokernel sequence
$`0 \longrightarrow F \longrightarrow I \longrightarrow Q \longrightarrow 0`, where $`Q` again
satisfies the hypotheses of Leray's theorem. The short exactness witness of its Čech complexes may
be any one. -/
@[reassoc]
lemma δ_comp_homologyCechComplexIsoH_succ_hom (F : Sheaf J AddCommGrpCat.{v})
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (hQ : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton ((cokernel (Injective.ι F)).H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (hS : (cechInjectiveCokernelSequence U F).ShortExact) (n : ℕ) :
    hS.δ n (n + 1) rfl ≫ (homologyCechComplexIsoH U hT hU F hF (n + 1)).hom =
      (homologyCechComplexIsoH U hT hU (cokernel (Injective.ι F)) hQ n).hom ≫
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.δ
          (injectiveCokernelSequence_shortExact F) n (n + 1) rfl) :=
  δ_comp_cechIsoAux_hom U hT hU n F hF

/-- *Naturality of Leray's theorem.* The comparison $`H^n(U, F) \cong H^n(F)` commutes with the maps
induced by a morphism $`F \longrightarrow G` of sheaves which both satisfy the hypotheses of Leray's
theorem. -/
@[reassoc]
theorem homologyMap_comp_homologyCechComplexIsoH_hom {F G : Sheaf J AddCommGrpCat.{v}}
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (hG : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (G.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (f : F ⟶ G) (n : ℕ) :
    HomologicalComplex.homologyMap ((cechComplexFunctor U).map f.hom) n ≫
        (homologyCechComplexIsoH U hT hU G hG n).hom =
      (homologyCechComplexIsoH U hT hU F hF n).hom ≫
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map f n) :=
  cechIsoAux_naturality U hT hU n hF hG f

/-- *Leray's theorem and refinement.* For two families {lean}`U` and {lean}`V` covering the terminal
object on which {lean}`F` satisfies the hypotheses of Leray's theorem, the map
$`H^n(V, F) \longrightarrow H^n(U, F)` induced by a morphism of families $`U \longrightarrow V`
commutes with the comparisons with $`H^n(F)`. -/
@[reassoc]
theorem homologyMap_cechComplexMap_comp_homologyCechComplexIsoH_hom {κ : Type v} (V : κ → C)
    (hV : J.CoversTop V) (F : Sheaf J AddCommGrpCat.{v})
    (hFU : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (hFV : ∀ (m : ℕ) (a : Fin (m + 1) → κ) (k : ℕ),
      Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ V (a j))))
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (n : ℕ) :
    HomologicalComplex.homologyMap (cechComplexMap F.obj φ) n ≫
        (homologyCechComplexIsoH U hT hU F hFU n).hom =
      (homologyCechComplexIsoH V hT hV F hFV n).hom :=
  cechIsoAux_refinement U hT hU V hV n hFU hFV φ

end TauCeti.CategoryTheory
