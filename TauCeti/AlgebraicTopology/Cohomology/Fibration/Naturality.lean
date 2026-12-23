/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the cohomological Serre spectral sequence in maps of fibrations and coefficients

Let $`p : E \longrightarrow B` and $`p' : E' \longrightarrow B'` be maps to spaces carrying relative
CW complexes $`C \subseteq B` and $`C' \subseteq B'`, and let $`f : E \longrightarrow E'` lie over a
map $`g : B \longrightarrow B'`, that is $`f \gg p' = p \gg g`. If $`g` is cellular, carrying each
skeleton of $`C` into the skeleton of $`C'` of the same dimension, then $`f` carries the preimages
of the skeleta of $`C` into those of $`C'`, so pulling back cochains along $`f` induces a morphism
from the cohomological Serre spectral sequence of $`p'` to that of $`p`
({forward}`TauCeti.TopCat.serreCohomologySpectralSequenceMap`). It is by definition the morphism of
cohomology spectral sequences of filtered spaces
{name}`TauCeti.filteredSpaceCohomologySpectralSequenceMap`, so it is functorial
({name}`TauCeti.filteredSpaceCohomologySpectralSequenceMap_id`,
{name}`TauCeti.filteredSpaceCohomologySpectralSequenceMap_comp`).

A map $`f` over the identity of $`B`, that is $`f \gg p' = p`, induces the morphism
{forward}`TauCeti.TopCat.serreCohomologySpectralSequenceMapOver`. Between Serre fibrations, its
first page is described cell by cell. Through the identifications
$`E_1^{n,q} \cong \prod_j H^q(p^{-1}(\chi_j(0)); M)` of
{name}`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi`, the morphism acts on the
factor of the $`n`-cell $`j` by the map induced on $`H^q` by the restriction
$`p^{-1}(\chi_j(0)) \longrightarrow p'^{-1}(\chi_j(0))` of $`f` to the fibres over the centre of the
cell ({forward}`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality`).

*Comparison theorem.* If $`f` induces isomorphisms on the cohomology of the fibres over the
points of $`C`, then the morphism of cohomological Serre spectral sequences is an isomorphism on
every object of every page from the first on
({forward}`TauCeti.TopCat.isIso_serreCohomologySpectralSequenceMapOver_hom_f`).

*Coefficients.* A morphism $`g : M \longrightarrow M'` of coefficient modules, acting on cochains by
postcomposition, induces a morphism from the cohomological Serre spectral sequence with values in
$`M` to the one with values in $`M'`
({forward}`TauCeti.TopCat.serreCohomologySpectralSequenceCoefficientMap`). Between Serre fibrations
its first page is again described cell by cell: on the factor of the $`n`-cell $`j` it is the change
of values $`H^q(p^{-1}(\chi_j(0)); M) \longrightarrow H^q(p^{-1}(\chi_j(0)); M')` of the fibre over
the centre of the cell
({forward}`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality`).
So if $`g` induces isomorphisms on the cohomology of the fibres over the points of $`C`, the
morphism is an isomorphism on every page from the first on
({forward}`TauCeti.TopCat.isIso_serreCohomologySpectralSequenceCoefficientMap_hom_f`). This is the
comparison theorem stated through the fibre cohomology $`H^q(F; M) \longrightarrow H^q(F; M')`,
rather than through the relative cohomology of the stages of the filtration
({name}`TauCeti.isIso_filteredSpaceCohomologySpectralSequenceCoefficientMap_hom_f`).

## Main definitions

* {forward}`TauCeti.TopCat.serreCohomologySpectralSequenceMap`: the morphism of cohomological Serre
  spectral sequences induced by a map of fibrations over a cellular map of the bases.
* {forward}`TauCeti.TopCat.serreCohomologySpectralSequenceMapOver`: its special case for a map of
  fibrations over the identity of $`B`.
* {forward}`TauCeti.TopCat.serreCohomologySpectralSequenceCoefficientMap`: the morphism of
  cohomological Serre spectral sequences induced by a change of coefficients.
* {forward}`TauCeti.TopCat.serreCohomologySpectralSequenceSubcomplexMap`: its special case for the
  inclusion of a subcomplex of the base, which maps the spectral sequence over the complex to the
  one over the subcomplex.

## Main results

* {forward}`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality`: on the
  first page, the morphism induced by a map over $`B` is the product of the maps of the fibres over
  the centres of the cells.
* {forward}`TauCeti.TopCat.isIso_singularCohomologyMap_preimagePairMap`: a map of Serre fibrations
  over $`B` which is a cohomology isomorphism on the fibres over the centres of the $`n`-cells is
  one on the pairs $`(p^{-1}(X^n), p^{-1}(X^{n-1}))`.
* {forward}`TauCeti.TopCat.isIso_serreCohomologySpectralSequenceMapOver_hom_f`: a map of Serre
  fibrations over $`B` that is a cohomology isomorphism on the fibres induces an isomorphism of
  cohomological Serre spectral sequences from the first page on.
* {forward}`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality`:
  on the first page, the morphism induced by a change of coefficients is the product of the changes
  of values of the fibres over the centres of the cells.
* {forward}`TauCeti.TopCat.isIso_serreCohomologySpectralSequenceCoefficientMap_hom_f`: a change of
  coefficients that is a cohomology isomorphism on the fibres induces an isomorphism of
  cohomological Serre spectral sequences from the first page on.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001,
  Section 5.1 and Theorem 3.4 (the comparison theorem for cohomological spectral sequences).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

section Map

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] {C D : Set B}
  [RelCWComplex C D] {C' D' : Set B'} [RelCWComplex C' D'] {p : E ⟶ B} {p' : E' ⟶ B'}
  {f : E ⟶ E'} {g : B ⟶ B'}

variable (C C') in
/-- *The morphism of cohomological Serre spectral sequences induced by a map of fibrations.* A map
$`f : E \longrightarrow E'` over a map $`g : B \longrightarrow B'` that carries each skeleton of
{lean}`C` into the skeleton of {lean}`C'` of the same dimension induces, by pulling back cochains, a
morphism from the cohomological Serre spectral sequence of {lean}`p'` over {lean}`C'` to that of
{lean}`p` over {lean}`C`: the morphism of cohomology spectral sequences of the filtrations of
{lean}`E` and {lean}`E'` by the preimages of the skeleta
({name}`TauCeti.filteredSpaceCohomologySpectralSequenceMap`). No fibration hypothesis is needed to
define it. -/
abbrev serreCohomologySpectralSequenceMap (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) :
    serreCohomologySpectralSequence C' p' R k M ⟶ serreCohomologySpectralSequence C p R k M :=
  filteredSpaceCohomologySpectralSequenceMap (ModuleCat.of R R) k M f
    (mapsTo_preimageSkeleton_of_mapsTo_skeletonLT
      (by rw [← TopCat.coe_comp, hfg, TopCat.coe_comp]) hg)
    (monotone_preimageSkeleton p) (monotone_preimageSkeleton p')

end Map

section Subcomplex

variable {E B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- *The cohomological Serre spectral sequence over a complex maps to the one over a subcomplex.*
For a subcomplex {lean}`S` of a relative CW complex $`C \subseteq B`, the preimages under {lean}`p`
of the skeleta of {lean}`S` lie in those of {lean}`C`, so restricting cochains induces a morphism
from the cohomological Serre spectral sequence of {lean}`p` over {lean}`C` to that of {lean}`p` over
{lean}`S`. -/
abbrev serreCohomologySpectralSequenceSubcomplexMap (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (p : E ⟶ B) (S : Subcomplex C) :
    serreCohomologySpectralSequence C p R k M ⟶
      serreCohomologySpectralSequence (S : Set B) p R k M :=
  serreCohomologySpectralSequenceMap (S : Set B) C R k M (f := 𝟙 E) (g := 𝟙 B) (by simp)
    fun n _ hx ↦ skeletonLT_subcomplex_subset S n hx

end Subcomplex

section MapOver

variable {E B E' : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  {p' : E' ⟶ B} {f : E ⟶ E'}

variable (C) in
/-- *The morphism of cohomological Serre spectral sequences induced by a map over {lean}`B`.* A map
$`f : E \longrightarrow E'` with $`f \gg p' = p` induces a morphism from the cohomological Serre
spectral sequence of {lean}`p'` over {lean}`C` to that of {lean}`p`: the morphism
{name}`TauCeti.TopCat.serreCohomologySpectralSequenceMap` over the identity of {lean}`B`. -/
abbrev serreCohomologySpectralSequenceMapOver (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hf : f ≫ p' = p) :
    serreCohomologySpectralSequence C p' R k M ⟶ serreCohomologySpectralSequence C p R k M :=
  serreCohomologySpectralSequenceMap C C R k M (g := 𝟙 B) (hf.trans (Category.comp_id p).symm)
    fun _ ↦ by rw [TopCat.coe_id]; exact mapsTo_id _

variable (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  (M : ModuleCat.{u} R)

/-- On the stage $`a \le b` of the skeletal filtrations, for $`a = n - 1` and $`b = n`, the map of
pairs induced by a map {lean}`f` over {lean}`B` is the map
$`(p^{-1}(X^n), p^{-1}(X^{n-1})) \longrightarrow (p'^{-1}(X^n), p'^{-1}(X^{n-1}))` of preimages of
consecutive skeleta, through the identifications of the two pairs. -/
private lemma singularCohomologyMap_filteredSpaceStepMap_comp_eqToHom (hf : f ≫ p' = p) (n : ℕ)
    (a b : ℤ) (ha : a = n - 1) (hb : b = n) (m : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
        (filteredSpaceStepMap (monotone_preimageSkeleton (C := C) p)
          (monotone_preimageSkeleton (C := C) p') f
          (mapsTo_preimageSkeleton f fun x ↦ ConcreteCategory.congr_hom hf x)
          (by lia : a ≤ b)) m ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
          (TopPair.ofInclusion_congr _ (preimage_mono (skeletonLT_subset_skeletonLT_succ C n))
            (preimageSkeleton_eq_preimage_skeletonLT p n a ha)
            (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) b (by lia)))) =
      eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
          (TopPair.ofInclusion_congr _ (preimage_mono (skeletonLT_subset_skeletonLT_succ C n))
            (preimageSkeleton_eq_preimage_skeletonLT p' n a ha)
            (preimageSkeleton_eq_preimage_skeletonLT p' (n + 1) b (by lia)))) ≫
        TopPair.singularCohomologyMap
          (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C n)) m :=
  TopPair.singularCohomologyMap_comp_eqToHom_of_eq
    (preimageSkeleton_eq_preimage_skeletonLT p n a ha)
    (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) b (by lia))
    (preimageSkeleton_eq_preimage_skeletonLT p' n a ha)
    (preimageSkeleton_eq_preimage_skeletonLT p' (n + 1) b (by lia))
    _ _
    (fun x ↦ (filteredSpaceStepMap_fst_apply _ _ f _ _ x).trans <| Eq.symm <|
      (congrArg Subtype.val (ConcreteCategory.congr_hom
        (TopCat.Hom.preimagePairMap_fst f hf (skeletonLT_subset_skeletonLT_succ C n))
          ⟨x.val, _⟩)).trans (TopCat.Hom.coe_preimageMap_apply f hf _ ⟨x.val, _⟩)) m

end MapOver

section OverBase

variable {E B E' : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  {p' : E' ⟶ B} {f : E ⟶ E'} (hp : serreFibrations p) (hp' : serreFibrations p')
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

include hp hp' in
/-- *The first page of the morphism of cohomological Serre spectral sequences induced by a map over
{lean}`B`.* For a map {lean}`f` over {lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`,
the identifications $`E_1^{n,q} \cong \prod_j H^q(p^{-1}(\chi_j(0)); M)` of
{name}`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi` intertwine the morphism of
cohomological Serre spectral sequences with the product, over the {lean}`n`-cells $`j`, of the maps
induced on $`H^q` by the restrictions $`p^{-1}(\chi_j(0)) \longrightarrow p'^{-1}(\chi_j(0))` of
{lean}`f` to the fibres over the centres of the cells. -/
@[reassoc]
theorem serreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality (hf : f ≫ p' = p)
    (n q : ℕ) (s t : ℤ) (hs : s = n) (hst : s + t = (q + n : ℕ)) :
    ((serreCohomologySpectralSequenceMapOver C R k M hf).hom 1 le_rfl).f (s, t) ≫
        (serreCohomologySpectralSequenceFirstPageXIsoPi C hp R k M n q s t hs hst).hom =
      (serreCohomologySpectralSequenceFirstPageXIsoPi C hp' R k M n q s t hs hst).hom ≫
        Limits.Pi.map fun j ↦ TopCat.singularCohomologyMap (f.preimageMap hf {map n j 0}) q := by
  -- The naturality of the first page of the filtered spaces (`e₁`), of the identification of the
  -- step `s - 1 ≤ s` with the pair of preimages of consecutive skeleta (`e₂`), and of the product
  -- over the cells (`e₃`).
  have e₁ := filteredSpaceCohomologySpectralSequenceFirstPageXIso_hom_naturality
    (ModuleCat.of R R) k M f (mapsTo_preimageSkeleton f fun x ↦ ConcreteCategory.congr_hom hf x)
    (monotone_preimageSkeleton (C := C) p) (monotone_preimageSkeleton (C := C) p') s t (s - 1)
    (s - 1 + 1) rfl (sub_add_cancel s 1) (q + n) hst
  have e₂ := singularCohomologyMap_filteredSpaceStepMap_comp_eqToHom (C := C) R k M hf n (s - 1)
    (s - 1 + 1) (by lia) (by lia) (q + n)
  have e₃ := preimageSkeletonPairSingularCohomologyIsoPi_hom_naturality (C := C) hp R k M hp' hf n q
    (fun j ↦ f.preimageMap hf {map n j 0}) (fun j x ↦ f.coe_preimageMap_apply hf _ x)
  rw [serreCohomologySpectralSequenceFirstPageXIsoPi_hom,
    serreCohomologySpectralSequenceFirstPageXIsoPi_hom, reassoc_of% e₁, reassoc_of% e₂, e₃]
  simp only [Category.assoc]

include hp hp' in
variable (C) in
/-- *A map of Serre fibrations inducing isomorphisms on the cohomology of the fibres over the
centres of the cells induces isomorphisms on consecutive stages of the skeletal filtrations.* Let
{lean}`f` be a map over {lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`, and let
$`C \subseteq B` be a relative CW complex with skeleta $`X^n`. If the restrictions of {lean}`f` to
the fibres over the centres of the {lean}`n`-cells induce isomorphisms on $`H^q(-; M)`, then
{lean}`f` induces an isomorphism
$`H^{q+n}(p'^{-1}(X^n), p'^{-1}(X^{n-1}); M) \cong H^{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1}); M)`. -/
theorem isIso_singularCohomologyMap_preimagePairMap (hf : f ≫ p' = p) (n q : ℕ)
    (hfib : ∀ j : cell C n, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k)
      (M := M) (f.preimageMap hf {map n j 0}) q)) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C n)) (q + n)) := by
  have e := preimageSkeletonPairSingularCohomologyIsoPi_hom_naturality (C := C) hp R k M hp' hf n q
    (fun j ↦ f.preimageMap hf {map n j 0}) (fun j x ↦ f.coe_preimageMap_apply hf _ x)
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  infer_instance

include hp hp' in
/-- *The comparison theorem for maps of Serre fibrations, in cohomology.* Let {lean}`f` be a map
over {lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`, and let $`C \subseteq B` be a
relative CW complex. If for every point $`b` of {lean}`C` the restriction
$`p^{-1}(b) \longrightarrow p'^{-1}(b)` of {lean}`f` induces isomorphisms on the singular cohomology
$`H^q(-; M)` of the fibres in every degree $`q`, then the morphism of cohomological Serre spectral
sequences induced by {lean}`f` is an isomorphism on every object of every page $`r \ge 1`. -/
theorem isIso_serreCohomologySpectralSequenceMapOver_hom_f (hf : f ≫ p' = p)
    (hfib : ∀ b ∈ C, ∀ q : ℕ, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k)
      (M := M) (f.preimageMap hf {b}) q))
    (r : ℤ) (hr : 1 ≤ r) (st : ℤ × ℤ) :
    IsIso (((serreCohomologySpectralSequenceMapOver C R k M hf).hom r hr).f st) := by
  refine isIso_filteredSpaceCohomologySpectralSequenceMap_hom_f _ _ _ _ _ _ _ (fun s m ↦ ?_) r hr
    st
  rcases lt_or_ge s 0 with hs | hs
  · -- Below the base both stages are the preimage of `D`, so both pairs have no cohomology.
    exact (isZero_singularCohomology_preimageSkeleton_of_neg R k M C s hs m).isIso
      (isZero_singularCohomology_preimageSkeleton_of_neg R k M C s hs m) _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n := ⟨s.toNat, by lia⟩
  rcases lt_or_ge m n with hm | hm
  · -- Below the cell dimension both pairs have no cohomology.
    exact (isZero_singularCohomology_preimageSkeleton hp' R k M C n m (by lia)).isIso
      (isZero_singularCohomology_preimageSkeleton hp R k M C n m (by lia)) _
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = q + n := ⟨m - n, by lia⟩
  -- On the preimages of consecutive skeleta the map is an isomorphism, since the fibre over the
  -- centre of each cell is a fibre over a point of `C`.
  have hpair := isIso_singularCohomologyMap_preimagePairMap C hp hp' R k M hf n q fun j ↦
    hfib _ (closedCell_subset_complex n j ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩) q
  have e := singularCohomologyMap_filteredSpaceStepMap_comp_eqToHom (C := C) R k M hf n (n - 1) n
    rfl rfl (q + n)
  have he : IsIso (_ ≫ _) := (congrArg IsIso e).mpr inferInstance
  exact (isIso_comp_right_iff _ _).1 he

end OverBase

/-! ### Naturality in the coefficients -/

section Coefficients

variable {E B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  {M M' : ModuleCat.{u} R} (g : M ⟶ M')

variable (C p) in
/-- *The morphism of cohomological Serre spectral sequences induced by a change of coefficients.*
Postcomposition of cochains with $`g : M \longrightarrow M'` induces a morphism from the
cohomological Serre spectral sequence of {lean}`p` over {lean}`C` with values in {lean}`M` to the
one with values in {lean}`M'`: the morphism
{name}`TauCeti.filteredSpaceCohomologySpectralSequenceCoefficientMap` of the filtration of {lean}`E`
by the preimages of the skeleta. -/
abbrev serreCohomologySpectralSequenceCoefficientMap :
    serreCohomologySpectralSequence C p R k M ⟶ serreCohomologySpectralSequence C p R k M' :=
  filteredSpaceCohomologySpectralSequenceCoefficientMap (ModuleCat.of R R) k g
    (monotone_preimageSkeleton p)

/-- *The first page of the morphism of cohomological Serre spectral sequences induced by a change of
coefficients.* For a Serre fibration {lean}`p`, the identifications
$`E_1^{n,q} \cong \prod_j H^q(p^{-1}(\chi_j(0)); M)` of
{name}`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi` intertwine the morphism
induced by $`g : M \longrightarrow M'` with the product, over the {lean}`n`-cells $`j`, of the
changes of values $`H^q(p^{-1}(\chi_j(0)); M) \longrightarrow H^q(p^{-1}(\chi_j(0)); M')` of the
fibres over the centres of the cells. -/
@[reassoc]
theorem serreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality
    (hp : serreFibrations p) (n q : ℕ) (s t : ℤ) (hs : s = n) (hst : s + t = (q + n : ℕ)) :
    ((serreCohomologySpectralSequenceCoefficientMap C p R k g).hom 1 le_rfl).f (s, t) ≫
        (serreCohomologySpectralSequenceFirstPageXIsoPi C hp R k M' n q s t hs hst).hom =
      (serreCohomologySpectralSequenceFirstPageXIsoPi C hp R k M n q s t hs hst).hom ≫
        Limits.Pi.map fun j ↦
          (_root_.TopCat.of (p ⁻¹' {map n j 0} : Set E)).singularCohomologyValueMap k g q := by
  -- The naturality in the values of the first page of the filtered spaces (`e₁`), of the
  -- identification of the step `s - 1 ≤ s` with the pair of preimages of consecutive skeleta
  -- (`e₂`), and of the product over the cells (`e₃`).
  have e₁ := filteredSpaceCohomologySpectralSequenceFirstPageXIso_hom_coefficient_naturality
    (ModuleCat.of R R) k g (monotone_preimageSkeleton (C := C) p) s t (s - 1) (s - 1 + 1) rfl
    (sub_add_cancel s 1) (q + n) hst
  have e₂ := eqToHom_naturality (fun P : TopPair.{u} ↦ HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of R R)).linearYonedaObjMap k g) (q + n))
    (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C) (p := p) n (s - 1) (by lia))
  have e₃ := preimageSkeletonPairSingularCohomologyIsoPi_hom_coefficient_naturality (C := C) hp R k
    M g n q
  rw [serreCohomologySpectralSequenceFirstPageXIsoPi_hom,
    serreCohomologySpectralSequenceFirstPageXIsoPi_hom, reassoc_of% e₁, reassoc_of% e₂, e₃]
  simp only [Category.assoc]

variable (C) in
/-- *A change of coefficients inducing isomorphisms on the cohomology of the fibres over the centres
of the cells induces isomorphisms on consecutive stages of the skeletal filtrations.* Let {lean}`p`
be a Serre fibration and let $`C \subseteq B` be a relative CW complex with skeleta $`X^n`. If
$`g : M \longrightarrow M'` induces isomorphisms
$`H^q(p^{-1}(\chi_j(0)); M) \cong H^q(p^{-1}(\chi_j(0)); M')` on the cohomology of the fibres over
the centres of the {lean}`n`-cells, then it induces an isomorphism
$`H^{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1}); M) \cong H^{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1}); M')`. -/
theorem isIso_homologyMap_linearYonedaObjMap_preimageSkeletonPair (hp : serreFibrations p)
    (n q : ℕ)
    (hfib : ∀ j : cell C n,
      IsIso ((_root_.TopCat.of (p ⁻¹' {map n j 0} : Set E)).singularCohomologyValueMap
        (R := ModuleCat.of R R) k g q)) :
    IsIso (HomologicalComplex.homologyMap (((preimageSkeletonPair p C n).singularChainComplex
      (ModuleCat.of R R)).linearYonedaObjMap k g) (q + n)) := by
  have e := preimageSkeletonPairSingularCohomologyIsoPi_hom_coefficient_naturality (C := C) hp R k
    M g n q
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  infer_instance

variable (C) in
/-- *The comparison theorem for changes of coefficients of the cohomological Serre spectral
sequence.* Let {lean}`p` be a Serre fibration over a space containing a relative CW complex
{lean}`C`. If $`g : M \longrightarrow M'` induces isomorphisms
$`H^q(p^{-1}(b); M) \cong H^q(p^{-1}(b); M')` on the cohomology of the fibre over every point $`b`
of {lean}`C`, in every degree $`q`, then the morphism of cohomological Serre spectral sequences
induced by {lean}`g` is an isomorphism on every object of every page $`r \ge 1`. -/
theorem isIso_serreCohomologySpectralSequenceCoefficientMap_hom_f (hp : serreFibrations p)
    (hfib : ∀ b ∈ C, ∀ q : ℕ,
      IsIso ((_root_.TopCat.of (p ⁻¹' {b} : Set E)).singularCohomologyValueMap
        (R := ModuleCat.of R R) k g q))
    (r : ℤ) (hr : 1 ≤ r) (st : ℤ × ℤ) :
    IsIso (((serreCohomologySpectralSequenceCoefficientMap C p R k g).hom r hr).f st) := by
  refine isIso_filteredSpaceCohomologySpectralSequenceCoefficientMap_hom_f _ _ _ _
    (fun s m ↦ ?_) r hr st
  rcases lt_or_ge s 0 with hs | hs
  · -- Below the base both stages are the preimage of `D`, so the pair has no cohomology.
    exact (isZero_singularCohomology_preimageSkeleton_of_neg R k M C s hs m).isIso
      (isZero_singularCohomology_preimageSkeleton_of_neg R k M' C s hs m) _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n := ⟨s.toNat, by lia⟩
  rcases lt_or_ge m n with hm | hm
  · -- Below the cell dimension the pair has no cohomology.
    exact (isZero_singularCohomology_preimageSkeleton hp R k M C n m (by lia)).isIso
      (isZero_singularCohomology_preimageSkeleton hp R k M' C n m (by lia)) _
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = q + n := ⟨m - n, by lia⟩
  -- The step `n - 1 ≤ n` is the pair of preimages of consecutive skeleta, on which the change of
  -- values is the product of those of the fibres over the centres of the cells.
  have e := eqToHom_naturality (fun P : TopPair.{u} ↦ HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of R R)).linearYonedaObjMap k g) (q + n))
    (TopPair.ofInclusion_congr (monotone_preimageSkeleton (C := C) p (by lia : (n : ℤ) - 1 ≤ n))
      (preimage_mono (skeletonLT_subset_skeletonLT_succ C n))
      (preimageSkeleton_eq_preimage_skeletonLT p n (n - 1) rfl)
      (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) n (by lia)))
  have := isIso_homologyMap_linearYonedaObjMap_preimageSkeletonPair C R k g hp n q fun j ↦
    hfib _ (closedCell_subset_complex n j ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩) q
  exact IsIso.of_isIso_fac_right e

end Coefficients

end TopCat

end TauCeti
