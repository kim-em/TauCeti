/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Excisive
public import TauCeti.AlgebraicTopology.Singular.Twisted.Small.Excisive
public import TauCeti.Topology.CWComplex.Classical.RadialNeighborhood
public import TauCeti.Topology.Homotopy.DeformationRetract
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Excisive couples of preimages under a Serre fibration

Let $`p : E \to B` be a Serre fibration and let $`A_1 \subseteq U_1` and $`A_2 \subseteq U_2` be
subsets of $`B`, with $`U_1` and $`U_2` open and covering $`B`, such that the inclusions
$`A_1 \subseteq U_1`, $`A_2 \subseteq U_2` and $`A_1 \cap A_2 \subseteq U_1 \cap U_2` are weak
homotopy equivalences. This is the situation of two subcomplexes of a CW complex covering it, with
neighbourhoods deformation retracting onto them and onto their intersection. Then the preimages
$`p^{-1}(A_1)` and $`p^{-1}(A_2)` form an excisive couple in $`E`: the chains
$`C(p^{-1}(A_1)) + C(p^{-1}(A_2))` of the singular simplices lying in one of the two preimages
include into the singular chains of $`E` by a quasi-isomorphism, with coefficients in any module
({forward}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage`), and by a
chain homotopy equivalence with coefficients in a projective module
({forward}`TauCeti.TopCat.homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage`).

The preimages are in general not open, so the small-chain theorem does not apply to them directly.
Restricting $`p` over the subsets of the base keeps the fibres, so the inclusions
$`p^{-1}(A_1) \subseteq p^{-1}(U_1)`, $`p^{-1}(A_2) \subseteq p^{-1}(U_2)` and
$`p^{-1}(A_1 \cap A_2) \subseteq p^{-1}(U_1 \cap U_2)` are weak homotopy equivalences
({name}`TauCeti.TopCat.isWeakHomotopyEquivalence_inclusion_preimage`), hence quasi-isomorphisms on
singular chains, and the open preimages $`p^{-1}(U_1)` and $`p^{-1}(U_2)` cover $`E`. This is the
hypothesis of {name}`TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_of_nhds`.

For subcomplexes $`A_1` and $`A_2` of a relative CW complex $`C \subseteq B`, the neighbourhoods are
their open radial neighbourhoods in $`C`
({name}`Topology.RelCWComplex.Subcomplex.radialNeighborhood`). These deformation retract onto $`A_1`
and $`A_2`, and the intersection of the two neighbourhoods is the radial neighbourhood of
$`A_1 \sqcap A_2`, which deformation retracts onto $`A_1 \cap A_2`. When $`A_1` and $`A_2` cover
$`C`, their radial neighbourhoods cover $`C`. Applied to the restriction of $`p` over $`C`, this
makes $`p^{-1}(A_1)` and $`p^{-1}(A_2)` an excisive couple in $`p^{-1}(C)`
({forward}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_subcomplex`).
For arbitrary subcomplexes, applied to the CW complex $`A_1 \sqcup A_2`, it gives the
quasi-isomorphism $`C(p^{-1}(A_1)) + C(p^{-1}(A_2)) \to C(p^{-1}(A_1 \cup A_2))`
({forward}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup`). No
condition is placed on the cells of $`C`: there may be infinitely many, in every dimension.

The same holds with local coefficients. For a local coefficient system $`L` on $`E`, the inclusions
of preimages are weak homotopy equivalences, hence quasi-isomorphisms on twisted chains with $`L`
restricted to each preimage
({name}`ContinuousMap.IsWeakHomotopyEquivalence.quasiIso_subsetTwistedChainComplexMap`), which is
the hypothesis of the local-coefficient criterion
{name}`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι_of_nhds`. So the twisted
chains supported in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the twisted chains of $`E` by a
quasi-isomorphism ({forward}`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage`), and
likewise for preimages of subcomplexes. When the fibres of $`L` are projective, so are the supported
twisted chains in each degree
({name}`TauCeti.LocalCoefficientSystem.projective_smallTwistedChainComplex_X`). Each of the three
twisted quasi-isomorphisms is then a chain homotopy equivalence: for subsets with weakly equivalent
open neighbourhoods as above
({forward}`TauCeti.TopCat.homotopyEquivalences_smallTwistedChainComplexι_preimage`), for two
subcomplexes covering a CW complex
({forward}`TauCeti.TopCat.homotopyEquivalences_smallTwistedChainComplexι_preimage_subcomplex`), and
for two subcomplexes over their union
({forward}`TauCeti.TopCat.homotopyEquivalences_smallTwistedChainComplexι_preimage_sup`).

Products of cochains are defined on small chains: a cochain vanishing on $`p^{-1}(A_1)` cupped with
a cochain vanishing on $`p^{-1}(A_2)` vanishes on $`C(p^{-1}(A_1)) + C(p^{-1}(A_2))`. The results
here are only the chain-level comparisons; no products are constructed in this file. The relative
cup product
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Cup.Relative")}`TauCeti.TopCat.singularRelativeCup`
applies to these couples with projective target chain coefficients, giving
$`H^i(E, p^{-1}(A_1)) \times H^j(E, p^{-1}(A_2)) \longrightarrow H^n(E, p^{-1}(A_1) \cup p^{-1}(A_2))`;
the excisiveness on cochains it needs, and its consequences, are in
{module -checked}`TauCeti.AlgebraicTopology.Cohomology.Fibration.Excision`. Relative products of
this kind are what the products of a Serre spectral sequence are built from.

## Main results

* {forward}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage`: preimages
  of subsets with weakly equivalent open neighbourhoods form an excisive couple.
* {forward}`TauCeti.TopCat.homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage`:
  with projective coefficients the small-chain inclusion is a chain homotopy equivalence.
* {forward}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_subcomplex`:
  the preimages of two subcomplexes covering a CW complex form an excisive couple in the part of the
  total space over it.
  {forward}`TauCeti.TopCat.homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage_subcomplex`
  is the chain homotopy equivalence with projective coefficients.
* {forward}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup`: the
  preimages of any two subcomplexes form an excisive couple in the part of the total space over
  their union, with its chain homotopy equivalence form
  {forward}`TauCeti.TopCat.homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup`
  as well.
* {forward}`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage`,
  {forward}`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_subcomplex`,
  {forward}`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_sup`: the same three excisive
  couples for twisted chains with coefficients in any local coefficient system.
* {forward}`TauCeti.TopCat.homotopyEquivalences_smallTwistedChainComplexι_preimage`,
  {forward}`TauCeti.TopCat.homotopyEquivalences_smallTwistedChainComplexι_preimage_subcomplex`,
  {forward}`TauCeti.TopCat.homotopyEquivalences_smallTwistedChainComplexι_preimage_sup`: with
  projective fibres the three twisted small-chain inclusions are chain homotopy equivalences.

## References

* E. H. Spanier, _Algebraic Topology_, McGraw-Hill, 1966, Chapter 4, Section 6, excisive couples.
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001,
  Chapter 5, the multiplicative structure of the Serre spectral sequence.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 2.2, and the
  Appendix, Proposition A.5, for neighbourhoods of subcomplexes.
-/

public section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe v u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- *Preimages under a Serre fibration of subsets with weakly equivalent neighbourhoods form an
excisive couple.* Let $`p : E \longrightarrow B` be a Serre fibration, and let $`A_1 \subseteq U_1`
and $`A_2 \subseteq U_2` be subsets of {lean}`B` with {lean}`U₁` and {lean}`U₂` open and covering
{lean}`B`, such that the inclusions $`A_1 \subseteq U_1`, $`A_2 \subseteq U_2` and
$`A_1 \cap A_2 \subseteq U_1 \cap U_2` are weak homotopy equivalences. Then the chains of the
singular simplices of {lean}`E` lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the
singular chains of {lean}`E` by a quasi-isomorphism, with coefficients in any module {lean}`R`. -/
theorem quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage (hp : serreFibrations p)
    {A₁ A₂ U₁ U₂ : Set B} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU : U₁ ∪ U₂ = Set.univ)
    (h₁ : A₁ ⊆ U₁) (h₂ : A₂ ⊆ U₂)
    (hw₁ : (ContinuousMap.inclusion h₁).IsWeakHomotopyEquivalence)
    (hw₂ : (ContinuousMap.inclusion h₂).IsWeakHomotopyEquivalence)
    (hw : (ContinuousMap.inclusion (Set.inter_subset_inter h₁ h₂)).IsWeakHomotopyEquivalence)
    {k : Type v} [Ring k] (R : ModuleCat.{u} k) :
    QuasiIso (SSet.chainComplexMap (E.smallSingularSubcomplex ![p ⁻¹' A₁, p ⁻¹' A₂]).ι R) :=
  quasiIso_chainComplexMap_smallSingularSubcomplex_ι_of_nhds R (hU₁.preimage p.hom.continuous)
    (hU₂.preimage p.hom.continuous) (by rw [← Set.preimage_union, hU, Set.preimage_univ])
    (Set.preimage_mono h₁) (Set.preimage_mono h₂)
    ((isWeakHomotopyEquivalence_inclusion_preimage hp h₁ hw₁).quasiIso_chainComplexMap R)
    ((isWeakHomotopyEquivalence_inclusion_preimage hp h₂ hw₂).quasiIso_chainComplexMap R)
    ((isWeakHomotopyEquivalence_inclusion_preimage hp _ hw).quasiIso_chainComplexMap R)

/-- *The excisive couple of preimages with projective coefficients.* Under the hypotheses of
{name}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage`, with
coefficients in a projective module {lean}`R`, for instance the ring itself, the chains of the
singular simplices of {lean}`E` lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the
singular chains of {lean}`E` by a chain homotopy equivalence. -/
theorem homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage
    (hp : serreFibrations p) {A₁ A₂ U₁ U₂ : Set B} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU : U₁ ∪ U₂ = Set.univ) (h₁ : A₁ ⊆ U₁) (h₂ : A₂ ⊆ U₂)
    (hw₁ : (ContinuousMap.inclusion h₁).IsWeakHomotopyEquivalence)
    (hw₂ : (ContinuousMap.inclusion h₂).IsWeakHomotopyEquivalence)
    (hw : (ContinuousMap.inclusion (Set.inter_subset_inter h₁ h₂)).IsWeakHomotopyEquivalence)
    {k : Type v} [Ring k] (R : ModuleCat.{u} k) [Projective R] :
    HomologicalComplex.homotopyEquivalences _ _
      (SSet.chainComplexMap (E.smallSingularSubcomplex ![p ⁻¹' A₁, p ⁻¹' A₂]).ι R) :=
  have := quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage hp hU₁ hU₂ hU h₁ h₂ hw₁ hw₂
    hw R
  (ChainComplex.quasiIso_iff_of_projective _).1 this

/-- *Preimages under a Serre fibration of subsets with weakly equivalent neighbourhoods form an
excisive couple for local coefficients.* Let $`p : E \longrightarrow B` be a Serre fibration, and
let $`A_1 \subseteq U_1` and $`A_2 \subseteq U_2` be subsets of {lean}`B` with {lean}`U₁` and
{lean}`U₂` open and covering {lean}`B`, such that the inclusions $`A_1 \subseteq U_1`,
$`A_2 \subseteq U_2` and $`A_1 \cap A_2 \subseteq U_1 \cap U_2` are weak homotopy equivalences. Then
for every local coefficient system {lean}`L` on {lean}`E`, the twisted chains supported on the
singular simplices of {lean}`E` lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the
twisted singular chains of {lean}`E` by a quasi-isomorphism. -/
theorem quasiIso_smallTwistedChainComplexι_preimage (hp : serreFibrations p)
    {A₁ A₂ U₁ U₂ : Set B} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU : U₁ ∪ U₂ = Set.univ)
    (h₁ : A₁ ⊆ U₁) (h₂ : A₂ ⊆ U₂)
    (hw₁ : (ContinuousMap.inclusion h₁).IsWeakHomotopyEquivalence)
    (hw₂ : (ContinuousMap.inclusion h₂).IsWeakHomotopyEquivalence)
    (hw : (ContinuousMap.inclusion (Set.inter_subset_inter h₁ h₂)).IsWeakHomotopyEquivalence)
    {k : Type v} [Ring k] (L : LocalCoefficientSystem.{v, u, u} k E) :
    QuasiIso (smallTwistedChainComplexι L (Bool.rec (p ⁻¹' A₁) (p ⁻¹' A₂))) := by
  have :=
    (isWeakHomotopyEquivalence_inclusion_preimage hp h₁ hw₁).quasiIso_subsetTwistedChainComplexMap L
  have :=
    (isWeakHomotopyEquivalence_inclusion_preimage hp h₂ hw₂).quasiIso_subsetTwistedChainComplexMap L
  -- The preimage of `A₁ ∩ A₂` is the intersection of the preimages, by definition.
  have : QuasiIso (subsetTwistedChainComplexMap L
      (Set.inter_subset_inter (Set.preimage_mono (f := p) h₁) (Set.preimage_mono h₂))) :=
    (isWeakHomotopyEquivalence_inclusion_preimage hp _ hw).quasiIso_subsetTwistedChainComplexMap L
  exact quasiIso_smallTwistedChainComplexι_of_nhds (Set.preimage_mono h₁) (Set.preimage_mono h₂)
    (hU₁.preimage p.hom.continuous) (hU₂.preimage p.hom.continuous)
    (by rw [← Set.preimage_union, hU, Set.preimage_univ])

/-- *The excisive couple of preimages with projective local coefficients.* Under the hypotheses of
{name}`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage`, if every fibre of the local
coefficient system {lean}`L` on {lean}`E` is projective, then the twisted chains supported on the
singular simplices of {lean}`E` lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the
twisted singular chains of {lean}`E` by a chain homotopy equivalence. -/
theorem homotopyEquivalences_smallTwistedChainComplexι_preimage (hp : serreFibrations p)
    {A₁ A₂ U₁ U₂ : Set B} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU : U₁ ∪ U₂ = Set.univ)
    (h₁ : A₁ ⊆ U₁) (h₂ : A₂ ⊆ U₂)
    (hw₁ : (ContinuousMap.inclusion h₁).IsWeakHomotopyEquivalence)
    (hw₂ : (ContinuousMap.inclusion h₂).IsWeakHomotopyEquivalence)
    (hw : (ContinuousMap.inclusion (Set.inter_subset_inter h₁ h₂)).IsWeakHomotopyEquivalence)
    {k : Type v} [Ring k] (L : LocalCoefficientSystem.{v, u, u} k E)
    [∀ x, Projective (L.obj x)] :
    HomologicalComplex.homotopyEquivalences _ _
      (smallTwistedChainComplexι L (Bool.rec (p ⁻¹' A₁) (p ⁻¹' A₂))) :=
  have := quasiIso_smallTwistedChainComplexι_preimage hp hU₁ hU₂ hU h₁ h₂ hw₁ hw₂ hw L
  (ChainComplex.quasiIso_iff_of_projective _).1 this

/-! ### Preimages of subcomplexes -/

section Subcomplex

open Topology Topology.RelCWComplex

variable [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- Read inside the complex {lean}`C`, the inclusion of a set {lean}`S` with the same points as a
subcomplex {lean}`A` in a set {lean}`T` with the same points as its radial neighbourhood is a weak
homotopy equivalence: {lean}`A` is a deformation retract of its radial neighbourhood. -/
private theorem isWeakHomotopyEquivalence_inclusion_preimage_val_radialNeighborhood
    (A : Subcomplex C) {S T : Set B} (hS : (A : Set B) = S) (hT : A.radialNeighborhood = T)
    (hST : S ⊆ T) :
    (ContinuousMap.inclusion (Set.preimage_mono hST :
      (Subtype.val ⁻¹' S : Set C) ⊆ Subtype.val ⁻¹' T)).IsWeakHomotopyEquivalence := by
  subst hS hT
  let e := ContinuousMap.HomotopyEquiv.ofDeformationRetraction
    (ContinuousMap.inclusion A.subset_radialNeighborhood) A.radialNeighborhoodRetraction
    (Subcomplex.radialNeighborhoodRetraction_inclusion A)
    (ContinuousMap.HomotopicRel.homotopic ⟨A.radialNeighborhoodDeformation.symm⟩)
  have he : e.toFun = ContinuousMap.inclusion A.subset_radialNeighborhood :=
    ContinuousMap.HomotopyEquiv.ofDeformationRetraction_toFun ..
  rw [ContinuousMap.isWeakHomotopyEquivalence_inclusion_preimage_val_iff
    (A.radialNeighborhood_subset_complex)]
  exact he ▸ e.isWeakHomotopyEquivalence

/-- *Preimages of two subcomplexes covering a CW complex form an excisive couple.* Let
$`p : E \longrightarrow B` be a Serre fibration, $`C \subseteq B` a relative CW complex, and
{lean}`A₁`, {lean}`A₂` subcomplexes covering it, $`A_1 \sqcup A_2 = \top`. In the part $`p^{-1}(C)`
of {lean}`E` over {lean}`C`, the chains of the singular simplices lying in $`p^{-1}(A_1)` or in
$`p^{-1}(A_2)` include into the singular chains of $`p^{-1}(C)` by a quasi-isomorphism, with
coefficients in any module {lean}`R`. -/
theorem quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_subcomplex
    (hp : serreFibrations p) {A₁ A₂ : Subcomplex C} (hA : A₁ ⊔ A₂ = ⊤) {k : Type v} [Ring k]
    (R : ModuleCat.{u} k) :
    QuasiIso (SSet.chainComplexMap ((_root_.TopCat.of (p ⁻¹' C)).smallSingularSubcomplex
      ![Subtype.val ⁻¹' (p ⁻¹' A₁), Subtype.val ⁻¹' (p ⁻¹' A₂)]).ι R) := by
  have h₁ := Set.preimage_mono (f := (Subtype.val : C → B)) A₁.subset_radialNeighborhood
  have h₂ := Set.preimage_mono (f := (Subtype.val : C → B)) A₂.subset_radialNeighborhood
  -- Apply the excision criterion to the restriction `p⁻¹(C) → C` of `p`, with the radial
  -- neighbourhoods read in `C`. The preimage of `Subtype.val ⁻¹' Aᵢ` under this restriction is
  -- `Subtype.val ⁻¹' (p ⁻¹' Aᵢ)` by definition of `ContinuousMap.restrictPreimage`.
  exact quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage
    (mem_serreFibrations_restrictPreimage hp C) A₁.isOpen_preimage_val_radialNeighborhood
    A₂.isOpen_preimage_val_radialNeighborhood
    (by rw [← Set.preimage_union, ← Subcomplex.radialNeighborhood_sup, hA,
      Subcomplex.radialNeighborhood_top, Subtype.coe_preimage_self]) h₁ h₂
    (isWeakHomotopyEquivalence_inclusion_preimage_val_radialNeighborhood A₁ rfl rfl
      A₁.subset_radialNeighborhood)
    (isWeakHomotopyEquivalence_inclusion_preimage_val_radialNeighborhood A₂ rfl rfl
      A₂.subset_radialNeighborhood)
    (isWeakHomotopyEquivalence_inclusion_preimage_val_radialNeighborhood (A₁ ⊓ A₂)
      (Subcomplex.coe_inf _ _) (Subcomplex.radialNeighborhood_inf _ _)
      (Set.inter_subset_inter A₁.subset_radialNeighborhood A₂.subset_radialNeighborhood)) R

/-- *The excisive couple of preimages of two subcomplexes covering a CW complex, with projective
coefficients.* Under the hypotheses of
{name}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_subcomplex`, with
coefficients in a projective module {lean}`R`, the chains of the singular simplices of $`p^{-1}(C)`
lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the singular chains of $`p^{-1}(C)` by a
chain homotopy equivalence. -/
theorem homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage_subcomplex
    (hp : serreFibrations p) {A₁ A₂ : Subcomplex C} (hA : A₁ ⊔ A₂ = ⊤) {k : Type v} [Ring k]
    (R : ModuleCat.{u} k) [Projective R] :
    HomologicalComplex.homotopyEquivalences _ _
      (SSet.chainComplexMap ((_root_.TopCat.of (p ⁻¹' C)).smallSingularSubcomplex
        ![Subtype.val ⁻¹' (p ⁻¹' A₁), Subtype.val ⁻¹' (p ⁻¹' A₂)]).ι R) :=
  have := quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_subcomplex hp hA R
  (ChainComplex.quasiIso_iff_of_projective _).1 this

/-- *Preimages of two subcomplexes form an excisive couple.* Let $`p : E \longrightarrow B` be a
Serre fibration and {lean}`A₁`, {lean}`A₂` subcomplexes of a relative CW complex $`C \subseteq B`.
In the part $`p^{-1}(A_1 \cup A_2)` of {lean}`E` over their union, the chains of the singular
simplices lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the singular chains of
$`p^{-1}(A_1 \cup A_2)` by a quasi-isomorphism,
$`C(p^{-1}(A_1)) + C(p^{-1}(A_2)) \to C(p^{-1}(A_1 \cup A_2))`, with coefficients in any module
{lean}`R`. This is the case $`C = A_1 \sqcup A_2` of
{name}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_subcomplex`. -/
theorem quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup
    (hp : serreFibrations p) (A₁ A₂ : Subcomplex C) {k : Type v} [Ring k] (R : ModuleCat.{u} k) :
    QuasiIso (SSet.chainComplexMap
      ((_root_.TopCat.of (p ⁻¹' (A₁ ⊔ A₂ : Subcomplex C))).smallSingularSubcomplex
        ![Subtype.val ⁻¹' (p ⁻¹' A₁), Subtype.val ⁻¹' (p ⁻¹' A₂)]).ι R) := by
  -- `A₁` and `A₂` are subcomplexes of the CW complex `A₁ ⊔ A₂`, which they cover.
  have h := quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_subcomplex
    (A₁ := Subcomplex.ofLE (le_sup_left : A₁ ≤ A₁ ⊔ A₂))
    (A₂ := Subcomplex.ofLE (le_sup_right : A₂ ≤ A₁ ⊔ A₂)) hp
    (SetLike.coe_injective (by simp [Subcomplex.coe_sup])) R
  rwa [Subcomplex.coe_ofLE, Subcomplex.coe_ofLE] at h

/-- *The excisive couple of preimages of two subcomplexes, with projective coefficients.* Under the
hypotheses of
{name}`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup`, with
coefficients in a projective module {lean}`R`, the chains of the singular simplices of
$`p^{-1}(A_1 \cup A_2)` lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the singular
chains of $`p^{-1}(A_1 \cup A_2)` by a chain homotopy equivalence. -/
theorem homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup
    (hp : serreFibrations p) (A₁ A₂ : Subcomplex C) {k : Type v} [Ring k] (R : ModuleCat.{u} k)
    [Projective R] :
    HomologicalComplex.homotopyEquivalences _ _ (SSet.chainComplexMap
      ((_root_.TopCat.of (p ⁻¹' (A₁ ⊔ A₂ : Subcomplex C))).smallSingularSubcomplex
        ![Subtype.val ⁻¹' (p ⁻¹' A₁), Subtype.val ⁻¹' (p ⁻¹' A₂)]).ι R) :=
  have := quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup hp A₁ A₂ R
  (ChainComplex.quasiIso_iff_of_projective _).1 this

/-- *Preimages of two subcomplexes covering a CW complex form an excisive couple for local
coefficients.* Let $`p : E \longrightarrow B` be a Serre fibration, $`C \subseteq B` a relative CW
complex, and {lean}`A₁`, {lean}`A₂` subcomplexes covering it, $`A_1 \sqcup A_2 = \top`. For every
local coefficient system {lean}`L` on the part $`p^{-1}(C)` of {lean}`E` over {lean}`C`, the twisted
chains supported on the singular simplices lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into
the twisted singular chains of $`p^{-1}(C)` by a quasi-isomorphism. -/
theorem quasiIso_smallTwistedChainComplexι_preimage_subcomplex (hp : serreFibrations p)
    {A₁ A₂ : Subcomplex C} (hA : A₁ ⊔ A₂ = ⊤) {k : Type v} [Ring k]
    (L : LocalCoefficientSystem.{v, u, u} k (_root_.TopCat.of (p ⁻¹' C))) :
    QuasiIso (smallTwistedChainComplexι L
      (Bool.rec (Subtype.val ⁻¹' (p ⁻¹' A₁)) (Subtype.val ⁻¹' (p ⁻¹' A₂)))) := by
  have h₁ := Set.preimage_mono (f := (Subtype.val : C → B)) A₁.subset_radialNeighborhood
  have h₂ := Set.preimage_mono (f := (Subtype.val : C → B)) A₂.subset_radialNeighborhood
  -- As in the case of constant coefficients, apply the excision criterion to the restriction
  -- `p⁻¹(C) → C` of `p`, with the radial neighbourhoods read in `C`.
  exact quasiIso_smallTwistedChainComplexι_preimage
    (mem_serreFibrations_restrictPreimage hp C) A₁.isOpen_preimage_val_radialNeighborhood
    A₂.isOpen_preimage_val_radialNeighborhood
    (by rw [← Set.preimage_union, ← Subcomplex.radialNeighborhood_sup, hA,
      Subcomplex.radialNeighborhood_top, Subtype.coe_preimage_self]) h₁ h₂
    (isWeakHomotopyEquivalence_inclusion_preimage_val_radialNeighborhood A₁ rfl rfl
      A₁.subset_radialNeighborhood)
    (isWeakHomotopyEquivalence_inclusion_preimage_val_radialNeighborhood A₂ rfl rfl
      A₂.subset_radialNeighborhood)
    (isWeakHomotopyEquivalence_inclusion_preimage_val_radialNeighborhood (A₁ ⊓ A₂)
      (Subcomplex.coe_inf _ _) (Subcomplex.radialNeighborhood_inf _ _)
      (Set.inter_subset_inter A₁.subset_radialNeighborhood A₂.subset_radialNeighborhood)) L

/-- *The excisive couple of preimages of two subcomplexes covering a CW complex, with projective
local coefficients.* Under the hypotheses of
{name}`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_subcomplex`, if every fibre of the
local coefficient system {lean}`L` on $`p^{-1}(C)` is projective, then the twisted chains supported
on the singular simplices lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the twisted
singular chains of $`p^{-1}(C)` by a chain homotopy equivalence. -/
theorem homotopyEquivalences_smallTwistedChainComplexι_preimage_subcomplex
    (hp : serreFibrations p) {A₁ A₂ : Subcomplex C} (hA : A₁ ⊔ A₂ = ⊤) {k : Type v} [Ring k]
    (L : LocalCoefficientSystem.{v, u, u} k (_root_.TopCat.of (p ⁻¹' C)))
    [∀ x, Projective (L.obj x)] :
    HomologicalComplex.homotopyEquivalences _ _ (smallTwistedChainComplexι L
      (Bool.rec (Subtype.val ⁻¹' (p ⁻¹' A₁)) (Subtype.val ⁻¹' (p ⁻¹' A₂)))) :=
  have := quasiIso_smallTwistedChainComplexι_preimage_subcomplex hp hA L
  (ChainComplex.quasiIso_iff_of_projective _).1 this

/-- *Preimages of two subcomplexes form an excisive couple for local coefficients.* Let
$`p : E \longrightarrow B` be a Serre fibration and {lean}`A₁`, {lean}`A₂` subcomplexes of a
relative CW complex $`C \subseteq B`. For every local coefficient system {lean}`L` on the part
$`p^{-1}(A_1 \cup A_2)` of {lean}`E` over their union, the twisted chains supported on the singular
simplices lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)` include into the twisted singular chains of
$`p^{-1}(A_1 \cup A_2)` by a quasi-isomorphism. This is the case $`C = A_1 \sqcup A_2` of
{name}`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_subcomplex`. -/
theorem quasiIso_smallTwistedChainComplexι_preimage_sup (hp : serreFibrations p)
    (A₁ A₂ : Subcomplex C) {k : Type v} [Ring k]
    (L : LocalCoefficientSystem.{v, u, u} k
      (_root_.TopCat.of (p ⁻¹' (A₁ ⊔ A₂ : Subcomplex C)))) :
    QuasiIso (smallTwistedChainComplexι L
      (Bool.rec (Subtype.val ⁻¹' (p ⁻¹' A₁)) (Subtype.val ⁻¹' (p ⁻¹' A₂)))) := by
  -- `A₁` and `A₂` are subcomplexes of the CW complex `A₁ ⊔ A₂`, which they cover.
  have h := quasiIso_smallTwistedChainComplexι_preimage_subcomplex
    (A₁ := Subcomplex.ofLE (le_sup_left : A₁ ≤ A₁ ⊔ A₂))
    (A₂ := Subcomplex.ofLE (le_sup_right : A₂ ≤ A₁ ⊔ A₂)) hp
    (SetLike.coe_injective (by simp [Subcomplex.coe_sup])) L
  rwa [Subcomplex.coe_ofLE, Subcomplex.coe_ofLE] at h

/-- *The excisive couple of preimages of two subcomplexes, with projective local coefficients.*
Under the hypotheses of {name}`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_sup`, if
every fibre of the local coefficient system {lean}`L` on $`p^{-1}(A_1 \cup A_2)` is projective, then
the twisted chains supported on the singular simplices lying in $`p^{-1}(A_1)` or in $`p^{-1}(A_2)`
include into the twisted singular chains of $`p^{-1}(A_1 \cup A_2)` by a chain homotopy equivalence.
-/
theorem homotopyEquivalences_smallTwistedChainComplexι_preimage_sup (hp : serreFibrations p)
    (A₁ A₂ : Subcomplex C) {k : Type v} [Ring k]
    (L : LocalCoefficientSystem.{v, u, u} k
      (_root_.TopCat.of (p ⁻¹' (A₁ ⊔ A₂ : Subcomplex C))))
    [∀ x, Projective (L.obj x)] :
    HomologicalComplex.homotopyEquivalences _ _ (smallTwistedChainComplexι L
      (Bool.rec (Subtype.val ⁻¹' (p ⁻¹' A₁)) (Subtype.val ⁻¹' (p ⁻¹' A₂)))) :=
  have := quasiIso_smallTwistedChainComplexι_preimage_sup hp A₁ A₂ L
  (ChainComplex.quasiIso_iff_of_projective _).1 this

end Subcomplex

end TauCeti.TopCat
