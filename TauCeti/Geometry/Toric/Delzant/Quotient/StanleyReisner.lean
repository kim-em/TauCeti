/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.CategoryTheory.Monoidal.Preadditive
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.Geometry.Toric.Delzant.FacetRing.Basic
public import TauCeti.Geometry.Toric.Delzant.Quotient.FacetLine
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The Stanley–Reisner relations among the facet classes of a Delzant toric manifold

Let $`i`, an additive group homomorphism from $`N` to $`V`, be an integral lattice and $`(u, c)` the
facet presentation of a Delzant polytope $`\Delta`, with Delzant quotient $`M_{\Delta}`
({name}`TauCeti.Toric.DelzantQuotient` of $`i`, $`u`, $`c`), reduced moment map
$`\mu_{\Delta} : M_{\Delta} \to V^*` and facet classes $`D_j \in H^2(M_{\Delta}; \mathbb{Z})`
({name}`TauCeti.Toric.IsDelzant.facetClass`), the first Chern classes of the facet lines $`L_j`. A
finite set $`s` of facets is a _nonface_ ({name}`TauCeti.Toric.IsNonface`) when no point of
$`\Delta` lies on all of the facets in $`s`. This file proves the *Stanley–Reisner relations*: for
every nonface $`s`,

$`\prod_{j \in s} D_j = 0` in $`H^{2 \# s}(M_{\Delta}; \mathbb{Z})`

({forward}`TauCeti.Toric.IsDelzant.facetMonomial_eq_zero_of_isNonface`), the product taken in any
order and with any repetitions. Together with the linear relations
({name}`TauCeti.Toric.IsDelzant.sum_zsmul_facetClass_eq_zero`), these are the relations of the facet
presentation ring ({name}`TauCeti.Toric.FacetRing`): the facet classes satisfy every relation of the
presentation $`\mathbb{Z}[D_j \mid j \in \iota] / (I_{SR} + J)` of the cohomology ring of
$`M_{\Delta}`.

*The facet classes are supported on the facet divisors.* The coordinate section $`z_j` of the facet
line $`L_j` ({name}`TauCeti.Toric.IsDelzant.facetSection`) vanishes exactly over the facet divisor
$`\mu_{\Delta}^{-1}(F_j)` ({name}`TauCeti.Toric.IsDelzant.facetSection_eq_zero_iff`). The first
Chern class of $`L_j` is the Euler class of its underlying oriented plane bundle, which is the image
of the pull-back of the Thom class along a section nonzero off a set $`S` to
$`H^2(M_{\Delta}, M_{\Delta} \setminus S; \mathbb{Z})`
({name}`TauCeti.complexEulerClass_mem_range_singularCohomologyπ`). So $`D_j` is the image of a class
of $`H^2(M_{\Delta}, W_j; \mathbb{Z})` for the open complement
$`W_j = \{x \mid \langle \mu_{\Delta}(x), u_j \rangle \ne c_j\}` of the facet divisor
({forward}`TauCeti.Toric.IsDelzant.facetClass_mem_range_singularCohomologyπ`), and equivalently
$`D_j` restricts to zero on $`W_j`
({forward}`TauCeti.Toric.IsDelzant.singularCohomologyMap_facetClass_eq_zero`).

*Products.* The cup product of classes coming from $`H\cdot(X, U)` and $`H\cdot(X, V)`, for open
$`U` and $`V`, comes from $`H\cdot(X, U \cup V)`, through the relative cup product
({name}`TopCat.singularCohomologyπ_singularRelativeCup`). So the product
$`D_{j_1} \smile \cdots \smile D_{j_r}` ({forward}`TauCeti.Toric.IsDelzant.facetMonomial`, nested to
the right, with the cup product along the multiplication of {lean}`ULift ℤ`, as for the Whitney
product formula
{name (scope := "TauCeti.Topology.VectorBundle.Orientation.Whitney")}`TauCeti.VectorBundleOrientation.eulerClass_prod`)
comes from $`H^{2r}(M_{\Delta}, W; \mathbb{Z})` with $`W = W_{j_1} \cup \cdots \cup W_{j_r}`
({forward}`TauCeti.Toric.IsDelzant.facetMonomial_mem_range_singularCohomologyπ`). When the facets
$`j_1, \ldots, j_r` contain a nonface, every point of $`M_{\Delta}` lies off one of their divisors,
since $`\mu_{\Delta}` takes values in $`\Delta`
({name}`TauCeti.Toric.DelzantQuotient.reducedMomentMap_mem_facetPolyhedron`). Then
$`W = M_{\Delta}`, and the map $`H^{2r}(M_{\Delta}, M_{\Delta}) \longrightarrow H^{2r}(M_{\Delta})`
vanishes ({name}`TopPair.singularCohomologyπ_ofSubset_univ`). For two facets this reads
$`D_j \smile D_k = 0` when the facets $`j` and $`k` do not meet in $`\Delta`.

The comparison of the facet presentation ring with the cohomology ring of $`M_{\Delta}`, which needs
the cohomology ring with integral coefficients and the additive computation of
{module -checked}`TauCeti.Geometry.Toric.Delzant.Quotient.Integral`, is not made here.

## Main definitions

* {forward}`TauCeti.Toric.IsDelzant.facetMonomial`: the product
  $`D_{j_1} \smile \cdots \smile D_{j_r}` of the facet classes of a list of facets.

## Main results

* {forward}`TauCeti.Toric.IsDelzant.facetClass_mem_range_singularCohomologyπ`: $`D_j` comes from the
  cohomology of $`M_{\Delta}` relative to the complement of the facet divisor.
* {forward}`TauCeti.Toric.IsDelzant.singularCohomologyMap_facetClass_eq_zero`: $`D_j` restricts to
  zero off the facet divisor.
* {forward}`TauCeti.Toric.IsDelzant.facetMonomial_eq_zero_of_isNonface`: the Stanley–Reisner
  relations.

## References

* W. Fulton, _Introduction to Toric Varieties_, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2 (the cohomology ring of a smooth projective toric variety).
* V. Guillemin, _Moment Maps and Combinatorial Invariants of Hamiltonian $`T^n`-spaces_,
  Birkhäuser, 1994, Chapter 1 and Appendix 2.
* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer (1982), §6 (the Thom class of a section and the localization of the Euler class).
-/

public section

noncomputable section

open CategoryTheory Set

namespace TauCeti.Toric

-- Integral cup products need `ModuleCat ℤ` to be monoidal linear over `ℤ` for the `ℤ`-linear
-- structure found by instance search.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- The coefficients `ULift ℤ` of integral Euler and Chern classes. -/
local notation "𝐙" => ModuleCat.of ℤ (ULift ℤ)

/-- The complement $`\{x \mid \langle \mu_{\Delta}(x), u_j \rangle \ne c_j\}` of the {lean}`j`-th
facet divisor is open. -/
private theorem isOpen_setOf_reducedMomentMap_apply_ne {ι N V : Type} [AddCommGroup N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N}
    {c : ι → ℝ} [Fintype ι]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) (j : ι) :
    IsOpen {x : TopCat.of (DelzantQuotient i u c) |
      DelzantQuotient.reducedMomentMap hβ x (i (u j)) ≠ c j} :=
  isOpen_ne_fun ((ContinuousLinearMap.apply ℝ ℝ (i (u j))).continuous.comp
    (DelzantQuotient.continuous_reducedMomentMap hβ)) continuous_const

/-- For a nonface {lean}`s`, every point of $`M_{\Delta}` lies off the divisor of one of the facets
in {lean}`s`. -/
private theorem exists_reducedMomentMap_apply_ne_of_isNonface {ι N V : Type} [AddCommGroup N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {i : N →+ V} {u : ι → N}
    {c : ι → ℝ} [Fintype ι]
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) {s : Finset ι}
    (hs : IsNonface i u c s) (x : DelzantQuotient i u c) :
    ∃ j ∈ s, DelzantQuotient.reducedMomentMap hβ x (i (u j)) ≠ c j := by
  by_contra hx
  push Not at hx
  exact isNonface_def.1 hs _ (DelzantQuotient.reducedMomentMap_mem_facetPolyhedron hβ x)
    fun j hj ↦ mem_activeSet_facetPairing.2 (hx j hj)

namespace IsDelzant

-- The character lines and their first Chern classes are built for `Type`, so the facet classes
-- are too.
variable {ι N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} [Fintype ι] [FiniteDimensional ℝ V]
  (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-! ### The facet classes are supported on the facet divisors -/

/-- *The facet class comes from the complement of the facet divisor.* The facet class
$`D_j \in H^2(M_{\Delta}; \mathbb{Z})` is the image of a class of
$`H^2(M_{\Delta}, W_j; \mathbb{Z})`, where
$`W_j = \{x \mid \langle \mu_{\Delta}(x), u_j \rangle \ne c_j\}` is the open complement of the facet
divisor $`\mu_{\Delta}^{-1}(F_j)`: the pull-back of the Thom class of the facet line along its
coordinate section, which vanishes exactly over the facet divisor. -/
theorem facetClass_mem_range_singularCohomologyπ
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) (j : ι) :
    hΔ.facetClass hi j ∈ range ((TopPair.ofSubset
      {x : TopCat.of (DelzantQuotient i u c) |
        DelzantQuotient.reducedMomentMap hβ x (i (u j)) ≠ c j}).singularCohomologyπ 𝐙 ℤ 𝐙 2) := by
  let _ := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  let e := DelzantQuotient.homeomorphOrbitRelQuotient i u c
  -- On the orbit space, the first Chern class of the facet line comes from the complement of the
  -- zero set of the coordinate section.
  obtain ⟨a, ha⟩ := complexEulerClass_mem_range_singularCohomologyπ
    (CharacterLine (facetCharacter i u j)) (AssociatedBundle (kernelTorus i u)
      (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) (CharacterLine (facetCharacter i u j)))
    (CharacterLine.finrank_eq_one (facetCharacter i u j)) (hΔ.continuous_facetSection hi j)
    (S := {q | hΔ.facetSection hi j q = 0}) fun _ hq ↦ hq
  -- The homeomorphism `e` carries the complement of the facet divisor into that complement.
  have he : MapsTo (TopCat.ofHom e.toContinuousMap)
      {x : TopCat.of (DelzantQuotient i u c) |
        DelzantQuotient.reducedMomentMap hβ x (i (u j)) ≠ c j}
      ({q | hΔ.facetSection hi j q = 0}ᶜ :
        Set (TopCat.of (MulAction.orbitRel.Quotient (kernelTorus i u) (delzantLevel i u c)))) :=
    fun x hx ↦ by
      have h := hΔ.facetSection_eq_zero_iff hi hβ j (e x)
      simp only [e, Homeomorph.symm_apply_apply] at h
      exact fun h' ↦ hx (h.1 h')
  refine ⟨_, TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap _ he 2 a |>.trans ?_⟩
  rw [facetClass_def, PrincipalBundle.characterFirstChernClass_def, lineFirstChernClass_def]
  exact congrArg _ ha

/-- *The facet class vanishes off the facet divisor.* The facet class $`D_j` restricts to zero on
the open complement $`W_j = \{x \mid \langle \mu_{\Delta}(x), u_j \rangle \ne c_j\}` of the facet
divisor. -/
theorem singularCohomologyMap_facetClass_eq_zero
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) (j : ι) :
    TopCat.singularCohomologyMap (TopPair.ofSubset
      {x : TopCat.of (DelzantQuotient i u c) |
        DelzantQuotient.reducedMomentMap hβ x (i (u j)) ≠ c j}).map 2 (hΔ.facetClass hi j) = 0 := by
  obtain ⟨a, ha⟩ := hΔ.facetClass_mem_range_singularCohomologyπ hi hβ j
  rw [← ha, TopPair.singularCohomologyπ_comp_singularCohomologyMap_apply]

/-! ### Products of facet classes -/

/-- The *facet monomial*
$`D_{j_1} \smile (D_{j_2} \smile \cdots \smile (D_{j_r} \smile 1)) \in H^{2r}(M_{\Delta}; \mathbb{Z})`
of a list $`[j_1, \ldots, j_r]` of facets: the cup product of their facet classes, nested to the
right, along the multiplication of {lean}`ULift ℤ`, with the unit class
$`1 \in H^0(M_{\Delta}; \mathbb{Z})` of the constant cocycle for the empty list. -/
def facetMonomial : (l : List ι) →
    (TopCat.of (DelzantQuotient i u c)).singularCohomology 𝐙 ℤ 𝐙 (2 * l.length)
  | [] => ((TopCat.of (DelzantQuotient i u c)).singularCochainComplex 𝐙 ℤ 𝐙).homologyπ 0
      ((TopCat.of (DelzantQuotient i u c)).constSingularCocycle ℤ (𝟙 𝐙))
  | j :: l => (TopCat.of (DelzantQuotient i u c)).singularCup ℤ
      (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * l.length)
      (2 * (l.length + 1)) (by ring) (hΔ.facetClass hi j) (facetMonomial l)

/-- The facet monomial of the empty list is the unit class. -/
@[simp]
theorem facetMonomial_nil :
    hΔ.facetMonomial hi [] =
      ((TopCat.of (DelzantQuotient i u c)).singularCochainComplex 𝐙 ℤ 𝐙).homologyπ 0
        ((TopCat.of (DelzantQuotient i u c)).constSingularCocycle ℤ (𝟙 𝐙)) :=
  (rfl)

/-- The facet monomial of $`j :: l` is $`D_j` times the facet monomial of {lean}`l`. -/
@[simp]
theorem facetMonomial_cons (j : ι) (l : List ι) :
    hΔ.facetMonomial hi (j :: l) = (TopCat.of (DelzantQuotient i u c)).singularCup ℤ
      (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * l.length)
      (2 * (l.length + 1)) (by ring) (hΔ.facetClass hi j) (hΔ.facetMonomial hi l) :=
  (rfl)

/-- *The facet monomial is supported on the intersection of the facet divisors.* The product
$`D_{j_1} \smile \cdots \smile D_{j_r}` is the image of a class of the cohomology of $`M_{\Delta}`
relative to the union of the complements
$`W_j = \{x \mid \langle \mu_{\Delta}(x), u_j \rangle \ne c_j\}` of the facet divisors of the facets
in the list. -/
theorem facetMonomial_mem_range_singularCohomologyπ
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) (l : List ι) :
    hΔ.facetMonomial hi l ∈ range ((TopPair.ofSubset
      {x : TopCat.of (DelzantQuotient i u c) |
        ∃ j ∈ l, DelzantQuotient.reducedMomentMap hβ x (i (u j)) ≠ c j}).singularCohomologyπ
      𝐙 ℤ 𝐙 (2 * l.length)) := by
  induction l with
  | nil =>
    -- The empty union is empty, and `Hⁿ(X, ∅) ⟶ Hⁿ(X)` is an isomorphism.
    refine TopPair.mem_range_singularCohomologyπ_of_subset (S := ∅) (fun x hx ↦ by simp at hx) ?_
    have : IsEmpty (TopPair.ofSubset (∅ : Set (TopCat.of (DelzantQuotient i u c)))).snd :=
      ⟨fun x ↦ notMem_empty _ x.property⟩
    exact (ConcreteCategory.bijective_of_isIso
      ((TopPair.ofSubset (∅ : Set (TopCat.of (DelzantQuotient i u c)))).singularCohomologyπ
        𝐙 ℤ 𝐙 (2 * [].length))).2 _
  | cons j l ih =>
    have hopen' : IsOpen {x : TopCat.of (DelzantQuotient i u c) |
        ∃ k ∈ l, DelzantQuotient.reducedMomentMap hβ x (i (u k)) ≠ c k} := by
      have h : {x : TopCat.of (DelzantQuotient i u c) |
          ∃ k ∈ l, DelzantQuotient.reducedMomentMap hβ x (i (u k)) ≠ c k} =
          ⋃ k ∈ l, {x | DelzantQuotient.reducedMomentMap hβ x (i (u k)) ≠ c k} := by
        ext x
        simp
      rw [h]
      exact isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpen_setOf_reducedMomentMap_apply_ne hβ k
    refine TopPair.mem_range_singularCohomologyπ_of_subset ?_
      (TopCat.singularCup_mem_range_singularCohomologyπ ℤ _ _
        (TopCat.quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion _ ℤ _ _ _
          ((isOpen_setOf_reducedMomentMap_apply_ne hβ j).preimage continuous_subtypeVal)
          (hopen'.preimage continuous_subtypeVal)) _
        (hΔ.facetClass_mem_range_singularCohomologyπ hi hβ j) ih)
    rintro x ⟨k, hk, hx⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact Or.inl hx
    · exact Or.inr ⟨k, hk, hx⟩

/-- *The Stanley–Reisner relations.* If the facets of a list $`[j_1, \ldots, j_r]` include a nonface
{lean}`s`, a set of facets on all of which no point of the Delzant polytope $`\Delta` lies, then the
product $`D_{j_1} \smile \cdots \smile D_{j_r}` of their facet classes vanishes in
$`H^{2r}(M_{\Delta}; \mathbb{Z})`. In particular $`\prod_{j \in s} D_j = 0`, taking for the list any
enumeration of {lean}`s`. For two facets $`j` and $`k` that do not meet, the list $`[j, k]` gives
$`D_j \smile (D_k \smile 1) = 0`, which is $`D_j \smile D_k = 0` by the right unit law
{name}`TopCat.singularCup_constSingularCocycle_right`. -/
theorem facetMonomial_eq_zero_of_isNonface {s : Finset ι} (hs : IsNonface i u c s) {l : List ι}
    (hl : ∀ j ∈ s, j ∈ l) : hΔ.facetMonomial hi l = 0 := by
  have hβ := surjective_linearCombination_real hi.span_range_eq_top hΔ.surjective_linearCombination
  refine TopPair.eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ ?_
    (hΔ.facetMonomial_mem_range_singularCohomologyπ hi hβ l)
  -- Every point of `M_Δ` lies off the divisor of one of the facets.
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨j, hj, hne⟩ := exists_reducedMomentMap_apply_ne_of_isNonface hβ hs x
  exact ⟨j, hl j hj, hne⟩

end IsDelzant

end TauCeti.Toric
