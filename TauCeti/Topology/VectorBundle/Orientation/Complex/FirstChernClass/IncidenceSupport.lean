/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Slant
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Topology.Compactness.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Point and loop slants of a first Chern class are supported on incidence loci

Let $`D` be a complex line bundle over $`X \times Y`, such as a universal line over a space $`X`
times a parameter space $`Y` of solutions of an equation on $`X`, and let $`\alpha` be a continuous
section of $`D`, such as the universal section, whose zeros over $`y \in Y` form the divisor of the
parameter $`y`. Its first Chern class has slant products $`c_1(D) / x \in H^q(Y; \mathbb{Z})` by the
homology classes $`x \in H_p(X)`, $`p + q = 2` ({name}`TopCat.singularSlant`): the point class for
$`x` the class of a point and a loop class for $`x = \gamma_*[S^1]` the class of a loop $`\gamma`.
This file shows that these classes are supported where the divisor meets the constraint.

Let the class be carried by a continuous map $`f : K \to X`, $`x = f_* x'` for some
$`x' \in H_p(K)`, as the class of a point is carried by $`\{x_0\} \to X` and a loop class by
$`\gamma : \mathbb{R} / \mathbb{Z} \to X`. Put

$`Z = \{y \mid \alpha(f(k), y) = 0 \text{ for some } k \in K\}`,

the parameters whose divisor meets the image of $`f`.

* *Restriction away from the incidence locus.* If $`g : Y' \to Y` is a map with
  $`\alpha(f(k), g(y')) \neq 0` for all $`k` and $`y'`, then $`g^*(c_1(D) / x) = 0`
  ({forward}`TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`):
  the pullback is the slant product of $`c_1((f \times g)^* D)` by $`x'`, by naturality, and the
  section $`(k, y') \mapsto \alpha(f(k), g(y'))` trivializes the line $`(f \times g)^* D`. Behind
  this is the vanishing of $`h^* c_1(D)` along every map $`h` into the nonvanishing locus of a
  section ({name}`TauCeti.singularCohomologyMap_firstChernClass_eq_zero_of_forall_ne_zero`).
* *Support.* Hence $`c_1(D) / x` is the image of a class of the relative group
  $`H^q(Y, Y \setminus Z)`
  ({forward}`TauCeti.singularSlant_firstChernClass_mem_range_singularCohomologyπ`), by the exact
  sequence of the pair $`(Y, Y \setminus Z)`, and it vanishes when no divisor meets the image of
  $`f` ({forward}`TauCeti.singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`). For a universal
  line over a moduli space of curves, the loop class of $`\gamma` is thus carried by the curves
  meeting $`\gamma`, and the point class by the curves through the point; for a generic family these
  loci have codimension one and two.
* *Products.* When $`K` is compact, $`Y \setminus Z` is open. So for two constraints
  $`f_1 : K_1 \to X` and $`f_2 : K_2 \to X` with compact $`K_1` and $`K_2`, the cup product
  $`(c_1(D) / x_1) \smile (c_1(D) / x_2)` is the image of a class of
  $`H^{q_1 + q_2}(Y, Y \setminus (Z_1 \cap Z_2))`, carried by the parameters whose divisor meets
  both constraints
  ({forward}`TauCeti.singularCup_singularSlant_firstChernClass_mem_range_singularCohomologyπ`), and
  it vanishes when no divisor meets both
  ({forward}`TauCeti.singularCup_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`).

The points and loops enter only through the maps $`f` carrying the classes, so a point constraint
and a loop constraint are treated alike, and only the zeros of $`\alpha` on the image of $`f`
matter, not their multiplicities. That the classes are Poincaré dual to the incidence loci, weighted
by the local intersection numbers of the divisors with the constraints, is not proved here.

## Main results

* {forward}`TauCeti.singularCohomologyMap_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`:
  the slant $`c_1(D) / f_* x'` restricts to zero along maps avoiding the incidence locus.
* {forward}`TauCeti.singularSlant_firstChernClass_mem_range_singularCohomologyπ`: $`c_1(D) / f_* x'`
  comes from the cohomology of $`Y` relative to the complement of the incidence locus.
* {forward}`TauCeti.singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`: it vanishes when the
  incidence locus is empty.
* {forward}`TauCeti.singularCup_singularSlant_firstChernClass_mem_range_singularCohomologyπ` and
  {forward}`TauCeti.singularCup_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero`: the cup
  product of two slants is supported on the intersection of the incidence loci.

## References

* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609 (the universal line bundles of vortex and Seiberg–Witten moduli spaces and their point
  and loop classes).
* E. H. Spanier, _Algebraic Topology_, McGraw–Hill, 1966, Chapter 6 (the slant product).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/- Slant products are stated over an arbitrary commutative ring, so for `ℤ` they carry the
`ℤ`-linear structure `ModuleCat.instLinear` of a category of modules; instance search would
otherwise find the structure `Linear.preadditiveIntLinear` of a preadditive category, which first
Chern classes carry. -/
attribute [local instance 1100] ModuleCat.instLinear

variable {X Y K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  {D : X × Y → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)] [FiberBundle F D]
  [VectorBundle ℂ F D]
  {R S : ModuleCat.{0} ℤ}

/-- *The slant products of $`c_1(D)` restrict to zero away from the incidence locus.* Let {lean}`α`
be a continuous section of a complex line bundle {lean}`D` over $`X \times Y`, let the class
$`f_* x'` of $`H_p(X; R)` be carried by a continuous map $`f : K \to X`, and let $`g : Y' \to Y` be
a continuous map such that $`\alpha(f(k), g(y')) \neq 0` for all $`k` and $`y'`. Then the slant
product $`c_1(D) / f_* x'`, $`p + q = 2`, pulls back to $`0` along {lean}`g`. -/
theorem singularCohomologyMap_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero
    (hF : finrank ℂ F = 1) {Y' : Type} [TopologicalSpace Y'] (f : C(K, X)) (g : C(Y', Y))
    (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ} (h : p + q = 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of K))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z))
    (hne : ∀ k y', α (f k, g y') ≠ 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) q
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q
          2 h (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).map (TopCat.ofHom f) x)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D))) = 0 := by
  rw [← singularSlant_firstChernClass_pullback_prodMap, firstChernClass_pullback,
    singularCohomologyMap_firstChernClass_eq_zero_of_forall_ne_zero hF _ hα
      fun z ↦ hne z.1 z.2]
  -- The slant product is linear in the cohomology class, and so is the change of `ℤ`-linear
  -- structure `eqToHom`. The `0` lives on `TopCat.of (K × Y')` and the `eqToHom` on
  -- `TopCat.of K ⊗ TopCat.of Y'`, so `rw [map_zero]` does not see it.
  exact (congrArg _ (map_zero _)).trans (map_zero _)

/-- *The slant products of $`c_1(D)` are supported on the incidence locus.* Let {lean}`α` be a
continuous section of a complex line bundle {lean}`D` over $`X \times Y` and let the class $`f_* x'`
of $`H_p(X; R)` be carried by a continuous map $`f : K \to X`. Then the slant product
$`c_1(D) / f_* x'`, $`p + q = 2`, is the image of a class of $`H^q(Y, A)`, where
$`A = \{y \mid \forall k,\ \alpha(f(k), y) \neq 0\}` is the complement of the set of parameters $`y`
whose section $`\alpha (\cdot, y)` vanishes somewhere on the image of {lean}`f`. -/
theorem singularSlant_firstChernClass_mem_range_singularCohomologyπ
    (hF : finrank ℂ F = 1) (f : C(K, X)) (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ}
    (h : p + q = 2) (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of K))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z)) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q 2 h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).map (TopCat.ofHom f) x)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) ∈
      Set.range ((TopPair.ofSubset {y : TopCat.of Y | ∀ k, α (f k, y) ≠ 0}).singularCohomologyπ
        S ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :=
  -- By the exact sequence `H^q(Y, A) ⟶ H^q(Y) ⟶ H^q(A)`, it suffices that the class restricts
  -- to `0` on `A`.
  (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
    ((TopPair.ofSubset {y : TopCat.of Y | ∀ k, α (f k, y) ≠ 0}).singularCohomology_exact_space S ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) q)
    (singularCohomologyMap_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero hF f
      ⟨((↑) : {y : TopCat.of Y | ∀ k, α (f k, y) ≠ 0} → Y), continuous_subtypeVal⟩ u h x hα
      fun k y ↦ y.property k)

/-- *The slant products of $`c_1(D)` vanish when the incidence locus is empty.* Let {lean}`α` be a
continuous section of a complex line bundle {lean}`D` over $`X \times Y` and let the class $`f_* x'`
of $`H_p(X; R)` be carried by a continuous map $`f : K \to X`. If $`\alpha(f(k), y) \neq 0` for all
$`k` and $`y`, then the slant product $`c_1(D) / f_* x'`, $`p + q = 2`, is $`0`. -/
theorem singularSlant_firstChernClass_eq_zero_of_forall_ne_zero
    (hF : finrank ℂ F = 1) (f : C(K, X)) (u : R ⊗ S ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) {p q : ℕ}
    (h : p + q = 2) (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).obj (TopCat.of K))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z))
    (hne : ∀ k y, α (f k, y) ≠ 0) :
    TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u p q 2 h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj R).map (TopCat.ofHom f) x)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
          (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          (firstChernClass F D)) = 0 :=
  TopPair.eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ
    (Set.eq_univ_of_forall fun y k ↦ hne k y)
    (singularSlant_firstChernClass_mem_range_singularCohomologyπ hF f u h x hα)

/-- *The cup product of two slant products of $`c_1(D)` is supported where both constraints are
met.* Let {lean}`α` be a continuous section of a complex line bundle {lean}`D` over $`X \times Y`,
and let the classes $`f_{1*} x_1` and $`f_{2*} x_2` be carried by continuous maps $`f_1 : K_1 \to X`
and $`f_2 : K_2 \to X` from compact spaces. For any coefficient maps {lean}`u` and {lean}`μ`, the
cup product of the slant products $`c_1(D) / f_{1*} x_1` and $`c_1(D) / f_{2*} x_2` is the image of
a class of the cohomology of {lean}`Y` relative to $`A_1 \cup A_2`, where
$`A_i = \{y \mid \forall k,\ \alpha(f_i(k), y) \neq 0\}`: it is carried by the parameters $`y` whose
section $`\alpha (\cdot, y)` vanishes somewhere on the image of {lean}`f₁` and somewhere on the
image of {lean}`f₂`. -/
theorem singularCup_singularSlant_firstChernClass_mem_range_singularCohomologyπ
    (hF : finrank ℂ F = 1) {K₁ K₂ : Type} [TopologicalSpace K₁] [TopologicalSpace K₂]
    [CompactSpace K₁] [CompactSpace K₂] (f₁ : C(K₁, X)) (f₂ : C(K₂, X))
    {R₁ S₁ R₂ S₂ T L : ModuleCat.{0} ℤ}
    (u₁ : R₁ ⊗ S₁ ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) (u₂ : R₂ ⊗ S₂ ⟶ ModuleCat.of ℤ (ULift.{0} ℤ))
    (u : T ⟶ S₁ ⊗ S₂)
    (μ : ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ L)
    {p₁ q₁ p₂ q₂ n : ℕ} (h₁ : p₁ + q₁ = 2) (h₂ : p₂ + q₂ = 2) (h : q₁ + q₂ = n)
    (x₁ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p₁).obj R₁).obj (TopCat.of K₁))
    (x₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p₂).obj R₂).obj (TopCat.of K₂))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z)) :
    (TopCat.of Y).singularCup ℤ u μ q₁ q₂ n h
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u₁ p₁
          q₁ 2 h₁ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p₁).obj R₁).map
            (TopCat.ofHom f₁) x₁)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D)))
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u₂ p₂
          q₂ 2 h₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p₂).obj R₂).map
            (TopCat.ofHom f₂) x₂)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D))) ∈
      Set.range ((TopPair.ofSubset ({y : TopCat.of Y | ∀ k, α (f₁ k, y) ≠ 0} ∪
        {y : TopCat.of Y | ∀ k, α (f₂ k, y) ≠ 0})).singularCohomologyπ T ℤ L n) := by
  -- The nonvanishing locus of `α` is open, as in any real vector bundle, so by the tube lemma the
  -- complements of the incidence loci of compact constraints are open.
  let := VectorBundle.restrictScalars ℝ ℂ F D
  have hA : IsOpen {z : Y × X | α z.swap ≠ 0} := hα.isOpen_setOf_ne_zero.preimage continuous_swap
  -- So they form an excisive couple and the relative cup product applies.
  exact TopCat.singularCup_mem_range_singularCohomologyπ ℤ u μ
    (TopCat.quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion T ℤ L _ _
      ((isOpen_forall_prodMk_mem f₁.continuous hA).preimage continuous_subtypeVal)
      ((isOpen_forall_prodMk_mem f₂.continuous hA).preimage continuous_subtypeVal)) h
    (singularSlant_firstChernClass_mem_range_singularCohomologyπ hF f₁ u₁ h₁ x₁ hα)
    (singularSlant_firstChernClass_mem_range_singularCohomologyπ hF f₂ u₂ h₂ x₂ hα)

/-- *The cup product of two slant products of $`c_1(D)` vanishes when no parameter meets both
constraints.* Let {lean}`α` be a continuous section of a complex line bundle {lean}`D` over
$`X \times Y`, and let the classes $`f_{1*} x_1` and $`f_{2*} x_2` be carried by continuous maps
$`f_1 : K_1 \to X` and $`f_2 : K_2 \to X` from compact spaces. If for every parameter $`y` the
section $`\alpha (\cdot, y)` misses the image of {lean}`f₁` or misses the image of {lean}`f₂`, then
the cup product of the slant products $`c_1(D) / f_{1*} x_1` and $`c_1(D) / f_{2*} x_2` is $`0`, for
any coefficient maps {lean}`u` and {lean}`μ`. -/
theorem singularCup_singularSlant_firstChernClass_eq_zero_of_forall_ne_zero
    (hF : finrank ℂ F = 1) {K₁ K₂ : Type} [TopologicalSpace K₁] [TopologicalSpace K₂]
    [CompactSpace K₁] [CompactSpace K₂] (f₁ : C(K₁, X)) (f₂ : C(K₂, X))
    {R₁ S₁ R₂ S₂ T L : ModuleCat.{0} ℤ}
    (u₁ : R₁ ⊗ S₁ ⟶ ModuleCat.of ℤ (ULift.{0} ℤ)) (u₂ : R₂ ⊗ S₂ ⟶ ModuleCat.of ℤ (ULift.{0} ℤ))
    (u : T ⟶ S₁ ⊗ S₂)
    (μ : ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ L)
    {p₁ q₁ p₂ q₂ n : ℕ} (h₁ : p₁ + q₁ = 2) (h₂ : p₂ + q₂ = 2) (h : q₁ + q₂ = n)
    (x₁ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p₁).obj R₁).obj (TopCat.of K₁))
    (x₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p₂).obj R₂).obj (TopCat.of K₂))
    {α : ∀ z, D z} (hα : Continuous fun z ↦ TotalSpace.mk' F z (α z))
    (hne : ∀ y, (∀ k, α (f₁ k, y) ≠ 0) ∨ ∀ k, α (f₂ k, y) ≠ 0) :
    (TopCat.of Y).singularCup ℤ u μ q₁ q₂ n h
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u₁ p₁
          q₁ 2 h₁ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p₁).obj R₁).map
            (TopCat.ofHom f₁) x₁)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D)))
        (TopCat.singularSlant ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) (TopCat.of Y) u₂ p₂
          q₂ 2 h₂ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p₂).obj R₂).map
            (TopCat.ofHom f₂) x₂)
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X ⊗ TopCat.of Y) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
            (firstChernClass F D))) = 0 :=
  TopPair.eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ
    (Set.eq_univ_of_forall hne)
    (singularCup_singularSlant_firstChernClass_mem_range_singularCohomologyπ hF f₁ f₂ u₁ u₂ u μ
      h₁ h₂ h x₁ x₂ hα)

end TauCeti
