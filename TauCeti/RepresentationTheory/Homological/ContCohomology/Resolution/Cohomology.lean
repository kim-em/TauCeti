/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
public import TauCeti.RepresentationTheory.Continuous.TopRep.HomologicalComplex
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous cohomology computed from a contracted complex

Let $`J` be a complex of topological $`G`-representations with a contraction $`c` :
{name}`TopRep.ResolutionContraction` $`X` $`J` onto $`X`, whose maps need not be equivariant. The
comparison {name}`TopRep.ResolutionContraction.comparison` $`c : J \longrightarrow`
{name}`TopRep.resolution'` $`X` induces a map on the cohomology of invariants

```
c.cohomologyMap n : Hⁿ(Jᴳ) ⟶ Hⁿ(G, X),
```

and every $`G`-invariant cocycle $`z` of $`J` has a class
{forward}`TopRep.ResolutionContraction.cohomologyClass` of $`c` and $`z` in Mathlib's continuous
cohomology: the class of the homogeneous cocycle into which the comparison carries $`z`, which is
also the image of the class of $`z` under {forward}`TopRep.ResolutionContraction.cohomologyMap` of
$`c` ({forward}`TopRep.ResolutionContraction.cohomologyMap_homologyπ`). This is how a cocycle on a
complex built from other resolutions, such as the diagonal tensor of a cocycle on the tensor-induced
resolution of an open subgroup in Evens' multiplicative transfer, is read as a continuous cohomology
class.

Over a locally compact group the comparison is unique up to homotopy, which makes these maps
canonical:

* they do not depend on the contraction, only on its augmentation
  ({forward}`TopRep.ResolutionContraction.cohomologyMap_eq_of_ι_eq`);
* more generally, two maps of degree $`n` from $`J` into the coinduced resolution of any $`Z`,
  commuting with the differentials and agreeing on the augmentation, give an invariant cocycle the
  same class ({forward}`TopRep.ResolutionContraction.cochainClass_eq_of_ι_comp_eq`); such maps carry
  invariant cocycles to homogeneous cocycles ({forward}`TopRep.d_mapInvariants_apply_of_comm`);
* they are natural in chain maps of contracted complexes lying over a coefficient morphism
  ({forward}`TopRep.ResolutionContraction.cohomologyMap_comp_coeffMap`); in particular a chain map
  over the identity of $`X` preserves classes
  ({forward}`TopRep.ResolutionContraction.cohomologyClass_map`);
* for the coinduced resolution contracted by evaluation at $`1`, they are the identity and the
  ordinary class map ({forward}`TopRep.cohomologyMap_resolutionContraction`,
  {forward}`TopRep.cohomologyClass_resolutionContraction`).

Already without local compactness, the class is linear in the cocycle and cohomologous invariant
cocycles have the same class
({forward}`TopRep.ResolutionContraction.cohomologyClass_eq_of_sub_eq_d`). In degree zero a cocycle
is the augmentation of its retraction, so its class is the degree-zero class of that invariant
vector ({forward}`TopRep.ResolutionContraction.cohomologyClass_eq_degreeZeroClass`).

## Main definitions

* {forward}`TopRep.ResolutionContraction.cohomologyMap`: the map
  $`H^n(J^G) \longrightarrow H^n(G, X)` induced by the comparison.
* {forward}`TopRep.ResolutionContraction.cohomologyClass`: the class in $`H^n(G, X)` of an invariant
  cocycle of $`J`.

## Main results

* {forward}`TopRep.ResolutionContraction.cohomologyMap_homologyπ`: the class of an invariant cocycle
  is the image of its class in $`H^n(J^G)`.
* {forward}`TopRep.ResolutionContraction.cohomologyClass_eq_of_sub_eq_d`: cohomologous invariant
  cocycles have the same class.
* {forward}`TopRep.ResolutionContraction.cohomologyClass_eq_degreeZeroClass`: classes in degree zero
  are degree-zero classes of invariant vectors.
* {forward}`TopRep.ResolutionContraction.cohomologyMap_eq_of_ι_eq` and
  {forward}`TopRep.ResolutionContraction.cohomologyClass_eq_of_ι_eq`: independence of the
  contraction.
* {forward}`TopRep.ResolutionContraction.cochainClass_eq_of_ι_comp_eq`: maps of degree $`n` from a
  contracted complex into the coinduced resolution, commuting with the differentials and agreeing
  on the augmentation, give invariant cocycles the same class.
* {forward}`TopRep.ResolutionContraction.cohomologyMap_comp_coeffMap`,
  {forward}`TopRep.ResolutionContraction.homologyMap_comp_cohomologyMap`,
  {forward}`TopRep.ResolutionContraction.coeffMap_cohomologyClass` and
  {forward}`TopRep.ResolutionContraction.cohomologyClass_map`: naturality in the contracted complex
  and in the coefficients.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Comparison Theorem 2.3.7.
* L. Evens, _A generalization of the transfer map in the cohomology of groups_, Trans. Amer. Math.
  Soc. 108 (1963), §§2–5.
-/

public section

open CategoryTheory

namespace TopRep

universe u v w

variable {k : Type u} [Ring k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

section Shift

variable {Z : TopRep.{max v w} k G} {J : CochainComplex (TopRep.{max v w} k G) ℕ}

/-- The coinduced resolution of {lean}`Z` with its degrees lowered by {lean}`n`: its degree-$`p`
term is the degree-$`(p + n)` term $`C(G, C^{p+n})` of {lean}`TopRep.resolution' Z`. -/
private noncomputable abbrev shiftedResolution (Z : TopRep.{max v w} k G) (n : ℕ) :
    CochainComplex (TopRep.{max v w} k G) ℕ :=
  CochainComplex.of (fun p ↦ coind₁ (resolutionX Z (p + n)))
    (fun p ↦ (resolution' Z).d (p + n) (p + 1 + n))
    (fun _ ↦ (resolution' Z).d_comp_d _ _ _)

/-- A family of maps of degree {lean}`n` commuting with the differentials, as a chain map into the
shifted resolution. -/
private noncomputable def shiftedHom {n : ℕ} (φ : ∀ p, J.X p ⟶ (resolution' Z).X (p + n))
    (hφ : ∀ p, φ p ≫ (resolution' Z).d (p + n) (p + 1 + n) = J.d p (p + 1) ≫ φ (p + 1)) :
    J ⟶ shiftedResolution Z n where
  f := φ
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    simpa only [shiftedResolution, CochainComplex.of_d] using hφ i

/-- A family of maps $`J^p \longrightarrow C^{p + n}` into the coinduced resolution of {lean}`Z`,
raising degrees by {lean}`n` and commuting with the differentials, carries an invariant cocycle of
{lean}`J` to a homogeneous cocycle of {lean}`Z`. -/
theorem d_mapInvariants_apply_of_comm {n : ℕ} (φ : ∀ p, J.X p ⟶ (resolution' Z).X (p + n))
    (hφ : ∀ p, φ p ≫ (resolution' Z).d (p + n) (p + 1 + n) = J.d p (p + 1) ≫ φ (p + 1))
    {p : ℕ} (a : (J.X p).ρ.invariants) (ha : (J.d p (p + 1)).hom (a : (J.X p).V) = 0) :
    ((homogeneousCochains Z).d (p + n) (p + n + 1)).hom ((φ p).hom.mapInvariants a) = 0 := by
  have h := d_mapInvariants_f_apply (shiftedHom φ hφ) a ha
  simp only [shiftedResolution, shiftedHom, CochainComplex.of_d] at h
  rw [show p + n + 1 = p + 1 + n by omega]
  exact Subtype.ext (by
    rw [Functor.mapHomologicalComplex_obj_d, invariantsFunctor_map_hom,
      ContIntertwiningMap.mapInvariants_apply]
    exact h)

end Shift

namespace ResolutionContraction

variable {X : TopRep.{max v w} k G} {J : CochainComplex (TopRep.{max v w} k G) ℕ}
  (c : ResolutionContraction X J)

/-- The *map $`H^n(J^G) \longrightarrow H^n(G, X)` of a contracted complex*: the map induced by the
comparison {lean}`c.comparison : J ⟶ TopRep.resolution' X` on the cohomology of invariants. -/
noncomputable def cohomologyMap (n : ℕ) :
    (((invariantsFunctor k G).mapHomologicalComplex _).obj J).homology n ⟶
      continuousCohomology n X :=
  HomologicalComplex.homologyMap
    (((invariantsFunctor k G).mapHomologicalComplex _).map c.comparison) n

/-- The defining equation of {name}`cohomologyMap`: it is the map on the cohomology of invariants
induced by the comparison. -/
theorem cohomologyMap_def (n : ℕ) :
    c.cohomologyMap n = HomologicalComplex.homologyMap
      (((invariantsFunctor k G).mapHomologicalComplex _).map c.comparison) n :=
  (rfl)

/-- The comparison carries an invariant cocycle of {lean}`J` to a homogeneous cocycle of {lean}`X`.
-/
theorem d_mapInvariants_comparison_f {n : ℕ} (z : (J.X n).ρ.invariants)
    (hz : (J.d n (n + 1)).hom (z : (J.X n).V) = 0) :
    ((homogeneousCochains X).d n (n + 1)).hom ((c.comparison.f n).hom.mapInvariants z) = 0 := by
  apply Subtype.ext
  rw [homogeneousCochains.d_apply, ContIntertwiningMap.mapInvariants_apply, d_comparison_f_apply,
    hz, map_zero, ZeroMemClass.coe_zero]

/-- The *class in $`H^n(G, X)` of an invariant cocycle* {lean}`z` of the contracted complex
{lean}`J`: the class of the homogeneous cocycle into which the comparison carries {lean}`z`. -/
noncomputable def cohomologyClass {n : ℕ} (z : (J.X n).ρ.invariants)
    (hz : (J.d n (n + 1)).hom (z : (J.X n).V) = 0) : continuousCohomology n X :=
  X.cochainClass n ((c.comparison.f n).hom.mapInvariants z) (c.d_mapInvariants_comparison_f z hz)

/-- The defining equation of {name}`cohomologyClass`. -/
theorem cohomologyClass_def {n : ℕ} (z : (J.X n).ρ.invariants)
    (hz : (J.d n (n + 1)).hom (z : (J.X n).V) = 0) :
    c.cohomologyClass z hz =
      X.cochainClass n ((c.comparison.f n).hom.mapInvariants z)
        (c.d_mapInvariants_comparison_f z hz) :=
  (rfl)

/-- *The class of an invariant cocycle is its image under the cohomology map*: {name}`cohomologyMap`
sends the class of {lean}`z` in $`H^n(J^G)` to {lean}`c.cohomologyClass z`. -/
@[simp]
theorem cohomologyMap_homologyπ {n : ℕ} (z : (J.X n).ρ.invariants)
    (hz : (J.d n (n + 1)).hom (z : (J.X n).V) = 0) :
    c.cohomologyMap n ((((invariantsFunctor k G).mapHomologicalComplex _).obj J).homologyπ n
        ((((invariantsFunctor k G).mapHomologicalComplex _).obj J).cyclesMkOfEq z (n + 1)
          (CochainComplex.next ℕ n) (Subtype.ext hz))) =
      c.cohomologyClass z hz := by
  rw [cohomologyMap_def, cohomologyClass_def, cochainClass_def,
    HomologicalComplex.homologyMap_homologyπ_cyclesMkOfEq]
  simp only [Functor.mapHomologicalComplex_map_f, invariantsFunctor_map_hom (c.comparison.f n)]

/-- The class of a sum of invariant cocycles is the sum of their classes. -/
@[simp]
theorem cohomologyClass_add {n : ℕ} (z z' : (J.X n).ρ.invariants)
    (hz : (J.d n (n + 1)).hom (z : (J.X n).V) = 0)
    (hz' : (J.d n (n + 1)).hom (z' : (J.X n).V) = 0) :
    c.cohomologyClass (z + z') (by rw [Submodule.coe_add, map_add, hz, hz', add_zero]) =
      c.cohomologyClass z hz + c.cohomologyClass z' hz' := by
  rw [cohomologyClass_def, cohomologyClass_def, cohomologyClass_def, ← cochainClass_add]
  congr 1
  simp only [map_add]

/-- The class of the zero cocycle is zero. -/
@[simp]
theorem cohomologyClass_zero {n : ℕ} :
    c.cohomologyClass (0 : (J.X n).ρ.invariants) (by rw [ZeroMemClass.coe_zero, map_zero]) = 0 := by
  rw [cohomologyClass_def, ← cochainClass_zero]
  congr 1
  simp only [map_zero]

/-- The class of a scalar multiple of an invariant cocycle is the scalar multiple of its class. -/
@[simp]
theorem cohomologyClass_smul {n : ℕ} (r : k) (z : (J.X n).ρ.invariants)
    (hz : (J.d n (n + 1)).hom (z : (J.X n).V) = 0) :
    c.cohomologyClass (r • z) (by rw [Submodule.coe_smul, map_smul, hz, smul_zero]) =
      r • c.cohomologyClass z hz := by
  rw [cohomologyClass_def, cohomologyClass_def, ← cochainClass_smul]
  congr 1
  simp only [map_smul]

/-- *Cohomologous invariant cocycles have the same class*: if $`z - z'` is the differential of an
invariant element of {lean}`J`, then {lean}`z` and {lean}`z'` have the same class in
$`H^{n+1}(G, X)`. -/
theorem cohomologyClass_eq_of_sub_eq_d {n : ℕ} (z z' : (J.X (n + 1)).ρ.invariants)
    (hz : (J.d (n + 1) (n + 2)).hom (z : (J.X (n + 1)).V) = 0)
    (hz' : (J.d (n + 1) (n + 2)).hom (z' : (J.X (n + 1)).V) = 0) (y : (J.X n).ρ.invariants)
    (hy : (z : (J.X (n + 1)).V) - z' = (J.d n (n + 1)).hom y) :
    c.cohomologyClass z hz = c.cohomologyClass z' hz' := by
  refine cochainClass_eq_of_sub_eq_d rfl _ _ ((c.comparison.f n).hom.mapInvariants y)
    (Subtype.ext ?_)
  rw [homogeneousCochains.d_apply, ContIntertwiningMap.mapInvariants_apply, d_comparison_f_apply,
    Submodule.coe_sub, ContIntertwiningMap.mapInvariants_apply,
    ContIntertwiningMap.mapInvariants_apply, ← map_sub, hy]

/-- *The class of an invariant degree-zero cocycle is the degree-zero class of its retraction.* In
degree zero a cocycle {lean}`z` of the contracted complex is $`\iota(\operatorname{proj}(z))`, so
its class in $`H^0(G, X) = X^G` is the invariant vector $`\operatorname{proj}(z)`. -/
theorem cohomologyClass_eq_degreeZeroClass (z : (J.X 0).ρ.invariants)
    (hz : (J.d 0 (0 + 1)).hom (z : (J.X 0).V) = 0) :
    c.cohomologyClass z hz = TauCeti.ContinuousCohomology.degreeZeroClass X (c.proj z)
      (c.ρ_proj_of_d_eq_zero hz ((ContRepresentation.mem_invariants _).1 z.property)) := by
  rw [cohomologyClass_def]
  apply cochainClass_eq_degreeZeroClass
  rw [ContIntertwiningMap.mapInvariants_apply, comparison_f_zero_apply_apply]
  simp

section Homotopy

variable [LocallyCompactSpace G]

/-- *Independence of the contraction.* Two contractions of {lean}`J` onto {lean}`X` with the same
augmentation induce the same map on cohomology. -/
theorem cohomologyMap_eq_of_ι_eq (c' : ResolutionContraction X J) (h : c.ι = c'.ι) (n : ℕ) :
    c.cohomologyMap n = c'.cohomologyMap n := by
  rw [cohomologyMap_def, cohomologyMap_def]
  exact (c.homologyMap_eq_homologyMap_comparison c'.comparison
    (by rw [h, ι_comp_comparison_f_zero]) n).symm

/-- *Naturality of the cohomology map.* For contractions {lean}`c` of {lean}`J` onto {lean}`X` and
{lean}`c'` of {lean}`J'` onto {lean}`Y`, a coefficient morphism $`g : X \longrightarrow Y` and a
chain map $`f : J \longrightarrow J'` lying over it give a commutative square:
$`H^n(J^G) \longrightarrow H^n(G, X) \longrightarrow H^n(G, Y)` equals
$`H^n(J^G) \longrightarrow H^n({J'}^G) \longrightarrow H^n(G, Y)`. -/
@[reassoc]
theorem cohomologyMap_comp_coeffMap {Y : TopRep.{max v w} k G}
    {J' : CochainComplex (TopRep.{max v w} k G) ℕ} (c' : ResolutionContraction Y J') (g : X ⟶ Y)
    (f : J ⟶ J') (hf : c.ι ≫ f.f 0 = g ≫ c'.ι) (n : ℕ) :
    c.cohomologyMap n ≫ TauCeti.ContinuousCohomology.coeffMap g n =
      HomologicalComplex.homologyMap
        (((invariantsFunctor k G).mapHomologicalComplex _).map f) n ≫ c'.cohomologyMap n := by
  rw [← TauCeti.ContinuousCohomology.homologyMap_shiftedResolutionMap, cohomologyMap_def,
    cohomologyMap_def, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  refine ((invariantsFunctor k G).mapHomotopy (c.homotopy _ _ ?_)).homologyMap_eq n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reassoc_of% hf,
    ι_comp_comparison_f_zero_assoc, ι_comp_comparison_f_zero,
    TauCeti.ContinuousCohomology.shiftedResolutionMap_f]
  -- The coefficient map in degree zero of the resolution is `g` itself, so this is Mathlib's
  -- commutation of coefficient maps with the resolution differentials in degree zero.
  exact (ContinuousCohomology.resolutionMap_comp_d g 0).symm

/-- *Naturality of the cohomology map in the complex.* A chain map $`f : J \longrightarrow J'` of
complexes contracted onto the same {lean}`X`, lying over the identity of {lean}`X`, commutes with
the cohomology maps. -/
@[reassoc]
theorem homologyMap_comp_cohomologyMap {J' : CochainComplex (TopRep.{max v w} k G) ℕ}
    (c' : ResolutionContraction X J') (f : J ⟶ J') (hf : c.ι ≫ f.f 0 = c'.ι) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((invariantsFunctor k G).mapHomologicalComplex _).map f) n ≫ c'.cohomologyMap n =
      c.cohomologyMap n := by
  rw [cohomologyMap_def, cohomologyMap_def, ← HomologicalComplex.homologyMap_comp,
    ← CategoryTheory.Functor.map_comp]
  exact c.homologyMap_eq_homologyMap_comparison _ (by
    rw [HomologicalComplex.comp_f, reassoc_of% hf, ι_comp_comparison_f_zero]) n

/-- *Classes are independent of the contraction.* Two contractions of {lean}`J` onto {lean}`X` with
the same augmentation give every invariant cocycle the same class. -/
theorem cohomologyClass_eq_of_ι_eq (c' : ResolutionContraction X J) (h : c.ι = c'.ι) {n : ℕ}
    (z : (J.X n).ρ.invariants) (hz : (J.d n (n + 1)).hom (z : (J.X n).V) = 0) :
    c.cohomologyClass z hz = c'.cohomologyClass z hz := by
  rw [← c.cohomologyMap_homologyπ z hz, ← c'.cohomologyMap_homologyπ z hz,
    c.cohomologyMap_eq_of_ι_eq c' h]

/-- *A chain map over the identity preserves classes.* If $`f : J \longrightarrow J'` lies over the
identity of {lean}`X` for contractions {lean}`c` of {lean}`J` and {lean}`c'` of {lean}`J'`, then an
invariant cocycle {lean}`z` of {lean}`J` and its image $`f(z)` have the same class in $`H^n(G, X)`.
-/
theorem cohomologyClass_map {J' : CochainComplex (TopRep.{max v w} k G) ℕ}
    (c' : ResolutionContraction X J') (f : J ⟶ J') (hf : c.ι ≫ f.f 0 = c'.ι) {n : ℕ}
    (z : (J.X n).ρ.invariants) (hz : (J.d n (n + 1)).hom (z : (J.X n).V) = 0) :
    c'.cohomologyClass ((f.f n).hom.mapInvariants z) (d_mapInvariants_f_apply f z hz) =
      c.cohomologyClass z hz := by
  rw [← c.cohomologyMap_homologyπ z hz, ← c'.cohomologyMap_homologyπ _
    (d_mapInvariants_f_apply f z hz), ← c.homologyMap_comp_cohomologyMap c' f hf n,
    ConcreteCategory.comp_apply, HomologicalComplex.homologyMap_homologyπ_cyclesMkOfEq]
  simp only [Functor.mapHomologicalComplex_map_f, invariantsFunctor_map_hom (f.f n)]

/-- *Naturality of classes in the coefficients.* For a chain map $`f : J \longrightarrow J'` lying
over a coefficient morphism $`g : X \longrightarrow Y`, the coefficient map of {lean}`g` carries the
class of an invariant cocycle {lean}`z` of {lean}`J` to the class of $`f(z)`. -/
theorem coeffMap_cohomologyClass {Y : TopRep.{max v w} k G}
    {J' : CochainComplex (TopRep.{max v w} k G) ℕ} (c' : ResolutionContraction Y J') (g : X ⟶ Y)
    (f : J ⟶ J') (hf : c.ι ≫ f.f 0 = g ≫ c'.ι) {n : ℕ} (z : (J.X n).ρ.invariants)
    (hz : (J.d n (n + 1)).hom (z : (J.X n).V) = 0) :
    TauCeti.ContinuousCohomology.coeffMap g n (c.cohomologyClass z hz) =
      c'.cohomologyClass ((f.f n).hom.mapInvariants z) (d_mapInvariants_f_apply f z hz) := by
  rw [← c.cohomologyMap_homologyπ z hz, ← c'.cohomologyMap_homologyπ _
    (d_mapInvariants_f_apply f z hz), ← ConcreteCategory.comp_apply,
    c.cohomologyMap_comp_coeffMap c' g f hf n, ConcreteCategory.comp_apply,
    HomologicalComplex.homologyMap_homologyπ_cyclesMkOfEq]
  simp only [Functor.mapHomologicalComplex_map_f, invariantsFunctor_map_hom (f.f n)]

/-- *Uniqueness of comparisons of degree {lean}`n`.* Let {lean}`φ` and {lean}`ψ` be families of
equivariant maps $`J^p \longrightarrow C^{p + n}` into the coinduced resolution of {lean}`Z`,
raising degrees by {lean}`n` and commuting with the differentials, that agree on the augmentation of
a contraction {lean}`c` of {lean}`J`. Then they carry an invariant cocycle of {lean}`J` to
cohomologous homogeneous cocycles of {lean}`Z`. -/
theorem cochainClass_eq_of_ι_comp_eq {Z : TopRep.{max v w} k G} {n : ℕ}
    (φ ψ : ∀ p, J.X p ⟶ (resolution' Z).X (p + n))
    (hφ : ∀ p, φ p ≫ (resolution' Z).d (p + n) (p + 1 + n) = J.d p (p + 1) ≫ φ (p + 1))
    (hψ : ∀ p, ψ p ≫ (resolution' Z).d (p + n) (p + 1 + n) = J.d p (p + 1) ≫ ψ (p + 1))
    (h : c.ι ≫ φ 0 = c.ι ≫ ψ 0) {p : ℕ} (a : (J.X p).ρ.invariants)
    (ha : (J.d p (p + 1)).hom (a : (J.X p).V) = 0) :
    Z.cochainClass (p + n) ((φ p).hom.mapInvariants a) (d_mapInvariants_apply_of_comm φ hφ a ha) =
      Z.cochainClass (p + n) ((ψ p).hom.mapInvariants a)
        (d_mapInvariants_apply_of_comm ψ hψ a ha) := by
  cases p with
  | zero =>
    -- a degree-zero cocycle is augmented, where `φ` and `ψ` agree
    congr 1
    refine Subtype.ext ?_
    have ha' := c.ι_proj_of_d_eq_zero ha
    simp only [ContIntertwiningMap.mapInvariants_apply]
    rw [← ha', ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h]
  | succ p =>
    let H := c.nullHomotopy (shiftedHom φ hφ - shiftedHom ψ hψ) (by
      rw [HomologicalComplex.sub_f_apply, Preadditive.comp_sub]
      exact sub_eq_zero.2 h)
    refine cochainClass_eq_of_sub_eq_d (j := p + n) (by omega) _ _
      ((H.hom (p + 1) p).hom.mapInvariants a) (Subtype.ext ?_)
    have hc := H.comm (p + 1)
    rw [dNext_eq H.hom (show (ComplexShape.up ℕ).Rel (p + 1) (p + 2) from rfl),
      prevD_eq H.hom (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl)] at hc
    have ha' : (J.d (p + 1) (p + 2)).hom (a : (J.X (p + 1)).V) = 0 := ha
    have hca := congrArg (fun f ↦ f.hom (a : (J.X (p + 1)).V)) hc
    simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.zero_f, add_zero, hom_sub,
      hom_add, sub_apply, add_apply,
      ConcreteCategory.comp_apply, ha', map_zero, zero_add, shiftedHom,
      CochainComplex.of_d] at hca
    rw [Functor.mapHomologicalComplex_obj_d, invariantsFunctor_map_hom, Submodule.coe_sub,
      ContIntertwiningMap.mapInvariants_apply, ContIntertwiningMap.mapInvariants_apply,
      ContIntertwiningMap.mapInvariants_apply, ContIntertwiningMap.mapInvariants_apply]
    exact hca

end Homotopy

end ResolutionContraction

section ResolutionContraction

variable [LocallyCompactSpace G] (X : TopRep.{max v w} k G)

/-- For the coinduced resolution contracted by evaluation at $`1`, the cohomology map is the
identity of $`H^n(G, X)`. -/
@[simp]
theorem cohomologyMap_resolutionContraction (n : ℕ) :
    (resolutionContraction X).cohomologyMap n = 𝟙 (continuousCohomology n X) := by
  rw [ResolutionContraction.cohomologyMap_def, comparison_resolutionContraction,
    CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]

/-- For the coinduced resolution contracted by evaluation at $`1`, the class of an invariant
cocycle is its class in continuous cohomology. -/
@[simp]
theorem cohomologyClass_resolutionContraction {n : ℕ}
    (z : ((resolution' X).X n).ρ.invariants)
    (hz : ((resolution' X).d n (n + 1)).hom (z : ((resolution' X).X n).V) = 0) :
    (resolutionContraction X).cohomologyClass z hz = X.cochainClass n z (Subtype.ext hz) := by
  rw [← ResolutionContraction.cohomologyMap_homologyπ _ z hz, cohomologyMap_resolutionContraction,
    ConcreteCategory.id_apply, cochainClass_def]

end ResolutionContraction

end TopRep
