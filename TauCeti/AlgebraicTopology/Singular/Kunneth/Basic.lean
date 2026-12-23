/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import TauCeti.Algebra.Homology.PrincipalIdealRing
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# The Künneth theorem for singular homology over a field and with projective homology

For topological spaces $`X` and $`Y` and coefficient objects $`R` and $`S`, the homology cross
products $`H_p(X; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y; R \otimes S)` with
$`p + q = n` ({name}`TopCat.singularHomologyCross`) assemble into the *Künneth map*

$`\bigoplus_{p + q = n} H_p(X; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y; R \otimes S)`,

whose source is the degree $`n` part of the tensor product of the graded objects $`H(X; R)` and
$`H(Y; S)`. It is the algebraic Künneth map {name}`HomologicalComplex.homologyKunneth` of the
singular chain complexes followed by the map induced by the shuffle map, and it is natural in both
spaces and in both coefficient objects. Since the shuffle map is a chain homotopy equivalence
(Eilenberg–Zilber), the Künneth map is an isomorphism exactly when the algebraic Künneth map of the
singular chain complexes is.

For modules $`M` and $`N` over a commutative ring $`k`, the algebraic Künneth map is an isomorphism
when the cycles of the singular chain complexes $`C(X; M)` and $`C(Y; N)` split off their terms and
their homology splits off their cycles
({name}`HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi`).
This gives the *Künneth theorem*: the cross product induces an isomorphism

$`\bigoplus_{p + q = n} H_p(X; M) \otimes H_q(Y; N) \cong H_n(X \times Y; M \otimes N)`.

The splitting hypotheses hold in two standard situations.

* For semisimple modules $`M` and $`N`, the singular chain modules $`C_n(X; M) = \bigoplus M` and
  $`C_n(Y; N) = \bigoplus N` are semisimple, so every submodule splits off. Over a commutative
  semisimple ring $`k`, for instance a field, every module is semisimple, and with $`M = N = k`,
  along the unitor $`k \otimes k \cong k`, this is the classical form
  $`\bigoplus_{p + q = n} H_p(X; k) \otimes H_q(Y; k) \cong H_n(X \times Y; k)`.
* When the cycles split off and the homology modules $`H_p(X; M)` and $`H_q(Y; N)` are projective,
  the projection of the cycles onto the homology splits
  ({forward}`TopCat.isIso_singularHomologyKunneth_of_projective`). With projective $`M` and $`N`,
  for instance $`M = N = k`, the singular chain modules are projective
  ({name}`SSet.projective_chainComplex_X`), and the cycles split off in two cases. Over a principal
  ideal domain the boundaries are submodules of the projective chain modules
  ({name}`HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing`). Over any commutative
  ring they split off once the homology is projective, by induction on the degree
  ({name}`ChainComplex.isSplitMono_iCycles_of_projective_homology`). So over any commutative ring
  the Künneth map is an isomorphism when the homology of $`X` and $`Y` is projective
  ({forward}`TopCat.isIso_singularHomologyKunneth_of_projective_homology`), for instance free, as
  for products of spheres.

Over any commutative ring, with projective coefficients, it follows that
$`H_n(X \times Y; M \otimes N)` is free whenever the homology modules of $`X` and $`Y` are, of rank
$`\sum_{p + q = n} \operatorname{rank} H_p(X; M) \cdot \operatorname{rank} H_q(Y; N)`, and of finite
rank when the factors have finite rank.

## Main definitions and results

* {forward}`TopCat.singularHomologyKunneth`: the Künneth map, characterized on summands by
  {forward}`TopCat.ι_singularHomologyKunneth`.
* {forward}`TopCat.singularHomologyKunneth_naturality` and
  {forward}`TopCat.singularHomologyKunneth_coefficient_naturality`: naturality in the spaces and in
  the coefficients.
* {forward}`TopCat.isIso_singularHomologyKunneth_iff`: the Künneth map is an isomorphism exactly
  when the algebraic Künneth map of the singular chain complexes is.
* {forward}`TopCat.singularHomologyKunnethIso`: the Künneth isomorphism when the cycles and the
  homology of the singular chain complexes split off, for instance for all coefficient modules over
  a field.
* {forward}`TopCat.isIso_singularHomologyKunneth_of_projective`: the Künneth theorem when the cycles
  split off and the homology is projective.
* {forward}`TopCat.isIso_singularHomologyKunneth_of_projective_homology`: the Künneth theorem over
  any commutative ring, for projective coefficients and projective homology.
* {forward}`TopCat.isSplitMono_singularHomologyKunneth`: the Künneth map is a split monomorphism
  when the cycles split off, for instance over a principal ideal domain.
* {forward}`TopCat.singularHomologyKunnethUnitIso`: its form
  $`\bigoplus H_p(X; k) \otimes H_q(Y; k) \cong H_n(X \times Y; k)` with coefficients in the ring
  itself.
* {forward}`TopCat.eq_top_of_forall_singularHomologyCross_mem`: when the Künneth map is onto, a
  submodule of $`H_n(X \times Y; k)` containing every cross product is everything.
* {forward}`TopCat.isZero_singularHomology_tensor`: over a commutative semisimple ring, a product of
  spaces with vanishing positive-degree homology has vanishing positive-degree homology.
* {forward}`TopCat.free_singularHomology_tensor`, {forward}`TopCat.rank_singularHomology_tensor` and
  {forward}`TopCat.finrank_singularHomology_tensor`: the homology of a product of spaces with free
  homology, over any commutative ring; {forward}`TopCat.free_singularHomology_tensor_unit` is the
  freeness with coefficients in the ring itself.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B, the Künneth formula.
* C. Weibel, _An Introduction to Homological Algebra_, Section 3.6, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

universe w v u

namespace TopCat

section General

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

section Kunneth

variable (X Y : TopCat.{w}) (R S : C) (n : ℕ)
  [∀ p, PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj X).chainComplex R).homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- *The Künneth map*
$`\bigoplus_{p + q = n} H_p(X; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y; R \otimes S)`,
whose restriction to the summand $`H_p(X; R) \otimes H_q(Y; S)` is the homology cross product
{name}`TopCat.singularHomologyCross`. -/
def singularHomologyKunneth :
    GradedObject.Monoidal.tensorObj (fun p ↦ ((singularHomologyFunctor C p).obj R).obj X)
        (fun q ↦ ((singularHomologyFunctor C q).obj S).obj Y) n ⟶
      ((singularHomologyFunctor C n).obj (R ⊗ S)).obj (X ⊗ Y) :=
  homologyKunneth ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S) n ≫
    homologyMap (shuffle X Y R S) n

/-- The Künneth map is the algebraic Künneth map of the singular chain complexes followed by the
map induced by the shuffle map. -/
lemma singularHomologyKunneth_def :
    singularHomologyKunneth X Y R S n =
      homologyKunneth ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S) n ≫
        homologyMap (shuffle X Y R S) n :=
  (rfl)

/-- The Künneth map restricts to the homology cross product on each summand. -/
@[reassoc (attr := simp)]
lemma ι_singularHomologyKunneth (p q : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ ((singularHomologyFunctor C p).obj R).obj X)
        (fun q ↦ ((singularHomologyFunctor C q).obj S).obj Y) p q n h ≫
      singularHomologyKunneth X Y R S n = singularHomologyCross X Y R S p q n h :=
  (ι_homologyKunneth_assoc ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S) n p q h
    _).trans (singularHomologyCross_def X Y R S p q n h).symm

/-- *The Künneth map under Eilenberg–Zilber*: following the Künneth map by the map induced by
the Alexander–Whitney map gives the algebraic Künneth map of the singular chain complexes. -/
@[simp, reassoc]
lemma singularHomologyKunneth_comp_homologyMap_alexanderWhitney :
    singularHomologyKunneth X Y R S n ≫ homologyMap (alexanderWhitney X Y R S) n =
      homologyKunneth ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S) n := by
  -- The shuffle map followed by the Alexander–Whitney map is homotopic to the identity.
  have h : homologyMap (shuffle X Y R S) n ≫ homologyMap (alexanderWhitney X Y R S) n = 𝟙 _ := by
    rw [← homologyMap_comp, (shuffleAlexanderWhitneyHomotopy X Y R S).homologyMap_eq,
      homologyMap_id]
  -- `Hₙ(X × Y; R ⊗ S)` is by definition the homology of the singular chain complex, so the
  -- Künneth map followed by the Alexander–Whitney map is the algebraic Künneth map.
  exact (Category.assoc _ _ _).trans ((homologyKunneth _ _ n ≫= h).trans (Category.comp_id _))

/-- The Künneth map is an isomorphism exactly when the algebraic Künneth map of the singular
chain complexes is, since the shuffle map is a chain homotopy equivalence. -/
theorem isIso_singularHomologyKunneth_iff :
    IsIso (singularHomologyKunneth X Y R S n) ↔
      IsIso (homologyKunneth ((toSSet.obj X).chainComplex R)
        ((toSSet.obj Y).chainComplex S) n) := by
  have : IsIso (homologyMap (shuffle X Y R S) n) := by
    rw [← eilenbergZilberHomotopyEquiv_inv]
    exact ((eilenbergZilberHomotopyEquiv X Y R S).symm.toHomologyIso n).isIso_hom
  -- `Hₙ(X × Y; R ⊗ S)` is by definition the homology of the singular chain complex, so the
  -- Künneth map is the algebraic one followed by this isomorphism.
  exact isIso_comp_right_iff (homologyKunneth _ _ n) (homologyMap (shuffle X Y R S) n)

end Kunneth

section Naturality

/-- *Naturality of the Künneth map* in both spaces. -/
@[reassoc]
lemma singularHomologyKunneth_naturality {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    (R S : C) (n : ℕ)
    [∀ p, PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X).chainComplex R).homology p))]
    [∀ q, PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
    [∀ q, PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    [∀ p, PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X').chainComplex R).homology p))]
    [∀ q, PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y').chainComplex S).cycles q))]
    [∀ q, PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y').chainComplex S).X ((ComplexShape.down ℕ).prev q)))] :
    GradedObject.Monoidal.tensorHom (fun p ↦ ((singularHomologyFunctor C p).obj R).map f)
          (fun q ↦ ((singularHomologyFunctor C q).obj S).map g) n ≫
        singularHomologyKunneth X' Y' R S n =
      singularHomologyKunneth X Y R S n ≫
        ((singularHomologyFunctor C n).obj (R ⊗ S)).map (f ⊗ₘ g) := by
  ext p q h
  simp [singularHomologyCross_naturality]

/-- *Naturality of the Künneth map* in both coefficient objects. -/
@[reassoc]
lemma singularHomologyKunneth_coefficient_naturality (X Y : TopCat.{w}) {R S R' S' : C}
    (φ : R ⟶ R') (ψ : S ⟶ S') (n : ℕ)
    [∀ p, PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X).chainComplex R).homology p))]
    [∀ q, PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
    [∀ q, PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    [∀ p, PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X).chainComplex R').homology p))]
    [∀ q, PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S').cycles q))]
    [∀ q, PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S').X ((ComplexShape.down ℕ).prev q)))] :
    GradedObject.Monoidal.tensorHom (fun p ↦ ((singularHomologyFunctor C p).map φ).app X)
          (fun q ↦ ((singularHomologyFunctor C q).map ψ).app Y) n ≫
        singularHomologyKunneth X Y R' S' n =
      singularHomologyKunneth X Y R S n ≫
        ((singularHomologyFunctor C n).map (φ ⊗ₘ ψ)).app (X ⊗ Y) := by
  ext p q h
  simp [singularHomologyCross_coefficient_naturality]

end Naturality

end General

section Split

variable {k : Type w} [CommRing k]

section

variable (X Y : TopCat.{w}) (M N : ModuleCat.{w} k)
  [∀ p, IsSplitMono (((toSSet.obj X).chainComplex M).iCycles p)]
  [∀ p, IsSplitEpi (((toSSet.obj X).chainComplex M).homologyπ p)]
  [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex N).iCycles q)]
  [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex N).homologyπ q)]

/-- *The Künneth theorem for split singular chains*: if the cycles of the singular chain complexes
$`C(X; M)` and $`C(Y; N)` split off their terms and their homology splits off their cycles, the
Künneth map
$`\bigoplus_{p + q = n} H_p(X; M) \otimes H_q(Y; N) \longrightarrow H_n(X \times Y; M \otimes N)` is
an isomorphism. This holds for semisimple modules {lean}`M` and {lean}`N` over a commutative ring
{lean}`k`, for instance any modules over a field, since the singular chain modules are then
semisimple. -/
instance isIso_singularHomologyKunneth (n : ℕ) : IsIso (singularHomologyKunneth X Y M N n) :=
  (isIso_singularHomologyKunneth_iff X Y M N n).mpr inferInstance

/-- *The Künneth isomorphism*
$`\bigoplus_{p + q = n} H_p(X; M) \otimes H_q(Y; N) \cong H_n(X \times Y; M \otimes N)`, induced by
the homology cross product, when the cycles of the singular chain complexes split off their terms
and their homology splits off their cycles; for instance for semisimple modules {lean}`M` and
{lean}`N` over a commutative ring, such as any modules over a field. -/
def singularHomologyKunnethIso (n : ℕ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ ((singularHomologyFunctor _ p).obj M).obj X)
        (fun q ↦ ((singularHomologyFunctor _ q).obj N).obj Y) n ≅
      ((singularHomologyFunctor _ n).obj (M ⊗ N)).obj (X ⊗ Y) :=
  asIso (singularHomologyKunneth X Y M N n)

@[simp]
lemma singularHomologyKunnethIso_hom (n : ℕ) :
    (singularHomologyKunnethIso X Y M N n).hom = singularHomologyKunneth X Y M N n :=
  (rfl)

end

/-- *The Künneth map is a split monomorphism* when the cycles of the singular chain complexes
$`C(X; M)` and $`C(Y; N)` split off their terms; for instance for projective modules {lean}`M` and
{lean}`N` over a principal ideal domain, where these hypotheses are found by instance search
({name}`HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing`). The retraction depends on
chosen splittings of the cycles and need not be natural in {name}`X` and {lean}`Y`. -/
theorem isSplitMono_singularHomologyKunneth (X Y : TopCat.{w}) (M N : ModuleCat.{w} k)
    [∀ p, IsSplitMono (((toSSet.obj X).chainComplex M).iCycles p)]
    [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex N).iCycles q)] (n : ℕ) :
    IsSplitMono (singularHomologyKunneth X Y M N n) := by
  obtain ⟨⟨r, hr⟩⟩ := (isSplitMono_homologyKunneth ((toSSet.obj X).chainComplex M)
    ((toSSet.obj Y).chainComplex N) n).exists_splitMono
  -- the Alexander–Whitney map turns the Künneth map into the algebraic one, which splits
  exact .mk' ⟨homologyMap (alexanderWhitney X Y M N) n ≫ r,
    (singularHomologyKunneth_comp_homologyMap_alexanderWhitney_assoc X Y M N n r).trans hr⟩

/-- *The Künneth theorem with projective homology*: if the cycles of the singular chain complexes
$`C(X; M)` and $`C(Y; N)` split off their terms and the singular homology modules $`H_p(X; M)` and
$`H_q(Y; N)` are all projective, the Künneth map
$`\bigoplus_{p + q = n} H_p(X; M) \otimes H_q(Y; N) \longrightarrow H_n(X \times Y; M \otimes N)` is
an isomorphism. Over a principal ideal domain, with projective {lean}`M` and {lean}`N`, the
{name}`IsSplitMono` hypotheses on the cycles are found by instance search
({name}`HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing`). -/
theorem isIso_singularHomologyKunneth_of_projective (X Y : TopCat.{w}) (M N : ModuleCat.{w} k)
    [∀ p, IsSplitMono (((toSSet.obj X).chainComplex M).iCycles p)]
    [hX : ∀ p, Projective (((singularHomologyFunctor _ p).obj M).obj X)]
    [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex N).iCycles q)]
    [hY : ∀ q, Projective (((singularHomologyFunctor _ q).obj N).obj Y)] (n : ℕ) :
    IsIso (singularHomologyKunneth X Y M N n) :=
  -- `Hₚ(X; M)` is by definition the homology of the singular chain complex `C(X; M)`.
  have (p : ℕ) : Projective (((toSSet.obj X).chainComplex M).homology p) := hX p
  have (q : ℕ) : Projective (((toSSet.obj Y).chainComplex N).homology q) := hY q
  inferInstance

/-- *The Künneth theorem with projective homology over any commutative ring*: for projective
coefficient modules {lean}`M` and {lean}`N`, if the singular homology modules $`H_p(X; M)` and
$`H_q(Y; N)` are all projective, the Künneth map
$`\bigoplus_{p + q = n} H_p(X; M) \otimes H_q(Y; N) \longrightarrow H_n(X \times Y; M \otimes N)` is
an isomorphism. The singular chain modules are then projective, and so are their cycles, which split
off ({name}`ChainComplex.isSplitMono_iCycles_of_projective_homology`). -/
theorem isIso_singularHomologyKunneth_of_projective_homology (X Y : TopCat.{w})
    (M N : ModuleCat.{w} k) [Module.Projective k M] [Module.Projective k N]
    [hX : ∀ p, Projective (((singularHomologyFunctor (ModuleCat.{w} k) p).obj M).obj X)]
    [hY : ∀ q, Projective (((singularHomologyFunctor (ModuleCat.{w} k) q).obj N).obj Y)]
    (n : ℕ) :
    IsIso (singularHomologyKunneth X Y M N n) :=
  -- `Hₚ(X; M)` is by definition the homology of the singular chain complex `C(X; M)`.
  have (p : ℕ) : Projective (((toSSet.obj X).chainComplex M).homology p) := hX p
  have (q : ℕ) : Projective (((toSSet.obj Y).chainComplex N).homology q) := hY q
  have := ChainComplex.isSplitMono_iCycles_of_projective_homology ((toSSet.obj X).chainComplex M)
  have := ChainComplex.isSplitMono_iCycles_of_projective_homology ((toSSet.obj Y).chainComplex N)
  isIso_singularHomologyKunneth_of_projective X Y M N n

variable [IsSemisimpleRing k]

/-- *The Künneth isomorphism with coefficients in the ring*:
$`\bigoplus_{p + q = n} H_p(X; k) \otimes H_q(Y; k) \cong H_n(X \times Y; k)` over a commutative
semisimple ring {lean}`k`, for instance a field. It is the Künneth isomorphism for $`M = N = k`
followed by the map induced by the unitor $`k \otimes k \cong k`. -/
def singularHomologyKunnethUnitIso (X Y : TopCat.{w}) (n : ℕ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
        (fun q ↦ ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{w} k))).obj Y) n ≅
      ((singularHomologyFunctor _ n).obj (𝟙_ (ModuleCat.{w} k))).obj (X ⊗ Y) :=
  singularHomologyKunnethIso X Y _ _ n ≪≫
    ((singularHomologyFunctor _ n).mapIso (λ_ (𝟙_ (ModuleCat.{w} k)))).app (X ⊗ Y)

/-- On the summand $`H_p(X; k) \otimes H_q(Y; k)`, the Künneth isomorphism with coefficients in the
ring is the homology cross product followed by the map induced by the unitor $`k \otimes k \cong k`.
-/
@[reassoc (attr := simp)]
lemma ι_singularHomologyKunnethUnitIso_hom (X Y : TopCat.{w}) (p q n : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj
        (fun p ↦ ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
        (fun q ↦ ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{w} k))).obj Y) p q n h ≫
      (singularHomologyKunnethUnitIso X Y n).hom =
    singularHomologyCross X Y _ _ p q n h ≫
      ((singularHomologyFunctor _ n).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (X ⊗ Y) := by
  simp [singularHomologyKunnethUnitIso]

/-- *A product of acyclic spaces is acyclic.* Over a commutative semisimple ring {lean}`k`, for
instance a field, if {name}`X` and {lean}`Y` have vanishing singular homology with coefficients in
{lean}`k` in every positive degree, then so does $`X \times Y`: in positive total degree, every
summand $`H_p(X; k) \otimes H_q(Y; k)` of the Künneth isomorphism has a factor of positive degree.
-/
theorem isZero_singularHomology_tensor (X Y : TopCat.{w})
    (hX : ∀ p, IsZero (((singularHomologyFunctor _ (p + 1)).obj (𝟙_ (ModuleCat.{w} k))).obj X))
    (hY : ∀ q, IsZero (((singularHomologyFunctor _ (q + 1)).obj (𝟙_ (ModuleCat.{w} k))).obj Y))
    (n : ℕ) :
    IsZero (((singularHomologyFunctor _ (n + 1)).obj (𝟙_ (ModuleCat.{w} k))).obj (X ⊗ Y)) := by
  refine IsZero.of_iso ?_ (singularHomologyKunnethUnitIso X Y (n + 1)).symm
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ IsZero.eq_of_src ?_ _ _
  -- One of the two degrees is positive, and tensoring with a zero object gives a zero object.
  rcases p with _ | p
  · obtain rfl : q = n + 1 := by omega
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id,
      (hY n).eq_of_src (𝟙 _) 0, MonoidalPreadditive.whiskerLeft_zero]
  · rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight,
      (hX p).eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight]

end Split

section Free

variable {k : Type w} [CommRing k]
  (X Y : TopCat.{w}) (M N : ModuleCat.{w} k) [Module.Projective k M] [Module.Projective k N]
  [∀ p, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj M).obj X)]
  [∀ q, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj N).obj Y)]

/-- When the homology of {name}`X` and {lean}`Y` is free, the Künneth map identifies
$`H_n(X \times Y; M \otimes N)` with the direct sum of the $`H_p(X; M) \otimes H_q(Y; N)` with
$`p + q = n`. -/
private def singularHomologyKunnethDirectSumIso (n : ℕ) :
    ModuleCat.of k (DirectSum ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n}) fun i ↦
      TensorProduct k (((singularHomologyFunctor (ModuleCat.{w} k) i.val.1).obj M).obj X)
        (((singularHomologyFunctor (ModuleCat.{w} k) i.val.2).obj N).obj Y)) ≅
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (M ⊗ N)).obj (X ⊗ Y) :=
  -- The source of the Künneth map is by definition the coproduct of the summands.
  (ModuleCat.coprodIsoDirectSum fun i : ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n}) ↦
    ((singularHomologyFunctor (ModuleCat.{w} k) i.val.1).obj M).obj X ⊗
      ((singularHomologyFunctor (ModuleCat.{w} k) i.val.2).obj N).obj Y).symm ≪≫
    -- `TopCat.isIso_singularHomologyKunneth_of_projective_homology` is a theorem rather than an
    -- instance, so it is supplied to `asIso` explicitly.
    @asIso _ _ _ _ (singularHomologyKunneth X Y M N n)
      (isIso_singularHomologyKunneth_of_projective_homology X Y M N n)

/-- With projective coefficients, the singular homology of a product of spaces with free homology
is free. -/
instance free_singularHomology_tensor (n : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (M ⊗ N)).obj (X ⊗ Y)) :=
  .of_equiv (singularHomologyKunnethDirectSumIso X Y M N n).toLinearEquiv

/-- *The ranks of the homology of a product.* Over a nontrivial commutative ring, with projective
coefficients, if {name}`X` and {lean}`Y` have free homology, then
$`\operatorname{rank} H_n(X \times Y; M \otimes N) = \sum_{p + q = n} \operatorname{rank} H_p(X; M) \cdot \operatorname{rank} H_q(Y; N)`,
by the Künneth theorem. Unlike {forward}`TopCat.finrank_singularHomology_tensor`, no finiteness is
assumed. -/
theorem rank_singularHomology_tensor [Nontrivial k] (n : ℕ) :
    Module.rank k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (M ⊗ N)).obj (X ⊗ Y)) =
      ∑ x ∈ Finset.antidiagonal n,
        Module.rank k (((singularHomologyFunctor (ModuleCat.{w} k) x.1).obj M).obj X) *
          Module.rank k (((singularHomologyFunctor (ModuleCat.{w} k) x.2).obj N).obj Y) :=
  have := isIso_singularHomologyKunneth_of_projective_homology X Y M N n
  (asIso (singularHomologyKunneth X Y M N n)).toLinearEquiv.rank_eq.symm.trans
    (GradedObject.Monoidal.rank_tensorObj _ _ n)

variable [∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj M).obj X)]
  [∀ q, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj N).obj Y)]

/-- With projective coefficients, the singular homology of a product of spaces with free homology
of finite rank has finite rank. -/
instance finite_singularHomology_tensor (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (M ⊗ N)).obj (X ⊗ Y)) :=
  have : Finite ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n}) :=
    (Finset.antidiagonal n).finite_toSet.subset fun x hx ↦ by simpa using hx
  .equiv (singularHomologyKunnethDirectSumIso X Y M N n).toLinearEquiv

/-- *The ranks of the homology of a product.* Over a nontrivial commutative ring, with projective
coefficients, if {name}`X` and {lean}`Y` have free homology of finite rank, then
$`\operatorname{rank} H_n(X \times Y; M \otimes N) = \sum_{p + q = n} \operatorname{rank} H_p(X; M) \cdot \operatorname{rank} H_q(Y; N)`,
by the Künneth theorem. -/
theorem finrank_singularHomology_tensor [Nontrivial k] (n : ℕ) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (M ⊗ N)).obj (X ⊗ Y)) =
      ∑ x ∈ Finset.antidiagonal n,
        Module.finrank k (((singularHomologyFunctor (ModuleCat.{w} k) x.1).obj M).obj X) *
          Module.finrank k (((singularHomologyFunctor (ModuleCat.{w} k) x.2).obj N).obj Y) :=
  have := isIso_singularHomologyKunneth_of_projective_homology X Y M N n
  (asIso (singularHomologyKunneth X Y M N n)).toLinearEquiv.finrank_eq.symm.trans
    (GradedObject.Monoidal.finrank_tensorObj _ _ n)

end Free

section FreeUnit

variable {k : Type w} [CommRing k] (X Y : TopCat.{w})
  [∀ p, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
    (ModuleCat.of k k)).obj X)]
  [∀ q, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj
    (ModuleCat.of k k)).obj Y)]

/-- With coefficients in the ring itself, the singular homology of a product of spaces with free
homology is free: this is {name}`TopCat.free_singularHomology_tensor` read through the unitor
$`k \otimes k \cong k`. -/
instance free_singularHomology_tensor_unit (n : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj
      (X ⊗ Y)) :=
  .of_equiv (((singularHomologyFunctor (ModuleCat.{w} k) n).mapIso
    (λ_ (ModuleCat.of k k))).app (X ⊗ Y)).toLinearEquiv

end FreeUnit

section Span

open TensorProduct

variable {k : Type w} [CommRing k]

/-- *Cross products span the homology of a product when the Künneth map is onto*: with coefficients
in a commutative ring {lean}`k`, if the Künneth map
$`\bigoplus_{p + q = n} H_p(X; k) \otimes H_q(Y; k) \longrightarrow H_n(X \times Y; k \otimes k)` is
an epimorphism, a submodule of $`H_n(X \times Y; k)` containing every cross product $`a \times b`,
read through the unitor $`k \otimes k \cong k`, is everything. This is how surjectivity onto the
homology of a product is reduced to cross products. -/
theorem eq_top_of_forall_singularHomologyCross_mem (X Y : TopCat.{w}) (n : ℕ)
    [Epi (singularHomologyKunneth X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) n)]
    (S : Submodule k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (𝟙_ (ModuleCat.{w} k))).obj (X ⊗ Y)))
    (hS : ∀ p q (h : p + q = n)
      (a : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
      (b : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ (ModuleCat.{w} k))).obj Y),
      ((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app
        (X ⊗ Y) (singularHomologyCross (C := ModuleCat.{w} k) X Y (𝟙_ _) (𝟙_ _) p q n h
          (a ⊗ₜ b)) ∈ S) :
    S = ⊤ := by
  -- the Künneth map followed by the unitor `k ⊗ k ≅ k` is an epimorphism
  let K := singularHomologyKunneth X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) n ≫
    ((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app
      (X ⊗ Y)
  have : Epi K := inferInstance
  -- the quotient by `S` kills every cross product, hence the image of `K`, which is everything
  let Q : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj
      (X ⊗ Y) ⟶ ModuleCat.of k (_ ⧸ S) := ModuleCat.ofHom S.mkQ
  have hQ : K ≫ Q = 0 := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    simp only [K, Category.assoc]
    rw [ι_singularHomologyKunneth_assoc, comp_zero]
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
      Q]
    exact (Submodule.Quotient.mk_eq_zero _).2 (hS p q h a b)
  have hQ0 : Q = 0 := (cancel_epi K).1 (hQ.trans comp_zero.symm)
  refine eq_top_iff.2 fun y _ ↦ ?_
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  exact congrArg (fun φ ↦ φ.hom y) hQ0

end Span

end TopCat
