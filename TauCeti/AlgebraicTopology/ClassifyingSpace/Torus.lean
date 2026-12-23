/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
public import TauCeti.AlgebraicTopology.ClassifyingSpace.FirstHomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.Singular.Torus.Exterior
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.EilenbergMacLane
public import TauCeti.Topology.CWComplex.Classical.Circle
public import TauCeti.Topology.CWComplex.Classical.Product
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite tori and Milnor's classifying space

A finite product of additive circles of nonzero periods is homotopy equivalent to
{forward_lean (ns := TauCeti)}`classifyingSpace (ι → Multiplicative ℤ)`. The equivalence realizes
the winding-number identification {name}`AddCircle.piFundamentalGroupMulEquivZero`, so it compares
the geometric torus with Milnor's construction with the same choice of generators of the fundamental
group.

The equivalence need not preserve the base point. A specified path from its value at zero to the
classifying-space base point supplies the required basepoint change. In degree one this change is
invisible to homology: the comparison sends the class of the straight loop with winding vector $`n`
to the class of $`n` in the abelianization. Consequently it agrees with the existing computation
{forward_lean (ns := TauCeti)}`torusFirstHomologyEquiv` for every homology class. Composing with
{forward_lean (ns := TauCeti)}`classifyingSpaceFirstHomologyAddEquivGroupHomology` identifies a
straight loop with the corresponding cycle in Mathlib's first group homology.

In every degree, the equivalence identifies the singular homology of the torus with coefficients in
a commutative ring $`k` with the group homology of $`\mathbb{Z}^{\iota}` with trivial coefficients
$`k` ({forward}`TauCeti.torusSingularHomologyIsoGroupHomology`). The homology of the torus is the
exterior algebra on its first homology ({name}`TauCeti.torusExteriorPowerEquiv`), so the same holds
for the group homology of $`\mathbb{Z}^{\iota}`:
$`H_n(\mathbb{Z}^{\iota}, k) \simeq \bigwedge^n H_1(\mathbb{Z}^{\iota}, k)`
({forward}`TauCeti.groupHomologyPiMultiplicativeIntExteriorPowerEquiv`). In particular
$`H_n(\mathbb{Z}^{\iota}, k)` is a free $`k`-module of rank $`\binom{\operatorname{card} \iota}{n}`
({forward}`TauCeti.free_groupHomology_pi_multiplicative_int`,
{forward}`TauCeti.finrank_groupHomology_pi_multiplicative_int`), and it vanishes above degree
$`\operatorname{card} \iota` ({forward}`TauCeti.isZero_groupHomology_pi_multiplicative_int`).

The construction uses
{name (full := TauCeti.IsAspherical.exists_homotopyEquiv_classifyingSpace)}`IsAspherical.exists_homotopyEquiv_classifyingSpace`,
the finite CW type of circles and finite products, and the torus computations in
{module}`TauCeti.AlgebraicTopology.UniversalCover.Torus.EilenbergMacLane`.

## References

* A. Hatcher, _Algebraic Topology_, Section 1.B, Theorem 1B.8, and Theorem 2A.1; Section 3.C,
  the Pontryagin ring of a torus.
* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Section II.4, and Section V.6,
  the Pontryagin product and the homology of a free abelian group.
* J. Milnor, _Construction of universal bundles, II_, Ann. of Math. 63 (1956), 430--436.
-/

public section

noncomputable section

open scoped Topology Topology.Homotopy ContinuousMap
open FundamentalGroup CategoryTheory TauCeti.HurewiczOne

namespace TauCeti

section Comparison

universe u

variable {ι : Type u} [Finite ι] (p : ι → ℝ) (hp : ∀ i, p i ≠ 0)

private theorem exists_torusHomotopyEquivClassifyingSpace :
    ∃ (e : (∀ i, AddCircle (p i)) ≃ₕ classifyingSpace (ι → Multiplicative ℤ))
      (γ : Path (e.toFun 0) (classifyingSpaceBasepoint (ι → Multiplicative ℤ))),
      ∀ a, classifyingSpaceFundamentalGroupMulEquiv (ι → Multiplicative ℤ)
        (fundamentalGroupMulEquivOfPath γ (map e.toFun 0 a)) =
          AddCircle.piFundamentalGroupMulEquivZero hp a := by
  let (i : ι) : NeZero (p i) := ⟨hp i⟩
  exact (AddCircle.isAspherical_pi p 0).exists_homotopyEquiv_classifyingSpace
    (AddCircle.piFundamentalGroupMulEquivZero hp)

/-- A finite torus of nonzero periods is homotopy equivalent to Milnor's classifying space of
its integer winding vectors. The equivalence induces the winding-number identification of
fundamental groups, after basepoint change along {forward}`torusClassifyingSpaceBasepointPath`. -/
def torusHomotopyEquivClassifyingSpace :
    (∀ i, AddCircle (p i)) ≃ₕ classifyingSpace (ι → Multiplicative ℤ) :=
  (exists_torusHomotopyEquivClassifyingSpace p hp).choose

/-- The path making {name}`torusHomotopyEquivClassifyingSpace` compatible with the standard base
points and the winding-number identification of fundamental groups. -/
def torusClassifyingSpaceBasepointPath :
    Path ((torusHomotopyEquivClassifyingSpace p hp).toFun 0)
      (classifyingSpaceBasepoint (ι → Multiplicative ℤ)) :=
  (exists_torusHomotopyEquivClassifyingSpace p hp).choose_spec.choose

/-- The torus comparison induces the identity on integer winding vectors, using the existing
torus and classifying-space identifications of fundamental groups. -/
theorem classifyingSpaceFundamentalGroupMulEquiv_map_torusHomotopyEquivClassifyingSpace
    (a : FundamentalGroup (∀ i, AddCircle (p i)) 0) :
    classifyingSpaceFundamentalGroupMulEquiv (ι → Multiplicative ℤ)
      (fundamentalGroupMulEquivOfPath (torusClassifyingSpaceBasepointPath p hp)
        (map (torusHomotopyEquivClassifyingSpace p hp).toFun 0 a)) =
      AddCircle.piFundamentalGroupMulEquivZero hp a :=
  (exists_torusHomotopyEquivClassifyingSpace p hp).choose_spec.choose_spec a

end Comparison

variable {ι : Type} [Finite ι] (p : ι → ℝ) (hp : ∀ i, p i ≠ 0)

/-- On integral first homology, the comparison sends a straight torus loop to the
abelianization class of its winding vector. -/
-- Not a simp lemma: singularChainComplexFunctor_obj_map rewrites the chain map first.
theorem classifyingSpaceFirstHomologyAddEquiv_map_torusLoop (n : ι → ℤ) :
    classifyingSpaceFirstHomologyAddEquiv (ι → Multiplicative ℤ)
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom (torusHomotopyEquivClassifyingSpace p hp).toFun)) 1).hom
          (H₁AddEquivHomology ℤ _ (loopClass ℤ (torusLoop p n)))) =
      Additive.ofMul (Group.Abelianization.of (fun i ↦ Multiplicative.ofAdd (n i))) := by
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk,
    classifyingSpaceFirstHomologyAddEquiv_homologyMap_hurewiczHomologyAddEquiv _
      (torusClassifyingSpaceBasepointPath p hp),
    classifyingSpaceFundamentalGroupMulEquiv_map_torusHomotopyEquivClassifyingSpace,
    AddCircle.piFundamentalGroupMulEquivZero_torusLoop]

/-- The homology map of the torus comparison agrees with the existing winding-vector
calculation {name}`torusFirstHomologyEquiv` on every integral first homology class. -/
theorem classifyingSpaceFirstHomologyAddEquiv_map_torusHomotopyEquivClassifyingSpace
    (x : ((singularChains ℤ).obj (TopCat.of (∀ i, AddCircle (p i)))).homology 1) :
    classifyingSpaceFirstHomologyAddEquiv (ι → Multiplicative ℤ)
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom (torusHomotopyEquivClassifyingSpace p hp).toFun)) 1).hom x) =
      Additive.ofMul (Group.Abelianization.of
        (fun i ↦ Multiplicative.ofAdd (torusFirstHomologyEquiv p hp x i))) := by
  obtain ⟨n, rfl⟩ := (torusFirstHomologyEquiv p hp).symm.surjective x
  rw [torusFirstHomologyEquiv_symm_apply,
    classifyingSpaceFirstHomologyAddEquiv_map_torusLoop, torusFirstHomologyEquiv_loopClass]

/-- The topological comparison agrees with the algebraic first group homology calculation:
a straight torus loop of winding vector {lean}`n` maps to the class of the group-homology cycle
supported at {lean}`n` with coefficient one. -/
-- Not a simp lemma: singularChainComplexFunctor_obj_map rewrites the chain map first.
theorem classifyingSpaceFirstHomologyAddEquivGroupHomology_map_torusLoop (n : ι → ℤ) :
    classifyingSpaceFirstHomologyAddEquivGroupHomology (ι → Multiplicative ℤ)
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom (torusHomotopyEquivClassifyingSpace p hp).toFun)) 1).hom
          (H₁AddEquivHomology ℤ _ (loopClass ℤ (torusLoop p n)))) =
      groupHomology.H1π (Rep.trivial ℤ (ι → Multiplicative ℤ) ℤ)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℤ (ι → Multiplicative ℤ) ℤ)).inv
          (Finsupp.single (fun i ↦ Multiplicative.ofAdd (n i)) 1)) := by
  rw [classifyingSpaceFirstHomologyAddEquivGroupHomology_apply,
    classifyingSpaceFirstHomologyAddEquiv_map_torusLoop]
  exact groupHomology.H1AddEquivOfIsTrivial_symm_tmul
    (A := Rep.trivial ℤ (ι → Multiplicative ℤ) ℤ) _ 1

/-! ### Homology in every degree -/

section Homology

open MonoidalCategory Limits AlgebraicTopology

universe u

variable (k : Type u) [CommRing k] {ι : Type u} [Finite ι] (p : ι → ℝ) (hp : ∀ i, p i ≠ 0)

/-- *The homology of a torus is the group homology of $`\mathbb{Z}^{\iota}`.* For every commutative
ring {lean}`k`, the singular homology $`H_n(T^i; k)` of a finite torus of nonzero periods is
Mathlib's group homology $`H_n(\mathbb{Z}^{\iota}, k)` of the trivial representation: the map
induced by {name}`TauCeti.torusHomotopyEquivClassifyingSpace` followed by
{name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
def torusSingularHomologyIsoGroupHomology (n : ℕ) :
    ((singularChains k).obj (TopCat.of (∀ i, AddCircle (p i)))).homology n ≅
      groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) n :=
  (torusHomotopyEquivClassifyingSpace p hp).singularHomologyIso (ModuleCat.of k k) n ≪≫
    classifyingSpaceSingularHomologyIsoGroupHomology k (ι → Multiplicative ℤ) n

/-- The identification {name}`TauCeti.torusSingularHomologyIsoGroupHomology` is the map induced on
homology by {name}`TauCeti.torusHomotopyEquivClassifyingSpace`, followed by
{name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
theorem torusSingularHomologyIsoGroupHomology_hom (n : ℕ) :
    (torusSingularHomologyIsoGroupHomology k p hp n).hom =
      HomologicalComplex.homologyMap ((singularChains k).map
          (TopCat.ofHom (torusHomotopyEquivClassifyingSpace p hp).toFun)) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomology k (ι → Multiplicative ℤ) n).hom :=
  -- `Iso.trans_hom` does not rewrite here: the two isomorphisms are composed along a
  -- definitional equality of `singularHomologyFunctor` with the homology of `singularChains`.
  congrArg (· ≫ (classifyingSpaceSingularHomologyIsoGroupHomology k (ι → Multiplicative ℤ) n).hom)
    ((torusHomotopyEquivClassifyingSpace p hp).singularHomologyIso_hom (ModuleCat.of k k) n)

variable (ι)

/-- *The homology of the torus $`\iota \to S^1` is the group homology of $`\mathbb{Z}^{\iota}`*, for
the torus modelled on Mathlib's unit circle as in {name}`TauCeti.torusExteriorPowerEquiv`: the
homeomorphism of each factor with the circle {lean}`AddCircle (1 : ℝ)` of period $`1`
({name}`AddCircle.homeomorphCircle`), followed by
{name}`TauCeti.torusSingularHomologyIsoGroupHomology`. -/
def piCircleSingularHomologyIsoGroupHomology (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj
        (TopCat.of (ι → ULift.{u} Circle)) ≅
      groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) n :=
  ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).mapIso
      (TopCat.isoOfHomeo (Homeomorph.piCongrRight fun _ : ι ↦
        (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).trans
          Homeomorph.ulift.{u}.symm)).symm ≪≫
    torusSingularHomologyIsoGroupHomology k (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero) n

/-- The identification {name}`TauCeti.piCircleSingularHomologyIsoGroupHomology` is the map induced
on homology by the inverse of the factorwise homeomorphism with the circle of period $`1`, followed
by {name}`TauCeti.torusSingularHomologyIsoGroupHomology`. -/
theorem piCircleSingularHomologyIsoGroupHomology_hom (n : ℕ) :
    (piCircleSingularHomologyIsoGroupHomology k ι n).hom =
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
          (TopCat.ofHom (Homeomorph.piCongrRight fun _ : ι ↦
            (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).trans
              Homeomorph.ulift.{u}.symm).symm.toContinuousMap) ≫
        (torusSingularHomologyIsoGroupHomology k (fun _ : ι ↦ (1 : ℝ))
          (fun _ ↦ one_ne_zero) n).hom := by
  -- Unfold the unexposed definition; the composite then holds by `rfl`.
  rw [piCircleSingularHomologyIsoGroupHomology]
  rfl

/-- The inverse of {name}`TauCeti.piCircleSingularHomologyIsoGroupHomology` is the inverse of
{name}`TauCeti.torusSingularHomologyIsoGroupHomology`, followed by the map induced on homology by
the factorwise homeomorphism with the circle of period $`1`. -/
theorem piCircleSingularHomologyIsoGroupHomology_inv (n : ℕ) :
    (piCircleSingularHomologyIsoGroupHomology k ι n).inv =
      (torusSingularHomologyIsoGroupHomology k (fun _ : ι ↦ (1 : ℝ))
          (fun _ ↦ one_ne_zero) n).inv ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
          (TopCat.ofHom (Homeomorph.piCongrRight fun _ : ι ↦
            (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).trans
              Homeomorph.ulift.{u}.symm).toContinuousMap) := by
  -- Unfold the unexposed definition; the composite then holds by `rfl`.
  rw [piCircleSingularHomologyIsoGroupHomology]
  rfl

/-- *The group homology of $`\mathbb{Z}^{\iota}` is the exterior algebra on its first homology.* For
every commutative ring {lean}`k` and finite {lean}`ι`,
$`\bigwedge^n H_1(\mathbb{Z}^{\iota}, k) \simeq H_n(\mathbb{Z}^{\iota}, k)` with trivial
coefficients {lean}`k`. Under the identification of group homology with the homology of a torus
({name}`TauCeti.piCircleSingularHomologyIsoGroupHomology`), it is the Pontryagin product of the
torus {name}`TauCeti.torusExteriorPowerEquiv`, sending $`a_1 \land \cdots \land a_n` to
$`a_1 \cdots a_n` ({forward}`TauCeti.groupHomologyPiMultiplicativeIntExteriorPowerEquiv_ιMulti`). -/
def groupHomologyPiMultiplicativeIntExteriorPowerEquiv (n : ℕ) :
    ⋀[k]^n (groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) 1) ≃ₗ[k]
      groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) n :=
  let e := (piCircleSingularHomologyIsoGroupHomology k ι 1).toLinearEquiv.symm
  LinearEquiv.ofBijective (exteriorPower.map n e.toLinearMap)
      (exteriorPower.map_bijective e.bijective) ≪≫ₗ
    torusExteriorPowerEquiv k ι n ≪≫ₗ
    (piCircleSingularHomologyIsoGroupHomology k ι n).toLinearEquiv

/-- The equivalence {name}`TauCeti.groupHomologyPiMultiplicativeIntExteriorPowerEquiv` sends
$`a_1 \land \cdots \land a_n` to the class corresponding to the Pontryagin product, in the homology
of the torus $`\iota \to S^1`, of the classes corresponding to the $`a_i`. -/
@[simp]
theorem groupHomologyPiMultiplicativeIntExteriorPowerEquiv_ιMulti (n : ℕ)
    (v : Fin n → groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) 1) :
    groupHomologyPiMultiplicativeIntExteriorPowerEquiv k ι n (exteriorPower.ιMulti k n v) =
      (piCircleSingularHomologyIsoGroupHomology k ι n).hom.hom
        (TopCat.pontryaginMultilinear k (TopCat.of (ι → ULift.{u} Circle)) n
          ((piCircleSingularHomologyIsoGroupHomology k ι 1).inv.hom ∘ v)) := by
  simp [groupHomologyPiMultiplicativeIntExteriorPowerEquiv]

/-- *The group homology of $`\mathbb{Z}^{\iota}` is free*: for every commutative ring {lean}`k` and
finite {lean}`ι`, $`H_n(\mathbb{Z}^{\iota}, k)` with trivial coefficients {lean}`k` is a free
{lean}`k`-module, since it is the homology of a torus. -/
instance free_groupHomology_pi_multiplicative_int (n : ℕ) :
    Module.Free k (groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) n) :=
  .of_equiv (piCircleSingularHomologyIsoGroupHomology k ι n).toLinearEquiv

/-- For every commutative ring {lean}`k` and finite {lean}`ι`, $`H_n(\mathbb{Z}^{\iota}, k)` with
trivial coefficients {lean}`k` is a finitely generated {lean}`k`-module, since it is the homology of
a torus. -/
instance finite_groupHomology_pi_multiplicative_int (n : ℕ) :
    Module.Finite k (groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) n) := by
  rcases subsingleton_or_nontrivial k with hk | _
  · have := Module.subsingleton k (groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) n)
    infer_instance
  · exact .equiv (piCircleSingularHomologyIsoGroupHomology k ι n).toLinearEquiv

/-- *The rank of the group homology of $`\mathbb{Z}^{\iota}`*: over a nontrivial commutative ring
{lean}`k`, $`\operatorname{rank} H_n(\mathbb{Z}^{\iota}, k) = \binom{\operatorname{card} \iota}{n}`
with trivial coefficients {lean}`k`, as for the homology of a torus. -/
@[simp]
theorem finrank_groupHomology_pi_multiplicative_int [Nontrivial k] (n : ℕ) :
    Module.finrank k (groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) n) =
      (Nat.card ι).choose n := by
  rw [← (piCircleSingularHomologyIsoGroupHomology k ι n).toLinearEquiv.finrank_eq,
    finrank_singularHomology_pi_circle, ModuleCat.finrank_tensorUnit, mul_one]

variable {ι} in
/-- *The group homology of $`\mathbb{Z}^{\iota}` vanishes above degree
$`\operatorname{card} \iota`*, with trivial coefficients in any commutative ring {lean}`k`. -/
theorem isZero_groupHomology_pi_multiplicative_int {n : ℕ} (hn : Nat.card ι < n) :
    IsZero (groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) n) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · have := Module.subsingleton k (groupHomology (Rep.trivial k (ι → Multiplicative ℤ) k) n)
    exact ModuleCat.isZero_of_subsingleton _
  · have := (Module.finrank_eq_zero_iff_of_free k _).mp
      ((finrank_groupHomology_pi_multiplicative_int k ι n).trans (Nat.choose_eq_zero_of_lt hn))
    exact ModuleCat.isZero_of_subsingleton _

end Homology

end TauCeti
