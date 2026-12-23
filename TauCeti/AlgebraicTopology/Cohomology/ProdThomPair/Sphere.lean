/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomology of the Thom pair of a product bundle in degrees at least the rank

Let $`B` be a topological space and $`F` a real topological vector space of positive dimension
$`r = d + 1 \ge 1`, given with a continuous linear equivalence
$`e \colon F \simeq_{L[\mathbb{R}]} \mathbb{R}^{d+1}`. This file computes the singular cohomology,
with coefficients in any module $`M` over a commutative ring $`k`,
of the complement $`B \times (F \setminus \{0\})` of the zero section of the product bundle
$`B \times F \to B` in degrees $`n + d \ge r - 1`, and of its Thom pair
$`(B \times F, B \times (F \setminus \{0\}))` ({name}`TauCeti.prodThomPair`) in degrees
$`n + r \ge r`, for every base degree $`n`.

* $`B \times (F \setminus \{0\})` is homotopy equivalent to $`S^d \times B` by
  $`(b, x) \mapsto (e x / \|e x\|, b)` ({name}`TauCeti.prodThomPairPuncturedHomotopyEquiv`, in
  {module}`TauCeti.AlgebraicTopology.Singular.ProdThomPair`). Let
  $`\sigma \in H^d(B \times (F \setminus \{0\}); k)` be the pullback of the standard top class of
  $`H^d(S^d; k)` ({name}`TauCeti.singularCohomologyTopCatSphereTopClass`, in
  {module}`TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic`: the indicator of the positive pole
  for $`d = 0` and the generator for $`d \ge 1`) along the first component
  ({forward}`TauCeti.prodThomPairPuncturedClass`), and
  $`\pi \colon B \times (F \setminus \{0\}) \to B` the projection
  ({name}`TauCeti.prodThomPairPuncturedProj`). The unified decomposition of the cohomology of
  $`S^d \times B` ({name}`TopCat.singularCohomologySphereTopProdEquiv`, in
  {module}`TauCeti.AlgebraicTopology.Cohomology.Sphere.Product`) becomes
  $`H^{n+d}(B; M) \times H^n(B; M) \simeq H^{n+d}(B \times (F \setminus \{0\}); M)`,
  $`(b, c) \mapsto \pi^* b + \sigma \smile \pi^* c`
  ({forward}`TauCeti.prodThomPairPuncturedSingularCohomologyEquiv`).
* In the long exact sequence of the pair, the restriction from $`H^m(B \times F; M)` to
  $`H^m(B \times (F \setminus \{0\}); M)` is injective, since $`F` is contractible and the
  projection $`B \times (F \setminus \{0\}) \to B` has a section; its image is the classes
  $`\pi^* b`. So the connecting morphism $`\delta` identifies the classes $`\sigma \smile \pi^* c`
  with the whole relative cohomology in degree $`n + r`: $`c \mapsto \delta(\sigma \smile \pi^* c)`
  is a $`k`-linear equivalence
  $`H^n(B; M) \simeq H^{n+r}(B \times F, B \times (F \setminus \{0\}); M)` for every $`n`
  ({forward}`TauCeti.prodThomPairSingularCohomologySphereEquiv`). It sends the unit of $`H^0(B; k)`
  to $`\delta \sigma`
  ({forward}`TauCeti.prodThomPairSingularCohomologySphereEquiv_homologyπ_constSingularCocycle`).

This is the computation behind the product case of the Thom isomorphism in cohomology, which is then
extended by Mayer–Vietoris over unions of trivializing open sets. Below degree $`r` the relative
cohomology vanishes ({name}`TauCeti.isZero_singularCohomology_prodThomPair`), and in degree $`r`
alone, for every rank, {name}`TauCeti.prodThomPairSingularCohomologyEquiv` identifies
$`H^r(B \times F, B \times (F \setminus \{0\}))` with $`\operatorname{Hom}(H_0(B), M)`; both are in
{module}`TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic`. The homology counterpart for
every rank is {name}`TauCeti.prodThomPairSingularHomologyIso` in degrees $`n + r`, with
{name}`TauCeti.isZero_singularHomology_prodThomPair` below $`r`. In rank $`1`, where
$`F \setminus \{0\}` has two contractible components,
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Line")}`TauCeti.prodThomPairSingularCohomologyLineEquiv`
describes the same relative cohomology through the class of the positive side.

## Main definitions and results

* {forward}`TauCeti.prodThomPairPuncturedClass`: the class $`\sigma` pulled back from the sphere
  $`S^d`.
* {forward}`TauCeti.prodThomPairPuncturedSingularCohomologyEquiv`:
  $`H^{n+d}(B; M) \times H^n(B; M) \simeq H^{n+d}(B \times (F \setminus \{0\}); M)`,
  $`(b, c) \mapsto \pi^* b + \sigma \smile \pi^* c`.
* {forward}`TauCeti.prodThomPairSingularCohomologySphereEquiv`:
  $`H^n(B; M) \simeq H^{n+r}(B \times F, B \times (F \setminus \{0\}); M)`,
  $`c \mapsto \delta(\sigma \smile \pi^* c)`.

## References

* A. Hatcher, _Algebraic Topology_, Section 4.D, Theorem 4D.10 and its proof (the Thom
  isomorphism, first for a product bundle and then by Mayer–Vietoris), and Section 3.2 (the
  cohomology of a product with a sphere).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe w

namespace TauCeti

variable {k : Type w} [CommRing k] (M : ModuleCat.{w} k)

variable {B : Type w} [TopologicalSpace B]
  {F : Type w} [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] {d : ℕ}

/-- The homotopy equivalence {name}`TauCeti.prodThomPairPuncturedHomotopyEquiv`, as a morphism of
{name}`TopCat`. -/
private abbrev sphereProdMap (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (prodThomPair B F).snd ⟶ TopCat.sphere.{w} d ⊗ TopCat.of B :=
  TopCat.ofHom (prodThomPairPuncturedHomotopyEquiv B e).toFun

variable (k B) in
/-- The class of $`H^d(B \times (F \setminus \{0\}); k)` pulled back from $`H^d(S^d; k)`
({name}`TauCeti.singularCohomologyTopCatSphereTopClass`) along the radial projection
$`(b, x) \mapsto e x / \|e x\|`. -/
def prodThomPairPuncturedClass (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (prodThomPair B F).snd.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d :=
  TopCat.singularCohomologyMap
    (sphereProdMap e ≫ fst _ _) d
    (singularCohomologyTopCatSphereTopClass k d)

variable (k B) in
/-- The class {name}`TauCeti.prodThomPairPuncturedClass` is the pullback of the standard class of
$`H^d(S^d; k)` along the first component of {name}`TauCeti.prodThomPairPuncturedHomotopyEquiv`. -/
theorem prodThomPairPuncturedClass_def (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    prodThomPairPuncturedClass k B e =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (prodThomPairPuncturedHomotopyEquiv B e).toFun ≫ fst _ _) d
        (singularCohomologyTopCatSphereTopClass k d) :=
  (rfl)

/-- The composite of the homotopy equivalence {name}`TauCeti.prodThomPairPuncturedHomotopyEquiv`
with the projection onto {lean}`B` is the projection of the punctured product bundle. -/
private theorem sphereProdMap_snd (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    sphereProdMap e ≫ snd _ _ = prodThomPairPuncturedProj B F :=
  TopCat.ext fun p ↦ (prodThomPairPuncturedHomotopyEquiv_apply_snd e p).trans
    (prodThomPairPuncturedProj_apply F p).symm

/-- The homotopy equivalence {name}`TauCeti.prodThomPairPuncturedHomotopyEquiv` induces isomorphisms
on singular cohomology. -/
private instance isIso_singularCohomologyMap_sphereProdMap
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
      (sphereProdMap (B := B) e) n) :=
  (prodThomPairPuncturedHomotopyEquiv B e).isIso_singularCohomologyMap _ k M n

/-- The decomposition of the cohomology of the punctured product bundle in the degree
$`n + d`, transported from that of $`S^d \times B`. -/
private def puncturedEquivAux (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n : ℕ) :
    ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + d) ×
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) ≃ₗ[k]
      (prodThomPair B F).snd.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + d) :=
  (TopCat.singularCohomologySphereTopProdEquiv M (TopCat.of B) d n).symm.trans
    (asIso (TopCat.singularCohomologyMap (sphereProdMap e) (n + d))).toLinearEquiv

private theorem puncturedEquivAux_apply (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n : ℕ)
    (bc : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M (n + d) ×
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    puncturedEquivAux M e n bc =
      TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) (n + d) bc.1 +
        (prodThomPair B F).snd.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom
          d n (n + d) (add_comm d n) (prodThomPairPuncturedClass k B e)
          (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) n bc.2) := by
  rw [← sphereProdMap_snd e]
  simp only [puncturedEquivAux, LinearEquiv.trans_apply,
    TopCat.singularCohomologySphereTopProdEquiv_symm_apply,
    Iso.toLinearEquiv_apply, asIso_hom, map_add, prodThomPairPuncturedClass,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, TopCat.singularCup_naturality]

/-- The map $`(b, c) \mapsto \pi^* b + \sigma \smile \pi^* c` into the cohomology of the punctured
product bundle. -/
private def puncturedMap (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n m : ℕ)
    (h : n + d = m) :
    ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m ×
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) →ₗ[k]
      (prodThomPair B F).snd.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m :=
  LinearMap.coprod (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) m).hom
    ((prodThomPair B F).snd.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom
        d n m ((add_comm d n).trans h) (prodThomPairPuncturedClass k B e) ∘ₗ
      (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) n).hom)

private theorem puncturedMap_apply (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n m : ℕ)
    (h : n + d = m)
    (bc : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m ×
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    puncturedMap M e n m h bc =
      TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) m bc.1 +
        (prodThomPair B F).snd.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom
          d n m ((add_comm d n).trans h) (prodThomPairPuncturedClass k B e)
          (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) n bc.2) :=
  -- `puncturedMap` is this sum by definition.
  (rfl)

private theorem bijective_puncturedMap (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n m : ℕ)
    (h : n + d = m) :
    Function.Bijective (puncturedMap (B := B) M e n m h) := by
  subst h
  have heq : ⇑(puncturedEquivAux (B := B) M e n) = puncturedMap M e n _ rfl :=
    funext fun bc ↦
      (puncturedEquivAux_apply M e n bc).trans (puncturedMap_apply M e n _ rfl bc).symm
  exact heq ▸ (puncturedEquivAux M e n).bijective

variable (B) in
/-- *The cohomology of the punctured product bundle in degrees at least {lean}`d`.* For a continuous
linear equivalence $`e` : {lean}`F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))` and $`m = n + d`, every
class of $`H^m(B \times (F \setminus \{0\}); M)` is uniquely $`\pi^* b + \sigma \smile \pi^* c` with
$`b \in H^m(B; M)` and $`c \in H^n(B; M)`, where $`\pi` is the projection to {lean}`B` and $`\sigma`
is the class {name}`TauCeti.prodThomPairPuncturedClass`
({forward}`TauCeti.prodThomPairPuncturedSingularCohomologyEquiv_apply`). This is the decomposition
of the cohomology of $`S^d \times B`, transported along the homotopy equivalence
{name}`TauCeti.prodThomPairPuncturedHomotopyEquiv`. -/
def prodThomPairPuncturedSingularCohomologyEquiv (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (n m : ℕ) (h : n + d = m := by lia) :
    ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m ×
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) ≃ₗ[k]
      (prodThomPair B F).snd.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m :=
  LinearEquiv.ofBijective (puncturedMap M e n m h) (bijective_puncturedMap M e n m h)

/-- The decomposition {name}`TauCeti.prodThomPairPuncturedSingularCohomologyEquiv` sends $`(b, c)`
to $`\pi^* b + \sigma \smile \pi^* c`. -/
theorem prodThomPairPuncturedSingularCohomologyEquiv_apply
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n m : ℕ) (h : n + d = m)
    (bc : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m ×
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    prodThomPairPuncturedSingularCohomologyEquiv M B e n m h bc =
      TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) m bc.1 +
        (prodThomPair B F).snd.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom
          d n m ((add_comm d n).trans h) (prodThomPairPuncturedClass k B e)
          (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) n bc.2) :=
  puncturedMap_apply M e n m h bc

/-- The classes $`\pi^* b` of the decomposition
{name}`TauCeti.prodThomPairPuncturedSingularCohomologyEquiv` are the restrictions of the classes of
$`B \times F` pulled back from {lean}`B`. -/
private theorem prodThomPairPuncturedSingularCohomologyEquiv_apply_zero
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n m : ℕ) (h : n + d = m)
    (b : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m) :
    prodThomPairPuncturedSingularCohomologyEquiv M B e n m h (b, 0) =
      TopCat.singularCohomologyMap (prodThomPair B F).map _
        (TopCat.singularCohomologyMap (prodThomPairProj B F) _ b) := by
  rw [prodThomPairPuncturedSingularCohomologyEquiv_apply, map_zero, map_zero, add_zero,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, map_comp_prodThomPairProj]

variable (B) in
/-- *The cohomology of the Thom pair of a product bundle in degrees at least its rank.* Let
$`e` : {lean}`F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))` be a continuous linear equivalence, so
that {lean}`F` has dimension $`r = d + 1 \ge 1`. Then, for every base degree {lean}`n`
and $`m = n + r`, $`c \mapsto \delta(\sigma \smile \pi^* c)` is a {lean}`k`-linear equivalence
$`H^n(B; M) \simeq H^m(B \times F, B \times (F \setminus \{0\}); M)`, where
$`\pi \colon B \times (F \setminus \{0\}) \to B` is the projection,
$`\sigma \in H^{r-1}(B \times (F \setminus \{0\}); k)` is
{name}`TauCeti.prodThomPairPuncturedClass`, and $`\delta` is the connecting morphism of the pair
({forward}`TauCeti.prodThomPairSingularCohomologySphereEquiv_apply`). -/
def prodThomPairSingularCohomologySphereEquiv (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (n m : ℕ) (h : n + (d + 1) = m := by lia) :
    (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n ≃ₗ[k]
      (prodThomPair B F).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m :=
  LinearEquiv.ofBijective
    (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} k)) k M (d + n) m).hom ∘ₗ
      (prodThomPairPuncturedSingularCohomologyEquiv M B e n (d + n)).toLinearMap ∘ₗ
        LinearMap.inr k _ _) <| by
    have := e.toHomeomorph.contractibleSpace
    exact bijective_singularCohomologyδ_prodThomPair_comp_inr M
      (v := e.symm (EuclideanSpace.single 0 1)) (by simp) (d + n) m _
      (prodThomPairPuncturedSingularCohomologyEquiv M B e n (d + n))
      (prodThomPairPuncturedSingularCohomologyEquiv_apply_zero M e n _ (add_comm _ _))

/-- The equivalence {name}`TauCeti.prodThomPairSingularCohomologySphereEquiv` is
$`c \mapsto \delta (D (0, c))` for the decomposition $`D` of the cohomology of the punctured product
bundle. -/
private theorem prodThomPairSingularCohomologySphereEquiv_eq
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n m : ℕ) (h : n + (d + 1) = m)
    (c : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    prodThomPairSingularCohomologySphereEquiv M B e n m h c =
      ((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} k)) k M (d + n) m)
        ((prodThomPairPuncturedSingularCohomologyEquiv M B e n (d + n)) (0, c)) :=
  -- The equivalence is this composite by definition.
  (rfl)

/-- The equivalence {name}`TauCeti.prodThomPairSingularCohomologySphereEquiv` sends {lean}`c` to
$`\delta(\sigma \smile \pi^* c)`. -/
@[simp]
theorem prodThomPairSingularCohomologySphereEquiv_apply
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n m : ℕ) (h : n + (d + 1) = m)
    (c : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    prodThomPairSingularCohomologySphereEquiv M B e n m h c =
      ((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} k)) k M (d + n) m)
        ((prodThomPair B F).snd.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom
          d n (d + n) rfl (prodThomPairPuncturedClass k B e)
          (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) n c)) := by
  rw [prodThomPairSingularCohomologySphereEquiv_eq,
    prodThomPairPuncturedSingularCohomologyEquiv_apply, map_zero, zero_add]

/-- The equivalence {name}`TauCeti.prodThomPairSingularCohomologySphereEquiv` sends the unit
$`1 \in H^0(B; k)`, the class of the constant $`0`-cocycle, to $`\delta \sigma`, where $`\sigma` is
{name}`TauCeti.prodThomPairPuncturedClass`. -/
theorem prodThomPairSingularCohomologySphereEquiv_homologyπ_constSingularCocycle
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    (prodThomPairSingularCohomologySphereEquiv (𝟙_ (ModuleCat.{w} k)) B e 0 (d + 1))
        (((TopCat.of B).singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k
          (𝟙_ (ModuleCat.{w} k))).homologyπ 0
          ((TopCat.of B).constSingularCocycle k (𝟙 (𝟙_ (ModuleCat.{w} k))))) =
      ((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
        d (d + 1)) (prodThomPairPuncturedClass k B e) := by
  rw [prodThomPairSingularCohomologySphereEquiv_apply,
    TopCat.singularCohomologyMap_homologyπ_constSingularCocycle]
  exact congrArg
    ((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
      d (d + 1))
    (TopCat.singularCup_constSingularCocycle_right _ k (η := 𝟙 _)
      (by simp [unitors_inv_equal]) (by simp [unitors_equal]) rfl _)

/-! ### Naturality in the base -/

section Naturality

variable {B' : Type w} [TopologicalSpace B'] (g : C(B, B'))

/-- The class $`\sigma` of {name}`TauCeti.prodThomPairPuncturedClass` is natural in the base. -/
theorem singularCohomologyMap_snd_prodThomPairMap_prodThomPairPuncturedClass
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    TopCat.singularCohomologyMap (TopPair.Hom.snd (prodThomPairMap F g)) d
        (prodThomPairPuncturedClass k B' e) = prodThomPairPuncturedClass k B e := by
  have h : TopPair.Hom.snd (prodThomPairMap F g) ≫ sphereProdMap e ≫ fst _ _ =
      sphereProdMap e ≫ fst _ _ := by
    ext p
    apply ULift.ext
    apply Subtype.ext
    refine ((coe_prodThomPairPuncturedHomotopyEquiv_apply_fst e _).trans ?_).trans
      (coe_prodThomPairPuncturedHomotopyEquiv_apply_fst e p).symm
    exact congrArg (fun x : F ↦ ‖e x‖⁻¹ • e x)
      (congrArg Prod.snd (prodThomPairMap_snd_apply F g p))
  rw [prodThomPairPuncturedClass, prodThomPairPuncturedClass, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, h]

/-- The decomposition {name}`TauCeti.prodThomPairPuncturedSingularCohomologyEquiv` is natural in the
base: restricting $`\pi^* b + \sigma \smile \pi^* c` along the map induced by $`g : B \to B'` gives
$`\pi^* (g^* b) + \sigma \smile \pi^* (g^* c)`. -/
theorem prodThomPairPuncturedSingularCohomologyEquiv_naturality
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n m : ℕ) (h : n + d = m := by lia)
    (bc : (TopCat.of B').singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m ×
      (TopCat.of B').singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    TopCat.singularCohomologyMap (TopPair.Hom.snd (prodThomPairMap F g)) m
        (prodThomPairPuncturedSingularCohomologyEquiv M B' e n m h bc) =
      prodThomPairPuncturedSingularCohomologyEquiv M B e n m h
        (TopCat.singularCohomologyMap (TopCat.ofHom g) m bc.1,
          TopCat.singularCohomologyMap (TopCat.ofHom g) n bc.2) := by
  rw [prodThomPairPuncturedSingularCohomologyEquiv_apply,
    prodThomPairPuncturedSingularCohomologyEquiv_apply, map_add,
    ← TopCat.singularCup_naturality,
    singularCohomologyMap_snd_prodThomPairMap_prodThomPairPuncturedClass]
  simp only [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    snd_prodThomPairMap_comp_prodThomPairPuncturedProj]

/-- *Naturality of the cohomology of the Thom pair of a product bundle.* The equivalence
{name}`TauCeti.prodThomPairSingularCohomologySphereEquiv` commutes with the maps induced by a
continuous map $`g : B \to B'` of the bases. -/
theorem prodThomPairSingularCohomologySphereEquiv_naturality
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (n m : ℕ) (h : n + (d + 1) = m := by lia)
    (c : (TopCat.of B').singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    TopPair.singularCohomologyMap (prodThomPairMap F g) m
        (prodThomPairSingularCohomologySphereEquiv M B' e n m h c) =
      prodThomPairSingularCohomologySphereEquiv M B e n m h
        (TopCat.singularCohomologyMap (TopCat.ofHom g) n c) := by
  rw [prodThomPairSingularCohomologySphereEquiv_eq, prodThomPairSingularCohomologySphereEquiv_eq,
    ← ConcreteCategory.comp_apply,
    TopPair.singularCohomologyδ_naturality (prodThomPairMap F g) (d + n) m,
    ConcreteCategory.comp_apply,
    prodThomPairPuncturedSingularCohomologyEquiv_naturality M g e n _ (add_comm _ _), map_zero]

end Naturality

end TauCeti
