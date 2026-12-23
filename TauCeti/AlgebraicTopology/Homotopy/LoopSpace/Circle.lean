/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Topology.Circle.FreeLoop
public import TauCeti.Topology.PathSpace.Moore.Comparison.FreeLoop
import scripts.DocRoles

set_option doc.verso true

/-!
# The singular homology of the free loop space of the circle

The free loop space $`\mathcal{L}S^1 = C(S^1, S^1)` is homotopy equivalent to
$`\mathbb{Z} \times S^1`, a loop going to its degree and its value at $`1`
({name}`Circle.freeLoopHomotopyEquiv`). So its singular homology is a coproduct, indexed by the
degree, of copies of the homology of the circle. The summand of degree $`m` is included by the map
$`z \mapsto (w \mapsto z \cdot w^m)` from the circle into the component of degree $`m`
({forward}`Circle.isColimitCofanSingularHomologyFreeLoop`). This holds for coefficients in any
abelian category in which coproducts indexed by $`\mathbb{Z}` are exact.

Consequently $`H_n(\mathcal{L}S^1; R)` is a coproduct of copies of $`R`, one for each integer, in
degrees $`0` and $`1`, and vanishes in degrees $`n \ge 2`. For coefficients in a module $`M` over a
ring $`k` this is $`H_n(\mathcal{L}S^1; M) \simeq (\mathbb{Z} \to_0 M)` for $`n \le 1`; for $`M = k`
this is the free $`k`-module on $`\mathbb{Z}`, the underlying module of the group algebra
$`k[\mathbb{Z}]` (no multiplication on homology is constructed). The coproduct description also
holds for the free Moore loop space $`\operatorname{MooreFreeLoopSpace}(S^1)`, which is homotopy
equivalent to $`C(S^1, S^1)` ({name}`TauCeti.MooreFreeLoopSpace.homotopyEquivCircleMap`), as
{forward}`Circle.singularHomologyMooreFreeLoopIso`.

## Main results

* {forward}`Circle.isColimitCofanSingularHomologyFreeLoop`: $`H_n(\mathcal{L}S^1; R)` is the
  coproduct over $`m : \mathbb{Z}` of $`H_n(S^1; R)`, along the inclusions of the components of
  degree $`m`.
* {forward}`Circle.singularHomologyFreeLoopIso`: the resulting isomorphism
  $`H_n(\mathcal{L}S^1; R) \cong \coprod_{\mathbb{Z}} H_n(S^1; R)`, and
  {forward}`Circle.singularHomologyMooreFreeLoopIso` for the Moore model.
* {forward}`Circle.singularHomologyZeroFreeLoopIso`,
  {forward}`Circle.singularHomologyOneFreeLoopIso`:
  $`H_0(\mathcal{L}S^1; R) \cong \coprod_{\mathbb{Z}} R` and
  $`H_1(\mathcal{L}S^1; R) \cong \coprod_{\mathbb{Z}} R`, through the augmentation and the
  isomorphism $`H_1(S^1; R) \cong R` on each component.
* {forward}`Circle.isZero_singularHomology_freeLoop`: $`H_n(\mathcal{L}S^1; R) = 0` for $`n \ge 2`.
* {forward}`Circle.singularHomologyZeroFreeLoopLinearEquiv`,
  {forward}`Circle.singularHomologyOneFreeLoopLinearEquiv`:
  $`H_0(\mathcal{L}S^1; M) \simeq_{k} (\mathbb{Z} \to_0 M)` and
  $`H_1(\mathcal{L}S^1; M) \simeq_{k} (\mathbb{Z} \to_0 M)`.
* {forward}`Circle.map_ofCircleMap_singularHomologyMooreFreeLoopIso_hom`: the Moore isomorphism
  restricts to {forward}`Circle.singularHomologyFreeLoopIso` along
  {name}`TauCeti.MooreFreeLoopSpace.ofCircleMap`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4, where $`SH_*(T^*S^1)` is compared with
  $`H_*(\mathcal{L}S^1)`.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §2.1 and Proposition 1.30.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti

universe u v w

namespace Circle

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete ℤ) C] (R : C)

/-- *The homology of the free loop space of the circle.* With coefficients in an abelian category in
which coproducts indexed by $`\mathbb{Z}` are exact, $`H_n(C(S^1, S^1); R)` is the coproduct over
$`m : \mathbb{Z}` of copies of $`H_n(S^1; R)`, the copy of index $`m` being included along the map
$`z \mapsto (w \mapsto z \cdot w^m)` into the component of degree $`m`. -/
def isColimitCofanSingularHomologyFreeLoop (n : ℕ) :
    IsColimit (Cofan.mk (((singularHomologyFunctor C n).obj R).obj (TopCat.of C(Circle, Circle)))
      (fun m : ℤ ↦ ((singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (freeLoopComponentInclusion m)))) :=
  (isColimitCofanSingularHomology (fun _ : ℤ ↦ TopCat.of Circle) C R n).ofIsoColimit
    (Cofan.ext (sigmaFreeLoopHomotopyEquiv.singularHomologyIso R n) fun m ↦ by
      rw [cofan_mk_inj, cofan_mk_inj, ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
        ← Functor.map_comp]
      congr 1
      ext z w
      simp)

/-- The homology of the free loop space of the circle is the coproduct over the degree of copies
of the homology of the circle. -/
def singularHomologyFreeLoopIso (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).obj (TopCat.of C(Circle, Circle)) ≅
      ∐ fun _ : ℤ ↦ ((singularHomologyFunctor C n).obj R).obj (TopCat.of Circle) :=
  (isColimitCofanSingularHomologyFreeLoop R n).coconePointUniqueUpToIso (colimit.isColimit _)

/-- The inclusion of the component of degree {lean}`m` followed by
{name}`Circle.singularHomologyFreeLoopIso` is the inclusion of the summand of index {lean}`m`. -/
@[reassoc (attr := simp)]
theorem map_freeLoopComponentInclusion_singularHomologyFreeLoopIso_hom (n : ℕ) (m : ℤ) :
    ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (freeLoopComponentInclusion m)) ≫
      (singularHomologyFreeLoopIso R n).hom =
        Sigma.ι (fun _ : ℤ ↦ ((singularHomologyFunctor C n).obj R).obj (TopCat.of Circle)) m :=
  (isColimitCofanSingularHomologyFreeLoop R n).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit _) ⟨m⟩

/-- The inverse of {name}`Circle.singularHomologyFreeLoopIso` sends the summand of index {lean}`m`
to the component of degree {lean}`m`. -/
@[reassoc (attr := simp)]
theorem ι_singularHomologyFreeLoopIso_inv (n : ℕ) (m : ℤ) :
    Sigma.ι (fun _ : ℤ ↦ ((singularHomologyFunctor C n).obj R).obj (TopCat.of Circle)) m ≫
      (singularHomologyFreeLoopIso R n).inv =
        ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (freeLoopComponentInclusion m)) :=
  (Iso.comp_inv_eq _).2 (map_freeLoopComponentInclusion_singularHomologyFreeLoopIso_hom R n m).symm

/-- The homology of the free Moore loop space of the circle is the coproduct over the degree of
copies of the homology of the circle. -/
def singularHomologyMooreFreeLoopIso (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).obj (TopCat.of (MooreFreeLoopSpace Circle)) ≅
      ∐ fun _ : ℤ ↦ ((singularHomologyFunctor C n).obj R).obj (TopCat.of Circle) :=
  (MooreFreeLoopSpace.homotopyEquivCircleMap Circle).singularHomologyIso R n ≪≫
    singularHomologyFreeLoopIso R n

/-- Reading circle maps as Moore loops, followed by {name}`Circle.singularHomologyMooreFreeLoopIso`,
is {name}`Circle.singularHomologyFreeLoopIso`. -/
@[reassoc (attr := simp)]
theorem map_ofCircleMap_singularHomologyMooreFreeLoopIso_hom (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom MooreFreeLoopSpace.ofCircleMap) ≫
      (singularHomologyMooreFreeLoopIso R n).hom = (singularHomologyFreeLoopIso R n).hom := by
  have h : (MooreFreeLoopSpace.homotopyEquivCircleMap Circle).toFun.comp
      MooreFreeLoopSpace.ofCircleMap = ContinuousMap.id _ :=
    ContinuousMap.ext fun f ↦ by simp [MooreFreeLoopSpace.homotopyEquivCircleMap_apply,
      MooreFreeLoopSpace.toCircleMap_ofCircleMap]
  rw [singularHomologyMooreFreeLoopIso, Iso.trans_hom,
    ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, ← Functor.map_comp_assoc,
    ← TopCat.ofHom_comp, h, TopCat.ofHom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The inverse of {name}`Circle.singularHomologyMooreFreeLoopIso` sends the summand of index
{lean}`m` to the Moore loops $`z \mapsto (w \mapsto z \cdot w^m)` of degree {lean}`m`. -/
@[reassoc (attr := simp)]
theorem ι_singularHomologyMooreFreeLoopIso_inv (n : ℕ) (m : ℤ) :
    Sigma.ι (fun _ : ℤ ↦ ((singularHomologyFunctor C n).obj R).obj (TopCat.of Circle)) m ≫
      (singularHomologyMooreFreeLoopIso R n).inv =
        ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom (freeLoopComponentInclusion m)) ≫
          ((singularHomologyFunctor C n).obj R).map
            (TopCat.ofHom MooreFreeLoopSpace.ofCircleMap) := by
  rw [Iso.comp_inv_eq, Category.assoc, map_ofCircleMap_singularHomologyMooreFreeLoopIso_hom,
    map_freeLoopComponentInclusion_singularHomologyFreeLoopIso_hom]

/-- $`H_0(\mathcal{L}S^1; R)` is a coproduct of copies of {lean}`R`, one for each degree. -/
def singularHomologyZeroFreeLoopIso :
    ((singularHomologyFunctor C 0).obj R).obj (TopCat.of C(Circle, Circle)) ≅ ∐ fun _ : ℤ ↦ R :=
  singularHomologyFreeLoopIso R 0 ≪≫
    Sigma.mapIso fun _ ↦ asIso ((TopCat.of Circle).singularHomology₀ε R)

/-- On the component of degree {lean}`m`, the isomorphism
{name}`Circle.singularHomologyZeroFreeLoopIso` is the augmentation of the circle into the summand of
index {lean}`m`. -/
@[reassoc (attr := simp)]
theorem map_freeLoopComponentInclusion_singularHomologyZeroFreeLoopIso_hom (m : ℤ) :
    ((singularHomologyFunctor C 0).obj R).map (TopCat.ofHom (freeLoopComponentInclusion m)) ≫
      (singularHomologyZeroFreeLoopIso R).hom =
        (TopCat.of Circle).singularHomology₀ε R ≫ Sigma.ι (fun _ : ℤ ↦ R) m := by
  simp [singularHomologyZeroFreeLoopIso]

/-- The inverse of {name}`Circle.singularHomologyZeroFreeLoopIso` sends the summand of index
{lean}`m` to the component of degree {lean}`m`, through the inverse of the augmentation of the
circle. -/
@[reassoc (attr := simp)]
theorem ι_singularHomologyZeroFreeLoopIso_inv (m : ℤ) :
    Sigma.ι (fun _ : ℤ ↦ R) m ≫ (singularHomologyZeroFreeLoopIso R).inv =
      inv ((TopCat.of Circle).singularHomology₀ε R) ≫
        ((singularHomologyFunctor C 0).obj R).map
          (TopCat.ofHom (freeLoopComponentInclusion m)) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    map_freeLoopComponentInclusion_singularHomologyZeroFreeLoopIso_hom, IsIso.inv_hom_id_assoc]

/-- $`H_1(\mathcal{L}S^1; R)` is a coproduct of copies of {lean}`R`, one for each degree. -/
def singularHomologyOneFreeLoopIso :
    ((singularHomologyFunctor C 1).obj R).obj (TopCat.of C(Circle, Circle)) ≅ ∐ fun _ : ℤ ↦ R :=
  singularHomologyFreeLoopIso R 1 ≪≫ Sigma.mapIso fun _ ↦ singularHomologyOneIso R

/-- On the component of degree {lean}`m`, the isomorphism
{name}`Circle.singularHomologyOneFreeLoopIso` is {name}`Circle.singularHomologyOneIso` into the
summand of index {lean}`m`. -/
@[reassoc (attr := simp)]
theorem map_freeLoopComponentInclusion_singularHomologyOneFreeLoopIso_hom (m : ℤ) :
    ((singularHomologyFunctor C 1).obj R).map (TopCat.ofHom (freeLoopComponentInclusion m)) ≫
      (singularHomologyOneFreeLoopIso R).hom =
        (singularHomologyOneIso R).hom ≫ Sigma.ι (fun _ : ℤ ↦ R) m := by
  simp [singularHomologyOneFreeLoopIso]

/-- The inverse of {name}`Circle.singularHomologyOneFreeLoopIso` sends the summand of index
{lean}`m` to the component of degree {lean}`m`, through the inverse of
{name}`Circle.singularHomologyOneIso`. -/
@[reassoc (attr := simp)]
theorem ι_singularHomologyOneFreeLoopIso_inv (m : ℤ) :
    Sigma.ι (fun _ : ℤ ↦ R) m ≫ (singularHomologyOneFreeLoopIso R).inv =
      (singularHomologyOneIso R).inv ≫
        ((singularHomologyFunctor C 1).obj R).map
          (TopCat.ofHom (freeLoopComponentInclusion m)) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    map_freeLoopComponentInclusion_singularHomologyOneFreeLoopIso_hom, Iso.inv_hom_id_assoc]

/-- The homology of the free loop space of the circle vanishes in degrees at least two. -/
theorem isZero_singularHomology_freeLoop {n : ℕ} (hn : 2 ≤ n) :
    IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of C(Circle, Circle))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (isColimitCofanSingularHomologyFreeLoop R (j + 2)).isZero_pt
    (Functor.isZero _ fun _ ↦ (isZero_singularHomologyFunctor_topCatSphere_of_ne R
      (n := 1) (q := j + 1) (by omega)).of_iso
        (((singularHomologyFunctor C (j + 2)).obj R).mapIso sphereOneIsoCircleUnlifted).symm)

section ModuleCat

variable {k : Type u} [Ring k] (M : ModuleCat.{w} k)

/-- $`H_0(\mathcal{L}S^1; M)` is the module {lean}`ℤ →₀ M` of finitely supported families indexed by
the degree; for $`M = k` this is the free {lean}`k`-module {lean}`ℤ →₀ k`, the underlying module of
the group algebra $`k[\mathbb{Z}]`. -/
def singularHomologyZeroFreeLoopLinearEquiv :
    ((singularHomologyFunctor (ModuleCat.{w} k) 0).obj M).obj (TopCat.of C(Circle, Circle)) ≃ₗ[k]
      (ℤ →₀ M) :=
  (singularHomologyZeroFreeLoopIso M).toLinearEquiv.trans (M.coprodLinearEquivFinsupp ℤ)

/-- $`H_1(\mathcal{L}S^1; M)` is the module {lean}`ℤ →₀ M` of finitely supported families indexed by
the degree; for $`M = k` this is the free {lean}`k`-module {lean}`ℤ →₀ k`, the underlying module of
the group algebra $`k[\mathbb{Z}]`. -/
def singularHomologyOneFreeLoopLinearEquiv :
    ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj M).obj (TopCat.of C(Circle, Circle)) ≃ₗ[k]
      (ℤ →₀ M) :=
  (singularHomologyOneFreeLoopIso M).toLinearEquiv.trans (M.coprodLinearEquivFinsupp ℤ)

/-- On the component of degree {lean}`m`, {name}`Circle.singularHomologyZeroFreeLoopLinearEquiv`
sends a class to its augmentation placed at {lean}`m`. -/
@[simp]
theorem singularHomologyZeroFreeLoopLinearEquiv_map (m : ℤ)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) 0).obj M).obj (TopCat.of Circle)) :
    singularHomologyZeroFreeLoopLinearEquiv M
        (((singularHomologyFunctor (ModuleCat.{w} k) 0).obj M).map
          (TopCat.ofHom (freeLoopComponentInclusion m)) x) =
      Finsupp.single m ((TopCat.of Circle).singularHomology₀ε M x) := by
  rw [singularHomologyZeroFreeLoopLinearEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, map_freeLoopComponentInclusion_singularHomologyZeroFreeLoopIso_hom,
    ModuleCat.comp_apply, ModuleCat.coprodLinearEquivFinsupp_ι_apply]

/-- On the component of degree {lean}`m`, {name}`Circle.singularHomologyOneFreeLoopLinearEquiv`
sends a class to its image under {name}`Circle.singularHomologyOneIso` placed at {lean}`m`. -/
@[simp]
theorem singularHomologyOneFreeLoopLinearEquiv_map (m : ℤ)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj M).obj (TopCat.of Circle)) :
    singularHomologyOneFreeLoopLinearEquiv M
        (((singularHomologyFunctor (ModuleCat.{w} k) 1).obj M).map
          (TopCat.ofHom (freeLoopComponentInclusion m)) x) =
      Finsupp.single m ((singularHomologyOneIso M).hom x) := by
  rw [singularHomologyOneFreeLoopLinearEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, map_freeLoopComponentInclusion_singularHomologyOneFreeLoopIso_hom,
    ModuleCat.comp_apply, ModuleCat.coprodLinearEquivFinsupp_ι_apply]

/-- The inverse of {name}`Circle.singularHomologyZeroFreeLoopLinearEquiv` sends {lean}`x` placed at
{lean}`m` to the class in the component of degree {lean}`m` with augmentation {lean}`x`. -/
@[simp]
theorem singularHomologyZeroFreeLoopLinearEquiv_symm_single (m : ℤ) (x : M) :
    (singularHomologyZeroFreeLoopLinearEquiv M).symm (Finsupp.single m x) =
      ((singularHomologyFunctor (ModuleCat.{w} k) 0).obj M).map
        (TopCat.ofHom (freeLoopComponentInclusion m))
          (inv ((TopCat.of Circle).singularHomology₀ε M) x) := by
  rw [LinearEquiv.symm_apply_eq, singularHomologyZeroFreeLoopLinearEquiv_map,
    ← ModuleCat.comp_apply, IsIso.inv_hom_id, ModuleCat.id_apply]

/-- The inverse of {name}`Circle.singularHomologyOneFreeLoopLinearEquiv` sends {lean}`x` placed at
{lean}`m` to the image of {lean}`(Circle.singularHomologyOneIso M).inv x` in the component of degree
{lean}`m`. -/
@[simp]
theorem singularHomologyOneFreeLoopLinearEquiv_symm_single (m : ℤ) (x : M) :
    (singularHomologyOneFreeLoopLinearEquiv M).symm (Finsupp.single m x) =
      ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj M).map
        (TopCat.ofHom (freeLoopComponentInclusion m)) ((singularHomologyOneIso M).inv x) := by
  rw [LinearEquiv.symm_apply_eq, singularHomologyOneFreeLoopLinearEquiv_map, Iso.inv_hom_id_apply]

end ModuleCat

end Circle
