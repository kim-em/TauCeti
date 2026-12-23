/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.QuasiIso
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Independence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Transport
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.MooreReplacement
-- The coefficient complex is a graded cochain complex and the fibration comparison a graded
-- cochain map followed by the cubical identification; the proofs of this file compare cochain maps
-- built on that description, which stays hidden from consumers.
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients
import all TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# Brown's theorem in homology

Let $`p : E \to B` be a continuous map, $`b` a point of $`B` and $`M` a Brown model at $`b`
({name}`TauCeti.BrownModel`). Its fibration comparison
({name}`TauCeti.BrownModel.fibrationComparison`)

$`\Psi : C_*(F'_b) \otimes_{C_*(\Omega_b B)} K_m \to C_*(E')`,
$`\sigma \otimes x \mapsto \operatorname{append}_*(\sigma \times g(x))`,

goes from the twisted complex of $`M` with coefficients in the DG local system $`C_*(F'_b)` of $`p`
({name}`TauCeti.fibrationLocalSystem`) to the chains on the total space $`E'` of the Moore-path
replacement of $`p`. As a cochain map ({name}`TauCeti.BrownModel.fibrationComparisonCochainMap`) it
is a quasi-isomorphism exactly when every relative cycle is a relative boundary, the element-wise
form in which Brown's theorem is proved
({forward}`TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap_iff`). So when $`B` contains a
CW complex $`C` containing the path component of $`b` and the end points of $`E'`, it is a
quasi-isomorphism ({forward}`TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap`).

Followed by the projection $`E' \to E`, a homotopy inverse of the inclusion
({name}`TauCeti.MooreReplacement.homotopyEquiv`), the comparison becomes a cochain map to the chains
on $`E` itself ({forward}`TauCeti.BrownModel.projFibrationComparisonCochainMap`). Both forms are
natural in maps $`h : E \to E''` over $`B`: on coefficients $`h` acts through the map of DG local
systems {name}`TauCeti.fibrationLocalSystemMap`, and on chains by push-forward, along the induced
map {name}`TauCeti.MooreReplacement.mapOver` applied to $`h` and the proof $`hh` that $`h` lies over
$`B` of replacements
({forward}`TauCeti.BrownModel.coefficientCochainComplexMap_comp_fibrationComparisonCochainMap`) or
along $`h` itself
({forward}`TauCeti.BrownModel.coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap`).
Applied to the inclusion $`E \to E'`, it factors the comparison of $`p` through that of the endpoint
map $`E' \to B` ({forward}`TauCeti.BrownModel.projFibrationComparisonCochainMap_eq_comp_endpoint`).
In homology it gives the fibration theorem of Barraud, Damian, Humilière and Oancea for a Brown
model,

$`H^{-n}(C_*(F'_b) \otimes_{C_*(\Omega_b B)} K_m) \cong H_n(E)`

({forward}`TauCeti.BrownModel.fibrationHomologyIso`) whenever this comparison is a
quasi-isomorphism, for instance over a CW base, with the homology of the chains on $`E` in degree
$`n` on the right, natural in maps over $`B`
({forward}`TauCeti.BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom`):
the map of DG local systems induced by $`h` corresponds to the map $`h_*` of total spaces. The
right-hand side is cubical singular homology, which {name}`TauCeti.singularCubicalHomologyIso`
identifies with singular homology. No fibration hypothesis on $`p` is needed.

When $`p` has a transitive Moore lifting function $`\Phi`, transport $`C_*(F'_b) \to C_*(F)_\Phi`
onto the chains on the fibre $`F = p^{-1}(b)` is a quasi-isomorphism of DG local systems
({name}`TauCeti.isQuasiIso_transportLocalSystemHom`), and the twisted complex of a Brown model,
being semi-free, carries it to a quasi-isomorphism. So the homology of $`B` with coefficients in
$`C_*(F)_\Phi` is the homology of $`E` too ({forward}`TauCeti.BrownModel.liftingHomologyIso`).

## Main definitions

* {forward}`TauCeti.BrownModel.projFibrationComparisonCochainMap`: the fibration comparison followed
  by the projection $`E' \to E`, as a cochain map to the reindexed normalized cubical chains of
  $`E`.
* {forward}`TauCeti.BrownModel.fibrationHomologyIso`: when the comparison to the chains on $`E` is a
  quasi-isomorphism, the isomorphism from the homology of $`B` with coefficients in $`C_*(F'_b)`,
  computed by $`M`, to the homology of $`E`.
* {forward}`TauCeti.BrownModel.liftingHomologyIso`: the same with coefficients in $`C_*(F)_\Phi`,
  for a transitive lifting function $`\Phi`.

## Main results

* {forward}`TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap_iff`: the fibration comparison
  is a quasi-isomorphism exactly when every relative cycle is a relative boundary.
* {forward}`TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap`,
  {forward}`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`: for a CW base, both
  comparisons are quasi-isomorphisms.
* {forward}`TauCeti.BrownModel.coefficientCochainComplexMap_comp_fibrationComparisonCochainMap`:
  naturality of the fibration comparison in maps over $`B`.
* {forward}`TauCeti.BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom`:
  naturality of the homology isomorphism in maps over $`B`.

## References

* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set Topology Topology.RelCWComplex

namespace TauCeti

open MooreReplacement

namespace BrownModel

universe u

section Comparison

variable {E E'' B : Type u} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  {b : B} {H : Type*} {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}

/-- *The fibration comparison is a quasi-isomorphism exactly when Brown's theorem holds on
elements*: the cochain map {name}`TauCeti.BrownModel.fibrationComparisonCochainMap` is a
quasi-isomorphism exactly when every relative cycle $`(u, w)` of the fibration comparison, with
$`D u = 0` and $`\Psi u = \partial w`, is a relative boundary $`(D u', \Psi u' + \partial w')`. -/
theorem quasiIso_fibrationComparisonCochainMap_iff (M : BrownModel B b H R P ind) (p : C(E, B)) :
    QuasiIso (M.fibrationComparisonCochainMap p) ↔
      ∀ u w, M.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0 →
        M.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R w →
        ∃ u' w', M.cocycle.coefficientDifferential
            (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
          M.fibrationComparison p u' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' = w :=
  -- The coefficient complex is a graded cochain complex only up to unfolding, which `rw` does
  -- not see through; the term-mode `Iff.trans` elaborates up to definitional unfolding.
  (quasiIso_iff_comp_right _ _).trans (quasiIso_gradedCochainComplexHom_iff_forall_exists _ _ _)

/-- The fibration comparison followed by the push-forward along the projection $`E' \to E` raises no
degree. -/
private theorem isHomogeneous_proj_fibrationComparison (M : BrownModel B b H R P ind)
    (p : C(E, B)) :
    LinearMap.IsHomogeneous
      (cubicalChainModuleLinearMap (G := H) (G' := H) R (proj p) ∘ₗ M.fibrationComparison p)
      (rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) ind)
      (cubicalChainModuleGrading E H R) 0 := by
  simpa only [add_zero] using
    (cubicalChainModuleLinearMap_isHomogeneous (proj p)).comp
      (M.isHomogeneous_fibrationComparison p)

/-- The fibration comparison followed by the push-forward along the projection $`E' \to E`, as a
cochain map to the graded cochain complex of the cubical chain module of {lean}`E`. -/
private def projFibrationComparisonGradedHom (M : BrownModel B b H R P ind) (p : C(E, B)) :
    M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) ⟶
      cubicalChainModuleCochainComplex E H R :=
  gradedCochainComplexHom (cubicalChainModuleLinearMap (G := H) (G' := H) R (proj p) ∘ₗ
      M.fibrationComparison p) (isHomogeneous_proj_fibrationComparison M p)
      (fun _ f ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, cubicalChainModuleDifferential_linearMap,
          M.fibrationComparison_coefficientDifferential])

/-- *The fibration comparison to the chains on {lean}`E`*: the fibration comparison of a Brown model
{lean}`M`, from the twisted complex of {lean}`M` with coefficients in the DG local system
$`C_*(F'_b)` of {lean}`p`, followed by the push-forward along the projection $`E' \to E` from the
total space of the Moore-path replacement of {lean}`p`, as a cochain map to the normalized cubical
chain complex of {lean}`E` reindexed as a cochain complex in nonpositive degrees. -/
def projFibrationComparisonCochainMap (M : BrownModel B b H R P ind) (p : C(E, B)) :
    M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).extend
        ComplexShape.embeddingDownNat :=
  projFibrationComparisonGradedHom M p ≫ (cubicalChainModuleCochainComplexIso E H R).hom

/-- The cochain map {name}`TauCeti.BrownModel.projFibrationComparisonCochainMap` sends a coefficient
vector of total degree $`-n` to the push-forward along $`E' \to E` of its image under the fibration
comparison, a chain of dimension {lean}`n`. -/
theorem projFibrationComparisonCochainMap_f_apply (M : BrownModel B b H R P ind) (p : C(E, B))
    {n : ℕ} {i : ℤ} (h : ComplexShape.embeddingDownNat.f n = i)
    (x : (M.cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).X i) :
    cubicalChainModuleLof E H R n
      ((((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendXIso
        ComplexShape.embeddingDownNat h).hom
          (((M.projFibrationComparisonCochainMap p).f i).hom x)) =
      cubicalChainModuleLinearMap R (proj p)
        (M.fibrationComparison p (M.cocycle.coefficientCochainComplexXEquiv _ i x)) :=
  (cubicalChainModuleCochainComplexIso_hom_f_apply h _).trans
    (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ i x)

/-- The cochain map {name}`TauCeti.BrownModel.projFibrationComparisonCochainMap` is the fibration
comparison to the chains on $`E'` followed by the map of chain complexes induced by the projection
$`E' \to E`. -/
theorem fibrationComparisonCochainMap_comp_extendMap (M : BrownModel B b H R P ind)
    (p : C(E, B)) :
    M.fibrationComparisonCochainMap p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj p)))
          ComplexShape.embeddingDownNat =
      M.projFibrationComparisonCochainMap p := by
  -- Move the projection across the cubical identification, then compose the graded cochain maps.
  -- The graded cochain complexes only appear after unfolding, which `rw` does not see through.
  have hproj := cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom
    (G := H) (G' := H) (R := R) (proj p)
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hproj.symm).trans <|
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (gradedCochainComplexHom_comp _ _ _ _ _ _).symm)

/-- *Naturality of the fibration comparison in maps over {lean}`B`.* Let $`h : E \to E''` be a map
over {lean}`B`, from {lean}`p` to {lean}`p''`. The comparison of {lean}`p''` on the coefficients
pushed forward along the induced map of DG local systems {name}`TauCeti.fibrationLocalSystemMap` is
the comparison of {lean}`p` followed by the map of chain complexes induced by the map
{lean}`TauCeti.MooreReplacement.mapOver h hh` of the total spaces of the Moore-path replacements. -/
theorem coefficientCochainComplexMap_comp_fibrationComparisonCochainMap
    (M : BrownModel B b H R P ind) {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E''))
    (hh : p''.comp h = p) :
    M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh) ≫
        M.fibrationComparisonCochainMap p'' =
      M.fibrationComparisonCochainMap p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (mapOver h hh)))
          ComplexShape.embeddingDownNat := by
  have key : M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh) ≫
      gradedCochainComplexHom (M.fibrationComparison p'') (M.isHomogeneous_fibrationComparison p'')
        (fun _ f ↦ (M.fibrationComparison_coefficientDifferential p'' f).symm) =
        gradedCochainComplexHom (M.fibrationComparison p) (M.isHomogeneous_fibrationComparison p)
            (fun _ f ↦ (M.fibrationComparison_coefficientDifferential p f).symm) ≫
          cubicalChainModuleCochainComplexHom (G := H) (G' := H) R (mapOver h hh) := by
    -- Both sides are graded cochain maps of composite linear maps, which agree by the
    -- naturality of the comparison on elements.
    refine (gradedCochainComplexHom_comp _ _ _ _ _ _).symm.trans (Eq.trans ?_
      (gradedCochainComplexHom_comp _ _ _ _ _ _))
    congr 1
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [← M.fibrationComparison_mapRange h hh u]
    congr 1
    ext x : 1
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      LinearMap.restrictScalars_apply]
    exact fibrationLocalSystemMap_apply R h hh (u x)
  exact ((reassoc_of% key) _).trans ((congrArg (_ ≫ ·)
    (cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom _)).trans
      (Category.assoc _ _ _).symm)

/-- *Naturality of the fibration comparison to the chains on {lean}`E` in maps over {lean}`B`.* Let
$`h : E \to E''` be a map over {lean}`B`, from {lean}`p` to {lean}`p''`. The comparison of
{lean}`p''` on the coefficients pushed forward along the induced map of DG local systems
{name}`TauCeti.fibrationLocalSystemMap` is the comparison of {lean}`p` followed by the map of chain
complexes induced by {lean}`h`. -/
theorem coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap
    (M : BrownModel B b H R P ind) {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E''))
    (hh : p''.comp h = p) :
    M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh) ≫
        M.projFibrationComparisonCochainMap p'' =
      M.projFibrationComparisonCochainMap p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h))
          ComplexShape.embeddingDownNat := by
  rw [← fibrationComparisonCochainMap_comp_extendMap,
    ← fibrationComparisonCochainMap_comp_extendMap,
    reassoc_of% (M.coefficientCochainComplexMap_comp_fibrationComparisonCochainMap h hh),
    Category.assoc, ← extendMap_comp, ← extendMap_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← TopCat.ofHom_comp, ← TopCat.ofHom_comp, proj_comp_mapOver]

/-- *The fibration comparison of a map through that of its Moore-path replacement.* For every map
$`p : E \to B` and Brown model {lean}`M`, the fibration comparison of {lean}`p` to the chains on
{lean}`E` is the map of twisted complexes induced by the inclusion $`E \to E'` into the Moore-path
replacement, followed by the fibration comparison of the endpoint map $`p' : E' \to B` and the
projection $`E' \to E`. -/
theorem projFibrationComparisonCochainMap_eq_comp_endpoint (M : BrownModel B b H R P ind)
    (p : C(E, B)) :
    M.projFibrationComparisonCochainMap p =
      M.cocycle.coefficientCochainComplexMap _ _
          (fibrationLocalSystemMap R (b := b) (incl p) (endpoint_comp_incl p)) ≫
        M.projFibrationComparisonCochainMap (endpoint p) ≫
          extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj p)))
            ComplexShape.embeddingDownNat := by
  rw [reassoc_of% M.coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap
    (incl p) (endpoint_comp_incl p)]
  simp [← extendMap_comp, ← CategoryTheory.Functor.map_comp, ← TopCat.ofHom_comp, proj_comp_incl]

/-- *Brown's theorem in homology*, the fibration theorem of Barraud, Damian, Humilière and Oancea
for a Brown model. Let $`p : E \to B` be a map and {lean}`M` a Brown model at {lean}`b` whose
fibration comparison followed by the projection $`E' \to E` is a quasi-isomorphism, as it is when a
CW complex $`C \subseteq B` contains the path component of {lean}`b` and the end points of the
Moore-path replacement of {lean}`p`
({forward}`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`) and when {lean}`B` is
path connected
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange")}`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`).
The homology in degree $`-n` of the twisted complex of {lean}`M` with coefficients in the DG local
system $`C_*(F'_b)` of {lean}`p`, the homology of {lean}`B` with coefficients in $`C_*(F'_b)`, is
isomorphic to the cubical singular homology $`H_n(E)` of the total space, through that comparison.
-/
def fibrationHomologyIso (M : BrownModel B b H R P ind) (p : C(E, B))
    [QuasiIso (M.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology n :=
  isoOfQuasiIsoAt (M.projFibrationComparisonCochainMap p) (-n) ≪≫
    ((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
      ComplexShape.embeddingDownNat rfl

/-- The isomorphism {name}`TauCeti.BrownModel.fibrationHomologyIso` is induced by the fibration
comparison to the chains on {lean}`E`, followed by the identification of the homology of the
reindexed chain complex. -/
@[simp]
theorem fibrationHomologyIso_hom (M : BrownModel B b H R P ind) (p : C(E, B))
    [QuasiIso (M.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (M.fibrationHomologyIso p n).hom =
      homologyMap (M.projFibrationComparisonCochainMap p) (-n) ≫
        (((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
          ComplexShape.embeddingDownNat rfl).hom :=
  (rfl)

/-- *Naturality of Brown's theorem in maps over {lean}`B`.* Let $`h : E \to E''` be a map over
{lean}`B`, from {lean}`p` to {lean}`p''`, whose fibration comparisons to the chains on the total
spaces are quasi-isomorphisms. Under the isomorphisms
{name}`TauCeti.BrownModel.fibrationHomologyIso`, the map in homology induced by the map of DG local
systems {name}`TauCeti.fibrationLocalSystemMap` of {lean}`h` is the map $`h_*` in the homology of
the total spaces. -/
@[reassoc]
theorem homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom
    (M : BrownModel B b H R P ind) {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E''))
    (hh : p''.comp h = p) [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (M.projFibrationComparisonCochainMap p'')] (n : ℕ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh))
        (-n) ≫ (M.fibrationHomologyIso p'' n).hom =
      (M.fibrationHomologyIso p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h)) n := by
  rw [fibrationHomologyIso_hom, fibrationHomologyIso_hom, ← homologyMap_comp_assoc,
    coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap, homologyMap_comp_assoc,
    extendHomologyIso_hom_naturality, Category.assoc]

end Comparison

/-! ### Brown models over a CW complex -/

section CW

variable {E E'' B : Type} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  [T2Space B] {b : B} {C : Set B} [CWComplex C] {H : Type*} {R : Type} [CommRing R] {P : Type}
  {ind : P → ℤ} (M : BrownModel B b H R P ind)
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)

include τ hC in
/-- *Brown's theorem as a quasi-isomorphism.* Let $`C \subseteq B` be a CW complex containing the
path component of {lean}`b`, and $`p : E \to B` a map whose Moore-path replacement has its end
points in {lean}`C`. For every Brown model {lean}`M` at {lean}`b`, the fibration comparison is a
quasi-isomorphism from the twisted complex of {lean}`M` with coefficients in the DG local system
$`C_*(F'_b)` of {lean}`p` to the chains on the total space $`E'` of the Moore-path replacement. -/
theorem quasiIso_fibrationComparisonCochainMap {p : C(E, B)} (hpC : range (endpoint p) ⊆ C) :
    QuasiIso (M.fibrationComparisonCochainMap p) :=
  (M.quasiIso_fibrationComparisonCochainMap_iff p).2 fun u w hu hw ↦
    M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq τ hC hpC u w hu hw

include τ hC in
/-- *Brown's theorem to the chains on {lean}`E`.* Let $`C \subseteq B` be a CW complex containing
the path component of {lean}`b`, and $`p : E \to B` a map whose Moore-path replacement has its end
points in {lean}`C`. For every Brown model {lean}`M` at {lean}`b`, the fibration comparison followed
by the projection $`E' \to E` is a quasi-isomorphism from the twisted complex of {lean}`M` with
coefficients in $`C_*(F'_b)` to the chains on {lean}`E`. -/
theorem quasiIso_projFibrationComparisonCochainMap {p : C(E, B)}
    (hpC : range (endpoint p) ⊆ C) :
    QuasiIso (M.projFibrationComparisonCochainMap p) := by
  have := M.quasiIso_fibrationComparisonCochainMap τ hC hpC
  have := quasiIso_normalizedCubicalChainComplex_map_proj R p
  rw [← fibrationComparisonCochainMap_comp_extendMap]
  infer_instance

/-- *Brown's theorem for a transitive lifting function.* Let $`C \subseteq B` be a CW complex
containing the path component of {lean}`b`, $`p : E \to B` a map whose Moore-path replacement has
its end points in {lean}`C`, and {lean}`Φ` a transitive Moore lifting function for {lean}`p`. For
every Brown model {lean}`M` at {lean}`b`, the homology in degree $`-n` of the twisted complex of
{lean}`M` with coefficients in the DG local system $`C_*(F)_\Phi` of {lean}`Φ` on the fibre
$`F = p^{-1}(b)` is isomorphic to the cubical singular homology $`H_n(E)` of the total space. It is
{name}`TauCeti.BrownModel.fibrationHomologyIso` composed with the inverse of the map induced by
transport $`C_*(F'_b) \to C_*(F)_\Phi`, a quasi-isomorphism of DG local systems. -/
def liftingHomologyIso {p : C(E, B)} {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive)
    (hpC : range (endpoint p) ⊆ C) (n : ℕ) :
    letI := hΦ.mulAction b
    letI := hΦ.continuousSMul b
    (M.cocycle.coefficientCochainComplex
        (liftingLocalSystem (R := R) hΦ b).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology n :=
  letI := hΦ.mulAction b
  letI := hΦ.continuousSMul b
  haveI := M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    (isQuasiIso_transportLocalSystemHom (R := R) hΦ b)
  haveI := M.quasiIso_projFibrationComparisonCochainMap τ hC hpC
  (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _ (transportLocalSystemHom hΦ b))
    (-n)).symm ≪≫ M.fibrationHomologyIso p n

/-- The isomorphism {name}`TauCeti.BrownModel.liftingHomologyIso` for a transitive lifting function
{lean}`Φ` is compatible with {name}`TauCeti.BrownModel.fibrationHomologyIso` along the map in
homology induced by transport $`C_*(F'_b) \to C_*(F)_\Phi`. -/
@[reassoc (attr := simp)]
theorem homologyMap_coefficientCochainComplexMap_liftingHomologyIso_hom {p : C(E, B)}
    {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive) (hpC : range (endpoint p) ⊆ C) (n : ℕ) :
    letI := hΦ.mulAction b
    letI := hΦ.continuousSMul b
    haveI := M.quasiIso_projFibrationComparisonCochainMap τ hC hpC
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _ (transportLocalSystemHom hΦ b)) (-n) ≫
        (M.liftingHomologyIso τ hC hΦ hpC n).hom =
      (M.fibrationHomologyIso p n).hom := by
  simp [liftingHomologyIso]

end CW

end BrownModel

end TauCeti
