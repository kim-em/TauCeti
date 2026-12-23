/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Line labels on $`(\mathbb{R} / p\mathbb{Z}) \times N`: the self-dual part of the determinant class

Let $`N` be a closed oriented three-manifold whose first integral homology $`H_1(N; \mathbb{Z})` is
finitely generated, and let $`X = (\mathbb{R} / p\mathbb{Z}) \times N`. A $`\operatorname{Spin}^c`
structure on $`X` twisted by a Hermitian line $`E` has determinant class $`l = 2e - \kappa`, where
$`e = c_1(E)` and $`\kappa` is the canonical class. If $`\kappa` is pulled back from $`N`, $`e` is
not, and $`d(e) = e \cdot e - \kappa \cdot e \ge 0` against
$`[\mathbb{R} / p\mathbb{Z}] \times [N]_{\mathbb{Z}}`, then $`l` pairs nontrivially with every
maximal positive-definite subspace of the real intersection form of $`X` (in the namespace
TauCeti.SeibergWitten:
{forward (full := TauCeti.SeibergWitten.exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg_intFundamentalClass)}`exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg_intFundamentalClass`).

This specialises
{name}`TauCeti.SeibergWitten.exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg` to
$`y = [N]_{\mathbb{Z}}` and discharges its two hypotheses on the scalar extension of the cup
pairing: $`\Bbbk \otimes_{\mathbb{Z}} H^2(X; \mathbb{Z})` is finite dimensional
({name}`TauCeti.HomologicalOrientation.finite_tensorProduct_singularCohomology_addCircle`), and the
pairing on it is nondegenerate (in the namespace TauCeti.HomologicalOrientation:
{name (full := TauCeti.HomologicalOrientation.nondegenerate_toQuadraticMap_baseChange_singularCupPairing_addCircle)}`nondegenerate_toQuadraticMap_baseChange_singularCupPairing_addCircle`),
since Poincaré duality pairs $`\operatorname{pr}_2^* H^2(N; \mathbb{Z})` with
$`\theta_p \smile \operatorname{pr}_2^* H^1(N; \mathbb{Z})` perfectly modulo torsion. With
$`\mathbb{R} \otimes_{\mathbb{Z}} H^2(X; \mathbb{Z}) = H^2(X; \mathbb{R})`, positive-definite
subspaces read as the self-dual harmonic forms of a metric, and
$`[\mathbb{R} / p\mathbb{Z}] \times [N]_{\mathbb{Z}}` the fundamental class of $`X` (none of these
identifications is proved here), this says $`l^+ \ne 0` for every metric: the unperturbed
Seiberg–Witten equations of such a label are off the wall, whatever $`b_1(N)`.

## References

* S. Baldridge, _Seiberg–Witten invariants, orbifolds, and circle actions_, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module
open scoped TensorProduct

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SeibergWitten

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p : ℝ) [Fact (0 < p)]
  {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  (oN : HomologicalOrientation N F 3) (hN : finrank ℝ F = 3)
  [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of N))]

/-- *Nonpullback labels with $`d(e) \ge 0` on $`(\mathbb{R} / p\mathbb{Z}) \times N` have
$`l^+ \ne 0`*: let {lean}`N` be a closed oriented three-manifold with finitely generated
$`H_1(N; \mathbb{Z})`, let {lean}`κ` be pulled back from {lean}`N`, let {lean}`e` not be pulled back
from {lean}`N`, and let $`d(e) = e \cdot e - \kappa \cdot e \ge 0` against
$`[\mathbb{R} / p\mathbb{Z}] \times [N]_{\mathbb{Z}}`. Let {lean}`P` be a subspace of
$`K \otimes_{\mathbb{Z}} H^2((\mathbb{R} / p\mathbb{Z}) \times N; \mathbb{Z})` on which the cup
pairing is positive definite, of dimension at least its positive index of inertia. Then
$`l = 2e - \kappa` pairs nontrivially with {lean}`P`. -/
theorem exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg_intFundamentalClass
    {e κ : (TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of N)) 2).hom)
    (he : e ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of N)) 2).hom)
    (hd : 0 ≤ (TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of N)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN))) e e -
      (TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of N)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN))) κ e)
    {P : Submodule K (K ⊗[ℤ] (TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)}
    (hP : (QuadraticMap.restrict
      (LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
        ((TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ TopCat.of N)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
              (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
              (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN)))))) P).PosDef)
    (hsig : sigPos
      (LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
        ((TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ TopCat.of N)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
              (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
              (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN)))))) ≤
      finrank K P) :
    ∃ h ∈ P, (LinearMap.BilinForm.baseChange K
      ((TopCat.of (AddCircle p) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of N)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of N)
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ oN.intFundamentalClass hN)))))
        (1 ⊗ₜ ((2 : ℤ) • e - κ)) h ≠ 0 :=
  have := oN.finite_tensorProduct_singularCohomology_addCircle p hN K
  exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg _ hκ he hd
    (oN.nondegenerate_toQuadraticMap_baseChange_singularCupPairing_addCircle p hN K) hP hsig

end TauCeti.SeibergWitten
