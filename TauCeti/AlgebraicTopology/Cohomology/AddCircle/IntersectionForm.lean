/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Cap
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle

import TauCeti.Geometry.Sphere.Circle
import TauCeti.LinearAlgebra.BilinearForm.HyperbolicPair
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The intersection form of $`(\mathbb{R} / T\mathbb{Z}) \times M`

Let $`M` be a compact connected oriented manifold of dimension $`2p + 1` with $`p + 1` even, and
$`k` an ordered field over which $`H^{p+1}(M; k)` and $`H^{p}(M; k)` are finite dimensional. For
$`T > 0` the product $`X = (\mathbb{R} / T\mathbb{Z}) \times M` is a closed manifold of dimension
$`2p + 2`. For any homological orientation of $`X`, and any manifold structure on it, this file
shows that the cup pairing on $`H^{p+1}(X; k)` against the fundamental class $`[X]_k` has both
indices of inertia equal to $`\dim H^{p}(M; k)`
({forward}`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver`,
{forward}`TauCeti.HomologicalOrientation.sigNeg_singularCupPairing_addCircle_prod_fundamentalClassOver`).

For a closed connected oriented three-manifold $`Y` with finite-dimensional real cohomology,
$`k = \mathbb{R}` and $`p = 1`, this is $`b_2^+(X) = b_2^-(X) = b_1(Y)` for the real intersection
form of $`X = (\mathbb{R} / T\mathbb{Z}) \times Y`, for either orientation of $`X`. For $`T = 1`
this is the four-manifold $`(\mathbb{R} / \mathbb{Z})_s \times Y` on which the Seiberg–Witten
invariants of a product with a circle are computed.

The circle $`\mathbb{R} / T\mathbb{Z}` is homeomorphic to the unit circle
$`S^1 \subseteq \mathbb{R}^2`, through the complex unit circle ({name}`AddCircle.homeomorphSphere`),
so $`X` is homeomorphic to $`S^1 \times M`. The computation for manifolds homeomorphic to
$`S^{d+1} \times M`
({name}`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_fundamentalClassOver_of_homeomorph`)
then applies with $`d = 0`.

*The integral form is even.* With integer coefficients, the intersection form of a closed oriented
four-manifold $`X` ({name}`TauCeti.HomologicalOrientation.intersectionForm`) is even as soon as a
homeomorphism $`X \cong (\mathbb{R} / T\mathbb{Z}) \times Y` carries the fundamental class of $`X`
to a cross product $`[\mathbb{R} / T\mathbb{Z}] \times y`: every class of $`H_2(X; \mathbb{Z})` is
Poincaré dual to a class pulled back from $`(\mathbb{R} / T\mathbb{Z}) \times Y`, whose cup square
against $`[\mathbb{R} / T\mathbb{Z}] \times y` is even
({name}`TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross`). This gives
{forward}`TauCeti.HomologicalOrientation.even_intersectionForm_self_of_iso`, and for the product
$`(\mathbb{R} / T\mathbb{Z}) \times N` with a closed oriented three-manifold $`N` and the product
orientation, {forward}`TauCeti.HomologicalOrientation.even_intersectionForm_self_addCircle_prod`. So
$`(\mathbb{R} / T\mathbb{Z}) \times N` has no class of square $`-1`. When $`N` is moreover connected
with finite-dimensional real cohomology, the real cup pairing of
$`(\mathbb{R} / T\mathbb{Z}) \times N` against $`[X]_{\mathbb{R}}` has $`b_2^+ = b_1(N)` by the
results above.

*Cross classes.* Let $`N` be a closed oriented three-manifold and give
$`X = (\mathbb{R} / T\mathbb{Z}) \times N` the product orientation, with integral fundamental class
$`[\mathbb{R} / T\mathbb{Z}] \times [N]`. The Poincaré dual in $`X` of a class
$`\operatorname{pr}_2^* \psi` pulled back from $`N` is the cross product of the circle with the
Poincaré dual of $`\psi` in $`N`, with the plus sign of cross and cap:
$`\operatorname{PD}_X(\operatorname{pr}_2^* \psi) = [\mathbb{R} / T\mathbb{Z}] \times \operatorname{PD}_N(\psi)`
({name}`TauCeti.HomologicalOrientation`.
{forward (full := TauCeti.HomologicalOrientation.uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod)}`uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod`).
Since Poincaré duality on $`N` is onto $`H_1(N; \mathbb{Z})`, every cross class
$`[\mathbb{R} / T\mathbb{Z}] \times c` is such a Poincaré dual, and pairing it with a second cross
class $`[\mathbb{R} / T\mathbb{Z}] \times c'` evaluates $`\operatorname{pr}_2^* \psi` on
$`[\mathbb{R} / T\mathbb{Z}] \times c'`, which vanishes because the projection to $`N` kills that
class. So the summand $`[\mathbb{R} / T\mathbb{Z}] \times H_1(N; \mathbb{Z})` of
$`H_2(X; \mathbb{Z})` is isotropic for the intersection form
({name}`TauCeti.HomologicalOrientation`.
{forward (full := TauCeti.HomologicalOrientation.intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod)}`intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod`).

*Nondegeneracy.* Let $`N` be a closed oriented three-manifold whose first integral homology
$`H_1(N; \mathbb{Z})` is finitely generated. Poincaré duality and the universal coefficient theorem
in degree one give classes $`b_i \in H^2(N; \mathbb{Z})` and $`c_i \in H^1(N; \mathbb{Z})` with
$`\langle b_i \smile c_j, [N]_{\mathbb{Z}} \rangle = \delta_{ij}`, spanning both groups modulo
torsion
({name}`TauCeti.HomologicalOrientation.exists_singularCupPairing_eq_ite_and_isOfFinAddOrder_sub_sum`).
The classes $`\operatorname{pr}_2^* b_i` and $`\theta_T \smile \operatorname{pr}_2^* c_i` are then
hyperbolic pairs spanning $`H^2((\mathbb{R} / T\mathbb{Z}) \times N; \mathbb{Z})` modulo torsion, so
for every field $`\mathbb{k}` of characteristic zero the scalar extension
$`\Bbbk \otimes_{\mathbb{Z}} H^2((\mathbb{R} / T\mathbb{Z}) \times N; \mathbb{Z})` is finite
dimensional
({forward}`TauCeti.HomologicalOrientation.finite_tensorProduct_singularCohomology_addCircle`) and
the cup pairing against $`[\mathbb{R} / T\mathbb{Z}] \times [N]_{\mathbb{Z}}` is nondegenerate on it
({name}`TauCeti.HomologicalOrientation`.
{forward (full := TauCeti.HomologicalOrientation.nondegenerate_toQuadraticMap_baseChange_singularCupPairing_addCircle)}`nondegenerate_toQuadraticMap_baseChange_singularCupPairing_addCircle`),
whatever $`b_1(N)`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.30 and Proposition 3.38, and Section 3.B (cross products and their cap
  products).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  (T : ℝ) [Fact (0 < T)] {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k] {p : ℕ}
  (o : HomologicalOrientation M E (p + p + 1)) (hn : finrank ℝ E = p + p + 1)
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [ChartedSpace E' (AddCircle T × M)]
  (oX : HomologicalOrientation (AddCircle T × M) E' (p + p + 1 + 1))
  (hX : finrank ℝ E' = p + p + 1 + 1)

include o hn in
/-- *The positive index of inertia of the intersection form of
$`(\mathbb{R} / T\mathbb{Z}) \times M`.* For a compact connected oriented manifold {lean}`M` of
dimension $`2p + 1` with $`p + 1` even, an ordered field {lean}`k` over which $`H^{p+1}(M; k)` and
$`H^{p}(M; k)` are finite dimensional, and any homological orientation of
$`(\mathbb{R} / T\mathbb{Z}) \times M`, the cup pairing on
$`H^{p+1}((\mathbb{R} / T\mathbb{Z}) \times M; k)` against the fundamental class over {lean}`k` has
positive index of inertia $`\dim H^{p}(M; k)`. For a closed connected oriented three-manifold $`Y`
with finite-dimensional real cohomology, $`k = \mathbb{R}` and $`p = 1`, this is
$`b_2^+((\mathbb{R} / T\mathbb{Z}) \times Y) = b_1(Y)`. -/
theorem sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver (hp : Even (p + 1))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) (p + 1))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p)] :
    sigPos (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of (AddCircle T × M)).singularCupPairing k (p := p + 1) (q := p + 1) (by omega)
        (oX.fundamentalClassOver hX k))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p) :=
  o.sigPos_singularCupPairing_fundamentalClassOver_of_homeomorph (d := 0) hn oX hX
    ((AddCircle.homeomorphSphere (Fact.out : 0 < T).ne').prodCongr (Homeomorph.refl M)) hp

include o hn in
/-- *The negative index of inertia of the intersection form of
$`(\mathbb{R} / T\mathbb{Z}) \times M`.* Under the hypotheses of
{name}`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver`,
the cup pairing on $`H^{p+1}((\mathbb{R} / T\mathbb{Z}) \times M; k)` against the fundamental class
over {lean}`k` has negative index of inertia $`\dim H^{p}(M; k)`. For a closed connected oriented
three-manifold $`Y` with finite-dimensional real cohomology, $`k = \mathbb{R}` and $`p = 1`, this is
$`b_2^-((\mathbb{R} / T\mathbb{Z}) \times Y) = b_1(Y)`. -/
theorem sigNeg_singularCupPairing_addCircle_prod_fundamentalClassOver (hp : Even (p + 1))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) (p + 1))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p)] :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of (AddCircle T × M)).singularCupPairing k (p := p + 1) (q := p + 1) (by omega)
        (oX.fundamentalClassOver hX k))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p) :=
  o.sigNeg_singularCupPairing_fundamentalClassOver_of_homeomorph (d := 0) hn oX hX
    ((AddCircle.homeomorphSphere (Fact.out : 0 < T).ne').prodCongr (Homeomorph.refl M)) hp

/-! ### The integral intersection form is even -/

section Even

open AlgebraicTopology

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the cup pairing uses the first.
attribute [local instance 1100] ModuleCat.instLinear

variable {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  (o : HomologicalOrientation X E 4) (hn : finrank ℝ E = 4) {T : ℝ} [Fact (0 < T)]

/-- *The intersection form of $`(\mathbb{R} / T\mathbb{Z}) \times Y` is even.* Let {lean}`X` be a
closed oriented four-manifold and $`g : X \cong (\mathbb{R} / T\mathbb{Z}) \times Y` a homeomorphism
carrying the integral fundamental class of {lean}`X` to a cross product
$`[\mathbb{R} / T\mathbb{Z}] \times y` with a class $`y \in H_3(Y; \mathbb{Z})`. Then every class
$`x \in H_2(X; \mathbb{Z})` has even square $`x \cdot x` in the intersection form of {lean}`X`. In
particular {lean}`X` has no class of square $`-1`. -/
theorem even_intersectionForm_self_of_iso {Y : TopCat.{0}}
    (g : TopCat.of X ≅ TopCat.of (AddCircle T) ⊗ Y)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
    (hg : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        g.hom).hom (o.intFundamentalClass hn) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle T)) Y 1 3 4 rfl
        (AddCircle.fundamentalClass T) y)
    (x : secondHomology X) :
    Even (o.intersectionForm hn rfl x x) := by
  obtain ⟨e, rfl⟩ := (o.secondPoincareDualEquiv hn rfl).surjective x
  -- Every class of `X` is pulled back along `g` from `(ℝ / Tℤ) × Y`.
  obtain ⟨e', rfl⟩ : ∃ e', (TopCat.singularCohomologyMap g.hom 2).hom e' = e :=
    ⟨(TopCat.singularCohomologyMap g.inv 2).hom e, by
      rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, g.hom_inv_id,
        TopCat.singularCohomologyMap_id, ModuleCat.id_apply]⟩
  rw [intersectionForm_secondPoincareDualEquiv, TopCat.singularCupPairing_naturality,
    hg.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 3 4 rfl _ _)]
  exact TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross _ _

variable {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [ChartedSpace (ℝ × F) (AddCircle T × N)]

/-- *The intersection form of $`(\mathbb{R} / T\mathbb{Z}) \times N` is even.* For a closed oriented
three-manifold {lean}`N`, give $`(\mathbb{R} / T\mathbb{Z}) \times N` the product of the orientation
of the circle whose fundamental class is the circuit class $`[\mathbb{R} / T\mathbb{Z}]` with the
orientation {lean}`oN` of {lean}`N`, for any charted space structure modelled on
$`\mathbb{R} \times F`. Then every class
$`x \in H_2((\mathbb{R} / T\mathbb{Z}) \times N; \mathbb{Z})` has even square. Reversing {lean}`oN`
reverses the product orientation ({name}`TauCeti.HomologicalOrientation.prod_neg`), so this covers
both orientations of the product when {lean}`N` is connected. -/
theorem even_intersectionForm_self_addCircle_prod (oN : HomologicalOrientation N F 3)
    (hN : finrank ℝ F = 3) (x : secondHomology (AddCircle T × N)) :
    Even ((HomologicalOrientation.prod (by simp)
      ((-AddCircle.orientation T).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
        oN).intersectionForm (by rw [finrank_prod, hN]; simp) rfl x x) := by
  -- The identity homeomorphism of `(ℝ / Tℤ) × N` is the product `𝟙 × 𝟙` of continuous maps whose
  -- action on homology is computed by `AddCircle.map_prodMap_intFundamentalClass_prod`.
  obtain ⟨g, hg⟩ : ∃ g : TopCat.of (AddCircle T × N) ≅ TopCat.of (AddCircle T) ⊗ TopCat.of N,
      g.hom = (TopCat.ofHom ((ContinuousMap.id (AddCircle T)).prodMap (ContinuousMap.id N)) :
        TopCat.of (AddCircle T × N) ⟶ TopCat.of (AddCircle T) ⊗ TopCat.of N) :=
    ⟨TopCat.isoOfHomeo (Homeomorph.refl _), rfl⟩
  refine even_intersectionForm_self_of_iso _ _ g (oN.intFundamentalClass hN) ?_ x
  rw [hg]
  refine (AddCircle.map_prodMap_intFundamentalClass_prod T oN hN (ContinuousMap.id N)).trans ?_
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, ModuleCat.id_apply]

end Even

/-! ### Cross classes -/

section Cross

open AlgebraicTopology

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the cap and cup products use the first.
attribute [local instance 1100] ModuleCat.instLinear

variable {T : ℝ} [Fact (0 < T)] {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [ChartedSpace (ℝ × F) (AddCircle T × N)] (oN : HomologicalOrientation N F 3)
  (hN : finrank ℝ F = 3)

/-- *The Poincaré dual of a pulled-back class on $`(\mathbb{R} / T\mathbb{Z}) \times N`.* For a
closed oriented three-manifold {lean}`N`, give $`(\mathbb{R} / T\mathbb{Z}) \times N` the product of
the orientation of the circle whose fundamental class is the circuit class
$`[\mathbb{R} / T\mathbb{Z}]` with the orientation {lean}`oN` of {lean}`N`. For every
$`\psi \in H^2(N; \mathbb{Z})`, the Poincaré dual of $`\operatorname{pr}_2^* \psi`, read with chain
coefficients $`\mathbb{Z}`, is the cross product
$`[\mathbb{R} / T\mathbb{Z}] \times \operatorname{PD}_N(\psi)` of the circuit class with the
Poincaré dual $`[N] \frown \psi` of {lean}`ψ` in {lean}`N`. -/
theorem uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod
    (ψ : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    (uliftIntHomologyIso (TopCat.of (AddCircle T × N)) 2).hom.hom
        ((HomologicalOrientation.prod (by simp)
          ((-AddCircle.orientation T).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
            oN).secondPoincareDualEquiv (by rw [finrank_prod, hN]; simp) rfl
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (ContinuousMap.snd : C(AddCircle T × N, N))) 2 ψ)) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle T)) (TopCat.of N) 1 1 2 rfl
        (AddCircle.fundamentalClass T)
        ((TopCat.of N).singularCapLinearMap ℤ (p := 2) (q := 1) rfl (oN.intFundamentalClass hN)
          ψ) := by
  rw [uliftIntHomologyIso_hom_secondPoincareDualEquiv, poincareDualEquiv_apply]
  -- The fundamental class of the product is `[ℝ / Tℤ] × [N]`.
  have hX := AddCircle.map_prodMap_intFundamentalClass_prod T oN hN (ContinuousMap.id N)
  -- By definition of the cartesian monoidal structure of `TopCat`, built from
  -- `TopCat.prodBinaryFan`, `TopCat.of (AddCircle T) ⊗ TopCat.of N` is
  -- `TopCat.of (AddCircle T × N)`, so the product of the two identities is its identity.
  have hid : (TopCat.ofHom ((ContinuousMap.id (AddCircle T)).prodMap (ContinuousMap.id N)) :
      TopCat.of (AddCircle T × N) ⟶ TopCat.of (AddCircle T) ⊗ TopCat.of N) = 𝟙 _ := rfl
  rw [hid, TopCat.ofHom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    ModuleCat.id_apply, ModuleCat.id_apply] at hX
  have hcap := TopCat.singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_addCircle
    (p := T) (TopCat.of N) (j := 2) (q := 1) (m := 2) (n := 4) rfl rfl (oN.intFundamentalClass hN) ψ
  rw [even_two.neg_one_pow, one_smul] at hcap
  rw [hX]
  -- `hcap` is stated on `TopCat.of (AddCircle T) ⊗ TopCat.of N` with its cartesian projection;
  -- by definition of the cartesian monoidal structure of `TopCat` these are
  -- `TopCat.of (AddCircle T × N)` and `TopCat.ofHom ContinuousMap.snd`, so it closes the goal once
  -- both cross products are unfolded.
  exact (congrArg (fun z ↦ (TopCat.of (AddCircle T) ⊗ TopCat.of N).singularCapLinearMap ℤ
      (p := 2) (q := 2) rfl z (TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle T)) (TopCat.of N)) 2 ψ))
    (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 3 4 rfl _ _)).trans
      (hcap.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 1 2 rfl _ _).symm)

/-- *The cross summand of $`H_2((\mathbb{R} / T\mathbb{Z}) \times N; \mathbb{Z})` is isotropic.* For
a closed oriented three-manifold {lean}`N` and the product orientation of
$`(\mathbb{R} / T\mathbb{Z}) \times N` of {name}`TauCeti.HomologicalOrientation`.
{name}`uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod`,
any two classes {lean}`x` and {lean}`y` of $`H_2((\mathbb{R} / T\mathbb{Z}) \times N; \mathbb{Z})`
which, read with chain coefficients $`\mathbb{Z}`, are cross products
$`[\mathbb{R} / T\mathbb{Z}] \times c` and $`[\mathbb{R} / T\mathbb{Z}] \times c'` with classes of
$`H_1(N; \mathbb{Z})` have intersection number $`x \cdot y = 0`. In particular every such class has
square zero. -/
theorem intersectionForm_eq_zero_of_eq_singularHomologyCrossBilinear_addCircle_prod
    {x y : secondHomology (AddCircle T × N)}
    {c c' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of N)}
    (hx : (uliftIntHomologyIso (TopCat.of (AddCircle T × N)) 2).hom.hom x =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle T)) (TopCat.of N) 1 1 2 rfl
        (AddCircle.fundamentalClass T) c)
    (hy : (uliftIntHomologyIso (TopCat.of (AddCircle T × N)) 2).hom.hom y =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle T)) (TopCat.of N) 1 1 2 rfl
        (AddCircle.fundamentalClass T) c') :
    (HomologicalOrientation.prod (by simp)
      ((-AddCircle.orientation T).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
        oN).intersectionForm (by rw [finrank_prod, hN]; simp) rfl x y = 0 := by
  -- `c` is the Poincaré dual in `N` of a class `ψ`, so `x` is the Poincaré dual of `pr₂^* ψ`.
  obtain ⟨ψ, rfl⟩ := (oN.bijective_singularCapLinearMap_intFundamentalClass hN
    (p := 2) (q := 1) rfl).2 c
  obtain rfl := (uliftIntHomologyIso (TopCat.of (AddCircle T × N)) 2).toLinearEquiv.injective
    (hx.trans
      (uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod
        oN hN ψ).symm)
  -- So `x · y = ⟨pr₂^* ψ, [ℝ / Tℤ] × c'⟩`, which vanishes since `pr₂` kills `[ℝ / Tℤ] × c'`.
  rw [intersectionForm_secondPoincareDualEquiv_left, hy]
  exact TopCat.singularKronecker_singularCohomologyMap_snd_singularHomologyCrossBilinear_eq_zero
    (n := 2) rfl one_ne_zero ψ _ c'

end Cross

/-! ### The real intersection form is nondegenerate -/

section Nondegenerate

open AlgebraicTopology
open scoped TensorProduct

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the cap and cup products use the first.
attribute [local instance 1100] ModuleCat.instLinear

variable (T : ℝ) [Fact (0 < T)] {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  (oN : HomologicalOrientation N F 3) (hN : finrank ℝ F = 3)

variable [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
  (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of N))]

/-- *The real intersection form of $`(\mathbb{R} / T\mathbb{Z}) \times N` is nondegenerate.* Let
{lean}`N` be a closed oriented three-manifold whose first integral homology $`H_1(N; \mathbb{Z})` is
finitely generated. Then over every field {lean}`𝕜` of characteristic zero, such as $`\mathbb{R}`,
the scalar extension to
$`\Bbbk \otimes_{\mathbb{Z}} H^2((\mathbb{R} / T\mathbb{Z}) \times N; \mathbb{Z})` of the cup
pairing against $`[\mathbb{R} / T\mathbb{Z}] \times [N]_{\mathbb{Z}}` is nondegenerate, whatever
$`b_1(N)`. -/
theorem nondegenerate_toQuadraticMap_baseChange_singularCupPairing_addCircle
    (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange 𝕜
      ((TopCat.of (AddCircle T) ⊗ TopCat.of N).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle T) ⊗ TopCat.of N)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle T)) (TopCat.of N)
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass T ⊗ₜ oN.intFundamentalClass hN)))))).Nondegenerate := by
  obtain ⟨n, b, c, hbc, hb, hc⟩ :=
    oN.exists_singularCupPairing_eq_ite_and_isOfFinAddOrder_sub_sum hN rfl
  refine LinearMap.BilinForm.nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_sum
    (v := fun i ↦ TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ _) 2 (b i))
    (t := fun i ↦ (TopCat.of (AddCircle T) ⊗ TopCat.of N).singularCup ℤ
      (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl
      (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst _ _) 1
        (AddCircle.angularClass T))
      (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd _ _) 1 (c i)))
    (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
    (TopCat.exists_isOfFinAddOrder_sub_sum_addCircle (p := T) _ _ (n := 1) hb hc)
  · exact TopCat.singularCupPairing_fst_snd_fst_snd_addCircle_singularHomologyCross _ _ _
  · rw [TopCat.singularCupPairing_snd_fst_snd_addCircle_singularHomologyCross, hbc]
  · rw [TopCat.singularCupPairing_fst_snd_snd_addCircle_singularHomologyCross, hbc]
    simp only [eq_comm]

include oN hN in
/-- *The scalar extension of $`H^2((\mathbb{R} / T\mathbb{Z}) \times N; \mathbb{Z})` is finite
dimensional.* For a closed oriented three-manifold {lean}`N` whose first integral homology is
finitely generated, and every field {lean}`𝕜` of characteristic zero,
$`\Bbbk \otimes_{\mathbb{Z}} H^2((\mathbb{R} / T\mathbb{Z}) \times N; \mathbb{Z})` is a finite
dimensional {lean}`𝕜`-vector space. -/
theorem finite_tensorProduct_singularCohomology_addCircle (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    Module.Finite 𝕜 (𝕜 ⊗[ℤ] (TopCat.of (AddCircle T) ⊗ TopCat.of N).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) := by
  obtain ⟨n, b, c, -, hb, hc⟩ :=
    oN.exists_singularCupPairing_eq_ite_and_isOfFinAddOrder_sub_sum hN rfl
  -- `𝕜 ⊗[ℤ] H²` is the sum of the spans of the `1 ⊗ pr₂^* bᵢ` and of the `1 ⊗ (θ_T ⌣ pr₂^* cᵢ)`.
  have h := TauCeti.span_range_one_tmul_sup_span_range_one_tmul_eq_top_of_isOfFinAddOrder (A := 𝕜)
    (TopCat.exists_isOfFinAddOrder_sub_sum_addCircle (p := T) _ _ (n := 1) hb hc)
  exact ⟨h ▸ (Submodule.fg_span (Set.finite_range _)).sup (Submodule.fg_span (Set.finite_range _))⟩

end Nondegenerate

end TauCeti.HomologicalOrientation
