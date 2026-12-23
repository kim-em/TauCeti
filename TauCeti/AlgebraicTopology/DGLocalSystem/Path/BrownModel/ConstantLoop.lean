/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Pullback
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FreeLoop
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.NonTorsionKernel
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import TauCeti.Topology.MappingSpace.Sphere.Moore.Replacement

import TauCeti.Algebra.Category.ModuleCat.Products
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of a space with coefficients pulled back along the constant loops

Let $`Q` be a path-connected space, $`x` a point of $`Q`, $`\mathcal{L}_0Q` its contractible free
loops, $`i_Q : Q \to \mathcal{L}_0Q` the inclusion of the constant loops
({name}`TauCeti.constContractibleLoop`) and $`\star` the constant loop at $`x`. The DG local system
$`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)` of the inclusion of $`\star` into $`\mathcal{L}_0Q`
({name}`TauCeti.fibrationLocalSystem`) is the one through which Barraud, Damian, Humilière and
Oancea detect the higher homotopy of $`Q` in the proof of their Proposition 5.11. This file computes
the homology of $`Q` with coefficients in its pullback $`i_Q^* \mathcal{F}`, and the direct map
$`i_{Q^*} : H_*(Q; i_Q^* \mathcal{F}) \to H_*(\mathcal{L}_0Q; \mathcal{F})`, both computed by Brown
models ({name}`TauCeti.BrownModel`).

* The base change along $`i_Q` of the based path fibration of $`\mathcal{L}_0Q`, the Moore-path
  replacement of the inclusion of $`\star`, is the space $`P_{\star\to Q} \mathcal{L}_0Q` of Moore
  paths in $`\mathcal{L}_0Q` from $`\star` to a constant loop
  ({name}`TauCeti.BasedConstContractibleMoorePaths`), through the homeomorphism
  {name}`TauCeti.constContractibleLoopPullbackHomeomorph`.
* So Brown's theorem with pulled-back coefficients
  ({name}`TauCeti.BrownModel.pullbackFibrationHomologyIso`) gives
  $`H_*(Q; i_Q^* \mathcal{F}) \cong H_*(P_{\star\to Q} \mathcal{L}_0Q)`
  ({forward}`TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso`), hence
  $`H_*(Q; i_Q^* \mathcal{F}) \cong H_*(\Omega^2Q)` for the double loop space
  $`\Omega^2Q =`
  {forward_lean (ns := TauCeti)}`LoopSpace (LoopSpace (Q : TopCat) x) (Path.refl x)`, through
  $`P_{\star\to Q} \mathcal{L}_0Q \simeq \Omega^2Q`
  ({forward}`TauCeti.BrownModel.constContractibleLoopPullbackDoubleLoopHomologyIso`).
* The homology of $`\mathcal{L}_0Q` with coefficients in $`\mathcal{F}` is that of the total space
  of the inclusion of $`\star`, a point ({name}`TauCeti.BrownModel.fibrationHomologyIso`), and under
  these isomorphisms $`i_{Q^*}` is the map induced by $`\Omega^2Q \to pt`
  ({forward}`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop`). So the kernel of
  $`i_{Q^*}` corresponds to the kernel of $`H_*(\Omega^2Q) \to H_*(pt)`, the reduced homology of
  $`\Omega^2Q`.
* Read in singular homology, $`H(\mathcal{L}_0Q; \mathcal{F})` is that of the contractible space
  $`P_{\star\to\mathcal{L}_0Q} \mathcal{L}_0Q` of Moore paths from $`\star`
  ({name}`TauCeti.BrownModel.moorePathFromSingularHomologyIso`), and $`i_{Q^*}` is the map induced
  by the inclusion of path spaces
  $`P_{\star\to Q} \mathcal{L}_0Q \to P_{\star\to\mathcal{L}_0Q} \mathcal{L}_0Q`
  ({forward}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`), whose
  kernel is computed in {module}`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConstantLoopKernel`.
  So the kernel of $`i_{Q^*}` is $`\tilde{H}_*(\Omega^2Q)`
  ({forward}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`), and
  Proposition 5.11 of Barraud–Damian–Humilière–Oancea holds for $`i_{Q^*}` itself: if the homotopy
  groups of $`Q` detect an integer $`d` ({name}`TauCeti.HomotopyGroupsDetectDegree`), the kernel of
  $`i_{Q^*}` over $`\mathbb{Z}` has an element not killed by $`d`
  ({forward}`TauCeti.BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop`),
  and if $`\pi_2(Q, x)` is nontrivial or squaring is not onto some $`\pi_{\mathcal{l}+3}(Q, x)`, its
  kernel over $`\mathbb{Z}/2` is nonzero
  ({forward}`TauCeti.BrownModel.exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two`).
  The space $`Q` is aspherical exactly when $`i_{Q^*}` is injective over $`\mathbb{Z}` in every
  degree
  ({forward (full := TauCeti.BrownModel.isAspherical_iff_forall_injective_homologyMap_directMap_constContractibleLoop)}`isAspherical_iff_forall_injective_homologyMap_directMap_constContractibleLoop`
  in the namespace {name}`TauCeti.BrownModel`).
* If $`\pi_2(Q, x)` is nontrivial, the kernel of $`i_{Q^*}` in degree $`0` contains a copy of the
  coefficient ring, an infinite cyclic subgroup over $`\mathbb{Z}`
  ({forward (full := TauCeti.BrownModel.exists_injective_homologyMap_directMap_constContractibleLoop_zero)}`exists_injective_homologyMap_directMap_constContractibleLoop_zero`
  in {name}`TauCeti.BrownModel`). Exactly, that kernel is $`\tilde{H}_0(\Omega^2Q; R)`, the kernel
  of the augmentation $`R[\pi_2(Q, x)] \to R`: it is free, with a basis $`[\gamma] - [1]` indexed by
  the nontrivial elements of $`\pi_2(Q, x)`
  ({forward}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv`), so
  its rank is their number
  ({forward}`TauCeti.BrownModel.rank_kernel_homologyMap_directMap_constContractibleLoop_zero`), that
  is $`|\pi_2(Q, x)| - 1` when $`\pi_2(Q, x)` is finite
  ({forward}`TauCeti.BrownModel.finrank_kernel_homologyMap_directMap_constContractibleLoop_zero`).
  The map $`i_{Q^*}` vanishes in every negative degree $`-(n + 1)`
  ({forward}`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop_succ_eq_zero`), and if
  moreover $`\pi_{j+2}(Q, x)` vanishes for $`j \le n`, then over $`\mathbb{Z}` its kernel there is
  $`\pi_{n+3}(Q, x)`
  ({forward}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv`).
* For an aspherical $`Q`, such as a torus $`\iota \to S^1`
  ({name (scope := "TauCeti.AlgebraicTopology.UniversalCover.Torus.EilenbergMacLane")}`Circle.isAspherical_pi`),
  $`i_Q` is a weak homotopy equivalence, so $`i_{Q^*}` is an isomorphism for every DG local system
  on $`\mathcal{L}_0Q`, not only for $`\mathcal{F}`
  ({forward}`TauCeti.BrownModel.quasiIso_directMap_constContractibleLoop`): no choice of DG
  coefficients makes its kernel nonzero.

## Main definitions

* {forward}`TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso`:
  $`H^{-n}(i_Q^* \mathcal{F} \otimes K_m) \cong H_n(P_{\star\to Q} \mathcal{L}_0Q)`.
* {forward}`TauCeti.BrownModel.constContractibleLoopPullbackDoubleLoopHomologyIso`:
  $`H^{-n}(i_Q^* \mathcal{F} \otimes K_m) \cong H_n(\Omega^2Q)`.
* {forward}`TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`:
  $`H^{-n}(i_Q^* \mathcal{F} \otimes K_m) \cong H_n(P_{\star\to Q} \mathcal{L}_0Q; R)` in singular
  homology.
* {forward}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`:
  $`\ker i_{Q^*} \cong \tilde{H}_n(\Omega^2Q)`.
* {forward}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv`:
  $`\ker i_{Q^*} \cong \pi_{n+3}(Q, x)` below the first nontrivial higher homotopy group.
* {forward}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv`:
  $`\ker i_{Q^*}` is $`R`-linearly equivalent to the finitely supported functions
  $`\{a \in \pi_2(Q, x) \mid a \ne 1\} \to R` in degree zero.

## Main results

* {forward}`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop`: $`i_{Q^*}` is the map
  induced by $`\Omega^2Q \to pt`.
* {forward}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`:
  $`i_{Q^*}` is the map induced by the inclusion
  $`P_{\star\to Q} \mathcal{L}_0Q \to P_{\star\to\mathcal{L}_0Q} \mathcal{L}_0Q`.
* {forward}`TauCeti.BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop`:
  *Proposition 5.11*, the kernel of $`i_{Q^*}` is not killed by a degree that the homotopy groups
  detect.
* {forward}`TauCeti.BrownModel.exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two`:
  the mod-two kernel of $`i_{Q^*}` is nonzero.
* {forward (full := TauCeti.BrownModel.exists_injective_homologyMap_directMap_constContractibleLoop_zero)}`exists_injective_homologyMap_directMap_constContractibleLoop_zero`
  in {name}`TauCeti.BrownModel`: *Proposition 5.11, case $`k = 2`*, a copy of the coefficient ring
  in the kernel in degree $`0`.
* {forward}`TauCeti.BrownModel.free_kernel_homologyMap_directMap_constContractibleLoop_zero`,
  {forward}`TauCeti.BrownModel.rank_kernel_homologyMap_directMap_constContractibleLoop_zero`,
  {forward}`TauCeti.BrownModel.finrank_kernel_homologyMap_directMap_constContractibleLoop_zero`: in
  degree $`0` the kernel is free, of rank the number of nontrivial elements of $`\pi_2(Q, x)`.
* {forward}`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop_succ_eq_zero`: $`i_{Q^*}`
  vanishes in negative degrees.
* {forward (full := TauCeti.BrownModel.isAspherical_iff_forall_injective_homologyMap_directMap_constContractibleLoop)}`isAspherical_iff_forall_injective_homologyMap_directMap_constContractibleLoop`
  in the namespace {name}`TauCeti.BrownModel`: $`Q` is aspherical exactly when $`i_{Q^*}` is
  injective.
* {forward}`TauCeti.BrownModel.quasiIso_directMap_constContractibleLoop`: for aspherical $`Q`,
  $`i_{Q^*}` is an isomorphism with coefficients in every DG local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and its proof.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 13.2.5.
-/

public section

noncomputable section

namespace TauCeti

open AlgebraicTopology CategoryTheory HomologicalComplex Limits MooreReplacement
open scoped Topology Topology.Homotopy

universe uM

variable (Q : Type) [TopologicalSpace Q] (x : Q)

namespace BrownModel

variable [PathConnectedSpace Q] {H : Type*} {R : Type} [CommRing R] {P : Type} {ind : P → ℤ}
  (M : BrownModel Q x H R P ind)

/-- *The homology of {lean}`Q` with coefficients pulled back along the constant loops.* Let
{lean}`Q` be a path-connected space, {lean}`x` a point of {lean}`Q`, $`\star` the constant loop at
{lean}`x` in the contractible free loops $`\mathcal{L}_0Q`,
$`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)` the DG local system of the inclusion of $`\star` into
$`\mathcal{L}_0Q`, and {lean}`M` a Brown model at {lean}`x`. The homology in degree $`-n` of the
twisted complex of {lean}`M` with coefficients in the pullback $`i_Q^* \mathcal{F}` along the
constant loops $`i_Q : Q \to \mathcal{L}_0Q` is isomorphic to the cubical singular homology
$`H_n(P_{\star\to Q} \mathcal{L}_0Q)` of the Moore paths in $`\mathcal{L}_0Q` from $`\star` to a
constant loop. -/
def constContractibleLoopPullbackHomologyIso (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of (BasedConstContractibleMoorePaths Q x))).homology n :=
  M.pullbackFibrationHomologyIso constContractibleLoop rfl _ n ≪≫
    (ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv R
      (constContractibleLoopPullbackHomeomorph Q x).toHomotopyEquiv).toHomologyIso n

/-- {name}`TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso` is
{name}`TauCeti.BrownModel.pullbackFibrationHomologyIso` followed by the map induced by the
homeomorphism {name}`TauCeti.constContractibleLoopPullbackHomeomorph`. -/
@[simp]
theorem constContractibleLoopPullbackHomologyIso_hom (n : ℕ) :
    (M.constContractibleLoopPullbackHomologyIso Q x n).hom =
      (M.pullbackFibrationHomologyIso constContractibleLoop rfl _ n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (constContractibleLoopPullbackHomeomorph Q x).toContinuousMap)) n := by
  have he : (constContractibleLoopPullbackHomeomorph Q x).toHomotopyEquiv.toFun =
      (constContractibleLoopPullbackHomeomorph Q x).toContinuousMap :=
    ContinuousMap.ext fun y ↦ congrFun (Homeomorph.coe_toHomotopyEquiv _) y
  rw [constContractibleLoopPullbackHomologyIso, Iso.trans_hom, HomotopyEquiv.toHomologyIso_hom,
    ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv_hom, he]

/-- *The homology of {lean}`Q` with coefficients pulled back along the constant loops is that of the
double loop space.* For a path-connected space {lean}`Q`, a point {lean}`x`, the DG local system
$`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)` of the inclusion of the constant loop $`\star` at
{lean}`x` into $`\mathcal{L}_0Q` and a Brown model {lean}`M` at {lean}`x`, the homology in degree
$`-n` of the twisted complex of {lean}`M` with coefficients in $`i_Q^* \mathcal{F}` is isomorphic to
the cubical singular homology $`H_n(\Omega^2Q)` of $`\Omega^2Q =` {lean}`Ω (Ω Q x) (Path.refl x)`,
through $`P_{\star\to Q} \mathcal{L}_0Q \simeq \Omega^2Q`
({name}`TauCeti.basedConstContractibleMoorePathsHomotopyEquiv`). -/
def constContractibleLoopPullbackDoubleLoopHomologyIso (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of (Ω (Ω Q x) (Path.refl x)))).homology n :=
  M.constContractibleLoopPullbackHomologyIso Q x n ≪≫
    (ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv R
      (basedConstContractibleMoorePathsHomotopyEquiv Q x)).toHomologyIso n

/-- {name}`TauCeti.BrownModel.constContractibleLoopPullbackDoubleLoopHomologyIso` is
{name}`TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso` followed by the map induced by
the homotopy equivalence {name}`TauCeti.basedConstContractibleMoorePathsHomotopyEquiv`. -/
@[simp]
theorem constContractibleLoopPullbackDoubleLoopHomologyIso_hom (n : ℕ) :
    (M.constContractibleLoopPullbackDoubleLoopHomologyIso Q x n).hom =
      (M.constContractibleLoopPullbackHomologyIso Q x n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (basedConstContractibleMoorePathsHomotopyEquiv Q x).toFun)) n := by
  rw [constContractibleLoopPullbackDoubleLoopHomologyIso, Iso.trans_hom,
    HomotopyEquiv.toHomologyIso_hom,
    ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv_hom]

variable {S : Type} {indS : S → ℤ}
  (N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H R S indS)

/-- *The direct map of the constant loops is the map from the double loop space to a point.* Let
{lean}`Q` be a path-connected space, {lean}`x` a point of {lean}`Q`,
$`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)` the DG local system of the inclusion of the constant loop
$`\star` at {lean}`x` into $`\mathcal{L}_0Q`, {lean}`M` and {lean}`N` Brown models at {lean}`x` and
$`\star`, and {lean}`ν` a continuation cocycle lifting the constant loops
$`i_Q : Q \to \mathcal{L}_0Q` up to a homotopy {lean}`k`, as given by
{name}`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. Under the isomorphisms
$`H(Q; i_Q^* \mathcal{F}) \cong H_n(\Omega^2Q)`
({name}`TauCeti.BrownModel.constContractibleLoopPullbackDoubleLoopHomologyIso`) and
$`H(\mathcal{L}_0Q; \mathcal{F}) \cong H_n(pt)` ({name}`TauCeti.BrownModel.fibrationHomologyIso`),
the direct map $`i_{Q^*}` ({name}`TauCeti.RowFiniteContinuationCocycle.directMap`) is the map
induced by $`\Omega^2Q \to pt`, whose kernel is the reduced homology of $`\Omega^2Q`. -/
theorem homologyMap_directMap_constContractibleLoop
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R constContractibleLoop rfl)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R}
    (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (-ind y - 1))
    (hk : ∀ y, cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (k y) +
        rowFiniteSignedMap (R := R)
          (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R)
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) R) k
          ((M.cocycle.map (loopChainMap R constContractibleLoop rfl)).m y) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map constContractibleLoop rfl)
          (M.comparison y) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R) N.comparison (ν.ν y))
    (n : ℕ) :
    homologyMap (ν.directMap (fibrationLocalSystem R
          (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n) ≫
        (N.fibrationHomologyIso
          (ContinuousMap.const Unit (constContractibleLoop x)) n).hom =
      (M.constContractibleLoopPullbackDoubleLoopHomologyIso Q x n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (ContinuousMap.const (Ω (Ω Q x) (Path.refl x)) ()))) n := by
  rw [homologyMap_directMap_fibrationHomologyIso_hom M N ν hk_mem hk]
  simp only [constContractibleLoopPullbackDoubleLoopHomologyIso_hom,
    constContractibleLoopPullbackHomologyIso_hom, Category.assoc, ← homologyMap_comp,
    ← CategoryTheory.Functor.map_comp]
  -- The two sides differ only in their map to `Unit`, and any two such maps are equal.
  exact congrArg (fun f ↦ _ ≫ homologyMap ((normalizedCubicalChainComplex R).map f) n)
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))

/-! ### The kernel of $`i_{Q^*}`: Proposition 5.11

The direct map $`i_{Q^*}` is, under Brown's theorem, the map induced on singular homology by the
inclusion of path spaces
$`P_{\star\to Q} \mathcal{L}_0Q \to P_{\star\to\mathcal{L}_0Q} \mathcal{L}_0Q`
({forward}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`), whose
kernel is computed in {module}`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConstantLoopKernel` and
{module}`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.NonTorsionKernel`. -/

variable {S : Type} {indS : S → ℤ}
  (N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H R S indS)

/-- *The homology of {lean}`Q` with coefficients pulled back along the constant loops, as singular
homology.* For a Brown model {lean}`M` at {lean}`x`, the homology in degree $`-n` of the twisted
complex of {lean}`M` with coefficients in $`i_Q^* \mathcal{F}`,
$`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)`, is isomorphic to the singular homology
$`H_n(P_{\star\to Q} \mathcal{L}_0Q; R)`:
{name}`TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso` followed by the
cubical–simplicial comparison. -/
def constContractibleLoopPullbackSingularHomologyIso (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology (-n) ≅
      ((singularChains R).obj (TopCat.of (BasedConstContractibleMoorePaths Q x))).homology n :=
  M.constContractibleLoopPullbackHomologyIso Q x n ≪≫
    (singularCubicalHomologyIso R (TopCat.of (BasedConstContractibleMoorePaths Q x)) n).symm

/-- {name}`TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso` is
{name}`TauCeti.BrownModel.constContractibleLoopPullbackHomologyIso` followed by the comparison from
cubical to simplicial chains. -/
@[simp]
theorem constContractibleLoopPullbackSingularHomologyIso_hom (n : ℕ) :
    (M.constContractibleLoopPullbackSingularHomologyIso Q x n).hom =
      (M.constContractibleLoopPullbackHomologyIso Q x n).hom ≫
        homologyMap ((cubicalToSingular R).app (TopCat.of (BasedConstContractibleMoorePaths Q x)))
          n := by
  rw [constContractibleLoopPullbackSingularHomologyIso, Iso.trans_hom, Iso.symm_hom,
    singularCubicalHomologyIso_inv]

section DirectMap

variable
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap R constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (k y) +
      rowFiniteSignedMap (R := R)
        (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R)
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) R) k
        ((M.cocycle.map (loopChainMap R constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap R (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R) N.comparison (ν.ν y))
include hk_mem hk

/-- *The direct map of the constant loops is the inclusion of path spaces.* Let {lean}`Q` be a
path-connected space, {lean}`x` a point of {lean}`Q`, $`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)` the
DG local system of the inclusion of the constant loop $`\star` at {lean}`x` into $`\mathcal{L}_0Q`,
{lean}`M` and {lean}`N` Brown models at {lean}`x` and $`\star`, and {lean}`ν` a continuation cocycle
lifting the constant loops $`i_Q : Q \to \mathcal{L}_0Q` up to a homotopy {lean}`k`. Under the
isomorphisms $`H(Q; i_Q^* \mathcal{F}) \cong H_n(P_{\star\to Q} \mathcal{L}_0Q)`
({name}`TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`) and
$`H(\mathcal{L}_0Q; \mathcal{F}) \cong H_n(P_{\star\to\mathcal{L}_0Q} \mathcal{L}_0Q)`
({name}`TauCeti.BrownModel.moorePathFromSingularHomologyIso`), the direct map $`i_{Q^*}` is the map
induced on singular homology by the inclusion
$`P_{\star\to Q} \mathcal{L}_0Q \to P_{\star\to\mathcal{L}_0Q} \mathcal{L}_0Q`
({name}`TauCeti.basedConstContractibleMoorePathsInclusion`). This is the identification of
Barraud–Damian–Humilière–Oancea in the proof of their Proposition 5.11. -/
@[reassoc]
theorem homologyMap_directMap_moorePathFromSingularHomologyIso_hom
    (n : ℕ) :
    homologyMap (ν.directMap (fibrationLocalSystem R
          (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n) ≫
        (N.moorePathFromSingularHomologyIso n).hom =
      (M.constContractibleLoopPullbackSingularHomologyIso Q x n).hom ≫
        homologyMap ((singularChains R).map
          (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) n := by
  -- Compose with the isomorphism induced by the contraction of `P_{⋆→𝓛₀Q} 𝓛₀Q` to a point.
  let e := (ContractibleSpace.hequiv_unit
    (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x))).some
  have h := homologyMap_directMap_fibrationHomologyIso_hom M N ν hk_mem hk
    (ContinuousMap.const Unit (constContractibleLoop x)) n
  refine (cancel_mono (e.singularHomologyIso (ModuleCat.of R R) n).hom).1 ?_
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
  -- The map induced on singular homology is, by definition, the map induced on the homology of the
  -- singular chains (`TauCeti.singularHomologyFunctor_obj_obj`), the form in which the
  -- cubical–simplicial comparison is natural.
  change _ ≫ homologyMap ((singularChains R).map _) n = _ ≫ homologyMap ((singularChains R).map _) n
  rw [Category.assoc,
    moorePathFromSingularHomologyIso_hom_comp_map, ← Category.assoc, h,
    constContractibleLoopPullbackSingularHomologyIso_hom, singularCubicalHomologyIso_inv,
    constContractibleLoopPullbackHomologyIso_hom]
  simp only [Category.assoc, ← homologyMap_comp, ← NatTrans.naturality,
    ← CategoryTheory.Functor.map_comp_assoc]
  -- The two sides differ only in their map to `Unit`, and any two such maps are equal.
  exact congrArg (fun f ↦ _ ≫ homologyMap ((normalizedCubicalChainComplex R).map f ≫ _) n)
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))

/-- *The kernel of the direct map of the constant loops is that of the inclusion of path spaces.* In
the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`, a class
{lean}`z` of $`H(Q; i_Q^* \mathcal{F})` in degree $`-n` is killed by $`i_{Q^*}` exactly when its
image in $`H_n(P_{\star\to Q} \mathcal{L}_0Q; R)` is killed by the inclusion
$`P_{\star\to Q} \mathcal{L}_0Q \to P_{\star\to\mathcal{L}_0Q} \mathcal{L}_0Q`. -/
theorem homologyMap_directMap_constContractibleLoop_eq_zero_iff
    {n : ℕ} (z : (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology (-n)) :
    (homologyMap (ν.directMap (fibrationLocalSystem R
          (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)).hom
        z = 0 ↔
      (homologyMap ((singularChains R).map
          (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) n).hom
        ((M.constContractibleLoopPullbackSingularHomologyIso Q x n).hom z) = 0 := by
  rw [← (N.moorePathFromSingularHomologyIso n).toLinearEquiv.map_eq_zero_iff,
    Iso.toLinearEquiv_apply, ← ModuleCat.comp_apply,
    homologyMap_directMap_moorePathFromSingularHomologyIso_hom Q x M N ν hk_mem hk,
    ModuleCat.comp_apply]

/-- *A class of the path space is killed by the inclusion exactly when its preimage is killed by
$`i_{Q^*}`.* In the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`, the direct
map $`i_{Q^*}` kills the class of $`H(Q; i_Q^* \mathcal{F})` in degree $`-n` corresponding to
$`w \in H_n(P_{\star\to Q} \mathcal{L}_0Q; R)` under
{name}`TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso` exactly when the
inclusion $`P_{\star\to Q} \mathcal{L}_0Q \to P_{\star\to\mathcal{L}_0Q} \mathcal{L}_0Q` kills
{lean}`w`. -/
theorem homologyMap_directMap_constContractibleLoop_inv_eq_zero_iff
    {n : ℕ}
    (w : ((singularChains R).obj (TopCat.of (BasedConstContractibleMoorePaths Q x))).homology n) :
    (homologyMap (ν.directMap (fibrationLocalSystem R
          (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)).hom
        ((M.constContractibleLoopPullbackSingularHomologyIso Q x n).inv w) = 0 ↔
      (homologyMap ((singularChains R).map
          (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) n).hom w = 0 := by
  rw [homologyMap_directMap_constContractibleLoop_eq_zero_iff Q x M N ν hk_mem hk,
    Iso.inv_hom_id_apply]

/-- *$`i_{Q^*}` is injective exactly when the inclusion of path spaces is.* In the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`, the direct
map $`i_{Q^*}` is injective in degree $`-n` exactly when the map induced on $`H_n(-; R)` by the
inclusion $`P_{\star\to Q} \mathcal{L}_0Q \to P_{\star\to\mathcal{L}_0Q} \mathcal{L}_0Q` is
injective. -/
theorem injective_homologyMap_directMap_constContractibleLoop_iff
    (n : ℕ) :
    Function.Injective (homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)).hom ↔
      Function.Injective (homologyMap ((singularChains R).map
        (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) n).hom := by
  let e := (M.constContractibleLoopPullbackSingularHomologyIso Q x n).toLinearEquiv
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  refine ⟨fun h w hw ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz := h (e.symm w)
      ((homologyMap_directMap_constContractibleLoop_inv_eq_zero_iff Q x M N ν hk_mem hk w).2 hw)
    rw [← e.apply_symm_apply w, hz, map_zero]
  · rw [homologyMap_directMap_constContractibleLoop_eq_zero_iff Q x M N ν hk_mem hk] at hz
    exact e.map_eq_zero_iff.1 (h _ hz)

/-- *The kernel of $`i_{Q^*}` is the reduced homology of $`\Omega^2Q`* (the identification in the
proof of Proposition 5.11 of Barraud–Damian–Humilière–Oancea). In the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`, the kernel of
the direct map $`i_{Q^*} : H(Q; i_Q^* \mathcal{F}) \to H(\mathcal{L}_0Q; \mathcal{F})` in degree
$`-n` is isomorphic to the reduced singular homology $`\tilde{H}_n(\Omega^2Q; R)` of the double loop
space $`\Omega^2Q =` {lean}`Ω (Ω Q x) (Path.refl x)`, through the kernel of the inclusion of
path spaces ({name}`TauCeti.kernelBasedConstContractibleMoorePathsInclusionIso`). -/
def kernelHomologyMapDirectMapConstContractibleLoopIso
    (n : ℕ) :
    kernel (homologyMap (ν.directMap (fibrationLocalSystem R
          (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)) ≅
      (reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj
        (TopCat.of (Ω (Ω Q x) (Path.refl x))) :=
  kernel.mapIso _ (((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x)))
      (M.constContractibleLoopPullbackSingularHomologyIso Q x n)
      (N.moorePathFromSingularHomologyIso n)
      (homologyMap_directMap_moorePathFromSingularHomologyIso_hom Q x M N ν hk_mem hk n) ≪≫
    kernelBasedConstContractibleMoorePathsInclusionIso (ModuleCat.of R R) Q x n

/-- Under {name}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`, the
inclusion of the kernel of $`i_{Q^*}` is the map induced on reduced homology by the homotopy inverse
$`\Omega^2Q \to P_{\star\to Q} \mathcal{L}_0Q`, followed by the inclusion of reduced homology and
the inverse of {name}`TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`. -/
@[reassoc]
theorem kernelHomologyMapDirectMapConstContractibleLoopIso_inv_ι (n : ℕ) :
    (kernelHomologyMapDirectMapConstContractibleLoopIso Q x M N ν hk_mem hk n).inv ≫
        kernel.ι _ =
      (reducedSingularHomologyFunctor (ModuleCat.of R R) n).map
          (TopCat.ofHom (basedConstContractibleMoorePathsHomotopyEquiv Q x).invFun) ≫
        (reducedSingularHomologyι (ModuleCat.of R R) n).app
          (TopCat.of (BasedConstContractibleMoorePaths Q x)) ≫
        (M.constContractibleLoopPullbackSingularHomologyIso Q x n).inv := by
  rw [kernelHomologyMapDirectMapConstContractibleLoopIso, Iso.trans_inv, Category.assoc]
  -- The inverse of `kernel.mapIso` is `kernel.map` along the inverse isomorphisms.
  simp only [kernel.mapIso, kernel.lift_ι]
  rw [kernelBasedConstContractibleMoorePathsInclusionIso_inv_ι_assoc]

/-- *Proposition 5.11 of Barraud–Damian–Humilière–Oancea, case $`k = 2`.* In the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`, if
$`\pi_2(Q, x)` is nontrivial, the kernel of the direct map
$`i_{Q^*} : H(Q; i_Q^* \mathcal{F}) \to H(\mathcal{L}_0Q; \mathcal{F})` in degree $`0` contains a
copy of the coefficient ring {lean}`R`; for $`R = \mathbb{Z}` this is an infinite cyclic subgroup.
-/
theorem exists_injective_homologyMap_directMap_constContractibleLoop_zero
    [Nontrivial (π_ 2 Q x)] :
    ∃ f : R →ₗ[R] (M.cocycle.coefficientCochainComplex
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop x))
            (constContractibleLoop x))).isDGRightModule).homology 0,
      Function.Injective f ∧ ∀ r, (homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0).hom
          (f r) = 0 := by
  obtain ⟨g, hg, hg0⟩ := exists_injective_singularHomology_basedConstContractibleMoorePaths_zero
    (R := R) x
  let e := (M.constContractibleLoopPullbackSingularHomologyIso Q x 0).symm.toLinearEquiv
  exact ⟨e.toLinearMap ∘ₗ g, e.injective.comp hg, fun r ↦
    (homologyMap_directMap_constContractibleLoop_inv_eq_zero_iff Q x M N ν hk_mem hk (g r)).2
      (hg0 r)⟩

/-- *The kernel of $`i_{Q^*}` in degree zero is free on the nontrivial elements of $`\pi_2(Q, x)`.*
In the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`, the kernel of
the direct map $`i_{Q^*} : H(Q; i_Q^* \mathcal{F}) \to H(\mathcal{L}_0Q; \mathcal{F})` in degree
$`0` is the reduced homology $`\tilde{H}_0(\Omega^2Q; R)`
({name}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`), the kernel of the
augmentation $`R[\pi_2(Q, x)] \to R`. It is the module of finitely supported families of elements of
{lean}`R` indexed by the nontrivial elements of $`\pi_2(Q, x)`, the family supported at the class of
a double loop $`\gamma` with value $`1` corresponding to $`[\gamma] - [1]`
({forward}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv_symm_single`).
-/
def kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv :
    ↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0)) ≃ₗ[R]
      ({a : π_ 2 Q x // a ≠ 1} →₀ R) :=
  -- The isomorphism for `n = 0` is stated in degree `-(0 : ℕ)`, which is `0` by definition.
  (kernelHomologyMapDirectMapConstContractibleLoopIso Q x M N ν hk_mem hk 0 ≪≫
      doubleLoopSpaceReducedHomology₀Iso (ModuleCat.of R R) x).toLinearEquiv.trans
    (ModuleCat.coprodLinearEquivFinsupp (ModuleCat.of R R) _)

/-- The class of the kernel of $`i_{Q^*}` in degree zero given by the value {lean}`r` at the class
of a nontrivial double loop {lean}`γ` under
{name}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv` is, read
in $`H_0(\Omega^2Q; R)` through
{name}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`, the image of
{lean}`r` under the difference $`[\gamma] - [1]` of the classes of the points {lean}`γ` and $`1`,
that is $`r \cdot ([\gamma] - [1])`. -/
theorem kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv_symm_single
    (γ : Ω (Ω Q x) (Path.refl x)) (h : zerothHomotopyDoubleLoopSpaceEquiv x (.mk γ) ≠ 1) (r : R) :
    (reducedSingularHomologyι (ModuleCat.of R R) 0).app (TopCat.of (Ω (Ω Q x) (Path.refl x)))
        ((kernelHomologyMapDirectMapConstContractibleLoopIso Q x M N ν hk_mem hk 0).hom
          ((kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv Q x M N ν hk_mem
            hk).symm (Finsupp.single ⟨_, h⟩ r))) =
      (singularHomology₀Section (ModuleCat.of R R) (X := TopCat.of (Ω (Ω Q x) (Path.refl x))) γ -
        singularHomology₀Section (ModuleCat.of R R) (X := TopCat.of (Ω (Ω Q x) (Path.refl x)))
          (Path.refl (Path.refl x))).hom r := by
  rw [← ι_doubleLoopSpaceReducedHomology₀Iso_inv_ι (ModuleCat.of R R) x γ h,
    kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv, LinearEquiv.symm_trans_apply,
    ModuleCat.coprodLinearEquivFinsupp_symm_single]
  simp

/-- *The kernel of $`i_{Q^*}` in degree zero is a free module.* In the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`, it has a
basis indexed by the nontrivial elements of $`\pi_2(Q, x)`
({name}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv`). -/
theorem free_kernel_homologyMap_directMap_constContractibleLoop_zero :
    Module.Free R ↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0)) :=
  .of_equiv
    (kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv Q x M N ν hk_mem hk).symm

/-- *The rank of the kernel of $`i_{Q^*}` in degree zero is the number of nontrivial elements of
$`\pi_2(Q, x)`.* In the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`, over a
nontrivial ring. -/
theorem rank_kernel_homologyMap_directMap_constContractibleLoop_zero [Nontrivial R] :
    Module.rank R ↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0)) =
      Cardinal.mk {a : π_ 2 Q x // a ≠ 1} := by
  rw [(kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv Q x M N ν hk_mem hk).rank_eq,
    rank_finsupp_self']

/-- *The dimension of the kernel of $`i_{Q^*}` in degree zero.* In the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`, over a
nontrivial ring, the kernel of the direct map
$`i_{Q^*} : H(Q; i_Q^* \mathcal{F}) \to H(\mathcal{L}_0Q; \mathcal{F})` in degree $`0` has rank one
less than the order of $`\pi_2(Q, x)` when this group is finite: $`\Omega^2Q` has one path component
for each element of $`\pi_2(Q, x)`, and the kernel of the augmentation $`H_0(\Omega^2Q; R) \to R`
has corank one. When $`\pi_2(Q, x)` is infinite, both sides are $`0`. -/
theorem finrank_kernel_homologyMap_directMap_constContractibleLoop_zero [Nontrivial R] :
    Module.finrank R ↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0)) =
      Nat.card (π_ 2 Q x) - 1 := by
  rw [Module.finrank,
    rank_kernel_homologyMap_directMap_constContractibleLoop_zero Q x M N ν hk_mem hk,
    Cardinal.toNat_mk]
  -- The nontrivial elements are the complement of `{1}`.
  exact (Nat.card_coe_set_eq {1}ᶜ).trans (by simp)

/-- *The direct map of the constant loops vanishes in negative cohomological degrees.* In the
setting of {name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom`,
the homology of $`\mathcal{L}_0Q` with coefficients in $`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)` is
that of a point, so $`i_{Q^*}` is zero in degree $`-(n + 1)` and its kernel there is all of
$`H(Q; i_Q^* \mathcal{F})`. -/
theorem homologyMap_directMap_constContractibleLoop_succ_eq_zero (n : ℕ) :
    homologyMap (ν.directMap (fibrationLocalSystem R
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
      (-(n + 1 : ℕ)) = 0 := by
  have h0 : homologyMap ((singularChains R).map
      (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) (n + 1) = 0 :=
    singularHomologyMap_basedConstContractibleMoorePathsInclusion_succ_eq_zero
      (ModuleCat.of R R) Q x n
  rw [← cancel_mono (N.moorePathFromSingularHomologyIso (n + 1)).hom,
    homologyMap_directMap_moorePathFromSingularHomologyIso_hom Q x M N ν hk_mem hk, h0,
    comp_zero, zero_comp]

end DirectMap

/-- *Proposition 5.11 of Barraud–Damian–Humilière–Oancea.* Let {lean}`Q` be a path-connected space,
{lean}`x` a point of {lean}`Q`, $`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)` the DG local system of
the inclusion of the constant loop $`\star` at {lean}`x` into $`\mathcal{L}_0Q`, {lean}`M` and
{lean}`N` Brown models at {lean}`x` and $`\star` over $`\mathbb{Z}`, and {lean}`ν` a continuation
cocycle lifting the constant loops $`i_Q : Q \to \mathcal{L}_0Q` up to a homotopy {lean}`k`, as
given by {name}`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. If the
homotopy groups of {lean}`Q` at {lean}`x` detect the integer {lean}`d`
({name}`TauCeti.HomotopyGroupsDetectDegree`: $`\pi_2(Q, x)` is nontrivial and $`d \ne 0`, or the
first nontrivial group $`\pi_{k+3}(Q, x)` above $`\pi_2` has an element $`a` with $`a^d \ne 1`, or
some $`\pi_{\mathcal{l}+3}(Q, x)` is annihilated by no power of {lean}`d`), then the kernel of the
direct map $`i_{Q^*} : H(Q; i_Q^* \mathcal{F}) \to H(\mathcal{L}_0Q; \mathcal{F})` is not killed by
{lean}`d`: in some degree $`-n` it has an element $`z` with $`d \cdot z \ne 0`. -/
theorem exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop {d : ℤ}
    (hQ : HomotopyGroupsDetectDegree Q x d)
    (M : BrownModel Q x H ℤ P ind)
    (N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H ℤ S indS)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ}
    (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ (-ind y - 1))
    (hk : ∀ y, cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ (k y) +
        rowFiniteSignedMap (R := ℤ)
          (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) ℤ)
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) ℤ) k
          ((M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)).m y) =
      cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
          (M.comparison y) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) ℤ) N.comparison
          (ν.ν y)) :
    ∃ n : ℕ, ∃ z, (homologyMap (ν.directMap (fibrationLocalSystem ℤ
          (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)).hom
        z = 0 ∧ d • z ≠ 0 := by
  obtain ⟨n, w, hw, hdw⟩ : ∃ n, ∃ w : ((singularChains ℤ).obj
        (TopCat.of (BasedConstContractibleMoorePaths Q x))).homology n,
      (homologyMap ((singularChains ℤ).map
        (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) n).hom w = 0 ∧ d • w ≠ 0 :=
    hQ.exists_smul_ne_zero_singularHomology_basedConstContractibleMoorePaths
  refine ⟨n, (M.constContractibleLoopPullbackSingularHomologyIso Q x n).toLinearEquiv.symm w, ?_,
    fun h ↦ hdw ?_⟩
  · exact (homologyMap_directMap_constContractibleLoop_inv_eq_zero_iff Q x M N ν hk_mem hk w).2 hw
  · rwa [← map_zsmul, LinearEquiv.map_eq_zero_iff] at h

/-- *Proposition 5.11 of Barraud–Damian–Humilière–Oancea for aspherical spaces, over $`\mathbb{Z}`.*
In the setting of
{name}`TauCeti.BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop`,
{lean}`Q` is aspherical exactly when the direct map $`i_{Q^*}` is injective in every degree: the
kernel of $`i_{Q^*}` over $`\mathbb{Z}` is nonzero in some degree exactly when {lean}`Q` is not
aspherical. -/
theorem isAspherical_iff_forall_injective_homologyMap_directMap_constContractibleLoop
    (M : BrownModel Q x H ℤ P ind)
    (N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H ℤ S indS)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ}
    (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ (-ind y - 1))
    (hk : ∀ y, cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ (k y) +
        rowFiniteSignedMap (R := ℤ)
          (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) ℤ)
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) ℤ) k
          ((M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)).m y) =
      cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
          (M.comparison y) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) ℤ) N.comparison
          (ν.ν y)) :
    IsAspherical Q x ↔ ∀ n : ℕ, Function.Injective
      (homologyMap (ν.directMap (fibrationLocalSystem ℤ
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-n)).hom := by
  rw [
    isAspherical_iff_forall_injective_singularHomologyMap_basedConstContractibleMoorePathsInclusion]
  exact forall_congr' fun n ↦
    (injective_homologyMap_directMap_constContractibleLoop_iff Q x M N ν hk_mem hk n).symm

/-- *The mod-two kernel of $`i_{Q^*}` is nonzero* (the input to Theorems 5.15 and C of
Barraud–Damian–Humilière–Oancea). In the setting of
{name}`TauCeti.BrownModel.homologyMap_directMap_moorePathFromSingularHomologyIso_hom` over
$`\mathbb{Z}/2`, if $`\pi_2(Q, x)` is nontrivial, or squaring is not surjective on some
$`\pi_{\mathcal{l}+3}(Q, x)`, then the kernel of the direct map $`i_{Q^*}` is nonzero in some
degree. -/
theorem exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two
    (hQ : Nontrivial (π_ 2 Q x) ∨ ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) Q x ↦ a ^ 2)
    (M : BrownModel Q x H (ZMod 2) P ind)
    (N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H (ZMod 2) S indS)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap (ZMod 2) constContractibleLoop rfl)) N.cocycle)
    {k : P →
      cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H (ZMod 2)}
    (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H (ZMod 2) (-ind y - 1))
    (hk : ∀ y, cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H (ZMod 2) (k y) +
        rowFiniteSignedMap (R := ZMod 2)
          (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) (ZMod 2))
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) (ZMod 2)) k
          ((M.cocycle.map (loopChainMap (ZMod 2) constContractibleLoop rfl)).m y) =
      cubicalChainModuleLinearMap (ZMod 2) (MoorePathFrom.map constContractibleLoop rfl)
          (M.comparison y) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) (ZMod 2)) N.comparison
          (ν.ν y)) :
    ∃ n : ℕ, ∃ z, (homologyMap (ν.directMap (fibrationLocalSystem (ZMod 2)
          (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-n)).hom
        z = 0 ∧ z ≠ 0 := by
  obtain ⟨n, w, hw, hw0⟩ : ∃ n, ∃ w : ((singularChains (ZMod 2)).obj
        (TopCat.of (BasedConstContractibleMoorePaths Q x))).homology n,
      (homologyMap ((singularChains (ZMod 2)).map
        (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))) n).hom w = 0 ∧ w ≠ 0 :=
    exists_ne_zero_singularHomology_zmod_two_basedConstContractibleMoorePaths x hQ
  refine ⟨n, (M.constContractibleLoopPullbackSingularHomologyIso Q x n).toLinearEquiv.symm w, ?_,
    (LinearEquiv.map_ne_zero_iff _).2 hw0⟩
  exact (homologyMap_directMap_constContractibleLoop_inv_eq_zero_iff Q x M N ν hk_mem hk w).2 hw

omit [PathConnectedSpace Q] in
/-- *For an aspherical space the direct map of the constant loops is an isomorphism, for every DG
local system.* Let {lean}`Q` be aspherical, {lean}`x` a point of {lean}`Q`, {lean}`M` and {lean}`N`
Brown models at {lean}`x` and at the constant loop $`\star` in $`\mathcal{L}_0Q`, and {lean}`ν` a
continuation cocycle lifting the constant loops $`i_Q : Q \to \mathcal{L}_0Q` up to a homotopy
{lean}`k`, as given by {name}`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`.
Then $`i_Q` is a weak homotopy equivalence, and the direct map
$`i_{Q^*} : H(Q; i_Q^* \mathcal{F}) \to H(\mathcal{L}_0Q; \mathcal{F})` is an isomorphism for every
DG local system {lean}`𝓕` on $`(\mathcal{L}_0Q, \star)`. For the DG local system
$`C_*(\Omega\mathcal{L}_0Q)` of the inclusion of $`\star`, whose $`i_{Q^*}` is the map
$`H_*(\Omega^2Q) \to H_*(pt)`
({name}`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop`), this reflects that
$`\Omega^2Q` is weakly contractible. -/
theorem quasiIso_directMap_constContractibleLoop (hQ : IsAspherical Q x)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R constContractibleLoop rfl)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R}
    (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (-ind y - 1))
    (hk : ∀ y, cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H R (k y) +
        rowFiniteSignedMap (R := R)
          (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R)
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) R) k
          ((M.cocycle.map (loopChainMap R constContractibleLoop rfl)).m y) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map constContractibleLoop rfl)
          (M.comparison y) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) R) N.comparison (ν.ν y))
    (𝓕 : DGLocalSystem.{uM} (contractibleLoops Q) (constContractibleLoop x) R) :
    QuasiIso (ν.directMap 𝓕) :=
  M.quasiIso_directMap N
    (hQ.isWeakHomotopyEquivalence_constContractibleLoop.mooreLoopSpaceMap rfl) ν hk_mem hk 𝓕

end BrownModel

namespace BrownModel

variable {Q x} [PathConnectedSpace Q] {H : Type*} {P S : Type} {ind : P → ℤ} {indS : S → ℤ}

section Integral

variable {M : BrownModel Q x H ℤ P ind}
  {N : BrownModel (contractibleLoops Q) (constContractibleLoop x) H ℤ S indS}
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops Q) (constContractibleLoop x)) H ℤ (k y) +
      rowFiniteSignedMap (R := ℤ)
        (A := loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) ℤ)
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops Q) (constContractibleLoop x)) ℤ) k
        ((M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops Q) (constContractibleLoop x) ℤ) N.comparison (ν.ν y))

include hk_mem hk

/-- *Proposition 5.11 of Barraud–Damian–Humilière–Oancea, case $`k > 2`.* Let {lean}`Q` be a
path-connected space, {lean}`x` a point of {lean}`Q`, $`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)` the
DG local system of the inclusion of the constant loop $`\star` at {lean}`x` into $`\mathcal{L}_0Q`,
{lean}`M` and {lean}`N` Brown models at {lean}`x` and $`\star` over $`\mathbb{Z}`, and {lean}`ν` a
continuation cocycle lifting the constant loops $`i_Q : Q \to \mathcal{L}_0Q` up to a homotopy
{lean}`k`. If $`\pi_{j+2}(Q, x)` vanishes for $`j \le n`, the first possibly nontrivial higher
homotopy group being $`\pi_{n+3}(Q, x)`, then the kernel of the direct map
$`i_{Q^*} : H(Q; i_Q^* \mathcal{F}) \to H(\mathcal{L}_0Q; \mathcal{F})` in degree $`-(n + 1)`, which
is the whole group $`H(Q; i_Q^* \mathcal{F})` there
({name}`TauCeti.BrownModel.homologyMap_directMap_constContractibleLoop_succ_eq_zero`), is isomorphic
to $`\pi_{n+3}(Q, x)`. -/
def kernelHomologyMapDirectMapConstContractibleLoopAddEquiv (n : ℕ)
    (hQ : ∀ j ≤ n, Subsingleton (π_ (j + 2) Q x)) :
    Additive (π_ (n + 3) Q x) ≃+ ↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ))) : ModuleCat.{0} ℤ) :=
  (basedConstContractibleMoorePathsHomologyAddEquiv x n hQ).trans
    (kernelIsoOfEq
        (homologyMap_directMap_constContractibleLoop_succ_eq_zero Q x M N ν hk_mem hk n) ≪≫
      kernelZeroIsoSource ≪≫
      M.constContractibleLoopPullbackSingularHomologyIso Q x (n + 1)).symm.toLinearEquiv.toAddEquiv

/-- {name}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv`, followed by
the inclusion of the kernel of $`i_{Q^*}`, is the Hurewicz isomorphism
{name}`TauCeti.basedConstContractibleMoorePathsHomologyAddEquiv` of the path space
$`P_{\star\to Q} \mathcal{L}_0Q`, followed by the inverse of
{name}`TauCeti.BrownModel.constContractibleLoopPullbackSingularHomologyIso`. -/
theorem kernel_ι_kernelHomologyMapDirectMapConstContractibleLoopAddEquiv_apply (n : ℕ)
    (hQ : ∀ j ≤ n, Subsingleton (π_ (j + 2) Q x)) (a : Additive (π_ (n + 3) Q x)) :
    kernel.ι (homologyMap (ν.directMap (fibrationLocalSystem ℤ
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ)))
        (kernelHomologyMapDirectMapConstContractibleLoopAddEquiv ν hk_mem hk n hQ a) =
      (M.constContractibleLoopPullbackSingularHomologyIso Q x (n + 1)).inv
        (basedConstContractibleMoorePathsHomologyAddEquiv x n hQ a) := by
  have h : (kernelIsoOfEq
      (homologyMap_directMap_constContractibleLoop_succ_eq_zero Q x M N ν hk_mem hk n) ≪≫
      kernelZeroIsoSource ≪≫ M.constContractibleLoopPullbackSingularHomologyIso Q x (n + 1)).inv ≫
        kernel.ι _ = (M.constContractibleLoopPullbackSingularHomologyIso Q x (n + 1)).inv := by
    simp [kernelZeroIsoSource_inv]
  exact ConcreteCategory.congr_hom h _

end Integral

end BrownModel

end TauCeti
