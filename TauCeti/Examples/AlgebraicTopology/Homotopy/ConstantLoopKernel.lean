/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConstantLoopKernel
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.NonTorsionKernel
public import TauCeti.AlgebraicTopology.PathComponent
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.EilenbergMacLane
import TauCeti.Geometry.Sphere.Connected

set_option doc.verso true

/-!
# Checks of the kernel of the constant loops on tori, spheres and two points

Let $`Q` be a space with a point $`x`, $`\mathcal{L}_0Q` its contractible free loops and
$`i_Q : Q \to \mathcal{L}_0Q` the constant loops. For the DG local system of the path fibration of
$`\mathcal{L}_0Q`, Barraud, Damian, Humilière and Oancea identify $`i_{Q^*}` with the map induced on
homology by the inclusion
$`P_{\star\to Q}\mathcal{L}_0Q \to P_{\star\to\mathcal{L}_0Q}\mathcal{L}_0Q` of the total spaces,
whose kernel is the reduced homology of the double loop space $`\Omega^2Q`
({name}`TauCeti.kernelBasedConstContractibleMoorePathsInclusionIso`). Lemma 3.41 of their paper says
that a path-connected $`Q` is aspherical exactly when $`\Omega^2Q` has the homology of a point
({name}`TauCeti.isAspherical_iff_doubleLoopSpace_singularHomology`), and Proposition 5.11 produces
elements of this kernel from the first nontrivial higher homotopy group. This file checks these
statements on examples.

* *Tori.* $`T^r = (\operatorname{Fin}(r) \to \operatorname{Circle})` is aspherical
  ({name}`Circle.isAspherical_pi`), so $`\Omega^2T^r` is path connected with vanishing
  positive-degree homology, the inclusion of path spaces is injective on homology, and $`i_{T^r}`
  induces isomorphisms on ordinary homology.
* *The choice of coefficients matters.* On ordinary homology, the homology with coefficients pulled
  back along the augmentation of the loop chains, $`i_{Q^*}` is split injective for every $`Q`,
  since evaluation at the basepoint is a retraction
  ({name}`TauCeti.isSplitMono_constContractibleLoop`). For $`Q = S^2` its kernel is therefore zero,
  although $`\pi_2(S^2) \ne 0`; with the coefficients of the path fibration, the kernel of the
  inclusion of path spaces in degree zero contains a copy of $`\mathbb{Z}`, so it is not injective.
  A form of Proposition 5.11 for unspecified coefficients would be false.
* *Lemma 3.41 on $`S^2` and $`S^3`.* $`\Omega^2S^2` is not path connected, since
  $`\pi_2(S^2) \cong \mathbb{Z}`, so $`S^2` is not aspherical. $`\Omega^2S^3` is path connected, but
  $`\pi_3(S^3) \cong \mathbb{Z}` is annihilated by no power of $`2`, so by the third case of
  Proposition 5.11 for $`d = 2` some class in the kernel of the inclusion of path spaces is not
  killed by $`2`.
* *The kernel of $`i_{S^3*}` is $`H_1(\Omega^2S^3) = \pi_3(S^3) = \mathbb{Z}`.* Since
  $`\pi_2(S^3) = 0`, the first homology of $`\Omega^2S^3` is $`\pi_3(S^3) \cong \mathbb{Z}`.
  Computed through Brown models of $`S^3` and of $`\mathcal{L}_0S^3` and any continuation cocycle
  lifting the constant loops, the kernel of the direct map $`i_{S^3*}` in degree $`-1` is infinite
  cyclic, so $`i_{S^3*}` is not injective there. Such Brown models and cocycles exist, so this does
  not hold vacuously. This is the kernel that the cotangent criterion of
  Barraud–Damian–Humilière–Oancea compares with the kernel of the shriek map $`\pi_{U!}` of a domain
  $`U \subseteq D\cdot S^3`; for a codisc tube around the graph of a one-form, which misses the zero
  section, $`\pi_{U!}` with classical coefficients is bijective
  ({module -checked}`TauCeti.Examples.Geometry.Symplectic.Cotangent.ThreeSphereTube`).
* *The third case needs $`\pi_2(Q) = 0` in the source's proof.* On $`S^2` the contractible loops
  $`\Omega_0S^2` have fundamental group $`\pi_2(S^2) \cong \mathbb{Z}`, so they are not simply
  connected, and Serre's Hurewicz theorem modulo a class of groups, which the source applies to
  $`\Omega_0Q`, does not apply. On $`S^2` the first case holds instead: a copy of $`\mathbb{Z}` in
  degree zero.
* *The third case asks for a group annihilated by no power of $`d`.* For $`d = 2` the group
  $`\mathbb{Z}/4` is not $`2`-torsion, but $`2^2` kills it. So if every higher homotopy group of
  $`Q` is $`\mathbb{Z}/4` or trivial, the third alternative of
  {name}`TauCeti.HomotopyGroupsDetectDegree` fails for $`d = 2`, although such a $`Q` satisfies the
  weaker reading "some $`\pi_{\mathcal{l}}(Q)`, $`\mathcal{l} \ge 3`, is not $`d`-torsion".
* *Path-connectedness is needed in Lemma 3.41.* For the two-point space {name}`Bool`, every path is
  constant, so $`\Omega^2\operatorname{Bool}` is a point and has the homology of a point, and the
  inclusion of path spaces is injective on homology. But {name}`Bool` is not path connected, hence
  not aspherical. So neither Lemma 3.41 nor its form through the kernel of the inclusion of path
  spaces holds without its hypothesis that the space is path connected.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Lemma 3.41, Proposition 5.11 and its
  proof.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module
open scoped Topology Topology.Homotopy

namespace TauCeti

/-! ### Tori -/

/-- *The double loop space of a torus has the homology of a point*: `Ω²T^r` is path connected,
and its integral homology vanishes in every positive degree, since `T^r` is aspherical. -/
example (r : ℕ) :
    PathConnectedSpace (Ω (Ω (Fin r → Circle) 1) (Path.refl 1)) ∧
      ∀ m ≠ 0, IsZero (((singularChains ℤ).obj
        (TopCat.of (Ω (Ω (Fin r → Circle) 1) (Path.refl 1)))).homology m) :=
  (isAspherical_iff_doubleLoopSpace_singularHomology 1).1 (Circle.isAspherical_pi 1)

/-- *On a torus the kernel of the inclusion of path spaces vanishes*: the inclusion
`P_{⋆→T^r} 𝓛₀T^r → P_{⋆→𝓛₀T^r} 𝓛₀T^r` is injective on homology in every degree. -/
example (r n : ℕ) :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (basedConstContractibleMoorePathsInclusion (Fin r → Circle) 1))).hom :=
  (Circle.isAspherical_pi 1).injective_singularHomologyMap_basedConstContractibleMoorePathsInclusion
    n

/-- *On a torus the constant loops induce isomorphisms on ordinary homology*, since they are a
weak homotopy equivalence `T^r → 𝓛₀T^r`. -/
example (r n : ℕ) (M : ModuleCat.{0} ℤ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M).map
      (TopCat.ofHom (constContractibleLoop (Q := Fin r → Circle)))) :=
  (Circle.isAspherical_pi 1).isIso_singularHomologyMap_constContractibleLoop M n

/-! ### The two-sphere: the choice of coefficients matters -/

section TwoSphere

variable (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- *With ordinary coefficients, `i_{S²*}` is injective*: the constant loops `S² → 𝓛₀S²` are
injective on integral homology in every degree, although `π₂(S²) ≠ 0`. -/
example (n : ℕ) :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (constContractibleLoop (Q := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- *With the coefficients of the path fibration, the kernel of `i_{S²*}` contains `ℤ` in degree
zero*: there is an injective linear map from `ℤ` into `H₀(P_{⋆→S²} 𝓛₀S²; ℤ)` whose image is
killed by the inclusion of path spaces. -/
example :
    ∃ f : ℤ →ₗ[ℤ] ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (BasedConstContractibleMoorePaths (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x)),
      Function.Injective f ∧ ∀ r, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (basedConstContractibleMoorePathsInclusion
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x))).hom (f r) = 0 :=
  have := nontrivial_homotopyGroup_sphere (n := 0) finrank_euclideanSpace_fin x
  exists_injective_singularHomology_basedConstContractibleMoorePaths_zero x

/-- *With the coefficients of the path fibration, `i_{S²*}` is not injective*: the inclusion of
path spaces `P_{⋆→S²} 𝓛₀S² → P_{⋆→𝓛₀S²} 𝓛₀S²` is not injective on `H₀(-; ℤ)`. -/
example :
    ¬Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (basedConstContractibleMoorePathsInclusion
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x))).hom := by
  intro h
  have := nontrivial_homotopyGroup_sphere (n := 0) finrank_euclideanSpace_fin x
  obtain ⟨f, hf, hf0⟩ := exists_injective_singularHomology_basedConstContractibleMoorePaths_zero
    (R := ℤ) x
  exact one_ne_zero (hf ((h ((hf0 1).trans (map_zero _).symm)).trans (map_zero f).symm))

/-- *`Ω²S²` is not path connected*, since its path components are `π₂(S²) ≅ ℤ`; so `S²` is not
aspherical, as Lemma 3.41 predicts. -/
example : ¬PathConnectedSpace (Ω (Ω (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x) (Path.refl x)) ∧
    ¬IsAspherical (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x := by
  have := nontrivial_homotopyGroup_sphere (n := 0) finrank_euclideanSpace_fin x
  rw [pathConnectedSpace_doubleLoopSpace_iff]
  exact ⟨not_subsingleton _, fun h ↦ not_subsingleton _ (h.subsingleton_homotopyGroup 0)⟩

/-- *The contractible loops of `S²` have fundamental group `ℤ`*: `π₁(Ω₀S²) ≅ π₂(S²) ≅ ℤ`, through
the inclusion of the path component `Ω₀S²` of the constant loop into `ΩS²`. -/
example : Nonempty (FundamentalGroup (pathComponent (Path.refl x)) (pathComponentSelf _) ≃*
    Multiplicative ℤ) :=
  ⟨(FundamentalGroup.pathComponentMulEquiv _ _).trans <|
    HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv.trans <| AddEquiv.toMultiplicativeRight
      (homotopyGroupSphereAddEquivOfFinrankEq (n := 0) finrank_euclideanSpace_fin x)⟩

/-- *The contractible loops of `S²` are not simply connected*, since `π₂(S²)` is nontrivial. So
the third case of Proposition 5.11, whose proof applies Serre's Hurewicz theorem modulo a class to
`Ω₀Q`, cannot run its argument on `S²`. -/
example : ¬SimplyConnectedSpace (pathComponent (Path.refl x)) := by
  have := nontrivial_homotopyGroup_sphere (n := 0) finrank_euclideanSpace_fin x
  rw [simplyConnectedSpace_pathComponent_iff,
    HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv.toEquiv.subsingleton_congr]
  exact not_subsingleton _

end TwoSphere

/-! ### The three-sphere: the third case of Proposition 5.11 -/

section ThreeSphere

variable (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- *`Ω²S³` is path connected*, since `π₂(S³) = 0`. -/
example : PathConnectedSpace (Ω (Ω (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x) (Path.refl x)) :=
  (pathConnectedSpace_doubleLoopSpace_iff x).2
    (subsingleton_homotopyGroup_sphere_of_lt (finrank_euclideanSpace_fin (n := 4)) (by simp) x)

/-- *On `S³` the kernel of the inclusion of path spaces is not `2`-torsion*: some integral
homology class of `P_{⋆→S³} 𝓛₀S³` killed by the inclusion into `P_{⋆→𝓛₀S³} 𝓛₀S³` is not killed by
`2`. The homotopy groups of `S³` detect the degree `2` through the third case of Proposition 5.11:
`π₃(S³) ≅ ℤ` is annihilated by no power `2 ^ m`, since no such power of its generator is trivial. -/
example : ∃ i, ∃ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (BasedConstContractibleMoorePaths (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x)),
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (basedConstContractibleMoorePathsInclusion
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x))).hom z = 0 ∧ (2 : ℤ) • z ≠ 0 := by
  let e := homotopyGroupSphereAddEquivOfFinrankEq (n := 1) (finrank_euclideanSpace_fin (n := 4)) x
  have hd : HomotopyGroupsDetectDegree (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x 2 :=
    .of_forall_exists_zpow_pow_ne_one (ℓ := 0) fun m _ ↦ ⟨Additive.toMul (e.symm 1), fun h ↦ by
      have h' := congrArg (fun a ↦ e (Additive.ofMul a)) h
      simp at h'⟩
  exact hd.exists_smul_ne_zero_singularHomology_basedConstContractibleMoorePaths

/-- *`H₁(Ω²S³; ℤ) ≅ π₃(S³) ≅ ℤ`*: the double loop space of `S³` is path connected, so its first
homology is the abelianized fundamental group `π₁(Ω²S³) ≅ π₃(S³)`, which is infinite cyclic. -/
example : Nonempty (((singularChains ℤ).obj
    (TopCat.of (Ω (Ω (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x) (Path.refl x)))).homology 1 ≃+
      ℤ) :=
  have := (pathConnectedSpace_doubleLoopSpace_iff x).2
    (subsingleton_homotopyGroup_sphere_of_lt (finrank_euclideanSpace_fin (n := 4)) (by simp) x)
  ⟨((pathLoopSpaceFirstHomologyAddEquiv (Path.refl x)).symm.trans
      (HomotopyGroup.pathLoopSpaceMulEquiv
        (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1).toAdditive).trans
    (homotopyGroupSphereAddEquivOfFinrankEq (n := 1) (finrank_euclideanSpace_fin (n := 4)) x)⟩

/-- *The kernel of $`i_{S^3*}` is $`\pi_3(S^3) \cong \mathbb{Z}` in degree $`-1`.* Let
$`\mathcal{F} = C_*(\Omega\mathcal{L}_0S^3)` be the DG local system of the inclusion of the constant
loop at {lean}`x` into the contractible loops $`\mathcal{L}_0S^3`, and compute
$`i_{S^3*} : H(S^3; i^*\mathcal{F}) \to H(\mathcal{L}_0S^3; \mathcal{F})` through Brown models
{lean}`M` and {lean}`N` over $`\mathbb{Z}` and a continuation cocycle {lean}`ν` lifting the constant
loops up to a homotopy {lean}`k`. Since $`\pi_2(S^3) = 0`, the kernel of $`i_{S^3*}` in
cohomological degree $`-1`, that is in homological degree $`1`, is $`\pi_3(S^3) \cong \mathbb{Z}`,
the double loop space homology $`H_1(\Omega^2S^3)` of the previous example. This holds for every
choice of {lean}`M`, {lean}`N`, {lean}`ν` and {lean}`k`. -/
private def threeSphereKernelAddEquiv {H : Type*} {P S : Type} {ind : P → ℤ} {indS : S → ℤ}
    {M : BrownModel (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x H ℤ P ind}
    {N : BrownModel (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (constContractibleLoop x) H ℤ S indS}
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)) N.cocycle)
    {k : P → cubicalChainModule
      (MoorePathFrom (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (constContractibleLoop x)) H ℤ}
    (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (constContractibleLoop x)) H ℤ (-ind y - 1))
    (hk : ∀ y, cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (constContractibleLoop x)) H ℤ (k y) +
        rowFiniteSignedMap (R := ℤ)
          (A := loopChainAlgebra (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
            (constContractibleLoop x) ℤ)
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
              (constContractibleLoop x)) ℤ) k
          ((M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)).m y) =
      cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
          (M.comparison y) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
            (constContractibleLoop x) ℤ) N.comparison (ν.ν y)) :
    ↑(kernel (HomologicalComplex.homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(0 + 1 : ℕ))) : ModuleCat.{0} ℤ) ≃+ ℤ :=
  (BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv ν hk_mem hk 0
      fun j hj ↦ subsingleton_homotopyGroup_sphere_of_lt (finrank_euclideanSpace_fin (n := 4))
        (by simp; omega) x).symm.trans
    (homotopyGroupSphereAddEquivOfFinrankEq (n := 1) (finrank_euclideanSpace_fin (n := 4)) x)

/-- *The kernel of `i_{S³*}` is nonzero, and the data computing it exist.* `S³` and its
contractible loops have Brown models over `ℤ` (`TauCeti.nonempty_brownModel`), and the constant
loops lift to a continuation cocycle between them
(`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`), so the isomorphism
`ker i_{S³*} ≅ ℤ` in degree `-1` above is not vacuous. With these data, `i_{S³*}` is not
injective on `H(S³; i^* 𝓕)` in degree `-1`. -/
example : ∃ (P S : Type) (ind : P → ℤ) (indS : S → ℤ)
    (M : BrownModel (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x Unit ℤ P ind)
    (N : BrownModel (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (constContractibleLoop x) Unit ℤ S indS)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)) N.cocycle),
    Nonempty (↑(kernel (HomologicalComplex.homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(0 + 1 : ℕ))) : ModuleCat.{0} ℤ) ≃+ ℤ) ∧
      ¬Function.Injective (HomologicalComplex.homologyMap (ν.directMap (fibrationLocalSystem ℤ
        (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
          (-(0 + 1 : ℕ))).hom := by
  obtain ⟨P, ind, ⟨M⟩⟩ := nonempty_brownModel Unit ℤ x
  obtain ⟨S, indS, ⟨N⟩⟩ := nonempty_brownModel Unit ℤ (constContractibleLoop x)
  obtain ⟨ν, k, hk_mem, hk⟩ :=
    M.exists_rowFiniteContinuationCocycle_map_homotopy N constContractibleLoop rfl
  let e := threeSphereKernelAddEquiv x ν hk_mem hk
  refine ⟨P, S, ind, indS, M, N, ν, ⟨e⟩, fun hinj ↦ ?_⟩
  -- The kernel of an injective map is zero, but `e` identifies it with `ℤ`.
  have := (ModuleCat.mono_iff_injective _).2 hinj
  exact one_ne_zero (e.symm.injective
    (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero (isZero_kernel_of_mono _)) _ _))

end ThreeSphere

/-! ### $`\mathbb{Z}/4`: annihilated by a power of $`2`, but not by $`2` -/

/-- *`ℤ/4` is not `2`-torsion, but it is annihilated by `2²`.* So it lies in the class of groups
annihilated by some power of `2`. -/
example : ¬Module.IsTorsionBy ℤ (ZMod 4) 2 ∧
    AddCommGrpCat.isKilledBySomePower 2 (AddCommGrpCat.of (ZMod 4)) := by
  refine ⟨fun h ↦ absurd (h (x := 1)) (by decide),
    (AddCommGrpCat.prop_isKilledBySomePower_iff _ _).2 ⟨2, fun a ↦ ?_⟩⟩
  fin_cases a <;> decide

/-- *Higher homotopy groups of exponent dividing `4` fail the third alternative for `d = 2`.* If
every element of every `π_{ℓ+3}(Q, x)` satisfies `a⁴ = 1`, as when each of these groups is `ℤ/4`
or trivial, then the power `2²` kills them all, so the third alternative of
`TauCeti.HomotopyGroupsDetectDegree Q x 2` fails, although `ℤ/4` is not `2`-torsion. -/
example {Q : Type} [TopologicalSpace Q] (x : Q) (h : ∀ ℓ, ∀ a : π_ (ℓ + 3) Q x, a ^ 4 = 1) :
    ¬∃ ℓ : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ a : π_ (ℓ + 3) Q x, a ^ ((2 : ℤ) ^ m) ≠ 1 := fun ⟨ℓ, hℓ⟩ ↦
  not_forall_exists_zpow_pow_ne_one_of_isKilledBySomePower
    ((AddCommGrpCat.prop_isKilledBySomePower_iff _ _).2
      ⟨2, fun (a : Additive (π_ (ℓ + 3) Q x)) ↦ by
        rw [← ofMul_toMul a, ← ofMul_zpow]
        simp [h]⟩) dvd_rfl hℓ

/-! ### Two points: path-connectedness is needed -/

section TwoPoints

/-- Every loop in {name}`Bool` is constant, and so is every loop of loops. -/
local instance : TotallyDisconnectedSpace (Ω Bool false) :=
  ⟨fun _ _ _ ↦ Set.subsingleton_of_subsingleton⟩

/-- {name}`Bool` is not path connected, hence not aspherical. -/
private theorem not_isAspherical_bool : ¬IsAspherical Bool false := fun h ↦
  Bool.false_ne_true <| have := h.pathConnectedSpace
    isPreconnected_univ.subsingleton (Set.mem_univ _) (Set.mem_univ _)

/-- *Lemma 3.41 needs path-connectedness*: without the hypothesis that the space is path
connected, asphericity is not equivalent to the double loop space having the homology of a point.
The two-point space is a counterexample: its double loop space is a point, and it is not
aspherical. -/
example : ¬∀ (X : Type) [TopologicalSpace X] (x : X), IsAspherical X x ↔
    PathConnectedSpace (Ω (Ω X x) (Path.refl x)) ∧
      ∀ m ≠ 0,
        IsZero (((singularChains ℤ).obj (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology m) := by
  refine fun h ↦ not_isAspherical_bool <| (h Bool false).2 ⟨inferInstance, fun m hm ↦ ?_⟩
  rw [← singularHomologyFunctor_obj_obj]
  exact isZero_singularHomologyFunctor_of_contractibleSpace _ _ hm

/-- *The characterization of asphericity through the kernel of the inclusion of path spaces needs
path-connectedness*: on the two-point space the inclusion `P_{⋆→Q} 𝓛₀Q → P_{⋆→𝓛₀Q} 𝓛₀Q` is
injective on integral homology in every degree, since its kernel is the reduced homology of the
double loop space, which is a point; but the space is not aspherical. -/
example : ¬∀ (Q : Type) [TopologicalSpace Q] (x : Q), IsAspherical Q x ↔ ∀ n, Function.Injective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (basedConstContractibleMoorePathsInclusion Q x))).hom := by
  refine fun h ↦ not_isAspherical_bool <| (h Bool false).2 fun n ↦ ?_
  rw [← ModuleCat.mono_iff_injective]
  exact Preadditive.mono_of_isZero_kernel _
    ((kernelBasedConstContractibleMoorePathsInclusionIso (ModuleCat.of ℤ ℤ) Bool false
      n).isZero_iff.2 (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ n))

end TwoPoints

end TauCeti
