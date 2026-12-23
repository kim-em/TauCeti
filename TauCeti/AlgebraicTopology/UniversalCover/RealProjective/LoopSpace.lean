/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.Covering.LoopSpace
public import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import scripts.DocRoles

set_option doc.verso true

/-!
# The contractible loops of real projective space

For $`n \ge 2` the projection $`S^n \to \mathbb{R}P^n` is a covering map out of a simply connected
space, so its loop map identifies the loop space $`\Omega S^n` with the space
$`\Omega_0\mathbb{R}P^n` of contractible loops of $`\mathbb{R}P^n`, the path component of the
constant loop in $`\Omega\mathbb{R}P^n`
({forward}`TauCeti.RealProjectiveSpace.loopSpaceSphereHomeomorph`), and likewise for the Moore loops
({forward}`TauCeti.RealProjectiveSpace.mooreLoopSpaceSphereHomeomorph`). The homology of
$`\Omega S^n` ({name}`TauCeti.singularHomologyLoopSpaceSphereIso`) then computes that of
$`\Omega_0\mathbb{R}P^n` with coefficients in any ring $`R`: it is $`R` in the degrees divisible by
$`n - 1` ({forward}`TauCeti.RealProjectiveSpace.singularHomologyPathComponentLoopSpaceIso`) and zero
in the others
({forward}`TauCeti.RealProjectiveSpace.isZero_singularHomology_pathComponent_loopSpace`).

This is the check, in the proof of Theorem C of Barraud–Damian–Humilière–Oancea, that the mod-two
vanishing theorem is applied to $`\Omega_0Q` and not to $`Q`. For the non-orientable
$`Q = \mathbb{R}P^4`, which is not simply connected, $`\Omega_0\mathbb{R}P^4` is homeomorphic to
$`\Omega S^4`, and its mod-two homology in degree $`3` is $`\mathbb{F}_2`, not zero
({forward}`TauCeti.RealProjectiveSpace.nontrivial_singularHomology_pathComponent_loopSpace` with
$`n = 4` and {forward_lean}`R = ZMod 2`): the reduced mod-two homology of the contractible loops
does not vanish, as Theorem C requires.

The whole loop space $`\Omega\mathbb{R}P^n` is not a loop space of $`S^n`: a loop of
$`\mathbb{R}P^n` whose lift from $`x` ends at $`-x` is not in the image of the loop map, and
$`\Omega\mathbb{R}P^n` has two path components, one for each element of
$`\pi_1(\mathbb{R}P^n) = \mathbb{Z}/2`.

## Main results

* {forward}`TauCeti.RealProjectiveSpace.loopSpaceSphereHomeomorph`,
  {forward}`TauCeti.RealProjectiveSpace.mooreLoopSpaceSphereHomeomorph`: $`\Omega S^n` is
  homeomorphic to $`\Omega_0\mathbb{R}P^n` for $`n \ge 2`.
* {forward}`TauCeti.RealProjectiveSpace.singularHomologyPathComponentLoopSpaceIso`,
  {forward}`TauCeti.RealProjectiveSpace.singularHomologyPathComponentMooreLoopSpaceIso`:
  $`H_{j(n-1)}(\Omega_0\mathbb{R}P^n; R) \cong R`.
* {forward}`TauCeti.RealProjectiveSpace.isZero_singularHomology_pathComponent_loopSpace`,
  {forward}`TauCeti.RealProjectiveSpace.isZero_singularHomology_pathComponent_mooreLoopSpace`: the
  homology of $`\Omega_0\mathbb{R}P^n` vanishes in the degrees not divisible by $`n - 1`.
* {forward}`TauCeti.RealProjectiveSpace.nontrivial_singularHomology_pathComponent_loopSpace`,
  {forward}`TauCeti.RealProjectiveSpace.nontrivial_singularHomology_pathComponent_mooreLoopSpace`:
  $`H_{n-1}(\Omega_0\mathbb{R}P^n; R)` is nonzero for a nontrivial ring $`R`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, proof of Theorem 5.15.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Example 1.43 and
  Proposition 4.1.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module AlgebraicTopology
open scoped Topology.Homotopy

namespace TauCeti

namespace RealProjectiveSpace

variable {n : ℕ} (hn : 2 ≤ n) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- *The contractible loops of $`\mathbb{R}P^n` are the loops of $`S^n`*: for $`n \ge 2`, the loop
map of the projection $`S^n \to \mathbb{R}P^n` is a homeomorphism from the loop space of $`S^n` at
{lean}`x` onto the path component of the constant loop in the loop space of $`\mathbb{R}P^n` at the
image of {lean}`x`. -/
def loopSpaceSphereHomeomorph :
    Ω (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃ₜ pathComponent (Path.refl (mk n x)) :=
  have := pathConnectedSpace_loopSpace_sphere finrank_euclideanSpace_fin hn x
  (isCoveringMap_mk n).loopSpaceHomeomorph x

@[simp]
theorem coe_loopSpaceSphereHomeomorph_apply
    (γ : Ω (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x) :
    (loopSpaceSphereHomeomorph hn x γ : Ω (RealProjectiveSpace n) (mk n x)) =
      γ.map (continuous_mk n) :=
  have := pathConnectedSpace_loopSpace_sphere finrank_euclideanSpace_fin hn x
  (isCoveringMap_mk n).coe_loopSpaceHomeomorph_apply x γ

/-- The inverse of {name}`loopSpaceSphereHomeomorph` lifts a contractible loop of $`\mathbb{R}P^n`
to $`S^n`: the lift lies over it. -/
@[simp]
theorem map_loopSpaceSphereHomeomorph_symm_apply (δ : pathComponent (Path.refl (mk n x))) :
    ((loopSpaceSphereHomeomorph hn x).symm δ).map (continuous_mk n) = δ :=
  have := pathConnectedSpace_loopSpace_sphere finrank_euclideanSpace_fin hn x
  (isCoveringMap_mk n).map_loopSpaceHomeomorph_symm_apply x δ

/-- *The contractible Moore loops of $`\mathbb{R}P^n` are the Moore loops of $`S^n`*: for
$`n \ge 2`, the Moore loop map of the projection $`S^n \to \mathbb{R}P^n` is a homeomorphism from
the Moore loop space of $`S^n` at {lean}`x` onto the path component of the unit in the Moore loop
space of $`\mathbb{R}P^n` at the image of {lean}`x`. -/
def mooreLoopSpaceSphereHomeomorph :
    MooreLoopSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃ₜ
      pathComponent (1 : MooreLoopSpace (RealProjectiveSpace n) (mk n x)) :=
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  IsCoveringMap.mooreLoopSpaceHomeomorph (p := ⟨mk n, continuous_mk n⟩) (isCoveringMap_mk n) x

@[simp]
theorem coe_mooreLoopSpaceSphereHomeomorph_apply
    (γ : MooreLoopSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x) :
    (mooreLoopSpaceSphereHomeomorph hn x γ : MooreLoopSpace (RealProjectiveSpace n) (mk n x)) =
      MooreLoopSpace.map ⟨mk n, continuous_mk n⟩ rfl γ :=
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  IsCoveringMap.coe_mooreLoopSpaceHomeomorph_apply (p := ⟨mk n, continuous_mk n⟩)
    (isCoveringMap_mk n) x γ

/-- The inverse of {name}`mooreLoopSpaceSphereHomeomorph` lifts a contractible Moore loop of
$`\mathbb{R}P^n` to $`S^n`: the lift lies over it. -/
@[simp]
theorem map_mooreLoopSpaceSphereHomeomorph_symm_apply
    (δ : pathComponent (1 : MooreLoopSpace (RealProjectiveSpace n) (mk n x))) :
    MooreLoopSpace.map ⟨mk n, continuous_mk n⟩ (rfl : _ = mk n x)
      ((mooreLoopSpaceSphereHomeomorph hn x).symm δ) = δ :=
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  IsCoveringMap.map_mooreLoopSpaceHomeomorph_symm_apply (p := ⟨mk n, continuous_mk n⟩)
    (isCoveringMap_mk n) x δ

variable (R : Type) [Ring R]

/-- *The homology of the contractible loops of $`\mathbb{R}P^n` in the degrees divisible by
$`n - 1`*: $`H_{j(n-1)}(\Omega_0\mathbb{R}P^n; R) \cong R` for $`n \ge 2`, every {lean}`j` and every
ring {lean}`R`. -/
def singularHomologyPathComponentLoopSpaceIso (j : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) (j * (n - 1))).obj (ModuleCat.of R R)).obj
        (TopCat.of (pathComponent (Path.refl (mk n x)))) ≅ ModuleCat.of R R :=
  (((singularHomologyFunctor (ModuleCat.{0} R) (j * (n - 1))).obj (ModuleCat.of R R)).mapIso
      (TopCat.isoOfHomeo (loopSpaceSphereHomeomorph hn x))).symm ≪≫
    singularHomologyLoopSpaceSphereIso finrank_euclideanSpace_fin hn x R j

include hn in
/-- *The homology of the contractible loops of $`\mathbb{R}P^n` vanishes in the degrees not
divisible by $`n - 1`*, with coefficients in any ring, for $`n \ge 2`. -/
theorem isZero_singularHomology_pathComponent_loopSpace {k : ℕ} (hk : ¬(n - 1) ∣ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
      (TopCat.of (pathComponent (Path.refl (mk n x))))) :=
  (isZero_singularHomology_loopSpace_sphere finrank_euclideanSpace_fin hn x R hk).of_iso
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).mapIso
      (TopCat.isoOfHomeo (loopSpaceSphereHomeomorph hn x))).symm

include hn in
/-- *The contractible loops of $`\mathbb{R}P^n` have nonzero homology in degree $`n - 1`* with
coefficients in a nontrivial ring, for $`n \ge 2`. For $`n = 4` and {lean}`R = ZMod 2` this is the
nonvanishing of
$`H_3(\Omega_0\mathbb{R}P^4; \mathbb{F}_2) \cong H_3(\Omega S^4; \mathbb{F}_2) = \mathbb{F}_2` used
in the proof of Theorem C of Barraud–Damian–Humilière–Oancea. -/
theorem nontrivial_singularHomology_pathComponent_loopSpace [Nontrivial R] :
    Nontrivial (((singularHomologyFunctor (ModuleCat.{0} R) (n - 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of (pathComponent (Path.refl (mk n x))))) := by
  have e := singularHomologyPathComponentLoopSpaceIso hn x R 1
  rw [one_mul] at e
  exact (e.toLinearEquiv.toEquiv.nontrivial_congr).2 inferInstance

/-- *The homology of the contractible Moore loops of $`\mathbb{R}P^n` in the degrees divisible by
$`n - 1`*: $`H_{j(n-1)}(\Omega_0\mathbb{R}P^n; R) \cong R` for $`n \ge 2`, every {lean}`j` and every
ring {lean}`R`. -/
def singularHomologyPathComponentMooreLoopSpaceIso (j : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) (j * (n - 1))).obj (ModuleCat.of R R)).obj
        (TopCat.of (pathComponent (1 : MooreLoopSpace (RealProjectiveSpace n) (mk n x)))) ≅
      ModuleCat.of R R :=
  (((singularHomologyFunctor (ModuleCat.{0} R) (j * (n - 1))).obj (ModuleCat.of R R)).mapIso
      (TopCat.isoOfHomeo (mooreLoopSpaceSphereHomeomorph hn x))).symm ≪≫
    singularHomologyMooreLoopSpaceSphereIso finrank_euclideanSpace_fin hn x R j

include hn in
/-- *The homology of the contractible Moore loops of $`\mathbb{R}P^n` vanishes in the degrees not
divisible by $`n - 1`*, with coefficients in any ring, for $`n \ge 2`. -/
theorem isZero_singularHomology_pathComponent_mooreLoopSpace {k : ℕ} (hk : ¬(n - 1) ∣ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
      (TopCat.of (pathComponent (1 : MooreLoopSpace (RealProjectiveSpace n) (mk n x))))) :=
  (isZero_singularHomology_mooreLoopSpace_sphere finrank_euclideanSpace_fin hn x R hk).of_iso
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).mapIso
      (TopCat.isoOfHomeo (mooreLoopSpaceSphereHomeomorph hn x))).symm

include hn in
/-- *The contractible Moore loops of $`\mathbb{R}P^n` have nonzero homology in degree $`n - 1`* with
coefficients in a nontrivial ring, for $`n \ge 2`. -/
theorem nontrivial_singularHomology_pathComponent_mooreLoopSpace [Nontrivial R] :
    Nontrivial (((singularHomologyFunctor (ModuleCat.{0} R) (n - 1)).obj
      (ModuleCat.of R R)).obj
        (TopCat.of (pathComponent (1 : MooreLoopSpace (RealProjectiveSpace n) (mk n x))))) := by
  have e := singularHomologyPathComponentMooreLoopSpaceIso hn x R 1
  rw [one_mul] at e
  exact (e.toLinearEquiv.toEquiv.nontrivial_congr).2 inferInstance

end RealProjectiveSpace

end TauCeti
