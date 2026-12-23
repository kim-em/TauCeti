/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.SpectralSequence
public import TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.Coinvariants
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Sphere.Connected
public import TauCeti.Topology.Circle.PowerCover

import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre spectral sequence of the power maps of the circle

Let $`p : E \longrightarrow S^1` be a Serre fibration over the unit circle of a two-dimensional
Euclidean space whose fibres are totally disconnected, such as a covering map, and give $`S^1` its
CW structure with one $`0`-cell, the pole, and one $`1`-cell. Its Serre spectral sequence
({name}`TauCeti.TopCat.sphereSerreSpectralSequence`) has the two columns $`0` and $`1`, and in each
column only the row $`0` survives, the fibres having no homology in positive degrees. So the
classical second page $`E^2`, which is already the last one, has at most two nonzero objects, and
they are the homology of the total space
({name}`TauCeti.TopCat.isZero_sphereSerreSpectralSequence_page_X_of_totallyDisconnectedSpace`,
{name}`TauCeti.TopCat.sphereSerreSpectralSequencePageXIsoHomologyZero`,
{name}`TauCeti.TopCat.sphereSerreSpectralSequencePageXIsoHomologyTop`):

$`E^2_{0,0} \cong H_0(E; R)`, $`E^2_{1,0} \cong H_1(E; R)`, and $`E^2_{k,q} = 0` otherwise.

For the $`m`-fold covering $`z \mapsto z^m` of the circle ({name}`Circle.powCoverSphere`), the total
space is the circle again, so $`E^2_{0,0} \cong R` and $`E^2_{1,0} \cong R`
({forward}`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoPole`,
{forward}`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoTopCell`): the spectral sequence
converges to the homology of the circle. On the first page, by contrast, the column $`0` is the
homology of the fibre over the pole, the free module on its $`m` points
({forward}`TauCeti.TopCat.powCoverSerreSpectralSequenceFirstPageXIsoPole`; the fibres of
{forward_lean}`Circle.powCoverSphere m` have $`m` points by
{name}`Circle.natCard_preimage_powCoverSphere`). Classically $`E^2_{k,q} = H_k(S^1; H_q(F; R))` is
the homology of the circle with coefficients in the free module on the fibre, on which the generator
of $`\pi_1(S^1)` acts by the cyclic permutation of the $`m` roots. This is computed directly. The
loop {forward}`TauCeti.TopCat.circlePoleLoop` running once around the circle from the pole lifts to
the paths $`t \mapsto e \cdot e^{2\pi i t/m}`, so it sends the class of a point $`e` of the fibre to
the class of $`e \cdot e^{2\pi i/m}`
({forward}`TauCeti.TopCat.monodromyRepresentation_powCoverSphere_circlePoleLoop`); for the double
cover it swaps the classes of $`e` and $`-e`
({forward}`TauCeti.TopCat.monodromyRepresentation_powCoverSphere_two_circlePoleLoop`). The object
$`E^2_{0,0}` is the module of coinvariants of this action
({forward}`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoCoinvariants`), and since the
rotation is transitive on the $`m` points, the augmentation identifies it with $`R`
({forward}`TauCeti.TopCat.powCoverSphereCoinvariantsLinearEquiv`), as the comparison with the total
space predicts. For $`m \ge 2` the action is not trivial
({forward}`TauCeti.TopCat.monodromyRepresentation_powCoverSphere_circlePoleLoop_ne_one`). With the
trivial action the second page would instead be $`H_*(S^1; R^m)`, of rank $`m` in both columns: the
homology of $`m` disjoint circles.

In Mathlib's cohomological indexing, used by {name}`TauCeti.filteredSpaceSpectralSequence`, the
classical $`E^2` is the page numbered $`3` and the classical position $`(k, q)` is
$`(1 - q - 2k, k - 1)`, so $`E^2_{0,0}` and $`E^2_{1,0}` sit at $`(1, -1)` and $`(-1, 0)`.

## Main definitions

* {forward}`TauCeti.TopCat.powCoverSerreSpectralSequence` applied to $`m` and $`R`: the Serre
  spectral sequence of the power map {forward_lean}`Circle.powCoverSphere m`.
* {forward}`TauCeti.TopCat.circlePoleLoop`: the loop running once around the circle from its pole.
* {forward}`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoCoinvariants`: $`E^2_{0,0}` is
  the module of monodromy coinvariants.
* {forward}`TauCeti.TopCat.powCoverSphereCoinvariantsLinearEquiv`: these coinvariants are $`R`.

## Main results

* {forward}`TauCeti.TopCat.isZero_powCoverSerreSpectralSequence_page_three_X`: for the $`m`-fold
  covering of the circle, $`E^2` vanishes outside the positions $`(0, 0)` and $`(1, 0)`.
* {forward}`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoPole`,
  {forward}`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoTopCell`: for the $`m`-fold
  covering of the circle, $`E^2_{0,0} \cong R` and $`E^2_{1,0} \cong R`.
* {forward}`TauCeti.TopCat.powCoverSerreSpectralSequenceFirstPageXIsoPole`: for the $`m`-fold
  covering, $`E^1_{0,0}` is the free module on the fibre over the pole, which has $`m` points.
* {forward}`TauCeti.TopCat.monodromyRepresentation_powCoverSphere_circlePoleLoop`: the loop around
  the circle rotates the fibre by $`e^{2\pi i/m}`, and
  {forward}`TauCeti.TopCat.monodromyRepresentation_powCoverSphere_two_circlePoleLoop`: for the
  double cover it swaps the two points of the fibre.
* {forward}`TauCeti.TopCat.monodromyRepresentation_powCoverSphere_circlePoleLoop_ne_one`: for
  $`m \ge 2` the monodromy is not trivial.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [_Spectral Sequences in Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1 (the Serre spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Metric Real

namespace TauCeti

namespace TopCat

section PowCover

variable (m : ℕ) (R : Type) [Ring R]

/-- *The Serre spectral sequence of the {lean}`m`-fold covering $`z \mapsto z^m` of the circle*, for
the CW structure on the circle with one $`0`-cell and one $`1`-cell. -/
abbrev powCoverSerreSpectralSequence :=
  sphereSerreSpectralSequence (rfl : Fintype.card (Fin 2) = 1 + 1) (Circle.powCoverSphere m) R

/-- *The second page of the Serre spectral sequence of the {lean}`m`-fold covering of the circle*
vanishes outside the classical positions $`(0, 0)` and $`(1, 0)`. -/
theorem isZero_powCoverSerreSpectralSequence_page_three_X [NeZero m] (pq : ℤ × ℤ)
    (h₀ : pq ≠ (1, -1)) (h₁ : pq ≠ (-1, 0)) :
    IsZero (((powCoverSerreSpectralSequence m R).page 3).X pq) :=
  isZero_sphereSerreSpectralSequence_page_X_of_totallyDisconnectedSpace rfl R le_rfl
    (Circle.mem_serreFibrations_powCoverSphere m) 3 (by lia) pq h₀ (by simpa using h₁)

/-- *The object $`E^2_{0,0}` of the Serre spectral sequence of the {lean}`m`-fold covering of the
circle* is $`H_0(S^1; R) \cong R`. -/
def powCoverSerreSpectralSequenceSecondPageXIsoPole [NeZero m] :
    ((powCoverSerreSpectralSequence m R).page 3).X (1, -1) ≅ ModuleCat.of R R :=
  sphereSerreSpectralSequencePageXIsoHomologyZero rfl R
      (Circle.mem_serreFibrations_powCoverSphere m) (1, -1) rfl rfl ≪≫
    asIso ((_root_.TopCat.of Circle).singularHomology₀ε (ModuleCat.of R R))

/-- *The object $`E^2_{1,0}` of the Serre spectral sequence of the {lean}`m`-fold covering of the
circle* is $`H_1(S^1; R) \cong R`. -/
def powCoverSerreSpectralSequenceSecondPageXIsoTopCell [NeZero m] :
    ((powCoverSerreSpectralSequence m R).page 3).X (-1, 0) ≅ ModuleCat.of R R :=
  sphereSerreSpectralSequencePageXIsoHomologyTop rfl _ R
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ 1 _ _
        one_ne_zero) (-1, 0) rfl rfl ≪≫
    Circle.homeomorphSphere.toHomotopyEquiv.singularHomologySphereIso (ModuleCat.of R R)
      Complex.finrank_real_complex le_rfl

/-- *The object $`E^1_{0,0}` of the Serre spectral sequence of the {lean}`m`-fold covering of the
circle* is $`H_0` of the fibre over the pole, the free module on its points. -/
def powCoverSerreSpectralSequenceFirstPageXIsoPole [NeZero m] :
    ((powCoverSerreSpectralSequence m R).page 2).X (1, -1) ≅
      ModuleCat.of R (Circle.powCoverSphere m ⁻¹' {spherePolePoint rfl} →₀ R) :=
  sphereSerreSpectralSequenceFirstPageXIsoPole rfl _ R le_rfl 0 (1, -1) rfl rfl ≪≫
    (singularHomologyZeroLinearEquivFinsuppOfTotallyDisconnectedSpace R _).toModuleIso

end PowCover

/-! ### The monodromy of the fibre components -/

section Monodromy

/-- The CW structure of the unit circle of $`\mathbb{R}^2` is relative to an empty base. -/
private theorem isEmpty_complexBasePair_univ_snd :
    letI := sphereRelCWComplex (rfl : Fintype.card (Fin 2) = 1 + 1)
    IsEmpty (complexBasePair (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).snd :=
  isEmpty_coe_sort.2 (skeletonLT_zero_sphereRelCWComplex rfl)

/-- The pole of the CW structure of the unit circle of $`\mathbb{R}^2`, the base point of its
$`1`-cell, as a point of the CW complex {name}`univ`. -/
noncomputable abbrev circlePole : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  ⟨spherePolePoint (rfl : Fintype.card (Fin 2) = 1 + 1), mem_univ _⟩

/-- The loop running once around the unit circle of $`\mathbb{R}^2` from its pole, counterclockwise:
the point $`x \cdot e^{2\pi i t}` at time $`t`, for the pole $`x` read in {name}`Circle`. -/
noncomputable def circlePoleLoop : Path circlePole circlePole where
  toFun t := ⟨EuclideanSpace.sphereHomeomorphCircle.symm
    (EuclideanSpace.sphereHomeomorphCircle
      (circlePole : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) * Circle.exp (2 * π * t)), mem_univ _⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The loop {name}`TauCeti.TopCat.circlePoleLoop` at time {lean}`t`, read in the unit circle of
$`\mathbb{R}^2`. -/
@[simp]
theorem coe_circlePoleLoop_apply (t : unitInterval) :
    (circlePoleLoop t : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      EuclideanSpace.sphereHomeomorphCircle.symm (EuclideanSpace.sphereHomeomorphCircle
        (circlePole : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) * Circle.exp (2 * π * t)) :=
  (rfl)

variable (m : ℕ) [NeZero m] (R : Type) [CommRing R]

/-- *The loop around the circle rotates the fibre of the {lean}`m`-fold covering.* For the covering
$`z \mapsto z^m` of the circle, the class of the loop {name}`TauCeti.TopCat.circlePoleLoop` around
the circle acts on $`H_0` of the fibre over the pole by sending the class of a point {lean}`e` to
the class of $`e \cdot e^{2\pi i/m}`: the path $`t \mapsto e \cdot e^{2\pi i t/m}` lifts the loop.
-/
theorem monodromyRepresentation_powCoverSphere_circlePoleLoop
    (e : (Circle.powCoverSphere m).fiber circlePole) (r : R) :
    LocalCoefficientSystem.monodromyRepresentation
        (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0) circlePole
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circlePoleLoop))
        ((serreFiberLocalSystemObjIso (Circle.mem_serreFibrations_powCoverSphere m)
          (ModuleCat.of R R) 0 (.mk (circlePole : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e).hom r)) =
      (serreFiberLocalSystemObjIso (Circle.mem_serreFibrations_powCoverSphere m)
        (ModuleCat.of R R) 0 (.mk (circlePole : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).inv
        ((singularHomology₀Section (X := (Circle.powCoverSphere m).fiber circlePole)
          (ModuleCat.of R R)
          ⟨e * ZMod.toCircle 1,
            Circle.mul_toCircle_mem_preimage_powCoverSphere e.property 1⟩).hom r) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hζ : ZMod.toCircle (1 : ZMod m) = Circle.exp (2 * π / m) := by
    rw [← Int.cast_one, ZMod.toCircle_intCast_eq_circleExp, Int.cast_one, mul_one]
  let γ : Path (e : Circle) (e * ZMod.toCircle 1) :=
    { toFun t := e * Circle.exp (2 * π * t / m)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simpa using hζ.symm }
  have hγ (t : unitInterval) : Circle.powCoverSphere m (γ t) =
      (circlePoleLoop t : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [coe_circlePoleLoop_apply]
    -- `γ t` is `e · e^{2πit/m}` by definition of `γ`.
    change Circle.powCoverSphere m ((e : Circle) * Circle.exp (2 * π * t / m)) = _
    rw [Circle.powCoverSphere_apply, mul_pow, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ hm,
      Circle.pow_eq_of_mem_preimage_powCoverSphere e.property]
  exact monodromyRepresentation_serreFiberLocalSystemOn_zero_apply univ R
    (Circle.mem_serreFibrations_powCoverSphere m) circlePoleLoop
    (e₀ := e) (e₁ := ⟨_, Circle.mul_toCircle_mem_preimage_powCoverSphere e.property 1⟩) γ hγ r

/-- *The loop around the circle acts nontrivially on the fibre of the {lean}`m`-fold covering* for
$`m \ge 2`, over a nontrivial ring: it moves the class of each point of the fibre over the pole to
the class of another point. So the local system $`b \mapsto H_0(p^{-1}(b); R)` is not the constant
one, which would make the second page $`H_*(S^1; R^m)`, the homology of {lean}`m` disjoint circles.
-/
theorem monodromyRepresentation_powCoverSphere_circlePoleLoop_ne_one [Nontrivial R] (hm : 1 < m) :
    LocalCoefficientSystem.monodromyRepresentation
        (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0) circlePole
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circlePoleLoop)) ≠ 1 := by
  intro h1
  obtain ⟨⟨e⟩, -⟩ : Nonempty ((Circle.powCoverSphere m).fiber circlePole) ∧
      Finite ((Circle.powCoverSphere m).fiber circlePole) :=
    Nat.card_pos_iff.1 ((Circle.natCard_preimage_powCoverSphere _).trans_gt (by omega))
  -- The loop fixes the class of `e`, which it sends to the class of `e · e^{2πi/m}`.
  have key := congrArg (serreFiberLocalSystemObjIso (Circle.mem_serreFibrations_powCoverSphere m)
    (ModuleCat.of R R) 0 (.mk (circlePole : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).hom
    (((LinearMap.congr_fun h1 _).trans (one_apply_eq_self _)).symm.trans
      (monodromyRepresentation_powCoverSphere_circlePoleLoop m R e 1))
  simp only [Iso.inv_hom_id_apply] at key
  -- The classes of two points of the discrete fibre agree only if the points are equal.
  obtain ⟨γ⟩ := (singularHomology₀Section_apply_eq_iff one_ne_zero).1 key
  have h01 := (isPreconnected_range γ.continuous).subsingleton (mem_range_self 0)
    (mem_range_self 1)
  rw [γ.source, γ.target] at h01
  have hζ : ZMod.toCircle (1 : ZMod m) = 1 := by
    simpa using congrArg Subtype.val h01
  have : Fact (1 < m) := ⟨hm⟩
  exact one_ne_zero (ZMod.injective_toCircle (hζ.trans (AddChar.map_zero_eq_one _).symm))

/-- *The loop around the circle swaps the two points of the fibre of the double cover.* For the
double cover $`z \mapsto z^2`, the class of {name}`TauCeti.TopCat.circlePoleLoop` acts on $`H_0` of
the fibre over the pole, the free module on its two points {lean}`e` and $`-e`, by exchanging their
classes. -/
theorem monodromyRepresentation_powCoverSphere_two_circlePoleLoop
    (e : (Circle.powCoverSphere 2).fiber circlePole) (r : R) :
    LocalCoefficientSystem.monodromyRepresentation
        (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere 2) 0) circlePole
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circlePoleLoop))
        ((serreFiberLocalSystemObjIso (Circle.mem_serreFibrations_powCoverSphere 2)
          (ModuleCat.of R R) 0 (.mk (circlePole : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e).hom r)) =
      (serreFiberLocalSystemObjIso (Circle.mem_serreFibrations_powCoverSphere 2)
        (ModuleCat.of R R) 0 (.mk (circlePole : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).inv
        ((singularHomology₀Section (X := (Circle.powCoverSphere 2).fiber circlePole)
          (ModuleCat.of R R)
          ⟨-e, Circle.neg_mem_preimage_powCoverSphere_two e.property⟩).hom r) := by
  have h : ZMod.toCircle (1 : ZMod 2) = -1 :=
    Subtype.ext (by simpa using ZMod.coe_toCircle_natCast_self 1)
  rw [monodromyRepresentation_powCoverSphere_circlePoleLoop]
  simp only [h, mul_neg, mul_one]
  -- The two points `-e` of the fibre differ only in the proofs that they lie in it.
  rfl

/-- *The object $`E^2_{0,0}` of the Serre spectral sequence of the {lean}`m`-fold covering is the
module of monodromy coinvariants* of $`\pi_1(S^1)` acting on $`H_0` of the fibre over the pole: the
classical $`E^2_{0,0} = H_0(S^1; H_0(F))` with the action by rotation of the fibre
({name}`TauCeti.TopCat.monodromyRepresentation_powCoverSphere_circlePoleLoop`). -/
noncomputable def powCoverSerreSpectralSequenceSecondPageXIsoCoinvariants :
    ((powCoverSerreSpectralSequence m R).page 3).X (1, -1) ≅
      ModuleCat.of R (LocalCoefficientSystem.monodromyRepresentation
        (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0)
          circlePole).Coinvariants :=
  letI := sphereRelCWComplex (rfl : Fintype.card (Fin 2) = 1 + 1)
  haveI := isEmpty_complexBasePair_univ_snd
  -- The CW structure of the circle is relative to an empty base, which has no homology.
  serreSpectralSequenceSecondPageXZeroIsoTwistedHomology univ R
      (Circle.mem_serreFibrations_powCoverSphere m) 0 (1, -1) rfl rfl ≪≫
    (@asIso _ _ _ _ ((complexBasePair univ).twistedHomologyπ
      (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0) 0)
      (TopPair.isIso_twistedHomologyπ_of_isEmpty _ _ 0)).symm ≪≫
    LocalCoefficientSystem.twistedHomology₀IsoCoinvariants
      (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0) circlePole

/-- Under {name}`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoCoinvariants`, read back
in $`H_0(S^1; H_0(F))` by {name}`TauCeti.LocalCoefficientSystem.twistedHomology₀IsoCoinvariants`,
the projection of the first page onto the second is the general one
({name}`TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom`):
the identification of $`E^1_{0,0}` with the cellular chains in degree zero with coefficients in the
fibre homology, followed by the projection onto cellular homology and the comparison of cellular
with singular homology. -/
@[reassoc]
lemma homologyπ_comp_powCoverSerreSpectralSequenceSecondPageXIsoCoinvariants_hom :
    letI := sphereRelCWComplex (rfl : Fintype.card (Fin 2) = 1 + 1)
    ((powCoverSerreSpectralSequence m R).page 2).homologyπ (1, -1) ≫
        ((powCoverSerreSpectralSequence m R).iso 2 3 (1, -1) rfl le_rfl).hom ≫
        (powCoverSerreSpectralSequenceSecondPageXIsoCoinvariants m R).hom ≫
        (LocalCoefficientSystem.twistedHomology₀IsoCoinvariants
          (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0)
          circlePole).inv ≫
        (complexBasePair univ).twistedHomologyπ
          (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0) 0 =
      ((powCoverSerreSpectralSequence m R).page 2).iCycles (1, -1) ≫
        (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (monotone_preimageSkeleton (C := univ) (Circle.powCoverSphere m)) (1, -1) (-1) (-1 + 1)
          rfl rfl _ rfl 0 rfl).hom ≫
        eqToHom (congrArg (fun P : TopPair ↦ P.singularHomology (ModuleCat.of R R) 0)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (p := Circle.powCoverSphere m)
            (C := univ) 0 (-1) (by lia))) ≫
        (serreZeroChainsIso univ R (Circle.mem_serreFibrations_powCoverSphere m) 0).hom ≫
        cokernel.π (twistedCellularDifferential univ
          (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0) 0) ≫
        (twistedCellularChainComplexHomologyZeroIso univ
          (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0)).inv ≫
        (twistedCellularSingularHomologyIso univ
          (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0)
          0).hom := by
  let := sphereRelCWComplex (rfl : Fintype.card (Fin 2) = 1 + 1)
  have := isEmpty_complexBasePair_univ_snd
  have h : (powCoverSerreSpectralSequenceSecondPageXIsoCoinvariants m R).hom ≫
      (LocalCoefficientSystem.twistedHomology₀IsoCoinvariants
        (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0)
        circlePole).inv ≫
      (complexBasePair univ).twistedHomologyπ
        (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0) 0 =
      (serreSpectralSequenceSecondPageXZeroIsoTwistedHomology univ R
        (Circle.mem_serreFibrations_powCoverSphere m) 0 (1, -1) rfl rfl).hom := by
    -- The isomorphism is by definition the composite through `H₀(S¹, ∅; H₀(F))` of the
    -- identification with relative homology, the inverse of `twistedHomologyπ` and the
    -- identification with the coinvariants. The cancellation is stated for abstract isomorphisms,
    -- since the objects here involve proofs that are only well-typed up to unfolding.
    have key {X Y Z W : ModuleCat R} (A : X ≅ Y) (B : Z ≅ Y) (T : Z ≅ W) :
        (A ≪≫ B.symm ≪≫ T).hom ≫ T.inv ≫ B.hom = A.hom := by
      simp
    exact key _ (@asIso _ _ _ _ ((complexBasePair univ).twistedHomologyπ
      (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0) 0)
      (TopPair.isIso_twistedHomologyπ_of_isEmpty _ _ 0)) _
  rw [h]
  exact homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom univ R _ 0
    (1, -1) rfl rfl

/-- *The monodromy coinvariants of the fibre of the {lean}`m`-fold covering are {lean}`R`*, through
the augmentation: the rotation of the fibre is transitive, so all the points of the fibre have the
same coinvariant class. With the trivial action the coinvariants would be $`H_0` of the fibre, the
free module on its {lean}`m` points. -/
noncomputable def powCoverSphereCoinvariantsLinearEquiv :
    (LocalCoefficientSystem.monodromyRepresentation
      (serreFiberLocalSystemOn univ R (Circle.mem_serreFibrations_powCoverSphere m) 0)
        circlePole).Coinvariants ≃ₗ[R] R :=
  have : Nonempty ((Circle.powCoverSphere m).fiber circlePole) :=
    (Nat.card_pos_iff.1 ((Circle.natCard_preimage_powCoverSphere _).trans_gt
      (Nat.pos_of_ne_zero (NeZero.ne m)))).1
  serreFiberZeroCoinvariantsLinearEquiv univ R _ (Classical.arbitrary _) fun _ ↦ by
    rw [preimage_univ, joinedIn_univ]
    exact PathConnectedSpace.joined _ _

/-- {name}`TauCeti.TopCat.powCoverSphereCoinvariantsLinearEquiv` sends the coinvariant class of a
point of the fibre over the pole on the coefficient {lean}`r` to {lean}`r`. -/
theorem powCoverSphereCoinvariantsLinearEquiv_mk (e : (Circle.powCoverSphere m).fiber circlePole)
    (r : R) :
    powCoverSphereCoinvariantsLinearEquiv m R (Representation.Coinvariants.mk _
      ((serreFiberLocalSystemObjIso (Circle.mem_serreFibrations_powCoverSphere m)
        (ModuleCat.of R R) 0 (.mk (circlePole : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).inv
        ((singularHomology₀Section (ModuleCat.of R R) e).hom r))) = r := by
  rw [powCoverSphereCoinvariantsLinearEquiv]
  exact serreFiberZeroCoinvariantsLinearEquiv_mk _ _ _ _ _ e r

/-- The inverse of {name}`TauCeti.TopCat.powCoverSphereCoinvariantsLinearEquiv` sends {lean}`r` to
the coinvariant class of any point of the fibre over the pole on the coefficient {lean}`r`. -/
theorem powCoverSphereCoinvariantsLinearEquiv_symm_apply
    (e : (Circle.powCoverSphere m).fiber circlePole) (r : R) :
    (powCoverSphereCoinvariantsLinearEquiv m R).symm r =
      Representation.Coinvariants.mk _
        ((serreFiberLocalSystemObjIso (Circle.mem_serreFibrations_powCoverSphere m)
          (ModuleCat.of R R) 0 (.mk (circlePole : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e).hom r)) :=
  (LinearEquiv.symm_apply_eq _).2 (powCoverSphereCoinvariantsLinearEquiv_mk m R e r).symm

end Monodromy

end TopCat

end TauCeti
