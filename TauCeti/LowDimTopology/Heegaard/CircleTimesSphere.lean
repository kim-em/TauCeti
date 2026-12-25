/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.BasepointChange
public import TauCeti.LowDimTopology.Heegaard.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.Grading
public import TauCeti.LowDimTopology.Heegaard.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.RelativeGrading
public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import scripts.DocRoles

set_option doc.verso true

/-!
# The genus-one Heegaard diagram of $`S^1 \times S^2`

On the torus $`\mathbb{R}^2 / \mathbb{Z}^2` let $`\alpha` be the circle $`y = 0` and let $`\beta` be
the circle $`y = \varepsilon \sin(2\pi x)` for a small $`\varepsilon > 0`, both oriented by
increasing $`x`. Two isotopic attaching circles on a torus give $`S^1 \times S^2`; the perturbation
makes them meet transversally in the two points $`p_0 = (0, 0)` and $`p_1 = (1/2, 0)`. The
complement of $`\alpha \cup \beta` has three regions: the bigon $`B_1` between $`\alpha` and
$`\beta` over $`0 < x < 1/2`, where $`\beta` lies above $`\alpha`; the bigon $`B_2` over
$`1/2 < x < 1`, where $`\beta` lies below $`\alpha`; and the annulus $`A` making up the rest of the
torus.

In {forward_lean}`TauCeti.HeegaardRegionSystem.circleTimesSphere r` the points $`p_0`, $`p_1` are
{lean}`(0 : Fin 2)`, {lean}`(1 : Fin 2)`, the regions $`A`, $`B_1`, $`B_2` are {lean}`(0 : Fin 3)`,
{lean}`(1 : Fin 3)`, {lean}`(2 : Fin 3)`, and the single basepoint lies in the region $`r`. Both
bigons are domains from the generator $`p_0` to the generator $`p_1`, so their difference
$`B_1 - B_2`, whose boundary is $`\alpha - \beta`, is a periodic domain whenever the basepoint lies
in $`A`.

This is a basic example of a diagram with a nonzero periodic domain, on which weak admissibility
depends on the placement of the basepoint. With the basepoint in the annulus, the periodic
domains are the multiples of $`B_1 - B_2`, and the diagram is weakly admissible. With the basepoint
in a bigon, say $`B_1`, the periodic domain $`A + 2 B_2` has no negative coefficient, so the diagram
is not weakly admissible.

The regions have Euler characteristics $`\chi(A) = 0` and $`\chi(B_1) = \chi(B_2) = 1`; the annulus
has four corners and each bigon has two. With these, the combinatorial Maslov index of each bigon is
$`1`, as for the domain of a holomorphic bigon, and that of the periodic domain $`B_1 - B_2` is
$`0`. With the basepoint in the annulus every periodic domain therefore has Maslov index zero, and
the relative grading of $`p_0` over $`p_1` is $`1`, consistent with
$`\widehat{HF}(S^1 \times S^2) \cong \mathbb{F}_2^2` having its two generators in adjacent gradings.
With the basepoint in a bigon, the periodic domain $`A + 2 B_2` has Maslov index $`2`, and the two
bigons give different values of $`\mu(D) - 2 n_z(D)`. For the same reason the only periodic domain
of Maslov index zero is then zero, so the diagram is weakly admissible at both generators, and in
fact strongly admissible there, although it is not weakly admissible. Geometrically, the first Chern
class of the spin^c structure of the generators pairs to $`2` with the class of $`A + 2 B_2`, so it
is not torsion, and admissibility for that spin^c structure does not test $`A + 2 B_2`.

With the basepoint in the annulus the diagram is nice and weakly admissible, and its hat
differential counts exactly the two bigons from $`p_0` to $`p_1`. They cancel modulo two, so the hat
differential vanishes and the hat chain complex is $`\mathbb{F}_2^2` with zero differential, as
$`\widehat{HF}(S^1 \times S^2) \cong \mathbb{F}_2^2` predicts.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSphere`: the diagram, with its basepoint in a
  given region.
* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereGenerator`: its two generators.
* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSpherePeriodicDomain`: with the basepoint in the
  annulus, the periodic domain $`B_1 - B_2`.
* {forward}`TauCeti.HeegaardRegionSystem.circleTimesSphereChainEquiv`: the chains on its two
  generators, split into their coefficients at $`p_0` and at $`p_1`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.isDomainBetween_circleTimesSphere_single_one` and
  {forward}`TauCeti.HeegaardRegionSystem.isDomainBetween_circleTimesSphere_single_two`: both bigons
  are domains from $`p_0` to $`p_1`.
* {forward}`TauCeti.HeegaardRegionSystem.mem_periodicDomains_circleTimesSphere_iff`: periodic-domain
  membership for any basepoint placement.
* {forward}`TauCeti.HeegaardRegionSystem.periodicDomains_circleTimesSphere_zero`: with the basepoint
  in the annulus, the periodic domains are the multiples of $`B_1 - B_2`.
* {forward}`TauCeti.HeegaardRegionSystem.weaklyAdmissible_circleTimesSphere_iff`: the diagram is
  weakly admissible exactly when its basepoint lies in the annulus.
* {forward}`TauCeti.HeegaardRegionSystem.not_weaklyAdmissible_circleTimesSphere_one`: with the
  basepoint in a bigon, the diagram is not weakly admissible.
* {forward}`TauCeti.HeegaardRegionSystem.isNice_circleTimesSphere_iff`: the diagram is nice exactly
  when its basepoint lies in the annulus.
* {forward}`TauCeti.HeegaardRegionSystem.maslovIndex_circleTimesSphere_single_one`,
  {forward}`TauCeti.HeegaardRegionSystem.maslovIndex_circleTimesSphere_single_two` and
  {forward}`TauCeti.HeegaardRegionSystem.maslovIndex_circleTimesSphere_periodic`: both bigons have
  Maslov index one and the periodic domain has Maslov index zero.
* {forward}`TauCeti.HeegaardRegionSystem.relativeGrading_circleTimesSphere_zero`: with the basepoint
  in the annulus, the relative grading of $`p_0` over $`p_1` is one.
* {forward}`TauCeti.HeegaardRegionSystem.maslovIndex_sub_two_mul_circleTimesSphere_one`: with the
  basepoint in a bigon, $`\mu(D) - 2 n_z(D)` depends on the domain $`D` from $`p_0` to $`p_1`.
* {forward}`TauCeti.HeegaardRegionSystem.periodicMaslovIndices_circleTimesSphere_one` and
  {forward}`TauCeti.HeegaardRegionSystem.coe_relativeGrading_circleTimesSphere_one`: with the
  basepoint in a bigon, the periodic Maslov indices are the even integers, and the relative grading
  of $`p_0` over $`p_1` is one modulo two.
* {forward}`TauCeti.HeegaardRegionSystem.exists_isMaslovGradingMod_circleTimesSphere_one` and
  {forward}`TauCeti.HeegaardRegionSystem.not_exists_isMaslovGrading_circleTimesSphere_one`: with the
  basepoint in a bigon, the generators carry a Maslov grading modulo two but no Maslov grading.
* {forward}`TauCeti.HeegaardRegionSystem.weaklyAdmissibleAt_circleTimesSphere_one` and
  {forward}`TauCeti.HeegaardRegionSystem.stronglyAdmissible_circleTimesSphere_one`: with the
  basepoint in a bigon, the diagram is weakly and strongly admissible at both generators.
* {forward}`TauCeti.HeegaardRegionSystem.finite_setOf_isDomainBetween_circleTimesSphere_one`: with
  the basepoint in a bigon, only finitely many nonnegative domains have a given Maslov index, even
  though the diagram is not weakly admissible.
* {forward}`TauCeti.HeegaardRegionSystem.hatDomains_circleTimesSphere_zero_zero_one`: with the
  basepoint in the annulus, the hat differential counts the two bigons from $`p_0` to $`p_1`.
* {forward}`TauCeti.HeegaardRegionSystem.hatDifferential_circleTimesSphere_zero`: these cancel, and
  the hat differential vanishes.
* {forward}`TauCeti.HeegaardRegionSystem.coe_basepointChangeEquiv_circleTimesSphere` and
  {forward}`TauCeti.HeegaardRegionSystem.maslovIndex_basepointChangeEquiv_circleTimesSphere`: moving
  the basepoint across $`\alpha` from the annulus into $`B_1` carries $`B_1 - B_2` to
  $`-(A + 2 B_2)` and lowers its Maslov index from $`0` to $`-2` at both generators.
* {forward}`TauCeti.HeegaardRegionSystem.mem_arcCycles_circleTimesSphere_iff` and
  {forward}`TauCeti.HeegaardRegionSystem.subsingleton_curveHomology_circleTimesSphere`: the cycles
  of $`\alpha \cup \beta`, and the vanishing of the curve homology of the diagram.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2, where admissibility is
  introduced.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

/-- The genus-one Heegaard diagram of $`S^1 \times S^2` whose two attaching circles meet in two
points, with its basepoint in the region {lean}`r`. The regions $`0`, $`1`, $`2` are the annulus and
the two bigons. -/
def circleTimesSphere (r : Fin 3) : HeegaardRegionSystem 1 (Fin 2) (Fin 3) Unit where
  pointFintype := inferInstance
  alpha _ := 0
  beta _ := 0
  alphaNext := Equiv.swap 0 1
  alphaNext_isCycleOn := isCycleOn_swap_fiber (by decide) _
  betaNext := Equiv.swap 0 1
  betaNext_isCycleOn := isCycleOn_swap_fiber (by decide) _
  alphaLeft := ![1, 0]
  alphaRight := ![0, 2]
  betaLeft := ![0, 2]
  betaRight := ![1, 0]
  regionNonempty := inferInstance
  crossingCompatible := by
    intro p
    rw [isCrossingCompatible_iff]
    fin_cases p
    · left
      simp
    · right
      simp
  regionCovered := by
    intro s
    left
    fin_cases s <;> simp [Fin.exists_fin_two]
  basepoint _ := r

/-- Both intersection points lie on the unique $`\alpha`-curve. -/
@[simp]
theorem circleTimesSphere_alpha (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).alpha p = 0 := by simp [circleTimesSphere]

/-- Both intersection points lie on the unique $`\beta`-curve. -/
@[simp]
theorem circleTimesSphere_beta (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).beta p = 0 := by simp [circleTimesSphere]

/-- The successor on the $`\alpha`-curve exchanges the two intersection points. -/
@[simp]
theorem circleTimesSphere_alphaNext (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).alphaNext p = Equiv.swap 0 1 p := by simp [circleTimesSphere]

/-- The successor on the $`\beta`-curve exchanges the two intersection points. -/
@[simp]
theorem circleTimesSphere_betaNext (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).betaNext p = Equiv.swap 0 1 p := by simp [circleTimesSphere]

/-- The predecessor on the $`\alpha`-curve exchanges the two intersection points. -/
@[simp]
theorem circleTimesSphere_alphaNext_symm (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).alphaNext.symm p = Equiv.swap 0 1 p := by simp [circleTimesSphere]

/-- The predecessor on the $`\beta`-curve exchanges the two intersection points. -/
@[simp]
theorem circleTimesSphere_betaNext_symm (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).betaNext.symm p = Equiv.swap 0 1 p := by simp [circleTimesSphere]

/-- The regions to the left of the two $`\alpha`-arcs. -/
@[simp]
theorem circleTimesSphere_alphaLeft (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).alphaLeft p = ![1, 0] p := by simp [circleTimesSphere]

/-- The regions to the right of the two $`\alpha`-arcs. -/
@[simp]
theorem circleTimesSphere_alphaRight (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).alphaRight p = ![0, 2] p := by simp [circleTimesSphere]

/-- The regions to the left of the two $`\beta`-arcs. -/
@[simp]
theorem circleTimesSphere_betaLeft (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).betaLeft p = ![0, 2] p := by simp [circleTimesSphere]

/-- The regions to the right of the two $`\beta`-arcs. -/
@[simp]
theorem circleTimesSphere_betaRight (r : Fin 3) (p : Fin 2) :
    (circleTimesSphere r).betaRight p = ![1, 0] p := by simp [circleTimesSphere]

/-- The basepoint lies in the region {lean}`r`. -/
@[simp]
theorem circleTimesSphere_basepoint (r : Fin 3) (z : Unit) :
    (circleTimesSphere r).basepoint z = r := by simp [circleTimesSphere]

/-- The generator of {lean}`circleTimesSphere r` at the intersection point {lean}`a`. -/
def circleTimesSphereGenerator (r : Fin 3) (a : Fin 2) : (circleTimesSphere r).Generator :=
  (circleTimesSphere r).generatorOf 1 (fun _ => a) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- The unique point chosen by {lean}`circleTimesSphereGenerator r a` is {lean}`a`. -/
@[simp 1100]
theorem circleTimesSphereGenerator_point (r : Fin 3) (a : Fin 2) (i : Fin 1) :
    (circleTimesSphere r).point (circleTimesSphereGenerator r a) i = a := by
  simp [circleTimesSphereGenerator]

/-- The generator chain is supported at its chosen intersection point. -/
theorem generatorChain_circleTimesSphereGenerator (r : Fin 3) (a q : Fin 2) :
    (circleTimesSphere r).generatorChain (circleTimesSphereGenerator r a) q =
      if a = q then 1 else 0 := by
  rw [HeegaardIntersectionSystem.generatorChain_apply]
  simp [circleTimesSphereGenerator]

/-- The value of the $`\alpha`-boundary cycle condition of {name}`circleTimesSphere` on the two
points. -/
private theorem alphaArcBoundary_alphaBoundary_circleTimesSphere (r : Fin 3) (D : Fin 3 → ℤ)
    (q : Fin 2) :
    (circleTimesSphere r).alphaArcBoundary ((circleTimesSphere r).alphaBoundary D) q =
      ![(D 0 - D 2) - (D 1 - D 0), (D 1 - D 0) - (D 0 - D 2)] q := by
  fin_cases q <;> simp [circleTimesSphere]

/-- The value of the $`\beta`-boundary cycle condition of {name}`circleTimesSphere` on the two
points. -/
private theorem betaArcBoundary_betaBoundary_circleTimesSphere (r : Fin 3) (D : Fin 3 → ℤ)
    (q : Fin 2) :
    (circleTimesSphere r).betaArcBoundary ((circleTimesSphere r).betaBoundary D) q =
      ![(D 2 - D 0) - (D 0 - D 1), (D 0 - D 1) - (D 2 - D 0)] q := by
  fin_cases q <;> simp [circleTimesSphere]

/-- A domain of {lean}`circleTimesSphere r` is periodic exactly when it vanishes at the basepoint
and its multiplicities satisfy $`D B_1 + D B_2 = 2 D A`. -/
theorem mem_periodicDomains_circleTimesSphere_iff (r : Fin 3) (D : Fin 3 → ℤ) :
    D ∈ (circleTimesSphere r).periodicDomains ↔ D r = 0 ∧ D 1 + D 2 = 2 * D 0 := by
  simp only [mem_periodicDomains_iff, funext_iff, alphaArcBoundary_alphaBoundary_circleTimesSphere,
    betaArcBoundary_betaBoundary_circleTimesSphere, Fin.forall_fin_two]
  simp only [circleTimesSphere, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    forall_const]
  omega

/-- Either bigon is a domain from the generator $`p_0` to the generator $`p_1`. -/
private theorem isDomainBetween_circleTimesSphere_single_succ (r : Fin 3) (i : Fin 2) :
    (circleTimesSphere r).IsDomainBetween (circleTimesSphereGenerator r 0)
      (circleTimesSphereGenerator r 1) (Pi.single i.succ 1) := by
  refine isDomainBetween_iff.mpr ⟨funext fun q => ?_, funext fun q => ?_⟩ <;>
    simp only [alphaArcBoundary_alphaBoundary_circleTimesSphere,
      betaArcBoundary_betaBoundary_circleTimesSphere, Pi.sub_apply,
      generatorChain_circleTimesSphereGenerator] <;>
    fin_cases i <;> fin_cases q <;> simp

/-- The bigon $`B_1` is a domain from the generator $`p_0` to the generator $`p_1`. -/
theorem isDomainBetween_circleTimesSphere_single_one (r : Fin 3) :
    (circleTimesSphere r).IsDomainBetween (circleTimesSphereGenerator r 0)
      (circleTimesSphereGenerator r 1) (Pi.single 1 1) := by
  simpa using isDomainBetween_circleTimesSphere_single_succ r 0

/-- The bigon $`B_2` is a domain from the generator $`p_0` to the generator $`p_1`. -/
theorem isDomainBetween_circleTimesSphere_single_two (r : Fin 3) :
    (circleTimesSphere r).IsDomainBetween (circleTimesSphereGenerator r 0)
      (circleTimesSphereGenerator r 1) (Pi.single 2 1) := by
  simpa using isDomainBetween_circleTimesSphere_single_succ r 1

/-- With the basepoint in the annulus, the periodic domains of the genus-one diagram of
$`S^1 \times S^2` are the multiples of the difference $`B_1 - B_2` of the two bigons. -/
theorem periodicDomains_circleTimesSphere_zero :
    (circleTimesSphere 0).periodicDomains =
      AddSubgroup.zmultiples (Pi.single 1 1 - Pi.single 2 1) := by
  ext D
  rw [mem_periodicDomains_circleTimesSphere_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨h0, h12⟩
    refine ⟨D 1, funext fun i => ?_⟩
    fin_cases i <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    simp

/-- The periodic domain $`B_1 - B_2` of the genus-one diagram of $`S^1 \times S^2` with its
basepoint in the annulus, the difference of its two bigons. -/
def circleTimesSpherePeriodicDomain : (circleTimesSphere 0).periodicDomains :=
  ⟨Pi.single 1 1 - Pi.single 2 1, by
    rw [periodicDomains_circleTimesSphere_zero]
    exact AddSubgroup.mem_zmultiples _⟩

@[simp]
theorem coe_circleTimesSpherePeriodicDomain :
    (circleTimesSpherePeriodicDomain : Fin 3 → ℤ) = Pi.single 1 1 - Pi.single 2 1 :=
  (rfl)

/-- The periodic domain $`B_1 - B_2` is not zero. -/
theorem circleTimesSpherePeriodicDomain_ne_zero : circleTimesSpherePeriodicDomain ≠ 0 := by
  intro h
  have := congrFun (congrArg Subtype.val h) 1
  simp at this

/-- With the basepoint in the annulus, the genus-one diagram of $`S^1 \times S^2` is weakly
admissible. -/
theorem weaklyAdmissible_circleTimesSphere_zero : (circleTimesSphere 0).WeaklyAdmissible := by
  rw [weaklyAdmissible_iff]
  intro D hD hnonneg
  rw [mem_periodicDomains_circleTimesSphere_iff] at hD
  have h1 := hnonneg 1
  have h2 := hnonneg 2
  simp only [Pi.zero_apply] at h1 h2
  funext i
  fin_cases i <;> simp <;> omega

/-- The genus-one diagram of $`S^1 \times S^2` is weakly admissible exactly when its basepoint
lies in the annulus. -/
@[simp]
theorem weaklyAdmissible_circleTimesSphere_iff (r : Fin 3) :
    (circleTimesSphere r).WeaklyAdmissible ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    rw [weaklyAdmissible_iff] at h
    let P : Fin 3 → ℤ := fun i => if i = r then 0 else if i = 0 then 1 else 2
    have hP : P ∈ (circleTimesSphere r).periodicDomains := by
      rw [mem_periodicDomains_circleTimesSphere_iff]
      fin_cases r <;> simp_all [P]
    have hnonneg : (0 : Fin 3 → ℤ) ≤ P := by
      intro i
      dsimp [P]
      split_ifs <;> omega
    have hzero := h P hP hnonneg
    have hP0 : P 0 = 1 := by simp [P, Ne.symm hr]
    have : (1 : ℤ) = 0 := by rw [← hP0, hzero]; rfl
    omega
  · intro hr
    subst r
    exact weaklyAdmissible_circleTimesSphere_zero

/-- With the basepoint in a bigon, the genus-one diagram of $`S^1 \times S^2` is not weakly
admissible: the periodic domain $`A + 2 B_2` has no negative coefficient. -/
theorem not_weaklyAdmissible_circleTimesSphere_one : ¬ (circleTimesSphere 1).WeaklyAdmissible := by
  simp

/-- The annulus has four corners and each bigon has two. -/
@[simp]
theorem cornerCount_circleTimesSphere (r s : Fin 3) :
    (circleTimesSphere r).cornerCount s = ![4, 2, 2] s := by
  revert r s
  simp only [cornerCount_eq_card, cornerRegion_eq]
  decide

/-- The diagram is nice exactly when its basepoint lies in the annulus: the regions without a
basepoint are then the two bigons, while with the basepoint in a bigon the annulus, of Euler
characteristic zero, is neither a bigon nor a square. -/
theorem isNice_circleTimesSphere_iff (r : Fin 3) :
    (circleTimesSphere r).IsNice ![0, 1, 1] ↔ r = 0 := by
  fin_cases r <;> simp [isNice_iff, Fin.forall_fin_succ]

/-- The bigon $`B_1`, a disk with two corners, has Maslov index one. -/
theorem maslovIndex_circleTimesSphere_single_one (r : Fin 3) :
    (circleTimesSphere r).maslovIndex ![0, 1, 1] (circleTimesSphereGenerator r 0)
      (circleTimesSphereGenerator r 1) (Pi.single 1 1) = 1 := by
  simp [cornerCount_circleTimesSphere, Pi.single_apply]
  norm_num

/-- The bigon $`B_2`, a disk with two corners, has Maslov index one. -/
theorem maslovIndex_circleTimesSphere_single_two (r : Fin 3) :
    (circleTimesSphere r).maslovIndex ![0, 1, 1] (circleTimesSphereGenerator r 0)
      (circleTimesSphereGenerator r 1) (Pi.single 2 1) = 1 := by
  simp [cornerCount_circleTimesSphere, Pi.single_apply]
  norm_num

/-- The periodic domain $`B_1 - B_2` has Maslov index zero at both generators. -/
theorem maslovIndex_circleTimesSphere_periodic (r : Fin 3) (a : Fin 2) :
    (circleTimesSphere r).maslovIndex ![0, 1, 1] (circleTimesSphereGenerator r a)
      (circleTimesSphereGenerator r a) (Pi.single 1 1 - Pi.single 2 1) = 0 := by
  fin_cases a <;> simp [cornerCount_circleTimesSphere, Pi.single_apply, Fin.sum_univ_three]

/-- With the basepoint in the annulus, every periodic domain has Maslov index zero at both
generators. -/
theorem maslovIndex_circleTimesSphere_zero_of_mem_periodicDomains (a : Fin 2) {P : Fin 3 → ℤ}
    (hP : P ∈ (circleTimesSphere 0).periodicDomains) :
    (circleTimesSphere 0).maslovIndex ![0, 1, 1] (circleTimesSphereGenerator 0 a)
      (circleTimesSphereGenerator 0 a) P = 0 := by
  rw [periodicDomains_circleTimesSphere_zero, AddSubgroup.mem_zmultiples_iff] at hP
  obtain ⟨k, rfl⟩ := hP
  rw [map_zsmul, maslovIndex_circleTimesSphere_periodic, smul_zero]

/-- With the basepoint in the annulus, the relative grading of $`p_0` over $`p_1` is one, computed
from either bigon. -/
theorem relativeGrading_circleTimesSphere_zero :
    (circleTimesSphere 0).relativeGrading ![0, 1, 1] (circleTimesSphereGenerator 0 0)
      (circleTimesSphereGenerator 0 1) = 1 := by
  rw [(isDomainBetween_circleTimesSphere_single_one 0).relativeGrading_eq
    (maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton () (by decide))
    fun _ => maslovIndex_circleTimesSphere_zero_of_mem_periodicDomains 0,
    maslovIndex_circleTimesSphere_single_one]
  simp

/-- With the basepoint in the annulus, the periodic Maslov indices vanish at both generators. -/
theorem periodicMaslovIndices_circleTimesSphere_zero (a : Fin 2) :
    (circleTimesSphere 0).periodicMaslovIndices ![0, 1, 1] (circleTimesSphereGenerator 0 a) = ⊥ :=
  periodicMaslovIndices_eq_bot_iff.mpr fun _ =>
    maslovIndex_circleTimesSphere_zero_of_mem_periodicDomains a

/-- With the basepoint in the bigon $`B_1`, the two bigons from $`p_0` to $`p_1` give the different
values $`-1` and $`1` of $`\mu(D) - 2 n_z(D)`, so this diagram has no well-defined integer relative
grading; it has one modulo two
({forward}`TauCeti.HeegaardRegionSystem.coe_relativeGrading_circleTimesSphere_one`). -/
theorem maslovIndex_sub_two_mul_circleTimesSphere_one :
    (circleTimesSphere 1).maslovIndex ![0, 1, 1] (circleTimesSphereGenerator 1 0)
        (circleTimesSphereGenerator 1 1) (Pi.single 1 1) -
          2 * (Pi.single 1 1 : Fin 3 → ℤ) ((circleTimesSphere 1).basepoint ()) = -1 ∧
      (circleTimesSphere 1).maslovIndex ![0, 1, 1] (circleTimesSphereGenerator 1 0)
        (circleTimesSphereGenerator 1 1) (Pi.single 2 1) -
          2 * (Pi.single 2 1 : Fin 3 → ℤ) ((circleTimesSphere 1).basepoint ()) = 1 := by
  rw [maslovIndex_circleTimesSphere_single_one, maslovIndex_circleTimesSphere_single_two]
  norm_num

/-- With the basepoint in the bigon $`B_1`, the periodic domains of the genus-one diagram of
$`S^1 \times S^2` are the multiples of $`A + 2 B_2`. -/
theorem periodicDomains_circleTimesSphere_one :
    (circleTimesSphere 1).periodicDomains = AddSubgroup.zmultiples ![1, 0, 2] := by
  ext D
  rw [mem_periodicDomains_circleTimesSphere_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨h1, h12⟩
    refine ⟨D 0, funext fun i => ?_⟩
    fin_cases i <;> simp <;> omega
  · rintro ⟨k, rfl⟩
    simp [mul_comm]

/-- The domain $`A + 2 B_2` has Maslov index two at both generators. -/
theorem maslovIndex_circleTimesSphere_annulus_add_two_bigon (r : Fin 3) (a : Fin 2) :
    (circleTimesSphere r).maslovIndex ![0, 1, 1] (circleTimesSphereGenerator r a)
      (circleTimesSphereGenerator r a) ![1, 0, 2] = 2 := by
  fin_cases a <;> simp [cornerCount_circleTimesSphere, Fin.sum_univ_three] <;> norm_num

/-- With the basepoint in the bigon $`B_1`, the periodic domain $`A + 2 B_2` has Maslov index two at
both generators, so the periodic Maslov indices are the even integers. -/
theorem periodicMaslovIndices_circleTimesSphere_one (a : Fin 2) :
    (circleTimesSphere 1).periodicMaslovIndices ![0, 1, 1] (circleTimesSphereGenerator 1 a) =
      AddSubgroup.zmultiples 2 := by
  rw [periodicMaslovIndices_def, periodicDomains_circleTimesSphere_one,
    AddMonoidHom.map_zmultiples, maslovIndex_circleTimesSphere_annulus_add_two_bigon]

/-- With the basepoint in the bigon $`B_1`, the diagram is strongly admissible at both generators:
a nonzero periodic domain $`k (A + 2 B_2)` of nonnegative Maslov index $`2 k` has $`k > 0`, and its
coefficient $`2 k` on $`B_2` exceeds half its index. -/
theorem stronglyAdmissible_circleTimesSphere_one (a : Fin 2) :
    (circleTimesSphere 1).StronglyAdmissible ![0, 1, 1] (circleTimesSphereGenerator 1 a) := by
  refine stronglyAdmissible_iff.mpr fun P hP hne hμ => ⟨2, ?_⟩
  rw [periodicDomains_circleTimesSphere_one, AddSubgroup.mem_zmultiples_iff] at hP
  obtain ⟨k, rfl⟩ := hP
  rw [map_zsmul, maslovIndex_circleTimesSphere_annulus_add_two_bigon] at hμ ⊢
  have hk : k ≠ 0 := by
    rintro rfl
    exact hne (zero_zsmul _)
  have hk0 : (0 : ℚ) < k := lt_of_le_of_ne (by simpa using hμ) (by exact_mod_cast hk.symm)
  simp only [zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Matrix.cons_val, Int.cast_mul]
  push_cast
  linarith

/-- With the basepoint in the bigon $`B_1`, the diagram is weakly admissible at both generators,
since it is strongly admissible there: its periodic domains $`k (A + 2 B_2)` have Maslov index
$`2 k`, so the only one of index zero is zero. It is not weakly admissible
({name}`TauCeti.HeegaardRegionSystem.not_weaklyAdmissible_circleTimesSphere_one`), since
$`A + 2 B_2` has no negative coefficient; that periodic domain has nonzero Maslov index and is not
tested by weak admissibility at a generator. -/
theorem weaklyAdmissibleAt_circleTimesSphere_one (a : Fin 2) :
    (circleTimesSphere 1).WeaklyAdmissibleAt ![0, 1, 1] (circleTimesSphereGenerator 1 a) :=
  (stronglyAdmissible_circleTimesSphere_one a).weaklyAdmissibleAt

/-- With the basepoint in the bigon $`B_1`, only finitely many nonnegative domains connect two
generators with a given Maslov index, whatever their basepoint multiplicity, since the diagram is
strongly admissible. This holds although the diagram is not weakly admissible: the multiples of
the nonnegative periodic domain $`A + 2 B_2` have Maslov indices $`2 k`, which are all different. -/
theorem finite_setOf_isDomainBetween_circleTimesSphere_one (x : (circleTimesSphere 1).Generator)
    (a : Fin 2) (m : ℚ) :
    Set.Finite {D : Fin 3 → ℤ |
      (circleTimesSphere 1).IsDomainBetween x (circleTimesSphereGenerator 1 a) D ∧ 0 ≤ D ∧
        (circleTimesSphere 1).maslovIndex ![0, 1, 1] x (circleTimesSphereGenerator 1 a) D = m} :=
  (stronglyAdmissible_circleTimesSphere_one a).finite_setOf_isDomainBetween_nonneg_index
    (by simp [Fin.sum_univ_three]) x m

/-- With the basepoint in the bigon $`B_1`, the relative grading of $`p_0` over $`p_1` is one modulo
two: the bigons give $`-1` and $`1`, which agree modulo the periodic Maslov indices. -/
theorem coe_relativeGrading_circleTimesSphere_one :
    ((circleTimesSphere 1).relativeGrading ![0, 1, 1] (circleTimesSphereGenerator 1 0)
      (circleTimesSphereGenerator 1 1) : ℚ ⧸ AddSubgroup.zmultiples (2 : ℚ)) = (1 : ℚ) := by
  rw [← periodicMaslovIndices_circleTimesSphere_one 0,
    (isDomainBetween_circleTimesSphere_single_two 1).coe_relativeGrading_eq
      (maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton () (by decide)),
    maslovIndex_circleTimesSphere_single_two]
  simp

/-- Every generator of {lean}`circleTimesSphere r` is the generator at its intersection point. -/
@[simp]
theorem circleTimesSphereGenerator_snd_zero (r : Fin 3) (x : (circleTimesSphere r).Generator) :
    circleTimesSphereGenerator r (x.2 0) = x :=
  HeegaardIntersectionSystem.point_injective _ (funext fun i => by simp [Subsingleton.elim i 0])

/-- The generators of {lean}`circleTimesSphere r` are exactly $`p_0` and $`p_1`. -/
theorem circleTimesSphereGenerator_bijective (r : Fin 3) :
    Function.Bijective (circleTimesSphereGenerator r) :=
  ⟨fun a b h => by simpa using congrFun (congrArg (circleTimesSphere r).point h) 0,
    fun x => ⟨_, circleTimesSphereGenerator_snd_zero r x⟩⟩

/-- The generators $`p_0` and $`p_1` of {lean}`circleTimesSphere r` are different. -/
theorem circleTimesSphereGenerator_zero_ne_one (r : Fin 3) :
    circleTimesSphereGenerator r 0 ≠ circleTimesSphereGenerator r 1 :=
  (circleTimesSphereGenerator_bijective r).1.ne (by decide)

/-- The chains of {lean}`circleTimesSphere r` with coefficients in {lean}`X`, split into their
coefficients at $`p_0` and at $`p_1`. -/
noncomputable def circleTimesSphereChainEquiv (r : Fin 3) (S X : Type*) [Semiring S]
    [AddCommMonoid X] [Module S X] : ((circleTimesSphere r).Generator →₀ X) ≃ₗ[S] X × X :=
  Finsupp.linearEquivFunOnFinite S X _ ≪≫ₗ
    LinearEquiv.funCongrLeft S X (Equiv.ofBijective _ (circleTimesSphereGenerator_bijective r)) ≪≫ₗ
    LinearEquiv.finTwoArrow S X

@[simp]
theorem circleTimesSphereChainEquiv_apply (r : Fin 3) (S X : Type*) [Semiring S]
    [AddCommMonoid X] [Module S X] (c : (circleTimesSphere r).Generator →₀ X) :
    circleTimesSphereChainEquiv r S X c =
      (c (circleTimesSphereGenerator r 0), c (circleTimesSphereGenerator r 1)) :=
  (rfl)

/-- With the basepoint in the bigon $`B_1`, the generators carry a Maslov grading modulo two, the
relative $`\mathbb{Z} / 2` grading of this diagram: every generator is joined to $`p_0` by a domain,
and the periodic Maslov indices are the even integers. -/
theorem exists_isMaslovGradingMod_circleTimesSphere_one :
    ∃ gr, (circleTimesSphere 1).IsMaslovGradingMod (AddSubgroup.zmultiples 2) ![0, 1, 1] gr := by
  obtain ⟨gr, hgr⟩ := exists_coe_sub_eq_of_maslovIndex_sub_two_mul_sum_mem (χ := ![0, 1, 1])
    (x₀ := circleTimesSphereGenerator 1 0) (Λ := AddSubgroup.zmultiples 2) fun E hE => by
      rw [← periodicMaslovIndices_circleTimesSphere_one 0]
      exact maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton () (by decide) _
        E hE
  refine ⟨gr, ⟨fun {x _ _} hD => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (circleTimesSphereGenerator_bijective 1).2 x
  fin_cases a
  · exact hgr (isDomainBetween_zero _) hD
  · exact hgr (isDomainBetween_circleTimesSphere_single_two 1) hD

/-- With the basepoint in the bigon $`B_1`, the generators carry no Maslov grading, since the
periodic domain $`A + 2 B_2` has Maslov index two. -/
theorem not_exists_isMaslovGrading_circleTimesSphere_one :
    ¬∃ gr, (circleTimesSphere 1).IsMaslovGrading ![0, 1, 1] gr := by
  rw [exists_isMaslovGrading_iff_forall_periodicMaslovIndices_eq_bot
    (maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton () (by decide))]
  intro h
  have h2 := h (circleTimesSphereGenerator 1 0)
  rw [periodicMaslovIndices_circleTimesSphere_one, AddSubgroup.zmultiples_eq_bot] at h2
  norm_num at h2

/-- With the basepoint in the annulus, the domains counted by the hat differential from $`p_0` to
$`p_1` are the two bigons. -/
theorem hatDomains_circleTimesSphere_zero_zero_one :
    (circleTimesSphere 0).hatDomains ![0, 1, 1] (circleTimesSphereGenerator 0 0)
      (circleTimesSphereGenerator 0 1) = {Pi.single 1 1, Pi.single 2 1} := by
  ext D
  rw [mem_hatDomains_iff]
  constructor
  · rintro ⟨hD, hz, hD0, -⟩
    -- `D - B₁` is periodic, so `D` vanishes on the annulus and `D B₁ + D B₂ = 1`.
    have hP := (isDomainBetween_circleTimesSphere_single_one 0).sub_mem_periodicDomains_iff.mpr
      ⟨hD, fun z => by simpa using hz z⟩
    rw [mem_periodicDomains_circleTimesSphere_iff] at hP
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide), sub_zero] at hP
    have h1 : 0 ≤ D 1 := hD0 1
    have h2 : 0 ≤ D 2 := hD0 2
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (by omega : D 1 = 1 ∧ D 2 = 0 ∨ D 1 = 0 ∧ D 2 = 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (funext fun i => by fin_cases i <;> simp [hP.1, h1, h2])
    · exact Or.inr (funext fun i => by fin_cases i <;> simp [hP.1, h1, h2])
  · rintro (rfl | rfl)
    · exact ⟨isDomainBetween_circleTimesSphere_single_one 0, fun _ => by simp,
        Pi.single_nonneg.mpr zero_le_one, maslovIndex_circleTimesSphere_single_one 0⟩
    · exact ⟨isDomainBetween_circleTimesSphere_single_two 0, fun _ => by simp,
        Pi.single_nonneg.mpr zero_le_one, maslovIndex_circleTimesSphere_single_two 0⟩

/-- With the basepoint in the annulus, no domain is counted by the hat differential from $`p_1` to
$`p_0`: such a domain plus the bigon $`B_1` would be a nonnegative periodic domain that is nonzero
on $`B_1`, while it must vanish on the annulus. -/
@[simp]
theorem hatDomains_circleTimesSphere_zero_one_zero :
    (circleTimesSphere 0).hatDomains ![0, 1, 1] (circleTimesSphereGenerator 0 1)
      (circleTimesSphereGenerator 0 0) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  have hP := (isDomainBetween_circleTimesSphere_single_one 0).neg.sub_mem_periodicDomains_iff.mpr
    ⟨hD, fun z => by simpa using hz z⟩
  rw [mem_periodicDomains_circleTimesSphere_iff] at hP
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide), neg_zero, sub_neg_eq_add] at hP
  have h1 : 0 ≤ D 1 := hD0 1
  have h2 : 0 ≤ D 2 := hD0 2
  omega

/-- With the basepoint in the annulus, the hat differential of the genus-one diagram of
$`S^1 \times S^2` vanishes: it counts the two bigons from $`p_0` to $`p_1`, which cancel modulo two,
and nothing else. So the hat chain complex on the two generators $`p_0` and $`p_1` has zero
differential. -/
@[simp]
theorem hatDifferential_circleTimesSphere_zero :
    (circleTimesSphere 0).hatDifferential ![0, 1, 1] = 0 := by
  refine hatDifferential_eq_zero_iff.mpr fun x y => ?_
  rw [← circleTimesSphereGenerator_snd_zero 0 x, ← circleTimesSphereGenerator_snd_zero 0 y]
  generalize (x.2 0 : Fin 2) = a
  generalize (y.2 0 : Fin 2) = b
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact weaklyAdmissible_circleTimesSphere_zero.hatCoefficient_self _ _
  · rw [hatCoefficient_def, hatDomains_circleTimesSphere_zero_zero_one,
      Set.ncard_pair (by simp [funext_iff, Fin.forall_fin_succ, Pi.single_apply]),
      ZMod.natCast_self]
  · exact hatCoefficient_eq_zero_of_hatDomains_eq_empty hatDomains_circleTimesSphere_zero_one_zero
  · exact weaklyAdmissible_circleTimesSphere_zero.hatCoefficient_self _ _

section BasepointChange

/-- Moving the basepoint of the genus-one diagram of $`S^1 \times S^2` gives the same diagram with
the basepoint in another region. -/
@[simp]
theorem withBasepoints_circleTimesSphere (r s : Fin 3) :
    (circleTimesSphere r).withBasepoints (fun _ : Unit => s) = circleTimesSphere s :=
  (rfl)

/-- Crossing the $`\alpha`-arc starting at $`p_0` from its right, the annulus $`A`, to its left, the
bigon $`B_1`, is a path from $`A` to $`B_1` crossing only $`\alpha`-arcs. -/
theorem isAlphaPath_circleTimesSphere (r : Fin 3) :
    (circleTimesSphere r).IsAlphaPath 0 [(0, true)] 1 := by
  simp

/-- The path from $`A` to $`B_1` crosses $`\alpha` algebraically once. -/
theorem alphaCrossingNumber_circleTimesSphere (r : Fin 3) :
    (circleTimesSphere r).alphaCrossingNumber [(0, true)] = Pi.single 0 1 := by
  ext i
  fin_cases i
  simp

/-- The difference $`B_1 - B_2` of the two bigons is a periodic domain for the basepoint in the
annulus. -/
theorem sub_mem_periodicDomains_circleTimesSphere_zero :
    Pi.single 1 1 - Pi.single 2 1 ∈
      ((circleTimesSphere 0).withBasepoints fun _ : Unit => 0).periodicDomains := by
  rw [withBasepoints_circleTimesSphere, periodicDomains_circleTimesSphere_zero]
  exact AddSubgroup.mem_zmultiples _

/-- Moving the basepoint from the annulus $`A` into the bigon $`B_1` carries the generator
$`B_1 - B_2` of the periodic domains for the basepoint in $`A` to $`-(A + 2 B_2)`, a generator of
the periodic domains for the basepoint in $`B_1`. -/
theorem coe_basepointChangeEquiv_circleTimesSphere :
    ((circleTimesSphere 0).basepointChangeEquiv 0 1
      ⟨_, sub_mem_periodicDomains_circleTimesSphere_zero⟩ : Fin 3 → ℤ) = -![1, 0, 2] := by
  ext i
  fin_cases i <;> simp

/-- Moving the basepoint from the annulus $`A` across $`\alpha` into the bigon $`B_1` lowers the
Maslov index of the periodic domain $`B_1 - B_2`, whose $`\alpha`-coefficient is one, from $`0` to
$`-2` at both generators. This is the combinatorial form of $`s_{z_2}(x) - s_{z_1}(x) = \alpha^*`
(up to the orientation convention), which via the Chern class formula, not formalized here, predicts
that the pairing of the first Chern class with the generator of $`H_2(S^1 \times S^2)` changes by
twice the pairing with the dual class of $`\alpha`, by the same amount at both generators. -/
theorem maslovIndex_basepointChangeEquiv_circleTimesSphere (a : Fin 2) :
    (circleTimesSphere 0).maslovIndex ![0, 1, 1] (circleTimesSphereGenerator 0 a)
      (circleTimesSphereGenerator 0 a)
      ((circleTimesSphere 0).basepointChangeEquiv 0 1
        ⟨_, sub_mem_periodicDomains_circleTimesSphere_zero⟩) = -2 := by
  rw [(isAlphaPath_circleTimesSphere 0).maslovIndex_basepointChangeEquiv_of_eq_single
      (alphaCrossingNumber_circleTimesSphere 0) (by decide) _ _ _ (a := fun _ => 1)
    (fun p => by fin_cases p <;> simp [alphaBoundary_apply]),
    maslovIndex_circleTimesSphere_periodic]
  norm_num

end BasepointChange

/-! ### Curve homology -/

/-- *The cycles of $`\alpha \cup \beta`.* In the diagram of $`S^1 \times S^2` every arc runs from
one intersection point to the other, so a $`1`-chain is a cycle exactly when its coefficients on the
two arcs leaving $`p_0` and on the two arcs leaving $`p_1` have the same sum. -/
theorem mem_arcCycles_circleTimesSphere_iff {r : Fin 3} {c : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    c ∈ (circleTimesSphere r).arcCycles ↔ c.1 0 + c.2 0 = c.1 1 + c.2 1 := by
  rw [mem_arcCycles_iff, funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, alphaArcBoundary_apply, betaArcBoundary_apply,
    circleTimesSphere_alphaNext_symm, circleTimesSphere_betaNext_symm, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Pi.zero_apply]
  omega

/-- *The curve homology of the diagram of $`S^1 \times S^2` vanishes.* Every cycle of
$`\alpha \cup \beta` is the boundary of a domain plus a combination of whole curves. -/
instance subsingleton_curveHomology_circleTimesSphere {r : Fin 3} :
    Subsingleton (circleTimesSphere r).CurveHomology := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨⟨c, hc⟩, rfl⟩ := CurveHomology.mk_surjective _ x
  rw [CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  have h := mem_arcCycles_circleTimesSphere_iff.mp hc
  -- the cycle differs from the boundary of the domain with multiplicity `c₀ - c₁` on the bigon
  -- `B₂`, for `c₀` and `c₁` its coefficients on the two `α`-arcs, by whole curves
  refine ⟨![0, 0, c.1 0 - c.1 1], mem_curveCycles_iff_exists.mpr
    ⟨⟨fun _ => c.1 0, fun p => ?_⟩, ⟨fun _ => c.2 0, fun p => ?_⟩⟩⟩ <;>
  fin_cases p <;> simp
  -- only the second `β`-coefficient needs the cycle condition
  omega

end HeegaardRegionSystem

end TauCeti
