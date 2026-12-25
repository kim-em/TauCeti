/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere
public import TauCeti.LowDimTopology.Heegaard.Triple.Torus
public import TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.Perm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The genus-one triple of a curve and its push-off

On the torus $`\mathbb{R}^2 / \mathbb{Z}^2` let $`\alpha` be the line $`y = 0` oriented by
increasing $`x`, $`\beta` the line $`x = 0` oriented by increasing $`y`, and $`\gamma` the curve
$`x = \varepsilon \cos(2\pi y)` for a small $`\varepsilon > 0`, also oriented by increasing $`y`. So
$`\gamma` is a push-off of $`\beta` by a small Hamiltonian isotopy, meeting it transversally in the
two points $`\theta_0 = (0, 1 / 4)` and $`\theta_1 = (0, 3 / 4)`. The curve $`\alpha` meets $`\beta`
in $`x_0 = (0, 0)` and $`\gamma` in $`w_0 = (\varepsilon, 0)`. The triple diagram
$`(T^2, \alpha, \beta, \gamma)` is the genus-one instance of the triples used for handleslide and
isotopy invariance in Heegaard Floer homology: $`(\alpha, \beta)` and $`(\alpha, \gamma)` are
diagrams of $`S^3` with the single generators $`x_0` and $`w_0`, and $`(\beta, \gamma)` is the
diagram of $`S^1 \times S^2` with the two generators $`\theta_0` and $`\theta_1`: its intersection
data is that of {name}`TauCeti.HeegaardRegionSystem.circleTimesSphere`, and $`\theta_a` is
{forward_lean}`TauCeti.HeegaardRegionSystem.circleTimesSphereGenerator 0 a`, here
{forward_lean}`TauCeti.HeegaardTripleRegionSystem.torusPushOffTheta a`.

The curves $`\beta` and $`\gamma` bound two bigons, $`B_1` over $`-1 / 4 < y < 1 / 4`, where
$`\gamma` lies to the right of $`\beta`, and $`B_2` over $`1 / 4 < y < 3 / 4`. The curve $`\alpha`
cuts $`B_1` into the small triangle $`\Delta` with vertices $`x_0`, $`w_0`, $`\theta_0` above it and
the triangle $`\Delta'` with vertices $`\theta_1`, $`x_0`, $`w_0` below it, and it cuts the annulus
outside the bigons into a disc $`H`. In
{forward}`TauCeti.HeegaardTripleRegionSystem.torusPushOffTriple` the regions $`H`, $`\Delta`,
$`\Delta'`, $`B_2` are $`0, 1, 2, 3` in {lean}`Fin 4`, the basepoint lies in $`H`, and the points
$`\theta_0`, $`\theta_1` are $`0, 1` in {lean}`Fin 2`. The identification of these labels with the
complementary regions of the three curves, and of the labels to either side of each arc
({forward}`TauCeti.HeegaardTripleRegionSystem.torusPushOffTriple_alphaLeft_inl` and its companions)
with the regions of the torus, is
{module -checked}`TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Region`.

The boundary of $`\Delta`, oriented with $`\Delta` on its left, runs along $`\alpha` from $`x_0` to
$`w_0`, along $`\gamma` from $`w_0` to $`\theta_0` and along $`\beta` back to $`x_0`, so $`\Delta`
is a triangle domain with corners $`x_0`, $`\theta_0`, $`w_0`. This file computes the triangle
domains, the periodic domains and the Maslov indices of the triple, which are the combinatorial
inputs of the triangle map $`x \otimes \Theta \mapsto w` before any count of holomorphic triangles.

* *Triangle domains.* A domain $`D` is a triangle domain with corners $`x_0`, $`\theta_a`, $`w_0`
  exactly when $`D \Delta = D \Delta' + 1` and $`D \Delta' + D B_2 + a = 2 D H`.
* *Periodic domains.* The triply periodic domains are the multiples of
  $`B_1 - B_2 = \Delta + \Delta' - B_2`, whose boundary is $`\beta - \gamma`; they are all periodic
  domains of $`(\beta, \gamma)`, while $`(\alpha, \beta)` and $`(\alpha, \gamma)` have none. The
  doubly periodic domains are therefore the multiples of $`B_1 - B_2`, and since $`B_1 - B_2` has
  coefficients of both signs, the triple is weakly admissible. Both bigons are domains from
  $`\theta_0` to $`\theta_1` in $`(\beta, \gamma)`.
* *Maslov index.* With all four regions discs, Sarkar's Maslov index of a triangle domain with
  corners $`x_0`, $`\theta_a`, $`w_0` is $`2 n_z(D) - a`. So adding $`B_1 - B_2` does not change it,
  the triple is strongly admissible at every triangle domain, and the triangle domains at
  $`\theta_1` have index one less than those at $`\theta_0` with the same basepoint multiplicity.
  This matches the two bigons from $`\theta_0` to $`\theta_1`: $`\theta_0` is the top generator
  $`\Theta` of the $`(\beta, \gamma)` diagram.
* *The triangle floor.* For each corner and each value of the Maslov index there are only finitely
  many nonnegative triangle domains, since the Maslov index fixes the basepoint multiplicity and
  weak admissibility bounds the nonnegative domains in each class. A nonnegative triangle domain of
  Maslov index zero has corner $`\theta_0` and is the small triangle $`\Delta`. So $`\Delta` is the
  only class that can contribute to a triangle map counting Maslov index zero triangles with corners
  $`x_0` and $`\Theta`; the count of its holomorphic representatives is analytic and is not
  formalized here.
* *Gradings.* A function $`gr` on the generators of $`(\beta, \gamma)` is a Maslov grading exactly
  when $`gr(\theta_1) = gr(\theta_0) - 1`, and then every triangle domain with corners $`x_0`,
  $`\theta_a`, $`w_0` has grading shift $`gr(w_0) - gr(x_0) - gr(\theta_0)`, whatever the gradings
  of the two diagrams of $`S^3`. Both follow from the invariance of the shift under juxtaposition
  with the bigon $`B_1` at the corner $`\theta_0`. So the contribution of the small triangle
  $`\Delta` to the triangle map $`x_0 \otimes \Theta \mapsto w_0` has degree
  $`gr(w_0) - gr(x_0) - gr(\Theta)`.
* *Triangle maps.* By the triangle floor, the combinatorial triangle maps of
  {module}`TauCeti.LowDimTopology.Heegaard.Triple.TriangleMap`, which count domains, send
  $`x_0 \otimes \theta_0` to $`w_0` and $`x_0 \otimes \theta_1` to $`0`, both the hat map and the
  minus map, the latter since $`\Delta` avoids the basepoint. With one holomorphic triangle in the
  class of $`\Delta`, this is the computation $`F(x_0 \otimes \Theta) = w_0` at the heart of the
  isotopy invariance of Heegaard Floer homology.

## Main definitions

In the namespace {name}`TauCeti.HeegaardTripleRegionSystem`:

* {forward (full := TauCeti.HeegaardTripleRegionSystem.torusPushOffTriple)}`torusPushOffTriple`: the
  incidence data of the triple.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.torusPushOffTheta)}`torusPushOffTheta`: the
  two generators $`\theta_0`, $`\theta_1` of the diagram $`(\beta, \gamma)`.

## Main results

In the namespace {name}`TauCeti.HeegaardTripleRegionSystem`:

* {forward (full := TauCeti.HeegaardTripleRegionSystem.torusPushOffTheta_bijective)}`torusPushOffTheta_bijective`:
  these are all the generators of $`(\beta, \gamma)`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.alphaBoundary_torusPushOffTriple)}`alphaBoundary_torusPushOffTriple`,
  {forward (full := TauCeti.HeegaardTripleRegionSystem.betaBoundary_torusPushOffTriple)}`betaBoundary_torusPushOffTriple`
  and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.gammaBoundary_torusPushOffTriple)}`gammaBoundary_torusPushOffTriple`:
  the boundary of a domain.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_torusPushOffTriple_iff)}`isTriangleDomain_torusPushOffTriple_iff`:
  the triangle domains.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_torusPushOffTriple_single_one)}`isTriangleDomain_torusPushOffTriple_single_one`:
  the small triangle $`\Delta` is a triangle domain at $`\theta_0`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.isBetaGammaDomainBetween_torusPushOffTriple_iff)}`isBetaGammaDomainBetween_torusPushOffTriple_iff`:
  the domains from $`\theta_0` to $`\theta_1` in $`(\beta, \gamma)`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.isBetaGammaDomainBetween_torusPushOffTriple_bigon_one)}`isBetaGammaDomainBetween_torusPushOffTriple_bigon_one`
  and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.isBetaGammaDomainBetween_torusPushOffTriple_bigon_two)}`isBetaGammaDomainBetween_torusPushOffTriple_bigon_two`:
  the two bigons are domains from $`\theta_0` to $`\theta_1`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.triplyPeriodicDomains_torusPushOffTriple)}`triplyPeriodicDomains_torusPushOffTriple`
  and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.doublyPeriodicDomains_torusPushOffTriple)}`doublyPeriodicDomains_torusPushOffTriple`:
  the periodic domains are the multiples of $`B_1 - B_2`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.weaklyAdmissible_torusPushOffTriple)}`weaklyAdmissible_torusPushOffTriple`:
  the triple is weakly admissible.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.maslovIndex_torusPushOffTriple)}`maslovIndex_torusPushOffTriple`:
  the Maslov index of a triangle domain at $`\theta_a` is $`2 n_z(D) - a`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.stronglyAdmissible_torusPushOffTriple)}`stronglyAdmissible_torusPushOffTriple`:
  the triple is strongly admissible at every triangle domain.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.finite_setOf_isTriangleDomain_torusPushOffTriple)}`finite_setOf_isTriangleDomain_torusPushOffTriple`:
  at each corner and Maslov index there are finitely many nonnegative triangle domains.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_torusPushOffTriple_and_nonneg_and_maslovIndex_eq_zero_iff)}`isTriangleDomain_torusPushOffTriple_and_nonneg_and_maslovIndex_eq_zero_iff`:
  the small triangle is the only nonnegative triangle domain of Maslov index zero.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.isBetaGammaMaslovGrading_torusPushOffTriple_iff)}`isBetaGammaMaslovGrading_torusPushOffTriple_iff`:
  the Maslov gradings of $`(\beta, \gamma)`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.IsBetaGammaMaslovGrading.gradingShift_torusPushOffTriple)}`IsBetaGammaMaslovGrading.gradingShift_torusPushOffTriple`:
  the grading shift of every triangle domain.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.hatTriangleDomains_torusPushOffTriple_theta_zero)}`hatTriangleDomains_torusPushOffTriple_theta_zero`
  and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.minusTriangleDomains_torusPushOffTriple_theta_zero)}`minusTriangleDomains_torusPushOffTriple_theta_zero`,
  with their $`\theta_1` counterparts: the domains counted by the triangle maps.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.hatTriangleMap_torusPushOffTriple_single_theta_zero)}`hatTriangleMap_torusPushOffTriple_single_theta_zero`
  and
  {forward (full := TauCeti.HeegaardTripleRegionSystem.minusTriangleMap_torusPushOffTriple_single_theta_zero)}`minusTriangleMap_torusPushOffTriple_single_theta_zero`:
  the triangle maps send $`x_0 \otimes \theta_0` to $`w_0`, and by their $`\theta_1` counterparts
  $`x_0 \otimes \theta_1` to $`0`.
* {forward (full := TauCeti.HeegaardTripleRegionSystem.torusPushOffTriple_alphaLeft_inl)}`torusPushOffTriple_alphaLeft_inl`
  and its fifteen companions: the regions to either side of each arc.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8.1 (Heegaard triples, triangle
  domains and admissibility of triples) and §9 (handleslide invariance, by triangle maps of
  triples in which $`\gamma` is obtained from $`\beta` by small isotopies and a handleslide).
* S. Sarkar, _Maslov index formulas for Whitney n-gons_, J. Symplectic Geom. *9* (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), Theorem 3.5, for the Maslov index of
  a triangle domain.
-/

public section

namespace TauCeti

namespace HeegaardTripleRegionSystem

/-- The incidence data of the line $`\alpha : y = 0`, the line $`\beta : x = 0` and its push-off
$`\gamma : x = \varepsilon \cos(2\pi y)` on the torus. The regions are the disc $`H` outside the
bigons between $`\beta` and $`\gamma` (label $`0`), the small triangle $`\Delta` with vertices
$`(0, 0)`, $`(\varepsilon, 0)`, $`(0, 1 / 4)` (label $`1`), the triangle $`\Delta'` with vertices
$`(0, 3 / 4)`, $`(0, 0)`, $`(\varepsilon, 0)` (label $`2`) and the bigon $`B_2` between
$`(0, 1 / 4)` and $`(0, 3 / 4)` (label $`3`); the basepoint lies in $`H`. The points of
$`\alpha \cap \beta` and $`\alpha \cap \gamma` are $`(0, 0)` and $`(\varepsilon, 0)`, and the points
$`0, 1` of $`\beta \cap \gamma` are $`(0, 1 / 4)` and $`(0, 3 / 4)`, with the intersection data of
{name}`HeegaardRegionSystem.circleTimesSphere`. -/
def torusPushOffTriple : HeegaardTripleRegionSystem 1 Unit (Fin 2) Unit (Fin 4) Unit where
  alphaBeta := torusIntersection
  betaGamma := (HeegaardRegionSystem.circleTimesSphere 0).toHeegaardIntersectionSystem
  alphaGamma := torusIntersection
  alphaNext := Equiv.swap (.inl ()) (.inr ())
  alphaNext_isCycleOn := isCycleOn_swap_fiber (by rintro (⟨⟩ | ⟨⟩) <;> simp) _
  betaNext := Equiv.swap (.inl ()) (.inr 1) * Equiv.swap (.inl ()) (.inr 0)
  betaNext_isCycleOn := isCycleOn_fiber_of_forall_sameCycle (by decide) _
  gammaNext := Equiv.swap (.inr ()) (.inl 1) * Equiv.swap (.inr ()) (.inl 0)
  gammaNext_isCycleOn := isCycleOn_fiber_of_forall_sameCycle (by decide) _
  alphaLeft := Sum.elim (fun _ => 1) (fun _ => 0)
  alphaRight := Sum.elim (fun _ => 2) (fun _ => 0)
  betaLeft := Sum.elim (fun _ => 0) ![3, 0]
  betaRight := Sum.elim (fun _ => 1) ![0, 2]
  gammaLeft := Sum.elim ![0, 2] (fun _ => 1)
  gammaRight := Sum.elim ![3, 0] (fun _ => 0)
  crossing_alphaBeta := by simp only [HeegaardRegionSystem.isCrossingCompatible_iff]; decide
  crossing_betaGamma := by simp only [HeegaardRegionSystem.isCrossingCompatible_iff]; decide
  crossing_alphaGamma := by simp only [HeegaardRegionSystem.isCrossingCompatible_iff]; decide
  basepoint _ := 0

/-- The basepoint of {name}`torusPushOffTriple` lies in the disc $`H`. -/
@[simp]
theorem torusPushOffTriple_basepoint (z : Unit) : torusPushOffTriple.basepoint z = 0 := by
  simp [torusPushOffTriple]

/-- The generator of the diagram $`(\beta, \gamma)` of {name}`torusPushOffTriple` at the point
{lean}`a` of $`\beta \cap \gamma`: $`\theta_0 = (0, 1 / 4)` for $`a = 0` and
$`\theta_1 = (0, 3 / 4)` for $`a = 1`. It is the generator
{lean}`HeegaardRegionSystem.circleTimesSphereGenerator 0 a` of the diagram of $`S^1 \times S^2`. -/
def torusPushOffTheta (a : Fin 2) : torusPushOffTriple.betaGamma.Generator :=
  HeegaardRegionSystem.circleTimesSphereGenerator 0 a

/-- The unique point chosen by $`\theta_a` is {lean}`a`. -/
@[simp 1100]
theorem torusPushOffTheta_point (a : Fin 2) (i : Fin 1) :
    torusPushOffTriple.betaGamma.point (torusPushOffTheta a) i = a :=
  HeegaardRegionSystem.circleTimesSphereGenerator_point 0 a i

/-- The generator chain of $`\theta_a` is supported at the point {lean}`a`. -/
@[simp 1100]
theorem generatorChain_torusPushOffTheta (a q : Fin 2) :
    torusPushOffTriple.betaGamma.generatorChain (torusPushOffTheta a) q =
      if a = q then 1 else 0 :=
  HeegaardRegionSystem.generatorChain_circleTimesSphereGenerator 0 a q

/-- The generators of the diagram $`(\beta, \gamma)` of {name}`torusPushOffTriple` are exactly
$`\theta_0` and $`\theta_1`. -/
theorem torusPushOffTheta_bijective : Function.Bijective torusPushOffTheta :=
  HeegaardRegionSystem.circleTimesSphereGenerator_bijective 0

variable (x : torusPushOffTriple.alphaBeta.Generator) (w : torusPushOffTriple.alphaGamma.Generator)

section Boundary

@[simp] private theorem alphaNext_symm_inl (u : Unit) :
    torusPushOffTriple.alphaNext.symm (.inl u) = .inr () := by cases u; decide
@[simp] private theorem alphaNext_symm_inr (u : Unit) :
    torusPushOffTriple.alphaNext.symm (.inr u) = .inl () := by cases u; decide
@[simp] private theorem betaNext_symm_inl (u : Unit) :
    torusPushOffTriple.betaNext.symm (.inl u) = .inr 1 := by cases u; decide
@[simp] private theorem betaNext_symm_inr_zero :
    torusPushOffTriple.betaNext.symm (.inr 0) = .inl () := by decide
@[simp] private theorem betaNext_symm_inr_one :
    torusPushOffTriple.betaNext.symm (.inr 1) = .inr 0 := by decide
@[simp] private theorem gammaNext_symm_inl_zero :
    torusPushOffTriple.gammaNext.symm (.inl 0) = .inr () := by decide
@[simp] private theorem gammaNext_symm_inl_one :
    torusPushOffTriple.gammaNext.symm (.inl 1) = .inl 0 := by decide
@[simp] private theorem gammaNext_symm_inr (u : Unit) :
    torusPushOffTriple.gammaNext.symm (.inr u) = .inl 1 := by cases u; decide

@[simp] private theorem generatorChain_alphaBeta :
    torusPushOffTriple.alphaBeta.generatorChain x = 1 :=
  generatorChain_torusIntersection x

@[simp] private theorem generatorChain_alphaGamma :
    torusPushOffTriple.alphaGamma.generatorChain w = 1 :=
  generatorChain_torusIntersection w


/-- The $`\alpha`-part of the boundary of a domain of {name}`torusPushOffTriple`, on the arcs
starting at $`(0, 0)` and at $`(\varepsilon, 0)`. -/
theorem alphaBoundary_torusPushOffTriple (D : Fin 4 → ℤ) :
    torusPushOffTriple.alphaBoundary D = Sum.elim (fun _ => D 1 - D 2) (fun _ => 0) := by
  ext (⟨⟩ | ⟨⟩) <;> simp [torusPushOffTriple]

/-- The $`\beta`-part of the boundary of a domain of {name}`torusPushOffTriple`. -/
theorem betaBoundary_torusPushOffTriple (D : Fin 4 → ℤ) :
    torusPushOffTriple.betaBoundary D = Sum.elim (fun _ => D 0 - D 1) ![D 3 - D 0, D 0 - D 2] := by
  ext (⟨⟩ | a)
  · simp [torusPushOffTriple]
  · fin_cases a <;> simp [torusPushOffTriple]

/-- The $`\gamma`-part of the boundary of a domain of {name}`torusPushOffTriple`. -/
theorem gammaBoundary_torusPushOffTriple (D : Fin 4 → ℤ) :
    torusPushOffTriple.gammaBoundary D = Sum.elim ![D 0 - D 3, D 2 - D 0] (fun _ => D 1 - D 0) := by
  ext (a | ⟨⟩)
  · fin_cases a <;> simp [torusPushOffTriple]
  · simp [torusPushOffTriple]

/-- The $`\alpha`-arc boundary of the $`\alpha`-boundary of a domain of {name}`torusPushOffTriple`,
at $`(0, 0)` and at $`(\varepsilon, 0)`. -/
theorem alphaArcBoundary_alphaBoundary_torusPushOffTriple (D : Fin 4 → ℤ) :
    torusPushOffTriple.alphaArcBoundary (torusPushOffTriple.alphaBoundary D) =
      Sum.elim (fun _ => D 2 - D 1) (fun _ => D 1 - D 2) := by
  ext (⟨⟩ | ⟨⟩) <;> simp [alphaBoundary_torusPushOffTriple]

/-- The $`\beta`-arc boundary of the $`\beta`-boundary of a domain of {name}`torusPushOffTriple`. -/
theorem betaArcBoundary_betaBoundary_torusPushOffTriple (D : Fin 4 → ℤ) :
    torusPushOffTriple.betaArcBoundary (torusPushOffTriple.betaBoundary D) =
      Sum.elim (fun _ => D 1 - D 2) ![2 * D 0 - D 1 - D 3, D 2 + D 3 - 2 * D 0] := by
  ext (⟨⟩ | a)
  · simp [betaBoundary_torusPushOffTriple]
  · fin_cases a <;> simp [betaBoundary_torusPushOffTriple] <;> ring

/-- The $`\gamma`-arc boundary of the $`\gamma`-boundary of a domain of {name}`torusPushOffTriple`.
-/
theorem gammaArcBoundary_gammaBoundary_torusPushOffTriple (D : Fin 4 → ℤ) :
    torusPushOffTriple.gammaArcBoundary (torusPushOffTriple.gammaBoundary D) =
      Sum.elim ![D 1 + D 3 - 2 * D 0, 2 * D 0 - D 2 - D 3] (fun _ => D 2 - D 1) := by
  ext (a | ⟨⟩)
  · fin_cases a <;> simp [gammaBoundary_torusPushOffTriple] <;> ring
  · simp [gammaBoundary_torusPushOffTriple]

end Boundary

section Domain

/-- A domain of {name}`torusPushOffTriple` is a triangle domain with corners $`x_0`, $`\theta_a`,
$`w_0` exactly when its multiplicities in $`H`, $`\Delta`, $`\Delta'`, $`B_2` satisfy
$`D \Delta = D \Delta' + 1` and $`D \Delta' + D B_2 + a = 2 D H`. -/
theorem isTriangleDomain_torusPushOffTriple_iff (a : Fin 2) (D : Fin 4 → ℤ) :
    torusPushOffTriple.IsTriangleDomain x (torusPushOffTheta a) w D ↔
      D 1 = D 2 + 1 ∧ D 2 + D 3 + (a : ℕ) = 2 * D 0 := by
  simp only [isTriangleDomain_iff, alphaArcBoundary_alphaBoundary_torusPushOffTriple,
    betaArcBoundary_betaBoundary_torusPushOffTriple,
    gammaArcBoundary_gammaBoundary_torusPushOffTriple, generatorChain_alphaBeta,
    generatorChain_alphaGamma, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    Pi.one_apply, Fin.forall_fin_two, generatorChain_torusPushOffTheta, forall_const]
  fin_cases a <;> simp <;> omega

/-- The small triangle $`\Delta` with vertices $`(0, 0)`, $`(\varepsilon, 0)`, $`(0, 1 / 4)` is a
triangle domain with corners $`x_0`, $`\theta_0`, $`w_0`. -/
theorem isTriangleDomain_torusPushOffTriple_single_one :
    torusPushOffTriple.IsTriangleDomain x (torusPushOffTheta 0) w (Pi.single 1 1) :=
  (isTriangleDomain_torusPushOffTriple_iff x w 0 _).mpr (by simp)

/-- A domain of {name}`torusPushOffTriple` is a domain from $`\theta_0` to $`\theta_1` in the
diagram $`(\beta, \gamma)` exactly when $`D \Delta = D \Delta'`, that is, it has no
$`\alpha`-boundary, and $`D \Delta' + D B_2 = 2 D H + 1`. -/
theorem isBetaGammaDomainBetween_torusPushOffTriple_iff (D : Fin 4 → ℤ) :
    torusPushOffTriple.IsBetaGammaDomainBetween (torusPushOffTheta 0) (torusPushOffTheta 1) D ↔
      D 1 = D 2 ∧ D 2 + D 3 = 2 * D 0 + 1 := by
  simp only [isBetaGammaDomainBetween_iff, alphaBoundary_torusPushOffTriple,
    betaArcBoundary_betaBoundary_torusPushOffTriple,
    gammaArcBoundary_gammaBoundary_torusPushOffTriple, funext_iff, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, Pi.sub_apply, Fin.forall_fin_two,
    generatorChain_torusPushOffTheta, forall_const, Matrix.cons_val, ↓reduceIte, Fin.isValue,
    one_ne_zero, zero_ne_one, sub_zero, zero_sub, and_true]
  omega

/-- The bigon $`B_1 = \Delta + \Delta'` is a domain from $`\theta_0` to $`\theta_1` in the diagram
$`(\beta, \gamma)`. -/
theorem isBetaGammaDomainBetween_torusPushOffTriple_bigon_one :
    torusPushOffTriple.IsBetaGammaDomainBetween (torusPushOffTheta 0) (torusPushOffTheta 1)
      ![0, 1, 1, 0] :=
  (isBetaGammaDomainBetween_torusPushOffTriple_iff _).mpr (by simp)

/-- The bigon $`B_2` is a domain from $`\theta_0` to $`\theta_1` in the diagram $`(\beta, \gamma)`.
-/
theorem isBetaGammaDomainBetween_torusPushOffTriple_bigon_two :
    torusPushOffTriple.IsBetaGammaDomainBetween (torusPushOffTheta 0) (torusPushOffTheta 1)
      ![0, 0, 0, 1] :=
  (isBetaGammaDomainBetween_torusPushOffTriple_iff _).mpr (by simp)

end Domain

section Periodic

/-- A domain of {name}`torusPushOffTriple` is triply periodic exactly when it is a multiple of
$`B_1 - B_2 = \Delta + \Delta' - B_2`. -/
theorem mem_triplyPeriodicDomains_torusPushOffTriple_iff (P : Fin 4 → ℤ) :
    P ∈ torusPushOffTriple.triplyPeriodicDomains ↔ P 0 = 0 ∧ P 2 = P 1 ∧ P 3 = -P 1 := by
  simp only [mem_triplyPeriodicDomains_iff, alphaArcBoundary_alphaBoundary_torusPushOffTriple,
    betaArcBoundary_betaBoundary_torusPushOffTriple,
    gammaArcBoundary_gammaBoundary_torusPushOffTriple, funext_iff, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, Fin.forall_fin_two, forall_const, torusPushOffTriple_basepoint,
    Matrix.cons_val]
  omega

/-- The triply periodic domains of {name}`torusPushOffTriple` are the multiples of
$`B_1 - B_2 = \Delta + \Delta' - B_2`. -/
theorem triplyPeriodicDomains_torusPushOffTriple :
    torusPushOffTriple.triplyPeriodicDomains = AddSubgroup.zmultiples ![0, 1, 1, -1] := by
  ext P
  rw [mem_triplyPeriodicDomains_torusPushOffTriple_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨h0, h2, h3⟩
    refine ⟨P 1, funext fun i => ?_⟩
    fin_cases i <;> simp [h0, h2, h3]
  · rintro ⟨k, rfl⟩
    simp

/-- The diagram $`(\alpha, \beta)` of {name}`torusPushOffTriple`, a diagram of $`S^3`, has no
nonzero periodic domain. -/
theorem alphaBetaPeriodicDomains_torusPushOffTriple :
    torusPushOffTriple.alphaBetaPeriodicDomains = ⊥ := by
  refine eq_bot_iff.mpr fun P hP => ?_
  have hT := (mem_triplyPeriodicDomains_torusPushOffTriple_iff P).mp
    (alphaBetaPeriodicDomains_le_triplyPeriodicDomains hP)
  have hγ := congrFun ((mem_alphaBetaPeriodicDomains_iff.mp hP).2.2.2) (.inr ())
  simp only [gammaBoundary_torusPushOffTriple, Sum.elim_inr, Pi.zero_apply] at hγ
  exact funext fun i => by fin_cases i <;> simp <;> omega

/-- The diagram $`(\alpha, \gamma)` of {name}`torusPushOffTriple`, a diagram of $`S^3`, has no
nonzero periodic domain. -/
theorem alphaGammaPeriodicDomains_torusPushOffTriple :
    torusPushOffTriple.alphaGammaPeriodicDomains = ⊥ := by
  refine eq_bot_iff.mpr fun P hP => ?_
  have hT := (mem_triplyPeriodicDomains_torusPushOffTriple_iff P).mp
    (alphaGammaPeriodicDomains_le_triplyPeriodicDomains hP)
  have hβ := congrFun ((mem_alphaGammaPeriodicDomains_iff.mp hP).2.2.1) (.inl ())
  simp only [betaBoundary_torusPushOffTriple, Sum.elim_inl, Pi.zero_apply] at hβ
  exact funext fun i => by fin_cases i <;> simp <;> omega

/-- The periodic domains of the diagram $`(\beta, \gamma)` of {name}`torusPushOffTriple`, a diagram
of $`S^1 \times S^2`, are the multiples of $`B_1 - B_2`. -/
theorem betaGammaPeriodicDomains_torusPushOffTriple :
    torusPushOffTriple.betaGammaPeriodicDomains = AddSubgroup.zmultiples ![0, 1, 1, -1] := by
  refine le_antisymm (triplyPeriodicDomains_torusPushOffTriple ▸
    betaGammaPeriodicDomains_le_triplyPeriodicDomains) ?_
  rw [AddSubgroup.zmultiples_le]
  have hP := (mem_triplyPeriodicDomains_torusPushOffTriple_iff ![0, 1, 1, -1]).mpr (by simp)
  rw [mem_triplyPeriodicDomains_iff] at hP
  refine mem_betaGammaPeriodicDomains_iff.mpr ⟨hP.1, ?_, hP.2.2⟩
  rw [alphaBoundary_torusPushOffTriple]
  ext (_ | _) <;> simp

/-- The sums of doubly periodic domains of {name}`torusPushOffTriple` are the multiples of
$`B_1 - B_2`. -/
theorem doublyPeriodicDomains_torusPushOffTriple :
    torusPushOffTriple.doublyPeriodicDomains = AddSubgroup.zmultiples ![0, 1, 1, -1] :=
  le_antisymm (triplyPeriodicDomains_torusPushOffTriple ▸
    doublyPeriodicDomains_le_triplyPeriodicDomains)
    (betaGammaPeriodicDomains_torusPushOffTriple ▸
      betaGammaPeriodicDomains_le_doublyPeriodicDomains)

/-- The triple {name}`torusPushOffTriple` is weakly admissible: its only nonzero sums of doubly
periodic domains are the nonzero multiples of $`B_1 - B_2`, which have coefficients of both signs.
-/
theorem weaklyAdmissible_torusPushOffTriple : torusPushOffTriple.WeaklyAdmissible := by
  rw [weaklyAdmissible_iff, doublyPeriodicDomains_torusPushOffTriple]
  rintro _ ⟨k, rfl⟩ hP
  have h1 := hP 1
  have h3 := hP 3
  simp at h1 h3
  have hk : k = 0 := by omega
  simp [hk]

end Periodic

section MaslovIndex

/-- Sarkar's Maslov index on {name}`torusPushOffTriple`, whose four regions are discs, as a
quadratic function of the multiplicities. -/
private theorem maslovIndex_torusPushOffTriple_eq (D : Fin 4 → ℤ) :
    torusPushOffTriple.maslovIndex 1 x w D =
      -1 / 2 + 3 / 4 * (D 1 : ℚ) + 3 / 4 * D 2 + 1 / 2 * D 3 + 1 / 2 * D 1 * D 3 -
        1 / 2 * D 2 * D 3 - 1 / 4 * D 1 ^ 2 + 1 / 4 * D 2 ^ 2 := by
  rw [maslovIndex_apply, eulerMeasure_apply, alphaBetaGeneratorPointMeasure_apply,
    alphaGammaGeneratorPointMeasure_apply, betaGammaIntersection_apply]
  simp only [Fintype.sum_unique, PUnit.default_eq_unit, Fin.sum_univ_four, Fin.sum_univ_two,
    alphaBetaPointMeasure_apply, betaGammaPointMeasure_apply, alphaGammaPointMeasure_apply,
    gammaBoundary_apply, Pi.one_apply, alphaNext_symm_inl, alphaNext_symm_inr,
    betaNext_symm_inr_zero, betaNext_symm_inr_one, gammaNext_symm_inl_zero,
    gammaNext_symm_inl_one]
  norm_num [torusPushOffTriple]
  ring

/-- The Maslov index of a triangle domain of {name}`torusPushOffTriple` with corners $`x_0`,
$`\theta_a`, $`w_0` is $`2 n_z(D) - a`, for the Euler characteristic $`1` of every region. -/
theorem maslovIndex_torusPushOffTriple {a : Fin 2} {D : Fin 4 → ℤ}
    (hD : torusPushOffTriple.IsTriangleDomain x (torusPushOffTheta a) w D) :
    torusPushOffTriple.maslovIndex 1 x w D = 2 * D 0 - (a : ℕ) := by
  obtain ⟨h₁, h₂⟩ := (isTriangleDomain_torusPushOffTriple_iff x w a D).mp hD
  have h₁' : (D 1 : ℚ) = D 2 + 1 := by exact_mod_cast h₁
  have h₂' : (D 2 : ℚ) + D 3 + (a : ℕ) = 2 * D 0 := by exact_mod_cast h₂
  rw [maslovIndex_torusPushOffTriple_eq]
  linear_combination (1 / 2 + (D 3 : ℚ) / 2 - ((D 1 : ℚ) + D 2) / 4) * h₁' + h₂'

/-- The triple {name}`torusPushOffTriple` is strongly admissible at every triangle domain: adding a
multiple of $`B_1 - B_2` does not change the Maslov index, and every nonzero multiple has a positive
coefficient. -/
theorem stronglyAdmissible_torusPushOffTriple {a : Fin 2} {E : Fin 4 → ℤ}
    (hE : torusPushOffTriple.IsTriangleDomain x (torusPushOffTheta a) w E) :
    torusPushOffTriple.StronglyAdmissible 1 x w E := by
  rw [stronglyAdmissible_iff]
  intro P hP hP₀ _
  have hP' := hP
  rw [doublyPeriodicDomains_torusPushOffTriple] at hP'
  obtain ⟨k, rfl⟩ := hP'
  have hEP := (hE.of_sub_mem_doublyPeriodicDomains (D' := E + k • ![0, 1, 1, -1])
    (by simpa using hP)).1
  have hμ : torusPushOffTriple.periodicMaslovIndex 1 x w E (k • ![0, 1, 1, -1]) = 0 := by
    rw [periodicMaslovIndex_def, maslovIndex_torusPushOffTriple x w hEP,
      maslovIndex_torusPushOffTriple x w hE]
    simp
  have hk : k ≠ 0 := by rintro rfl; simp at hP₀
  obtain ⟨r, hr⟩ : ∃ r, 0 < (k • ![0, 1, 1, -1] : Fin 4 → ℤ) r := by
    rcases hk.lt_or_gt with hk | hk
    · exact ⟨3, by simp; omega⟩
    · exact ⟨1, by simpa using hk⟩
  exact ⟨r, by rw [hμ, zero_div]; exact_mod_cast hr⟩

/-- *The triangle floor of the push-off triple.* The small triangle $`\Delta` with corner
$`\theta_0` is the only nonnegative triangle domain of {name}`torusPushOffTriple` with Maslov index
zero: there is none with corner $`\theta_1`. -/
theorem isTriangleDomain_torusPushOffTriple_and_nonneg_and_maslovIndex_eq_zero_iff
    (y : torusPushOffTriple.betaGamma.Generator) (D : Fin 4 → ℤ) :
    torusPushOffTriple.IsTriangleDomain x y w D ∧ 0 ≤ D ∧
        torusPushOffTriple.maslovIndex 1 x w D = 0 ↔
      y = torusPushOffTheta 0 ∧ D = Pi.single 1 1 := by
  obtain ⟨a, rfl⟩ := torusPushOffTheta_bijective.2 y
  rw [torusPushOffTheta_bijective.1.eq_iff]
  constructor
  · rintro ⟨hD, hD₀, hμ⟩
    rw [maslovIndex_torusPushOffTriple x w hD] at hμ
    have hμ' : 2 * D 0 = ((a : ℕ) : ℤ) := by
      have : (2 * D 0 : ℚ) = ((a : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨h₁, h₂⟩ := (isTriangleDomain_torusPushOffTriple_iff x w a D).mp hD
    have h2 := hD₀ 2
    have h3 := hD₀ 3
    simp only [Pi.zero_apply] at h2 h3
    fin_cases a
    · refine ⟨rfl, funext fun i => ?_⟩
      simp only [Fin.isValue, Nat.cast_zero] at hμ' h₂
      fin_cases i <;> simp <;> omega
    · simp only [Fin.isValue, Nat.cast_one] at hμ'
      omega
  · rintro ⟨rfl, rfl⟩
    have hD := isTriangleDomain_torusPushOffTriple_single_one x w
    refine ⟨hD, fun i => ?_, ?_⟩
    · simp only [Pi.zero_apply, Pi.single_apply]
      split_ifs <;> simp
    · rw [maslovIndex_torusPushOffTriple x w hD]
      simp

/-- For each corner $`\theta_a` and each value {lean}`m` of the Maslov index,
{name}`torusPushOffTriple` has only finitely many nonnegative triangle domains with corners $`x_0`,
$`\theta_a`, $`w_0` and Maslov index {lean}`m`. -/
theorem finite_setOf_isTriangleDomain_torusPushOffTriple (a : Fin 2) (m : ℚ) :
    {D : Fin 4 → ℤ | torusPushOffTriple.IsTriangleDomain x (torusPushOffTheta a) w D ∧ 0 ≤ D ∧
      torusPushOffTriple.maslovIndex 1 x w D = m}.Finite := by
  rcases Set.eq_empty_or_nonempty {D : Fin 4 → ℤ |
      torusPushOffTriple.IsTriangleDomain x (torusPushOffTheta a) w D ∧ 0 ≤ D ∧
        torusPushOffTriple.maslovIndex 1 x w D = m} with h | ⟨D₀, hD₀, -, hμ₀⟩
  · rw [h]
    exact Set.finite_empty
  refine (weaklyAdmissible_torusPushOffTriple.finite_setOf_nonneg_sub_mem D₀).subset ?_
  rintro D ⟨hD, hD₀', hμ⟩
  refine ⟨hD₀', ?_⟩
  rw [doublyPeriodicDomains_torusPushOffTriple, ← triplyPeriodicDomains_torusPushOffTriple,
    hD₀.sub_mem_triplyPeriodicDomains_iff]
  refine ⟨hD, fun _ => ?_⟩
  rw [maslovIndex_torusPushOffTriple x w hD, ← hμ₀, maslovIndex_torusPushOffTriple x w hD₀] at hμ
  have : (D 0 : ℚ) = D₀ 0 := by linarith
  simpa using this

end MaslovIndex

section Grading

/-- The basepoint multiplicity of a domain of {name}`torusPushOffTriple` is its multiplicity in
$`H`. -/
private theorem sum_basepoint_torusPushOffTriple (D : Fin 4 → ℤ) :
    ∑ z, (D (torusPushOffTriple.basepoint z) : ℚ) = D 0 := by
  simp

/-- The domain $`H + \Delta + B_2` is a triangle domain with corners $`x_0`, $`\theta_1`, $`w_0`. -/
theorem isTriangleDomain_torusPushOffTriple_theta_one :
    torusPushOffTriple.IsTriangleDomain x (torusPushOffTheta 1) w ![1, 1, 0, 1] :=
  (isTriangleDomain_torusPushOffTriple_iff x w 1 _).mpr (by simp)

variable {grAB : torusPushOffTriple.alphaBeta.Generator → ℚ}
  {grBC : torusPushOffTriple.betaGamma.Generator → ℚ}
  {grAC : torusPushOffTriple.alphaGamma.Generator → ℚ}

/-- The grading shift of a triangle domain of {name}`torusPushOffTriple` with corners $`x_0`,
$`\theta_a`, $`w_0` is $`gr(w_0) - gr(x_0) - gr(\theta_a) - a`, since its Maslov index is
$`2 n_z(D) - a`. -/
theorem gradingShift_torusPushOffTriple {a : Fin 2} {D : Fin 4 → ℤ}
    (hD : torusPushOffTriple.IsTriangleDomain x (torusPushOffTheta a) w D) :
    torusPushOffTriple.gradingShift 1 grAB grBC grAC x (torusPushOffTheta a) w D =
      grAC w - grAB x - grBC (torusPushOffTheta a) - (a : ℕ) := by
  rw [gradingShift_def, maslovIndex_torusPushOffTriple x w hD, sum_basepoint_torusPushOffTriple]
  ring

/-- The Maslov gradings of the diagram $`(\beta, \gamma)` of $`S^1 \times S^2` in
{name}`torusPushOffTriple` are the functions with $`gr(\theta_1) = gr(\theta_0) - 1`: the top
generator $`\theta_0` lies one degree above $`\theta_1`. -/
@[simp]
theorem isBetaGammaMaslovGrading_torusPushOffTriple_iff
    {gr : torusPushOffTriple.betaGamma.Generator → ℚ} :
    torusPushOffTriple.IsBetaGammaMaslovGrading 1 gr ↔
      gr (torusPushOffTheta 1) = gr (torusPushOffTheta 0) - 1 := by
  -- The diagrams `(α, β)` and `(α, γ)` have a single generator, the matching of their one point.
  let g : torusIntersection.Generator := torusIntersection.generatorOf 1 (fun _ => ())
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  have hex : ∀ y, ∃ x w E, torusPushOffTriple.IsTriangleDomain x y w E := by
    intro y
    obtain ⟨a, rfl⟩ := torusPushOffTheta_bijective.2 y
    fin_cases a
    · exact ⟨g, g, _, isTriangleDomain_torusPushOffTriple_single_one g g⟩
    · exact ⟨g, g, _, isTriangleDomain_torusPushOffTriple_theta_one g g⟩
  rw [isBetaGammaMaslovGrading_iff (grAB := 0) (grAC := 0) hex]
  constructor
  · intro h
    have hE := isTriangleDomain_torusPushOffTriple_theta_one g g
    have := h _ _ _ _ _ _ isBetaGammaDomainBetween_torusPushOffTriple_bigon_one hE
    rw [gradingShift_torusPushOffTriple g g
        (isBetaGammaDomainBetween_torusPushOffTriple_bigon_one.add_isTriangleDomain hE),
      gradingShift_torusPushOffTriple g g hE] at this
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_one,
      Nat.cast_one] at this
    linarith
  · intro h x y y' w D E hD hE
    obtain ⟨a, rfl⟩ := torusPushOffTheta_bijective.2 y
    obtain ⟨b, rfl⟩ := torusPushOffTheta_bijective.2 y'
    rw [gradingShift_torusPushOffTriple x w (hD.add_isTriangleDomain hE),
      gradingShift_torusPushOffTriple x w hE]
    fin_cases a <;> fin_cases b <;> simp [h]

/-- For every Maslov grading of the diagram $`(\beta, \gamma)` of $`S^1 \times S^2`, every triangle
domain of {name}`torusPushOffTriple` with corners $`x_0`, $`\theta_a`, $`w_0` has grading shift
$`gr(w_0) - gr(x_0) - gr(\theta_0)`, whatever the gradings of the two diagrams of $`S^3` and
whatever {lean}`a`. -/
theorem IsBetaGammaMaslovGrading.gradingShift_torusPushOffTriple
    (h : torusPushOffTriple.IsBetaGammaMaslovGrading 1 grBC) {a : Fin 2} {D : Fin 4 → ℤ}
    (hD : torusPushOffTriple.IsTriangleDomain x (torusPushOffTheta a) w D) :
    torusPushOffTriple.gradingShift 1 grAB grBC grAC x (torusPushOffTheta a) w D =
      grAC w - grAB x - grBC (torusPushOffTheta 0) := by
  rw [HeegaardTripleRegionSystem.gradingShift_torusPushOffTriple x w hD]
  have h₁ := isBetaGammaMaslovGrading_torusPushOffTriple_iff.mp h
  fin_cases a
  · simp
  · simp only [Fin.mk_one, Fin.isValue, h₁, Nat.cast_one]
    ring

end Grading

section TriangleMap

open Polynomial

/-- The domains counted by the minus triangle map of {name}`torusPushOffTriple` from $`x_0` and
$`\theta_0`: the small triangle $`\Delta` alone. -/
theorem minusTriangleDomains_torusPushOffTriple_theta_zero :
    torusPushOffTriple.minusTriangleDomains 1 x (torusPushOffTheta 0) w = {Pi.single 1 1} := by
  ext D
  rw [mem_minusTriangleDomains_iff,
    isTriangleDomain_torusPushOffTriple_and_nonneg_and_maslovIndex_eq_zero_iff]
  simp

/-- No domain is counted by the minus triangle map of {name}`torusPushOffTriple` from $`x_0` and
$`\theta_1`. -/
theorem minusTriangleDomains_torusPushOffTriple_theta_one :
    torusPushOffTriple.minusTriangleDomains 1 x (torusPushOffTheta 1) w = ∅ := by
  ext D
  rw [mem_minusTriangleDomains_iff,
    isTriangleDomain_torusPushOffTriple_and_nonneg_and_maslovIndex_eq_zero_iff,
    torusPushOffTheta_bijective.1.eq_iff]
  simp

/-- The domains counted by the hat triangle map of {name}`torusPushOffTriple` from $`x_0` and
$`\theta_0`: the small triangle $`\Delta` alone, which avoids the basepoint. -/
theorem hatTriangleDomains_torusPushOffTriple_theta_zero :
    torusPushOffTriple.hatTriangleDomains 1 x (torusPushOffTheta 0) w = {Pi.single 1 1} := by
  rw [hatTriangleDomains_eq_setOf_mem_minusTriangleDomains,
    minusTriangleDomains_torusPushOffTriple_theta_zero]
  ext D
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, torusPushOffTriple_basepoint,
    and_iff_left_iff_imp]
  rintro rfl _
  simp

/-- No domain is counted by the hat triangle map of {name}`torusPushOffTriple` from $`x_0` and
$`\theta_1`. -/
theorem hatTriangleDomains_torusPushOffTriple_theta_one :
    torusPushOffTriple.hatTriangleDomains 1 x (torusPushOffTheta 1) w = ∅ :=
  Set.eq_empty_of_subset hatTriangleDomains_subset_minusTriangleDomains
    (minusTriangleDomains_torusPushOffTriple_theta_one x w)

/-- The diagram $`(\alpha, \gamma)` of {name}`torusPushOffTriple` has a single generator, $`w_0`. -/
private theorem alphaGamma_generator_eq (w' : torusPushOffTriple.alphaGamma.Generator) : w' = w :=
  HeegaardIntersectionSystem.point_injective _ (Subsingleton.elim _ _)

/-- *The hat triangle map of the push-off triple.* It sends $`x_0 \otimes \theta_0` to $`w_0`: the
small triangle $`\Delta` is the only counted domain. -/
theorem hatTriangleMap_torusPushOffTriple_single_theta_zero (a b : ZMod 2) :
    torusPushOffTriple.hatTriangleMap 1 (Finsupp.single x a)
        (Finsupp.single (torusPushOffTheta 0) b) = Finsupp.single w (a * b) := by
  ext w'
  obtain rfl := alphaGamma_generator_eq w w'
  rw [hatTriangleMap_single_single_apply, hatTriangleCoefficient_def,
    hatTriangleDomains_torusPushOffTriple_theta_zero]
  simp

/-- The hat triangle map of the push-off triple vanishes on $`x_0 \otimes \theta_1`. -/
theorem hatTriangleMap_torusPushOffTriple_single_theta_one (a b : ZMod 2) :
    torusPushOffTriple.hatTriangleMap 1 (Finsupp.single x a)
        (Finsupp.single (torusPushOffTheta 1) b) = 0 := by
  ext w'
  rw [hatTriangleMap_single_single_apply,
    hatTriangleCoefficient_eq_zero_of_hatTriangleDomains_eq_empty
      (hatTriangleDomains_torusPushOffTriple_theta_one x w')]
  simp

/-- *The minus triangle map of the push-off triple.* It sends $`x_0 \otimes \theta_0` to $`w_0`: the
small triangle $`\Delta`, with multiplicity zero at the basepoint, is the only counted domain. -/
theorem minusTriangleMap_torusPushOffTriple_single_theta_zero (a b : (ZMod 2)[X]) :
    torusPushOffTriple.minusTriangleMap 1 (Finsupp.single x a)
        (Finsupp.single (torusPushOffTheta 0) b) = Finsupp.single w (a * b) := by
  ext w'
  obtain rfl := alphaGamma_generator_eq w w'
  rw [minusTriangleMap_single_single_apply, minusTriangleCoefficient_def,
    minusTriangleDomains_torusPushOffTriple_theta_zero]
  simp

/-- The minus triangle map of the push-off triple vanishes on $`x_0 \otimes \theta_1`. -/
theorem minusTriangleMap_torusPushOffTriple_single_theta_one (a b : (ZMod 2)[X]) :
    torusPushOffTriple.minusTriangleMap 1 (Finsupp.single x a)
        (Finsupp.single (torusPushOffTheta 1) b) = 0 := by
  ext w'
  rw [minusTriangleMap_single_single_apply,
    minusTriangleCoefficient_eq_zero_of_minusTriangleDomains_eq_empty
      (minusTriangleDomains_torusPushOffTriple_theta_one x w')]
  simp

end TriangleMap

section SideLabel

/-! ### The regions to either side of the arcs

Along $`\alpha` the points are $`x_0 = \operatorname{inl}()` and $`w_0 = \operatorname{inr}()`;
along $`\beta` and $`\gamma`, both oriented by increasing $`y`, they are $`x_0`,
$`\theta_0 = \operatorname{inr}(0)`, $`\theta_1 = \operatorname{inr}(1)` and $`w_0`,
$`\theta_0 = \operatorname{inl}(0)`, $`\theta_1 = \operatorname{inl}(1)`. The regions $`H`,
$`\Delta`, $`\Delta'`, $`B_2` are $`0, 1, 2, 3`. -/

/-- The $`\alpha`-arc from $`x_0` to $`w_0` has the small triangle $`\Delta` on its left. -/
@[simp]
theorem torusPushOffTriple_alphaLeft_inl (u : Unit) :
    torusPushOffTriple.alphaLeft (.inl u) = 1 := by
  simp [torusPushOffTriple]

/-- The $`\alpha`-arc from $`w_0` to $`x_0` has the disc $`H` on its left. -/
@[simp]
theorem torusPushOffTriple_alphaLeft_inr (u : Unit) :
    torusPushOffTriple.alphaLeft (.inr u) = 0 := by
  simp [torusPushOffTriple]

/-- The $`\alpha`-arc from $`x_0` to $`w_0` has the triangle $`\Delta'` on its right. -/
@[simp]
theorem torusPushOffTriple_alphaRight_inl (u : Unit) :
    torusPushOffTriple.alphaRight (.inl u) = 2 := by
  simp [torusPushOffTriple]

/-- The $`\alpha`-arc from $`w_0` to $`x_0` has the disc $`H` on its right. -/
@[simp]
theorem torusPushOffTriple_alphaRight_inr (u : Unit) :
    torusPushOffTriple.alphaRight (.inr u) = 0 := by
  simp [torusPushOffTriple]

/-- The $`\beta`-arc from $`x_0` to $`\theta_0` has the disc $`H` on its left. -/
@[simp]
theorem torusPushOffTriple_betaLeft_inl (u : Unit) :
    torusPushOffTriple.betaLeft (.inl u) = 0 := by
  simp [torusPushOffTriple]

/-- The $`\beta`-arc from $`\theta_0` to $`\theta_1` has the bigon $`B_2` on its left. -/
@[simp]
theorem torusPushOffTriple_betaLeft_inr_zero :
    torusPushOffTriple.betaLeft (.inr 0) = 3 := by
  simp [torusPushOffTriple]

/-- The $`\beta`-arc from $`\theta_1` to $`x_0` has the disc $`H` on its left. -/
@[simp]
theorem torusPushOffTriple_betaLeft_inr_one :
    torusPushOffTriple.betaLeft (.inr 1) = 0 := by
  simp [torusPushOffTriple]

/-- The $`\beta`-arc from $`x_0` to $`\theta_0` has the small triangle $`\Delta` on its right. -/
@[simp]
theorem torusPushOffTriple_betaRight_inl (u : Unit) :
    torusPushOffTriple.betaRight (.inl u) = 1 := by
  simp [torusPushOffTriple]

/-- The $`\beta`-arc from $`\theta_0` to $`\theta_1` has the disc $`H` on its right. -/
@[simp]
theorem torusPushOffTriple_betaRight_inr_zero :
    torusPushOffTriple.betaRight (.inr 0) = 0 := by
  simp [torusPushOffTriple]

/-- The $`\beta`-arc from $`\theta_1` to $`x_0` has the triangle $`\Delta'` on its right. -/
@[simp]
theorem torusPushOffTriple_betaRight_inr_one :
    torusPushOffTriple.betaRight (.inr 1) = 2 := by
  simp [torusPushOffTriple]

/-- The $`\gamma`-arc from $`\theta_0` to $`\theta_1` has the disc $`H` on its left. -/
@[simp]
theorem torusPushOffTriple_gammaLeft_inl_zero :
    torusPushOffTriple.gammaLeft (.inl 0) = 0 := by
  simp [torusPushOffTriple]

/-- The $`\gamma`-arc from $`\theta_1` to $`w_0` has the triangle $`\Delta'` on its left. -/
@[simp]
theorem torusPushOffTriple_gammaLeft_inl_one :
    torusPushOffTriple.gammaLeft (.inl 1) = 2 := by
  simp [torusPushOffTriple]

/-- The $`\gamma`-arc from $`w_0` to $`\theta_0` has the small triangle $`\Delta` on its left. -/
@[simp]
theorem torusPushOffTriple_gammaLeft_inr (u : Unit) :
    torusPushOffTriple.gammaLeft (.inr u) = 1 := by
  simp [torusPushOffTriple]

/-- The $`\gamma`-arc from $`\theta_0` to $`\theta_1` has the bigon $`B_2` on its right. -/
@[simp]
theorem torusPushOffTriple_gammaRight_inl_zero :
    torusPushOffTriple.gammaRight (.inl 0) = 3 := by
  simp [torusPushOffTriple]

/-- The $`\gamma`-arc from $`\theta_1` to $`w_0` has the disc $`H` on its right. -/
@[simp]
theorem torusPushOffTriple_gammaRight_inl_one :
    torusPushOffTriple.gammaRight (.inl 1) = 0 := by
  simp [torusPushOffTriple]

/-- The $`\gamma`-arc from $`w_0` to $`\theta_0` has the disc $`H` on its right. -/
@[simp]
theorem torusPushOffTriple_gammaRight_inr (u : Unit) :
    torusPushOffTriple.gammaRight (.inr u) = 0 := by
  simp [torusPushOffTriple]

end SideLabel

end HeegaardTripleRegionSystem

end TauCeti
