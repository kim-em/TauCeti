/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery
public import TauCeti.LowDimTopology.Heegaard.StableInvariant
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Qify
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.RingTheory.MvPolynomial.Prime
import scripts.DocRoles

set_option doc.verso true

/-!
# The genus-zero Heegaard diagram of the Hopf link

On the sphere $`S^2` let $`\alpha` be an oriented great circle, with four points $`x_0`, $`x_1`,
$`x_2`, $`x_3` in this order along it, and call the hemisphere on its left the inside. The curve
$`\beta` passes through the same four points in the same order, crossing $`\alpha` at each of them,
and runs alternately outside and inside $`\alpha`, close to it: from $`x_0` to $`x_1` and from
$`x_2` to $`x_3` outside, from $`x_1` to $`x_2` and from $`x_3` to $`x_0` inside. So $`\alpha` and
$`\beta` cut the sphere into six disks:

* four bigons, each bounded by an arc of $`\alpha` and an arc of $`\beta`: $`B_0` inside, along the
  arc from $`x_1` to $`x_2`; $`B_1` outside, along the arc from $`x_0` to $`x_1`; $`B_2` inside,
  along the arc from $`x_3` to $`x_0`; $`B_3` outside, along the arc from $`x_2` to $`x_3`;
* two rectangles with four corners: $`R_{\mathrm{in}}`, the rest of the inside, and
  $`R_{\mathrm{out}}`, the rest of the outside.

Placing $`w_1`, $`w_2`, $`z_1`, $`z_2` in $`B_0`, $`B_1`, $`B_2`, $`B_3` gives a four-pointed
genus-zero diagram of a two-component link, in which $`w_1` and $`z_1` mark the first component and
$`w_2` and $`z_2` the second: each of the two components of $`S^2 - \alpha` and of $`S^2 - \beta`
contains exactly one $`w` and one $`z` of the same component. This is the standard genus-zero
diagram of the Hopf link. The identification of the link, like that of the region labels below with
the complementary regions of the curves, is geometric and is not formalized here; the computations
below concern the recorded incidence data.

{forward_lean}`TauCeti.HeegaardRegionSystem.hopfLink b` records this incidence data, with the points
indexed by {lean}`Fin 4`, the regions $`B_0`, $`B_1`, $`B_2`, $`B_3`, $`R_{\mathrm{in}}`,
$`R_{\mathrm{out}}` by $`0, \ldots, 5` in {lean}`Fin 6`, and a basepoint $`t` in the region $`b(t)`.
The link diagram is {forward_lean (ns := TauCeti.HeegaardRegionSystem)}`hopfLink ![0, 1, 2, 3]`,
with the basepoints $`w_1, w_2, z_1, z_2 = 0, 1, 2, 3`; the $`w`'s and $`z`'s of the component $`q`
in {lean}`Fin 2` are $`[\{0\}, \{1\}](q)` and $`[\{2\}, \{3\}](q)`.

*Domains.* A domain from $`x_a` to $`x_c` is determined by three linear equations
({forward}`TauCeti.HeegaardRegionSystem.isDomainBetween_hopfLink_iff`) in which only the sum of the
multiplicities of the two rectangles enters. For regions that are disks, the Maslov index is
explicit ({forward}`TauCeti.HeegaardRegionSystem.maslovIndex_hopfLink`). The nonnegative domains of
Maslov index one, the domains counted by the minus differential, are:

* the bigon $`B_0` from $`x_1` to $`x_2`, $`B_1` from $`x_1` to $`x_0`, $`B_2` from $`x_3` to $`x_0`
  and $`B_3` from $`x_3` to $`x_2`, each the only one between its two generators
  ({forward}`TauCeti.HeegaardRegionSystem.minusDomains_hopfLink_one_two` and its three companions);
* in the opposite directions, two domains each: the complements of the reversed bigon in the two
  disks bounded by $`\alpha` and by $`\beta` that contain it, such as $`B_2 + R_{\mathrm{in}}` and
  $`B_2 + R_{\mathrm{out}}` from $`x_2` to $`x_1`
  ({forward}`TauCeti.HeegaardRegionSystem.minusDomains_hopfLink_two_one` and its three companions);
* nothing between generators of the same parity, whose domains have even Maslov index
  ({forward}`TauCeti.HeegaardRegionSystem.minusDomains_hopfLink_eq_empty_of_even`).

The periodic domains of the link diagram are the multiples of $`R_{\mathrm{out}} - R_{\mathrm{in}}`
({forward}`TauCeti.HeegaardRegionSystem.periodicDomains_hopfLink`), so it is weakly admissible
({forward}`TauCeti.HeegaardRegionSystem.weaklyAdmissible_hopfLink`).

*Gradings.* The generators $`x_0`, $`x_1`, $`x_2`, $`x_3` have the Alexander multigradings
$`(0, 1)`, $`(0, 0)`, $`(1, 0)`, $`(1, 1)`
({forward}`TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading`), the symmetric multigradings
$`(\pm1/2, \pm1/2)` of the Hopf link shifted by $`(1/2, 1/2)` to make them integers: every domain
$`D` from $`x` to $`y` has $`A_q(x) - A_q(y) = n_{z_q}(D) - n_{w_q}(D)`
({forward}`TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading`), and
the periodic values vanish
({forward}`TauCeti.HeegaardRegionSystem.periodicComponentAlexanderValues_hopfLink`). Relative to the
$`w`'s, their Maslov gradings are $`-1`, $`-2`, $`-1`, $`0`
({forward}`TauCeti.HeegaardRegionSystem.hopfLinkMaslovGrading_sub_hopfLinkMaslovGrading`),
normalized here by $`M(x_3) = 0`; the absolute normalization is not formalized here.

*The full complex.* With one variable for each basepoint, the full multi-pointed differential is
$`\partial x_1 = X_{w_2} x_0 + X_{w_1} x_2`, $`\partial x_3 = X_{z_1} x_0 + X_{z_2} x_2` and
$`\partial x_0 = \partial x_2 = 0`
({forward}`TauCeti.HeegaardRegionSystem.fullCoefficient_hopfLink`): the two domains counted in each
opposite direction have the same multiplicities at the basepoints and cancel modulo two. It squares
to zero ({forward}`TauCeti.HeegaardRegionSystem.fullDifferential_hopfLink_comp_self_eq_zero`). Every
counted domain meets a basepoint, so the hat differential vanishes and
$`\widehat{\operatorname{HFL}}` of the diagram has rank four
({forward}`TauCeti.HeegaardRegionSystem.finrank_hatHomology_hopfLink`), one generator in each
Alexander multigrading, as $`\widehat{\operatorname{HFL}}` of the Hopf link does.

*The generalized Floer complexes.* For $`s = (s_0, s_1)`, the generalized Floer complex $`A^-(H, s)`
of Manolescu and Ozsváth ({name}`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential`) is the free
$`\mathbb{F}_2[U_0, U_1]`-module on the four generators with differential
({forward}`TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient_hopfLink`)

$`\partial_s x_1 = U_1^{[s_1 \ge 1]} x_0 + U_0^{[s_0 \ge 1]} x_2`,
$`\partial_s x_3 = U_0^{[s_0 \le 0]} x_0 + U_1^{[s_1 \le 0]} x_2`,

and $`\partial_s x_0 = \partial_s x_2 = 0`, where $`[P]` is $`1` when $`P` holds and $`0` otherwise.
In the symmetric normalization the conditions $`s_q \ge 1` and $`s_q \le 0` read $`s_q \ge 1/2` and
$`s_q \le -1/2`. It squares to zero for every $`s`
({forward}`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_hopfLink_comp_self_eq_zero`). On the
span of $`x_1` and $`x_3` its matrix has determinant $`U_1 - U_0` for every $`s`, so the cycles are
the chains supported on $`x_0` and $`x_2`
({forward}`TauCeti.HeegaardRegionSystem.mem_ker_linkSurgeryDifferential_hopfLink_iff`), and

$`H_*(A^-(H, s)) \cong \mathbb{F}_2[U_0, U_1] / (U_0 - U_1)`

for every $`s` ({forward}`TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`): a single
tower, on which the two variables act alike. These complexes, with the inclusion and vertical maps
of {module}`TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery`, are the vertices and the first maps
of the surgery hypercube of the Hopf link.

As for the other differentials of {name}`TauCeti.HeegaardRegionSystem`, the coefficients count
domains rather than holomorphic disks. In a genus-zero diagram every counted domain here is a disk
with two convex corners, so each has a unique holomorphic representative up to translation; that
identification is not formalized here. Manolescu and Ozsváth work over the power series ring; the
complexes here are the polynomial ones.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.hopfLink`: the diagram, with its basepoints in given
  regions.
* {forward}`TauCeti.HeegaardRegionSystem.hopfLinkGenerator` and
  {forward}`TauCeti.HeegaardRegionSystem.hopfLinkGeneratorEquiv`: its four generators.
* {forward}`TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading` and
  {forward}`TauCeti.HeegaardRegionSystem.hopfLinkMaslovGrading`: their integer gradings.
* {forward}`TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`: the homology of
  $`A^-(H, s)`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.isDomainBetween_hopfLink_iff`: the domains of the diagram.
* {forward}`TauCeti.HeegaardRegionSystem.minusDomains_hopfLink_one_two` and its companions: the
  domains counted by the minus differential.
* {forward}`TauCeti.HeegaardRegionSystem.weaklyAdmissible_hopfLink`: the link diagram is weakly
  admissible.
* {forward}`TauCeti.HeegaardRegionSystem.hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading` and
  {forward}`TauCeti.HeegaardRegionSystem.hopfLinkMaslovGrading_sub_hopfLinkMaslovGrading`: the
  gradings.
* {forward}`TauCeti.HeegaardRegionSystem.fullCoefficient_hopfLink`: the full link Floer
  differential.
* {forward}`TauCeti.HeegaardRegionSystem.finrank_hatHomology_hopfLink`:
  $`\widehat{\operatorname{HFL}}` has rank four.
* {forward}`TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient_hopfLink` and
  {forward}`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_hopfLink_comp_self_eq_zero`: the
  generalized Floer complexes $`A^-(H, s)`.
* {forward}`TauCeti.HeegaardRegionSystem.mem_ker_linkSurgeryDifferential_hopfLink_iff` and
  {forward}`TauCeti.HeegaardRegionSystem.hopfLinkLinkSurgeryHomologyEquiv`: the homology of
  $`A^-(H, s)` is $`\mathbb{F}_2[U_0, U_1] / (U_0 - U_1)` for every $`s`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. *8* (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), for multi-pointed diagrams of links,
  the Alexander multigrading and link Floer homology.
* C. Manolescu and P. Ozsváth, _Heegaard Floer homology and integer surgeries on links_,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317), §4, for the generalized Floer complexes
  $`A^-(H, s)`.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable {B : Type*}

/-- The genus-zero Heegaard diagram of the Hopf link, with a basepoint $`t` in the region $`b(t)`.
The points $`x_0`, $`x_1`, $`x_2`, $`x_3` are indexed by {lean}`Fin 4` and follow each other in this
order along both curves. The regions $`0, \ldots, 5` are the bigons $`B_0`, $`B_1`, $`B_2`, $`B_3`
and the rectangles $`R_{\mathrm{in}}`, $`R_{\mathrm{out}}`. The $`\alpha`-arc starting at $`x_j` has
$`R_{\mathrm{in}}`, $`B_0`, $`R_{\mathrm{in}}`, $`B_2` on its left and $`B_1`, $`R_{\mathrm{out}}`,
$`B_3`, $`R_{\mathrm{out}}` on its right, for $`j = 0, 1, 2, 3`; the $`\beta`-arc starting at $`x_j`
has $`B_1`, $`R_{\mathrm{in}}`, $`B_3`, $`R_{\mathrm{in}}` on its left and $`R_{\mathrm{out}}`,
$`B_0`, $`R_{\mathrm{out}}`, $`B_2` on its right. -/
def hopfLink (b : B → Fin 6) : HeegaardRegionSystem 1 (Fin 4) (Fin 6) B where
  pointFintype := inferInstance
  alpha _ := 0
  beta _ := 0
  alphaNext := finRotate 4
  alphaNext_isCycleOn i :=
    Set.eq_univ_of_forall (s := {_p : Fin 4 | (0 : Fin 1) = i}) (fun _ => Subsingleton.elim _ _) ▸
      isCycleOn_finRotate
  betaNext := finRotate 4
  betaNext_isCycleOn i :=
    Set.eq_univ_of_forall (s := {_p : Fin 4 | (0 : Fin 1) = i}) (fun _ => Subsingleton.elim _ _) ▸
      isCycleOn_finRotate
  alphaLeft := ![4, 0, 4, 2]
  alphaRight := ![1, 5, 3, 5]
  betaLeft := ![1, 4, 3, 4]
  betaRight := ![5, 0, 5, 2]
  regionNonempty := inferInstance
  crossingCompatible := by simp only [isCrossingCompatible_iff]; decide
  regionCovered r := Or.inl (by revert r; decide)
  basepoint := b

variable {b : B → Fin 6}

/-- All four intersection points lie on the unique $`\alpha`-curve. -/
@[simp]
theorem hopfLink_alpha (j : Fin 4) : (hopfLink b).alpha j = 0 :=
  (rfl)

/-- All four intersection points lie on the unique $`\beta`-curve. -/
@[simp]
theorem hopfLink_beta (j : Fin 4) : (hopfLink b).beta j = 0 :=
  (rfl)

@[simp]
theorem hopfLink_alphaNext_apply (j : Fin 4) : (hopfLink b).alphaNext j = j + 1 :=
  finRotate_apply j

@[simp]
theorem hopfLink_betaNext_apply (j : Fin 4) : (hopfLink b).betaNext j = j + 1 :=
  finRotate_apply j

@[simp]
theorem hopfLink_alphaNext_symm_apply (j : Fin 4) : (hopfLink b).alphaNext.symm j = j - 1 := by
  rw [Equiv.symm_apply_eq, hopfLink_alphaNext_apply, sub_add_cancel]

@[simp]
theorem hopfLink_betaNext_symm_apply (j : Fin 4) : (hopfLink b).betaNext.symm j = j - 1 := by
  rw [Equiv.symm_apply_eq, hopfLink_betaNext_apply, sub_add_cancel]

@[simp]
theorem hopfLink_alphaLeft (j : Fin 4) : (hopfLink b).alphaLeft j = ![4, 0, 4, 2] j :=
  (rfl)

@[simp]
theorem hopfLink_alphaRight (j : Fin 4) : (hopfLink b).alphaRight j = ![1, 5, 3, 5] j :=
  (rfl)

@[simp]
theorem hopfLink_betaLeft (j : Fin 4) : (hopfLink b).betaLeft j = ![1, 4, 3, 4] j :=
  (rfl)

@[simp]
theorem hopfLink_betaRight (j : Fin 4) : (hopfLink b).betaRight j = ![5, 0, 5, 2] j :=
  (rfl)

@[simp]
theorem hopfLink_basepoint (t : B) : (hopfLink b).basepoint t = b t :=
  (rfl)

/-- Moving the basepoints of {lean}`hopfLink b` gives {lean}`hopfLink b'`. -/
@[simp]
theorem withBasepoints_hopfLink {B' : Type*} (b' : B' → Fin 6) :
    (hopfLink b).withBasepoints b' = hopfLink b' :=
  (rfl)

/-! ### Generators and domains -/

/-- The generator of {lean}`hopfLink b` at the intersection point $`x_a`. -/
def hopfLinkGenerator (b : B → Fin 6) (a : Fin 4) : (hopfLink b).Generator :=
  (hopfLink b).generatorOf 1 (fun _ => a) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- The unique point chosen by {lean}`hopfLinkGenerator b a` is $`x_a`. -/
@[simp 1100]
theorem hopfLinkGenerator_point (a : Fin 4) (i : Fin 1) :
    (hopfLink b).point (hopfLinkGenerator b a) i = a := by
  simp [hopfLinkGenerator]

/-- Every generator of {lean}`hopfLink b` is the generator at its intersection point. -/
@[simp]
theorem hopfLinkGenerator_snd_zero (x : (hopfLink b).Generator) :
    hopfLinkGenerator b (x.2 0) = x :=
  HeegaardIntersectionSystem.point_injective _ (funext fun i => by simp [Subsingleton.elim i 0])

/-- The generators of {lean}`hopfLink b` correspond to the intersection points $`x_0`, $`x_1`,
$`x_2`, $`x_3`. -/
@[expose, simps apply symm_apply]
def hopfLinkGeneratorEquiv (b : B → Fin 6) : Fin 4 ≃ (hopfLink b).Generator where
  toFun := hopfLinkGenerator b
  invFun x := x.2 0
  left_inv a := by
    simpa only [HeegaardIntersectionSystem.point_apply] using hopfLinkGenerator_point (b := b) a 0
  right_inv := hopfLinkGenerator_snd_zero

/-- Generators at distinct intersection points are distinct. -/
@[simp]
theorem hopfLinkGenerator_inj {a c : Fin 4} :
    hopfLinkGenerator b a = hopfLinkGenerator b c ↔ a = c :=
  (hopfLinkGeneratorEquiv b).injective.eq_iff

/-- The generator chain of {lean}`hopfLinkGenerator b a` is supported at $`x_a`. -/
@[simp 1100]
theorem generatorChain_hopfLinkGenerator (a q : Fin 4) :
    (hopfLink b).generatorChain (hopfLinkGenerator b a) q = if a = q then 1 else 0 := by
  rw [HeegaardIntersectionSystem.generatorChain_apply]
  simp [hopfLinkGenerator]

/-- The value of the $`\alpha`-boundary cycle condition of {lean}`hopfLink b` at the four points. -/
private theorem alphaArcBoundary_alphaBoundary_hopfLink (D : Fin 6 → ℤ) (q : Fin 4) :
    (hopfLink b).alphaArcBoundary ((hopfLink b).alphaBoundary D) q =
      ![D 1 + D 2 - (D 4 + D 5), D 4 + D 5 - (D 0 + D 1), D 0 + D 3 - (D 4 + D 5),
        D 4 + D 5 - (D 2 + D 3)] q := by
  fin_cases q <;> simp <;> ring

/-- The value of the $`\beta`-boundary cycle condition of {lean}`hopfLink b` at the four points. -/
private theorem betaArcBoundary_betaBoundary_hopfLink (D : Fin 6 → ℤ) (q : Fin 4) :
    (hopfLink b).betaArcBoundary ((hopfLink b).betaBoundary D) q =
      ![D 4 + D 5 - (D 1 + D 2), D 0 + D 1 - (D 4 + D 5), D 4 + D 5 - (D 0 + D 3),
        D 2 + D 3 - (D 4 + D 5)] q := by
  fin_cases q <;> simp <;> ring

/-- A domain of {lean}`hopfLink b` joins $`x_a` to $`x_c` exactly when its multiplicities satisfy
three linear equations, one for each of the points $`x_0`, $`x_1`, $`x_2`. Only the sum
$`D(R_{\mathrm{in}}) + D(R_{\mathrm{out}})` of the two rectangles enters. -/
theorem isDomainBetween_hopfLink_iff (a c : Fin 4) (D : Fin 6 → ℤ) :
    (hopfLink b).IsDomainBetween (hopfLinkGenerator b a) (hopfLinkGenerator b c) D ↔
      D 1 + D 2 - (D 4 + D 5) = (if c = 0 then 1 else 0) - (if a = 0 then 1 else 0) ∧
        D 4 + D 5 - (D 0 + D 1) = (if c = 1 then 1 else 0) - (if a = 1 then 1 else 0) ∧
          D 0 + D 3 - (D 4 + D 5) = (if c = 2 then 1 else 0) - (if a = 2 then 1 else 0) := by
  simp only [isDomainBetween_iff, funext_iff, alphaArcBoundary_alphaBoundary_hopfLink,
    betaArcBoundary_betaBoundary_hopfLink, Pi.sub_apply, generatorChain_hopfLinkGenerator]
  constructor
  · intro h
    have h0 := h.1 0
    have h1 := h.1 1
    have h2 := h.1 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    exact ⟨h0.trans (by simp), h1.trans (by simp), h2.trans (by simp)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun q => ?_, fun q => ?_⟩ <;>
      fin_cases a <;> fin_cases c <;> fin_cases q <;> simp_all <;> omega

/-- Every two generators of {lean}`hopfLink b` are joined by a domain. -/
theorem exists_isDomainBetween_hopfLink (x y : (hopfLink b).Generator) :
    ∃ D, (hopfLink b).IsDomainBetween x y D := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv b).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv b).surjective y
  simp_rw [hopfLinkGeneratorEquiv_apply, isDomainBetween_hopfLink_iff]
  -- the domain with `D B₀ = e₂`, `D B₁ = -e₁ - e₂`, `D B₂ = e₀ + e₁ + e₂` and zero on `B₃` and the
  -- rectangles, where `e_q` is the right-hand side of the equation at `x_q`
  let e : Fin 4 → ℤ := fun q => (if c = q then 1 else 0) - (if a = q then 1 else 0)
  refine ⟨![e 2, -e 1 - e 2, e 0 + e 1 + e 2, 0, 0, 0], ?_⟩
  fin_cases a <;> fin_cases c <;> decide

/-- The four bigons have two corners each and the two rectangles have four. -/
@[simp]
theorem cornerCount_hopfLink (r : Fin 6) : (hopfLink b).cornerCount r = ![2, 2, 2, 2, 4, 4] r := by
  simp only [cornerCount_eq_card, cornerRegion_eq, hopfLink_alphaLeft, hopfLink_alphaRight,
    hopfLink_alphaNext_symm_apply]
  revert r
  decide

/-- *The Maslov index of a domain of {lean}`hopfLink b`*, for regions that are disks. The bigons
have Euler measure $`1 / 2` and the rectangles $`0`, and the point measure at $`x_a` is a quarter of
the sum of the multiplicities at the four corners there: the two rectangles and two of the bigons.
-/
theorem maslovIndex_hopfLink (a c : Fin 4) (D : Fin 6 → ℤ) :
    (hopfLink b).maslovIndex 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) D =
      ((2 * (D 0 + D 1 + D 2 + D 3) + 2 * (D 4 + D 5) +
        ![D 1 + D 2, D 0 + D 1, D 0 + D 3, D 2 + D 3] a +
        ![D 1 + D 2, D 0 + D 1, D 0 + D 3, D 2 + D 3] c : ℤ) : ℚ) / 4 := by
  simp only [maslovIndex_apply, eulerMeasure_apply, generatorPointMeasure_apply,
    pointMeasure_apply, cornerCount_hopfLink, Fin.sum_univ_succ, Fin.sum_univ_zero,
    hopfLinkGenerator_point]
  fin_cases a <;> fin_cases c <;> simp <;> ring

/-! ### The domains counted by the minus differential -/

/-- The domains of {lean}`hopfLink b` counted by the minus differential, the nonnegative domains of
Maslov index one, as linear conditions on their multiplicities. -/
private theorem mem_minusDomains_hopfLink_iff (a c : Fin 4) (D : Fin 6 → ℤ) :
    D ∈ (hopfLink b).minusDomains 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) ↔
      (D 1 + D 2 - (D 4 + D 5) = (if c = 0 then 1 else 0) - (if a = 0 then 1 else 0) ∧
        D 4 + D 5 - (D 0 + D 1) = (if c = 1 then 1 else 0) - (if a = 1 then 1 else 0) ∧
          D 0 + D 3 - (D 4 + D 5) = (if c = 2 then 1 else 0) - (if a = 2 then 1 else 0)) ∧
        (0 ≤ D 0 ∧ 0 ≤ D 1 ∧ 0 ≤ D 2 ∧ 0 ≤ D 3 ∧ 0 ≤ D 4 ∧ 0 ≤ D 5) ∧
          2 * (D 0 + D 1 + D 2 + D 3) + 2 * (D 4 + D 5) +
            ![D 1 + D 2, D 0 + D 1, D 0 + D 3, D 2 + D 3] a +
            ![D 1 + D 2, D 0 + D 1, D 0 + D 3, D 2 + D 3] c = 4 := by
  rw [mem_minusDomains_iff, isDomainBetween_hopfLink_iff, maslovIndex_hopfLink,
    div_eq_one_iff_eq (by norm_num), Pi.le_def]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Pi.zero_apply]
  norm_cast

/-- Two generators of the same parity are not joined by a domain counted by the minus
differential: no domain between them has Maslov index one. -/
theorem minusDomains_hopfLink_eq_empty_of_even {a c : Fin 4} (h : Even ((a : ℕ) + c)) :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b a) (hopfLinkGenerator b c) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨⟨h0, h1, h2⟩, -, hμ⟩ := (mem_minusDomains_hopfLink_iff a c D).mp hD
  fin_cases a <;> fin_cases c <;> simp [Nat.even_iff] at h h0 h1 h2 hμ <;> omega

/-- The bigon $`B_0` is the only domain from $`x_1` to $`x_2` counted by the minus differential. -/
@[simp]
theorem minusDomains_hopfLink_one_two :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 1) (hopfLinkGenerator b 2) =
      {Pi.single 0 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_singleton_iff, funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The bigon $`B_1` is the only domain from $`x_1` to $`x_0` counted by the minus differential. -/
@[simp]
theorem minusDomains_hopfLink_one_zero :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 1) (hopfLinkGenerator b 0) =
      {Pi.single 1 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_singleton_iff, funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The bigon $`B_2` is the only domain from $`x_3` to $`x_0` counted by the minus differential. -/
@[simp]
theorem minusDomains_hopfLink_three_zero :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 3) (hopfLinkGenerator b 0) =
      {Pi.single 2 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_singleton_iff, funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- The bigon $`B_3` is the only domain from $`x_3` to $`x_2` counted by the minus differential. -/
@[simp]
theorem minusDomains_hopfLink_three_two :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 3) (hopfLinkGenerator b 2) =
      {Pi.single 3 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_singleton_iff, funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- From $`x_2` back to $`x_1` the minus differential counts two domains, the complements
$`B_2 + R_{\mathrm{in}}` and $`B_2 + R_{\mathrm{out}}` of the bigon $`B_0` in the disk inside
$`\alpha` and in the disk bounded by $`\beta` that contains it. -/
@[simp]
theorem minusDomains_hopfLink_two_one :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 2) (hopfLinkGenerator b 1) =
      {Pi.single 2 1 + Pi.single 4 1, Pi.single 2 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
    funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- From $`x_0` back to $`x_1` the minus differential counts two domains, the complements
$`B_3 + R_{\mathrm{in}}` and $`B_3 + R_{\mathrm{out}}` of the bigon $`B_1` in the two disks bounded
by $`\beta` and by $`\alpha` that contain it. -/
@[simp]
theorem minusDomains_hopfLink_zero_one :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 0) (hopfLinkGenerator b 1) =
      {Pi.single 3 1 + Pi.single 4 1, Pi.single 3 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
    funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- From $`x_0` back to $`x_3` the minus differential counts two domains, the complements
$`B_0 + R_{\mathrm{in}}` and $`B_0 + R_{\mathrm{out}}` of the bigon $`B_2` in the two disks bounded
by $`\alpha` and by $`\beta` that contain it. -/
@[simp]
theorem minusDomains_hopfLink_zero_three :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 0) (hopfLinkGenerator b 3) =
      {Pi.single 0 1 + Pi.single 4 1, Pi.single 0 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
    funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-- From $`x_2` back to $`x_3` the minus differential counts two domains, the complements
$`B_1 + R_{\mathrm{in}}` and $`B_1 + R_{\mathrm{out}}` of the bigon $`B_3` in the two disks bounded
by $`\beta` and by $`\alpha` that contain it. -/
@[simp]
theorem minusDomains_hopfLink_two_three :
    (hopfLink b).minusDomains 1 (hopfLinkGenerator b 2) (hopfLinkGenerator b 3) =
      {Pi.single 1 1 + Pi.single 4 1, Pi.single 1 1 + Pi.single 5 1} := by
  ext D
  rw [mem_minusDomains_hopfLink_iff, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff,
    funext_iff]
  simp [Fin.forall_fin_succ, Pi.single_apply]
  omega

/-! ### The link diagram: periodic domains and the Alexander multigrading -/

/-- *The periodic domains of the Hopf link diagram* are the multiples of
$`R_{\mathrm{out}} - R_{\mathrm{in}}`: once the four basepoints $`w_1`, $`w_2`, $`z_1`, $`z_2` are
placed in the four bigons, only the two rectangles carry a domain whose boundary is a combination of
whole curves. -/
theorem periodicDomains_hopfLink :
    (hopfLink ![0, 1, 2, 3]).periodicDomains =
      AddSubgroup.zmultiples (Pi.single 5 1 - Pi.single 4 1) := by
  ext P
  rw [AddSubgroup.mem_zmultiples_iff, mem_periodicDomains_iff,
    ← isDomainBetween_self_iff_arcBoundary_eq_zero (x := hopfLinkGenerator _ 0),
    isDomainBetween_hopfLink_iff]
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, hopfLink_basepoint]
  constructor <;> intro h <;> simp at h ⊢ <;> omega

/-- *The Hopf link diagram is weakly admissible*: its periodic domains
$`k(R_{\mathrm{out}} - R_{\mathrm{in}})` have coefficients of both signs unless they vanish. -/
theorem weaklyAdmissible_hopfLink : (hopfLink ![0, 1, 2, 3]).WeaklyAdmissible := by
  rw [weaklyAdmissible_iff, periodicDomains_hopfLink]
  rintro P ⟨k, rfl⟩ hP
  have h4 := hP 4
  have h5 := hP 5
  simp at h4 h5
  simp [show k = 0 by omega]

/-- The Alexander multigrading of the generators of the Hopf link diagram, for the components $`0`
(with $`w_1` and $`z_1`) and $`1` (with $`w_2` and $`z_2`): the generators $`x_0`, $`x_1`, $`x_2`,
$`x_3` have the multigradings $`(0, 1)`, $`(0, 0)`, $`(1, 0)` and $`(1, 1)`. These are the symmetric
gradings $`(\pm1/2, \pm1/2)` of the Hopf link shifted by $`(1/2, 1/2)`, which makes them integers.
-/
def hopfLinkAlexanderGrading (q : Fin 2) (x : (hopfLink ![0, 1, 2, 3]).Generator) : ℤ :=
  ![![0, 0, 1, 1], ![1, 0, 0, 1]] q ((hopfLink ![0, 1, 2, 3]).point x 0)

@[simp]
theorem hopfLinkAlexanderGrading_hopfLinkGenerator (q : Fin 2) (a : Fin 4) :
    hopfLinkAlexanderGrading q (hopfLinkGenerator _ a) = ![![0, 0, 1, 1], ![1, 0, 0, 1]] q a := by
  simp [hopfLinkAlexanderGrading]

/-- *The Alexander multigrading of the Hopf link diagram.* For every domain {lean}`D` from {lean}`x`
to {lean}`y` and each component {lean}`q`, $`A_q(x) - A_q(y) = n_{z_q}(D) - n_{w_q}(D)`. This is the
hypothesis on the multigrading under which the generalized Floer complexes $`A^-(H, s)` are defined.
-/
theorem hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading
    {x y : (hopfLink ![0, 1, 2, 3]).Generator} {D : Fin 6 → ℤ}
    (hD : (hopfLink ![0, 1, 2, 3]).IsDomainBetween x y D) (q : Fin 2) :
    hopfLinkAlexanderGrading q x - hopfLinkAlexanderGrading q y =
      (hopfLink ![0, 1, 2, 3]).componentAlexanderMultiplicity ![{0}, {1}] ![{2}, {3}] D q := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, hopfLinkGeneratorEquiv_apply] at hD ⊢
  obtain ⟨h0, h1, h2⟩ := (isDomainBetween_hopfLink_iff a c D).mp hD
  fin_cases q <;> fin_cases a <;> fin_cases c <;> simp at h0 h1 h2 ⊢ <;> omega

/-- The periodic values of the Alexander multigrading of the Hopf link diagram vanish, so its
relative Alexander multigrading is a vector of integers. -/
@[simp]
theorem periodicComponentAlexanderValues_hopfLink :
    (hopfLink ![0, 1, 2, 3]).periodicComponentAlexanderValues ![{0}, {1}] ![{2}, {3}] = ⊥ := by
  refine periodicComponentAlexanderValues_eq_bot_iff.mpr fun E hα hβ => funext fun q => ?_
  have hE := (isDomainBetween_self_iff_arcBoundary_eq_zero
    (x := hopfLinkGenerator ![0, 1, 2, 3] 0)).mpr ⟨hα, hβ⟩
  rw [← hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading hE,
    sub_self, Pi.zero_apply]

/-- The relative Alexander multigrading of the Hopf link diagram is the difference of the
multigradings {name}`hopfLinkAlexanderGrading`. -/
theorem relativeComponentAlexanderGrading_hopfLink (x y : (hopfLink ![0, 1, 2, 3]).Generator) :
    (hopfLink ![0, 1, 2, 3]).relativeComponentAlexanderGrading ![{0}, {1}] ![{2}, {3}] x y =
      fun q => hopfLinkAlexanderGrading q x - hopfLinkAlexanderGrading q y := by
  obtain ⟨D, hD⟩ := exists_isDomainBetween_hopfLink x y
  rw [hD.relativeComponentAlexanderGrading_eq periodicComponentAlexanderValues_hopfLink]
  exact funext fun q => (hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading hD q).symm

/-- The Maslov grading of the generators $`x_0`, $`x_1`, $`x_2`, $`x_3` of the Hopf link diagram,
relative to the $`w`'s: $`-1`, $`-2`, $`-1` and $`0`. -/
def hopfLinkMaslovGrading (x : (hopfLink ![0, 1, 2, 3]).Generator) : ℤ :=
  ![-1, -2, -1, 0] ((hopfLink ![0, 1, 2, 3]).point x 0)

@[simp]
theorem hopfLinkMaslovGrading_hopfLinkGenerator (a : Fin 4) :
    hopfLinkMaslovGrading (hopfLinkGenerator _ a) = ![-1, -2, -1, 0] a := by
  simp [hopfLinkMaslovGrading]

/-- *The Maslov grading of the Hopf link diagram.* For every domain {lean}`D` from {lean}`x` to
{lean}`y`, $`M(x) - M(y) = \mu(D) - 2 (n_{w_1}(D) + n_{w_2}(D))`, where the regions are disks. -/
theorem hopfLinkMaslovGrading_sub_hopfLinkMaslovGrading
    {x y : (hopfLink ![0, 1, 2, 3]).Generator} {D : Fin 6 → ℤ}
    (hD : (hopfLink ![0, 1, 2, 3]).IsDomainBetween x y D) :
    (hopfLinkMaslovGrading x - hopfLinkMaslovGrading y : ℚ) =
      (hopfLink ![0, 1, 2, 3]).maslovIndex 1 x y D - 2 * (D 0 + D 1) := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, hopfLinkGeneratorEquiv_apply] at hD ⊢
  obtain ⟨h0, h1, h2⟩ := (isDomainBetween_hopfLink_iff a c D).mp hD
  rw [maslovIndex_hopfLink]
  qify at h0 h1 h2
  fin_cases a <;> fin_cases c <;> simp at h0 h1 h2 ⊢ <;> linarith

/-! ### The full link Floer complex -/

section Full

open MvPolynomial

/-- The domains $`B + R_{\mathrm{in}}` and $`B + R_{\mathrm{out}}` are distinct. -/
private theorem single_add_single_four_ne (r : Fin 6) :
    (Pi.single r 1 + Pi.single 4 1 : Fin 6 → ℤ) ≠ Pi.single r 1 + Pi.single 5 1 :=
  fun he => by simpa [Pi.single_apply] using congrFun he 4

/-- The domains $`B + R_{\mathrm{in}}` and $`B + R_{\mathrm{out}}` have the same multiplicities at
the four basepoints of the link diagram, which lie in the bigons. -/
private theorem single_add_single_four_basepoint_hopfLink (r : Fin 6) (t : Fin 4) :
    (Pi.single r 1 + Pi.single 4 1 : Fin 6 → ℤ) ((hopfLink ![0, 1, 2, 3]).basepoint t) =
      (Pi.single r 1 + Pi.single 5 1 : Fin 6 → ℤ) ((hopfLink ![0, 1, 2, 3]).basepoint t) := by
  fin_cases t <;> simp [Pi.single_apply]

/-- When the minus differential counts the two domains $`B + R_{\mathrm{in}}` and
$`B + R_{\mathrm{out}}` from $`x_a` to $`x_c`, for a region $`B`, the full coefficient vanishes: the
two domains have the same multiplicities at the basepoints, so their monomials cancel modulo two. -/
private theorem fullCoefficient_hopfLink_eq_zero_of_pair {a c : Fin 4} (r : Fin 6)
    (h : (hopfLink ![0, 1, 2, 3]).minusDomains 1 (hopfLinkGenerator _ a)
      (hopfLinkGenerator _ c) = {Pi.single r 1 + Pi.single 4 1, Pi.single r 1 + Pi.single 5 1}) :
    (hopfLink ![0, 1, 2, 3]).fullCoefficient 1 (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) =
      0 := by
  rw [fullCoefficient_def, h, finsum_mem_pair (single_add_single_four_ne r)]
  simp only [single_add_single_four_basepoint_hopfLink, CharTwo.add_self_eq_zero]

/-- *The full link Floer differential of the Hopf link diagram*, with one variable for each
basepoint $`w_1`, $`w_2`, $`z_1`, $`z_2` ($`0`, $`1`, $`2`, $`3`): the coefficient from $`x_a` to
$`x_c` is the entry $`(a, c)` of this matrix. The four bigons give the four nonzero entries
$`x_1 \mapsto X_{w_2} x_0 + X_{w_1} x_2` and $`x_3 \mapsto X_{z_1} x_0 + X_{z_2} x_2`. The two
domains counted in each opposite direction carry the same monomial and cancel modulo two. -/
theorem fullCoefficient_hopfLink (a c : Fin 4) :
    (hopfLink ![0, 1, 2, 3]).fullCoefficient 1 (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) =
      ![![0, 0, 0, 0], ![X 1, 0, X 0, 0], ![0, 0, 0, 0], ![X 2, 0, X 3, 0]] a c := by
  have heven {a c : Fin 4} (h : Even ((a : ℕ) + c)) :
      (hopfLink ![0, 1, 2, 3]).fullCoefficient 1 (hopfLinkGenerator _ a)
        (hopfLinkGenerator _ c) = 0 :=
    fullCoefficient_eq_zero_of_minusDomains_eq_empty (minusDomains_hopfLink_eq_empty_of_even h)
  fin_cases a <;> fin_cases c
  -- the entries `(a, c)` in lexicographic order: generators of the same parity, pairs of domains
  -- cancelling modulo two, and the four bigons
  · exact heven (by decide)
  · exact fullCoefficient_hopfLink_eq_zero_of_pair 3 minusDomains_hopfLink_zero_one
  · exact heven (by decide)
  · exact fullCoefficient_hopfLink_eq_zero_of_pair 0 minusDomains_hopfLink_zero_three
  · simp [fullCoefficient_def, Fin.prod_univ_four]
  · exact heven (by decide)
  · simp [fullCoefficient_def, Fin.prod_univ_four]
  · exact heven (by decide)
  · exact heven (by decide)
  · exact fullCoefficient_hopfLink_eq_zero_of_pair 2 minusDomains_hopfLink_two_one
  · exact heven (by decide)
  · exact fullCoefficient_hopfLink_eq_zero_of_pair 1 minusDomains_hopfLink_two_three
  · simp [fullCoefficient_def, Fin.prod_univ_four]
  · exact heven (by decide)
  · simp [fullCoefficient_def, Fin.prod_univ_four]
  · exact heven (by decide)

/-- The full differential of the Hopf link diagram on the generator $`x_1`:
$`\partial x_1 = X_{w_2} x_0 + X_{w_1} x_2`. -/
theorem fullDifferential_hopfLink_single_one (p : MvPolynomial (Fin 4) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).fullDifferential 1 (Finsupp.single (hopfLinkGenerator _ 1) p) =
      Finsupp.single (hopfLinkGenerator _ 0) (p * X 1) +
        Finsupp.single (hopfLinkGenerator _ 2) (p * X 0) := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, fullDifferential_single_apply, fullCoefficient_hopfLink]
  fin_cases c <;> simp

/-- The full differential of the Hopf link diagram on the generator $`x_3`:
$`\partial x_3 = X_{z_1} x_0 + X_{z_2} x_2`. -/
theorem fullDifferential_hopfLink_single_three (p : MvPolynomial (Fin 4) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).fullDifferential 1 (Finsupp.single (hopfLinkGenerator _ 3) p) =
      Finsupp.single (hopfLinkGenerator _ 0) (p * X 2) +
        Finsupp.single (hopfLinkGenerator _ 2) (p * X 3) := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, fullDifferential_single_apply, fullCoefficient_hopfLink]
  fin_cases c <;> simp

/-- The full differential of the Hopf link diagram vanishes on the generators $`x_0` and $`x_2`. -/
theorem fullDifferential_hopfLink_single_of_even {a : Fin 4} (ha : Even (a : ℕ))
    (p : MvPolynomial (Fin 4) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).fullDifferential 1 (Finsupp.single (hopfLinkGenerator _ a) p) =
      0 := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, fullDifferential_single_apply, fullCoefficient_hopfLink]
  fin_cases a <;> fin_cases c <;> simp [Nat.even_iff] at ha ⊢

/-- *The full differential of the Hopf link diagram squares to zero*: it maps $`x_1` and $`x_3`
into the span of $`x_0` and $`x_2`, on which it vanishes. -/
theorem fullDifferential_hopfLink_comp_self_eq_zero :
    (hopfLink ![0, 1, 2, 3]).fullDifferential 1 ∘ₗ (hopfLink ![0, 1, 2, 3]).fullDifferential 1 =
      0 := by
  refine Finsupp.lhom_ext fun x p => ?_
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  rw [hopfLinkGeneratorEquiv_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
  all_goals first
    | rw [fullDifferential_hopfLink_single_of_even (by decide), map_zero]
    | rw [fullDifferential_hopfLink_single_one, map_add,
        fullDifferential_hopfLink_single_of_even (a := 0) (by decide),
        fullDifferential_hopfLink_single_of_even (a := 2) (by decide), add_zero]
    | rw [fullDifferential_hopfLink_single_three, map_add,
        fullDifferential_hopfLink_single_of_even (a := 0) (by decide),
        fullDifferential_hopfLink_single_of_even (a := 2) (by decide), add_zero]

/-- The minus differential of the Hopf link diagram counts finitely many domains between any two
generators. -/
theorem finite_minusDomains_hopfLink (x y : (hopfLink b).Generator) :
    ((hopfLink b).minusDomains 1 x y).Finite := by
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv b).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv b).surjective y
  fin_cases a <;> fin_cases c <;>
    simp [minusDomains_hopfLink_eq_empty_of_even, Nat.even_iff, Set.finite_insert]

/-- *The hat differential of the Hopf link diagram vanishes*: each domain counted by the minus
differential meets one of the four basepoints. -/
@[simp]
theorem hatDifferential_hopfLink : (hopfLink ![0, 1, 2, 3]).hatDifferential 1 = 0 := by
  refine hatDifferential_eq_zero_iff.mpr fun x y => ?_
  obtain ⟨a, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective x
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, hopfLinkGeneratorEquiv_apply,
    ← constantCoeff_fullCoefficient (finite_minusDomains_hopfLink _ _), fullCoefficient_hopfLink]
  fin_cases a <;> fin_cases c <;> simp

/-- The hat differential of the Hopf link diagram squares to zero, since it vanishes. -/
theorem hatDifferential_hopfLink_comp_self_eq_zero :
    (hopfLink ![0, 1, 2, 3]).hatDifferential 1 ∘ₗ (hopfLink ![0, 1, 2, 3]).hatDifferential 1 =
      0 := by
  rw [hatDifferential_hopfLink, LinearMap.zero_comp]

/-- *The hat link Floer homology of the Hopf link diagram has rank four*, one generator in each
of the four Alexander multigradings, as $`\widehat{\operatorname{HFL}}` of the Hopf link does. -/
theorem finrank_hatHomology_hopfLink :
    Module.finrank (ZMod 2)
      ((hopfLink ![0, 1, 2, 3]).hatHomology 1 hatDifferential_hopfLink_comp_self_eq_zero) = 4 := by
  rw [(((hopfLink ![0, 1, 2, 3]).hatDifferential 1).homologyEquivOfEqZero _
      hatDifferential_hopfLink).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_congr (hopfLinkGeneratorEquiv _).symm,
    Fintype.card_fin]

end Full

/-! ### The generalized Floer complexes $`A^-(H, s)` -/

section LinkSurgery

open MvPolynomial

/-- The exponent of $`U_q` contributed by a bigon of $`w_q` from a generator of Alexander grading
$`0` to one of Alexander grading $`1` is $`1` when $`s_q \ge 1` and $`0` otherwise. -/
private theorem X_pow_toNat_one_add_max_sub_max (q : Fin 2) (t : ℤ) :
    (X q : MvPolynomial (Fin 2) (ZMod 2)) ^ (1 + max (-t) 0 - max (1 - t) 0).toNat =
      if 1 ≤ t then X q else 1 := by
  split_ifs with h
  · rw [show (1 + max (-t) 0 - max (1 - t) 0).toNat = 1 by omega, pow_one]
  · rw [show (1 + max (-t) 0 - max (1 - t) 0).toNat = 0 by omega, pow_zero]

/-- The exponent of $`U_q` contributed by a bigon of $`z_q` from a generator of Alexander grading
$`1` to one of Alexander grading $`0` is $`1` when $`s_q \le 0` and $`0` otherwise. -/
private theorem X_pow_toNat_max_sub_max (q : Fin 2) (t : ℤ) :
    (X q : MvPolynomial (Fin 2) (ZMod 2)) ^ (max (1 - t) 0 - max (-t) 0).toNat =
      if t ≤ 0 then X q else 1 := by
  split_ifs with h
  · rw [show (max (1 - t) 0 - max (-t) 0).toNat = 1 by omega, pow_one]
  · rw [show (max (1 - t) 0 - max (-t) 0).toNat = 0 by omega, pow_zero]

/-- When the minus differential counts the two domains $`B + R_{\mathrm{in}}` and
$`B + R_{\mathrm{out}}` from $`x_a` to $`x_c`, the coefficient of $`A^-(H, s)` vanishes: the two
domains have the same multiplicities at the basepoints, so their monomials cancel modulo two. -/
private theorem linkSurgeryCoefficient_hopfLink_eq_zero_of_pair (s : Fin 2 → ℤ) {a c : Fin 4}
    (r : Fin 6)
    (h : (hopfLink ![0, 1, 2, 3]).minusDomains 1 (hopfLinkGenerator _ a)
      (hopfLinkGenerator _ c) = {Pi.single r 1 + Pi.single 4 1, Pi.single r 1 + Pi.single 5 1}) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryCoefficient 1 ![{0}, {1}] hopfLinkAlexanderGrading s
      (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) = 0 := by
  rw [linkSurgeryCoefficient_def, h, finsum_mem_pair (single_add_single_four_ne r)]
  simp only [single_add_single_four_basepoint_hopfLink, CharTwo.add_self_eq_zero]

/-- *The generalized Floer complexes $`A^-(H, s)` of the Hopf link diagram.* For the Alexander
multigrading {name}`hopfLinkAlexanderGrading` and $`s = (s_0, s_1)`, the coefficient of the
differential of $`A^-(H, s)` from $`x_a` to $`x_c` is the entry $`(a, c)` of this matrix over
$`\mathbb{F}_2[U_0, U_1]`, $`U_q = X q`: the bigons of $`w_1` and $`w_2` contribute $`U_q` when
$`s_q \ge 1` and $`1` otherwise, and those of $`z_1` and $`z_2` contribute $`U_q` when $`s_q \le 0`
and $`1` otherwise. -/
theorem linkSurgeryCoefficient_hopfLink (s : Fin 2 → ℤ) (a c : Fin 4) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryCoefficient 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) =
      ![![0, 0, 0, 0], ![if 1 ≤ s 1 then X 1 else 1, 0, if 1 ≤ s 0 then X 0 else 1, 0],
        ![0, 0, 0, 0], ![if s 0 ≤ 0 then X 0 else 1, 0, if s 1 ≤ 0 then X 1 else 1, 0]] a c := by
  have heven {a c : Fin 4} (h : Even ((a : ℕ) + c)) :
      (hopfLink ![0, 1, 2, 3]).linkSurgeryCoefficient 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (hopfLinkGenerator _ a) (hopfLinkGenerator _ c) = 0 := by
    rw [linkSurgeryCoefficient_def, minusDomains_hopfLink_eq_empty_of_even h, finsum_mem_empty]
  fin_cases a <;> fin_cases c
  -- the entries `(a, c)` in lexicographic order: generators of the same parity, pairs of domains
  -- cancelling modulo two, and the four bigons
  · exact heven (by decide)
  · exact linkSurgeryCoefficient_hopfLink_eq_zero_of_pair s 3 minusDomains_hopfLink_zero_one
  · exact heven (by decide)
  · exact linkSurgeryCoefficient_hopfLink_eq_zero_of_pair s 0 minusDomains_hopfLink_zero_three
  · simp [linkSurgeryCoefficient_def, Fin.prod_univ_two, X_pow_toNat_one_add_max_sub_max]
  · exact heven (by decide)
  · simp [linkSurgeryCoefficient_def, Fin.prod_univ_two, X_pow_toNat_one_add_max_sub_max]
  · exact heven (by decide)
  · exact heven (by decide)
  · exact linkSurgeryCoefficient_hopfLink_eq_zero_of_pair s 2 minusDomains_hopfLink_two_one
  · exact heven (by decide)
  · exact linkSurgeryCoefficient_hopfLink_eq_zero_of_pair s 1 minusDomains_hopfLink_two_three
  · simp [linkSurgeryCoefficient_def, Fin.prod_univ_two, X_pow_toNat_max_sub_max]
  · exact heven (by decide)
  · simp [linkSurgeryCoefficient_def, Fin.prod_univ_two, X_pow_toNat_max_sub_max]
  · exact heven (by decide)

/-- The differential of $`A^-(H, s)` on the generator $`x_1`:
$`\partial_s x_1 = U_1^{[s_1 \ge 1]} x_0 + U_0^{[s_0 \ge 1]} x_2`, from the bigons of $`w_2` and
$`w_1`. -/
theorem linkSurgeryDifferential_hopfLink_single_one (s : Fin 2 → ℤ)
    (p : MvPolynomial (Fin 2) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (Finsupp.single (hopfLinkGenerator _ 1) p) =
      Finsupp.single (hopfLinkGenerator _ 0) (p * if 1 ≤ s 1 then X 1 else 1) +
        Finsupp.single (hopfLinkGenerator _ 2) (p * if 1 ≤ s 0 then X 0 else 1) := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_single_apply,
    linkSurgeryCoefficient_hopfLink]
  fin_cases c <;> simp

/-- The differential of $`A^-(H, s)` on the generator $`x_3`:
$`\partial_s x_3 = U_0^{[s_0 \le 0]} x_0 + U_1^{[s_1 \le 0]} x_2`, from the bigons of $`z_1` and
$`z_2`. -/
theorem linkSurgeryDifferential_hopfLink_single_three (s : Fin 2 → ℤ)
    (p : MvPolynomial (Fin 2) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (Finsupp.single (hopfLinkGenerator _ 3) p) =
      Finsupp.single (hopfLinkGenerator _ 0) (p * if s 0 ≤ 0 then X 0 else 1) +
        Finsupp.single (hopfLinkGenerator _ 2) (p * if s 1 ≤ 0 then X 1 else 1) := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_single_apply,
    linkSurgeryCoefficient_hopfLink]
  fin_cases c <;> simp

/-- The differential of $`A^-(H, s)` vanishes on the generators $`x_0` and $`x_2`. -/
theorem linkSurgeryDifferential_hopfLink_single_of_even (s : Fin 2 → ℤ) {a : Fin 4}
    (ha : Even (a : ℕ)) (p : MvPolynomial (Fin 2) (ZMod 2)) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s
        (Finsupp.single (hopfLinkGenerator _ a) p) = 0 := by
  ext y
  obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
  rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_single_apply,
    linkSurgeryCoefficient_hopfLink]
  fin_cases a <;> fin_cases c <;> simp [Nat.even_iff] at ha ⊢

/-- *The differential of $`A^-(H, s)` squares to zero* for every {lean}`s`, since the full
differential of the Hopf link diagram does. -/
theorem linkSurgeryDifferential_hopfLink_comp_self_eq_zero (s : Fin 2 → ℤ) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s ∘ₗ
        (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
          s =
      0 :=
  linkSurgeryDifferential_comp_self_eq_zero (zs := ![{2}, {3}])
    hopfLinkAlexanderGrading_sub_hopfLinkAlexanderGrading
    fullDifferential_hopfLink_comp_self_eq_zero

/-- *The differential of $`A^-(H, s)` on a chain.* The coefficients of $`\partial_s c` at $`x_0` and
$`x_2` are $`c_1 U_1^{[s_1 \ge 1]} + c_3 U_0^{[s_0 \le 0]}` and
$`c_1 U_0^{[s_0 \ge 1]} + c_3 U_1^{[s_1 \le 0]}`, where $`c_a` is the coefficient of $`x_a` in
{lean}`c`; its coefficients at $`x_1` and $`x_3` vanish. -/
theorem linkSurgeryDifferential_hopfLink_apply (s : Fin 2 → ℤ)
    (c : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) (e : Fin 4) :
    (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading s c
        (hopfLinkGenerator _ e) =
      ![c (hopfLinkGenerator _ 1) * (if 1 ≤ s 1 then X 1 else 1) +
          c (hopfLinkGenerator _ 3) * (if s 0 ≤ 0 then X 0 else 1), 0,
        c (hopfLinkGenerator _ 1) * (if 1 ≤ s 0 then X 0 else 1) +
          c (hopfLinkGenerator _ 3) * (if s 1 ≤ 0 then X 1 else 1), 0] e := by
  rw [linkSurgeryDifferential_apply, Finsupp.sum_fintype _ _ (by simp),
    ← (hopfLinkGeneratorEquiv _).sum_comp, Fin.sum_univ_four]
  fin_cases e <;> simp [linkSurgeryCoefficient_hopfLink]

/-- *The cycles of $`A^-(H, s)`* are the chains supported on $`x_0` and $`x_2`. The two components
of the differential on the span of $`x_1` and $`x_3` form a matrix of determinant $`U_1 - U_0`,
which is not a zero divisor. -/
theorem mem_ker_linkSurgeryDifferential_hopfLink_iff (s : Fin 2 → ℤ)
    {c : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)} :
    c ∈ LinearMap.ker ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
        hopfLinkAlexanderGrading s) ↔
      c (hopfLinkGenerator _ 1) = 0 ∧ c (hopfLinkGenerator _ 3) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h0 := congr($h (hopfLinkGenerator _ 0))
    have h2 := congr($h (hopfLinkGenerator _ 2))
    simp only [linkSurgeryDifferential_hopfLink_apply, FunLike.coe_zero, Pi.zero_apply,
      Matrix.cons_val] at h0 h2
    -- The two components form the matrix `M` applied to `(c₁, c₃)`, and `det M = U₁ - U₀`.
    have hv := Matrix.eq_zero_of_mulVec_eq_zero (v := ![c (hopfLinkGenerator _ 1),
        c (hopfLinkGenerator _ 3)])
      (M := !![if 1 ≤ s 1 then X 1 else 1, if s 0 ≤ 0 then X 0 else 1;
        if 1 ≤ s 0 then X 0 else 1, if s 1 ≤ 0 then X 1 else 1]) (by
        rw [Matrix.det_fin_two_of]
        convert (prime_X_sub_X (R := ZMod 2) (by decide : (1 : Fin 2) ≠ 0)).ne_zero using 1
        split_ifs <;> first | (exfalso; omega) | ring) (by
        funext i
        fin_cases i
        · simpa [mul_comm] using h0
        · simpa [mul_comm] using h2)
    exact ⟨congr_fun hv 0, congr_fun hv 1⟩
  · rintro ⟨h1, h3⟩
    ext y
    obtain ⟨e, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
    rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_hopfLink_apply, h1, h3]
    fin_cases e <;> simp

/-- The class in $`\mathbb{F}_2[U_0, U_1] / (U_0 - U_1)` of a chain $`c` of $`A^-(H, s)`: the class
of $`u c_0 - v c_2`, where $`(u, v)` is $`(U_0, 1)` when $`s_0 \ge 1` and $`s_1 \le 0`, $`(1, U_1)`
when $`s_0 \le 0` and $`s_1 \ge 1`, and $`(1, 1)` otherwise. -/
private noncomputable def hopfLinkHomologyClass (s : Fin 2 → ℤ) :
    ((hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) →ₗ[
      MvPolynomial (Fin 2) (ZMod 2)]
      MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} :=
  (Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}).mkQ ∘ₗ
    ((if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1 : MvPolynomial (Fin 2) (ZMod 2)) •
        FunLike.evalLinearMap (MvPolynomial (Fin 2) (ZMod 2))
        ((hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
        (hopfLinkGenerator _ 0) -
      (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1 : MvPolynomial (Fin 2) (ZMod 2)) • FunLike.evalLinearMap
        (MvPolynomial (Fin 2) (ZMod 2))
        ((hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
        (hopfLinkGenerator _ 2))

private theorem hopfLinkHomologyClass_apply (s : Fin 2 → ℤ)
    (c : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    hopfLinkHomologyClass s c = Submodule.Quotient.mk
      ((if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1) * c (hopfLinkGenerator _ 0) -
        (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1) * c (hopfLinkGenerator _ 2)) := by
  simp only [hopfLinkHomologyClass, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, FunLike.evalLinearMap_apply, smul_eq_mul, Submodule.mkQ_apply]

/-- The class of a boundary is zero. -/
private theorem hopfLinkHomologyClass_linkSurgeryDifferential (s : Fin 2 → ℤ)
    (e : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    hopfLinkHomologyClass s ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s e) = 0 := by
  rw [hopfLinkHomologyClass_apply, Submodule.Quotient.mk_eq_zero,
    linkSurgeryDifferential_hopfLink_apply, linkSurgeryDifferential_hopfLink_apply,
    Ideal.mem_span_singleton']
  simp only [Matrix.cons_val, show ∀ t : ℤ, t ≤ 0 ↔ ¬ 1 ≤ t by omega]
  by_cases h0 : 1 ≤ s 0 <;> by_cases h1 : 1 ≤ s 1 <;>
    simp only [h0, h1, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false]
  · exact ⟨-e (hopfLinkGenerator _ 1), by ring⟩
  · exact ⟨e (hopfLinkGenerator _ 3), by ring⟩
  · exact ⟨e (hopfLinkGenerator _ 3), by ring⟩
  · exact ⟨e (hopfLinkGenerator _ 3), by ring⟩

/-- A cycle of class zero is a boundary. -/
private theorem exists_linkSurgeryDifferential_hopfLink_eq (s : Fin 2 → ℤ)
    {z : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2)}
    (hd : (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s z = 0)
    (hz : hopfLinkHomologyClass s z = 0) :
    ∃ e, (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s e = z := by
  obtain ⟨hz1, hz3⟩ := (mem_ker_linkSurgeryDifferential_hopfLink_iff s).mp hd
  rw [hopfLinkHomologyClass_apply, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton'] at hz
  obtain ⟨k, hk⟩ := hz
  -- A preimage `e₁ x₁ + e₃ x₃`, from the coefficients `e₁` and `e₃`.
  suffices h : ∃ e₁ e₃ : MvPolynomial (Fin 2) (ZMod 2),
      e₁ * (if 1 ≤ s 1 then X 1 else 1) + e₃ * (if s 0 ≤ 0 then X 0 else 1) =
          z (hopfLinkGenerator _ 0) ∧
        e₁ * (if 1 ≤ s 0 then X 0 else 1) + e₃ * (if s 1 ≤ 0 then X 1 else 1) =
          z (hopfLinkGenerator _ 2) by
    obtain ⟨e₁, e₃, h0, h2⟩ := h
    refine ⟨Finsupp.single (hopfLinkGenerator _ 1) e₁ + Finsupp.single (hopfLinkGenerator _ 3) e₃,
      Finsupp.ext fun y => ?_⟩
    obtain ⟨c, rfl⟩ := (hopfLinkGeneratorEquiv _).surjective y
    rw [hopfLinkGeneratorEquiv_apply, linkSurgeryDifferential_hopfLink_apply]
    fin_cases c <;> simp [hz1, hz3, ← h0, ← h2]
  simp only [show ∀ t : ℤ, t ≤ 0 ↔ ¬ 1 ≤ t by omega] at hk ⊢
  by_cases h0 : 1 ≤ s 0 <;> by_cases h1 : 1 ≤ s 1 <;>
    simp only [h0, h1, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true,
      and_false] at hk ⊢
  · exact ⟨-k, z (hopfLinkGenerator _ 0) + k * X 1, by ring, by linear_combination -hk⟩
  · exact ⟨z (hopfLinkGenerator _ 0) - k, k, by ring, by linear_combination -hk⟩
  · exact ⟨z (hopfLinkGenerator _ 2) - k, k, by linear_combination hk, by ring⟩
  · exact ⟨z (hopfLinkGenerator _ 0) - k * X 0, k, by ring, by linear_combination -hk⟩

/-- Every class of $`\mathbb{F}_2[U_0, U_1] / (U_0 - U_1)` is the class of a cycle supported on
$`x_0` or on $`x_2`. -/
private theorem exists_linkSurgeryDifferential_hopfLink_eq_zero_hopfLinkHomologyClass_eq
    (s : Fin 2 → ℤ) (r : MvPolynomial (Fin 2) (ZMod 2) ⧸
      Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))}) :
    ∃ z, (hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s z = 0 ∧ hopfLinkHomologyClass s z = r := by
  induction r using Submodule.Quotient.induction_on with
  | H r =>
  by_cases h : 1 ≤ s 0 ∧ s 1 ≤ 0
  · refine ⟨_, linkSurgeryDifferential_hopfLink_single_of_even s (a := 2) (by decide) (-r), ?_⟩
    rw [hopfLinkHomologyClass_apply]
    simp [h, show ¬ s 0 ≤ 0 by omega]
  · refine ⟨_, linkSurgeryDifferential_hopfLink_single_of_even s (a := 0) (by decide) r, ?_⟩
    rw [hopfLinkHomologyClass_apply]
    simp [h]

/-- *The homology of the generalized Floer complexes of the Hopf link.* For every {lean}`s`, the
homology of $`A^-(H, s)` is $`\mathbb{F}_2[U_0, U_1] / (U_0 - U_1)`, a single tower on which the two
variables act alike. The cycles are the chains supported on $`x_0` and $`x_2`, and the class of
$`c_0 x_0 + c_2 x_2` is the class of $`u c_0 - v c_2`, where $`(u, v)` is $`(U_0, 1)` when
$`s_0 \ge 1` and $`s_1 \le 0`, $`(1, U_1)` when $`s_0 \le 0` and $`s_1 \ge 1`, and $`(1, 1)`
otherwise. -/
noncomputable def hopfLinkLinkSurgeryHomologyEquiv (s : Fin 2 → ℤ) :
    ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}] hopfLinkAlexanderGrading
        s).homology (linkSurgeryDifferential_hopfLink_comp_self_eq_zero s)
      ≃ₗ[MvPolynomial (Fin 2) (ZMod 2)]
      MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {(X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 2))} :=
  LinearMap.homologyEquivOfExact _ _ (hopfLinkHomologyClass s)
    (hopfLinkHomologyClass_linkSurgeryDifferential s)
    (fun _ hd hz => exists_linkSurgeryDifferential_hopfLink_eq s hd hz)
    (exists_linkSurgeryDifferential_hopfLink_eq_zero_hopfLinkHomologyClass_eq s)

/-- {lean}`hopfLinkLinkSurgeryHomologyEquiv s` sends the class of a cycle $`c_0 x_0 + c_2 x_2` of
$`A^-(H, s)` to the class of $`u c_0 - v c_2`, where $`(u, v)` is $`(U_0, 1)` when $`s_0 \ge 1` and
$`s_1 \le 0`, $`(1, U_1)` when $`s_0 \le 0` and $`s_1 \ge 1`, and $`(1, 1)` otherwise. -/
@[simp]
theorem hopfLinkLinkSurgeryHomologyEquiv_mk (s : Fin 2 → ℤ)
    (z : LinearMap.ker ((hopfLink ![0, 1, 2, 3]).linkSurgeryDifferential 1 ![{0}, {1}]
      hopfLinkAlexanderGrading s)) :
    hopfLinkLinkSurgeryHomologyEquiv s (Submodule.Quotient.mk z) = Submodule.Quotient.mk
      ((if 1 ≤ s 0 ∧ s 1 ≤ 0 then X 0 else 1) *
          (z : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
            (hopfLinkGenerator _ 0) -
        (if s 0 ≤ 0 ∧ 1 ≤ s 1 then X 1 else 1) *
          (z : (hopfLink ![0, 1, 2, 3]).Generator →₀ MvPolynomial (Fin 2) (ZMod 2))
            (hopfLinkGenerator _ 2)) := by
  rw [hopfLinkLinkSurgeryHomologyEquiv, LinearMap.homologyEquivOfExact_mk,
    hopfLinkHomologyClass_apply]

end LinkSurgery

end HeegaardRegionSystem

end TauCeti
