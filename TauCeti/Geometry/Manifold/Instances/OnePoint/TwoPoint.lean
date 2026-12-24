/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Stabilizer
public import TauCeti.GroupTheory.GroupAction.FixingSubgroup
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Deriv
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The two-point orbit map of the Möbius action and the first-jet chart

Over a proper nontrivially normed field $`\mathbb{k}`, the group
$`\operatorname{PSL}(2, \mathbb{k})` acts transitively on ordered pairs of distinct points of the
projective line {forward_lean}`OnePoint 𝕜`. This file studies the orbit map
$`g \mapsto (g \cdot x, g \cdot y)` of a pair of distinct points, whose fibres are the cosets of the
two-point stabilizer, and, over an algebraically closed such field such as $`\mathbb{C}`, its chart
near $`(0, \infty)` given by first jets.

* *The two-point orbit map.* For distinct $`x` and $`y`, the orbit map
  $`g \mapsto (g \cdot x, g \cdot y)` of $`\operatorname{PSL}(2, \mathbb{k})` on
  {forward_lean}`OnePoint 𝕜 × OnePoint 𝕜` has image the pairs of distinct points
  ({name}`OnePoint.range_psl_smul_prod`, over any field, from
  {module}`TauCeti.Topology.Compactification.OnePoint.ProjectiveLine`). It is trivial, with fibre
  the stabilizer of $`(x, y)`, over the open set of the pairs $`(p, q)` of distinct points both
  different from a third point $`r` ({forward}`OnePoint.pslPairOrbitMapTrivialization`). This is the
  chart {name}`TauCeti.orbitMapTrivialization` of the section
  $`(p, q) \mapsto k^{-1} \tau_a \lambda_{(b - a)^{-1}} h^{-1}`, where $`h` carries $`0` and
  $`\infty` to $`x` and $`y`, $`k` carries $`r` to $`\infty`, $`a` and $`b` are the finite points
  $`k \cdot p` and $`k \cdot q`, $`\tau_a` is the translation by $`a` and $`\lambda_c` is the lower
  transvection $`z \mapsto z / (c z + 1)`. No square root is chosen. Every pair of distinct points
  avoids some third point, so these trivializations cover the pairs of distinct points
  ({forward}`OnePoint.exists_mem_pslPairOrbitMapTrivialization_baseSet`). Over an algebraically
  closed field, the stabilizer of $`(0, \infty)` is the group $`\mathbb{k}^x` of dilations, as a
  topological group ({forward}`OnePoint.pslStabilizerZeroInftyContinuousMulEquiv`).
* *The first-jet chart.* A Möbius transformation $`g` sending $`0` to a finite point $`p` is
  determined by $`p`, its derivative $`v` at $`0` and the image $`q = g \cdot \infty \ne p`
  ({name}`OnePoint.existsUnique_pgl_smul_zero_infty_mfderiv_eq`). On the open set of such $`g`, the
  map $`g \mapsto (g \cdot 0, g'(0), g \cdot \infty)` is a homeomorphism onto the triples
  $`(p, v, q)` of $`\mathbb{k} \times \mathbb{k}^\times \times \operatorname{OnePoint}(\mathbb{k})`
  with $`q \ne p` ({forward}`OnePoint.pslFirstJetHomeomorph`). It commutes with the projections to
  $`(g \cdot 0, g \cdot \infty)` and to $`(p, q)`, so it trivializes the orbit map of $`(0, \infty)`
  over the pairs $`(p, q)` with $`p` finite, with the derivative at $`0` as fibre coordinate in
  $`\mathbb{k}^x`. The derivative is read in the affine charts at $`0` and at $`p`.

The first-jet chart is obtained from the second-jet chart {name}`OnePoint.pslSecondJetHomeomorph`,
whose coordinates are $`(p, v, w)` with $`w = g''(0)`, by the *transition law* between the second
derivative and the image of $`\infty`, from
{module}`TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Basic`: if $`g \cdot \infty` is a
finite point $`q` then $`w = 2 v^2 / (p - q)`
({name}`OnePoint.snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_coe`), and if
$`g \cdot \infty = \infty` then $`w = 0`
({name}`OnePoint.snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_infty`). For the class of
{forward_lean}`!![a, b; c, d]` in $`\operatorname{SL}(2, \mathbb{k})` with $`d \ne 0` and
$`c \ne 0`, the first says $`-2 c / d^3 = 2 d^{-4} / (b / d - a / c)`, which is $`a d - b c = 1`.
Since $`q \mapsto 1 / (q - p)` is continuous and injective on the complement of $`p`, with value
$`0` at $`\infty`, the coordinate $`w` and the point $`q` determine each other continuously.

For the Riemann sphere, these are the normalizations of genus-zero domains with two marked points,
or with one marked point and a tangent direction at it: the reparametrizations fixing the two
points form the group $`\mathbb{C}^x`, which acts on the first jet at $`0` by scaling the derivative
({name}`OnePoint.mfderiv_mul_pglFixingZeroInftyEquiv_symm_zero`).

## Main definitions

* {forward}`OnePoint.pslPairOrbitSection`: a continuous section of the two-point orbit map over the
  pairs of distinct points avoiding a given point.
* {forward}`OnePoint.pslPairOrbitMapTrivialization`: the corresponding trivialization of the
  two-point orbit map, with fibre the stabilizer of the pair.
* {forward}`OnePoint.pslStabilizerZeroInftyContinuousMulEquiv`: the stabilizer of $`(0, \infty)` is
  $`\mathbb{k}^x`.
* {forward}`OnePoint.pslFirstJetHomeomorph`: the first-jet chart, a homeomorphism from the elements
  of $`\operatorname{PSL}(2, \mathbb{k})` sending $`0` to a finite point onto the triples
  $`(p, v, q)` with $`q \ne p`.

## Main results

* {forward}`OnePoint.exists_mem_pslPairOrbitMapTrivialization_baseSet`: the trivializations cover
  the pairs of distinct points.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the Möbius transformations of the Riemann sphere).
* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer,
  1983, §§3.2 and 4.3 (stabilizers of points of the Riemann sphere).
-/

public section

open Function Topology MulAction Matrix
open scoped Manifold MatrixGroups

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [DecidableEq 𝕜]

/-! ### The two-point orbit map -/

section PairOrbitMap

variable {x y : OnePoint 𝕜}

omit [DecidableEq 𝕜] in
/-- The pairs of distinct points of the projective line both different from {lean}`r` form an open
set, the base of {forward}`OnePoint.pslPairOrbitMapTrivialization`. -/
private theorem isOpen_setOf_ne_and_ne_and_ne (r : OnePoint 𝕜) :
    IsOpen {p : OnePoint 𝕜 × OnePoint 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r} :=
  (isOpen_ne_fun continuous_fst continuous_snd).and
    ((isOpen_ne_fun continuous_fst continuous_const).and
      (isOpen_ne_fun continuous_snd continuous_const))

/-- The element $`\tau_a \lambda_{(b - a)^{-1}}` of $`\operatorname{PSL}(2, \mathbb{k})`, where
$`\tau_a` is the translation by {lean}`a` and $`\lambda_c` is the lower transvection
$`z \mapsto z / (c z + 1)`. It carries $`0` and $`\infty` to the finite points {lean}`a` and
{lean}`b` when these are distinct, and depends continuously on $`(a, b)`; no square root is chosen.
-/
private def pairElement (a b : 𝕜) : PSL(2, 𝕜) :=
  ProjectiveSpecialLinearGroup.upperRightHom a *
    ProjectiveSpecialLinearGroup.lowerLeftHom (b - a)⁻¹

omit [ProperSpace 𝕜] in
private theorem pairElement_smul_zero (a b : 𝕜) :
    pairElement a b • ((0 : 𝕜) : OnePoint 𝕜) = (a : OnePoint 𝕜) := by
  simp [pairElement, mul_smul]

omit [ProperSpace 𝕜] in
private theorem pairElement_smul_infty {a b : 𝕜} (hab : a ≠ b) :
    pairElement a b • (∞ : OnePoint 𝕜) = (b : OnePoint 𝕜) := by
  simp [pairElement, mul_smul, sub_ne_zero.2 hab.symm]

/-- An element of $`\operatorname{PSL}(2, \mathbb{k})` sending {lean}`r` to $`\infty`, chosen once.
-/
private noncomputable def inftyNormalizer (r : OnePoint 𝕜) : PSL(2, 𝕜) :=
  (exists_smul_eq PSL(2, 𝕜) r ∞).choose

omit [ProperSpace 𝕜] in
/-- A point $`q \ne r` is finite after {lean}`OnePoint.inftyNormalizer r`. -/
private theorem coe_affineChart_inftyNormalizer_smul {r q : OnePoint 𝕜} (hq : q ≠ r) :
    ((affineChart (inftyNormalizer r • q) : 𝕜) : OnePoint 𝕜) = inftyNormalizer r • q := by
  refine coe_affineChart_of_ne_infty fun h ↦ hq ?_
  rw [← (exists_smul_eq PSL(2, 𝕜) r ∞).choose_spec] at h
  exact smul_left_cancel _ h

omit [ProperSpace 𝕜] in
private theorem affineChart_inftyNormalizer_smul_ne {r : OnePoint 𝕜}
    {p : OnePoint 𝕜 × OnePoint 𝕜} (hp : p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r) :
    affineChart (inftyNormalizer r • p.1) ≠ affineChart (inftyNormalizer r • p.2) := fun h ↦
  hp.1 <| smul_left_cancel _ <| by
    rw [← coe_affineChart_inftyNormalizer_smul hp.2.1,
      ← coe_affineChart_inftyNormalizer_smul hp.2.2, h]

/-- *A section of the two-point orbit map over the pairs avoiding a point.* For distinct points
{lean}`x` and {lean}`y` of the projective line and any point {lean}`r`, this sends a pair {lean}`p`
to $`k^{-1} T h^{-1}`, where $`h` carries $`0` and $`\infty` to {lean}`x` and {lean}`y`, $`k`
carries {lean}`r` to $`\infty`, both chosen once, and $`T` carries $`0` and $`\infty` to the finite
points $`k \cdot p_1` and $`k \cdot p_2` by a translation after a lower transvection. It carries
$`(x, y)` to {lean}`p` whenever {lean}`p.1`, {lean}`p.2` and {lean}`r` are distinct
({forward}`OnePoint.pslPairOrbitSection_smul`), and is continuous there
({forward}`OnePoint.continuousOn_pslPairOrbitSection`). -/
noncomputable def pslPairOrbitSection (hxy : x ≠ y) (r : OnePoint 𝕜) (p : OnePoint 𝕜 × OnePoint 𝕜) :
    PSL(2, 𝕜) :=
  (inftyNormalizer r)⁻¹ *
    pairElement (affineChart (inftyNormalizer r • p.1)) (affineChart (inftyNormalizer r • p.2)) *
      (exists_psl_smul_zero_infty_eq hxy).choose⁻¹

omit [ProperSpace 𝕜] in
/-- {name}`OnePoint.pslPairOrbitSection` is a section of the two-point orbit map
$`g \mapsto (g \cdot x, g \cdot y)` over the pairs of distinct points avoiding {lean}`r`. -/
theorem pslPairOrbitSection_smul (hxy : x ≠ y) {r : OnePoint 𝕜} {p : OnePoint 𝕜 × OnePoint 𝕜}
    (hp : p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r) : pslPairOrbitSection hxy r p • (x, y) = p := by
  obtain ⟨hx, hy⟩ := (exists_psl_smul_zero_infty_eq hxy).choose_spec
  simp [pslPairOrbitSection, Prod.smul_mk, mul_smul, inv_smul_eq_iff.2 hx.symm,
    inv_smul_eq_iff.2 hy.symm, pairElement_smul_zero,
    pairElement_smul_infty (affineChart_inftyNormalizer_smul_ne hp),
    coe_affineChart_inftyNormalizer_smul hp.2.1, coe_affineChart_inftyNormalizer_smul hp.2.2]

/-- {name}`OnePoint.pslPairOrbitSection` is continuous on the pairs of distinct points avoiding
{lean}`r`. -/
theorem continuousOn_pslPairOrbitSection (hxy : x ≠ y) (r : OnePoint 𝕜) :
    ContinuousOn (pslPairOrbitSection hxy r)
      {p : OnePoint 𝕜 × OnePoint 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r} := by
  have hfin {f : OnePoint 𝕜 × OnePoint 𝕜 → OnePoint 𝕜} (hf : Continuous f)
      (hfr : ∀ p ∈ {p : OnePoint 𝕜 × OnePoint 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r}, f p ≠ r) :
      ContinuousOn (fun p ↦ affineChart (inftyNormalizer r • f p))
        {p : OnePoint 𝕜 × OnePoint 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r} :=
    affineChart.continuousOn.comp ((continuous_const_smul _).comp hf).continuousOn fun p hp ↦ by
      rw [affineChart_source, Set.mem_compl_singleton_iff,
        ← coe_affineChart_inftyNormalizer_smul (hfr p hp)]
      exact coe_ne_infty _
  have h₁ := hfin continuous_fst fun p hp ↦ hp.2.1
  have h₂ := hfin continuous_snd fun p hp ↦ hp.2.2
  refine (continuousOn_const.mul ?_).mul continuousOn_const
  exact (ProjectiveSpecialLinearGroup.continuous_upperRightHom.comp_continuousOn h₁).mul
    (ProjectiveSpecialLinearGroup.continuous_lowerLeftHom.comp_continuousOn
      ((h₂.sub h₁).inv₀ fun p hp ↦ sub_ne_zero.2 (affineChart_inftyNormalizer_smul_ne hp).symm))

/-- *The two-point orbit map of the Möbius action is trivial over the pairs avoiding a point.* For
distinct points {lean}`x` and {lean}`y` of the projective line and any point {lean}`r`, the orbit
map $`g \mapsto (g \cdot x, g \cdot y)` of $`\operatorname{PSL}(2, \mathbb{k})` is trivial over the
open set of the pairs of distinct points both different from {lean}`r`, with fibre the stabilizer of
$`(x, y)`. This is the chart {name}`TauCeti.orbitMapTrivialization` of the continuous section
$`s =` {lean}`OnePoint.pslPairOrbitSection hxy r`: it sends $`g` to
$`(g \cdot (x, y), s(g \cdot (x, y))^{-1} \cdot g)`
({forward}`OnePoint.pslPairOrbitMapTrivialization_fiberCoordinate`), its inverse sends $`(p, k)` to
$`s(p) \cdot k` ({forward}`OnePoint.pslPairOrbitMapTrivialization_symm_apply`), and it is
equivariant for the right action of the stabilizer
({forward}`OnePoint.pslPairOrbitMapTrivialization_apply_mul`). These trivializations cover the pairs
of distinct points ({forward}`OnePoint.exists_mem_pslPairOrbitMapTrivialization_baseSet`). -/
noncomputable def pslPairOrbitMapTrivialization (hxy : x ≠ y) (r : OnePoint 𝕜) :
    Bundle.Trivialization (stabilizer PSL(2, 𝕜) (x, y)) fun g : PSL(2, 𝕜) ↦ g • (x, y) :=
  TauCeti.orbitMapTrivialization (x, y) (continuous_id.smul continuous_const)
    {p | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r} (isOpen_setOf_ne_and_ne_and_ne r)
    (pslPairOrbitSection hxy r) (continuousOn_pslPairOrbitSection hxy r)
    fun _ hp ↦ pslPairOrbitSection_smul hxy hp

/-- The base of {name}`OnePoint.pslPairOrbitMapTrivialization` is the set of pairs of distinct
points both different from {lean}`r`. -/
@[simp]
theorem pslPairOrbitMapTrivialization_baseSet (hxy : x ≠ y) (r : OnePoint 𝕜) :
    (pslPairOrbitMapTrivialization hxy r).baseSet =
      {p : OnePoint 𝕜 × OnePoint 𝕜 | p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r} :=
  TauCeti.orbitMapTrivialization_baseSet

/-- On the chart source, the fibre coordinate of {name}`OnePoint.pslPairOrbitMapTrivialization` is
$`s(g \cdot (x, y))^{-1} \cdot g`, for the section $`s =`
{lean}`OnePoint.pslPairOrbitSection hxy r`. -/
@[simp]
theorem pslPairOrbitMapTrivialization_fiberCoordinate (hxy : x ≠ y) {r : OnePoint 𝕜}
    {g : PSL(2, 𝕜)} (hg : g • x ≠ g • y ∧ g • x ≠ r ∧ g • y ≠ r) :
    ((pslPairOrbitMapTrivialization hxy r g).2 : PSL(2, 𝕜)) =
      (pslPairOrbitSection hxy r (g • (x, y)))⁻¹ * g :=
  TauCeti.orbitMapTrivialization_fiberCoordinate hg

/-- The inverse of {name}`OnePoint.pslPairOrbitMapTrivialization` multiplies the section
{lean}`OnePoint.pslPairOrbitSection hxy r` by the fibre coordinate. -/
@[simp]
theorem pslPairOrbitMapTrivialization_symm_apply (hxy : x ≠ y) (r : OnePoint 𝕜)
    (p : (OnePoint 𝕜 × OnePoint 𝕜) × stabilizer PSL(2, 𝕜) (x, y)) :
    (pslPairOrbitMapTrivialization hxy r).toOpenPartialHomeomorph.symm p =
      pslPairOrbitSection hxy r p.1 * p.2 :=
  TauCeti.orbitMapTrivialization_symm_apply p

/-- *Equivariance of {name}`OnePoint.pslPairOrbitMapTrivialization`* for the right action of the
stabilizer of $`(x, y)`: multiplying an element on the right by {lean}`k` multiplies its fibre
coordinate by {lean}`k`. -/
theorem pslPairOrbitMapTrivialization_apply_mul (hxy : x ≠ y) {r : OnePoint 𝕜} {g : PSL(2, 𝕜)}
    (hg : g • x ≠ g • y ∧ g • x ≠ r ∧ g • y ≠ r) (k : stabilizer PSL(2, 𝕜) (x, y)) :
    pslPairOrbitMapTrivialization hxy r (g * k) =
      ((pslPairOrbitMapTrivialization hxy r g).1, (pslPairOrbitMapTrivialization hxy r g).2 * k) :=
  TauCeti.orbitMapTrivialization_apply_mul hg k

/-- *The trivializations cover the pairs of distinct points.* Every pair of distinct points lies in
the base of {name}`OnePoint.pslPairOrbitMapTrivialization` applied to {lean}`hxy` and $`r` for some
third point $`r`. -/
theorem exists_mem_pslPairOrbitMapTrivialization_baseSet (hxy : x ≠ y)
    {p : OnePoint 𝕜 × OnePoint 𝕜} (hp : p.1 ≠ p.2) :
    ∃ r : OnePoint 𝕜, p ∈ (pslPairOrbitMapTrivialization hxy r).baseSet := by
  classical
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset ({p.1, p.2} : Finset (OnePoint 𝕜))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  exact ⟨r, by rw [pslPairOrbitMapTrivialization_baseSet]; exact ⟨hp, Ne.symm hr.1, Ne.symm hr.2⟩⟩

/-! ### The stabilizer of $`(0, \infty)` -/

variable [IsAlgClosed 𝕜]

variable (𝕜) in
/-- *The stabilizer of $`(0, \infty)` in $`\operatorname{PSL}(2, \mathbb{k})` is isomorphic to
$`\mathbb{k}^x` as a topological group*, over an algebraically closed proper normed field such as
$`\mathbb{C}`. It is the fibre of the two-point orbit map of $`(0, \infty)`. An element of the
stabilizer acts as the dilation $`z \mapsto a z` by the unit $`a` it is sent to
({forward}`OnePoint.coe_pslStabilizerZeroInftyContinuousMulEquiv_mul`). -/
noncomputable def pslStabilizerZeroInftyContinuousMulEquiv :
    stabilizer PSL(2, 𝕜) (((0 : 𝕜) : OnePoint 𝕜), (∞ : OnePoint 𝕜)) ≃ₜ* 𝕜ˣ :=
  ContinuousMulEquiv.trans
    { MulEquiv.subgroupCongr (TauCeti.MulAction.stabilizer_prod_eq_fixingSubgroup _ _) with
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
    (pslFixingZeroInftyContinuousMulEquiv 𝕜)

/-- {name}`OnePoint.pslStabilizerZeroInftyContinuousMulEquiv` sends an element of the stabilizer of
$`(0, \infty)` to the image of the same element of $`\operatorname{PSL}(2, \mathbb{k})`, as an
element of the subgroup fixing $`0` and $`\infty`, under
{name}`OnePoint.pslFixingZeroInftyContinuousMulEquiv`. -/
theorem pslStabilizerZeroInftyContinuousMulEquiv_apply
    (g : stabilizer PSL(2, 𝕜) (((0 : 𝕜) : OnePoint 𝕜), (∞ : OnePoint 𝕜))) :
    pslStabilizerZeroInftyContinuousMulEquiv 𝕜 g = pslFixingZeroInftyContinuousMulEquiv 𝕜
      ⟨g, by rw [← TauCeti.MulAction.stabilizer_prod_eq_fixingSubgroup]; exact g.property⟩ :=
  -- The first factor of the composite is `MulEquiv.subgroupCongr`, which keeps the element.
  by rfl

/-- The inverse of {name}`OnePoint.pslStabilizerZeroInftyContinuousMulEquiv` is that of
{name}`OnePoint.pslFixingZeroInftyContinuousMulEquiv`, as elements of
$`\operatorname{PSL}(2, \mathbb{k})`. -/
theorem coe_pslStabilizerZeroInftyContinuousMulEquiv_symm_apply (a : 𝕜ˣ) :
    ((pslStabilizerZeroInftyContinuousMulEquiv 𝕜).symm a : PSL(2, 𝕜)) =
      (pslFixingZeroInftyContinuousMulEquiv 𝕜).symm a :=
  -- The inverse of `MulEquiv.subgroupCongr` keeps the element.
  by rfl

/-- An element of the stabilizer of $`(0, \infty)` acts as the dilation by its image under
{name}`OnePoint.pslStabilizerZeroInftyContinuousMulEquiv`. -/
@[simp]
theorem coe_pslStabilizerZeroInftyContinuousMulEquiv_mul
    (g : stabilizer PSL(2, 𝕜) (((0 : 𝕜) : OnePoint 𝕜), (∞ : OnePoint 𝕜))) (z : 𝕜) :
    (((pslStabilizerZeroInftyContinuousMulEquiv 𝕜 g : 𝕜) * z : 𝕜) : OnePoint 𝕜) =
      (g : PSL(2, 𝕜)) • (z : OnePoint 𝕜) := by
  rw [pslStabilizerZeroInftyContinuousMulEquiv_apply, coe_pslFixingZeroInftyContinuousMulEquiv_mul]

/-- The dilation attached to a unit {lean}`a` by
{name}`OnePoint.pslStabilizerZeroInftyContinuousMulEquiv` acts as $`z \mapsto a z`. -/
@[simp]
theorem pslStabilizerZeroInftyContinuousMulEquiv_symm_smul_coe (a : 𝕜ˣ) (z : 𝕜) :
    ((pslStabilizerZeroInftyContinuousMulEquiv 𝕜).symm a : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      ((a * z : 𝕜) : OnePoint 𝕜) := by
  rw [coe_pslStabilizerZeroInftyContinuousMulEquiv_symm_apply,
    pslFixingZeroInftyContinuousMulEquiv_symm_smul_coe]

end PairOrbitMap

/-! ### The first-jet chart -/

section FirstJetChart

variable [IsAlgClosed 𝕜] [NeZero (2 : 𝕜)]

/-- The reciprocal $`1 / (q - p)` of the difference of a point {lean}`q` of the projective line and
a finite point {lean}`p`, read in the inverted chart after the translation by $`-p`; it is $`0` at
$`q = \infty`. -/
private noncomputable def recipSub (p : 𝕜) (q : OnePoint 𝕜) : 𝕜 :=
  invChart (ProjectiveSpecialLinearGroup.upperRightHom (-p) • q)

omit [IsAlgClosed 𝕜] [NeZero (2 : 𝕜)] in
private theorem recipSub_infty (p : 𝕜) : recipSub p ∞ = 0 := by
  simp [recipSub]

omit [IsAlgClosed 𝕜] [NeZero (2 : 𝕜)] in
private theorem recipSub_coe (p z : 𝕜) : recipSub p z = (z - p)⁻¹ := by
  simp [recipSub, sub_eq_add_neg]

omit [IsAlgClosed 𝕜] [NeZero (2 : 𝕜)] in
/-- The translation by $`-p` sends every point other than {lean}`p` into the source of the inverted
chart. -/
private theorem upperRightHom_neg_smul_mem_invChart_source {p : 𝕜} {q : OnePoint 𝕜}
    (hq : q ≠ p) :
    ProjectiveSpecialLinearGroup.upperRightHom (-p) • q ∈ invChart.source := by
  induction q using OnePoint.rec with
  | infty => simp
  | coe z =>
    have hz : z + -p ≠ 0 := by rw [← sub_eq_add_neg, sub_ne_zero]; exact fun h ↦ hq (by rw [h])
    simpa using hz

omit [IsAlgClosed 𝕜] [NeZero (2 : 𝕜)] in
private theorem continuous_recipSub {X : Type*} [TopologicalSpace X] {p : X → 𝕜}
    {q : X → OnePoint 𝕜} (hp : Continuous p) (hq : Continuous q) (hpq : ∀ x, q x ≠ p x) :
    Continuous fun x ↦ recipSub (p x) (q x) :=
  invChart.continuousOn.comp_continuous
    (((ProjectiveSpecialLinearGroup.continuous_upperRightHom (R := 𝕜)).comp hp.neg).smul hq)
    fun x ↦ upperRightHom_neg_smul_mem_invChart_source (hpq x)

omit [IsAlgClosed 𝕜] [NeZero (2 : 𝕜)] in
/-- $`q \mapsto 1 / (q - p)` is injective on the complement of {lean}`p`. -/
private theorem recipSub_injOn (p : 𝕜) : Set.InjOn (recipSub p) {q | q ≠ p} := fun _ hq _ hq' h ↦
  (smul_left_cancel_iff (ProjectiveSpecialLinearGroup.upperRightHom (-p))).1 <|
    invChart.injOn (upperRightHom_neg_smul_mem_invChart_source hq)
      (upperRightHom_neg_smul_mem_invChart_source hq') h

/-- A Möbius transformation sends $`\infty` and $`0` to distinct points. -/
private theorem smul_infty_ne_fst_pslSecondJetHomeomorph
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    (g : PSL(2, 𝕜)) • (∞ : OnePoint 𝕜) ≠ ((pslSecondJetHomeomorph g).1 : OnePoint 𝕜) := by
  rw [coe_fst_pslSecondJetHomeomorph]
  exact (MulAction.injective _).ne (infty_ne_coe 0)

/-- The transition law between the second-jet and first-jet coordinates, in the form
$`w = -2 v^2 / (q - p)`, with $`1 / (q - p) = 0` when $`q = \infty`. -/
private theorem snd_snd_pslSecondJetHomeomorph_eq_recipSub
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    (pslSecondJetHomeomorph g).2.2 = -2 * ((pslSecondJetHomeomorph g).2.1 : 𝕜) ^ 2 *
      recipSub (pslSecondJetHomeomorph g).1 ((g : PSL(2, 𝕜)) • ∞) := by
  induction hq : (g : PSL(2, 𝕜)) • (∞ : OnePoint 𝕜) using OnePoint.rec with
  | infty =>
    rw [recipSub_infty, mul_zero, snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_infty g hq]
  | coe q =>
    rw [recipSub_coe, snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_coe g hq,
      div_eq_mul_inv, ← neg_sub, inv_neg]
    ring

/-- The first jet $`(g \cdot 0, g'(0), g \cdot \infty)` of a Möbius transformation sending $`0` to a
finite point: the coordinate map of {forward}`OnePoint.pslFirstJetHomeomorph`. -/
private noncomputable def firstJet
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    {x : 𝕜 × 𝕜ˣ × OnePoint 𝕜 // x.2.2 ≠ (x.1 : OnePoint 𝕜)} :=
  ⟨((pslSecondJetHomeomorph g).1, (pslSecondJetHomeomorph g).2.1, (g : PSL(2, 𝕜)) • ∞),
    smul_infty_ne_fst_pslSecondJetHomeomorph g⟩

/-- The Möbius transformation with first jet $`x = (p, v, q)`: the one with second jet
$`(p, v, -2 v^2 / (q - p))`. -/
private noncomputable def firstJetInv
    (x : {x : 𝕜 × 𝕜ˣ × OnePoint 𝕜 // x.2.2 ≠ (x.1 : OnePoint 𝕜)}) :
    ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)} :=
  pslSecondJetHomeomorph.symm
    (x.val.1, x.val.2.1, -2 * (x.val.2.1 : 𝕜) ^ 2 * recipSub x.val.1 x.val.2.2)

private theorem firstJetInv_firstJet
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    firstJetInv (firstJet g) = g := by
  rw [firstJetInv, firstJet, Homeomorph.symm_apply_eq]
  exact Prod.ext rfl (Prod.ext rfl (snd_snd_pslSecondJetHomeomorph_eq_recipSub g).symm)

private theorem firstJet_firstJetInv
    (x : {x : 𝕜 × 𝕜ˣ × OnePoint 𝕜 // x.2.2 ≠ (x.1 : OnePoint 𝕜)}) :
    firstJet (firstJetInv x) = x := by
  obtain ⟨⟨p, v, q⟩, hq⟩ := x
  refine Subtype.ext ?_
  simp only [firstJet, firstJetInv]
  -- The transformation `h` with second jet `(p, v, -2 v ^ 2 / (q - p))` sends `∞` to `q`.
  set h := pslSecondJetHomeomorph.symm (p, v, -2 * (v : 𝕜) ^ 2 * recipSub p q)
  have he : pslSecondJetHomeomorph h = (p, v, -2 * (v : 𝕜) ^ 2 * recipSub p q) :=
    pslSecondJetHomeomorph.apply_symm_apply _
  have hkey := snd_snd_pslSecondJetHomeomorph_eq_recipSub h
  have hne := smul_infty_ne_fst_pslSecondJetHomeomorph h
  rw [he] at hkey hne
  have hv : -2 * (v : 𝕜) ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 two_ne_zero) (pow_ne_zero 2 v.ne_zero)
  have hinf : (h : PSL(2, 𝕜)) • (∞ : OnePoint 𝕜) = q :=
    recipSub_injOn p hne hq (mul_left_cancel₀ hv hkey).symm
  rw [he, hinf]

private theorem continuous_firstJet : Continuous (firstJet (𝕜 := 𝕜)) := by
  have h : Continuous (pslSecondJetHomeomorph (𝕜 := 𝕜)) := pslSecondJetHomeomorph.continuous
  unfold firstJet
  fun_prop

private theorem continuous_firstJetInv : Continuous (firstJetInv (𝕜 := 𝕜)) := by
  have h : Continuous (pslSecondJetHomeomorph (𝕜 := 𝕜)).symm :=
    pslSecondJetHomeomorph.symm.continuous
  have hr : Continuous fun x : {x : 𝕜 × 𝕜ˣ × OnePoint 𝕜 // x.2.2 ≠ (x.1 : OnePoint 𝕜)} ↦
      recipSub x.val.1 x.val.2.2 :=
    continuous_recipSub (by fun_prop) (by fun_prop) fun x ↦ x.property
  unfold firstJetInv
  fun_prop

/-- *The first-jet chart of $`\operatorname{PSL}(2, \mathbb{k})`.* Over an algebraically closed
proper normed field of characteristic other than two, such as $`\mathbb{C}`, the map
$`g \mapsto (g \cdot 0, g'(0), g \cdot \infty)` is a homeomorphism from the open set of the Möbius
transformations sending $`0` to a finite point ({name}`OnePoint.isOpen_setOf_psl_smul_ne_infty`)
onto the triples $`(p, v, q)` of {lean}`𝕜 × 𝕜ˣ × OnePoint 𝕜` with $`q \ne p`. The derivative is read
in the affine charts at $`0` and at $`g \cdot 0`. This is the topological form of the first-jet
coordinates {name}`OnePoint.existsUnique_pgl_smul_zero_infty_mfderiv_eq`. It commutes with the
projections to $`(g \cdot 0, g \cdot \infty)` and to $`(p, q)`, so it trivializes the two-point
orbit map $`g \mapsto (g \cdot 0, g \cdot \infty)` over the pairs $`(p, q)` with $`p` finite, with
the derivative at $`0` as fibre coordinate.

It is obtained from the second-jet chart {name}`OnePoint.pslSecondJetHomeomorph` by exchanging the
second derivative $`w` at $`0` and the point $`q = g \cdot \infty`, which determine each other
through $`w = -2 v^2 / (q - p)`
({name}`OnePoint.snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_coe` and
{name}`OnePoint.snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_infty`). -/
noncomputable def pslFirstJetHomeomorph :
    ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)} ≃ₜ
      {x : 𝕜 × 𝕜ˣ × OnePoint 𝕜 // x.2.2 ≠ (x.1 : OnePoint 𝕜)} where
  toFun := firstJet
  invFun := firstJetInv
  left_inv := firstJetInv_firstJet
  right_inv := firstJet_firstJetInv
  continuous_toFun := continuous_firstJet
  continuous_invFun := continuous_firstJetInv

/-- The first coordinate of {lean}`OnePoint.pslFirstJetHomeomorph g` is the image of $`0` under
{lean}`g`. -/
@[simp]
theorem coe_fst_pslFirstJetHomeomorph
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    ((pslFirstJetHomeomorph g : 𝕜 × 𝕜ˣ × OnePoint 𝕜).1 : OnePoint 𝕜) =
      (g : PSL(2, 𝕜)) • ((0 : 𝕜) : OnePoint 𝕜) :=
  coe_fst_pslSecondJetHomeomorph g

/-- The second coordinate of {lean}`OnePoint.pslFirstJetHomeomorph g` is the derivative of {lean}`g`
at $`0`, read in the affine charts at $`0` and at $`g \cdot 0`. -/
theorem coe_fst_snd_pslFirstJetHomeomorph
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    ((pslFirstJetHomeomorph g : 𝕜 × 𝕜ˣ × OnePoint 𝕜).2.1 : 𝕜) =
      deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
        fun y ↦ (g : PSL(2, 𝕜)) • y) 0 :=
  coe_fst_snd_pslSecondJetHomeomorph g

/-- The third coordinate of {lean}`OnePoint.pslFirstJetHomeomorph g` is the image of $`\infty` under
{lean}`g`. -/
@[simp]
theorem snd_snd_pslFirstJetHomeomorph
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    (pslFirstJetHomeomorph g : 𝕜 × 𝕜ˣ × OnePoint 𝕜).2.2 = (g : PSL(2, 𝕜)) • (∞ : OnePoint 𝕜) :=
  (rfl)

/-- The second coordinate of {lean}`OnePoint.pslFirstJetHomeomorph g` is the derivative of {lean}`g`
at $`0` on the tangent vector $`1`, as in the first-jet coordinates
{name}`OnePoint.existsUnique_pgl_smul_zero_infty_mfderiv_eq`. -/
theorem mfderiv_smul_zero_one_eq_pslFirstJetHomeomorph
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    (mfderiv 𝓘(𝕜) 𝓘(𝕜) (fun y : OnePoint 𝕜 ↦ (g : PSL(2, 𝕜)) • y) ((0 : 𝕜) : OnePoint 𝕜)
      (1 : 𝕜) : 𝕜) = ((pslFirstJetHomeomorph g : 𝕜 × 𝕜ˣ × OnePoint 𝕜).2.1 : 𝕜) := by
  have hg : MDifferentiableAt 𝓘(𝕜) 𝓘(𝕜) (fun y : OnePoint 𝕜 ↦ (g : PSL(2, 𝕜)) • y)
      ((0 : 𝕜) : OnePoint 𝕜) :=
    (contMDiff_const_smul (I := 𝓘(𝕜)) (n := ⊤) (g : PSL(2, 𝕜))).mdifferentiable (by simp) _
  have h0 : extChartAt 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜) ((0 : 𝕜) : OnePoint 𝕜) = 0 := by simp
  rw [coe_fst_snd_pslFirstJetHomeomorph,
    MDifferentiableAt.mfderiv_apply_one_eq_deriv_writtenInExtChartAt hg, h0]

/-- The Möbius transformation with first jet $`x = (p, v, q)` sends $`0` to $`p`. -/
@[simp]
theorem pslFirstJetHomeomorph_symm_smul_zero
    (x : {x : 𝕜 × 𝕜ˣ × OnePoint 𝕜 // x.2.2 ≠ (x.1 : OnePoint 𝕜)}) :
    (pslFirstJetHomeomorph.symm x : PSL(2, 𝕜)) • ((0 : 𝕜) : OnePoint 𝕜) = x.val.1 := by
  rw [← coe_fst_pslFirstJetHomeomorph, Homeomorph.apply_symm_apply]

/-- The Möbius transformation with first jet $`x = (p, v, q)` sends $`\infty` to $`q`. -/
@[simp]
theorem pslFirstJetHomeomorph_symm_smul_infty
    (x : {x : 𝕜 × 𝕜ˣ × OnePoint 𝕜 // x.2.2 ≠ (x.1 : OnePoint 𝕜)}) :
    (pslFirstJetHomeomorph.symm x : PSL(2, 𝕜)) • (∞ : OnePoint 𝕜) = x.val.2.2 := by
  rw [← snd_snd_pslFirstJetHomeomorph, Homeomorph.apply_symm_apply]

/-- The Möbius transformation with first jet $`x = (p, v, q)` has derivative $`v` at $`0`. -/
theorem deriv_writtenInExtChartAt_pslFirstJetHomeomorph_symm
    (x : {x : 𝕜 × 𝕜ˣ × OnePoint 𝕜 // x.2.2 ≠ (x.1 : OnePoint 𝕜)}) :
    deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ (pslFirstJetHomeomorph.symm x : PSL(2, 𝕜)) • y) 0 = x.val.2.1 := by
  rw [← coe_fst_snd_pslFirstJetHomeomorph, Homeomorph.apply_symm_apply]

/-- *Characterization of the first-jet chart.* The first-jet coordinates of {lean}`g` are {lean}`x`
exactly when {lean}`g` sends $`0` to $`p`, $`\infty` to $`q`, and has derivative $`v` at $`0`. -/
theorem pslFirstJetHomeomorph_eq_iff
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)})
    (x : {x : 𝕜 × 𝕜ˣ × OnePoint 𝕜 // x.2.2 ≠ (x.1 : OnePoint 𝕜)}) :
    pslFirstJetHomeomorph g = x ↔
      (g : PSL(2, 𝕜)) • ((0 : 𝕜) : OnePoint 𝕜) = x.val.1 ∧
        (g : PSL(2, 𝕜)) • (∞ : OnePoint 𝕜) = x.val.2.2 ∧
        deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
          fun y ↦ (g : PSL(2, 𝕜)) • y) 0 = x.val.2.1 := by
  obtain ⟨⟨p, v, q⟩, hq⟩ := x
  rw [← coe_fst_pslFirstJetHomeomorph, ← snd_snd_pslFirstJetHomeomorph,
    ← coe_fst_snd_pslFirstJetHomeomorph, Subtype.ext_iff, coe_eq_coe]
  constructor
  · rintro h
    simp [h]
  · rintro ⟨h1, h2, h3⟩
    exact Prod.ext h1 (Prod.ext (Units.ext h3) h2)

end FirstJetChart

end OnePoint
