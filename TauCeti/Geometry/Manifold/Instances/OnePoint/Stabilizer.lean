/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
public import TauCeti.Topology.Compactification.OnePoint.Stabilizer
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Point stabilizers and orbit maps of the Möbius action

Over a proper nontrivially normed field $`\mathbb{k}`, the orbit maps $`g \mapsto g \cdot x` of the
Möbius action of $`\operatorname{PSL}(2, \mathbb{k})` on the projective line
{forward_lean}`OnePoint 𝕜` are locally trivial with the stabilizers as fibres. Over an algebraically
closed such field, such as $`\mathbb{C}`, the subgroup of $`\operatorname{PSL}(2, \mathbb{k})`
fixing $`\infty` is the affine group of the line, the maps $`z \mapsto a \cdot z + b` with
$`a \ne 0` ({name}`OnePoint.pslStabilizerInftyEquiv`), and the subgroup fixing $`0` and $`\infty` is
the group $`\mathbb{k}^x` of dilations $`z \mapsto a \cdot z`
({name}`OnePoint.pslFixingZeroInftyEquiv`). This file shows that these algebraic identifications are
also topological, for the subspace topologies of the stabilizers in
$`\operatorname{PSL}(2, \mathbb{k})`, with its quotient topology from
$`\operatorname{SL}(2, \mathbb{k})`, and the topology of $`\mathbb{k}^x` as a unit group.

* For distinct points $`x` and $`y`, the orbit map $`g \mapsto g \cdot x` is trivial over the
  complement of $`y`, with fibre the stabilizer of $`x`
  ({forward}`OnePoint.pslOrbitMapTrivialization`), equivariantly for the right action of the
  stabilizer ({forward}`OnePoint.pslOrbitMapTrivialization_apply_mul`). It is the chart
  {name}`TauCeti.orbitMapTrivialization` of the section $`p \mapsto h \tau_c h^{-1}`, where $`h`
  carries $`0` and $`\infty` to $`x` and $`y` and $`\tau_c` is the translation by the finite point
  $`c = h^{-1} \cdot p`. Every point of the projective line lies in the complement of some other
  point, so these charts cover the orbit map.
* The stabilizer of $`\infty` is homeomorphic to $`\mathbb{k} \times \mathbb{k}^x` by the
  coefficients $`(b, a)` of $`z \mapsto a \cdot z + b`
  ({forward}`OnePoint.pslStabilizerInftyHomeomorph`). The group law becomes that of the semidirect
  product $`\mathbb{k} \rtimes \mathbb{k}^x`,
  $`(b, a) \cdot (b', a') = (b + a \cdot b', a \cdot a')`
  ({forward}`OnePoint.pslStabilizerInftyHomeomorph_mul`).
* The subgroup fixing $`0` and $`\infty` is isomorphic to $`\mathbb{k}^x` as a topological group
  ({forward}`OnePoint.pslFixingZeroInftyContinuousMulEquiv`).

The coefficients depend continuously on the transformation, because $`a \cdot z + b` is its value at
$`z` and the Möbius action is jointly continuous ({name}`OnePoint.instContinuousSMulPSL`), while the
inclusion of $`\mathbb{k}` in {forward_lean}`OnePoint 𝕜` is an open embedding. Conversely the
transformation depends continuously on its coefficients, because it is the transformation carrying
$`(0, 1, \infty)` to $`(b, a + b, \infty)`, and the transformation carrying $`(0, 1, \infty)` to a
triple of distinct points depends continuously on the triple
({name}`OnePoint.continuous_of_psl_smul_eq`, a consequence of
{name}`OnePoint.pslHomeomorphDistinctTriples`). No square root of the determinant is chosen.

Since $`\operatorname{PSL}(2, \mathbb{k})` also acts transitively on {forward_lean}`OnePoint 𝕜`, the
orbit map $`g \mapsto g \cdot x` is moreover an open quotient map
({name (scope := "TauCeti.Topology.Algebra.GroupAction.Transitive")}`TauCeti.isOpenQuotientMap_smul_of_sigmaCompact`)
identifying the quotient of $`\operatorname{PSL}(2, \mathbb{k})` by the stabilizer of $`x` with
{forward_lean}`OnePoint 𝕜`
({name (scope := "TauCeti.Topology.Algebra.GroupAction.Transitive")}`TauCeti.quotientStabilizerHomeomorphOfSigmaCompact`).
For the Riemann sphere the stabilizers are the reparametrization groups
$`\mathbb{C} \rtimes \mathbb{C}^x` and $`\mathbb{C}^x` of a genus-zero domain with one and two
marked points.

## Main declarations

* {forward}`OnePoint.pslOrbitSection`: a continuous section of the orbit map of $`x` over the
  complement of $`y`.
* {forward}`OnePoint.pslOrbitMapTrivialization`: the trivialization of the orbit map of $`x` over
  the complement of $`y`.
* {forward}`OnePoint.pslStabilizerInftyHomeomorph`: the stabilizer of $`\infty` in
  $`\operatorname{PSL}(2, \mathbb{k})` is homeomorphic to $`\mathbb{k} \times \mathbb{k}^x`.
* {forward}`OnePoint.pslFixingZeroInftyContinuousMulEquiv`: the subgroup of
  $`\operatorname{PSL}(2, \mathbb{k})` fixing $`0` and $`\infty` is isomorphic to $`\mathbb{k}^x` as
  a topological group.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the Möbius transformations of the Riemann sphere).
* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer,
  1983, §§3.2 and 4.3 (stabilizers of points of the Riemann sphere).
-/

public section

open Function Topology MulAction
open scoped MatrixGroups

namespace OnePoint

open Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

variable [DecidableEq 𝕜]

/-! ### The orbit maps -/

section OrbitMap

variable {x y : OnePoint 𝕜}

/-- The element of $`\operatorname{PSL}(2, \mathbb{k})` normalizing {lean}`x` and {lean}`y` to $`0`
and $`\infty`, chosen once. -/
private noncomputable def normalizer (hxy : x ≠ y) : PSL(2, 𝕜) :=
  (exists_psl_smul_zero_infty_eq hxy).choose

private theorem normalizer_smul_zero (hxy : x ≠ y) :
    normalizer hxy • ((0 : 𝕜) : OnePoint 𝕜) = x :=
  (exists_psl_smul_zero_infty_eq hxy).choose_spec.1

private theorem normalizer_smul_infty (hxy : x ≠ y) : normalizer hxy • (∞ : OnePoint 𝕜) = y :=
  (exists_psl_smul_zero_infty_eq hxy).choose_spec.2

private theorem normalizer_inv_smul_ne_infty (hxy : x ≠ y) {p : OnePoint 𝕜} (hp : p ≠ y) :
    (normalizer hxy)⁻¹ • p ≠ ∞ := by
  rwa [Ne, inv_smul_eq_iff, normalizer_smul_infty]

/-- *A section of the orbit map of the Möbius action over the complement of a point.* For distinct
points {lean}`x` and {lean}`y` of the projective line, this sends {lean}`p` to $`h \tau_c h^{-1}`,
where $`h` is an element of $`\operatorname{PSL}(2, \mathbb{k})` carrying $`0` and $`\infty` to
{lean}`x` and {lean}`y`, chosen once, and $`\tau_c` is the translation by the finite point
$`c = h^{-1} \cdot p`. It carries {lean}`x` to {lean}`p` for $`p \ne y`
({forward}`OnePoint.pslOrbitSection_smul`) and is continuous on the complement of {lean}`y`
({forward}`OnePoint.continuousOn_pslOrbitSection`). -/
noncomputable def pslOrbitSection (hxy : x ≠ y) (p : OnePoint 𝕜) : PSL(2, 𝕜) :=
  normalizer hxy *
    ProjectiveSpecialLinearGroup.upperRightHom (affineChart ((normalizer hxy)⁻¹ • p)) *
      (normalizer hxy)⁻¹

/-- {name}`OnePoint.pslOrbitSection` is a section of the orbit map $`g \mapsto g \cdot x` over the
complement of {lean}`y`. -/
theorem pslOrbitSection_smul (hxy : x ≠ y) {p : OnePoint 𝕜} (hp : p ≠ y) :
    pslOrbitSection hxy p • x = p := by
  have hc := affineChart.left_inv (x := (normalizer hxy)⁻¹ • p)
    (by simpa using normalizer_inv_smul_ne_infty hxy hp)
  rw [affineChart_symm_apply] at hc
  simp [pslOrbitSection, mul_smul, inv_smul_eq_iff.2 (normalizer_smul_zero hxy).symm, hc]

variable [ProperSpace 𝕜]

/-- {name}`OnePoint.pslOrbitSection` is continuous on the complement of {lean}`y`. -/
theorem continuousOn_pslOrbitSection (hxy : x ≠ y) :
    ContinuousOn (pslOrbitSection hxy) {y}ᶜ := by
  have hfin : ContinuousOn (fun p ↦ affineChart ((normalizer hxy)⁻¹ • p)) {y}ᶜ :=
    affineChart.continuousOn.comp (continuous_const_smul _).continuousOn
      fun _ hp ↦ by simpa using normalizer_inv_smul_ne_infty hxy hp
  exact (continuousOn_const.mul
    (ProjectiveSpecialLinearGroup.continuous_upperRightHom.comp_continuousOn hfin)).mul
      continuousOn_const

/-- *The orbit map of the Möbius action is trivial over the complement of a point.* For distinct
points {lean}`x` and {lean}`y` of the projective line, the orbit map $`g \mapsto g \cdot x` of
$`\operatorname{PSL}(2, \mathbb{k})` is trivial over the complement of {lean}`y`, with fibre the
stabilizer of {lean}`x`. This is the chart {name}`TauCeti.orbitMapTrivialization` of the continuous
section $`s` = {lean}`OnePoint.pslOrbitSection hxy` of the orbit map over the complement of
{lean}`y`: it sends $`g` to $`(g \cdot x, s(g \cdot x)^{-1} \cdot g)`
({forward}`OnePoint.pslOrbitMapTrivialization_fiberCoordinate`), its inverse sends $`(p, k)` to
$`s(p) \cdot k` ({forward}`OnePoint.pslOrbitMapTrivialization_symm_apply`), and it is equivariant
for the right action of the stabilizer ({forward}`OnePoint.pslOrbitMapTrivialization_apply_mul`).
Every point of the projective line lies in the complement of some other point, so these
trivializations cover the orbit map. -/
noncomputable def pslOrbitMapTrivialization (hxy : x ≠ y) :
    Bundle.Trivialization (stabilizer PSL(2, 𝕜) x) fun g : PSL(2, 𝕜) ↦ g • x :=
  TauCeti.orbitMapTrivialization x (continuous_id.smul continuous_const) ({y}ᶜ : Set (OnePoint 𝕜))
    isOpen_compl_singleton (pslOrbitSection hxy) (continuousOn_pslOrbitSection hxy)
    fun _ hp ↦ pslOrbitSection_smul hxy (Set.mem_compl_singleton_iff.1 hp)

/-- The base of {name}`OnePoint.pslOrbitMapTrivialization` is the complement of {lean}`y`. -/
@[simp]
theorem pslOrbitMapTrivialization_baseSet (hxy : x ≠ y) :
    (pslOrbitMapTrivialization hxy).baseSet = ({y}ᶜ : Set (OnePoint 𝕜)) :=
  TauCeti.orbitMapTrivialization_baseSet

/-- On the chart source, the fibre coordinate of {name}`OnePoint.pslOrbitMapTrivialization` is
$`s(g \cdot x)^{-1} \cdot g`, for the section $`s` = {lean}`OnePoint.pslOrbitSection hxy`. -/
@[simp]
theorem pslOrbitMapTrivialization_fiberCoordinate (hxy : x ≠ y) {g : PSL(2, 𝕜)} (hg : g • x ≠ y) :
    ((pslOrbitMapTrivialization hxy g).2 : PSL(2, 𝕜)) = (pslOrbitSection hxy (g • x))⁻¹ * g :=
  TauCeti.orbitMapTrivialization_fiberCoordinate (Set.mem_compl_singleton_iff.2 hg)

/-- The inverse of {name}`OnePoint.pslOrbitMapTrivialization` multiplies the section
{lean}`OnePoint.pslOrbitSection hxy` by the fibre coordinate. -/
@[simp]
theorem pslOrbitMapTrivialization_symm_apply (hxy : x ≠ y)
    (p : OnePoint 𝕜 × stabilizer PSL(2, 𝕜) x) :
    (pslOrbitMapTrivialization hxy).toOpenPartialHomeomorph.symm p =
      pslOrbitSection hxy p.1 * p.2 :=
  TauCeti.orbitMapTrivialization_symm_apply p

/-- *Equivariance of {name}`OnePoint.pslOrbitMapTrivialization`* for the right action of the
stabilizer of {lean}`x`: multiplying an element on the right by {lean}`k` multiplies its fibre
coordinate by {lean}`k`. -/
theorem pslOrbitMapTrivialization_apply_mul (hxy : x ≠ y) {g : PSL(2, 𝕜)} (hg : g • x ≠ y)
    (k : stabilizer PSL(2, 𝕜) x) :
    pslOrbitMapTrivialization hxy (g * k) =
      ((pslOrbitMapTrivialization hxy g).1, (pslOrbitMapTrivialization hxy g).2 * k) :=
  TauCeti.orbitMapTrivialization_apply_mul (Set.mem_compl_singleton_iff.2 hg) k

end OrbitMap

variable [IsAlgClosed 𝕜]

/-! ### The stabilizer of $`\infty` -/

variable (𝕜) in
/-- The coefficients $`(b, a)` of an element $`z \mapsto a \cdot z + b` of the stabilizer of
$`\infty`, as an equivalence. -/
private noncomputable def stabilizerInftyCoeffs :
    stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜) ≃ 𝕜 × 𝕜ˣ :=
  (pslStabilizerInftyEquiv TauCeti.IsAlgClosed.exists_sq_eq_units).toEquiv.trans
    AffineEquiv.equivProdUnits

private theorem stabilizerInftyCoeffs_symm_smul_coe (p : 𝕜 × 𝕜ˣ) (z : 𝕜) :
    ((stabilizerInftyCoeffs 𝕜).symm p : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      ((p.2 * z + p.1 : 𝕜) : OnePoint 𝕜) := by
  simp [stabilizerInftyCoeffs]

private theorem stabilizerInftyCoeffs_smul_coe (g : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜))
    (z : 𝕜) :
    (g : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      (((stabilizerInftyCoeffs 𝕜 g).2 * z + (stabilizerInftyCoeffs 𝕜 g).1 : 𝕜) :
        OnePoint 𝕜) := by
  rw [← stabilizerInftyCoeffs_symm_smul_coe, Equiv.symm_apply_apply]

variable [ProperSpace 𝕜]

omit [IsAlgClosed 𝕜] in
/-- The action of an element of a subgroup of $`\operatorname{PSL}(2, \mathbb{k})` on a fixed point
is continuous in the element. -/
private theorem continuous_coe_smul {S : Subgroup PSL(2, 𝕜)} (x : OnePoint 𝕜) :
    Continuous fun g : S ↦ (g : PSL(2, 𝕜)) • x :=
  continuous_subtypeVal.smul continuous_const

/-- *Continuity through the triple $`(0, 1, \infty)`.* A family of elements of
$`\operatorname{PSL}(2, \mathbb{k})` fixing $`\infty` and carrying $`0` and $`1` to continuously
moving finite points is continuous. -/
private theorem continuous_of_smul_zero_one {X : Type*} [TopologicalSpace X] {s : X → PSL(2, 𝕜)}
    {b c : X → 𝕜} (hb : Continuous b) (hc : Continuous c)
    (h0 : ∀ t, s t • ((0 : 𝕜) : OnePoint 𝕜) = b t) (h1 : ∀ t, s t • ((1 : 𝕜) : OnePoint 𝕜) = c t)
    (hinf : ∀ t, s t • (∞ : OnePoint 𝕜) = ∞) : Continuous s := by
  refine continuous_of_psl_smul_eq (zeroOneInftyDistinctTriples 𝕜)
    (p := fun t ↦ ![(b t : OnePoint 𝕜), (c t : OnePoint 𝕜), ∞]) (continuous_pi fun i ↦ ?_)
    fun t i ↦ ?_
  · fin_cases i
    · exact continuous_coe.comp hb
    · exact continuous_coe.comp hc
    · exact continuous_const
  · fin_cases i <;> simp [h0, h1, hinf]

/-- The coefficients of an element of the stabilizer of $`\infty` depend continuously on it. -/
private theorem continuous_stabilizerInftyCoeffs : Continuous (stabilizerInftyCoeffs 𝕜) := by
  -- The value `a * z + b` at `z` of the transformation depends continuously on it.
  have hval (z : 𝕜) : Continuous fun g ↦
      ((stabilizerInftyCoeffs 𝕜 g).2 * z + (stabilizerInftyCoeffs 𝕜 g).1 : 𝕜) :=
    isOpenEmbedding_coe.isEmbedding.continuous_iff.2 <| (continuous_coe_smul _).congr
      fun g ↦ stabilizerInftyCoeffs_smul_coe g z
  -- The coefficients are the value at `0` and the difference of the values at `1` and `0`.
  have h1 : Continuous fun g ↦ (stabilizerInftyCoeffs 𝕜 g).1 :=
    (hval 0).congr fun g ↦ by rw [mul_zero, zero_add]
  have h2 : Continuous fun g ↦ (stabilizerInftyCoeffs 𝕜 g).2 :=
    Units.isEmbedding_val₀.continuous_iff.2 <| ((hval 1).sub (hval 0)).congr fun g ↦ by simp
  exact h1.prodMk h2

/-- The element of the stabilizer of $`\infty` with given coefficients depends continuously on them.
-/
private theorem continuous_stabilizerInftyCoeffs_symm :
    Continuous (stabilizerInftyCoeffs 𝕜).symm :=
  -- It is the transformation carrying `(0, 1, ∞)` to `(b, a + b, ∞)`.
  Continuous.subtype_mk (continuous_of_smul_zero_one
    (s := fun p ↦ ((stabilizerInftyCoeffs 𝕜).symm p : PSL(2, 𝕜))) (b := Prod.fst)
    (c := fun p : 𝕜 × 𝕜ˣ ↦ p.2 + p.1) continuous_fst
    ((Units.continuous_val.comp continuous_snd).add continuous_fst)
    (fun p ↦ by simp [stabilizerInftyCoeffs_symm_smul_coe])
    (fun p ↦ by simp [stabilizerInftyCoeffs_symm_smul_coe])
    fun p ↦ mem_stabilizer_iff.1 ((stabilizerInftyCoeffs 𝕜).symm p).property) _

variable (𝕜) in
/-- *The stabilizer of $`\infty` in $`\operatorname{PSL}(2, \mathbb{k})` is homeomorphic to
$`\mathbb{k} \times \mathbb{k}^x`*, over an algebraically closed proper normed field such as
$`\mathbb{C}`. An element fixing $`\infty` acts on the affine part of the projective line as
$`z \mapsto a \cdot z + b` for a unique pair $`(b, a)` with $`a \ne 0`
({forward}`OnePoint.pslStabilizerInftyHomeomorph_smul_coe`), and the homeomorphism sends it to
$`(b, a)`. The group law becomes that of the semidirect product $`\mathbb{k} \rtimes \mathbb{k}^x`
({forward}`OnePoint.pslStabilizerInftyHomeomorph_mul`). -/
noncomputable def pslStabilizerInftyHomeomorph :
    stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜) ≃ₜ 𝕜 × 𝕜ˣ where
  toEquiv := stabilizerInftyCoeffs 𝕜
  continuous_toFun := continuous_stabilizerInftyCoeffs
  continuous_invFun := continuous_stabilizerInftyCoeffs_symm

/-- The underlying equivalence of {name}`OnePoint.pslStabilizerInftyHomeomorph` is the algebraic
isomorphism {name}`OnePoint.pslStabilizerInftyEquiv` of the stabilizer of $`\infty` with the affine
group of the line, followed by the coefficients $`(b, a)` of $`z \mapsto a \cdot z + b`. -/
theorem toEquiv_pslStabilizerInftyHomeomorph (hK : ∀ r : 𝕜ˣ, ∃ k : 𝕜ˣ, k ^ 2 = r) :
    (pslStabilizerInftyHomeomorph 𝕜).toEquiv =
      (pslStabilizerInftyEquiv hK).toEquiv.trans AffineEquiv.equivProdUnits :=
  (rfl)

/-- The element of the stabilizer of $`\infty` with coefficients $`(b, a)` acts on the affine part
of the projective line as $`z \mapsto a \cdot z + b`. -/
@[simp]
theorem pslStabilizerInftyHomeomorph_symm_smul_coe (p : 𝕜 × 𝕜ˣ) (z : 𝕜) :
    ((pslStabilizerInftyHomeomorph 𝕜).symm p : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      ((p.2 * z + p.1 : 𝕜) : OnePoint 𝕜) := by
  rw [← Homeomorph.coe_symm_toEquiv,
    toEquiv_pslStabilizerInftyHomeomorph TauCeti.IsAlgClosed.exists_sq_eq_units]
  simp

/-- An element of the stabilizer of $`\infty` with coefficients $`(b, a)` acts on the affine part of
the projective line as $`z \mapsto a \cdot z + b`. -/
theorem pslStabilizerInftyHomeomorph_smul_coe (g : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜))
    (z : 𝕜) :
    (g : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      (((pslStabilizerInftyHomeomorph 𝕜 g).2 * z + (pslStabilizerInftyHomeomorph 𝕜 g).1 : 𝕜) :
        OnePoint 𝕜) := by
  rw [← pslStabilizerInftyHomeomorph_symm_smul_coe, Homeomorph.symm_apply_apply]

/-- *Characterization of the coefficients.* The coefficients of an element {lean}`g` of the
stabilizer of $`\infty` are $`(b, a)` exactly when {lean}`g` acts on the affine part of the
projective line as $`z \mapsto a \cdot z + b`. -/
theorem pslStabilizerInftyHomeomorph_eq_iff (g : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜))
    (p : 𝕜 × 𝕜ˣ) :
    pslStabilizerInftyHomeomorph 𝕜 g = p ↔
      ∀ z : 𝕜, (g : PSL(2, 𝕜)) • (z : OnePoint 𝕜) = ((p.2 * z + p.1 : 𝕜) : OnePoint 𝕜) := by
  refine ⟨fun h z ↦ by rw [pslStabilizerInftyHomeomorph_smul_coe, h], fun h ↦ ?_⟩
  have h' (z : 𝕜) := (pslStabilizerInftyHomeomorph_smul_coe g z).symm.trans (h z)
  simp only [coe_eq_coe] at h'
  have h0 := h' 0
  simp only [mul_zero, zero_add] at h0
  refine Prod.ext h0 (Units.ext ?_)
  simpa [h0] using h' 1

/-- The coefficient $`b` of an element of the stabilizer of $`\infty` is the image of $`0`. -/
theorem coe_fst_pslStabilizerInftyHomeomorph (g : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜)) :
    ((pslStabilizerInftyHomeomorph 𝕜 g).1 : OnePoint 𝕜) =
      (g : PSL(2, 𝕜)) • ((0 : 𝕜) : OnePoint 𝕜) := by
  simp [pslStabilizerInftyHomeomorph_smul_coe g 0]

/-- *The stabilizer of $`\infty` is the semidirect product $`\mathbb{k} \rtimes \mathbb{k}^x`.* The
coefficients of a composite of $`z \mapsto a \cdot z + b` and $`z \mapsto a' \cdot z + b'` are
$`(b + a \cdot b', a \cdot a')`. -/
theorem pslStabilizerInftyHomeomorph_mul (g h : stabilizer PSL(2, 𝕜) (∞ : OnePoint 𝕜)) :
    pslStabilizerInftyHomeomorph 𝕜 (g * h) =
      ((pslStabilizerInftyHomeomorph 𝕜 g).1 +
          (pslStabilizerInftyHomeomorph 𝕜 g).2 * (pslStabilizerInftyHomeomorph 𝕜 h).1,
        (pslStabilizerInftyHomeomorph 𝕜 g).2 * (pslStabilizerInftyHomeomorph 𝕜 h).2) := by
  rw [pslStabilizerInftyHomeomorph_eq_iff]
  intro z
  rw [Subgroup.coe_mul, mul_smul, pslStabilizerInftyHomeomorph_smul_coe h,
    pslStabilizerInftyHomeomorph_smul_coe g, Units.val_mul]
  congr 1
  ring

/-- The identity has coefficients $`(0, 1)`. -/
@[simp]
theorem pslStabilizerInftyHomeomorph_one :
    pslStabilizerInftyHomeomorph 𝕜 1 = (0, 1) := by
  rw [pslStabilizerInftyHomeomorph_eq_iff]
  simp

/-! ### The subgroup fixing $`0` and $`\infty` -/

/-- The dilation factor of an element fixing $`0` and $`\infty` depends continuously on it. -/
private theorem continuous_pslFixingZeroInftyEquiv :
    Continuous (pslFixingZeroInftyEquiv (K := 𝕜) TauCeti.IsAlgClosed.exists_sq_eq_units) :=
  -- The dilation factor is the image of `1`.
  Units.isEmbedding_val₀.continuous_iff.2 <| isOpenEmbedding_coe.isEmbedding.continuous_iff.2 <|
    (continuous_coe_smul _).congr fun g ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← coe_pslFixingZeroInftyEquiv_mul, mul_one]

/-- The dilation with a given factor depends continuously on it. -/
private theorem continuous_pslFixingZeroInftyEquiv_symm :
    Continuous (pslFixingZeroInftyEquiv (K := 𝕜) TauCeti.IsAlgClosed.exists_sq_eq_units).symm := by
  have hfix (a : 𝕜ˣ) := (mem_fixingSubgroup_iff PSL(2, 𝕜)).1
    ((pslFixingZeroInftyEquiv (K := 𝕜) TauCeti.IsAlgClosed.exists_sq_eq_units).symm a).property
  -- It is the transformation carrying `(0, 1, ∞)` to `(0, a, ∞)`.
  exact Continuous.subtype_mk (continuous_of_smul_zero_one
    (s := fun a ↦
      ((pslFixingZeroInftyEquiv TauCeti.IsAlgClosed.exists_sq_eq_units).symm a : PSL(2, 𝕜)))
    (b := fun _ ↦ 0) (c := fun a : 𝕜ˣ ↦ a) continuous_const Units.continuous_val
    (fun a ↦ hfix a _ (by simp)) (fun a ↦ by simp)
    fun a ↦ hfix a _ (by simp)) _

variable (𝕜) in
/-- *The subgroup of $`\operatorname{PSL}(2, \mathbb{k})` fixing $`0` and $`\infty` is isomorphic to
$`\mathbb{k}^x` as a topological group*, over an algebraically closed proper normed field such as
$`\mathbb{C}`. An element fixing $`0` and $`\infty` acts as the dilation $`z \mapsto a \cdot z` for
a unique unit $`a`, which is its image $`a = g \cdot 1`
({forward}`OnePoint.coe_pslFixingZeroInftyContinuousMulEquiv`). The underlying group isomorphism is
{name}`OnePoint.pslFixingZeroInftyEquiv`. -/
noncomputable def pslFixingZeroInftyContinuousMulEquiv :
    fixingSubgroup PSL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), ∞} ≃ₜ* 𝕜ˣ where
  toMulEquiv := pslFixingZeroInftyEquiv TauCeti.IsAlgClosed.exists_sq_eq_units
  continuous_toFun := continuous_pslFixingZeroInftyEquiv
  continuous_invFun := continuous_pslFixingZeroInftyEquiv_symm

/-- An element of $`\operatorname{PSL}(2, \mathbb{k})` fixing $`0` and $`\infty` acts as the
dilation by its image under {name}`OnePoint.pslFixingZeroInftyContinuousMulEquiv`. -/
@[simp]
theorem coe_pslFixingZeroInftyContinuousMulEquiv_mul
    (g : fixingSubgroup PSL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), ∞}) (z : 𝕜) :
    (((pslFixingZeroInftyContinuousMulEquiv 𝕜 g : 𝕜) * z : 𝕜) : OnePoint 𝕜) =
      (g : PSL(2, 𝕜)) • (z : OnePoint 𝕜) :=
  coe_pslFixingZeroInftyEquiv_mul _ g z

/-- The dilation factor of an element of $`\operatorname{PSL}(2, \mathbb{k})` fixing $`0` and
$`\infty` is the image of $`1`. -/
theorem coe_pslFixingZeroInftyContinuousMulEquiv
    (g : fixingSubgroup PSL(2, 𝕜) {((0 : 𝕜) : OnePoint 𝕜), ∞}) :
    ((pslFixingZeroInftyContinuousMulEquiv 𝕜 g : 𝕜) : OnePoint 𝕜) =
      (g : PSL(2, 𝕜)) • ((1 : 𝕜) : OnePoint 𝕜) := by
  rw [← coe_pslFixingZeroInftyContinuousMulEquiv_mul, mul_one]

/-- The element of $`\operatorname{PSL}(2, \mathbb{k})` fixing $`0` and $`\infty` attached to a unit
{lean}`a` acts as the dilation $`z \mapsto a \cdot z`. -/
@[simp]
theorem pslFixingZeroInftyContinuousMulEquiv_symm_smul_coe (a : 𝕜ˣ) (z : 𝕜) :
    ((pslFixingZeroInftyContinuousMulEquiv 𝕜).symm a : PSL(2, 𝕜)) • (z : OnePoint 𝕜) =
      ((a * z : 𝕜) : OnePoint 𝕜) :=
  pslFixingZeroInftyEquiv_symm_smul_coe _ a z

/-- The underlying group isomorphism of {name}`OnePoint.pslFixingZeroInftyContinuousMulEquiv` is
{name}`OnePoint.pslFixingZeroInftyEquiv`. -/
theorem toMulEquiv_pslFixingZeroInftyContinuousMulEquiv (hK : ∀ r : 𝕜ˣ, ∃ k : 𝕜ˣ, k ^ 2 = r) :
    (pslFixingZeroInftyContinuousMulEquiv 𝕜).toMulEquiv = pslFixingZeroInftyEquiv hK :=
  (rfl)


end OnePoint
