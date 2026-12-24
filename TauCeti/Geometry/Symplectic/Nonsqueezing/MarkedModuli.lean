/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductCurve
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Moduli
public import TauCeti.Geometry.Symplectic.Nonsqueezing.ProductCurve
public import TauCeti.Topology.ContinuousMap.UnparametrizedMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The one-marked moduli space of class-$`A` spheres in $`S^2 \times M`

Gromov's proof of the nonsqueezing theorem counts pseudoholomorphic spheres in the class
$`A = [S^2 \times pt]` of a product $`S^2 \times M` of the Riemann sphere {lean}`OnePoint ℂ` with a
manifold $`M`, through one marked point. A sphere $`u` from {lean}`OnePoint ℂ` to $`S^2 \times M` in
the torus case $`M = T` lies in the class $`A` exactly when its sphere component $`pr_1 \circ u` has
mapping degree one, since every sphere in the torus is null-homotopic. This file defines, for any
almost complex structure $`J` on $`S^2 \times M`, the *one-marked moduli space*
{forward}`TauCeti.degreeOneMarkedSphereModuli` $`J`: the one-marked unparametrized spheres $`[u, z]`
({name}`TauCeti.MarkedUnparametrizedMap`, the quotient of pairs of a nonconstant sphere and a point
by the Möbius group $`\operatorname{PSL}(2, \mathbb{C})`) represented by a smooth $`J`-holomorphic
sphere $`u` whose sphere component has degree one. The defining conditions do not depend on the
representative ({forward}`TauCeti.mk_mem_degreeOneMarkedSphereModuli_iff`): a Möbius
reparametrization is a holomorphic diffeomorphism of degree one. On $`S^2 \times S^2` the moduli
space is the union of the one-marked moduli spaces
{forward_lean}`TauCeti.bidegreeMarkedSphereModuli J 1 n` of the bidegrees $`(1, n)`
({forward}`TauCeti.degreeOneMarkedSphereModuli_eq_iUnion_bidegreeMarkedSphereModuli`).

For the product $`J = i \times K` of the complex structure of the sphere and an $`\omega_T`-tame
almost complex structure $`K` on a torus $`T`, such as the standard one, the class-$`A` spheres are
the horizontal spheres $`z \mapsto (g \cdot z, t)`
({name}`TauCeti.degree_fst_comp_eq_one_iff_exists_smul`). So the moduli space is the set of marked
horizontal leaves $`[y \mapsto (y, t), w]`
({forward}`TauCeti.degreeOneMarkedSphereModuli_prod_eq_range_horizontalLeaf`), and the evaluation
map $`[u, z] \mapsto u z` is a homeomorphism from it onto $`S^2 \times T`
({forward}`TauCeti.degreeOneMarkedSphereModuliProdHomeomorph`): through every point of
$`S^2 \times T` passes exactly one class-$`A` sphere, and the moduli space is compact
({forward}`TauCeti.isCompact_degreeOneMarkedSphereModuli_prod`). Under this identification the
one-marked evaluation map is the identity of $`S^2 \times T`, the identification of the product-$`J`
evaluation that the nonsqueezing argument starts from. Its degree $`+1` additionally needs the
orientation of the moduli space, which is not constructed here.

## Main definitions

* {forward}`TauCeti.degreeOneMarkedSphereModuli` $`J`: the one-marked moduli space of smooth
  $`J`-holomorphic spheres in $`S^2 \times M` with sphere component of degree one.
* {forward}`TauCeti.degreeOneMarkedSphereModuliProdHomeomorph`: for a product structure on
  $`S^2 \times T`, the evaluation homeomorphism of the moduli space onto $`S^2 \times T`.

## Main results

* {forward}`TauCeti.mk_mem_degreeOneMarkedSphereModuli_iff`: membership of a class is a condition on
  any of its representatives.
* {forward}`TauCeti.degreeOneMarkedSphereModuli_eq_iUnion_bidegreeMarkedSphereModuli`: on
  $`S^2 \times S^2` the moduli space is the union of the moduli spaces of the bidegrees $`(1, n)`.
* {forward}`TauCeti.degreeOneMarkedSphereModuli_prod_eq_range_horizontalLeaf`: for a product
  structure the moduli space consists of the marked horizontal leaves.
* {forward}`TauCeti.isCompact_degreeOneMarkedSphereModuli_prod`: for a product structure the moduli
  space is compact.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Inventiones Mathematicae 82
  (1985), 307–347, §0.3.A (the nonsqueezing theorem, proved through $`S^2 \times T^{2n-2}`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.3 (the proof of the nonsqueezing theorem, and the
  product-structure spheres of class $`A` and their evaluation map).
-/

public section

noncomputable section

open Function Module Matrix
open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

section Moduli

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- *The one-marked moduli space of degree-one spheres in $`S^2 \times M`.* For an almost complex
structure {name}`J` on $`S^2 \times M`, the one-marked unparametrized spheres $`[u, z]` represented
by a smooth {name}`J`-holomorphic sphere $`u` from {lean}`OnePoint ℂ` to $`S^2 \times M` whose
sphere component $`pr_1 \circ u` has mapping degree one, for the complex orientation of the Riemann
sphere. For {lean}`M` a torus these are the spheres of class $`A = [S^2 \times pt]`. -/
def degreeOneMarkedSphereModuli
    (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod I) (OnePoint ℂ × M)) :
    Set (MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × M)) :=
  {x | ∃ (u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × M)) (z : OnePoint ℂ),
    Quotient.mk _ (u, z) = x ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod I) ∞ u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.fst ∘ u) = 1}

/-- *Membership in the moduli space is a condition on any representative.* The class of a marked
sphere $`(u, z)` lies in {lean}`degreeOneMarkedSphereModuli J` exactly when {lean}`u` itself is
smooth, {name}`J`-holomorphic and has sphere component of degree one. -/
theorem mk_mem_degreeOneMarkedSphereModuli_iff
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod I) (OnePoint ℂ × M)}
    {u : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × M)} {z : OnePoint ℂ} :
    Quotient.mk _ (u, z) ∈ degreeOneMarkedSphereModuli J ↔
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod I) ∞ u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.fst ∘ u) = 1 := by
  refine ⟨?_, fun h ↦ ⟨u, z, rfl, h⟩⟩
  rintro ⟨v, w, hvw, hv, hhol, hdeg⟩
  obtain ⟨g, hu⟩ := MarkedUnparametrizedMap.exists_coe_eq_comp_smul_of_mk_eq_mk hvw
  rw [hu, ← comp_assoc,
    ProjectiveSpecialLinearGroup.degree_reindex_complexManifoldOrientation_comp_smul _
      (contMDiff_fst.comp hv)]
  exact ⟨hv.comp (contMDiff_const_smul g), hhol.comp_smul g, hdeg⟩

/-- *The moduli space of spheres whose first component has degree one* in $`S^2 \times S^2` is the
union of the moduli spaces of the bidegrees $`(1, n)`. -/
theorem degreeOneMarkedSphereModuli_eq_iUnion_bidegreeMarkedSphereModuli
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} :
    degreeOneMarkedSphereModuli J = ⋃ n, bidegreeMarkedSphereModuli J 1 n := by
  ext x
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  simp only [Set.mem_iUnion, mk_mem_degreeOneMarkedSphereModuli_iff,
    mk_mem_bidegreeMarkedSphereModuli_iff, exists_and_left, exists_eq', and_true]

end Moduli

section Torus

variable {ι : Type*} [Fintype ι] {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)]
  {K : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
    (∀ i, AddCircle (p i))}

/-- *The class-$`A` spheres of $`S^2 \times T` for a product structure are the horizontal leaves.*
For the product of the complex structure of the Riemann sphere and an $`\omega_T`-tame almost
complex structure {lean}`K` on the torus $`T`, such as the standard one, the one-marked moduli space
of degree-one spheres consists of the marked horizontal leaves $`[y \mapsto (y, t), w]`. -/
theorem degreeOneMarkedSphereModuli_prod_eq_range_horizontalLeaf
    (hK : (torusSymplecticForm p).Tames K) :
    degreeOneMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod K) = Set.range (MarkedUnparametrizedMap.horizontalLeaf PSL(2, ℂ)) := by
  ext x
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  rw [mk_mem_degreeOneMarkedSphereModuli_iff,
    MarkedUnparametrizedMap.mk_mem_range_horizontalLeaf_iff]
  constructor
  · rintro ⟨hu, hhol, hdeg⟩
    -- The sphere is `z ↦ (g • z, t)` for some `g ∈ GL(2, ℂ)`, which acts as an element of
    -- `PSL(2, ℂ)`.
    obtain ⟨g, t, hgt⟩ := (degree_fst_comp_eq_one_iff_exists_smul hu hK hhol).1 hdeg
    obtain ⟨h, hh⟩ := GeneralLinearGroup.exists_psl_forall_smul_eq_smul g
    exact ⟨h, t, fun y ↦ by rw [hh y]; exact congrFun hgt y⟩
  · rintro ⟨h, t, hu⟩
    induction h using QuotientGroup.induction_on with | H s =>
    have hu' : ⇑u = fun y ↦ ((s : GL (Fin 2) ℂ) • y, t) :=
      funext fun y ↦ by rw [hu y, OnePoint.pslMk_smul]
    have hsmooth := contMDiff_smul_prodMk_const (I' := ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (s : GL (Fin 2) ℂ) t
    have hhol := isPseudoholomorphic_smul_prodMk_const K (s : GL (Fin 2) ℂ) t
    rw [hu']
    exact ⟨hsmooth, hhol,
      (degree_fst_comp_eq_one_iff_exists_smul hsmooth hK hhol).2 ⟨_, t, rfl⟩⟩

/-- *The one-marked evaluation map for a product structure.* For the product of the complex
structure of the Riemann sphere and an $`\omega_T`-tame almost complex structure {lean}`K` on the
torus $`T`, the evaluation $`[u, z] \mapsto u z` is a homeomorphism from the one-marked moduli space
of degree-one spheres onto $`S^2 \times T`: through every point of $`S^2 \times T` passes exactly
one class-$`A` sphere. -/
def degreeOneMarkedSphereModuliProdHomeomorph (hK : (torusSymplecticForm p).Tames K) :
    degreeOneMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod K) ≃ₜ OnePoint ℂ × ∀ i, AddCircle (p i) :=
  (Homeomorph.setCongr (degreeOneMarkedSphereModuli_prod_eq_range_horizontalLeaf hK)).trans
    (MarkedUnparametrizedMap.rangeHorizontalLeafHomeomorph _ _ _)

@[simp]
theorem degreeOneMarkedSphereModuliProdHomeomorph_apply (hK : (torusSymplecticForm p).Tames K)
    (x : degreeOneMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod K)) :
    degreeOneMarkedSphereModuliProdHomeomorph hK x = MarkedUnparametrizedMap.eval x.val :=
  MarkedUnparametrizedMap.rangeHorizontalLeafHomeomorph_apply _

@[simp]
theorem coe_degreeOneMarkedSphereModuliProdHomeomorph_symm_apply
    (hK : (torusSymplecticForm p).Tames K) (q : OnePoint ℂ × ∀ i, AddCircle (p i)) :
    ((degreeOneMarkedSphereModuliProdHomeomorph hK).symm q :
        MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × ∀ i, AddCircle (p i))) =
      MarkedUnparametrizedMap.horizontalLeaf PSL(2, ℂ) q :=
  MarkedUnparametrizedMap.coe_rangeHorizontalLeafHomeomorph_symm_apply q

/-- *The class-$`A` moduli space of a product structure is compact*, being homeomorphic to
$`S^2 \times T` through the evaluation map. -/
theorem isCompact_degreeOneMarkedSphereModuli_prod (hK : (torusSymplecticForm p).Tames K) :
    IsCompact (degreeOneMarkedSphereModuli ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
      (OnePoint ℂ)).prod K)) :=
  isCompact_iff_compactSpace.2 (degreeOneMarkedSphereModuliProdHomeomorph hK).symm.compactSpace

end Torus

end TauCeti
