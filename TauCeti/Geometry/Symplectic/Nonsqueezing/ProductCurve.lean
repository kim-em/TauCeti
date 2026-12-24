/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Analysis.Complex.RiemannSurface.MappingDegree
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Torus.AlmostComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# The class-$`A` spheres of $`S^2(a) \times T` for the product structure

Gromov's proof of the nonsqueezing theorem counts pseudoholomorphic spheres in the class
$`A = [S^2 \times pt]` of the product $`S^2(a) \times T` of the Riemann sphere {lean}`OnePoint ℂ`,
with $`a` times its Fubini–Study form, and a torus
$`T = \prod_{i \in \iota \oplus \iota} \operatorname{AddCircle}(p(i))` with its standard symplectic
form $`\omega_T`. For the product $`J = i \times J_T` of the complex structure of the sphere and the
standard structure of the torus ({name}`TauCeti.SmoothAlmostComplexStructure.prod`,
{name}`TauCeti.torusAlmostComplexStructure`), this file identifies these spheres: they are exactly
the maps $`z \mapsto (g \cdot z, t)` for a Möbius transformation
$`g \in \operatorname{GL}(2, \mathbb{C})` and a point $`t \in T`. The results hold more generally
with $`J_T` replaced by any $`\omega_T`-tame almost complex structure on the torus.

Let $`u : \operatorname{OnePoint}(\mathbb{C}) \to S^2 \times T` be smooth and pseudoholomorphic for
$`J`. Its components are pseudoholomorphic
({name}`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_prod_iff`).

* The torus component is constant, for any almost complex structure on the first factor and any
  $`\omega_T`-tame one on the torus
  ({forward}`TauCeti.snd_apply_eq_of_isPseudoholomorphic_prod_of_tames_torusSymplecticForm`): the
  sphere is simply connected, so the torus component has zero area, and hence zero energy
  ({name}`TauCeti.apply_eq_of_isPseudoholomorphic_of_tames_torusSymplecticForm`).
* The sphere component is a holomorphic map of the Riemann sphere, and it has mapping degree one
  exactly when it is a Möbius transformation
  ({name}`MDifferentiable.degree_reindex_complexManifoldOrientation_eq_one_iff_exists_smul`).

So $`u` has sphere component of degree one exactly when $`u = (g \cdot \cdot, t)`
({forward}`TauCeti.degree_fst_comp_eq_one_iff_exists_smul`), and every such map is smooth and
pseudoholomorphic
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductCurve")}`TauCeti.contMDiff_smul_prodMk_const`,
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductCurve")}`TauCeti.isPseudoholomorphic_smul_prodMk_const`
of {module -checked}`TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductCurve`, stated for any
target $`M` in place of $`T`). The class of $`u` is read off from its area: by
{forward}`TauCeti.integralTopForm_mpullback_smul_fubiniStudyForm_prod_torusSymplecticForm_eq_degree_mul`
the area $`\int u^*(\operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*\omega_T)` of
every smooth sphere is $`a` times the degree of its sphere component, so for $`a \ne 0` the spheres
of area $`a` are exactly the maps $`(g \cdot \cdot, t)`
({forward}`TauCeti.integralTopForm_mpullback_prod_torusSymplecticForm_eq_iff_exists_smul`).

## Main results

* {forward}`TauCeti.snd_apply_eq_of_isPseudoholomorphic_prod_of_tames_torusSymplecticForm`: the
  torus component of a pseudoholomorphic sphere in $`P \times T` is constant.
* {forward}`TauCeti.degree_fst_comp_eq_one_iff_exists_smul`: a pseudoholomorphic sphere has sphere
  component of degree one exactly when it is $`z \mapsto (g \cdot z, t)`.
* {forward}`TauCeti.integralTopForm_mpullback_smul_fubiniStudyForm_prod_torusSymplecticForm_eq_degree_mul`:
  the area of a smooth sphere in $`S^2(a) \times T` is $`a` times the degree of its sphere
  component.
* {forward}`TauCeti.integralTopForm_mpullback_prod_torusSymplecticForm_eq_iff_exists_smul`: the same
  with the area $`a` in place of the degree.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Inventiones Mathematicae 82
  (1985), 307–347, §0.3.A (the nonsqueezing theorem, proved through $`S^2 \times T^{2n-2}`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.3 (the proof of the nonsqueezing theorem).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

variable {ι : Type*} [Fintype ι] {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)]
  {u : OnePoint ℂ → OnePoint ℂ × ∀ i, AddCircle (p i)}

/-- *The torus component of a pseudoholomorphic sphere in $`P \times T` is constant.* Let {lean}`P`
be a manifold with an almost complex structure {lean}`J`, and let {lean}`K` be an almost complex
structure on the torus tamed by $`\omega_T`, such as the standard one. A smooth map
$`v : \operatorname{OnePoint}(\mathbb{C}) \to P \times T`, pseudoholomorphic for the product of
{lean}`J` and {lean}`K`, has constant torus component. -/
theorem snd_apply_eq_of_isPseudoholomorphic_prod_of_tames_torusSymplecticForm {E H P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {J : SmoothAlmostComplexStructure I P}
    {K : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (∀ i, AddCircle (p i))}
    {v : OnePoint ℂ → P × ∀ i, AddCircle (p i)}
    (hv : ContMDiff 𝓘(ℝ, ℂ) (I.prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ v)
    (hK : (torusSymplecticForm p).Tames K)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (J.prod K) v)
    (z z' : OnePoint ℂ) : (v z).2 = (v z').2 :=
  apply_eq_of_isPseudoholomorphic_of_tames_torusSymplecticForm p
    (o := (complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
    (SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)
    (contMDiff_snd.comp hv) hK
    (SmoothAlmostComplexStructure.isPseudoholomorphic_prod_iff.1 hhol).2 z z'

/-- *The class-$`A` spheres of $`S^2 \times T` for the product structure.* Let {lean}`K` be an
almost complex structure on the torus tamed by $`\omega_T`, such as the standard one. A smooth map
$`u : \operatorname{OnePoint}(\mathbb{C}) \to S^2 \times T`, pseudoholomorphic for the product of
the complex structure of the Riemann sphere and {lean}`K`, has sphere component of mapping degree
one exactly when it is $`z \mapsto (g \cdot z, t)` for a Möbius transformation $`g` and a point $`t`
of the torus. -/
theorem degree_fst_comp_eq_one_iff_exists_smul
    {K : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (∀ i, AddCircle (p i))}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ u)
    (hK : (torusSymplecticForm p).Tames K)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod K) u) :
    degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (Prod.fst ∘ u) = 1 ↔
      ∃ (g : GL (Fin 2) ℂ) (t : ∀ i, AddCircle (p i)), u = fun z ↦ (g • z, t) := by
  -- The sphere component is a holomorphic map of the Riemann sphere.
  have hfst : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Prod.fst ∘ u) :=
    isPseudoholomorphic_ofComplexManifold_iff.1
      (SmoothAlmostComplexStructure.isPseudoholomorphic_prod_iff.1 hhol).1
  rw [hfst.degree_reindex_complexManifoldOrientation_eq_one_iff_exists_smul]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, (u OnePoint.infty).2, funext fun z ↦ Prod.ext (congrFun hg z) ?_⟩, ?_⟩
  · exact snd_apply_eq_of_isPseudoholomorphic_prod_of_tames_torusSymplecticForm hu hK hhol z
      OnePoint.infty
  · rintro ⟨g, t, rfl⟩
    exact ⟨g, rfl⟩

/-- *The area of a sphere in $`S^2(a) \times T` is {lean}`a` times the degree of its sphere
component.* For every smooth map $`u : \operatorname{OnePoint}(\mathbb{C}) \to S^2(a) \times T`,
pseudoholomorphic or not, the symplectic area
$`\int u^*(\operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*\omega_T)` is
$`\deg(pr_1 \circ u) \cdot a`, for the complex orientation of the Riemann sphere. -/
theorem integralTopForm_mpullback_smul_fubiniStudyForm_prod_torusSymplecticForm_eq_degree_mul
    (a : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ u) :
    integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (SmoothForm.mpullback u hu
        ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p))).val =
      degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (Prod.fst ∘ u) * a := by
  rw [integralTopForm_mpullback_prod_torusSymplecticForm_eq_degree_mul _ _
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)) hu,
    SmoothForm.smul_toRoughForm, integralTopForm_smul, OnePoint.integralTopForm_fubiniStudyForm,
    mul_one]

/-- *The pseudoholomorphic spheres of area {lean}`a` in $`S^2(a) \times T`.* For $`a \ne 0`, a
smooth map $`u : \operatorname{OnePoint}(\mathbb{C}) \to S^2(a) \times T`, pseudoholomorphic for the
product of the complex structure of the Riemann sphere and an $`\omega_T`-tame almost complex
structure {lean}`K` on the torus, such as the standard one, has symplectic area
$`\int u^*(\operatorname{pr}_1^*(a \cdot \omega_{FS}) + \operatorname{pr}_2^*\omega_T) = a` exactly
when it is $`z \mapsto (g \cdot z, t)` for a Möbius transformation $`g` and a point $`t` of the
torus. -/
theorem integralTopForm_mpullback_prod_torusSymplecticForm_eq_iff_exists_smul {a : ℝ} (ha : a ≠ 0)
    {K : SmoothAlmostComplexStructure (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (∀ i, AddCircle (p i))}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ u)
    (hK : (torusSymplecticForm p).Tames K)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod K) u) :
    integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (SmoothForm.mpullback u hu
        ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p))).val = a ↔
      ∃ (g : GL (Fin 2) ℂ) (t : ∀ i, AddCircle (p i)), u = fun z ↦ (g • z, t) := by
  rw [← degree_fst_comp_eq_one_iff_exists_smul hu hK hhol,
    integralTopForm_mpullback_smul_fubiniStudyForm_prod_torusSymplecticForm_eq_degree_mul,
    mul_eq_right₀ ha]
  exact_mod_cast Iff.rfl

end TauCeti
