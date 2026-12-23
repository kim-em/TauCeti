/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomology of a Hilbert complex

Let $`d_0`, a partial $`\Bbbk`-linear map from $`E` to $`F`, and $`d_1`, a partial $`\Bbbk`-linear
map from $`F` to $`G`, be one segment of a Hilbert complex: densely defined partial linear maps
between Hilbert spaces, with $`d_1` closed and $`\operatorname{range} d_0 \le \ker d_1`. Its
*cohomology* at $`F` is the quotient $`\ker d_1 / \operatorname{range} d_0`, and its *reduced
cohomology* is $`\ker d_1 / \operatorname{closure}(\operatorname{range} d_0)`. Both are written here
as quotients of the subspace $`\ker d_1` by the pullback of $`\operatorname{range} d_0`,
respectively of its closure, along the inclusion $`\ker d_1 \to F`.

This file shows that each class has exactly one representative in the harmonic space
$`\operatorname{harmonicSpace}(d_0, d_1) = \ker d_1 \sqcap \ker d_0^\dagger`, the orthogonal
projection onto the harmonic space of any representative:

* {forward}`LinearPMap.harmonicSpaceEquivReducedCohomology`: the class map from the harmonic space
  to the reduced cohomology is a linear equivalence, whose inverse sends the class of
  $`k \in \ker d_1` to the orthogonal projection of $`k` onto the harmonic space
  ({forward}`LinearPMap.coe_harmonicSpaceEquivReducedCohomology_symm_mk`). This is the weak Hodge
  decomposition
  $`\ker d_1 = \operatorname{closure}(\operatorname{range} d_0) \oplus \operatorname{harmonicSpace}(d_0, d_1)`
  ({name}`LinearPMap.topologicalClosure_range_sup_harmonicSpace`) read on the quotient.
* {forward}`LinearPMap.harmonicSpaceEquivCohomology`: when $`\operatorname{range} d_0` is closed,
  the reduced cohomology is the cohomology, so the harmonic space represents the cohomology itself.
* {forward}`LinearPMap.CompactProperty.finiteDimensional_cohomology`: under the compactness property
  {name}`LinearPMap.CompactProperty` at $`\varepsilon = id`, with $`d_0` closed, the cohomology is
  finite dimensional, since the range of $`d_0` is then closed and the harmonic space finite
  dimensional.

When the range of $`d_0` is closed, the weak Hodge decomposition holds without closure,
$`\ker d_1 = \operatorname{range} d_0 \oplus \operatorname{harmonicSpace}(d_0, d_1)`
({name}`LinearPMap.range_sup_harmonicSpace_of_isClosed`). The Hodge splitting by the Green operator
of the Laplacian is
{name (scope := "TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian")}`LinearPMap.starProjection_harmonicSpace_add_adjointComp_add_adjointComp_greenOperator`,
in {module -checked}`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian`.

For the $`L^2` realization of an elliptic complex on a closed manifold, where the compactness
property comes from the elliptic estimate for the Laplacian and Rellich's theorem, these give the
finite dimensionality of its cohomology and its representation by harmonic sections.

## References

* J. Brüning, M. Lesch, _Hilbert complexes_, J. Funct. Anal. 108 (1992), §2.
* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus: from Hodge theory to
  numerical stability*, Bull. Amer. Math. Soc. 47 (2010), §3.1.
* R. O. Wells, _Differential Analysis on Complex Manifolds_, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes and the Green operator).
-/

public section

noncomputable section

namespace LinearPMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-! ### Harmonic representatives of cohomology classes -/

section Cohomology

variable {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G}

/-- Sending a harmonic vector to its class in
$`\ker d_1 / \operatorname{closure}(\operatorname{range} d_0)` is bijective. -/
private theorem bijective_mkQ_comp_inclusion_harmonicSpace (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker) :
    Function.Bijective
      (((LinearMap.range d₀.toFun).topologicalClosure.comap d₁.ker.subtype).mkQ ∘ₗ
        Submodule.inclusion (harmonicSpace_le_ker (d₀ := d₀))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun h hh ↦ ?_, fun c ↦ ?_⟩
  · -- A harmonic vector in the closure of `range d₀` is orthogonal to itself.
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hh
    exact Subtype.ext <| Submodule.disjoint_def.1
      (isOrtho_topologicalClosure_range_harmonicSpace hd₀).disjoint _ hh h.property
  · -- Split a representative `k = a + b` of `c` with `a ∈ closure (range d₀)` and `b` harmonic.
    obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      ((topologicalClosure_range_sup_harmonicSpace hd₀ hc₁ hcomplex).ge k.property)
    refine ⟨⟨b, hb⟩, (Submodule.Quotient.eq _).2 ?_⟩
    simpa [← hab] using neg_mem ha

/-- *Harmonic representatives of reduced cohomology.* For {lean}`d₀` densely defined, {lean}`d₁`
closed and $`\operatorname{range} d_0 \le \ker d_1`, sending a harmonic vector to its class is a
linear equivalence from the harmonic space {lean}`ker d₁ ⊓ ker d₀†` onto the reduced cohomology
$`\ker d_1 / \operatorname{closure}(\operatorname{range} d_0)`. -/
def harmonicSpaceEquivReducedCohomology (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker) :
    harmonicSpace d₀ d₁ ≃ₗ[𝕜]
      d₁.ker ⧸ (LinearMap.range d₀.toFun).topologicalClosure.comap d₁.ker.subtype :=
  .ofBijective _ (bijective_mkQ_comp_inclusion_harmonicSpace hd₀ hc₁ hcomplex)

@[simp]
theorem harmonicSpaceEquivReducedCohomology_apply (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (h : harmonicSpace d₀ d₁) :
    harmonicSpaceEquivReducedCohomology hd₀ hc₁ hcomplex h =
      Submodule.Quotient.mk ⟨h, harmonicSpace_le_ker h.property⟩ :=
  (rfl)

/-- *The harmonic representative of a reduced cohomology class* is the orthogonal projection onto
the harmonic space of any of its representatives. -/
@[simp]
theorem coe_harmonicSpaceEquivReducedCohomology_symm_mk (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    [(harmonicSpace d₀ d₁).HasOrthogonalProjection] (k : d₁.ker) :
    ((harmonicSpaceEquivReducedCohomology hd₀ hc₁ hcomplex).symm (Submodule.Quotient.mk k) : F) =
      (harmonicSpace d₀ d₁).starProjection k := by
  -- Split `k = a + b` with `a ∈ closure (range d₀)`, orthogonal to the harmonic space, and `b`
  -- harmonic: both sides are `b`.
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    ((topologicalClosure_range_sup_harmonicSpace hd₀ hc₁ hcomplex).ge k.property)
  have ha' : a ∈ (harmonicSpace d₀ d₁)ᗮ :=
    Submodule.isOrtho_iff_le.1 (isOrtho_topologicalClosure_range_harmonicSpace hd₀) ha
  rw [Submodule.eq_starProjection_of_mem_orthogonal' hb ha' (by rw [← hab, add_comm])]
  have hsymm : (harmonicSpaceEquivReducedCohomology hd₀ hc₁ hcomplex).symm
      (Submodule.Quotient.mk k) = ⟨b, hb⟩ := by
    rw [LinearEquiv.symm_apply_eq, harmonicSpaceEquivReducedCohomology_apply,
      Submodule.Quotient.eq]
    simpa [← hab] using ha
  rw [hsymm]

/-- *Harmonic representatives of cohomology.* For {lean}`d₀` densely defined with closed range,
{lean}`d₁` closed and $`\operatorname{range} d_0 \le \ker d_1`, sending a harmonic vector to its
class is a linear equivalence from the harmonic space {lean}`ker d₁ ⊓ ker d₀†` onto the cohomology
$`\ker d_1 / \operatorname{range} d_0`. -/
def harmonicSpaceEquivCohomology (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range d₀.toFun : Set F)) :
    harmonicSpace d₀ d₁ ≃ₗ[𝕜] d₁.ker ⧸ (LinearMap.range d₀.toFun).comap d₁.ker.subtype :=
  (harmonicSpaceEquivReducedCohomology hd₀ hc₁ hcomplex).trans
    (Submodule.quotEquivOfEq _ _ (by rw [hR.submodule_topologicalClosure_eq]))

@[simp]
theorem harmonicSpaceEquivCohomology_apply (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range d₀.toFun : Set F)) (h : harmonicSpace d₀ d₁) :
    harmonicSpaceEquivCohomology hd₀ hc₁ hcomplex hR h =
      Submodule.Quotient.mk ⟨h, harmonicSpace_le_ker h.property⟩ := by
  rw [harmonicSpaceEquivCohomology, LinearEquiv.trans_apply,
    harmonicSpaceEquivReducedCohomology_apply, Submodule.quotEquivOfEq_mk]

/-- *The harmonic representative of a cohomology class* is the orthogonal projection onto the
harmonic space of any of its representatives. -/
@[simp]
theorem coe_harmonicSpaceEquivCohomology_symm_mk (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range d₀.toFun : Set F))
    [(harmonicSpace d₀ d₁).HasOrthogonalProjection] (k : d₁.ker) :
    ((harmonicSpaceEquivCohomology hd₀ hc₁ hcomplex hR).symm (Submodule.Quotient.mk k) : F) =
      (harmonicSpace d₀ d₁).starProjection k :=
  coe_harmonicSpaceEquivReducedCohomology_symm_mk hd₀ hc₁ hcomplex k

/-- *The cohomology is finite dimensional.* If {lean}`d₀` and {lean}`d₁` have the compactness
property at $`\varepsilon = id`, with {lean}`d₀` closed and densely defined, {lean}`d₁` closed and
$`\operatorname{range} d_0 \le \ker d_1`, the cohomology $`\ker d_1 / \operatorname{range} d_0` is
finite dimensional. -/
theorem CompactProperty.finiteDimensional_cohomology
    (h : CompactProperty d₀ d₁ (ContinuousLinearMap.id 𝕜 F)) (hc₀ : d₀.IsClosed)
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker) :
    FiniteDimensional 𝕜 (d₁.ker ⧸ (LinearMap.range d₀.toFun).comap d₁.ker.subtype) :=
  have := h.finiteDimensional_harmonicSpace hd₀ hc₁
  (harmonicSpaceEquivCohomology hd₀ hc₁ hcomplex
    (h.isClosed_range_left hc₀ hd₀ hc₁ hcomplex)).finiteDimensional

end Cohomology

end LinearPMap
