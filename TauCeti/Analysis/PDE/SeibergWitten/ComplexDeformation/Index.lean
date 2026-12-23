/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Section
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Index

import TauCeti.Geometry.Symplectic.Complex.Module.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# The index along the homotopy from the Atiyah–Hitchin–Singer operator to $`\delta_{\omega}`

Let $`(M, g, o)` be a closed oriented Riemannian four-manifold, modelled on $`\mathbb{R}^n`, with a
compatible almost complex structure $`J`. The operators
$`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}`
({name}`TauCeti.SeibergWitten.deformationHomotopySection`) of the straight path from the
Atiyah–Hitchin–Singer operator $`\delta_0 = (-d^*, \sqrt{2} d^+)` to Taubes's complex-linear
operator $`\delta_{\omega}` are first-order elliptic differential operators
$`\Gamma(\Lambda^1(T)\cdot M) \to \Gamma(\Lambda^0(T)\cdot M \oplus \Lambda^+)` which differ from
$`\delta_0` by bundle maps
({name}`TauCeti.SeibergWitten.isSectionElliptic_deformationHomotopySection`,
{name}`TauCeti.SeibergWitten.deformationHomotopySection_sub_mem_differentialOperators_zero`). This
file places them in the Fredholm theory of elliptic operators on a closed manifold and shows that
their index does not change along the path.

That theory is developed for operators between complex bundles, so the real operators are
complexified ({name}`ContMDiffSection.complexifyLinearMap`), acting on the sections of
$`\mathbb{C} \otimes \Lambda^1(T)\cdot M` and
$`\mathbb{C} \otimes (\Lambda^0(T)\cdot M \oplus \Lambda^+)`.

* The complexified $`\delta_t` is an elliptic classical pseudodifferential operator of order $`1`
  (in the namespace TauCeti.SeibergWitten:
  {forward (full := TauCeti.SeibergWitten.complexifyLinearMap_deformationHomotopySection_mem_sectionClassicalPseudodifferentialOperators)}`complexifyLinearMap_deformationHomotopySection_mem_sectionClassicalPseudodifferentialOperators`,
  in the namespace TauCeti.SeibergWitten:
  {forward (full := TauCeti.SeibergWitten.isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection)}`isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection`).
  So, on a closed manifold, it extends to a Fredholm operator $`H^s \to H^{s - 1}` between the
  Sobolev spaces of the two bundles for every real $`s`
  ({name}`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`), and its
  cokernel on smooth sections is finite-dimensional
  ({name}`TauCeti.IsSectionClassicalElliptic.finiteDimensional_coker`).
* The complexified $`\delta_t - \delta_0` is a classical pseudodifferential operator of order $`0`,
  and perturbations of lower order keep the index on smooth sections
  ({name}`TauCeti.IsSectionClassicalElliptic.index_add_of_mem_sub_one`). So the complexified
  $`\delta_t` has the index of the complexified $`\delta_0`
  ({forward}`TauCeti.SeibergWitten.index_complexifyLinearMap_deformationHomotopySection`).
* A real operator and its complexification have the same index
  ({name}`ContMDiffSection.index_complexifyLinearMap`), so the real operator $`\delta_t` on smooth
  sections has the index $`\dim \ker - \dim \operatorname{coker}` of $`\delta_0` for every $`t`
  ({forward}`TauCeti.SeibergWitten.index_deformationHomotopySection`). In particular
  $`\delta_{\omega}` and $`\delta_0` have the same index.

With the index $`b_1 - b_0 - b_2^+` of $`\delta_0`
({name}`TauCeti.SeibergWitten.index_asdDeformationOperator`), every $`\delta_t` on smooth forms has
index $`b_1 - b_0 - b_2^+` ({forward}`TauCeti.SeibergWitten.index_deformationHomotopy`), and so does
Taubes's operator $`\delta_{\omega}`
({forward}`TauCeti.SeibergWitten.index_complexDeformationOperator`). Since $`\delta_{\omega}` is
complex linear, its kernel and cokernel are complex vector spaces, and its index is even
({name}`TauCeti.IsComplexLinearMap.even_index`). Hence on a closed four-manifold carrying an almost
complex structure compatible with the metric and the orientation, the index of $`\delta_0` is even
({forward}`TauCeti.SeibergWitten.even_index_asdDeformationOperator`): on a connected such manifold
$`1 - b_1 + b_2^+` is even
({forward}`TauCeti.SeibergWitten.even_one_sub_finrank_deRhamCohomology_one_add_finrank`), the parity
that makes $`(1 - b_1 + b_2^+) / 2` the exponent of the sign of charge conjugation.

## Main results

* {forward}`TauCeti.SeibergWitten.isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection`:
  every complexified $`\delta_t` is an elliptic classical pseudodifferential operator of order $`1`.
* {forward}`TauCeti.SeibergWitten.index_deformationHomotopySection`: the index of $`\delta_t` is the
  index of $`\delta_0`.
* {forward}`TauCeti.SeibergWitten.index_deformationHomotopy`,
  {forward}`TauCeti.SeibergWitten.index_complexDeformationOperator`: the index of $`\delta_t` and of
  $`\delta_{\omega}` on smooth forms is $`b_1 - b_0 - b_2^+`.
* {forward}`TauCeti.SeibergWitten.even_index_asdDeformationOperator`,
  {forward}`TauCeti.SeibergWitten.even_one_sub_finrank_deRhamCohomology_one_add_finrank`: the index
  of $`\delta_0` is even, and $`1 - b_1 + b_2^+` is even on a connected manifold.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. Roy. Soc. London Ser. A 362 (1978), 425–461, §6 (the deformation complex and its
  index).
* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6 (the index depends only on the principal symbol).
-/

public section

noncomputable section

open Bundle Module exteriorPower ContMDiffSection
open scoped Manifold ContDiff TensorProduct TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M) (hJo : J.IsCompatibleOrientation o)

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

/-! ### The complexified operators in the pseudodifferential calculus -/

/-- *The complexified $`\delta_t` is a classical pseudodifferential operator of order $`1`.* -/
theorem
    complexifyLinearMap_deformationHomotopySection_mem_sectionClassicalPseudodifferentialOperators
    (t : ℝ) :
    complexifyLinearMap (deformationHomotopySection o J hJo t) ∈
      sectionClassicalPseudodifferentialOperators 1 := by
  have h := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (deformationHomotopySection_mem_differentialOperators_one o J hJo t)
  -- The ℝ-structures on the fibres `Trivial M ℝ x` carried by the type of `δ_t` are found along
  -- different instance paths than those synthesized here; `convert` reconciles them.
  convert h using 2
  simp

/-- *The complexified $`\delta_t` is elliptic*, as a classical pseudodifferential operator of
order $`1`. -/
theorem isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection (t : ℝ) :
    IsSectionClassicalElliptic 1 (complexifyLinearMap (deformationHomotopySection o J hJo t)) := by
  have h := (isSectionClassicalElliptic_complexifyLinearMap_iff
    (deformationHomotopySection_mem_differentialOperators_one o J hJo t)).2
    (isSectionElliptic_deformationHomotopySection o J hJo t)
  simpa using h

/-! ### The index on smooth sections -/

/-- *The index of the complexified $`\delta_t` does not depend on {lean}`t`.* On a closed
four-manifold, the index $`\dim \ker - \dim \operatorname{coker}` of the complexified $`\delta_t`
acting on smooth sections is that of the complexified $`\delta_0`: they differ by an operator of
order $`0`. -/
theorem index_complexifyLinearMap_deformationHomotopySection [CompactSpace M] (t : ℝ) :
    (complexifyLinearMap (deformationHomotopySection o J hJo t)).index =
      (complexifyLinearMap (deformationHomotopySection o J hJo 0)).index := by
  have hP :=
    complexifyLinearMap_deformationHomotopySection_mem_sectionClassicalPseudodifferentialOperators
      o J hJo 0
  -- `δ_t - δ₀` has order `0`, and so does its complexification. As for `δ_t` itself, `convert`
  -- reconciles the instance paths of the fibres `Trivial M ℝ x`.
  have hR : complexifyLinearMap (deformationHomotopySection o J hJo t) -
      complexifyLinearMap (deformationHomotopySection o J hJo 0) ∈
        sectionClassicalPseudodifferentialOperators 0 := by
    have h := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
      (deformationHomotopySection_sub_mem_differentialOperators_zero o J hJo t)
    rw [map_sub] at h
    convert h using 2 <;> simp
  rw [← add_sub_cancel (complexifyLinearMap (deformationHomotopySection o J hJo 0))
    (complexifyLinearMap (deformationHomotopySection o J hJo t))]
  exact (isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection o J hJo 0)
    |>.index_add_of_mem_sub_one hP (by rwa [sub_self])

/-- *The index of $`\delta_t` on smooth sections is the index of $`\delta_0`.* On a closed
four-manifold, the real operator
$`\delta_t : \Gamma(\Lambda^1(T)\cdot M) \to \Gamma(\Lambda^0(T)\cdot M \oplus \Lambda^+)` has the
index $`\dim \ker - \dim \operatorname{coker}` of the Atiyah–Hitchin–Singer operator $`\delta_0`,
for every {lean}`t`; in particular $`\delta_{\omega}` and $`\delta_0` have the same index. -/
theorem index_deformationHomotopySection [CompactSpace M] (t : ℝ) :
    (deformationHomotopySection o J hJo t).index = (asdDeformationSection o).index := by
  have h := index_complexifyLinearMap_deformationHomotopySection o J hJo t
  simpa using h

/-! ### The index in terms of Betti numbers -/

/-- *The index of $`\delta_t` is $`b_1 - b_0 - b_2^+`.* On a closed oriented Riemannian
four-manifold with a compatible almost complex structure, every operator
$`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}` on smooth forms has index the first Betti number
minus the zeroth Betti number minus the dimension of the space of harmonic self-dual two-forms. -/
theorem index_deformationHomotopy [CompactSpace M] (t : ℝ) :
    (deformationHomotopy o J hJo t).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  have h : deformationHomotopySection o J hJo t =
      deformationOperatorSection o (deformationHomotopy o J hJo t) :=
    LinearMap.ext fun s ↦ by simp
  rw [← index_deformationOperatorSection o, ← h, index_deformationHomotopySection,
    index_asdDeformationSection]

/-- *The index of $`\delta_{\omega}` is $`b_1 - b_0 - b_2^+`.* On a closed oriented Riemannian
four-manifold with a compatible almost complex structure, Taubes's complex-linear operator
$`\delta_{\omega}` on smooth forms has the index $`b_1 - b_0 - b_2^+` of $`\delta_0`. -/
theorem index_complexDeformationOperator [CompactSpace M] :
    (complexDeformationOperator o J hJo).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [← deformationHomotopy_one o J hJo, index_deformationHomotopy]

include J hJo in
/-- *The index of $`\delta_0` is even* on a closed oriented Riemannian four-manifold carrying an
almost complex structure compatible with the metric and the orientation: it is the index of the
complex-linear operator $`\delta_{\omega}`, whose kernel and cokernel are complex vector spaces. -/
theorem even_index_asdDeformationOperator [CompactSpace M] :
    Even (asdDeformationOperator o).index := by
  have h := (isComplexLinearMap_complexDeformationOperator o J hJo).even_index
  rwa [index_complexDeformationOperator, ← index_asdDeformationOperator] at h

include J hJo in
/-- *$`1 - b_1 + b_2^+` is even* on a closed connected oriented Riemannian four-manifold carrying an
almost complex structure compatible with the metric and the orientation, where $`b_2^+` is the
dimension of the space of harmonic self-dual two-forms. -/
theorem even_one_sub_finrank_deRhamCohomology_one_add_finrank [CompactSpace M]
    [ConnectedSpace M] :
    Even (1 - finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) +
      finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
        (SmoothForm.selfDualForms o).subtype) : ℤ) := by
  have h := even_index_asdDeformationOperator o J hJo
  rw [index_asdDeformationOperator, finrank_deRhamCohomology_zero, Nat.cast_one] at h
  -- `1 - b₁ + b₂⁺` is minus the index `b₁ - 1 - b₂⁺`.
  convert h.neg using 1
  ring

end SeibergWitten

end TauCeti
