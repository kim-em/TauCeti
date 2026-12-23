/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.HomologyOrientation
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical orientation of $`\delta_0` read through harmonic forms

Let $`(M, g, o)` be a closed oriented Riemannian four-manifold with a compatible almost complex
structure $`J`. Taubes's canonical orientation of the Atiyah–Hitchin–Singer operator
$`\delta_0 = (-d^*, \sqrt{2} d^+) : \Omega^1 \to \Omega^0 \oplus \Omega^+` is the complex
orientation of its complex-linear part $`\delta_{\omega}`, transported along the segment from
$`\delta_{\omega}` to $`\delta_0`. It is constructed on the real Sobolev realization
$`H^s \to H^{s - 1}` of $`\delta_0`
({name}`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`) and carried to smooth forms
({name}`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`). This file reads it in the
harmonic model, where it is an orientation of
$`\det(\ker \delta_0) \otimes (\det(H^0 \oplus H^+))^*`; as $`\ker \delta_0 = H^1`, this is the line
that a homology orientation orients.

* *The harmonic model.* The harmonic functions and harmonic self-dual two-forms $`H^0 \oplus H^+`
  complement the range of $`\delta_0`
  ({name}`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`) and its
  kernel is the space $`H^1` of harmonic one-forms
  ({name}`TauCeti.SeibergWitten.ker_asdDeformationOperator_eq_harmonicForms`). Through the
  complement the determinant line of $`\delta_0` is
  $`\det(\ker \delta_0) \otimes (\det(H^0 \oplus H^+))^*` ({name}`LinearMap.detLineEquivOfIsCompl`),
  and the canonical orientation becomes an orientation of this line
  ({forward}`TauCeti.SeibergWitten.canonicalHarmonicOrientation`), in the order
  $`\ker \delta_0 = H^1`, then $`H^0 \oplus H^+`. The orientation is not transported along the
  equality $`\ker \delta_0 = H^1` here.
* *The Seiberg–Witten operator.* The abelian deformation operator $`T = (-2 d^*, d^+)` of the
  Seiberg–Witten equations is $`\delta_0` followed by the positive rescaling
  $`(f, \eta) \mapsto (2 f, \eta / \sqrt{2})` of the target. Transport along it orients the
  determinant line of $`T`
  ({forward}`TauCeti.SeibergWitten.abelianDeformationOperatorCanonicalOrientation`). Read through
  the same harmonic model, which also complements the range of $`T`, it is the canonical harmonic
  orientation, up to the identification $`\ker \delta_0 = \ker T`
  ({name}`TauCeti.SeibergWitten.asdDeformationKerDetLineEquiv`), since the rescaling acts on
  $`H^0 \oplus H^+` with positive determinant
  ({forward}`TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_abelianDeformationOperatorCanonicalOrientation`,
  from {name}`TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_map_asdDeformationDetLineEquiv`).

The orientations here depend on the Sobolev index $`s` and the chart data of the realization only
through {name}`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`, which does not depend
on $`s` (see
{name (full := TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation_eq_asdDeformationFormCanonicalOrientation)}`asdDeformationFormCanonicalOrientation_eq_asdDeformationFormCanonicalOrientation`);
the comparison of the harmonic model with de Rham cohomology is not made here.

## Main definitions

* {forward}`TauCeti.SeibergWitten.canonicalHarmonicOrientation`: the canonical orientation of
  $`\det(\ker \delta_0) \otimes (\det(H^0 \oplus H^+))^*`.
* {forward}`TauCeti.SeibergWitten.abelianDeformationOperatorCanonicalOrientation`: the canonical
  orientation of $`T = (-2 d^*, d^+)`.

## Main results

* {forward}`TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_abelianDeformationOperatorCanonicalOrientation`:
  read through the harmonic complement, the canonical orientation of $`T` is the canonical harmonic
  orientation, up to the identification of the kernels of $`\delta_0` and $`T`.

## References

* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609: the canonical homology orientation from the complex-linear deformation operator.
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, §7.1.6: orientations of determinant lines through harmonic forms.
-/

public section

noncomputable section

open Bundle LinearMap
open scoped Manifold ContDiff Distributions TensorProduct TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M) (hJo : J.IsCompatibleOrientation o)

variable [T2Space M] [CompactSpace M]

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (τ : ι → Trivialization (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
    (π (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x)))
  [∀ i, MemTrivializationAtlas (τ i)] (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (τ i).complexification.baseSet)
  (b : Module.Basis κ ℂ (Complexification (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)))
  (hb : ∀ k, Complexification.conj _ (b k) = b k)
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (τ' : ι' → Trivialization ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
    (π ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
      ((fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
        (fun x ↦ selfDualSubspace o x))))
  [∀ j, MemTrivializationAtlas (τ' j)] (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (τ' j).complexification.baseSet)
  (b' : Module.Basis κ' ℂ (Complexification ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))))
  (hb' : ∀ k, Complexification.conj _ (b' k) = b' k)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

/-! ### The harmonic model -/

/-- *Taubes's canonical orientation in the harmonic model*: the canonical orientation of $`\delta_0`
on smooth forms ({name}`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`), read as an
orientation of $`\det(\ker \delta_0) \otimes (\det(H^0 \oplus H^+))^*` through the complement
$`H^0 \oplus H^+` of the range of $`\delta_0` formed by the harmonic functions and harmonic
self-dual two-forms
({name}`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`,
{name}`LinearMap.detLineEquivOfIsCompl`). The kernel $`\ker \delta_0` is the space $`H^1` of
harmonic one-forms ({name}`TauCeti.SeibergWitten.ker_asdDeformationOperator_eq_harmonicForms`); the
orientation is not transported along that equality here. -/
def canonicalHarmonicOrientation (s : ℝ) :=
  Module.Ray.map (detLineEquivOfIsCompl (isCompl_range_asdDeformationOperator_prod_harmonicForms o))
    (asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ s)

/-! ### The Seiberg–Witten deformation operator $`T = (-2 d^*, d^+)` -/

/-- *The canonical orientation of $`T = (-2 d^*, d^+)`*: the canonical orientation of $`\delta_0` on
smooth forms ({name}`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`), transported
along the positive rescaling $`(f, \eta) \mapsto (2 f, \eta / \sqrt{2})` of the target that carries
$`\delta_0` to $`T` ({name}`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`). Read through the
harmonic functions and harmonic self-dual two-forms, which also complement the range of $`T`, it is
the canonical harmonic orientation up to the identification of the kernels of $`\delta_0` and $`T`
({forward}`TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_abelianDeformationOperatorCanonicalOrientation`).
-/
def abelianDeformationOperatorCanonicalOrientation (s : ℝ) :
    Module.Ray ℝ (abelianDeformationOperator o).detLine :=
  Module.Ray.map (asdDeformationDetLineEquiv o)
    (asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ s)

/-- *The canonical orientation of $`T` is the canonical harmonic orientation.* Read through the
harmonic functions and harmonic self-dual two-forms, which also complement the range of
$`T = (-2 d^*, d^+)` ({name}`TauCeti.SeibergWitten.isCompl_range_abelianDeformationOperator_iff`),
the canonical orientation of $`T` is the canonical harmonic orientation of $`\delta_0`, carried
along the identification of the kernels of $`\delta_0` and $`T`
({name}`TauCeti.SeibergWitten.asdDeformationKerDetLineEquiv`): the rescaling from $`\delta_0` to
$`T` acts on $`H^0 \oplus H^+` with positive determinant. -/
theorem map_detLineEquivOfIsCompl_abelianDeformationOperatorCanonicalOrientation (s : ℝ) :
    Module.Ray.map (detLineEquivOfIsCompl ((isCompl_range_abelianDeformationOperator_iff o).2
        (isCompl_range_asdDeformationOperator_prod_harmonicForms o)))
        (abelianDeformationOperatorCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
          hb' hψ hρψ hφ hχφ s) =
      Module.Ray.map ((asdDeformationKerDetLineEquiv o).rTensor _)
        (canonicalHarmonicOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
          hχφ s) :=
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have := finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  map_detLineEquivOfIsCompl_map_asdDeformationDetLineEquiv o _ _

end SeibergWitten

end TauCeti
