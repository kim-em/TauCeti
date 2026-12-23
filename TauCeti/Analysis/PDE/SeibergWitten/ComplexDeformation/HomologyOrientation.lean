/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.DetLine
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.CanonicalOrientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's canonical homology orientation

Let $`(M, g, o)` be a closed oriented Riemannian four-manifold with a compatible almost complex
structure $`J`. Taubes orients the determinant line of the Atiyah–Hitchin–Singer operator
$`\delta_0 = (-d^*, \sqrt{2} d^+) : \Omega^1 \to \Omega^0 \oplus \Omega^+` by transporting the
complex orientation of its complex-linear part $`\delta_{\omega}` along the straight path of
Fredholm operators from $`\delta_{\omega}` to $`\delta_0`
({name}`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`, on the real Sobolev realization
$`H^s \to H^{s - 1}` of $`\delta_0`). This file reads that orientation in de Rham cohomology: it is
an orientation of

$`\det H^1(M) \otimes (\det (H^0(M) \times H^+))^*`,

in the target order $`H^1`, then $`H^0 \oplus H^+`, where $`H^+` is the space of harmonic self-dual
two-forms ({forward}`TauCeti.SeibergWitten.canonicalHomologyOrientation`, written
$`h_{\mathrm{can}}` below). The orientation is built from a Sobolev index $`s` and from the chart,
trivialization, basis and cutoff data of the Sobolev spaces on which the canonical orientation
lives. It does not depend on $`s`
({forward}`TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_canonicalHomologyOrientation`). Its
independence of the remaining choices, on which its identification with Taubes's canonical homology
orientation $`h_{\mathrm{can}}` also rests, is not proved here.

The reading is the composite of three identifications of determinant lines.

* *Sobolev spaces to smooth sections.* By elliptic regularity the realization of $`\delta_0` and
  $`\delta_0` acting on smooth sections of $`\Lambda^1(T)\cdot M` and
  $`\Lambda^0(T)\cdot M \oplus \Lambda^+` form a regularity square, through which the canonical
  orientation is read on the determinant line of $`\delta_0` on smooth sections
  ({forward}`TauCeti.SeibergWitten.asdDeformationSmoothOrientation`, an instance of
  {name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`).
* *Smooth sections to smooth forms.* Smooth sections are smooth forms, and $`\delta_0` on sections
  is $`\delta_0` on forms ({forward}`TauCeti.SeibergWitten.asdDeformationCoordSectionDetLineEquiv`).
* *Smooth forms to de Rham cohomology.* The Hodge decomposition identifies the kernel of $`\delta_0`
  with $`H^1(M)` and a complement of its range with $`H^0(M) \times H^+`
  ({name}`TauCeti.SeibergWitten.asdDeformationDeRhamDetLineEquiv`).

The first two give an orientation of the determinant line of $`\delta_0` on smooth forms
({forward}`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`), and $`h_{\mathrm{can}}`
is its image under the third. The Seiberg–Witten deformation operator $`T = (-2 d^*, d^+)` is
$`\delta_0` followed by the positive rescaling $`(f, \eta) \mapsto (2 f, \eta / \sqrt{2})` of its
target, and the canonical orientation transported to the determinant line of $`T` gives the same
orientation $`h_{\mathrm{can}}` of $`\det H^1(M) \otimes (\det (H^0(M) \times H^+))^*`
({forward}`TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_map_abelianDeformationDeRhamDetLineEquiv`):
the normalization of the deformation operator does not affect $`h_{\mathrm{can}}`.

*Independence of the Sobolev index.* The canonical orientation on smooth sections is characterized
by the generic {name}`TauCeti.IsComplexLinearMap.eq_canonicalDetLineOrientationOfRegularity_iff`,
and {name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_of_comp` compares
its readings at two indices $`s \le u` through the inclusions $`H^u \subseteq H^s` and
$`H^{u - 1} \subseteq H^{s - 1}` of real Sobolev spaces. These inclusions

* commute with the realizations of every operator $`\delta_t` of the path
  ({name}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_sectionChartRealSobolevInclusion`);
* have the regularity property along the segment from the realization of $`\delta_{\omega}` to that
  of $`\delta_0`, whose operators are the realizations of $`\delta_{1 - r}`
  ({name}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_one_sub`) and so have elliptic
  regularity across the two orders (
  {name (full := TauCeti.SeibergWitten.exists_sectionChartRealSobolevInclusion_eq_of_deformationHomotopyRealSobolev_eq)}`exists_sectionChartRealSobolevInclusion_eq_of_deformationHomotopyRealSobolev_eq`);
* intertwine the almost complex structures of $`J_1` and $`J'`
  ({name}`TauCeti.sectionChartRealSobolevComplexStructure_sectionChartRealSobolevInclusion`);
* carry the smooth sections at the order $`u` to those at the order $`s`, which are dense.

Hence the canonical orientation of $`\delta_0` on smooth sections, and with it $`h_{\mathrm{can}}`,
is the same for every Sobolev index
({forward}`TauCeti.SeibergWitten.asdDeformationSmoothOrientation_eq_asdDeformationSmoothOrientation`).

## Main definitions

* {forward}`TauCeti.SeibergWitten.asdDeformationSmoothOrientation`: the canonical orientation of
  $`\delta_0` on smooth sections, read through the regularity square of the realization
  ({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`).
* {forward}`TauCeti.SeibergWitten.asdDeformationCoordSectionDetLineEquiv`: the determinant line of
  $`\delta_0` on smooth forms is that of $`\delta_0` on smooth sections.
* {forward}`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`: the canonical orientation
  of the determinant line of $`\delta_0` on smooth forms.
* {forward}`TauCeti.SeibergWitten.canonicalHomologyOrientation`: the canonical homology orientation,
  for given Sobolev index, on which it does not depend, and chart data.

## Main results

* {forward}`TauCeti.SeibergWitten.asdDeformationSmoothOrientation_def`: the canonical orientation on
  smooth sections unfolds to that of the realization, read through the regularity square.
* {forward}`TauCeti.SeibergWitten.asdDeformationSmoothOrientation_eq_asdDeformationSmoothOrientation`:
  the canonical orientation on smooth sections does not depend on the Sobolev index.
* {forward (full := TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation_eq_asdDeformationFormCanonicalOrientation)}`asdDeformationFormCanonicalOrientation_eq_asdDeformationFormCanonicalOrientation`,
  {forward}`TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_canonicalHomologyOrientation`: nor
  do the canonical orientation on smooth forms and $`h_{\mathrm{can}}`.
* {forward}`TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_rayOfNeZero`: $`h_{\mathrm{can}}`
  is the ray of the image of any vector of the canonical orientation.
* {forward}`TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_map_abelianDeformationDeRhamDetLineEquiv`:
  $`h_{\mathrm{can}}` read through the determinant line of $`T`.

## References

* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, §4.2.1 and §7.1.6: the cohomology of the deformation complex and orientations of its
  determinant line through harmonic forms.
-/

public section

noncomputable section

open Bundle Module exteriorPower ContMDiffSection
open scoped Manifold ContDiff TensorProduct Distributions TauCeti.Complexification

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
  [T2Space M] [CompactSpace M]

/-- The harmonic self-dual two-forms `H⁺` of a closed oriented Riemannian four-manifold. -/
local notation "H⁺" => Submodule.comap (Submodule.subtype (SmoothForm.selfDualForms o))
  (harmonicForms (k := 2) (l := 2) o rfl)

/-- The smooth sections of `Λ¹ T*M` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ¹" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
  fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯

/-- The smooth sections of `Λ⁰ T*M ⊕ Λ⁺` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ⁰⁺" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
  (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
  (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
    (fun x ↦ selfDualSubspace o x)⟯

omit [T2Space M] [CompactSpace M] in
/-- *$`\delta_0` on smooth sections is $`\delta_0` on smooth forms*: the identifications of smooth
forms with smooth sections of $`\Lambda^1(T)\cdot M` and of $`\Lambda^0(T)\cdot M \oplus \Lambda^+`
conjugate $`\delta_0` on forms to $`\delta_t` at $`t = 0` on the section spaces of the model
$`\mathbb{R}^n` ({name}`TauCeti.SeibergWitten.deformationHomotopyCoordSection`). -/
theorem deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv :
    deformationHomotopyCoordSection o J hJo 0 ∘ₗ
        (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1 :
          SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1 ≃ₗ[ℝ] Γ¹).toLinearMap =
      (deformationTargetSectionEquiv o :
          (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ≃ₗ[ℝ]
            Γ⁰⁺).toLinearMap ∘ₗ
        asdDeformationOperator o :=
  LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      deformationHomotopyCoordSection_apply, deformationHomotopySection_zero,
      asdDeformationSection_apply, SmoothBundleForm.toContMDiffSectionEquiv_apply,
      SmoothBundleForm.ofContMDiffSection_toContMDiffSection]

omit [T2Space M] [CompactSpace M] in
/-- *The determinant line of $`\delta_0` on smooth forms is that of $`\delta_0` on smooth sections*:
the identifications of smooth forms with smooth sections of $`\Lambda^1(T)\cdot M` and of
$`\Lambda^0(T)\cdot M \oplus \Lambda^+` conjugate $`\delta_0` on forms to $`\delta_t` at $`t = 0` on
the section spaces of the model $`\mathbb{R}^n`
({name}`TauCeti.SeibergWitten.deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv`),
so they identify the determinant lines ({name}`LinearMap.detLineCongr`). -/
def asdDeformationCoordSectionDetLineEquiv :
    (asdDeformationOperator o).detLine ≃ₗ[ℝ] (deformationHomotopyCoordSection o J hJo 0).detLine :=
  (asdDeformationOperator o).detLineCongr
    (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1 :
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1 ≃ₗ[ℝ] Γ¹)
    (deformationTargetSectionEquiv o :
      (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ≃ₗ[ℝ] Γ⁰⁺)
    (deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv o J hJo)

omit [T2Space M] [CompactSpace M] in
/-- {name}`TauCeti.SeibergWitten.asdDeformationCoordSectionDetLineEquiv` is the transport of
determinant lines along the identifications of smooth forms with smooth sections. -/
theorem asdDeformationCoordSectionDetLineEquiv_def :
    @Eq ((asdDeformationOperator o).detLine ≃ₗ[ℝ]
        (deformationHomotopyCoordSection o J hJo 0).detLine)
      (asdDeformationCoordSectionDetLineEquiv o J hJo)
      ((asdDeformationOperator o).detLineCongr
        (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1 :
          SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1 ≃ₗ[ℝ] Γ¹)
        (deformationTargetSectionEquiv o :
          (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ≃ₗ[ℝ] Γ⁰⁺)
        (deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv o J hJo)) :=
  (rfl)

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

/-! ### The canonical orientation on smooth sections through the regularity square -/

/-- *The canonical orientation of $`\delta_0` on smooth sections, read through the regularity
square*: the canonical orientation of the real Sobolev realization $`H^s \to H^{s - 1}` of
$`\delta_0` ({name}`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`), read on the
determinant line
$`\det (\ker \delta_0) \otimes (\det (\Gamma(\Lambda^0 \oplus \Lambda^+) / \delta_0 \Gamma(\Lambda^1)))^*`
of $`\delta_0` acting on smooth sections through the inclusions of smooth sections into the Sobolev
spaces ({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`). After unfolding
by {forward}`TauCeti.SeibergWitten.asdDeformationSmoothOrientation_def`, it is the unique
orientation that the identification of the square carries to the canonical orientation of the
realization
({name}`TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity`,
{name}`TauCeti.IsComplexLinearMap.eq_canonicalDetLineOrientationOfRegularity_iff`). It does not
depend on the Sobolev index
({forward}`TauCeti.SeibergWitten.asdDeformationSmoothOrientation_eq_asdDeformationSmoothOrientation`).
A specialized statement naming {name}`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`
exceeds the heartbeat limit, because the synthesized module structures of the Sobolev spaces differ
from the normed-space ones in its type. -/
def asdDeformationSmoothOrientation (s : ℝ) :
    Module.Ray ℝ (deformationHomotopyCoordSection o J hJo 0).detLine :=
  (isComplexLinearMap_deformationHomotopyRealSobolev_one o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ hφ hχφ s).canonicalDetLineOrientationOfRegularity
    (isFredholm_deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ 1 s)
    (isCompactOperator_deformationHomotopyRealSobolev_sub o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ 1 0 s)
    (deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace o J hJo he ψ τ ρ hρ b hb he' φ
      τ' χ hχ b' hb' hψ hρψ 0 s)
    (toSectionChartRealSobolevSpace_injective he ψ τ ρ hρ b hb hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ τ' χ hχ b' hb' hφ hχφ (s - 1))
    (denseRange_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1))
    (exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq o J hJo he ψ τ ρ
      hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ 0 s)

/-- {name}`TauCeti.SeibergWitten.asdDeformationSmoothOrientation` unfolds to the canonical
orientation of the realization of $`\delta_0` read through the regularity square of $`\delta_0` on
smooth sections ({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`). -/
theorem asdDeformationSmoothOrientation_def (s : ℝ) :
    asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      (isComplexLinearMap_deformationHomotopyRealSobolev_one o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ
          b' hb' hψ hρψ hφ hχφ s).canonicalDetLineOrientationOfRegularity
        (isFredholm_deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
          hρψ hφ hχφ 1 s)
        (isCompactOperator_deformationHomotopyRealSobolev_sub o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ
          b' hb' hψ hρψ 1 0 s)
        (deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace o J hJo he ψ τ ρ hρ b hb he'
          φ τ' χ hχ b' hb' hψ hρψ 0 s)
        (toSectionChartRealSobolevSpace_injective he ψ τ ρ hρ b hb hψ hρψ s)
        (toSectionChartRealSobolevSpace_injective he' φ τ' χ hχ b' hb' hφ hχφ (s - 1))
        (denseRange_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1))
        (exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq o J hJo he ψ
          τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ 0 s) :=
  (rfl)

/-- The canonical orientation of $`\delta_0` on smooth sections does not change from the Sobolev
index {lean}`s` to a larger index {lean}`u`: the inclusions $`H^u \subseteq H^s` and
$`H^{u - 1} \subseteq H^{s - 1}` form a regularity square between the realizations of the whole path
$`\delta_t`, intertwining $`J_1` and $`J'`. -/
private theorem asdDeformationSmoothOrientation_eq_of_le {s u : ℝ} (hsu : s ≤ u) :
    asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
        u := by
  -- The inclusions of real Sobolev spaces between the two orders form the regularity square
  -- between the levels. Along the segment from `δ_ω` to `δ₀` the operators are the realizations of
  -- `δ_(1 - r)` (`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_one_sub`), which have
  -- elliptic regularity across the orders.
  rw [asdDeformationSmoothOrientation_def, asdDeformationSmoothOrientation_def]
  exact IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_of_comp _ _ _
    (isComplexLinearMap_deformationHomotopyRealSobolev_one o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ hφ hχφ u)
    (isFredholm_deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ 1 u)
    (isCompactOperator_deformationHomotopyRealSobolev_sub o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ 1 0 u)
    (deformationHomotopyRealSobolev_sectionChartRealSobolevInclusion o J hJo he ψ τ ρ hρ b hb he' φ
      τ' χ hχ b' hb' hψ hρψ 1 hsu)
    (deformationHomotopyRealSobolev_sectionChartRealSobolevInclusion o J hJo he ψ τ ρ hρ b hb he' φ
      τ' χ hχ b' hb' hψ hρψ 0 hsu)
    (sectionChartRealSobolevInclusion_injective he ψ τ ρ hρ b hb hsu)
    (sectionChartRealSobolevInclusion_injective he' φ τ' χ hχ b' hb' _)
    (denseRange_sectionChartRealSobolevInclusion he' φ τ' χ hχ b' hb' _)
    (fun r _ x y h ↦
      exists_sectionChartRealSobolevInclusion_eq_of_deformationHomotopyRealSobolev_eq o J hJo he ψ τ
        ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ (1 - r) hsu x y
        (by rwa [deformationHomotopyRealSobolev_one_sub]))
    (fun x ↦ (sectionChartRealSobolevComplexStructure_sectionChartRealSobolevInclusion he ψ τ ρ hρ b
      hb _ J.covectorSectionComplexStructure.square_neg hψ hρψ hsu x).symm)
    (fun y ↦ (sectionChartRealSobolevComplexStructure_sectionChartRealSobolevInclusion he' φ τ' χ hχ
      b' hb' _ (deformationTargetSectionComplexStructure o J hJo).square_neg hφ hχφ
      (by linarith : s - 1 ≤ u - 1) y).symm)
    (deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace o J hJo he ψ τ ρ hρ b hb he' φ τ'
      χ hχ b' hb' hψ hρψ 0 u)
    (toSectionChartRealSobolevSpace_injective he ψ τ ρ hρ b hb hψ hρψ u)
    (toSectionChartRealSobolevSpace_injective he' φ τ' χ hχ b' hb' hφ hχφ (u - 1))
    (denseRange_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (u - 1))
    (exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq o J hJo he ψ τ ρ
      hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ 0 u)
    (sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb hsu)
    (sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' _)
    (denseRange_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1))

/-- *The canonical orientation of $`\delta_0` on smooth sections does not depend on the Sobolev
index.* Reading the canonical orientation of the real Sobolev realization $`H^s \to H^{s - 1}` of
$`\delta_0` ({name}`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`) on the determinant
line of $`\delta_0` acting on smooth sections gives the same orientation for every pair of indices
{lean}`s` and {lean}`u`. -/
theorem asdDeformationSmoothOrientation_eq_asdDeformationSmoothOrientation (s u : ℝ) :
    asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
        u := by
  rcases le_total s u with hsu | hus
  · exact asdDeformationSmoothOrientation_eq_of_le o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
      hρψ hφ hχφ hsu
  · exact (asdDeformationSmoothOrientation_eq_of_le o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
      hρψ hφ hχφ hus).symm

/-! ### The canonical orientation on smooth forms and $`h_{\mathrm{can}}` -/

/-- *The canonical orientation of $`\delta_0` on smooth forms*: the canonical orientation of the
real Sobolev realization $`H^s \to H^{s - 1}` of $`\delta_0`
({name}`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`), read on the determinant line of
$`\delta_0` on smooth sections through the regularity square of the realization
({name}`TauCeti.SeibergWitten.asdDeformationSmoothOrientation`) and carried to that of $`\delta_0`
on smooth forms ({name}`TauCeti.SeibergWitten.asdDeformationCoordSectionDetLineEquiv`). It does not
depend on the Sobolev index {lean}`s` (
{forward}`asdDeformationFormCanonicalOrientation_eq_asdDeformationFormCanonicalOrientation`); its
independence of the chart, trivialization, basis and cutoff data of the Sobolev spaces, which makes
it Taubes's canonical orientation of $`\delta_0`, is not proved here. -/
def asdDeformationFormCanonicalOrientation (s : ℝ) :
    Module.Ray ℝ (asdDeformationOperator o).detLine :=
  Module.Ray.map (asdDeformationCoordSectionDetLineEquiv o J hJo).symm
    (asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s)

/-- The canonical orientation of $`\delta_0` on smooth forms is the canonical orientation on smooth
sections, carried to smooth forms. -/
theorem asdDeformationFormCanonicalOrientation_def (s : ℝ) :
    asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
        hχφ s =
      Module.Ray.map (asdDeformationCoordSectionDetLineEquiv o J hJo).symm
        (asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
          s) :=
  (rfl)

/-- *The canonical orientation of $`\delta_0` on smooth forms does not depend on the Sobolev index.*
-/
theorem asdDeformationFormCanonicalOrientation_eq_asdDeformationFormCanonicalOrientation
    (s u : ℝ) :
    asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
        hχφ s =
      asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
        hχφ u := by
  rw [asdDeformationFormCanonicalOrientation_def, asdDeformationFormCanonicalOrientation_def,
    asdDeformationSmoothOrientation_eq_asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he'
      φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s u]

/-- *The canonical homology orientation $`h_{\mathrm{can}}`*: the canonical orientation of the
determinant line of $`\delta_0`
({name}`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`), the complex orientation of
the complex-linear part $`\delta_{\omega}` transported along the straight path to $`\delta_0`, read
as an orientation of $`\det H^1(M) \otimes (\det (H^0(M) \times H^+))^*` through the Hodge
decomposition ({name}`TauCeti.SeibergWitten.asdDeformationDeRhamDetLineEquiv`). It does not depend
on the Sobolev index {lean}`s`
({forward}`TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_canonicalHomologyOrientation`); its
independence of the chart, trivialization, basis and cutoff data of the Sobolev spaces, on which the
identification with Taubes's $`h_{\mathrm{can}}` also rests, is not proved here. -/
def canonicalHomologyOrientation (s : ℝ) :
    Module.Ray ℝ (TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) ⊗[ℝ]
      Dual ℝ (TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺))) :=
  Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
    (asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ s)

/-- $`h_{\mathrm{can}}` is the canonical orientation of $`\delta_0` on smooth forms, read in de Rham
cohomology.
-/
theorem canonicalHomologyOrientation_def (s : ℝ) :
    canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
        (asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
          hρψ hφ hχφ s) :=
  (rfl)

/-- *$`h_{\mathrm{can}}` does not depend on the Sobolev index.* The canonical homology orientation
read from the realizations $`H^s \to H^{s - 1}` and $`H^u \to H^{u - 1}` of $`\delta_0` is the same
orientation of $`\det H^1(M) \otimes (\det (H^0(M) \times H^+))^*`, for every pair of indices
{lean}`s` and {lean}`u`. -/
theorem canonicalHomologyOrientation_eq_canonicalHomologyOrientation (s u : ℝ) :
    canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
        u := by
  rw [canonicalHomologyOrientation_def, canonicalHomologyOrientation_def,
    asdDeformationFormCanonicalOrientation_eq_asdDeformationFormCanonicalOrientation o J hJo he ψ τ
      ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s u]

/-- *$`h_{\mathrm{can}}` from a vector of the canonical orientation.* If a nonzero {lean}`z` in the
determinant line of $`\delta_0` on smooth forms spans the canonical orientation, then
$`h_{\mathrm{can}}` is the ray of its image in $`\det H^1(M) \otimes (\det (H^0(M) \times H^+))^*`.
-/
theorem canonicalHomologyOrientation_eq_rayOfNeZero (s : ℝ)
    {z : (asdDeformationOperator o).detLine} (hz : z ≠ 0)
    (hoz : rayOfNeZero ℝ z hz =
      asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
        hφ hχφ s) :
    canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      rayOfNeZero ℝ (asdDeformationDeRhamDetLineEquiv o z)
        ((LinearEquiv.map_ne_zero_iff _).2 hz) := by
  rw [canonicalHomologyOrientation_def, ← hoz, Module.Ray.map_apply]

/-- *$`h_{\mathrm{can}}` read through the Seiberg–Witten deformation operator.* Transport the
canonical orientation of $`\delta_0 = (-d^*, \sqrt{2} d^+)` on smooth forms to the determinant line
of $`T = (-2 d^*, d^+)` along the positive rescaling $`(f, \eta) \mapsto (2 f, \eta / \sqrt{2})` of
the target ({name}`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`), and read it in de Rham
cohomology through the Hodge decomposition of $`T`
({name}`TauCeti.SeibergWitten.abelianDeformationDeRhamDetLineEquiv`). The result is
$`h_{\mathrm{can}}`. -/
theorem canonicalHomologyOrientation_eq_map_abelianDeformationDeRhamDetLineEquiv (s : ℝ) :
    canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      Module.Ray.map (abelianDeformationDeRhamDetLineEquiv o)
        (Module.Ray.map (asdDeformationDetLineEquiv o)
          (asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
            hρψ hφ hχφ s)) := by
  rw [map_abelianDeformationDeRhamDetLineEquiv_map_asdDeformationDetLineEquiv,
    canonicalHomologyOrientation_def]

end SeibergWitten

end TauCeti
