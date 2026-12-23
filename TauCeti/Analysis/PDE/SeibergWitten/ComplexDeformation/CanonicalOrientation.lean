/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.RealRealization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical orientation of $`\delta_0` transported from $`\delta_{\omega}`

Let $`(M, g, o)` be a closed oriented Riemannian four-manifold with a compatible almost complex
structure $`J`. Taubes orients the determinant line of the Atiyah–Hitchin–Singer operator
$`\delta_0 = (-d^*, \sqrt{2} d^+) : \Omega^1 \to \Omega^0 \oplus \Omega^+` by transporting the
complex orientation of its complex-linear part $`\delta_{\omega}` along the straight path
$`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}`
({name}`TauCeti.SeibergWitten.deformationHomotopySection`). This file carries out that transport on
the real Sobolev spaces of the two bundles.

* *The complex structures.* The almost complex structure $`J_1` of one-forms and Taubes's structure
  $`J'` of $`\Omega^0 \oplus \Omega^+`, read on smooth sections
  ({name}`TauCeti.SmoothAlmostComplexStructure.covectorSectionComplexStructure`,
  {name}`TauCeti.SeibergWitten.deformationTargetSectionComplexStructure`), commute with
  multiplication by smooth functions, so they are differential operators of order $`0`, bundle maps
  ({name}`TauCeti.SeibergWitten.deformationTargetSectionComplexStructure_mem_differentialOperators_zero`
  for $`J'`), and the operator $`\delta_{\omega}` intertwines them
  ({name}`TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopySection_one`), all on sections
  for any model.
* *The realizations.* Every $`\delta_t` is elliptic of order $`1`, so its complexification extends
  to a Fredholm operator $`H^s \to H^{s - 1}` of the complexified bundles, which commutes with
  conjugation. Its restriction to the fixed points of conjugation is the real realization
  $`H^s(M; \Lambda^1 T^*M) \to H^{s - 1}(M; \Lambda^0 T^*M \oplus \Lambda^+)` of $`\delta_t`
  ({forward}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev`), a Fredholm operator
  ({forward}`TauCeti.SeibergWitten.isFredholm_deformationHomotopyRealSobolev`). Since
  $`\delta_t - \delta_t'` has order $`0`, two realizations differ by a compact operator
  ({forward}`TauCeti.SeibergWitten.isCompactOperator_deformationHomotopyRealSobolev_sub`), and the
  realization of $`\delta_{\omega}` is complex linear for the almost complex structures of $`J_1`
  and $`J'` on the real Sobolev spaces
  ({forward}`TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopyRealSobolev_one`).
* *The canonical orientation.* The determinant line of the realization of $`\delta_0` therefore
  carries the canonical orientation
  ({forward}`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`): the complex orientation of
  the realization of $`\delta_{\omega}`, transported along the segment of Fredholm operators from it
  to the realization of $`\delta_0`
  ({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`).
* *On smooth sections.* The kernel and cokernel of the realization of $`\delta_0` are those of
  $`\delta_0` acting on smooth sections, by elliptic regularity, so the determinant line of the
  realization {forward}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev` at $`t = 0` is
  identified with the determinant line
  $`\det(\ker \delta_0) \otimes (\det(\Gamma(\Lambda^0 \oplus \Lambda^+) / \delta_0 \Gamma(\Lambda^1)))^*`
  of $`\delta_0` on smooth sections
  ({forward}`TauCeti.SeibergWitten.asdDeformationRealSobolevDetLineEquiv`, from
  {name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv`), which involves no
  Sobolev space and does not depend on $`s`. Through a complement of the range of $`\delta_0` on
  smooth sections, such as the closed functions and closed self-dual forms representing
  $`H^0 \oplus H^+`, that line is in turn $`\det(\ker \delta_0) \otimes (\det(H^0 \oplus H^+))^*`
  ({name}`LinearMap.detLineEquivOfIsCompl`), the harmonic model on which the canonical orientation
  is intended to be compared with a homology orientation.
* *Across Sobolev orders.* For $`s \le u` the inclusions $`H^u \subseteq H^s` and
  $`H^{u - 1} \subseteq H^{s - 1}` commute with the realizations of every $`\delta_t`, and by
  elliptic regularity an element of $`H^s` that a realization maps into $`H^{u - 1}` lies in $`H^u`.
  The operators on the segment from the realization of $`\delta_{\omega}` to that of $`\delta_0` are
  realizations of $`\delta_t` themselves. These are the inputs for showing that the canonical
  orientation, read on smooth sections, does not depend on $`s`.

The path $`\delta_t` is read here on the section spaces of the model $`\mathbb{R}^n`
({forward}`TauCeti.SeibergWitten.deformationHomotopyCoordSection`), the spaces on which the Sobolev
spaces of sections are built.

## Main definitions

* {forward}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev`: the real Sobolev realization of
  $`\delta_t`.
* {forward}`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`: the canonical orientation of
  the realization of $`\delta_0`.
* {forward}`TauCeti.SeibergWitten.asdDeformationRealSobolevDetLineEquiv`: the determinant line of
  $`\delta_0` on smooth sections is that of its realization.

## Main results

* {forward}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace`,
  TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq)}`exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq`:
  the realizations of $`\delta_t` and $`\delta_t` on smooth sections form regularity squares.
* {forward}`TauCeti.SeibergWitten.isFredholm_deformationHomotopyRealSobolev`: the realizations are
  Fredholm.
* {forward}`TauCeti.SeibergWitten.isCompactOperator_deformationHomotopyRealSobolev_sub`: they differ
  by compact operators.
* {forward}`TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopyRealSobolev_one`: the
  realization of $`\delta_{\omega}` is complex linear.
* {forward}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_add_smul_sub`,
  {forward}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_one_sub`: the realizations of
  $`\delta_t` form a segment; in particular the segment from the realization of $`\delta_{\omega}`
  to that of $`\delta_0` consists of the realizations of $`\delta_t`.
* {forward}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_sectionChartRealSobolevInclusion`,
  TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.exists_sectionChartRealSobolevInclusion_eq_of_deformationHomotopyRealSobolev_eq)}`exists_sectionChartRealSobolevInclusion_eq_of_deformationHomotopyRealSobolev_eq`:
  the realizations of $`\delta_t` at two Sobolev orders and the inclusions form regularity squares.

## References

* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (orientations of determinant lines through
  the complex-linear part).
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

/-- The smooth sections of `Λ¹ T*M` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ¹" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
  fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯

/-- The smooth sections of `Λ⁰ T*M ⊕ Λ⁺` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ⁰⁺" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
  (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
  (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
    (fun x ↦ selfDualSubspace o x)⟯

/-! ### The path $`\delta_t` on sections of the model -/

/-- *$`\delta_t` on the smooth sections of a manifold modelled on $`\mathbb{R}^n`*: the operator
{name}`TauCeti.SeibergWitten.deformationHomotopySection`,
$`\Gamma(\Lambda^1(T)\cdot M) \to \Gamma(\Lambda^0(T)\cdot M \oplus \Lambda^+)`, with its domain and
target written for the model $`\mathbb{R}^n`, in which the Sobolev spaces of sections are built. -/
def deformationHomotopyCoordSection (t : ℝ) : Γ¹ →ₗ[ℝ] Γ⁰⁺ :=
  -- The fibre instances of `Trivial M ℝ x` that the type of `deformationHomotopySection` carries
  -- come along different instance paths from those of the Sobolev spaces of sections built on the
  -- model `ℝⁿ`, but they agree definitionally, so this restatement is accepted as is, and its apply
  -- lemma and the order, ellipticity and complex-linearity statements below are proved by the
  -- corresponding statements for `deformationHomotopySection`. Reading `δ_t` once here spares every
  -- Sobolev statement the `convert` between the two paths (compare the notes at the `convert`s of
  -- `ComplexDeformation/Index.lean`), which exceeds the heartbeat limit when repeated there.
  deformationHomotopySection o J hJo t

@[simp]
theorem deformationHomotopyCoordSection_apply (t : ℝ) (u : Γ¹) :
    deformationHomotopyCoordSection o J hJo t u = deformationHomotopySection o J hJo t u :=
  (rfl)

/-- $`\delta_t = \delta_0 + t (\delta_{\omega} - \delta_0)` on the smooth sections of the model. -/
theorem deformationHomotopyCoordSection_apply_eq_add_smul_sub (t : ℝ) (u : Γ¹) :
    deformationHomotopyCoordSection o J hJo t u =
      deformationHomotopyCoordSection o J hJo 0 u +
        t • (deformationHomotopyCoordSection o J hJo 1 u -
          deformationHomotopyCoordSection o J hJo 0 u) := by
  simp only [deformationHomotopyCoordSection_apply, deformationHomotopySection_apply,
    deformationHomotopy_eq_add_smul_sub, zero_smul, add_zero, one_smul, add_sub_cancel,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_smul, map_sub]

/-- *$`\delta_{\omega}` on sections is complex linear* for $`J_1` and $`J'`. -/
theorem isComplexLinearMap_deformationHomotopyCoordSection_one :
    IsComplexLinearMap J.covectorSectionComplexStructure
      (deformationTargetSectionComplexStructure o J hJo)
      (deformationHomotopyCoordSection o J hJo 1) :=
  isComplexLinearMap_deformationHomotopySection_one o J hJo

variable [T2Space M]

/-- The complexification of $`\delta_t` is a classical pseudodifferential operator of order $`1`. -/
theorem complexifyLinearMap_deformationHomotopyCoordSection_mem (t : ℝ) :
    complexifyLinearMap (deformationHomotopyCoordSection o J hJo t) ∈
      sectionClassicalPseudodifferentialOperators 1 :=
  complexifyLinearMap_deformationHomotopySection_mem_sectionClassicalPseudodifferentialOperators
    o J hJo t

/-- The complexification of $`\delta_t` is elliptic. -/
theorem isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopyCoordSection (t : ℝ) :
    IsSectionClassicalElliptic 1
      (complexifyLinearMap (deformationHomotopyCoordSection o J hJo t)) :=
  isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection o J hJo t

/-- The complexifications of two operators of the path $`\delta_t` differ by an operator of order
$`0`, since $`\delta_t' - \delta_t = (\delta_t' - \delta_0) - (\delta_t - \delta_0)` is a bundle
map. -/
theorem complexifyLinearMap_deformationHomotopyCoordSection_sub_mem (t t' : ℝ) :
    complexifyLinearMap (deformationHomotopyCoordSection o J hJo t') -
        complexifyLinearMap (deformationHomotopyCoordSection o J hJo t) ∈
      sectionClassicalPseudodifferentialOperators 0 := by
  have h : deformationHomotopyCoordSection o J hJo t' - deformationHomotopyCoordSection o J hJo t ∈
      differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ Γ¹ Γ⁰⁺ 0 := by
    have h := sub_mem (deformationHomotopySection_sub_mem_differentialOperators_zero o J hJo t')
      (deformationHomotopySection_sub_mem_differentialOperators_zero o J hJo t)
    rw [sub_sub_sub_cancel_right] at h
    exact h
  rw [← map_sub]
  exact complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators_zero h

/-! ### The realizations of $`\delta_t` on real Sobolev spaces -/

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

/-- *The real Sobolev realization of $`\delta_t`*,
$`H^s(M; \Lambda^1 T^*M) \to H^{s - 1}(M; \Lambda^0 T^*M \oplus \Lambda^+)`: the extension of the
complexification of $`\delta_t` to the Sobolev spaces of the complexified bundles, restricted to the
fixed points of conjugation ({name}`TauCeti.sectionChartRealSobolevExtension`). -/
def deformationHomotopyRealSobolev (t s : ℝ) :
    sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →L[ℝ]
      sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1) :=
  sectionChartRealSobolevExtension he ψ τ ρ hρ b he' φ τ' χ hχ b' hb hb'
    (complexifyLinearMap_conjEquiv (deformationHomotopyCoordSection o J hJo t))
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ (le_refl (s - 1)))

/-- The realization of $`\delta_t` is the real realization
{name}`TauCeti.sectionChartRealSobolevExtension` of the complexification of $`\delta_t`, for any
proofs {lean}`hP` and {lean}`hPext` of its two compatibility hypotheses (taken as binders, so that
the statement carries no proof term). -/
theorem deformationHomotopyRealSobolev_def (t s : ℝ) (hP : _) (hPext : _) :
    deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s =
      sectionChartRealSobolevExtension he ψ τ ρ hρ b he' φ τ' χ hχ b' hb hb'
        (P := complexifyLinearMap (deformationHomotopyCoordSection o J hJo t)) (s := s)
        (q := s - 1) hP hPext :=
  (rfl)

/-- The realization of $`\delta_t` acts as the extension of the complexification of $`\delta_t`. -/
@[simp]
theorem coe_deformationHomotopyRealSobolev_apply (t s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) :
    (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s x :
        sectionChartSobolevSpace he' φ (fun j ↦ (τ' j).complexification) χ hχ b' (s - 1)) =
      sectionChartSobolevExtension he ψ (fun i ↦ (τ i).complexification) ρ hρ b
        he' φ (fun j ↦ (τ' j).complexification) χ hχ b'
          (complexifyLinearMap (deformationHomotopyCoordSection o J hJo t)) s (s - 1) x :=
  coe_sectionChartRealSobolevExtension_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x

/-- *The realization of $`\delta_t` agrees with $`\delta_t` on smooth sections*
({name}`TauCeti.sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace`). -/
@[simp]
theorem deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace (t s : ℝ) (u : Γ¹) :
    deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s
        (toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb s u) =
      toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1)
        (deformationHomotopyCoordSection o J hJo t u) :=
  sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb he' φ τ' χ hχ
    b' hb' (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ s u

/-- *The realizations of $`\delta_t` form a segment*: for times {lean}`t₀`, {lean}`t₁` and
{lean}`t`, the realization of $`\delta_{t_0 + t (t_1 - t_0)}` is the corresponding affine
combination of the realizations of $`\delta_{t_0}` and $`\delta_{t_1}`, since $`\delta_t` is affine
in {lean}`t` and both sides are continuous and agree on the dense subspace of smooth sections. -/
theorem deformationHomotopyRealSobolev_add_smul_sub (t₀ t₁ t s : ℝ) :
    deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t₀ s +
        t • (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t₁
            s -
          deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t₀
            s) =
      deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
        (t₀ + t * (t₁ - t₀)) s :=
  DFunLike.coe_injective <| (denseRange_toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb s).equalizer
    (map_continuous _) (map_continuous _) <| funext fun u ↦ by
      simp only [Function.comp_apply, IsAddApply.add_apply, IsSMulApply.smul_apply,
        IsSubApply.sub_apply, deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace]
      rw [← LinearMap.map_sub, ← map_smul, ← map_add,
        deformationHomotopyCoordSection_apply_eq_add_smul_sub o J hJo t₀ u,
        deformationHomotopyCoordSection_apply_eq_add_smul_sub o J hJo t₁ u,
        deformationHomotopyCoordSection_apply_eq_add_smul_sub o J hJo (t₀ + t * (t₁ - t₀)) u]
      congr 1
      module

/-- *The segment from the realization of $`\delta_{\omega}` to that of $`\delta_0` is the path
$`\delta_t`*: the operator $`A + r(B - A)` between the realizations $`A` of $`\delta_{\omega}` and
$`B` of $`\delta_0` on $`H^s \to H^{s - 1}` is the realization of
$`\delta_{1 - r} = \delta_{\omega} + r (\delta_0 - \delta_{\omega})`. This is the segment along
which the canonical orientation is transported. -/
theorem deformationHomotopyRealSobolev_one_sub (r s : ℝ) :
    deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ (1 - r) s =
      deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ 1 s +
        r • (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ 0
            s -
          deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ 1
            s) := by
  rw [deformationHomotopyRealSobolev_add_smul_sub, show (1 : ℝ) + r * (0 - 1) = 1 - r by ring]

/-- *The realizations of $`\delta_t` commute with the inclusions* $`H^u \subseteq H^s` and
$`H^{u - 1} \subseteq H^{s - 1}` of real Sobolev spaces, for $`s \le u`. -/
theorem deformationHomotopyRealSobolev_sectionChartRealSobolevInclusion (t : ℝ) {s u : ℝ}
    (hsu : s ≤ u) (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb u) :
    deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s
        (sectionChartRealSobolevInclusion he ψ τ ρ hρ b hb hsu x) =
      sectionChartRealSobolevInclusion he' φ τ' χ hχ b' hb' (by linarith : s - 1 ≤ u - 1)
        (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t u
          x) :=
  sectionChartRealSobolevExtension_sectionChartRealSobolevInclusion he ψ τ ρ hρ b hb he' φ τ' χ hχ
    b' hb' (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ hsu
    (by linarith) le_rfl le_rfl x

variable [CompactSpace M]

include hφ hχφ in
/-- *The realization of $`\delta_t` is Fredholm* on a closed manifold, since $`\delta_t` is
elliptic. -/
theorem isFredholm_deformationHomotopyRealSobolev (t s : ℝ) :
    (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t
      s).IsFredholm :=
  isFredholm_sectionChartRealSobolevExtension _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopyCoordSection o J hJo t
      ).isFredholm_sectionChartSobolevExtension
      (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ hφ hχφ s)

include hφ hχφ in
/-- *Elliptic regularity for the realization of $`\delta_t`.* An element of
$`H^s(M; \Lambda^1 T^*M)` that the realization of $`\delta_t` maps to a smooth section of
$`\Lambda^0(T)\cdot M \oplus \Lambda^+` is a smooth section. -/
theorem exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq (t s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) (f : Γ⁰⁺)
    (h : deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s x =
      toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1) f) :
    ∃ u, toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb s u = x :=
  (isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopyCoordSection o J hJo
      t).exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ hφ hχφ s x f
      (Subtype.ext (by
        rw [coe_sectionChartRealSobolevExtension_apply,
          ← coe_deformationHomotopyRealSobolev_apply o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
            hψ hρψ, h]))

include hφ hχφ in
/-- *Elliptic regularity for the realizations of $`\delta_t` on the Sobolev scale.* For $`s \le u`,
an element of $`H^s(M; \Lambda^1 T^*M)` that the realization of $`\delta_t` maps into
$`H^{u - 1}(M; \Lambda^0 T^*M \oplus \Lambda^+) \subseteq H^{s - 1}(M; \Lambda^0 T^*M \oplus \Lambda^+)`
lies in $`H^u(M; \Lambda^1 T^*M)`. -/
theorem exists_sectionChartRealSobolevInclusion_eq_of_deformationHomotopyRealSobolev_eq (t : ℝ)
    {s u : ℝ} (hsu : s ≤ u) (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s)
    (y : sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (u - 1))
    (h : deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s x =
      sectionChartRealSobolevInclusion he' φ τ' χ hχ b' hb' (by linarith : s - 1 ≤ u - 1) y) :
    ∃ x', sectionChartRealSobolevInclusion he ψ τ ρ hρ b hb hsu x' = x :=
  (isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopyCoordSection o J hJo
      t).exists_sectionChartRealSobolevInclusion_eq he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ hφ hχφ hsu x y h

omit [CompactSpace M] in
/-- *The realizations of $`\delta_t` differ by compact operators*: $`\delta_t' - \delta_t` has order
$`0`, so the difference of the realizations $`H^s \to H^{s - 1}` factors through a compact
inclusion. -/
theorem isCompactOperator_deformationHomotopyRealSobolev_sub (t t' s : ℝ) :
    IsCompactOperator ⇑(deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
        hψ hρψ t' s -
      deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s) :=
  isCompactOperator_sectionChartRealSobolevExtension_sub he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t)
    (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t')
    (complexifyLinearMap_deformationHomotopyCoordSection_sub_mem o J hJo t t') zero_lt_one hψ hρψ
    (le_refl (s - 1))

/-- The almost complex structure of the real Sobolev space $`H^s(M; \Lambda^1 T^*M)` given by $`J_1`
({name}`TauCeti.sectionChartRealSobolevComplexStructure`). -/
abbrev covectorRealSobolevComplexStructure (s : ℝ) :
    AlmostComplexStructure (sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) :=
  sectionChartRealSobolevComplexStructure he ψ τ ρ hρ b hb
    (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators_zero
      J.covectorSectionComplexStructure_mem_differentialOperators_zero)
    J.covectorSectionComplexStructure.square_neg hψ hρψ s

/-- The almost complex structure of the real Sobolev space
$`H^q(M; \Lambda^0 T^*M \oplus \Lambda^+)` given by $`J'`
({name}`TauCeti.sectionChartRealSobolevComplexStructure`). -/
abbrev deformationTargetRealSobolevComplexStructure (q : ℝ) :
    AlmostComplexStructure (sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' q) :=
  sectionChartRealSobolevComplexStructure he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators_zero
      (deformationTargetSectionComplexStructure_mem_differentialOperators_zero o J hJo))
    (deformationTargetSectionComplexStructure o J hJo).square_neg hφ hχφ q

omit [CompactSpace M] in
/-- *The realization of $`\delta_{\omega}` is complex linear* for the almost complex structures of
$`J_1` and $`J'` on the real Sobolev spaces. -/
theorem isComplexLinearMap_deformationHomotopyRealSobolev_one (s : ℝ) :
    IsComplexLinearMap (covectorRealSobolevComplexStructure J he ψ τ ρ hρ b hb hψ hρψ s)
      (deformationTargetRealSobolevComplexStructure o J hJo he' φ τ' χ hχ b' hb' hφ hχφ (s - 1))
      (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ 1 s :
        _ →ₗ[ℝ] _) :=
  isComplexLinearMap_sectionChartRealSobolevExtension he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo 1) _ _ _ _
    (isComplexLinearMap_deformationHomotopyCoordSection_one o J hJo) hψ hρψ hφ hχφ
    (le_refl (s - 1))

/-! ### The canonical orientation of $`\delta_0` -/

/-- *The canonical orientation of $`\delta_0`* (Taubes): the complex orientation of the real Sobolev
realization $`H^s \to H^{s - 1}` of $`\delta_{\omega}`, for the almost complex structures of $`J_1`
and $`J'`, transported to the determinant line of the realization of $`\delta_0` along the segment
of Fredholm operators between them, which is the realization of the path $`\delta_t` run from
$`t = 1` to $`t = 0` ({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). -/
@[expose] def asdDeformationCanonicalOrientation (s : ℝ) :=
  (isComplexLinearMap_deformationHomotopyRealSobolev_one o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ hφ hχφ s).canonicalDetLineOrientation
    (isFredholm_deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ 1 s)
    (isCompactOperator_deformationHomotopyRealSobolev_sub o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ 1 0 s)

/-! ### The determinant line of $`\delta_0` on smooth sections -/

include hφ hχφ in
/-- *The determinant line of $`\delta_0` on smooth sections is that of its realization.* By elliptic
regularity the inclusion of smooth sections identifies the kernel and the cokernel of $`\delta_0`
acting on smooth sections with those of its real Sobolev realization $`H^s \to H^{s - 1}`
({name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv`), and so the
determinant line
$`\det(\ker \delta_0) \otimes (\det(\Gamma(\Lambda^0 T^*M \oplus \Lambda^+) / \delta_0 \Gamma(\Lambda^1 T^*M)))^*`
of $`\delta_0` with that of the realization: it is
{name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv` followed by the
identity of determinant lines ({name}`LinearMap.detLineCongrOfEq`) along
{name}`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_def`. Here $`\delta_0` on smooth
sections is $`\delta_t` at $`t = 0`, which is {name}`TauCeti.SeibergWitten.asdDeformationSection`
({name}`TauCeti.SeibergWitten.deformationHomotopySection_zero`). -/
@[expose] def asdDeformationRealSobolevDetLineEquiv (s : ℝ) :
    (deformationHomotopyCoordSection o J hJo 0).detLine ≃ₗ[ℝ]
      (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ 0 s :
        sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →ₗ[ℝ]
          sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1)).detLine :=
  ((isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopyCoordSection o J hJo
    0).sectionChartRealSobolevDetLineEquiv he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
      (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo 0) hψ hρψ hφ hχφ s).trans
    (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
      (deformationHomotopyRealSobolev_def o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ 0
        s (complexifyLinearMap_conjEquiv (deformationHomotopyCoordSection o J hJo 0))
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
          (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo 0) hψ hρψ
          (le_refl (s - 1)))).symm))

end SeibergWitten

end TauCeti
