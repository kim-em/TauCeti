/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.MeasureTheory.Function.LpSection.StrongContinuity
public import TauCeti.RepresentationTheory.Compact.GFiniteDensity
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
public import TauCeti.Topology.VectorBundle.IsometricAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^p`-section representation of a group acting on a vector bundle

Let a group $`G` act on a space $`M`, and on a vector bundle $`E \to M` by linear isometries of the
fibres covering this action ({name}`TauCeti.IsometricBundleAction`), so that $`g` moves a section
$`s` of $`E` to the section $`y \mapsto \Phi g y (s (g^{-1} \cdot y))`. The fibre maps are
continuous in charts ({name}`TauCeti.IsContinuousBundleMap`), which makes moved sections measurable.

If the action of $`G` on $`M` preserves a measure $`\mu`, moving sections is a representation of
$`G` on the space $`L^p(E, \mu)` of $`L^p` sections, by linear isometries
({forward}`TauCeti.IsometricBundleAction.lpSectionRepresentation`):

$`(\pi g f)(y) = \Phi g y (f (g^{-1} \cdot y))` for almost every $`y`
({forward}`TauCeti.IsometricBundleAction.coeFn_lpSectionRepresentation`).

For $`p = 2`, with fibre inner products preserved by the action (an invariant Hermitian metric), it
is a unitary representation
({forward}`TauCeti.IsometricBundleAction.isUnitary_lpSectionRepresentation`). When $`G` is a
topological group acting continuously on a smooth bundle over a compact manifold, preserving a
finite measure, it is strongly continuous for $`p < \infty`
({forward}`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_apply`), by the strong
continuity of transport along continuous families of bundle maps
({name}`TauCeti.LpSection.continuous_compBundleMapₗᵢ_apply`). Then, for a compact group, the
$`G`-finite sections, whose orbits span finite-dimensional subspaces, are dense in $`L^p(E, \mu)`
for $`p < \infty`
({forward}`TauCeti.IsometricBundleAction.dense_gFiniteSubmodule_lpSectionRepresentation`) whenever
$`L^p(E, \mu)` is complete, as it is for finite-rank bundles with inner-product fibres
({name}`TauCeti.LpSection.instCompleteSpace`). For $`p = 2` this is the unitary action of a compact
group on the $`L^2` sections of an equivariant bundle used by Atiyah and Singer to define
equivariant indices.

On the trivial bundle $`M \times F`, with the action {name}`TauCeti.IsometricBundleAction.trivial`
through the trivial representation on the fibre, the $`L^p`-section representation is the $`L^p`
pullback (Koopman) representation $`f \mapsto f \circ (g^{-1} \cdot \cdot)`
({forward}`TauCeti.IsometricBundleAction.trivialEquiv_lpSectionRepresentation_trivial_one`).

An operator $`P : \Gamma(E) \to \Gamma(E')` on smooth sections commutes with the actions when it
sends moved sections to moved sections. Since the actions preserve the $`L^2` pairing of smooth
sections, a formal adjoint $`P'` of such a $`P`, for an invariant measure positive on open sets and
invariant Hermitian metrics, commutes with the actions as well
({forward}`TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`).

## Main definitions

* {forward}`TauCeti.IsometricBundleAction.lpSectionRepresentation`: the representation on $`L^p`
  sections.

## Main results

* {forward}`TauCeti.IsometricBundleAction.coeFn_lpSectionRepresentation`: the action on
  representatives.
* {forward}`TauCeti.IsometricBundleAction.lpSectionRepresentation_apply_toLp`: the action on the
  classes of smooth sections whose moved sections are smooth.
* {forward}`TauCeti.IsometricBundleAction.norm_lpSectionRepresentation_apply`: each $`\pi g` is an
  isometry, and {forward}`TauCeti.IsometricBundleAction.isUnitary_lpSectionRepresentation`: for
  $`p = 2` the representation is unitary.
* {forward}`TauCeti.IsometricBundleAction.mem_invariants_lpSectionRepresentation_iff`: the invariant
  vectors are the classes of almost everywhere invariant sections.
* {forward}`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation` and
  {forward}`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_apply`: joint and
  strong continuity.
* {forward}`TauCeti.IsometricBundleAction.dense_gFiniteSubmodule_lpSectionRepresentation`: density
  of the $`G`-finite sections for a compact group.
* {forward}`TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`: the formal adjoint of an
  equivariant operator on smooth sections is equivariant.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §2
  and §6 (the action of a compact group on the sections of an equivariant bundle).
* G. Segal, _Equivariant K-theory_, Publ. Math. IHÉS 34 (1968), §1 ($`G`-vector bundles).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped ENNReal Manifold ContDiff

namespace TauCeti

variable {𝕜 M F : Type*} [RCLike 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : Type*} [Group G] [MulAction G M]

namespace IsometricBundleAction

variable (Φ : IsometricBundleAction 𝕜 F E G)

/-! ### The representation on $`L^p` sections -/

section LpSection

variable [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [ContinuousFiberNorm F E] {μ : Measure M} (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- *The $`L^p`-section representation.* A measure-preserving action of {lean}`G` on $`(M, \mu)`,
lifted to an isometric action {lean}`Φ` on the vector bundle {lean}`E`, acts on $`L^p(E, \mu)` by
moving sections: $`(\pi g f)(y) = \Phi g y (f (g^{-1} \cdot y))`. Each $`\pi g` is the transport of
$`L^p` sections along the bundle map $`\Phi g` covering $`y \mapsto g^{-1} \cdot y`
({name}`TauCeti.LpSection.compBundleMapₗᵢ`). -/
def lpSectionRepresentation : ContRepresentation 𝕜 G (LpSection 𝕜 F E p μ) :=
  .ofMonoidHom
    { toFun g := (LpSection.compBundleMapₗᵢ p (hμ g⁻¹) (Φ g)
          (Φ.isContinuousBundleMap g)).toContinuousLinearMap
      map_one' := by
        refine ContinuousLinearMap.ext fun f ↦ LpSection.ext _ _ ?_
        filter_upwards [LpSection.coeFn_compBundleMapₗᵢ (hμ 1⁻¹) (Φ.isContinuousBundleMap 1) f]
          with y hy
        rw [LinearIsometry.coe_toContinuousLinearMap, hy, one_apply_eq_self]
        exact Φ.map_one f y
      map_mul' g h := by
        refine ContinuousLinearMap.ext fun f ↦ LpSection.ext _ _ ?_
        filter_upwards [
          LpSection.coeFn_compBundleMapₗᵢ (hμ (g * h)⁻¹) (Φ.isContinuousBundleMap (g * h)) f,
          LpSection.coeFn_compBundleMapₗᵢ (hμ g⁻¹) (Φ.isContinuousBundleMap g)
            (LpSection.compBundleMapₗᵢ p (hμ h⁻¹) (Φ h) (Φ.isContinuousBundleMap h) f),
          (hμ g⁻¹).quasiMeasurePreserving.ae
            (LpSection.coeFn_compBundleMapₗᵢ (hμ h⁻¹) (Φ.isContinuousBundleMap h) f)]
          with y h₁ h₂ h₃
        simp only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap]
        rw [h₁, h₂, h₃]
        exact Φ.map_mul g h f y }

variable {p}

/-- $`\pi g` is the transport of $`L^p` sections along the bundle map {lean}`Φ g`. -/
theorem lpSectionRepresentation_apply (g : G) (f : LpSection 𝕜 F E p μ) :
    Φ.lpSectionRepresentation hμ p g f =
      LpSection.compBundleMapₗᵢ p (hμ g⁻¹) (Φ g) (Φ.isContinuousBundleMap g) f :=
  (rfl)

/-- $`(\pi g f)(y) = \Phi g y (f (g^{-1} \cdot y))` for almost every $`y`. -/
theorem coeFn_lpSectionRepresentation (g : G) (f : LpSection 𝕜 F E p μ) :
    ∀ᵐ y ∂μ, Φ.lpSectionRepresentation hμ p g f y = Φ g y (f (g⁻¹ • y)) :=
  LpSection.coeFn_compBundleMapₗᵢ (hμ g⁻¹) (Φ.isContinuousBundleMap g) f

/-- Each $`\pi g` is an isometry. -/
@[simp]
theorem norm_lpSectionRepresentation_apply (g : G) (f : LpSection 𝕜 F E p μ) :
    ‖Φ.lpSectionRepresentation hμ p g f‖ = ‖f‖ :=
  (LpSection.compBundleMapₗᵢ p (hμ g⁻¹) (Φ g) (Φ.isContinuousBundleMap g)).norm_map f

/-- *The invariant sections.* A class $`f \in L^p(E, \mu)` is fixed by every $`\pi g` exactly when,
for every $`g`, the moved section $`y \mapsto \Phi g y (f (g^{-1} \cdot y))` agrees with {lean}`f`
almost everywhere. -/
theorem mem_invariants_lpSectionRepresentation_iff {f : LpSection 𝕜 F E p μ} :
    f ∈ (Φ.lpSectionRepresentation hμ p).invariants ↔
      ∀ g : G, ∀ᵐ y ∂μ, Φ g y (f (g⁻¹ • y)) = f y := by
  rw [ContRepresentation.mem_invariants]
  refine forall_congr' fun g ↦ ?_
  rw [LpSection.ext_iff]
  exact ⟨fun h ↦ (Φ.coeFn_lpSectionRepresentation hμ g f).mp (h.mono fun y h₁ h₂ ↦ h₂ ▸ h₁),
    fun h ↦ (Φ.coeFn_lpSectionRepresentation hμ g f).mp (h.mono fun y h₁ h₂ ↦ h₂.trans h₁)⟩

/-- *Unitarity.* For an action preserving the fibre inner products, an invariant Hermitian (or,
over $`\mathbb{R}`, Riemannian) metric, the $`L^2`-section representation is unitary. -/
theorem isUnitary_lpSectionRepresentation {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] (Φ : IsometricBundleAction 𝕜 F E G) :
    (Φ.lpSectionRepresentation hμ 2).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).2 (Φ.norm_lpSectionRepresentation_apply hμ)

/-- On a bundle of finite rank with an invariant Hermitian metric, the adjoint of $`\pi g` on
$`L^2(E, \mu)` is $`\pi g^{-1}`. -/
@[simp]
theorem star_lpSectionRepresentation {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
    (Φ : IsometricBundleAction 𝕜 F E G) (g : G) :
    star (Φ.lpSectionRepresentation hμ 2 g) = Φ.lpSectionRepresentation hμ 2 g⁻¹ :=
  (Φ.isUnitary_lpSectionRepresentation hμ).star_eq_inv g

/-- *The trivial bundle with the trivial fibre representation.* For the trivial bundle $`M \times F`
with {lean}`G` acting on the base only, the $`L^p`-section representation is the $`L^p` pullback
(Koopman) representation $`f \mapsto f \circ (g^{-1} \cdot \cdot)`, under the identification of
$`L^p` sections of $`M \times F` with {lean}`Lp F p μ`. -/
theorem trivialEquiv_lpSectionRepresentation_trivial_one (g : G)
    (f : LpSection 𝕜 F (Trivial M F) p μ) :
    LpSection.trivialEquiv 𝕜 p μ
        ((trivial M (1 : G →* F ≃ₗᵢ[𝕜] F)).lpSectionRepresentation hμ p g f) =
      lpKoopman 𝕜 F p μ hμ g (LpSection.trivialEquiv 𝕜 p μ f) := by
  refine Lp.ext ?_
  filter_upwards [LpSection.coeFn_trivialEquiv ((trivial M 1).lpSectionRepresentation hμ p g f),
    (trivial M 1).coeFn_lpSectionRepresentation hμ g f,
    coeFn_lpKoopman (𝕜 := 𝕜) (hμ := hμ) g (LpSection.trivialEquiv 𝕜 p μ f),
    (hμ g⁻¹).quasiMeasurePreserving.ae (LpSection.coeFn_trivialEquiv f)] with y h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, trivial_apply, MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq]
  exact h₄.symm

end LpSection

/-! ### Strong continuity -/

section Continuity

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [ChartedSpace HM M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [NormedSpace ℝ F] [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (E x)] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E I] [ContinuousFiberNorm F E]
  {μ : Measure M} [IsFiniteMeasure μ] (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [TopologicalSpace G] (Φ : IsometricBundleAction 𝕜 F E G)

include I in
/-- *Joint continuity of the $`L^p`-section representation.* Let {lean}`G` act on a smooth bundle
{lean}`E` over a compact manifold, preserving a finite measure, and suppose the action is continuous
on continuous sections: moving a continuous section $`s` gives a continuous family of vectors
$`(g, y) \mapsto \Phi g y (s (g^{-1} \cdot y))`. Then for $`p < \infty` the action
$`(f, g) \mapsto \pi g f` on $`L^p(E, \mu)` is jointly continuous. -/
theorem continuous_lpSectionRepresentation (hp : p ≠ ⊤)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    Continuous fun q : LpSection 𝕜 F E p μ × G ↦ Φ.lpSectionRepresentation hμ p q.2 q.1 :=
  LpSection.continuous_compBundleMapₗᵢ I (fun g ↦ hμ g⁻¹) Φ.isContinuousBundleMap hp hcont

include I in
/-- *Strong continuity of the $`L^p`-section representation.* Under the hypotheses of
{name}`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation`, every orbit
$`g \mapsto \pi g f` is continuous. -/
theorem continuous_lpSectionRepresentation_apply (hp : p ≠ ⊤)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2))))
    (f : LpSection 𝕜 F E p μ) : Continuous fun g ↦ Φ.lpSectionRepresentation hμ p g f :=
  LpSection.continuous_compBundleMapₗᵢ_apply I (fun g ↦ hμ g⁻¹) Φ.isContinuousBundleMap hp hcont f

include I in
/-- *Density of the {lean}`G`-finite sections.* For a compact group acting continuously on a smooth
bundle of finite rank over a compact manifold, preserving a finite measure, the sections whose
orbits span finite-dimensional subspaces are dense in $`L^p(E, \mu)` for $`p < \infty`. Completeness
of $`L^p(E, \mu)` is assumed; the instance {name}`TauCeti.LpSection.instCompleteSpace` supplies it
for finite-rank bundles whose fibres carry inner products, in particular for $`L^2` with a Hermitian
metric, but not for fibres that are merely normed as here. -/
theorem dense_gFiniteSubmodule_lpSectionRepresentation [IsTopologicalGroup G] [CompactSpace G]
    [CompleteSpace (LpSection 𝕜 F E p μ)] (hp : p ≠ ⊤)
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    Dense ((Φ.lpSectionRepresentation hμ p).toRepresentation.gFiniteSubmodule :
      Set (LpSection 𝕜 F E p μ)) :=
  ContRepresentation.dense_gFiniteSubmodule _
    (Φ.continuous_lpSectionRepresentation_apply I hμ hp hcont)

end Continuity

end IsometricBundleAction

end TauCeti

/-! ### Smooth sections -/

namespace TauCeti.IsometricBundleAction

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} {M F : Type*} [TopologicalSpace M] [ChartedSpace HB M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [VectorBundle ℂ F E] [ContinuousFiberNorm F E] {G : Type*} [Group G]
  [MulAction G M] (Φ : IsometricBundleAction ℂ F E G) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Moving smooth sections.* If moving a smooth section {lean}`u` by {lean}`g` gives a smooth
section {lean}`v`, $`v y = \Phi g y (u (g^{-1} \cdot y))`, then the $`L^p`-section representation
moves the class of {lean}`u` in $`L^p` to the class of {lean}`v`. -/
theorem lpSectionRepresentation_apply_toLp {g : G} {u v : Cₛ^∞⟮I; F, E⟯}
    (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) :
    Φ.lpSectionRepresentation hμ p g (ContMDiffSection.toLp p μ u) =
      ContMDiffSection.toLp p μ v := by
  refine LpSection.ext _ _ ?_
  filter_upwards [ContMDiffSection.coeFn_toLp p μ v,
    Φ.coeFn_lpSectionRepresentation hμ g (ContMDiffSection.toLp p μ u),
    (hμ g⁻¹).quasiMeasurePreserving.ae (ContMDiffSection.coeFn_toLp p μ u)] with y h₁ h₂ h₃
  rw [h₁, h₂, h₃, huv]

end TauCeti.IsometricBundleAction

/-! ### Formal adjoints of equivariant operators -/

namespace TauCeti.IsometricBundleAction

open scoped InnerProductSpace

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} {M F F' : Type*} [TopologicalSpace M]
  [ChartedSpace HB M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [ContMDiffVectorBundle ∞ F E I] [ContinuousFiberNorm F E]
  {E' : M → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℂ (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [VectorBundle ℂ F' E'] [ContinuousFiberNorm F' E']
  {G : Type*} [Group G] [MulAction G M] {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- *The formal adjoint of an equivariant operator is equivariant.* Let a group {lean}`G` act on a
compact manifold, preserving the measure {lean}`μ`, which is positive on nonempty open sets, and on
Hermitian bundles {lean}`E` and {lean}`E'` by fibrewise linear isometries {lean}`Φ` and {lean}`Ψ`,
the action of {lean}`G` on {lean}`E` mapping smooth sections to smooth sections. If
$`P : \Gamma(E) \to \Gamma(E')` commutes with the actions and {lean}`P'` is a formal adjoint of
{lean}`P` for {lean}`μ` and the Hermitian metrics, then {lean}`P'` commutes with the actions: if
{lean}`v y = Ψ g y (u (g⁻¹ • y))`, then {lean}`P' v y = Φ g y (P' u (g⁻¹ • y))`. Indeed the moved
sections pair with the moved sections as the original ones do, so both sides pair in the same way
with every smooth section of {lean}`E`. -/
theorem formalAdjoint_apply_eq (Φ : IsometricBundleAction ℂ F E G)
    (Ψ : IsometricBundleAction ℂ F' E' G) (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯} {P' : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮I; F, E⟯), ∃ v : Cₛ^∞⟮I; F, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮I; F, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    {g : G} {u v : Cₛ^∞⟮I; F', E'⟯} (huv : ∀ y, v y = Ψ g y (u (g⁻¹ • y))) (y : M) :
    P' v y = Φ g y (P' u (g⁻¹ • y)) := by
  obtain ⟨w, hw⟩ := hΦ g (P' u)
  rw [← hw]
  suffices h : ContMDiffSection.toLp 2 μ (P' v) = ContMDiffSection.toLp 2 μ w by
    rw [ContMDiffSection.toLp_injective 2 μ h]
  -- Both classes pair in the same way with the class of every smooth section `s` of `E`.
  refine (ContMDiffSection.denseRange_toLp (I := I) (E := E) 2 μ ENNReal.ofNat_ne_top
    ).eq_of_inner_right ℂ fun s ↦ ?_
  obtain ⟨s', hs'⟩ := hΦ g⁻¹ s
  calc ⟪ContMDiffSection.toLp 2 μ s, ContMDiffSection.toLp 2 μ (P' v)⟫_ℂ
      = ⟪ContMDiffSection.toLp 2 μ (P s), Ψ.lpSectionRepresentation hμ 2 g
          (ContMDiffSection.toLp 2 μ u)⟫_ℂ := by
        rw [Ψ.lpSectionRepresentation_apply_toLp hμ huv, ContMDiffSection.inner_toLp,
          ContMDiffSection.inner_toLp, hPP']
    _ = ⟪ContMDiffSection.toLp 2 μ s', ContMDiffSection.toLp 2 μ (P' u)⟫_ℂ := by
        rw [(Ψ.isUnitary_lpSectionRepresentation hμ).inner_map_right,
          Ψ.lpSectionRepresentation_apply_toLp hμ (hPG g⁻¹ s s' hs'),
          ContMDiffSection.inner_toLp, ContMDiffSection.inner_toLp, hPP']
    _ = ⟪ContMDiffSection.toLp 2 μ s, ContMDiffSection.toLp 2 μ w⟫_ℂ := by
        rw [← Φ.lpSectionRepresentation_apply_toLp hμ hs',
          ← (Φ.isUnitary_lpSectionRepresentation hμ).inner_map_right,
          Φ.lpSectionRepresentation_apply_toLp hμ hw]

end TauCeti.IsometricBundleAction
