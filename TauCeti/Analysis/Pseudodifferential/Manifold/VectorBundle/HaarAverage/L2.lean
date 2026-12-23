/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.MeasureTheory.Function.LpSection.Action
public import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Continuity
import TauCeti.MeasureTheory.Function.LpSection.Integral
import TauCeti.Topology.VectorBundle.IsometricAction.Continuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar averages of operators between bundles in $`L^2`

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n` with a finite measure $`\mu`, $`E` and
$`F` smooth complex vector bundles of finite rank over $`M`, $`F` with Hermitian fibres, and let a
compact group $`G`, which is a manifold, act on $`M` preserving $`\mu` and on $`F` by fibrewise
linear isometries $`\Psi g y` ({name}`TauCeti.IsometricBundleAction`), with its unitary
representation on $`L^2(F, \mu)` ({name}`TauCeti.IsometricBundleAction.lpSectionRepresentation`).
The Haar average of a classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` over $`G`
is a classical operator $`Q` of the same order
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Equivariant")}`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq`
in the namespace TauCeti), known only pointwise and weakly:

$`\varphi(Q(s)(x)) = \int \varphi(\Psi(g, x)(P(\sigma(g, s))(g^{-1} \cdot x)))\, d\nu(g)`

for every continuous linear functional $`\varphi` on the fibre $`F(x)`, where $`\sigma g` moves
smooth sections of $`E` by $`g^{-1}`. This file shows that on the vectors representing smooth
sections, $`Q` agrees with the Haar average of a bounded realization of $`P` between spaces of
sections. Averaging over a compact group with unitary representations does not move an operator
further from an intertwiner ({name}`ContRepresentation.norm_averageOperator_sub_le_of_isUnitary`).

* {forward (full := TauCeti.IsometricBundleAction.toLp_eq_integral_lpSectionRepresentation_of_forall_apply_eq_integral)}`toLp_eq_integral_lpSectionRepresentation_of_forall_apply_eq_integral`
  in the namespace {name}`TauCeti.IsometricBundleAction`: *the class of the Haar average is the
  average of the classes.* If $`(g, x) \mapsto u g x` is a jointly smooth family of sections of $`E`
  and $`q` is the weak pointwise average of the moved sections
  $`y \mapsto \Psi(g, y)(P(u(g))(g^{-1} \cdot y))`, then the class of $`q` in $`L^2(F, \mu)` is the
  Bochner integral of the classes $`\pi(g)(P(u(g)))`, for the representation $`\pi` of $`G` on
  $`L^2(F, \mu)`.
* {forward}`TauCeti.IsometricBundleAction.averageOperator_apply_eq_toLp_of_forall_apply_eq_integral`:
  *the realization of the Haar average is the average of the realization.* Let
  $`T : H \to L^2(F, \mu)` be a bounded operator on a normed space $`H` carrying a strongly
  continuous representation of $`G`, which acts as $`P` on a family $`\iota s` of vectors indexed by
  the smooth sections, $`T(\iota(s)) = [P(s)]`, compatibly with the moves of sections. Then the Haar
  average of $`T` ({name}`ContRepresentation.averageOperator`) acts as $`Q` on these vectors.

For instance $`H` can be the graph space of the realization in $`L^2` of an equivariant elliptic
operator $`D` of order $`m`, which is the Sobolev space $`H^m(M; E)` with an invariant Hilbert norm,
and $`T` the realization of an approximation $`P` of $`D`. The Haar average $`Q` of $`P` is a
classical equivariant operator, and its action on the vectors $`\iota s` is that of
$`\operatorname{averageOperator}(T)`. If moreover the representations on $`H` and on $`L^2(F, \mu)`
are unitary, the realization of $`D` is an intertwiner, and the vectors $`\iota s` are dense in
$`H`, then $`\operatorname{averageOperator}(T)` is the bounded extension of the action of $`Q`, and
the contraction lemma above shows that it is at least as close to the realization of $`D` in
operator norm as $`T`. This is how classical approximations of an equivariant operator are made
equivariant without losing their approximation property, as in the comparison of the product of two
equivariant elliptic operators with classical operators on the product.

The identification goes through the pointwise theory of averages of continuous families of sections
({name}`TauCeti.LpSection.eq_integral_of_forall_apply_eq_integral`). The family
$`(g, x) \mapsto P(u(g))(x)` is jointly continuous, since $`P` is continuous for the $`C^{\infty}`
topology
({name}`TauCeti.continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators`),
and so is the moved family $`(g, y) \mapsto \Psi(g, y)(P(u(g))(g^{-1} \cdot y))` for a continuous
action ({name}`TauCeti.IsometricBundleAction.continuous_totalSpaceMk_apply_apply`).

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  [IsManifold IG ∞ G] [CompactSpace G] [MeasurableSpace G] [Group G] [MulAction G M]
  (Ψ : IsometricBundleAction ℂ W F G) (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

namespace IsometricBundleAction

/-- *The class of a Haar average is the average of the classes.* Let a compact group {lean}`G`,
which is a manifold, act on a compact manifold preserving the finite measure {lean}`μ`, and on a
Hermitian bundle {lean}`F` by fibrewise linear isometries $`\Psi g y`, continuously: moving a
continuous section $`s` gives a jointly continuous family
$`(g, y) \mapsto \Psi g y (s (g^{-1} \cdot y))`. Let $`P : \Gamma(E) \to \Gamma(F)` be a classical
pseudodifferential operator and $`(g, x) \mapsto u g x` a jointly smooth family of sections of
{lean}`E`. If {lean}`q` is the weak pointwise average of the moved sections
$`y \mapsto \Psi(g, y)(P(u(g))(g^{-1} \cdot y))` for a finite measure {lean}`ν` on {lean}`G`,
$`\varphi(q(x)) = \int \varphi(\Psi(g, x)(P(u(g))(g^{-1} \cdot x)))\, d\nu(g)` for every continuous
linear functional $`\varphi` on $`F(x)`, then the class of {lean}`q` in $`L^2(F, \mu)` is the
Bochner integral $`\int \pi(g)[P(u(g))]\, d\nu(g)` for the representation $`\pi` of {lean}`G` on
$`L^2(F, \mu)`. -/
theorem toLp_eq_integral_lpSectionRepresentation_of_forall_apply_eq_integral
    [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcont : ∀ s : ∀ x, F x, Continuous (fun x ↦ TotalSpace.mk' W x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' W q.2 (Ψ q.1 q.2 (s (q.1⁻¹ • q.2))))
    {u : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun z : G × M ↦ TotalSpace.mk' V z.2 (u z.1 z.2))
    {q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hq : ∀ x (φ : F x →L[ℂ] ℂ), φ (q x) = ∫ g, φ (Ψ g x (P (u g) (g⁻¹ • x))) ∂ν) :
    ContMDiffSection.toLp 2 μ q =
      ∫ g, Ψ.lpSectionRepresentation hμG 2 g (ContMDiffSection.toLp 2 μ (P (u g))) ∂ν := by
  refine LpSection.eq_integral_of_forall_apply_eq_integral (I := 𝓘(ℝ, CoordinateSpace n)) ν
    (f := fun g x ↦ Ψ g x (P (u g) (g⁻¹ • x)))
    (Ψ.continuous_totalSpaceMk_apply_apply ℂ hcont (t := fun g ↦ P (u g))
      (continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators hP hu))
    (fun g ↦ ?_) (ContMDiffSection.coeFn_toLp 2 μ q) hq
  filter_upwards [Ψ.coeFn_lpSectionRepresentation hμG (p := 2) g _,
    (hμG g⁻¹).quasiMeasurePreserving.ae (ContMDiffSection.coeFn_toLp 2 μ (P (u g)))] with y h₁ h₂
  rw [h₁, h₂]

/-- *The realization of a Haar average is the average of the realization.* In the setting of
{name}`toLp_eq_integral_lpSectionRepresentation_of_forall_apply_eq_integral`, let {lean}`G` be a
topological group and $`\sigma g` move the smooth sections of {lean}`E`, jointly smoothly in $`g`
and the point. Let {lean}`H` be a normed space with a strongly continuous representation {lean}`κ`
of {lean}`G`, $`\iota s \in H` vectors indexed by the smooth sections of {lean}`E` with
$`\kappa(g^{-1})(\iota(s)) = \iota(\sigma(g, s))`, and $`T : H \to L^2(F, \mu)` a bounded operator
acting as {lean}`P` on them, $`T(\iota(s)) = [P(s)]`. If {lean}`Q` is the Haar average of {lean}`P`,
$`\varphi(Q(s)(x)) = \int \varphi(\Psi(g, x)(P(\sigma(g, s))(g^{-1} \cdot x)))\, d\nu(g)` for the
normalized Haar measure $`\nu` and every continuous linear functional $`\varphi` on $`F(x)`, then
the Haar average of {lean}`T` ({name}`ContRepresentation.averageOperator`) acts as {lean}`Q`: it
sends {lean}`ι s` to {lean}`[Q s]`. -/
theorem averageOperator_apply_eq_toLp_of_forall_apply_eq_integral [IsTopologicalGroup G]
    [BorelSpace G] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcont : ∀ s : ∀ x, F x, Continuous (fun x ↦ TotalSpace.mk' W x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' W q.2 (Ψ q.1 q.2 (s (q.1⁻¹ • q.2))))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (κ : ContRepresentation ℂ G H)
    (hκ : ∀ v, Continuous fun g ↦ κ g v)
    (T : H →L[ℂ] LpSection ℂ W F 2 μ) {ι : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → H}
    (hT : ∀ s, T (ι s) = ContMDiffSection.toLp 2 μ (P s))
    {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hσ : ∀ s, ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
      ∞ fun z : G × M ↦ TotalSpace.mk' V z.2 (σ z.1 s z.2))
    (hι : ∀ g s, κ g⁻¹ (ι s) = ι (σ g s))
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ),
      φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂haarProb G)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContRepresentation.averageOperator κ hκ (Ψ.lpSectionRepresentation hμG 2)
        (Ψ.continuous_lpSectionRepresentation_apply 𝓘(ℝ, CoordinateSpace n) hμG
          ENNReal.ofNat_ne_top hcont) T (ι s) =
      ContMDiffSection.toLp 2 μ (Q s) := by
  rw [ContRepresentation.averageOperator_apply,
    Ψ.toLp_eq_integral_lpSectionRepresentation_of_forall_apply_eq_integral hμG (haarProb G) hP
      hcont (hσ s) (hQ s),
    ← integral_inv_eq_self _ (haarProb G)]
  simp_rw [inv_inv, hι, hT]

end IsometricBundleAction

end TauCeti
