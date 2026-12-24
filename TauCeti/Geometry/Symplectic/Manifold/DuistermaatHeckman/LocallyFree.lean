/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Coadjoint
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.BasicForm
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.LevelTransport
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman variation for locally free reduction

Let a compact Lie group $`G` act smoothly on a σ-compact boundaryless manifold $`M`, preserving a
closed two-form $`\sigma`, with a $`G`-invariant proper moment map $`\mu : M \to \mathfrak{g}^*` for
the fundamental vector fields, $`\iota_{\xi_M} \sigma = d \mu_{\xi}`. Let the segment $`[c_0, c_1]`
of $`\mathfrak{g}^*` lie in an open set of values over which every point is a regular point of
$`\mu`, such as a chamber of regular values. Where $`\sigma` is nondegenerate, a regular point of
$`\mu` is exactly a point with trivial isotropy algebra
({name}`TauCeti.SmoothTwoForm.IsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff`), so $`G`
acts locally freely, but possibly not freely, on the levels $`L_i = \mu^{-1}(c_i)`. The reduced
spaces $`L_i / G` are then orbifolds, and their forms are the basic forms on the levels: the forms
that are $`G`-invariant and vanish on every fundamental vector field.

This file proves the Duistermaat–Heckman variation in this setting, on the levels.

* *Connection forms.* A level $`L` of regular values on which $`\sigma` is nondegenerate carries a
  $`\mathfrak{g}`-valued one-form $`A` with $`A(\xi_L) = -\xi` and
  $`(g \cdot {-})^* A = \operatorname{Ad}(g) \circ A`
  ({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree.Connection")}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap` and the module
  {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree.Connection`), a
  connection form for the principal right action $`z \cdot g = g^{-1} \cdot z` in the convention
  $`A(\xi^{\mathrm{right}}) = \xi`. It is the connection form of a $`G`-invariant metric
  ({name (scope := "TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Connection")}`Bundle.ContMDiffRiemannianMetric.locallyFreeConnectionForm`).
* *The variation.* The equivariant transport of levels along the segment
  ({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_levels`) gives a
  $`G`-equivariant diffeomorphism $`e : L_0 \simeq L_1`, joined to the inclusion of $`L_0` by an
  equivariant homotopy through the levels. If $`c_1 - c_0` is fixed by the coadjoint action, as for
  every value of a torus, then for every such $`A` on $`L_0`

  $`e^* (\iota_1^* \sigma) = \iota_0^* \sigma + \langle c_1 - c_0, d A\rangle + d \beta`

  for a basic one-form $`\beta` on $`L_0`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ`).

The forms $`e^* (\iota_1^* \sigma)`, $`\iota_0^* \sigma` and $`\langle c_1 - c_0, d A\rangle` are
basic too, since $`\mu` is constant on the levels and $`c_1 - c_0` is coadjoint-fixed, so this is
the variation $`[\omega_{c_1}] = [\omega_{c_0}] + \langle c_1 - c_0, [F_A]\rangle` of the reduced
classes in the cohomology of basic forms on $`L_0`, transported by $`e`. For a torus $`F_A = d A` is
the curvature of $`A`. When $`G` acts freely the basic forms are the pullbacks of the forms on the
reduced space, and this is the variation of
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Transport")}`TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`.
The sign is that of the conventions $`\iota_{\xi_M} \sigma = d \mu_{\xi}` and $`A(\xi_L) = -\xi`.
Neither compactness of $`M` nor nondegeneracy of $`\sigma` is used for the variation; nondegeneracy
only enters the existence of $`A`.

## Main results

The result is in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ)}`exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ`:
  the Duistermaat–Heckman variation
  $`e^* (\iota_1^* \sigma) = \iota_0^* \sigma + \langle c_1 - c_0, d A\rangle + d \beta` on the
  levels, with $`\beta` basic.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M] [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {U : Set (StrongDual ℝ E)} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  [ChartedSpace H' {x : M // μ x = c₀}] [IsManifold I' ∞ {x : M // μ x = c₀}]
  [MulAction G {x : M // μ x = c₀}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₀}]
  [ChartedSpace H' {x : M // μ x = c₁}] [IsManifold I' ∞ {x : M // μ x = c₁}]
  [MulAction G {x : M // μ x = c₁}]

/-- *The Duistermaat–Heckman variation for locally free reduction.* Let a compact Lie group
{lean}`G` act smoothly on a σ-compact boundaryless manifold {lean}`M`, preserving a closed two-form
{lean}`σ`, with a {lean}`G`-invariant moment map {lean}`μ` for the fundamental vector fields which
is proper when read in the continuous dual $`\mathfrak{g}^*`. Let the segment $`[c_0, c_1]` lie in
an open set {lean}`U` of values over which every point is a regular point of {lean}`μ`, and let the
levels $`L_i = \mu^{-1}(c_i)` carry manifold structures for which their inclusions $`\iota_i` are
equivariant smooth embeddings. Suppose $`c_1 - c_0` is fixed by the coadjoint action, as for every
value of a torus. The action on the levels need not be free.

Then there is a {lean}`G`-equivariant diffeomorphism $`e : L_0 \simeq L_1`, joined to the inclusion
of $`L_0` by a smooth equivariant homotopy $`\Phi : L_0 \times [0, 1] \to M` through the levels,
$`\mu (\Phi (z, t)) = c_0 + t (c_1 - c_0)`, such that for every $`\mathfrak{g}`-valued one-form $`A`
on $`L_0` with $`(g \cdot {-})^* A = \operatorname{Ad}(g) \circ A` and $`A(\xi_{L_0}) = -\xi`,

$`e^* (\iota_1^* \sigma) = \iota_0^* \sigma + \langle c_1 - c_0, d A\rangle + d \beta`

for a basic one-form $`\beta` on $`L_0`: one that is {lean}`G`-invariant and vanishes on every
fundamental vector field. -/
theorem exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (hU : IsOpen U)
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      IsRegularPoint J 𝓘(ℝ, StrongDual ℝ E)
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) x)
    (hseg : segment ℝ (LinearMap.toContinuousLinearMap c₀ : StrongDual ℝ E)
      (LinearMap.toContinuousLinearMap c₁) ⊆ U)
    (h₀ : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c₀} → M))
    (h₁ : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c₁} → M))
    (hG₀ : ∀ (g : G) (z : {x : M // μ x = c₀}),
      ((g • z : {x : M // μ x = c₀}) : M) = g • (z : M))
    (hG₁ : ∀ (g : G) (z : {x : M // μ x = c₁}),
      ((g • z : {x : M // μ x = c₁}) : M) = g • (z : M))
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    ∃ (e : {x : M // μ x = c₀} ≃ₘ⟮I', I'⟯ {x : M // μ x = c₁})
      (_ : ∀ (g : G) z, e (g • z) = g • e z),
      (∃ Φ : {x : M // μ x = c₀} × Icc (0 : ℝ) 1 → M, ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
        (∀ z, Φ (z, 0) = z) ∧ (∀ z, Φ (z, 1) = e z) ∧
        (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
        ∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧
      ∀ A : SmoothForm I' {x : M // μ x = c₀} E 1,
        (∀ g : G, SmoothForm.mpullback (fun z : {x : M // μ x = c₀} ↦ g • z)
            (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
          SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A) →
        (∀ (z : {x : M // μ x = c₀}) (ξ : GroupLieAlgebra I G),
          A.val z ![fundamentalVectorField I' ξ z] = -ξ) →
        ∃ β : SmoothForm I' {x : M // μ x = c₀} ℝ 1,
          (∀ g : G, SmoothForm.mpullback (fun z : {x : M // μ x = c₀} ↦ g • z)
            (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) β = β) ∧
          (∀ (z : {x : M // μ x = c₀}) (ξ : GroupLieAlgebra I G),
            β.val z ![fundamentalVectorField I' ξ z] = 0) ∧
          SmoothForm.mpullback e e.contMDiff (SmoothForm.mpullback Subtype.val h₁.contMDiff σ) =
            SmoothForm.mpullback Subtype.val h₀.contMDiff σ +
              SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
                (mextDerivₗ I' 1 A) + mextDerivₗ I' 1 β := by
  obtain ⟨e, Φ, hΦ, hΦ0, hΦ1, hΦμ', hΦG, he⟩ :=
    h.exists_equivariant_diffeomorph_levels hμG hμp hU hreg hseg h₀ h₁ hG₀ hG₁
  refine ⟨e, he, ⟨Φ, hΦ, hΦ0, hΦ1, hΦμ', hΦG⟩, fun A hAinv hA ↦ ?_⟩
  -- The pairing `α = ⟨c₁ - c₀, A⟩` is invariant, since `c₁ - c₀` is coadjoint-fixed, and pairs
  -- `ξ_{L₀}` with `-(c₁ - c₀)(ξ)`.
  obtain ⟨β, hβinv, hβ, hΦβ⟩ := h.exists_mpullback_eq_add_mextDerivₗ_add_mextDerivₗ hσ hσinv hΦ
    hΦμ' hΦG (fun g ↦ Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq (hAinv g) (hc g))
    fun z ξ ↦ Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg (hA z ξ) (c₁ - c₀)
  refine ⟨β, hβinv, hβ, ?_⟩
  -- The end slices of `Φ` are `ι₀` and `ι₁ ∘ e`, and `d ⟨c₁ - c₀, A⟩ = ⟨c₁ - c₀, d A⟩`.
  have hslice₁ : SmoothForm.mpullback e e.contMDiff
      (SmoothForm.mpullback Subtype.val h₁.contMDiff σ) =
        SmoothForm.mpullback (fun z ↦ Φ (z, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const))
          σ := by
    rw [SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ (funext fun z ↦ (hΦ1 z).symm) σ
  have hslice₀ : SmoothForm.mpullback Subtype.val h₀.contMDiff σ =
      SmoothForm.mpullback (fun z ↦ Φ (z, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ :=
    SmoothForm.mpullback_congr _ _ (funext fun z ↦ (hΦ0 z).symm) σ
  rw [hslice₁, hslice₀, hΦβ, SmoothForm.mextDerivₗ_mapCoeff]

end IsMomentMap

end SmoothTwoForm

end TauCeti
