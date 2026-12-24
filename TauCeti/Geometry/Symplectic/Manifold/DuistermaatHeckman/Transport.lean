/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Descent
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.LevelTransport
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman variation of reduced classes over a segment of regular values

Let a compact Lie group $`G` act smoothly on a σ-compact boundaryless manifold $`M`, preserving a
closed two-form $`\sigma`, with moment map $`\mu : M \to \mathfrak{g}^*` for the fundamental vector
fields, $`\iota_{\xi_M} \sigma = d \mu_{\xi}`, which is $`G`-invariant, as for a torus, and proper.
Let the segment $`[c_0, c_1]` of $`\mathfrak{g}^*` lie in an open set of values over which every
point is a regular point of $`\mu`, such as a chamber of regular values. The levels
$`L_0 = \mu^{-1}(c_0)` and $`L_1 = \mu^{-1}(c_1)` are then embedded submanifolds on which $`G` acts;
when it acts freely, the reduced spaces $`B_i = L_i / G` are manifolds carrying the reduced forms
$`\omega_i`, with $`\pi_i^* \omega_i = \iota_i^* \sigma` for the orbit projections $`\pi_i` and the
inclusions $`\iota_i`.

This file identifies the two reduced spaces and compares the two reduced classes. The equivariant
transport of levels along the segment
({name}`TauCeti.Manifold.exists_equivariant_diffeomorph_levels`, read for the moment map in
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_levels`) gives a
$`G`-equivariant diffeomorphism $`e : L_0 \simeq L_1` and a smooth equivariant homotopy
$`\Phi : L_0 \times [0, 1] \to M` from $`\iota_0` to $`\iota_1 \circ e` along which $`\mu` moves
linearly, $`\mu (\Phi (z, t)) = c_0 + t (c_1 - c_0)`. The diffeomorphism $`e` descends to a
diffeomorphism $`\Psi : B_0 \simeq B_1` of the reduced spaces
({name}`ProperSMul.orbitRelQuotientDiffeomorph`), and the homotopy $`\Phi` is the level homotopy of
the Duistermaat–Heckman variation of reduced forms
({name}`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm`). Hence,
for a connection form $`A` of the principal bundle $`L_0 \to B_0` with curvature $`F_A`, and when
$`c_1 - c_0` is fixed by the coadjoint action, as for every value of a torus,

$`\Psi^* [\omega_1] = [\omega_0] + [\langle c_1 - c_0, F_A\rangle]`

in the de Rham cohomology of $`B_0`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`).
This is the variation $`[\omega_{c_1}] = [\omega_{c_0}] + \langle c_1 - c_0, [F]\rangle` of
Duistermaat and Heckman, read through the identification $`\Psi` of the reduced spaces, with the
sign of the conventions $`\iota_{\xi_M} \sigma = d \mu_{\xi}` and $`A(\xi_P) = -\xi` on the
fundamental vector fields of the left action.

The moment map is read in the continuous dual $`\operatorname{StrongDual}(\mathbb{R}, E)` of the Lie
algebra, where properness and regularity make sense, through
{name}`LinearMap.toContinuousLinearMap`. Neither nondegeneracy of $`\sigma` nor compactness of $`M`
is used, and the levels may carry any manifold structures for which their inclusions are smooth
embeddings, such as the regular-level atlases
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Submanifold")}`TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_deRhamCohomology_map_eq_add_of_isConnectionForm`:
  the reduced spaces over the ends of a segment of regular values are diffeomorphic, by a
  diffeomorphism induced by an equivariant diffeomorphism of the levels, and it pulls the reduced
  class at $`c_1` back to the reduced class at $`c_0` plus the curvature class
  $`\langle c_1 - c_0, [F_A]\rangle`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

noncomputable section

open Set ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M] [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {U : Set (StrongDual ℝ E)} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  [ChartedSpace H' {x : M // μ x = c₀}] [IsManifold I' ∞ {x : M // μ x = c₀}]
  [MulAction G {x : M // μ x = c₀}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₀}]
  [ProperSMul G {x : M // μ x = c₀}] [IsCancelSMul G {x : M // μ x = c₀}]
  [ChartedSpace H' {x : M // μ x = c₁}] [IsManifold I' ∞ {x : M // μ x = c₁}]
  [MulAction G {x : M // μ x = c₁}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₁}]
  [ProperSMul G {x : M // μ x = c₁}] [IsCancelSMul G {x : M // μ x = c₁}]
  {A : letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₀}
    letI := orbitRelFiberBundle I G I' {x : M // μ x = c₀}
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I')
      (M := {x : M // μ x = c₀})
    SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I)
      (ManifoldTotalSpace G (orbitRelFiber G {x : M // μ x = c₀})) E 1}
  {β : E →L[ℝ] E →L[ℝ] E}

/-- *The Duistermaat–Heckman variation over a segment of regular values.* Let a compact Lie group
{lean}`G` act smoothly on a σ-compact boundaryless manifold {lean}`M`, preserving a closed two-form
{lean}`σ`, with a {lean}`G`-invariant moment map {lean}`μ` for the fundamental vector fields which
is proper when read in the continuous dual $`\mathfrak{g}^*`. Let the segment $`[c_0, c_1]` lie in
an open set {lean}`U` of values over which every point is a regular point of {lean}`μ`, and let
{lean}`G` act freely on the levels $`L_i = \mu^{-1}(c_i)`, which carry manifold structures for which
their inclusions are equivariant smooth embeddings.

Then there is a {lean}`G`-equivariant diffeomorphism $`e : L_0 \simeq L_1` such that a smooth
equivariant homotopy $`\Phi : L_0 \times [0, 1] \to M` through the levels,
$`\mu (\Phi (z, t)) = c_0 + t (c_1 - c_0)`, joins the inclusion of $`L_0` to the inclusion of $`L_1`
composed with $`e`, and such that the diffeomorphism $`\Psi : L_0 / G \simeq L_1 / G` of reduced
spaces induced by $`e` satisfies the following. Let $`\omega_i` be the reduced forms, with
$`\pi_i^* \omega_i = \iota_i^* \sigma` for the orbit projections $`\pi_i` and the inclusions
$`\iota_i`, let {lean}`A` be a connection form of the principal bundle $`L_0 \to L_0 / G`, and let
{lean}`F` be the two-form on $`L_0 / G` whose pullback is the pairing
$`\langle c_1 - c_0, F_A\rangle` with the curvature of {lean}`A`. If $`c_1 - c_0` is fixed by the
coadjoint action, as for every value of a torus, then $`\Psi^* [\omega_1] = [\omega_0] + [F]`. -/
theorem exists_deRhamCohomology_map_eq_add_of_isConnectionForm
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
    (hA : letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₀}
      letI := orbitRelFiberBundle I G I' {x : M // μ x = c₀}
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I')
        (M := {x : M // μ x = c₀})
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    ∃ (e : {x : M // μ x = c₀} ≃ₘ⟮I', I'⟯ {x : M // μ x = c₁})
      (he : ∀ (g : G) z, e (g • z) = g • e z),
      (∃ Φ : {x : M // μ x = c₀} × Icc (0 : ℝ) 1 → M, ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
        (∀ z, Φ (z, 0) = z) ∧ (∀ z, Φ (z, 1) = e z) ∧
        (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
        ∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧
      letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₀}
      letI := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₁}
      ∀ {ω₀ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E')
          (MulAction.orbitRel.Quotient G {x : M // μ x = c₀}) ℝ 2}
        {ω₁ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E')
          (MulAction.orbitRel.Quotient G {x : M // μ x = c₁}) ℝ 2}
        (hω₀ : ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
        (hω₁ : ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
        (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀}))
            (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₀})) ω₀ =
          SmoothForm.mpullback Subtype.val h₀.contMDiff σ →
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₁}))
            (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₁})) ω₁ =
          SmoothForm.mpullback Subtype.val h₁.contMDiff σ →
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀}))
            (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₀})) F =
          SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
            (gaugeCurvature β (orbitConnectionForm A)) →
        deRhamCohomology.map (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he)
            (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he).contMDiff 2
            (deRhamCohomology.mk _ 2 ⟨ω₁, hω₁⟩) =
          deRhamCohomology.mk _ 2 ⟨ω₀, hω₀⟩ + deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  obtain ⟨e, Φ, hΦ, hΦ0, hΦ1, hΦμ', hΦG, he⟩ :=
    h.exists_equivariant_diffeomorph_levels hμG hμp hU hreg hseg h₀ h₁ hG₀ hG₁
  refine ⟨e, he, ⟨Φ, hΦ, hΦ0, hΦ1, hΦμ', hΦG⟩, ?_⟩
  let _ := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₀}
  let _ := orbitRelQuotientChartedSpace I G I' {x : M // μ x = c₁}
  intro ω₀ F ω₁ hω₀ hω₁ hFc h₀σ h₁σ hF
  set Ψ := orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he
  have hπ₀ := contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₀})
  have hπ₁ := contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := {x : M // μ x = c₁})
  -- The end slices of `Φ` are the inclusion of `L₀` and the inclusion of `L₁` after `e`, so the
  -- reduced forms at `c₀` and, transported by `Ψ`, at `c₁` are the descents of their pullbacks.
  have hslice₀ : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀})) hπ₀
      ω₀ = SmoothForm.mpullback (fun z ↦ Φ (z, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const))
      σ := by
    rw [h₀σ]
    exact SmoothForm.mpullback_congr _ _ (funext fun z ↦ (hΦ0 z).symm) σ
  have hslice₁ : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀})) hπ₀
      (closedForms.mpullback Ψ Ψ.contMDiff 2 ⟨ω₁, hω₁⟩).val =
        SmoothForm.mpullback (fun z ↦ Φ (z, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const))
          σ := by
    have hcomp : Ψ ∘ Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₀}) =
        Quotient.mk (MulAction.orbitRel G {x : M // μ x = c₁}) ∘ e :=
      funext fun z ↦ orbitRelQuotientDiffeomorph_mk I I le_rfl (MulEquiv.refl G) e he z
    rw [closedForms.coe_mpullback, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (hπ₁.comp e.contMDiff) hcomp,
      ← SmoothForm.mpullback_mpullback _ _ e.contMDiff hπ₁, h₁σ, SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ (funext fun z ↦ (hΦ1 z).symm) σ
  rw [deRhamCohomology.map_mk]
  exact deRhamCohomology_mk_eq_add_of_isConnectionForm h hσ hσinv hΦ hΦμ' hΦG hA hβ hc hω₀
    (closedForms.mpullback Ψ Ψ.contMDiff 2 ⟨ω₁, hω₁⟩).property hFc hslice₀ hslice₁ hF

end IsMomentMap

end SmoothTwoForm

end TauCeti
