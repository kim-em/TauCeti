/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Descent
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LevelFlow
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman variation on the reduced spaces

Let a compact Lie group $`G` act smoothly on a manifold $`M` with a closed $`G`-invariant two-form
$`\sigma` and a moment map $`\mu : M \to \mathfrak{g}^*` for the fundamental vector fields,
$`\iota_{\xi_M} \sigma = d \mu_{\xi}`, as for a Hamiltonian torus action. Suppose that $`\mu` is
proper, read in a basis of $`\mathfrak{g}` (as on a compact manifold), and let
$`c_0, c_1 \in \mathfrak{g}^*` be joined by a segment of regular values. By
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy` (in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LevelFlow`), any $`G`-equivariant
embedded presentations $`i_0 : P_0 \to M` and $`i_1 : P_1 \to M` of the levels $`\mu^{-1}(c_0)` and
$`\mu^{-1}(c_1)`, such as the regular levels themselves
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy)}`exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), are identified by a
$`G`-equivariant diffeomorphism $`e : P_0 \simeq P_1` through a smooth $`G`-equivariant homotopy
$`\Phi` from $`i_0` to $`i_1 \circ e` along which $`\mu` moves linearly from $`c_0` to $`c_1`. This
file compares the reduced forms along it.

When $`G` acts freely and properly on $`P_0` and $`P_1`, the equivariant diffeomorphism $`e`
descends to a diffeomorphism $`\Theta : P_0 / G \simeq P_1 / G` of reduced spaces
({name}`ProperSMul.orbitRelQuotientDiffeomorph`). On the regular levels, $`G` acts properly when it
acts properly on $`M`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_levelMulAction`), and freely when it
acts freely on $`M` over the segment
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_levelMulAction`). Let $`\omega_0`
and $`\omega_1` be the reduced forms, characterized by $`\pi_0^* \omega_0 = i_0^* \sigma` and
$`\pi_1^* \omega_1 = i_1^* \sigma` for the orbit projections, and let $`F` be the two-form on
$`P_0 / G` with $`\pi_0^* F = \langle c_1 - c_0, F_A \rangle`, the pairing with the curvature of a
connection form $`A` of the principal bundle $`P_0 \to P_0 / G`. Then the *Duistermaat–Heckman
variation* holds on the actual reduced spaces:

$`\Theta^* [\omega_1] = [\omega_0] + [F]`

({forward}`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`). It
is {name}`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm` for the
homotopy $`\Phi`, whose end slices pull $`\sigma` back to the forms $`\pi_0^* \omega_0` and
$`\pi_0^* \Theta^* \omega_1`, since $`\Theta \circ \pi_0 = \pi_1 \circ e`.

The sign is that of the convention $`\iota_{\xi_M} \sigma = d \mu_{\xi}` and of the connection
$`A_P(\xi_P) = -\xi`, as in
{module}`TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedClass`. Nondegeneracy of
$`\sigma` is not used.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`: the
  Duistermaat–Heckman variation of the reduced classes along the induced diffeomorphism of reduced
  spaces.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Theorem 30.8).
-/

public section

open Set Function ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}

namespace IsMomentMap

/-! ### The Duistermaat–Heckman variation on the reduced spaces -/

section ReducedSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [IsManifold I' ∞ P₀] [MulAction G P₀]
  [ContMDiffSMul I I' ∞ G P₀] [ProperSMul G P₀] [IsCancelSMul G P₀]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [IsManifold I' ∞ P₁] [MulAction G P₁]
  [ContMDiffSMul I I' ∞ G P₁] [ProperSMul G P₁] [IsCancelSMul G P₁]
  {A : letI := orbitRelQuotientChartedSpace I G I' P₀
    letI := orbitRelFiberBundle I G I' P₀
    haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P₀)
    SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G P₀))
      E 1} {β : E →L[ℝ] E →L[ℝ] E}

/-- *The Duistermaat–Heckman variation on the reduced spaces.* Let {lean}`G` act freely and properly
on {lean}`P₀` and {lean}`P₁`, let $`i_0 : P_0 \to M` and $`i_1 : P_1 \to M` be smooth, and let
$`e : P_0 \simeq P_1` be a {lean}`G`-equivariant diffeomorphism such that {lean}`i₀` and
$`i_1 \circ e` are joined by a smooth {lean}`G`-equivariant homotopy
$`\Phi : P_0 \times [0, 1] \to M` along which {lean}`μ` moves linearly from {lean}`c₀` to
{lean}`c₁`, as given by
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy` for two levels
over a segment of regular values. Let $`\Theta : P_0 / G \simeq P_1 / G` be the induced
diffeomorphism of orbit spaces, let {lean}`ω₀` and {lean}`ω₁` be the closed two-forms with
$`\pi_0^* \omega_0 = i_0^* \sigma` and $`\pi_1^* \omega_1 = i_1^* \sigma`, the reduced forms, and
let {lean}`F` be the closed two-form on $`P_0 / G` with
$`\pi_0^* F = \langle c_1 - c_0, F_A \rangle` for a connection form {lean}`A` of $`P_0 \to P_0 / G`,
where $`c_1 - c_0` is fixed by the coadjoint action. Then $`\Theta^* [\omega_1] = [\omega_0] + [F]`.
-/
theorem equivOfDiffeomorph_mk_eq_add_of_isConnectionForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    {i₀ : P₀ → M} {i₁ : P₁ → M} (hi₀ : ContMDiff I' J ∞ i₀) (hi₁ : ContMDiff I' J ∞ i₁)
    (e : P₀ ≃ₘ⟮I', I'⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    {Φ : P₀ × Icc (0 : ℝ) 1 → M} (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) (hΦ₀ : ∀ p, Φ (p, 0) = i₀ p)
    (hΦ₁ : ∀ p, Φ (p, 1) = i₁ (e p))
    (hA : letI := orbitRelQuotientChartedSpace I G I' P₀
      letI := orbitRelFiberBundle I G I' P₀
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P₀)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    letI := orbitRelQuotientChartedSpace I G I' P₀
    letI := orbitRelQuotientChartedSpace I G I' P₁
    ∀ {ω₀ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₀) ℝ 2}
      {ω₁ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P₁) ℝ 2}
      (hω₀ : ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hω₁ : ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) ω₀ =
        SmoothForm.mpullback i₀ hi₀ σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₁))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₁)) ω₁ =
        SmoothForm.mpullback i₁ hi₁ σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P₀))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
          (gaugeCurvature β (orbitConnectionForm A)) →
      deRhamCohomology.equivOfDiffeomorph
          (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he) 2
          (deRhamCohomology.mk _ 2 ⟨ω₁, hω₁⟩) =
        deRhamCohomology.mk _ 2 ⟨ω₀, hω₀⟩ + deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P₀
  let _ := orbitRelQuotientChartedSpace I G I' P₁
  intro ω₀ F ω₁ hω₀ hω₁ hFc h₀ h₁ hF
  set Θ := orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he
  have hπ₀ := contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₀)
  have hπ₁ := contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P₁)
  -- `Θ ∘ π₀ = π₁ ∘ e`, so `π₀^* Θ^* ω₁ = e^* i₁^* σ`, the pullback of `σ` along the end slice
  -- `Φ (·, 1)`.
  have hΘ : Θ ∘ Quotient.mk _ = Quotient.mk _ ∘ e :=
    funext fun p ↦ orbitRelQuotientDiffeomorph_mk I I le_rfl (MulEquiv.refl G) e he p
  have hΦ₀' : (fun p ↦ Φ (p, 0)) = i₀ := funext hΦ₀
  have hΦ₁' : (fun p ↦ Φ (p, 1)) = i₁ ∘ e := funext hΦ₁
  rw [deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.map_mk]
  refine deRhamCohomology_mk_eq_add_of_isConnectionForm h hσ hσinv hΦ hΦμ hΦG hA hβ hc hω₀
    (closedForms.mpullback Θ Θ.contMDiff 2 ⟨ω₁, hω₁⟩).property hFc ?_ ?_ hF
  · rw [h₀]
    exact SmoothForm.mpullback_congr _ _ hΦ₀'.symm σ
  · rw [closedForms.coe_mpullback, SmoothForm.mpullback_mpullback_of_comp_eq hπ₀ Θ.contMDiff
      e.contMDiff hπ₁ hΘ, h₁, SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ hΦ₁'.symm σ

end ReducedSpace

end IsMomentMap

end SmoothTwoForm

end TauCeti
