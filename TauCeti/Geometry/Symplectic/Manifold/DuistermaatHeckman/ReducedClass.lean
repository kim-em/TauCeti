/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.BasicForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman variation of reduced classes

Let a Lie group $`G` act smoothly on a manifold $`M` preserving a closed two-form $`\sigma`, with
moment map $`\mu : M \to \mathfrak{g}^*` for the fundamental vector fields,
$`\iota_{\xi_M} \sigma = d \mu_{\xi}`. Let $`G` also act freely and properly on a boundaryless
manifold $`P`, and let $`\Phi : P \times [0, 1] \to M` be a smooth $`G`-equivariant homotopy along
which $`\mu` moves linearly from $`c_0` to $`c_1`,

$`\mu (\Phi (p, t)) = c_0 + t (c_1 - c_0)`,  $`\Phi (g \cdot p, t) = g \cdot \Phi (p, t)`.

In the Duistermaat–Heckman setting, $`P` is the level $`\mu^{-1}(c_0)` of a free action and $`\Phi`
moves it equivariantly through the levels $`\mu^{-1}(c_0 + t (c_1 - c_0))`, so that the orbit space
$`B = P / G` models the reduced spaces at all these values. The reduced forms $`\omega_0` and
$`\omega_1` read on $`B` are the two-forms with $`\pi^* \omega_i = \Phi_i^* \sigma` for the orbit
projection $`\pi : P \to B` and the end slices $`\Phi_i = \Phi (\cdot, i)`.

This file proves that they differ by a curvature term and an exact form. Let $`\alpha` be a
$`G`-invariant one-form on $`P` with $`\alpha(\xi_P) = -(c_1 - c_0)(\xi)` on every fundamental
vector field, and let $`F` be the two-form on $`B` with $`\pi^* F = d \alpha`, which exists and is
closed ({name}`ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`). Then

$`\omega_1 = \omega_0 + F + d \gamma`

for a one-form $`\gamma` on $`B`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ`), so in de Rham
cohomology $`[\omega_1] = [\omega_0] + [F]`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add`). The proof compares two
invariant one-forms on $`P` taking the same constant values on the fundamental vector fields:
$`\alpha`, and the homotopy operator $`\eta = h(\Phi^* \sigma)`, which is $`G`-invariant because
$`\Phi` is equivariant and $`\sigma` is invariant, takes the value
$`\eta(\xi_P) = -(c_1 - c_0)(\xi)`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`) and satisfies
$`d \eta = \pi^* (\omega_1 - \omega_0)`
({name}`TauCeti.SmoothForm.mpullback_sub_eq_mextDeriv_homotopyOperator`), as collected in
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mextDerivₗ`. Their difference
$`\eta - \alpha` is basic, so it descends to a one-form $`\gamma` on $`B`, and $`d \gamma` is the
difference of the two descended exterior derivatives
({name}`ProperSMul.exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ`).

The one-form $`\alpha` comes from a connection. For a connection form $`A` of the principal bundle
of orbits $`P \to B`, read on $`P` as $`A_P` with $`A_P(\xi_P) = -\xi`
({name}`ProperSMul.orbitConnectionForm`), and a value $`c_1 - c_0` fixed by the coadjoint action, as
for every value of a torus, the pairing $`\alpha = \langle c_1 - c_0, A_P\rangle` is such a
one-form, and $`d \alpha` is the pairing $`\langle c_1 - c_0, F_A\rangle` with the curvature of
$`A_P`. Hence

$`\omega_1 = \omega_0 + \langle c_1 - c_0, F_A\rangle + d \gamma`,
$`[\omega_1] = [\omega_0] + [\langle c_1 - c_0, F_A\rangle]`

({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ_of_isConnectionForm`,
{forward}`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm`). This
is the Duistermaat–Heckman variation
$`[\omega_{c_1}] = [\omega_{c_0}] + \langle c_1 - c_0, [F]\rangle` of the reduced symplectic
classes. The sign is that of the convention $`\iota_{\xi_M} \sigma = d \mu_{\xi}` for the left
action and of the connection $`A_P(\xi_P) = -\xi`, which is $`A(\xi^{\mathrm{right}}) = \xi` for the
principal right action $`p \cdot g = g^{-1} \cdot p`. Neither nondegeneracy of $`\sigma` nor
compactness of $`P` is used, and the identification of the levels with $`P` through $`\Phi` is a
hypothesis.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ`:
  $`\omega_1 = \omega_0 + F + d \gamma` for the descended exterior derivative $`F` of an invariant
  one-form with $`\alpha(\xi_P) = -(c_1 - c_0)(\xi)`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add`:
  $`[\omega_1] = [\omega_0] + [F]`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ_of_isConnectionForm`,
  {forward}`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm`: the
  same with $`F` the descended curvature pairing $`\langle c_1 - c_0, F_A\rangle` of a connection
  form.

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
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P] [ProperSMul G P] [IsCancelSMul G P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {Φ : P × Icc (0 : ℝ) 1 → M} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- *The Duistermaat–Heckman variation of reduced forms.* Let {lean}`σ` be a closed
{lean}`G`-invariant two-form on {lean}`M` with moment map {lean}`μ` for the fundamental vector
fields, let {lean}`G` act freely and properly on {lean}`P`, and let $`\Phi : P \times [0, 1] \to M`
be a smooth {lean}`G`-equivariant homotopy along which {lean}`μ` moves linearly from {lean}`c₀` to
{lean}`c₁`. Let {lean}`ω₀` and {lean}`ω₁` be two-forms on the orbit space $`P / G` whose pullbacks
along the orbit projection $`\pi` are the pullbacks of {lean}`σ` along the end slices of {lean}`Φ`,
and let {lean}`F` be the two-form on $`P / G` with $`\pi^* F = d \alpha` for a {lean}`G`-invariant
one-form {lean}`α` on {lean}`P` pairing every fundamental vector field $`\xi_P` with
$`-(c_1 - c_0)(\xi)`. Then $`\omega_1 = \omega_0 + F + d \gamma` for a one-form $`\gamma` on
$`P / G`. -/
theorem exists_eq_add_add_mextDerivₗ
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = -(c₁ - c₀) ξ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ω₀ ω₁ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₀ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₁ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F = mextDerivₗ I' 1 α →
      ∃ γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 1,
        ω₁ = ω₀ + F + mextDerivₗ _ 1 γ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ω₀ ω₁ F h₀ h₁ hF
  -- The invariant one-form `η = h (Φ^* σ)`, which pairs `ξ_P` with `-(c₁ - c₀)(ξ)`, like `α`.
  obtain ⟨η, hηinv, hη, hΦη⟩ := h.exists_mpullback_eq_add_mextDerivₗ hσ hσinv hΦ hΦμ hΦG
  -- `d η = π^* (ω₁ - ω₀)`, by the homotopy formula.
  have hdη : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
      (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) (ω₁ - ω₀) =
        mextDerivₗ I' 1 η := by
    rw [map_sub, h₀, h₁, hΦη, add_sub_cancel_left]
  -- `η - α` descends to `γ`, and `ω₁ - ω₀ = F + d γ`.
  obtain ⟨γ, -, hγ⟩ := exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ hαinv hηinv
    (fun p ξ ↦ (hα p ξ).trans (LinearMap.neg_apply _ _).symm)
    (fun p ξ ↦ (hη p ξ).trans (LinearMap.neg_apply (c₁ - c₀) ξ).symm) hF hdη
  exact ⟨γ, by rw [add_assoc, ← hγ, add_sub_cancel]⟩

/-- *The Duistermaat–Heckman variation of reduced classes.* In the setting of
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ`, the de Rham classes of the
reduced forms on $`P / G` satisfy $`[\omega_1] = [\omega_0] + [F]`. -/
theorem deRhamCohomology_mk_eq_add
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = -(c₁ - c₀) ξ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ω₀ ω₁ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2}
      (hω₀ : ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hω₁ : ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₀ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₁ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F = mextDerivₗ I' 1 α →
      deRhamCohomology.mk _ 2 ⟨ω₁, hω₁⟩ =
        deRhamCohomology.mk _ 2 ⟨ω₀, hω₀⟩ + deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ω₀ ω₁ F hω₀ hω₁ hFc h₀ h₁ hF
  obtain ⟨γ, hγ⟩ := exists_eq_add_add_mextDerivₗ h hσ hσinv hΦ hΦμ hΦG hαinv hα h₀ h₁ hF
  -- The difference of the two sides is the class of the exact form `d γ`.
  rw [← map_add]
  exact deRhamCohomology.mk_eq_mk_of_eq_add_mextDerivₗ _ γ hγ

section ConnectionForm

variable {A : letI := orbitRelQuotientChartedSpace I G I' P
  letI := orbitRelFiberBundle I G I' P
  haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
  SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G P))
    E 1} {β : E →L[ℝ] E →L[ℝ] E}

/-- *The Duistermaat–Heckman variation by the curvature of a connection.* In the setting of
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ`, let {lean}`A` be a
connection form of the principal bundle of orbits $`P \to P / G`, read on {lean}`P` as $`A_P`, and
suppose $`c_1 - c_0` is fixed by the coadjoint action, as for every value of a torus. If {lean}`F`
is the two-form on $`P / G` whose pullback is the pairing $`\langle c_1 - c_0, F_A\rangle` of
$`c_1 - c_0` with the curvature of $`A_P`, then $`\omega_1 = \omega_0 + F + d \gamma` for a one-form
$`\gamma` on $`P / G`. -/
theorem exists_eq_add_add_mextDerivₗ_of_isConnectionForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t))
    (hA : letI := orbitRelQuotientChartedSpace I G I' P
      letI := orbitRelFiberBundle I G I' P
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ω₀ ω₁ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₀ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₁ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
          (gaugeCurvature β (orbitConnectionForm A)) →
      ∃ γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 1,
        ω₁ = ω₀ + F + mextDerivₗ _ 1 γ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ω₀ ω₁ F h₀ h₁ hF
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hc] at hF
  -- The pairing `⟨c₁ - c₀, A_P⟩` is invariant and pairs `ξ_P` with `-(c₁ - c₀)(ξ)`.
  exact exists_eq_add_add_mextDerivₗ h hσ hσinv hΦ hΦμ hΦG
    (fun g ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA (hc g))
    (mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA (c₁ - c₀)) h₀ h₁ hF

/-- *The Duistermaat–Heckman variation of reduced classes by the curvature of a connection.* In the
setting of
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_eq_add_add_mextDerivₗ_of_isConnectionForm`, the de
Rham classes of the reduced forms satisfy $`[\omega_1] = [\omega_0] + [F]`, where {lean}`F` descends
the curvature pairing $`\langle c_1 - c_0, F_A\rangle`. -/
theorem deRhamCohomology_mk_eq_add_of_isConnectionForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t))
    (hA : letI := orbitRelQuotientChartedSpace I G I' P
      letI := orbitRelFiberBundle I G I' P
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ω₀ ω₁ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2}
      (hω₀ : ω₀ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hω₁ : ω₁ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₀ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ω₁ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
          (gaugeCurvature β (orbitConnectionForm A)) →
      deRhamCohomology.mk _ 2 ⟨ω₁, hω₁⟩ =
        deRhamCohomology.mk _ 2 ⟨ω₀, hω₀⟩ + deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ω₀ ω₁ F hω₀ hω₁ hFc h₀ h₁ hF
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hc] at hF
  exact deRhamCohomology_mk_eq_add h hσ hσinv hΦ hΦμ hΦG
    (fun g ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA (hc g))
    (mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA (c₁ - c₀)) hω₀ hω₁ hFc h₀ h₁ hF

end ConnectionForm

end IsMomentMap

end SmoothTwoForm

end TauCeti
