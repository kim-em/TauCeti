/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
public import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced classes of an exact Hamiltonian space

Let a Lie group $`G` act smoothly on a manifold $`M`, and let $`\sigma = d\theta` be the exterior
derivative of a $`G`-invariant one-form $`\theta`, with moment map $`\mu : M \to \mathfrak{g}^*` for
the fundamental vector fields, $`\iota_{\xi_M} \sigma = d \mu_{\xi}`. The standard examples are
$`\mathbb{C}^d` with a torus acting by rotations and the primitive
$`\theta = \tfrac{1}{2} \Sigma_j (x_j\, dy_j - y_j\, dx_j)` of $`\Sigma_j dx_j \land dy_j`, the
starting point of Delzant's construction of symplectic toric manifolds, and cotangent bundles with a
cotangent-lifted action and the primitive $`-\lambda` of $`-d\lambda`.

Since $`\theta` is invariant, Cartan's formula gives
$`0 = L_{\xi_M} \theta = \iota_{\xi_M} \sigma + d (\theta(\xi_M))`, so
$`d (\mu_{\xi} + \theta(\xi_M)) = 0`. On a preconnected manifold the moment map therefore differs
from the map $`x \mapsto -\theta(\xi_M x)` by a constant $`\kappa \in \mathfrak{g}^*`,

$`\mu_{\xi} + \theta(\xi_M) = \kappa(\xi)`

({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.InvariantPrimitive")}`TauCeti.SmoothTwoForm.IsMomentMap.apply_add_apply_fundamentalVectorField_eq`,
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.InvariantPrimitive`). For the
rotations $`z_j \mapsto e^{i t_j} z_j` of $`\mathbb{C}^d`, whose fundamental vector fields contract
with $`\theta` to $`\tfrac{1}{2} |z_j|^2`, the moment maps of Delzant's construction are
$`\mu_j = -\tfrac{1}{2} |z_j|^2 + \lambda_j`, and $`\kappa` is the vector $`\lambda` of support
numbers of the polytope.

This file computes the reduced classes of such a space. Let $`\iota : P \to M` be a smooth
$`G`-equivariant map into the level $`\mu^{-1}(c)`, such as a presentation of that level, with $`G`
acting freely and properly on $`P`, and let $`\omega` be a reduced form on $`P / G`, characterized
by $`\pi^* \omega = \iota^* \sigma` for the orbit projection $`\pi`. The pulled-back primitive
$`\iota^* \theta` is $`G`-invariant and pairs each fundamental vector field $`\xi_P` with the
constant $`\kappa(\xi) - c(\xi)`. So $`\iota^* \theta` differs from any $`G`-invariant one-form
$`\alpha` with the same values $`\alpha(\xi_P) = -(c - \kappa)(\xi)` by a basic form, which descends
to a one-form $`\gamma` on $`P / G`. If $`F` is the two-form on $`P / G` with $`\pi^* F = d \alpha`,
then

$`\omega = F + d \gamma`

({forward}`TauCeti.SmoothTwoForm.exists_eq_add_mextDerivₗ_of_mextDeriv_eq`). For a connection form
$`A` of the principal bundle $`P \to P / G`, read on $`P` as $`A_P` with $`A_P(\xi_P) = -\xi`, and a
covector $`c - \kappa` fixed by the coadjoint action, as is every covector of a torus, the pairing
$`\alpha = \langle c - \kappa, A_P\rangle` is such a one-form, with
$`d \alpha = \langle c - \kappa, F_A\rangle`. The level primitive then splits as
$`\iota^* \theta = \pi^* \gamma + \langle c - \kappa, A_P\rangle`, a basic part and a connection
part, and the reduced class is a curvature class:

$`[\omega] = [\langle c - \kappa, F_A\rangle]`

({forward}`TauCeti.SmoothTwoForm.deRhamCohomology_mk_eq_of_mextDeriv_eq_of_isConnectionForm`). This
is the exact case of the Duistermaat–Heckman variation
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedClass")}`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add_of_isConnectionForm`,
which compares the reduced classes at two values for any closed invariant $`\sigma`: for an exact
space the class at a single value is already determined, as $`c - \kappa` paired with the curvature
class. The signs are those of the conventions $`\iota_{\xi_M} \sigma = d \mu_{\xi}` and
$`A_P(\xi_P) = -\xi`, the latter being $`A(\xi^{\mathrm{right}}) = \xi` for the principal right
action $`p \cdot g = g^{-1} \cdot p`. Neither nondegeneracy of $`\sigma` nor compactness of $`P` is
used.

## Main results

* {forward}`TauCeti.SmoothTwoForm.exists_eq_add_mextDerivₗ_of_mextDeriv_eq`,
  {forward}`TauCeti.SmoothTwoForm.deRhamCohomology_mk_eq_of_mextDeriv_eq`: $`\omega = F + d \gamma`
  and $`[\omega] = [F]` for the descended exterior derivative $`F` of an invariant one-form
  $`\alpha` with $`\alpha(\xi_P) = -(c - \kappa)(\xi)`.
* {forward}`TauCeti.SmoothTwoForm.exists_eq_add_mextDerivₗ_of_mextDeriv_eq_of_isConnectionForm`,
  {forward}`TauCeti.SmoothTwoForm.deRhamCohomology_mk_eq_of_mextDeriv_eq_of_isConnectionForm`: the
  same with $`F` the descended curvature pairing $`\langle c - \kappa, F_A\rangle` of a connection
  form.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 23, 29 and 30.3.
-/

public section

noncomputable section

open Set ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {θ : SmoothForm J M ℝ 1}

/-! ### The reduced class -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P] [ProperSMul G P] [IsCancelSMul G P]
  {ι : P → M} {c κ : Module.Dual ℝ (GroupLieAlgebra I G)}

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [ContMDiffSMul I J ∞ G M] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [ProperSMul G P] [IsCancelSMul G P] in
/-- *The pulled-back primitive on a level.* Along a smooth {lean}`G`-equivariant map {lean}`ι` into
the level $`\mu^{-1}(c)`, the pullback $`\iota^* \theta` of a primitive with
$`\mu_{\xi} + \theta(\xi_M) = \kappa(\xi)` pairs every fundamental vector field $`\xi_P` with
$`-(c - \kappa)(\xi)`. -/
private theorem mpullback_apply_fundamentalVectorField (hι : ContMDiff I' J ∞ ι)
    (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ) (p : P)
    (ξ : GroupLieAlgebra I G) :
    (SmoothForm.mpullback ι hι θ).val p ![fundamentalVectorField I' ξ p] = -(c - κ) ξ := by
  rw [SmoothForm.mpullback_apply_one, mfderiv_fundamentalVectorField_of_map_smul
    (hι.mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) p).mdifferentiableAt
      (by simp)) (fun g ↦ hιG g p) ξ]
  have h := hκ p ξ
  rw [hμ p] at h
  simp only [LinearMap.sub_apply]
  linarith

/-- *The reduced form of an exact space is a descended exterior derivative plus an exact form.* Let
$`\sigma = d\theta` for a {lean}`G`-invariant one-form {lean}`θ`, and let {lean}`μ` be a map with
$`\mu_{\xi} + \theta(\xi_M) = \kappa(\xi)` along {lean}`ι`, such as a moment map on a preconnected
manifold
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.InvariantPrimitive")}`TauCeti.SmoothTwoForm.IsMomentMap.exists_apply_add_apply_fundamentalVectorField_eq`).
Let {lean}`G` act freely and properly on {lean}`P`, let $`\iota : P \to M` be a smooth
{lean}`G`-equivariant map into the level $`\mu^{-1}(c)`, and let $`\omega` be a two-form on $`P / G`
with $`\pi^* \omega = \iota^* \sigma`. If {lean}`F` is the two-form on $`P / G` with
$`\pi^* F = d \alpha` for a {lean}`G`-invariant one-form {lean}`α` on {lean}`P` pairing every
fundamental vector field $`\xi_P` with $`-(c - \kappa)(\xi)`, then $`\omega = F + d \gamma` for a
one-form $`\gamma` on $`P / G`. -/
theorem exists_eq_add_mextDerivₗ_of_mextDeriv_eq (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (hι : ContMDiff I' J ∞ ι) (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ)
    {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = -(c - κ) ξ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ωᵣ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        SmoothForm.mpullback ι hι σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F = mextDerivₗ I' 1 α →
      ∃ γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 1,
        ωᵣ = F + mextDerivₗ _ 1 γ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ωᵣ F hω hF
  -- `d (ι^* θ) = ι^* dθ = ι^* σ = π^* ω`.
  have hdη : SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
      (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        mextDerivₗ I' 1 (SmoothForm.mpullback ι hι θ) := by
    rw [hω, SmoothForm.mextDerivₗ_mpullback]
    congr 1
    exact Subtype.ext ((mextDerivₗ_apply J 1 θ).trans hθ).symm
  -- `ι^* θ` is invariant, as `θ` is and `ι` is equivariant.
  have := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := M) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I') (G := G) (M := P) (n := ∞)
  -- `ι^* θ - α` is basic and descends to `γ`, with `ω = F + d γ`.
  obtain ⟨γ, -, hγ⟩ := exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ hαinv
    (fun g ↦ Subtype.ext <| by
      rw [SmoothForm.coe_mpullback]
      exact SmoothForm.mpullback_smul_mpullback_of_map_smul hι (hιG g)
        (by simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val (hθinv g)))
    (fun p ξ ↦ (hα p ξ).trans (LinearMap.neg_apply (c - κ) ξ).symm)
    (fun p ξ ↦ (mpullback_apply_fundamentalVectorField hι hιG hμ hκ p ξ).trans
      (LinearMap.neg_apply (c - κ) ξ).symm) hF hdη
  exact ⟨γ, hγ⟩

/-- *The reduced class of an exact space is a descended exterior derivative class.* In the setting
of {name}`TauCeti.SmoothTwoForm.exists_eq_add_mextDerivₗ_of_mextDeriv_eq`, the de Rham classes of
the reduced form and of the descended exterior derivative agree: $`[\omega] = [F]`. -/
theorem deRhamCohomology_mk_eq_of_mextDeriv_eq (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (hι : ContMDiff I' J ∞ ι) (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ)
    {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = -(c - κ) ξ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ωᵣ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2}
      (hωc : ωᵣ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        SmoothForm.mpullback ι hι σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F = mextDerivₗ I' 1 α →
      deRhamCohomology.mk _ 2 ⟨ωᵣ, hωc⟩ = deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ωᵣ F hωc hFc hω hF
  obtain ⟨γ, hγ⟩ :=
    exists_eq_add_mextDerivₗ_of_mextDeriv_eq hθ hθinv hι hιG hμ hκ hαinv hα hω hF
  -- The difference of the two sides is the exact form `d γ`.
  exact deRhamCohomology.mk_eq_mk_of_eq_add_mextDerivₗ _ γ hγ

section ConnectionForm

variable {A : letI := orbitRelQuotientChartedSpace I G I' P
  letI := orbitRelFiberBundle I G I' P
  haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
  SmoothForm (𝓘(ℝ, QuotientModelSpace E E').prod I) (ManifoldTotalSpace G (orbitRelFiber G P))
    E 1} {β : E →L[ℝ] E →L[ℝ] E}

/-- *The reduced form of an exact space by the curvature of a connection.* In the setting of
{name}`TauCeti.SmoothTwoForm.exists_eq_add_mextDerivₗ_of_mextDeriv_eq`, let {lean}`A` be a
connection form of the principal bundle of orbits $`P \to P / G`, read on {lean}`P` as $`A_P`, and
suppose $`c - \kappa` is fixed by the coadjoint action, as for every covector of a torus. If
{lean}`F` is the two-form on $`P / G` whose pullback is the pairing
$`\langle c - \kappa, F_A\rangle` of $`c - \kappa` with the curvature of $`A_P`, then
$`\omega = F + d \gamma` for a one-form $`\gamma` on $`P / G`. -/
theorem exists_eq_add_mextDerivₗ_of_mextDeriv_eq_of_isConnectionForm
    (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (hι : ContMDiff I' J ∞ ι) (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ)
    (hA : letI := orbitRelQuotientChartedSpace I G I' P
      letI := orbitRelFiberBundle I G I' P
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c - κ) = c - κ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ωᵣ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        SmoothForm.mpullback ι hι σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c - κ))
          (gaugeCurvature β (orbitConnectionForm A)) →
      ∃ γ : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 1,
        ωᵣ = F + mextDerivₗ _ 1 γ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ωᵣ F hω hF
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hc] at hF
  -- The pairing `⟨c - κ, A_P⟩` is invariant and pairs `ξ_P` with `-(c - κ)(ξ)`.
  exact exists_eq_add_mextDerivₗ_of_mextDeriv_eq hθ hθinv hι hιG hμ hκ
    (fun g ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA (hc g))
    (mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA (c - κ)) hω hF

/-- *The reduced class of an exact space is a curvature class.* In the setting of
{name}`exists_eq_add_mextDerivₗ_of_mextDeriv_eq_of_isConnectionForm`, in the namespace
{name}`TauCeti.SmoothTwoForm`, the de Rham class of the reduced form is $`[\omega] = [F]`, where
{lean}`F` descends the curvature pairing $`\langle c - \kappa, F_A\rangle`. -/
theorem deRhamCohomology_mk_eq_of_mextDeriv_eq_of_isConnectionForm
    (hθ : mextDeriv θ.val = σ.val)
    (hθinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) θ = θ)
    (hι : ContMDiff I' J ∞ ι) (hιG : ∀ (g : G) p, ι (g • p) = g • ι p) (hμ : ∀ p, μ (ι p) = c)
    (hκ : ∀ p ξ, μ (ι p) ξ + θ.val (ι p) ![fundamentalVectorField J ξ (ι p)] = κ ξ)
    (hA : letI := orbitRelQuotientChartedSpace I G I' P
      letI := orbitRelFiberBundle I G I' P
      haveI := contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := I') (M := P)
      PrincipalBundle.IsConnectionForm A)
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c - κ) = c - κ) :
    letI := orbitRelQuotientChartedSpace I G I' P
    ∀ {ωᵣ F : SmoothForm 𝓘(ℝ, QuotientModelSpace E E') (MulAction.orbitRel.Quotient G P) ℝ 2}
      (hωc : ωᵣ ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2)
      (hFc : F ∈ closedForms 𝓘(ℝ, QuotientModelSpace E E') _ 2),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) ωᵣ =
        SmoothForm.mpullback ι hι σ →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G P))
          (contMDiff_quotientMk (I := I) (G := G) (I' := I') (M := P)) F =
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c - κ))
          (gaugeCurvature β (orbitConnectionForm A)) →
      deRhamCohomology.mk _ 2 ⟨ωᵣ, hωc⟩ = deRhamCohomology.mk _ 2 ⟨F, hFc⟩ := by
  let _ := orbitRelQuotientChartedSpace I G I' P
  intro ωᵣ F hωc hFc hω hF
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hc] at hF
  exact deRhamCohomology_mk_eq_of_mextDeriv_eq hθ hθinv hι hιG hμ hκ
    (fun g ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA (hc g))
    (mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA (c - κ)) hωc hFc hω hF

end ConnectionForm

end SmoothTwoForm

end TauCeti
