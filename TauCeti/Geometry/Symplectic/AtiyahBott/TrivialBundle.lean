/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Nondegenerate
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atiyah–Bott moment map of the trivial bundle with a nonabelian structure group

Let $`M` be a closed oriented surface and let $`P = M \times K` be the trivial principal bundle with
structure group a Lie group $`K`, with Lie algebra $`\mathfrak{k}`. The connections on $`P` are the
operators $`d + A` for the $`\mathfrak{k}`-valued $`1`-forms $`A`, so the space of connections is
the affine space $`\Omega^1(M; \mathfrak{k})`, and the Lie algebra of the gauge group
$`C^{\infty}(M, K)` is $`C^{\infty}(M, \mathfrak{k})`. This file develops the Atiyah–Bott
description of the infinitesimal gauge action on this affine space as a Hamiltonian action. The case
$`K = U(1)` is {module -checked}`TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Basic`, whose form is
the one of $`\mathfrak{k} = \mathbb{R}` here.

The Lie algebra enters through two continuous bilinear maps on a normed space $`\mathfrak{k}`: its
bracket $`\beta`, a continuous $`\mathbb{R}`-linear map from $`\mathfrak{k}` to the continuous
$`\mathbb{R}`-linear maps from $`\mathfrak{k}` to $`\mathfrak{k}`, $`[a, b] = \beta a b`, and a
bilinear form $`B`, a continuous $`\mathbb{R}`-linear map from $`\mathfrak{k}` to the continuous
$`\mathbb{R}`-linear maps from $`\mathfrak{k}` to $`\mathbb{R}`, as in
{name (scope := "TauCeti.Analysis.Normed.Module.Alternating.BracketWedge")}`TauCeti.bracketWedge`.
Each statement assumes only the identities it uses: skew-symmetry of $`\beta`, the Leibniz form
$`[a, [b, c]] = [[a, b], c] + [b, [a, c]]` of the Jacobi identity, symmetry of $`B`, its
$`\operatorname{ad}`-invariance $`B([u, v], w) = B(u, [v, w])` and its nondegeneracy. The bracket of
a compact Lie algebra and an $`\operatorname{Ad}`-invariant inner product satisfy all of them. Wedge
products of $`\mathfrak{k}`-valued forms are paired wedges
{name (full := TauCeti.SmoothForm.wedgeWith)}`SmoothForm.wedgeWith`, by $`\beta` for $`[a \land b]`
and by $`B` for $`B(a \land b)`.

* *Covariant derivatives and curvature.* These are developed in
  {module}`TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature`: the covariant derivatives
  $`d_A \xi = d\xi + [A, \xi]` ({name}`TauCeti.gaugeCovariantDeriv`) and
  $`d_A \alpha = d\alpha + [A \land \alpha]` in every degree
  ({name}`TauCeti.gaugeCovariantExtDeriv`), used here on $`1`-forms, the curvature
  $`F_A = dA + \frac{1}{2} [A \land A]` ({name}`TauCeti.gaugeCurvature`), and its expansion
  $`F_{A + t b} = F_A + t d_A b + (t^2 / 2) [b \land b]` along a line of connections
  ({name}`TauCeti.gaugeCurvature_add_smul`). The square $`d_A(d_A \eta) = [F_A, \eta]`
  ({name}`TauCeti.gaugeCovariantExtDeriv_gaugeCovariantDeriv`) is in
  {module}`TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi`.
* *The symplectic form.* $`\Omega(a, b) = \int_M B(a \land b)`
  ({forward}`TauCeti.atiyahBottFormWith`) is a bilinear form on $`\Omega^1(M; \mathfrak{k})`,
  alternating for a symmetric $`B` ({forward}`TauCeti.atiyahBottFormWith_isAlt`) and weakly
  nondegenerate for a symmetric nondegenerate $`B`
  ({forward}`TauCeti.atiyahBottFormWith_nondegenerate`): a nonzero $`a` has a nonzero real component
  $`B(a, z)`, which pairs nontrivially with some real $`1`-form. It does not depend on the base
  connection. For $`\mathfrak{k} = \mathbb{R}` with $`B` the product it is the form
  {name (scope := "TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Basic")}`TauCeti.atiyahBottForm` of
  the circle bundle.
* *The moment map.* The infinitesimal generator of $`\xi \in C^{\infty}(M, \mathfrak{k})` at the
  connection $`A` is $`\xi_A = -d_A \xi = [\xi, A] - d\xi`: for a matrix group $`K` this is the
  velocity at $`t = 0` of the gauge transformations $`g \cdot A = g A g^{-1} - (dg) g^{-1}` along
  $`g = \exp(t(\xi))`
  ({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Action")}`TauCeti.hasDerivAt_mgaugeAction_gaugeExp_smul_apply`).
  The curvature pairing $`\langle\mu(A), \xi\rangle = \int_M B(F_A, \xi)`
  ({forward}`TauCeti.atiyahBottMomentWith`) is a moment map for these generators. By Stokes' theorem
  on the closed surface and the invariance of $`B`, $`\int_M B(d_A b, \xi) = \Omega(\xi_A, b)`
  ({forward}`TauCeti.atiyahBottFormWith_neg_gaugeCovariantDeriv`). Together with the expansion of
  the curvature this gives the exact expansion
  $`\langle\mu(A + t b), \xi\rangle = \langle\mu(A), \xi\rangle + t \Omega(\xi_A, b) + (t^2 / 2) \int_M B([b \land b], \xi)`
  ({forward}`TauCeti.atiyahBottMomentWith_add_smul`), hence the moment map equation
  $`\iota_{\xi_A} \Omega = d\mu_\xi` in directional form
  ({forward}`TauCeti.hasDerivAt_atiyahBottMomentWith_add_smul`). The quadratic term vanishes for an
  abelian $`\mathfrak{k}`, where $`\mu` is affine in $`A`.
* *Equivariance.* The generators pair to the moment map of the pointwise bracket,
  $`\Omega(\xi_A, \eta_A) = \langle\mu(A), [\xi, \eta]\rangle`
  ({forward}`TauCeti.atiyahBottFormWith_neg_gaugeCovariantDeriv_neg_gaugeCovariantDeriv`), from
  $`d_A(d_A \eta) = [F_A, \eta]` and the invariance of $`B`: the moment cocycle vanishes, so $`\mu`
  is infinitesimally equivariant.
* *The flat connections.* For a nondegenerate $`B`, $`\mu(A) = 0` exactly when $`F_A = 0`
  ({forward}`TauCeti.atiyahBottMomentWith_eq_zero_iff`): the zero level is the space of flat
  connections.

Everything is stated in directional form on the affine space $`\Omega^1(M; \mathfrak{k})`, with no
manifold structure on the space of connections. The action of the elements of the gauge group, for
$`\mathfrak{k}` a normed algebra with its commutator, and the group-level invariance and
equivariance statements are in {module -checked}`TauCeti.Geometry.Symplectic.AtiyahBott.GaugeGroup`;
nontrivial principal bundles are not treated here.

## Main definitions

* {forward}`TauCeti.atiyahBottFormWith`: the Atiyah–Bott form $`\Omega(a, b) = \int_M B(a \land b)`.
* {forward}`TauCeti.atiyahBottMomentWith`: the curvature moment map
  $`\langle\mu(A), \xi\rangle = \int_M B(F_A, \xi)`.

## Main results

* {forward}`TauCeti.atiyahBottFormWith_nondegenerate`: $`\Omega` is weakly nondegenerate.
* {forward}`TauCeti.hasDerivAt_atiyahBottMomentWith_add_smul`: the moment map equation.
* {forward}`TauCeti.atiyahBottFormWith_neg_gaugeCovariantDeriv_neg_gaugeCovariantDeriv`:
  infinitesimal equivariance.
* {forward}`TauCeti.atiyahBottMomentWith_eq_zero_iff`: the zero level is the flat connections.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the symplectic form on the space of connections
  and the curvature as its moment map).
* E. Meinrenken, _Symplectic geometry_, lecture notes (2000), Theorem 7.46 (the trivial bundle).
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨)

/-! ### The Atiyah–Bott form -/

variable (B : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ) [FiniteDimensional ℝ E] [CompactSpace M]
  (o : Manifold.Orientation I M (Fin 2))

/-- The *Atiyah–Bott form* $`\Omega(a, b) = \int_M B(a \land b)` on the tangent space
$`\Omega^1(M; \mathfrak{k})` of the space of connections of the trivial bundle over the closed
oriented surface {lean}`M`, where {lean}`B` is a bilinear form on {lean}`𝔨`. It does not depend on
the base connection. When {lean}`B` is symmetric and nondegenerate it is symplectic, that is
alternating ({forward}`TauCeti.atiyahBottFormWith_isAlt`) and weakly nondegenerate
({forward}`TauCeti.atiyahBottFormWith_nondegenerate`). -/
def atiyahBottFormWith : LinearMap.BilinForm ℝ (SmoothForm I M 𝔨 1) :=
  (SmoothForm.wedgeWith B).compr₂ (SmoothForm.integralTopFormₗ o)

@[simp]
theorem atiyahBottFormWith_apply (a b : SmoothForm I M 𝔨 1) :
    atiyahBottFormWith B o a b = integralTopForm o (RoughForm.wedgeWith B a.val b.val) := by
  rw [atiyahBottFormWith, LinearMap.compr₂_apply, SmoothForm.integralTopFormₗ_apply,
    SmoothForm.coe_wedgeWith]

/-- The Atiyah–Bott form of a symmetric bilinear form {lean}`B` is antisymmetric. -/
theorem atiyahBottFormWith_swap (hB : ∀ u v, B u v = B v u) (a b : SmoothForm I M 𝔨 1) :
    atiyahBottFormWith B o b a = -atiyahBottFormWith B o a b := by
  rw [atiyahBottFormWith, LinearMap.compr₂_apply, LinearMap.compr₂_apply,
    SmoothForm.wedgeWith_comm_one_one B hB, map_neg]

/-- The Atiyah–Bott form of a symmetric bilinear form {lean}`B` is alternating. -/
theorem atiyahBottFormWith_isAlt (hB : ∀ u v, B u v = B v u) :
    (atiyahBottFormWith B o).IsAlt := fun a ↦ by
  have h := atiyahBottFormWith_swap B o hB a a
  linarith

/-! ### The curvature moment map -/

/-- The *curvature moment map* of the infinitesimal gauge action on the connections $`d + A` of the
trivial bundle: the pairing $`\langle\mu(A), \xi\rangle = \int_M B(F_A, \xi)` of the curvature
$`F_A = dA + \frac{1}{2} [A \land A]` with an element $`\xi` of the Lie algebra
$`C^{\infty}(M, \mathfrak{k})` of the gauge group. -/
def atiyahBottMomentWith (A : SmoothForm I M 𝔨 1) : SmoothForm I M 𝔨 0 →ₗ[ℝ] ℝ :=
  (SmoothForm.integralTopFormₗ o).comp (SmoothForm.wedgeWith B (gaugeCurvature β A))

@[simp]
theorem atiyahBottMomentWith_apply (A : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    atiyahBottMomentWith β B o A ξ =
      integralTopForm o (RoughForm.wedgeWith B (gaugeCurvature β A).val ξ.val) := by
  rw [atiyahBottMomentWith, LinearMap.comp_apply, SmoothForm.integralTopFormₗ_apply,
    SmoothForm.coe_wedgeWith]

/-! ### Nondegeneracy -/

variable [T2Space M]

/-- *The Atiyah–Bott form is weakly nondegenerate* when {lean}`B` is symmetric and nondegenerate:
if $`\Omega(a, b) = 0` for every $`b`, then $`a = 0`, and likewise in the second argument. -/
theorem atiyahBottFormWith_nondegenerate (hB : ∀ u v, B u v = B v u)
    (hB' : ∀ u, (∀ z, B u z = 0) → u = 0) : (atiyahBottFormWith B o).Nondegenerate := by
  have hleft : LinearMap.SeparatingLeft (atiyahBottFormWith B o) := fun a ha ↦ by
    by_contra hne
    obtain ⟨b, hb⟩ := SmoothForm.exists_integralTopForm_wedgeWith_ne_zero o
      (show 1 + 1 = 2 from rfl) hB' (isClosed_tsupport _).isCompact hne
    have h := ha b
    rw [atiyahBottFormWith_apply] at h
    exact hb (by rwa [LinearEquiv.cast_refl_apply, SmoothForm.coe_wedgeWith])
  refine ⟨hleft, fun b hb ↦ hleft b fun a ↦ ?_⟩
  rw [atiyahBottFormWith_swap B o hB, hb, neg_zero]

/-- *The zero level of the moment map is the flat connections*: for a nondegenerate {lean}`B`,
$`\mu(A) = 0` exactly when the curvature $`F_A` vanishes. -/
theorem atiyahBottMomentWith_eq_zero_iff (hB' : ∀ u, (∀ z, B u z = 0) → u = 0)
    {A : SmoothForm I M 𝔨 1} : atiyahBottMomentWith β B o A = 0 ↔ gaugeCurvature β A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    obtain ⟨ξ, hξ⟩ := SmoothForm.exists_integralTopForm_wedgeWith_ne_zero o
      (show 2 + 0 = 2 from rfl) hB' (isClosed_tsupport _).isCompact hne
    have hμ := LinearMap.congr_fun h ξ
    rw [atiyahBottMomentWith_apply, LinearMap.zero_apply] at hμ
    exact hξ (by rwa [LinearEquiv.cast_refl_apply, SmoothForm.coe_wedgeWith])
  · rw [atiyahBottMomentWith, h, map_zero, LinearMap.comp_zero]

/-! ### The moment map equation and equivariance -/

variable [BoundarylessManifold I M]

/-- *Integration by parts against the covariant derivative.* For an $`\operatorname{ad}`-invariant
symmetric bilinear form {lean}`B` and a skew-symmetric bracket,
$`\int_M B(d_A b, \xi) = \Omega(\xi_A, b)` for the infinitesimal generator $`\xi_A = -d_A \xi` of
the gauge action. -/
theorem atiyahBottFormWith_neg_gaugeCovariantDeriv (hB : ∀ u v, B u v = B v u)
    (hBβ : ∀ u v w, B (β u v) w = B u (β v w)) (hβ : ∀ a b, β a b = -β b a)
    (A b : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    atiyahBottFormWith B o (-gaugeCovariantDeriv β A ξ) b =
      SmoothForm.integralTopFormₗ o
        (SmoothForm.wedgeWith B (gaugeCovariantExtDeriv β A b) ξ) := by
  rw [wedgeWith_gaugeCovariantExtDeriv β B hB hBβ hβ, map_add,
    SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero, zero_add, atiyahBottFormWith,
    LinearMap.compr₂_apply]

/-- *The moment map along a line of connections.* For an $`\operatorname{ad}`-invariant symmetric
bilinear form {lean}`B` and a skew-symmetric bracket,
$`\langle\mu(A + t b), \xi\rangle = \langle\mu(A), \xi\rangle + t \Omega(\xi_A, b) + (t^2 / 2) \int_M B([b \land b], \xi)`,
where $`\xi_A = -d_A \xi` is the infinitesimal generator of the gauge action. -/
theorem atiyahBottMomentWith_add_smul (hB : ∀ u v, B u v = B v u)
    (hBβ : ∀ u v w, B (β u v) w = B u (β v w)) (hβ : ∀ a b, β a b = -β b a)
    (A b : SmoothForm I M 𝔨 1) (t : ℝ) (ξ : SmoothForm I M 𝔨 0) :
    atiyahBottMomentWith β B o (A + t • b) ξ =
      atiyahBottMomentWith β B o A ξ + t * atiyahBottFormWith B o (-gaugeCovariantDeriv β A ξ) b +
        t ^ 2 / 2 *
          SmoothForm.integralTopFormₗ o
            (SmoothForm.wedgeWith B (SmoothForm.wedgeWith β b b) ξ) := by
  simp only [atiyahBottFormWith_neg_gaugeCovariantDeriv β B o hB hBβ hβ, atiyahBottMomentWith,
    LinearMap.comp_apply, gaugeCurvature_add_smul β hβ, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]

/-- *The moment map equation* $`\iota_{\xi_A} \Omega = d\mu_\xi`, in directional form: along the
line $`A + t b` through any connection {lean}`A`, the derivative of $`\langle\mu, \xi\rangle` at
$`t = 0` is $`\Omega(\xi_A, b)`, where $`\xi_A = -d_A \xi` is the infinitesimal generator of the
gauge action.
-/
theorem hasDerivAt_atiyahBottMomentWith_add_smul (hB : ∀ u v, B u v = B v u)
    (hBβ : ∀ u v w, B (β u v) w = B u (β v w)) (hβ : ∀ a b, β a b = -β b a)
    (A b : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    HasDerivAt (fun t : ℝ ↦ atiyahBottMomentWith β B o (A + t • b) ξ)
      (atiyahBottFormWith B o (-gaugeCovariantDeriv β A ξ) b) 0 := by
  simp_rw [atiyahBottMomentWith_add_smul β B o hB hBβ hβ]
  set c₁ := atiyahBottFormWith B o (-gaugeCovariantDeriv β A ξ) b
  set c₂ := SmoothForm.integralTopFormₗ o (SmoothForm.wedgeWith B (SmoothForm.wedgeWith β b b) ξ)
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add
    (atiyahBottMomentWith β B o A ξ)).add (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const c₂)
  convert h using 1
  · funext t
    simp only [Pi.add_apply, id, mul_comm t]
  · simp

/-- *Infinitesimal equivariance of the moment map.* For an $`\operatorname{ad}`-invariant symmetric
bilinear form {lean}`B` and a Lie bracket {lean}`β`, the Atiyah–Bott form pairs the infinitesimal
generators $`\xi_A = -d_A \xi` and $`\eta_A = -d_A \eta` to the moment map of the pointwise bracket:
$`\Omega(\xi_A, \eta_A) = \langle\mu(A), [\xi, \eta]\rangle`, that is, the moment cocycle vanishes.
-/
theorem atiyahBottFormWith_neg_gaugeCovariantDeriv_neg_gaugeCovariantDeriv
    (hB : ∀ u v, B u v = B v u) (hBβ : ∀ u v w, B (β u v) w = B u (β v w))
    (hβ : ∀ a b, β a b = -β b a) (hJ : ∀ a b c, β a (β b c) = β (β a b) c + β b (β a c))
    (A : SmoothForm I M 𝔨 1) (ξ η : SmoothForm I M 𝔨 0) :
    atiyahBottFormWith B o (-gaugeCovariantDeriv β A ξ) (-gaugeCovariantDeriv β A η) =
      atiyahBottMomentWith β B o A (SmoothForm.wedgeWith β ξ η) := by
  have hpt : -SmoothForm.wedgeWith B (SmoothForm.wedgeWith β (gaugeCurvature β A) η) ξ =
      SmoothForm.wedgeWith B (gaugeCurvature β A) (SmoothForm.wedgeWith β ξ η) :=
    SmoothBundleForm.ext_eval₂ fun x v w ↦ by
      simp only [SmoothBundleForm.eval₂_apply, Submodule.coe_neg, Pi.neg_apply,
        _root_.neg_apply, SmoothForm.wedgeWith_apply_zero_right, hBβ,
        hβ (η.val x 0), map_neg, neg_neg]
      rw [SmoothForm.wedgeWith_apply_zero_right, SmoothForm.wedgeWith_apply_zero_right]
  rw [map_neg, atiyahBottFormWith_neg_gaugeCovariantDeriv β B o hB hBβ hβ,
    gaugeCovariantExtDeriv_gaugeCovariantDeriv β hβ hJ, ← map_neg, hpt, atiyahBottMomentWith,
    LinearMap.comp_apply]

end TauCeti
