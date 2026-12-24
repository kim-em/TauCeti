/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The curvature of the covariant derivative induced on an associated bundle

Let $`P \to B` be a smooth principal $`G`-bundle with a connection form $`A`, a one-form on the
total space with values in the Lie algebra $`\mathfrak{g}`, and let $`G` act smoothly and linearly
on a finite-dimensional real normed space $`F`. The connection induces a covariant derivative
$`\nabla` on the associated vector bundle $`V = P \times_G F`
({name}`TauCeti.AssociatedBundle.covariantDerivative`). This file shows that its curvature operator

$`R(X, Y) \sigma = \nabla_X \nabla_Y \sigma - \nabla_Y \nabla_X \sigma - \nabla_{[X, Y]} \sigma`

({name}`CovariantDerivative.curvatureOperator`) is the curvature
$`F_A = dA + \tfrac{1}{2} [A \wedge A]` of the principal connection ({name}`TauCeti.gaugeCurvature`)
acting through the infinitesimal action $`\xi \mapsto \xi_F` ({name}`TauCeti.fundamentalLinearMap`):
if $`\sigma = [s, u]` near $`x` for a local section $`s` of $`P` and a map $`u : B \to F`, both
$`C^2` at $`x`, then

$`R(X, Y) \sigma(x) = [s(x), (s^* F_A)(X(x), Y(x))_F (u(x))]`

({forward}`TauCeti.AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk`). This
is the identity $`R^\nabla = \rho_*(F_A)`, read along a local section of $`P`.

*The local computation.* Write $`a = s^* A` for the local potential along $`s` and
$`\rho(\xi) = \xi_F`. Along $`s` the induced connection is $`d + \rho(a)`
({name}`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`), so near $`x` the
section $`\nabla_Y \sigma` is $`[s, du(Y) + \rho(a(Y)) u]`, and differentiating once more,

$`\nabla_X \nabla_Y \sigma = [s, X(\operatorname{du}(Y)) + \rho(X(a(Y))) u + \rho(a(Y)) \operatorname{du}(X) + \rho(a(X)) (\operatorname{du}(Y) + \rho(a(Y)) u)]`.

In $`R(X, Y) \sigma` the mixed terms $`\rho(a(Y)) du(X)` and $`\rho(a(X)) du(Y)` cancel, and the
rest collects into three groups:

* $`X(\operatorname{du}(Y)) - Y(\operatorname{du}(X)) - \operatorname{du}([X, Y]) = 0`, the bracket
  of directional derivatives of a $`C^2` map
  ({name (scope := "TauCeti.Geometry.Manifold.VectorField.LieBracket")}`TauCeti.mvfderiv_mlieBracket`);
* $`X(a(Y)) - Y(a(X)) - a([X, Y]) = \operatorname{da}(X, Y)`, the invariant formula for the exterior
  derivative of a one-form ({name}`TauCeti.mextDeriv_apply_one`);
* $`\rho(a(X)) \rho(a(Y)) - \rho(a(Y)) \rho(a(X)) = \rho([a(X), a(Y)])`, because the infinitesimal
  action is a Lie algebra homomorphism ({name}`TauCeti.fundamentalLinearMap_lie`).

Since pullback commutes with the exterior derivative ({name}`TauCeti.mpullback_mextDeriv_at`), the
sum $`\operatorname{da}(X, Y) + [a(X), a(Y)]` is $`(s^* F_A)(X, Y)`
({name}`TauCeti.gaugeCurvature_val`).

The curvature $`F_A` is defined with a continuous bilinear map $`\beta` in place of the bracket of
$`\mathfrak{g}`; the theorem asks that $`\beta` be the Lie bracket of $`\mathfrak{g}`, and
that the action of $`G` on $`F` be $`C^2`, so that its infinitesimal action preserves brackets.

## Main results

* {forward}`TauCeti.AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk`: the
  curvature of the induced covariant derivative is the curvature of the connection form acting
  through the infinitesimal action, along every $`C^2` local section of $`P`.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §5 (covariant differentiation on associated vector bundles).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer, 1993,
  §11.13 and Theorem 11.15 (the curvature of induced connections).
-/

public section

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

/-- The algebra behind the curvature of an induced connection: with $`p = a(X)`, $`q = a(Y)`,
$`r = a([X, Y])`, $`dqX = X(a(Y))`, $`dpY = Y(a(X))` and {lean}`ρ` a representation of the bracket
{lean}`β`, the terms of
$`\nabla_X \nabla_Y \sigma - \nabla_Y \nabla_X \sigma - \nabla_{[X, Y]} \sigma` along a local
section collect into $`\rho(X(a(Y)) - Y(a(X)) - a([X, Y]) + \beta(a(X), a(Y)))`, once the
directional derivatives of the coordinate satisfy
$`\operatorname{du}([X, Y]) = X(\operatorname{du}(Y)) - Y(\operatorname{du}(X))`.
-/
private theorem curvature_algebra {L W : Type*} [AddCommGroup L] [Module ℝ L]
    [AddCommGroup W] [Module ℝ W] (ρ : L →ₗ[ℝ] W →ₗ[ℝ] W) (β : L → L → L)
    (hρβ : ∀ p q v, ρ (β p q) v = ρ p (ρ q v) - ρ q (ρ p v))
    {u₀ dXu dYu dbr dYXu dXYu : W} {p q r dqX dpY : L} (hbr : dbr = dYXu - dXYu) :
    dYXu + (ρ dqX u₀ + ρ q dXu) + ρ p (dYu + ρ q u₀) -
        (dXYu + (ρ dpY u₀ + ρ p dYu) + ρ q (dXu + ρ p u₀)) - (dbr + ρ r u₀) =
      ρ (dqX - dpY - r + β p q) u₀ := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hρβ, hbr]
  abel

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

/-- Along a local section {lean}`s` of {lean}`P` with $`\sigma = [s, u]` near {lean}`x`, both $`C^2`
at {lean}`x`, the induced covariant derivative is $`d + \rho(s^* A)` at every point near {lean}`x`.
-/
private theorem eventually_covariantDerivative_apply_eq_mk
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {s : ∀ y, P y} {u : B → F}
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (hu : ContMDiffAt IB 𝓘(ℝ, F) 2 u x) (hσ : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (u y)) :
    ∀ᶠ y in 𝓝 x, ∀ v, covariantDerivative A σ y v =
      mk G (s y) (mvfderiv IB u y v + fundamentalLinearMap IG G F
        (mpullback (F := EG) IB (IB.prod IG)
          (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val y ![v]) (u y)) := by
  obtain ⟨U, hU, hSU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hs
  obtain ⟨U', hU', huU'⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hu
  filter_upwards [eventually_mem_nhds_iff.2 hU, eventually_mem_nhds_iff.2 hU',
    hσ.eventually_nhds] with y hy hy' hσy v
  exact covariantDerivative_apply_of_eventuallyEq_mk hA
    ((hSU.contMDiffAt hy).mdifferentiableAt (by norm_num))
    ((huU'.contMDiffAt hy').mdifferentiableAt (by norm_num)) hσy v

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The local potential $`s^* A` along a section {lean}`s` of {lean}`P` which is $`C^2` at {lean}`x`
is a $`C^1` form at {lean}`x`, as a section of the bundle of one-forms. -/
private theorem mdifferentiableAt_mpullback
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) {s : ∀ y, P y} {x : B}
    (hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] EG))
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] EG) y
        (mpullback (F := EG) IB (IB.prod IG)
          (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val y)) x :=
  (((A.contMDiff _).of_le (m := 1) (by simp)).mpullback_form hs (by norm_num)).mdifferentiableAt
    (by norm_num)

/-- *The second covariant derivative along a local section.* With $`a = s^* A` and
$`\rho(\xi) = \xi_F`, the covariant derivative along {lean}`v` of
$`\nabla_Z \sigma = [s, \operatorname{du}(Z) + \rho(a(Z)) u]` is the class of

$`v(du(Z)) + \rho(v(a(Z))) u + \rho(a(Z)) du(v) + \rho(a(v)) (du(Z) + \rho(a(Z)) u)`. -/
private theorem covariantDerivative_covariantDerivative_apply_eq_mk
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {s : ∀ y, P y} {u : B → F}
    {σ : ∀ y, AssociatedBundle G P F y} {Z : Π y : B, TangentSpace IB y} {x : B}
    (hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (hu : ContMDiffAt IB 𝓘(ℝ, F) 2 u x)
    (hZ : MDifferentiableAt IB IB.tangent (fun y ↦ (Z y : TangentBundle IB B)) x)
    (hσ : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (u y)) (v : TangentSpace IB x) :
    covariantDerivative A (fun y ↦ covariantDerivative A σ y (Z y)) x v =
      mk G (s x) (mvfderiv IB (fun y ↦ mvfderiv IB u y (Z y)) x v +
        (fundamentalLinearMap IG G F (mvfderiv IB (fun y ↦ mpullback (F := EG) IB (IB.prod IG)
            (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val y ![Z y]) x v) (u x) +
          fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG)
            (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![Z x])
            (mvfderiv IB u x v)) +
        fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG)
            (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v])
          (mvfderiv IB u x (Z x) + fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG)
            (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![Z x]) (u x))) := by
  set a : RoughForm IB B EG 1 := mpullback (F := EG) IB (IB.prod IG)
    (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val
  have hux : MDifferentiableAt IB 𝓘(ℝ, F) u x := hu.mdifferentiableAt (by norm_num)
  have hdu := mdifferentiableAt_mvfderiv_apply hu le_rfl hZ
  -- `a(Z)` is differentiable at `x`; the family `![Z]` is evaluated as the vector `![Z y]`.
  have haZ : MDifferentiableAt IB 𝓘(ℝ, EG) (fun y ↦ a y ![Z y]) x :=
    (MDifferentiableAt.mpullback_form_apply ((A.contMDiff _).of_le (by simp)) hs (by norm_num)
      (X := ![Z]) fun i ↦ by fin_cases i; exact hZ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ congrArg (a y) (funext fun i ↦ by fin_cases i; rfl))
  have ha := haZ.fundamentalLinearMap_apply (I := IG) (G := G) hux
  -- Near `x`, `∇_Z σ` is the class along `s` of `w = du(Z) + ρ(a(Z)) u`.
  set w : B → F := (fun y ↦ mvfderiv IB u y (Z y)) +
    fun y ↦ fundamentalLinearMap IG G F (a y ![Z y]) (u y)
  have hsec : ∀ᶠ y in 𝓝 x, covariantDerivative A σ y (Z y) = mk G (s y) (w y) :=
    (eventually_covariantDerivative_apply_eq_mk hA hs hu hσ).mono fun y hy ↦ hy (Z y)
  rw [covariantDerivative_apply_of_eventuallyEq_mk hA (hs.mdifferentiableAt (by norm_num))
    (hdu.add ha) hsec v, mvfderiv_add hdu ha, add_apply,
    mvfderiv_fundamentalLinearMap_apply haZ hux v,
    Pi.add_apply]

/-- *The curvature of an induced connection.* Let {lean}`A` be a connection form on {lean}`P`, with
curvature $`F_A = dA + \tfrac{1}{2} [A \wedge A]` computed with the Lie bracket {lean}`β` of
$`\mathfrak{g}`, and let {lean}`G` act on {lean}`F` by a $`C^2` linear action. If a section
{lean}`σ` of $`P \times_G F` is $`[s, u]` near {lean}`x`, for a local section {lean}`s` of {lean}`P`
and a map $`u : B \to F`, both $`C^2` at {lean}`x`, then for vector fields {lean}`X` and {lean}`Y`
differentiable at {lean}`x` the curvature of the induced covariant derivative is

$`R(X, Y) \sigma(x) = [s(x), (s^* F_A)(X(x), Y(x))_F (u(x))]`,

the infinitesimal action of the curvature of {lean}`A`, pulled back along {lean}`s`, on the
coordinate {lean}`u x`. -/
theorem curvatureOperator_covariantDerivative_of_eventuallyEq_mk [CompleteSpace EB]
    [CompleteSpace EG] [ContMDiffSMul IG 𝓘(ℝ, F) (minSmoothness ℝ 2) G F]
    (β : EG →L[ℝ] EG →L[ℝ] EG) (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {s : ∀ y, P y} {u : B → F}
    {σ : ∀ y, AssociatedBundle G P F y} {X Y : Π y : B, TangentSpace IB y} {x : B}
    (hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (hu : ContMDiffAt IB 𝓘(ℝ, F) 2 u x)
    (hX : MDifferentiableAt IB IB.tangent (fun y ↦ (X y : TangentBundle IB B)) x)
    (hY : MDifferentiableAt IB IB.tangent (fun y ↦ (Y y : TangentBundle IB B)) x)
    (hσ : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (u y)) :
    CovariantDerivative.curvatureOperator (covariantDerivative A) X Y σ x =
      mk G (s x) (fundamentalLinearMap IG G F
        (mpullback (F := EG) IB (IB.prod IG)
          (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩)
          (gaugeCurvature β A).val x ![X x, Y x]) (u x)) := by
  have : LieGroup IG (minSmoothness ℝ 3) G :=
    LieGroup.of_le (I := IG) (G := G) (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  have : IsManifold IB (minSmoothness ℝ 2) B :=
    .of_le (by rw [minSmoothness_of_isRCLikeNormedField])
  -- The three terms of the curvature operator, read along `s`.
  rw [CovariantDerivative.curvatureOperator_apply,
    covariantDerivative_covariantDerivative_apply_eq_mk hA hs hu hY hσ,
    covariantDerivative_covariantDerivative_apply_eq_mk hA hs hu hX hσ,
    (eventually_covariantDerivative_apply_eq_mk hA hs hu hσ).self_of_nhds]
  have hmk (v w : F) : mk G (s x) v - mk G (s x) w = mk G (s x) (v - w) := by
    simpa only [mkContinuousLinearEquiv_apply] using
      ((mkContinuousLinearEquiv ℝ G (s x)).map_sub v w).symm
  rw [hmk, hmk]
  congr 1
  -- The curvature pulled back along `s` is `da + ½ [a ∧ a]`, and the infinitesimal action turns
  -- the bracket into the commutator.
  have hskew (b c : EG) : β b c = -β c b :=
    (hβ b c).trans ((lie_skew (L := GroupLieAlgebra IG G) b c).symm.trans
      (congrArg Neg.neg (hβ c b).symm))
  have hρβ (p q : GroupLieAlgebra IG G) (v : F) :
      fundamentalLinearMap IG G F (β p q) v = fundamentalLinearMap IG G F p
        (fundamentalLinearMap IG G F q v) -
          fundamentalLinearMap IG G F q (fundamentalLinearMap IG G F p v) :=
    (congrArg (fun ξ ↦ fundamentalLinearMap IG G F ξ v) (hβ p q)).trans
      (LinearMap.congr_fun (fundamentalLinearMap_lie p q) v)
  rw [mpullback_gaugeCurvature_apply_pair β hskew hs,
    mextDeriv_apply_one (mdifferentiableAt_mpullback A hs) hX hY]
  exact curvature_algebra _ (fun p q ↦ β p q) hρβ (mvfderiv_mlieBracket hu (by simp) hX hY)

end TauCeti.AssociatedBundle
