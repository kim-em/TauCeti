/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.GradientFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Nonabelian

import TauCeti.Analysis.Calculus.Lojasiewicz.GroupAction
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.LinearAlgebra.Dual.PosDef
import TauCeti.Topology.Algebra.Module.DualContinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Łojasiewicz's inequality for the norm square of a nonabelian moment map

Let a compact Lie group $`G`, not necessarily commutative or connected, act smoothly on a
finite-dimensional symplectic manifold $`(M, \sigma)` without boundary, preserving $`\sigma`, with a
coadjoint-equivariant moment map $`\mu : M \to \mathfrak{g}^*`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). Let $`K : \mathfrak{g}^* \to \mathfrak{g}`
be symmetric, positive definite and {name}`TauCeti.Lie.Ad`-equivariant, such as the inverse of an
{name}`TauCeti.Lie.Ad`-invariant inner product on $`\mathfrak{g}`, and let
$`f = \|\mu\|^2 = \langle \mu, K \mu \rangle` ({name}`TauCeti.momentNormSq`). This file proves that
$`f` satisfies Łojasiewicz's gradient inequality with exponent $`3 / 4` near every point $`x_0`:

$`c \lvert f(x) - f(x_0) \rvert^{3 / 4} \le \|\operatorname{grad} f(x)\|` for $`x` near $`x_0`, for
some $`c > 0`,

for every continuous Riemannian metric on $`M`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient)}`exists_mul_abs_sub_rpow_le_norm_mgradient`),
and in the preferred chart at $`x_0`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm)}`exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm`).
As for a torus, it follows that on a compact $`M` the negative gradient flow of $`f` converges to a
single critical point
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_tendsto_maximalIntegralCurve_neg_mgradient)}`exists_tendsto_maximalIntegralCurve_neg_mgradient`),
that $`f` is constant on the connected components of its critical set
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentNormSq_eq_of_isPreconnected)}`momentNormSq_eq_of_isPreconnected`),
and that the stable stratum of a compact set of critical points on which $`f` is constant strong
deformation retracts onto it
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_strong_deformation_retraction_negGradientStableSet)}`exists_strong_deformation_retraction_negGradientStableSet`).
These declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`. The
statements for an arbitrary metric assume $`M` σ-compact, as compact manifolds are, so that $`M`
carries a smooth metric preserved by $`G`.

## The reduction to a maximal torus

The inequality for the moment map of a torus is
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient`. Fix a maximal
torus $`T` of $`G`, with inclusion $`\iota` and Lie algebra $`\mathfrak{t}`, and the symmetric
positive definite $`L : \mathfrak{t}^* \to \mathfrak{t}` with $`L(\nu \circ d\iota) = \eta` whenever
$`K(\nu) = d\iota(\eta)` ({name}`LinearMap.exists_symm_posDef_apply_comp_eq`), so that
$`f_T = \langle \mu_T, L \mu_T \rangle` is the norm square of the moment map
$`\mu_T = \mu \circ d\iota` of $`T`. Let $`S` be the set of points $`y` with
$`K(\mu(y)) \in d\iota(\mathfrak{t})`.

* *$`S` is closed* ({name}`Submodule.isClosed_preimage_of_forall_dual`) and *meets every orbit*
  ({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_smul_apply_mem_range)}`exists_smul_apply_mem_range`):
  every adjoint orbit meets $`\mathfrak{t}`
  ({name}`TauCeti.Lie.IsMaximalTorus.exists_Ad_mem_lieSubalgebraOfSubgroup`), and
  $`K(\mu(g \cdot x)) = \operatorname{Ad}_g(K(\mu(x)))`.
* *On $`S`, $`f` and $`f_T` agree to first order.* If $`K(\mu(y)) = d\iota(\eta)`, then
  $`f_T(y) = \mu(y)(d\iota(\eta)) = f(y)`, and both differentials at $`y` are twice the differential
  of the component of $`\mu` along $`K(\mu(y)) = d\iota(\eta)`
  ({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mvfderiv_momentNormSq_comp_subtype)}`mvfderiv_momentNormSq_comp_subtype`).
* *Transfer.* For a $`G`-invariant metric, $`f` and the length of its gradient are $`G`-invariant,
  and the inequality for $`f_T` along $`S` gives the inequality for $`f` near every point
  ({name}`TauCeti.exists_mul_abs_sub_rpow_le_of_forall_exists_smul_mem`). A compact group acting
  smoothly preserves some smooth metric ({name}`TauCeti.of_forall_riemannianBundle_inner_mfderiv`),
  and the inequality is read in the preferred chart, whose differentials are comparable with
  gradients for every continuous metric.

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient_of_inner_mfderiv)}`exists_mul_abs_sub_rpow_le_norm_mgradient_of_inner_mfderiv`:
  Łojasiewicz's inequality with exponent $`3 / 4` for the gradient of $`\|\mu\|^2` for a
  $`G`-invariant metric.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm)}`exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm`:
  the same inequality in the preferred chart.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient)}`exists_mul_abs_sub_rpow_le_norm_mgradient`:
  the same inequality for every continuous metric.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet)}`exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet`:
  one constant near a compact set on which $`\|\mu\|^2` is constant.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentNormSq_eq_of_isPreconnected)}`momentNormSq_eq_of_isPreconnected`:
  $`\|\mu\|^2` is constant on each connected component of its critical set.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_tendsto_maximalIntegralCurve_neg_mgradient)}`exists_tendsto_maximalIntegralCurve_neg_mgradient`:
  on a compact manifold, every negative gradient trajectory of $`\|\mu\|^2` converges to a critical
  point.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_strong_deformation_retraction_negGradientStableSet)}`exists_strong_deformation_retraction_negGradientStableSet`:
  the stable stratum of a compact set of critical points on which $`\|\mu\|^2` is constant strong
  deformation retracts onto it.

## References

* F. C. Kirwan, _Cohomology of Quotients in Symplectic and Algebraic Geometry_, Mathematical
  Notes 31, Princeton University Press, 1984, Sections 3 and 4 (the reduction to a maximal torus).
* E. Lerman, _Gradient flow of the norm squared of a moment map_, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (convergence of the gradient flow through Łojasiewicz's inequality,
  and the retraction of the stable strata, Theorem 1.1).
-/

public section

noncomputable section

open Bundle Filter Function Set Module Topology TauCeti.Manifold
open scoped Manifold ContDiff IsMulCommutative

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

open Lie

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- For a Riemannian metric preserved by {lean}`G`, the length of the gradient of the invariant
function $`\|\mu\|^2` is invariant. -/
private theorem norm_mgradient_momentNormSq_smul
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)] (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    (hinv : ∀ (g : G) (x : M) (v w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (g • ·) x v) (mfderiv I' I' (g • ·) x w) = inner ℝ v w)
    (g : G) (x : M) :
    ‖mgradient I' (momentNormSq μ K) (g • x)‖ = ‖mgradient I' (momentNormSq μ K) x‖ := by
  have : ContMDiffConstSMul I' ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  have hiso := (RiemannianIsometry.constSMul g (hinv g)).isLocalRiemannianIsometry
  rw [RiemannianIsometry.coe_constSMul] at hiso
  exact hiso.norm_mgradient_apply_of_comp_eq (funext (h.momentNormSq_smul hKG g))
    ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).mdifferentiableAt (by simp))

variable [I'.Boundaryless] [T2Space M] [CompactSpace G]

variable (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
  (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
  (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
  (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
    K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))

/-! ### Łojasiewicz's inequality -/

include h hσ hG hK hKpos hKG in
/-- *The reduction to a maximal torus.* For a continuous Riemannian metric, there is a closed set
$`S` meeting every orbit of {lean}`G` such that $`f = \|\mu\|^2` satisfies Łojasiewicz's inequality
with exponent $`3 / 4` near every point $`y_0 \in S`, for the points of $`S`: the set of points $`y`
at which $`K(\mu(y))` lies in the Lie algebra of a maximal torus $`T`, where $`f` agrees to first
order with the norm square of the moment map of $`T`. -/
private theorem exists_isClosed_forall_exists_smul_mem_and_lojasiewicz
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x)] :
    ∃ S : Set M, IsClosed S ∧ (∀ x, ∃ g : G, g • x ∈ S) ∧ ∀ y₀ ∈ S, ∃ c > 0, ∀ᶠ y in 𝓝 y₀,
      y ∈ S → c * |momentNormSq μ K y - momentNormSq μ K y₀| ^ (3 / 4 : ℝ) ≤
        ‖mgradient I' (momentNormSq μ K) y‖ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := I) (G := G)
  -- Give `T` its closed-subgroup Lie group structure, with model its Lie algebra, and introduce
  -- the charts, the Lie group structure and the instances supplied by `IsTorus.elim`.
  refine hT.isTorus.elim (I := I) fun d ↦ ?_
  intro _ _ _ _ _ _ _
  let Φ := T.subtype.groupLieAlgebraMap 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
  obtain ⟨L, hLs, hLpos, hL⟩ := K.exists_symm_posDef_apply_comp_eq hK hKpos (Φ := Φ.toLinearMap)
    d.injective_groupLieAlgebraMap_subtype
  -- `T` acts on `M` through its inclusion, with moment map `μ_T = μ ∘ dι`; `g • x` for `g : T`
  -- is `(g : G) • x` by the definition of the action of a subgroup.
  let _ : ContMDiffSMul 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I' ∞ T M :=
    MulAction.contMDiffSMul_compHom (f := T.subtype) d.contMDiff_subtypeVal
  have hι : MDifferentiableAt 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
      (Subtype.val : T → G) 1 :=
    d.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  -- The norm square `l ↦ l (L l)` on `𝔱*` is a Euclidean norm square `‖φ l‖ ^ 2`.
  obtain ⟨φ, hφL⟩ := exists_linearEquiv_norm_sq_eq_apply_of_posDef
    (E := EuclideanSpace ℝ (Fin (finrank ℝ (Dual ℝ (GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) T))))) (by simp) hLs hLpos
  refine ⟨{y | K (μ y) ∈ LinearMap.range Φ.toLinearMap},
    (LinearMap.range Φ.toLinearMap).isClosed_preimage_of_forall_dual
      fun ν ↦ (h.contMDiff (K ν)).continuous.congr fun y ↦ (hK ν (μ y)).symm,
    fun x ↦ h.exists_smul_apply_mem_range hKG hT d x, fun y hy ↦ ?_⟩
  -- On `S`, `f` and the norm square `‖φ ∘ μ_T‖²` of the moment map of `T` agree to first order,
  -- so the inequality for `T` at `y` gives that for `f` along `S`.
  have hfT : (fun x ↦ ‖φ ((μ x) ∘ₗ Φ.toLinearMap)‖ ^ 2) =
      momentNormSq (fun x ↦ (μ x) ∘ₗ Φ.toLinearMap) L :=
    funext fun x ↦ by rw [momentNormSq_apply, hφL]
  have hval (z : M) (hz : K (μ z) ∈ LinearMap.range Φ.toLinearMap) :
      ‖φ ((μ z) ∘ₗ Φ.toLinearMap)‖ ^ 2 = momentNormSq μ K z ∧
        mvfderiv I' (fun x ↦ ‖φ ((μ x) ∘ₗ Φ.toLinearMap)‖ ^ 2) z =
          mvfderiv I' (momentNormSq μ K) z := by
    obtain ⟨η, hη⟩ := hz
    refine ⟨by simp [hφL, hL _ η hη.symm, ← hη], ?_⟩
    rw [hfT]
    exact h.mvfderiv_momentNormSq_comp_subtype hK hι hLs hη (hL _ η hη.symm)
  obtain ⟨c, hc, hloj⟩ :=
    (h.comp_subtype hι).toIsMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient hσ
      (fun g ↦ hG g) φ.toLinearMap y
  refine ⟨c, hc, hloj.mono fun z hz hzS ↦ ?_⟩
  simp only [LinearEquiv.coe_toLinearMap] at hz
  rwa [(hval z hzS).1, (hval y hy).1, norm_mgradient_eq_norm_mvfderiv, (hval z hzS).2,
    ← norm_mgradient_eq_norm_mvfderiv] at hz

include h hσ hG hK hKpos hKG

/-- *Łojasiewicz's gradient inequality for the norm square of a nonabelian moment map, for an
invariant metric.* Let a compact Lie group {lean}`G` act smoothly on a finite-dimensional symplectic
manifold without boundary, preserving the symplectic form, with coadjoint-equivariant moment map
{lean}`μ`, and let $`K : \mathfrak{g}^* \to \mathfrak{g}` be symmetric, positive definite and
{name}`Ad`-equivariant. For a continuous Riemannian metric preserved by {lean}`G`, near every point
{lean}`x₀` the function $`f = \|\mu\|^2 = \langle \mu, K \mu \rangle` satisfies
$`c \lvert f(x) - f(x_0) \rvert^{3 / 4} \le \|\operatorname{grad} f(x)\|` for some $`c > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient_of_inner_mfderiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x)]
    (hinv : ∀ (g : G) (x : M) (v w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (g • ·) x v) (mfderiv I' I' (g • ·) x w) = inner ℝ v w)
    (x₀ : M) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |momentNormSq μ K x - momentNormSq μ K x₀| ^ (3 / 4 : ℝ) ≤
      ‖mgradient I' (momentNormSq μ K) x‖ := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  obtain ⟨S, hS, hSG, hloc⟩ :=
    exists_isClosed_forall_exists_smul_mem_and_lojasiewicz h hσ hG hK hKpos hKG
  exact exists_mul_abs_sub_rpow_le_of_forall_exists_smul_mem hS hSG (h.momentNormSq_smul hKG)
    (fun g x ↦ (norm_mgradient_momentNormSq_smul h hKG hinv g x).le) hloc x₀

/-- *Łojasiewicz's gradient inequality for the norm square of a nonabelian moment map, in a chart.*
Let a compact Lie group {lean}`G` act smoothly on a finite-dimensional σ-compact symplectic manifold
without boundary, preserving the symplectic form, with coadjoint-equivariant moment map {lean}`μ`,
and let $`K : \mathfrak{g}^* \to \mathfrak{g}` be symmetric, positive definite and
{name}`Ad`-equivariant. Near every point {lean}`x₀`, the function
$`f = \|\mu\|^2 = \langle \mu, K \mu \rangle` satisfies the gradient inequality with exponent
$`3 / 4`, read in the preferred chart $`\varphi` at {lean}`x₀`:

$`c |f x - f x_0|^{3 / 4} \le \|D(f \circ \varphi^{-1})(\varphi x)\|` for $`x` near {lean}`x₀`, for
some $`c > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm [SigmaCompactSpace M]
    (x₀ : M) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |momentNormSq μ K x - momentNormSq μ K x₀| ^ (3 / 4 : ℝ) ≤
      ‖fderiv ℝ (momentNormSq μ K ∘ (extChartAt I' x₀).symm) (extChartAt I' x₀ x)‖ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- Read the inequality for a smooth metric preserved by `G` in the chart.
  refine of_forall_riemannianBundle_inner_mfderiv (I := I') (M := M) I G fun hinv ↦ ?_
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
  obtain ⟨c, hc, hloj⟩ :=
    h.exists_mul_abs_sub_rpow_le_norm_mgradient_of_inner_mfderiv hσ hG hK hKpos hKG hinv x₀
  obtain ⟨C, hC, hbd⟩ :=
    exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I') x₀
  refine ⟨c / C, by positivity, ?_⟩
  filter_upwards [hloj, hbd, extChartAt_source_mem_nhds (I := I') x₀] with x hx hxC hxs
  -- The coordinate expression of the smooth function `‖μ‖²` is differentiable on the open
  -- chart target.
  have hd : DifferentiableAt ℝ (momentNormSq μ K ∘ (extChartAt I' x₀).symm)
      (extChartAt I' x₀ x) :=
    ((contMDiffOn_iff_contDiffOn.1 ((h.toIsMomentMap.contMDiff_momentNormSq
      (K := K)).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).differentiableOn
      (by simp)).differentiableAt
      ((isOpen_extChartAt_target x₀).mem_nhds ((extChartAt I' x₀).map_source hxs))
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
  exact hx.trans (hxC _ hd)

/-- *Łojasiewicz's gradient inequality for the norm square of a nonabelian moment map.* Let a
compact Lie group {lean}`G` act smoothly on a finite-dimensional σ-compact symplectic manifold
without boundary, preserving the symplectic form, with coadjoint-equivariant moment map {lean}`μ`,
let $`K : \mathfrak{g}^* \to \mathfrak{g}` be symmetric, positive definite and
{name}`Ad`-equivariant, and equip the manifold with a continuous Riemannian metric, not necessarily
preserved by {lean}`G`. Near every point {lean}`x₀`, the function
$`f = \|\mu\|^2 = \langle \mu, K \mu \rangle` satisfies
$`c \lvert f(x) - f(x_0) \rvert^{3 / 4} \le \|\operatorname{grad} f(x)\|` for some $`c > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x)] (x₀ : M) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |momentNormSq μ K x - momentNormSq μ K x₀| ^ (3 / 4 : ℝ) ≤
      ‖mgradient I' (momentNormSq μ K) x‖ :=
  exists_mul_abs_sub_rpow_le_norm_mgradient_of_fderiv_comp_extChartAt_symm
    (h.exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm hσ hG hK hKpos hKG x₀)

/-- *Łojasiewicz's gradient inequality for the norm square of a nonabelian moment map near a compact
set.* In the setting of {name}`exists_mul_abs_sub_rpow_le_norm_mgradient`, let {lean}`C` be a
compact set on which $`f = \|\mu\|^2` takes the single value {lean}`b`, such as a compact connected
component of the critical set of $`f`. Then one constant $`c > 0` gives
$`c \lvert f(x) - b \rvert^{3 / 4} \le \|\operatorname{grad} f(x)\|` on a whole neighbourhood of
{lean}`C`. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x)] {C : Set M}
    (hC : IsCompact C) {b : ℝ} (hb : ∀ x ∈ C, momentNormSq μ K x = b) :
    ∃ c > 0, ∀ᶠ x in 𝓝ˢ C, c * |momentNormSq μ K x - b| ^ (3 / 4 : ℝ) ≤
      ‖mgradient I' (momentNormSq μ K) x‖ := by
  -- Compactness of `C` patches the constants at its points into one constant.
  refine hC.exists_pos_eventually_nhdsSet_mul_le (.of_forall fun _ ↦ by positivity) fun x hx ↦ ?_
  exact hb x hx ▸ h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG hK hKpos hKG x

/-- *The norm square of a nonabelian moment map is constant on its critical components.* In the
setting of {name}`exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm`, the function
$`f = \|\mu\|^2` takes the same value at all points of a preconnected set of its critical points,
such as a connected component of its critical set. -/
theorem momentNormSq_eq_of_isPreconnected [SigmaCompactSpace M] {C : Set M}
    (hC : IsPreconnected C) (hCc : C ⊆ criticalPoints I' (momentNormSq μ K)) {x y : M}
    (hx : x ∈ C) (hy : y ∈ C) : momentNormSq μ K x = momentNormSq μ K y := by
  -- Any continuous metric gives the inequality near every critical point.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := E')
    (E := fun x : M ↦ TangentSpace I' x)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I' x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I' ∞ E' (fun x : M ↦ TangentSpace I' x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
  exact hC.constant_of_subset_criticalPoints hCc (fun p _ ↦
    let ⟨c, hc, hp⟩ := h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG hK hKpos hKG p
    ⟨c, hc, 3 / 4, hp⟩) hx hy

/-! ### Convergence of the negative gradient flow and the stable strata -/

section Flow

variable [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)]

/-- *The negative gradient flow of the norm square of a nonabelian moment map converges.* Let a
compact Lie group {lean}`G` act smoothly on a compact symplectic manifold without boundary,
preserving the symplectic form, with coadjoint-equivariant moment map {lean}`μ`, let
$`K : \mathfrak{g}^* \to \mathfrak{g}` be symmetric, positive definite and {name}`Ad`-equivariant,
and equip the manifold with a $`C^1` Riemannian metric. Then the maximal integral curve of
$`-\operatorname{grad}(f)` through any point, for $`f = \|\mu\|^2 = \langle \mu, K \mu \rangle`,
converges to a critical point of $`f`. The critical points of $`f` need not be isolated. -/
theorem exists_tendsto_maximalIntegralCurve_neg_mgradient (x : M) :
    ∃ p ∈ criticalPoints I' (momentNormSq μ K),
      Tendsto (maximalIntegralCurve (-mgradient I' (momentNormSq μ K)) x) atTop (𝓝 p) := by
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 1)
  obtain ⟨p, hp, hconv⟩ := exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz
    ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp)) isCompact_univ
    (mapsTo_univ _ _)
    fun y _ ↦ ⟨3 / 4, by norm_num, h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG hK hKpos hKG y⟩
  exact ⟨p, hp.1, hconv⟩

/-- *A stable stratum of the norm square of a nonabelian moment map deformation retracts onto its
critical set.* In the setting of {name}`exists_tendsto_maximalIntegralCurve_neg_mgradient`, let
{lean}`C` be a compact set of critical points of $`f = \|\mu\|^2` on which $`f` takes a single
value, such as a compact connected component of the critical set. Then the stable stratum of
{lean}`C`, the set of points whose trajectory of $`-\operatorname{grad}(f)` converges into
{lean}`C`, strong deformation retracts onto {lean}`C`. -/
theorem exists_strong_deformation_retraction_negGradientStableSet {C : Set M} (hC : IsCompact C)
    {b : ℝ} (hCb : ∀ p ∈ C, momentNormSq μ K p = b)
    (hCcrit : C ⊆ criticalPoints I' (momentNormSq μ K)) :
    ∃ r : C(negGradientStableSet I' (momentNormSq μ K) C, C),
      (∀ p, r (ContinuousMap.inclusion (subset_negGradientStableSet
        ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp)) hCcrit) p) = p) ∧
      (ContinuousMap.id _).HomotopicRel
        ((ContinuousMap.inclusion (subset_negGradientStableSet
          ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp)) hCcrit)).comp r)
        {x | (x : M) ∈ C} := by
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 1)
  have hf : ContMDiff I' 𝓘(ℝ) 2 (momentNormSq μ K) :=
    (h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp)
  obtain ⟨c, hc, hloj⟩ :=
    h.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet hσ hG hK hKpos hKG hC hCb
  -- The one-sided form of the inequality, where `f ≥ b`, taken by the retraction theorem.
  have hloj' : ∀ᶠ y in 𝓝ˢ C, b ≤ momentNormSq μ K y →
      c * (momentNormSq μ K y - b) ^ (3 / 4 : ℝ) ≤ ‖mgradient I' (momentNormSq μ K) y‖ :=
    hloj.mono fun y hy hby ↦ by rwa [abs_of_nonneg (sub_nonneg.2 hby)] at hy
  exact exists_strong_deformation_retraction_negGradientStableSet_of_lojasiewicz hf
    (isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)) hC hCb hc
    (by norm_num) hloj' hCcrit

end Flow

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
