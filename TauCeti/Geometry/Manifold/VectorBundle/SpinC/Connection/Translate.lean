/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Gauge
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the determinant connection of a $`\mathrm{Spin}^c` structure

Let $`s` be a smooth $`\mathrm{Spin}^c` structure on a Riemannian vector bundle $`E \to B` of rank
$`n`, with principal $`\mathrm{Spin}^c(n)`-bundle $`P` and determinant circle bundle $`Q`. A
connection form $`A` on the orthonormal frames of $`E` and a connection form $`A'` on $`Q` give the
$`\mathrm{Spin}^c` connection form $`\omega(A, A')` on $`P`
({name}`TauCeti.SpinCStructure.connectionForm`), and with it a covariant derivative $`\nabla^{A'}`
on every bundle $`P \times_{\mathrm{Spin}^c(n)} V` associated with a representation $`V`
({name}`TauCeti.AssociatedBundle.covariantDerivative`); this is how the $`\mathrm{Spin}^c`
connection of a connection on the determinant line acts on spinors. This file computes how
$`\nabla^{A'}` changes when the circle connection $`A'` is translated by a one-form $`a` on $`B`
with values in the Lie algebra $`u(1)` of the circle, pulled back to $`Q`.

*The weight formula.* Write $`z_a(v) \in i \mathbb{R}` for the complex number the tangent vector
$`a(v)` of the circle at $`1` represents, its image under the differential of {lean}`Circle → ℂ`. If
the central circle $`z \mapsto [1, z]` of $`\mathrm{Spin}^c(n)` acts on $`V` with weight $`k`, then

$`\nabla^{A' + a}_v \sigma = \nabla^{A'}_v \sigma + (k z_a(v) / 2) \sigma(x)`

({forward}`TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply`). The
factor $`1 / 2` comes from the $`\mathrm{Spin}^c` connection form, which changes by half of $`a` in
the central direction because the determinant $`[g, z] \mapsto z^2` doubles the central circle
({name}`TauCeti.SpinCStructure.connectionForm_add_mpullback_proj`). It is not put in by hand.

*Half-spinors and the determinant line.* The central circle acts on the half-spinors with weight one
and on the determinant model with weight two. So translating the circle connection by $`a` changes
the $`\mathrm{Spin}^c` connection on the half-spinor bundles $`W^{\varepsilon}` by $`z_a / 2`, by
{forward (full := TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle)}`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle`
and the connection it induces on the determinant line $`L` of $`s` by $`z_a` itself, by
{forward (full := TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine)}`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine`.
This is the law $`\nabla_{A + a} = \nabla_A + (a / 2) \operatorname{Id}` of the $`\mathrm{Spin}^c`
connection on spinors, for the translate $`a` of the connection that the $`\mathrm{Spin}^c`
connection induces on $`L`.

*Real one-forms and gauge covariance.* For a real one-form $`\theta` on $`B`, write $`i \theta` for
the $`u(1)`-valued one-form $`\theta \xi`, where $`\xi` is the generator of $`t \mapsto \exp(i t)`.
Translating the circle connection by $`i \theta` changes the $`\mathrm{Spin}^c` connection on the
half-spinor bundles by $`i \theta / 2`
({forward (full := TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle)}`covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle`),
as translating the $`\mathrm{Spin}^c` connection form by the central lift of $`\theta` does. For a
smooth $`u : B \to U(1)` with $`u^{-1} du = i \lambda_u`, the central gauge covariance of
{module}`TauCeti.Geometry.Manifold.VectorBundle.SpinC.Gauge` therefore holds for the circle
connection: translating $`A'` by $`-2 u^{-1} du = i (-2 \lambda_u)` intertwines multiplication by
$`u` on half-spinors,

$`\nabla^{A' - 2 u^{-1} du}_v (u \psi) = u(x) \nabla^{A'}_v \psi`

({forward (full := TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul)}`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul`).

*Hermitian.* The half-spin representation is unitary, so the $`\mathrm{Spin}^c` connection on the
half-spinor bundles is compatible with their Hermitian metric,
$`d\langle \psi, \varphi \rangle(v) = \langle \nabla_v \psi, \varphi \rangle + \langle \psi, \nabla_v \varphi \rangle`
({forward}`TauCeti.SpinCStructure.mvfderiv_inner_eq_halfSpinorBundle`).

## Main results

* {forward}`TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply`: on
  a representation of central weight $`k`, translating the circle connection by $`a` changes the
  induced covariant derivative by $`k z_a / 2`.
* {forward (full := TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle)}`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle`:
  the $`\mathrm{Spin}^c` connection on the half-spinors changes by $`z_a / 2`.
* {forward (full := TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine)}`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine`:
  the connection induced on the determinant line changes by $`z_a`.
* {forward (full := TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle)}`covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle`:
  translating the circle connection by $`i \theta` changes the $`\mathrm{Spin}^c` connection on the
  half-spinors by $`i \theta / 2`.
* {forward (full := TauCeti.SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul)}`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul`:
  gauge covariance $`\nabla^{A' - 2 u^{-1} du} (u \psi) = u \nabla^{A'} \psi` on the half-spinors.
* {forward}`TauCeti.SpinCStructure.mvfderiv_inner_eq_halfSpinorBundle`: the $`\mathrm{Spin}^c`
  connection on the half-spinor bundles is Hermitian.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
* C. Okonek and A. Teleman, _Seiberg–Witten invariants and the Van de Ven conjecture_, 1995, §1.
-/

public section

noncomputable section

open Bundle Manifold CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hpos(" n ")" =>
  QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]

/-! ### Representations of central weight $`k` -/

section Weight

variable {n : ℕ} [NeZero n]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hpos(n)) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0) hpos(n)) (F' := EuclideanOrthogonal(n))
      s.frameFiber))
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n hpos(n) s.P)) (EuclideanSpace ℝ (Fin 1)) 1)

/-- *Changing the circle connection on a representation of central weight {lean}`k`.* Let the
central circle of $`\mathrm{Spin}^c(n)` act on {lean}`V` with weight {lean}`k`,
$`[1, z] \cdot w = z^k \cdot w`. Translating the connection form {lean}`A'` on the determinant
circle bundle by the pullback of a $`u(1)`-valued one-form {lean}`a` changes the covariant
derivative induced on $`P \times_{\mathrm{Spin}^c(n)} V` by the $`\mathrm{Spin}^c` connection form
by $`k / 2` times the imaginary number $`z_a(v)` that $`a(v)` represents in $`\mathbb{C}`:

$`\nabla^{A' + a}_v \sigma = \nabla^{A'}_v \sigma + (k z_a(v) / 2) \sigma(x)`. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℝ V] [DistribMulAction (spinCGroup (realCliffordForm n 0) hpos(n)) V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hpos(n)) ℝ V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hpos(n)) ℂ V]
    [ContinuousSMul (spinCGroup (realCliffordForm n 0) hpos(n)) V]
    [ContMDiffSMul IC(n) 𝓘(ℝ, V) 1 (spinCGroup (realCliffordForm n 0) hpos(n)) V] (k : ℤ)
    (hk : ∀ (z : Circle) (w : V), ofCircle _ hpos(n) z • w = ((z : ℂ) ^ k) • w)
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1)
    (σ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hpos(n)) s.P V y) {x : B}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a))
        σ x v =
      AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x v +
        ((k : ℂ) / 2 * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (a.val x ![v])) • σ x := by
  -- The coefficient map of `connectionForm_add_mpullback_proj`, read between the model spaces.
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] realSpinLieModel n × EuclideanSpace ℝ (Fin 1) :=
    (2 : ℝ)⁻¹ • (ofCircle (realCliffordForm n 0) hpos(n)).groupLieAlgebraMap (𝓡 1) IC(n)
  have h : s.connectionForm hs A
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a) =
      s.connectionForm hs A A' + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB _) (SmoothForm.mapCoeff L a) := by
    rw [SmoothForm.mpullback_mapCoeff]
    exact connectionForm_add_mpullback_proj s hs A A' a
  rw [h]
  refine AssociatedBundle.covariantDerivative_add_mpullback_proj_apply _ _ σ v fun w ↦ ?_
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  generalize (a : RoughForm IB B (EuclideanSpace ℝ (Fin 1)) 1) x ![v] = ξ
  -- `L` sends `ξ` to `ι_* ξ / 2`, which acts with the weight `k` of the representation. The value
  -- `ξ` of `a` is a tangent vector of the circle only up to unfolding, so the computation is done
  -- for a tangent vector of the circle and then applied.
  have key : ∀ η : GroupLieAlgebra (𝓡 1) Circle,
      fundamentalLinearMap IC(n) _ V (((2 : ℝ)⁻¹ •
        (ofCircle (realCliffordForm n 0) hpos(n)).groupLieAlgebraMap (𝓡 1) IC(n)) η) w =
        ((k : ℂ) / 2 * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 η) • w := by
    intro η
    have hc : ((2⁻¹ : ℝ) : ℂ) * ((k : ℂ) * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 η) =
        (k : ℂ) / 2 * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 η := by
      push_cast
      ring
    rw [_root_.smul_apply, map_smul, LinearMap.smul_apply, MonoidHom.groupLieAlgebraMap_apply,
      fundamentalLinearMap_mfderiv_ofCircle n _ k hk, ← smul_assoc, Complex.real_smul, hc]
  exact key ξ

end Weight

/-! ### The determinant line -/

section DeterminantLine

variable {n : ℕ} [NeZero n]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hpos(n)) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0) hpos(n)) (F' := EuclideanOrthogonal(n))
      s.frameFiber))
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n hpos(n) s.P)) (EuclideanSpace ℝ (Fin 1)) 1)

/-- *The connection on the determinant line changes by {lean}`a`.* Translating the circle connection
{lean}`A'` by the pullback of a $`u(1)`-valued one-form {lean}`a` changes the covariant derivative
that the $`\mathrm{Spin}^c` connection form induces on the determinant line $`L` of {lean}`s` by the
imaginary number $`z_a(v)` that $`a(v)` represents:
$`\nabla^{A' + a}_v \lambda = \nabla^{A'}_v \lambda + z_a(v) \lambda(x)`. The central circle acts on
$`L` with weight two, which cancels the factor $`1 / 2` of the $`\mathrm{Spin}^c` connection form.
-/
theorem covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) (σ : ∀ y, s.determinantLine y) {x : B}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a))
        σ x v =
      AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x v +
        mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (a.val x ![v]) • σ x := by
  rw [covariantDerivative_connectionForm_add_mpullback_proj_apply s hs A A' 2
    (fun z w ↦ by rw [DeterminantModel.ofCircle_smul, zpow_ofNat]) a σ v, Int.cast_ofNat,
    div_self two_ne_zero, one_mul]

end DeterminantLine

/-! ### The half-spinor bundles -/

section HalfSpinor

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ F)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}
  (s : SpinCStructure F E 4)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm 4 0) hpos(4)) s.P IB IC(4)]
  (hs : ContMDiff (IB.prod IC(4)) (IB.prod IO(4)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm 4 0) hpos(4)) (F' := EuclideanOrthogonal(4))
      s.frameFiber))
  (A : SmoothForm (IB.prod IO(4))
    (ManifoldTotalSpace EuclideanOrthogonal(4)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin 4)))) OrthogonalLieAlgebra(4) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos(4) s.P)) (EuclideanSpace ℝ (Fin 1)) 1)

/-- *The $`\mathrm{Spin}^c` connection on the half-spinors changes by half.* Translating the circle
connection {lean}`A'` by the pullback of a $`u(1)`-valued one-form {lean}`a`, which changes the
connection on the determinant line by $`z_a`, as in
{name}`SpinCStructure.covariantDerivative_connectionForm_add_mpullback_proj_apply_determinantLine`
changes the $`\mathrm{Spin}^c` connection on the half-spinor bundle $`W^{\varepsilon}` by half of
it:

$`\nabla^{A' + a}_v \psi = \nabla^{A'}_v \psi + (z_a(v) / 2) \psi(x)`. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) {x : B} (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a))
        ψ x v =
      AssociatedBundle.covariantDerivative (s.connectionForm hs A A') ψ x v +
        (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (a.val x ![v]) / 2) • ψ x := by
  rw [covariantDerivative_connectionForm_add_mpullback_proj_apply s hs A A' 1
    (fun z w ↦ by rw [Orientation.HalfSpinModel.ofCircle_smul, zpow_one]) a ψ v, Int.cast_one,
    one_div_mul_eq_div]

/-- *The $`\mathrm{Spin}^c` connection on the half-spinors is Hermitian.* For connection forms
{lean}`A` on the orthonormal frames of {lean}`E` and {lean}`A'` on the determinant circle bundle,
the $`\mathrm{Spin}^c` connection on the half-spinor bundle $`W^{\varepsilon}` is compatible with
its Hermitian metric: for sections {lean}`ψ` and {lean}`φ` differentiable at {lean}`x`,

$`d\langle \psi, \varphi \rangle(v) = \langle \nabla_v \psi, \varphi \rangle + \langle \psi, \nabla_v \varphi \rangle`.
-/
theorem mvfderiv_inner_eq_halfSpinorBundle (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (φ y)) x)
    (v : TangentSpace IB x) :
    mvfderiv IB (fun y ↦ ⟪ψ y, φ y⟫_ℂ) x v =
      ⟪AssociatedBundle.covariantDerivative (s.connectionForm hs A A') ψ x v, φ x⟫_ℂ +
        ⟪ψ x, AssociatedBundle.covariantDerivative (s.connectionForm hs A A') φ x v⟫_ℂ :=
  AssociatedBundle.mvfderiv_inner_eq (s.isConnectionForm_connectionForm hs A A' hA hA') hψ hφ v

/-- *The $`\mathrm{Spin}^c` connection on the half-spinors changes by $`i \theta / 2`.* For a real
one-form {lean}`θ` on {lean}`B`, translating the circle connection {lean}`A'` by the pullback of the
$`u(1)`-valued one-form $`i \theta = \theta \xi`, $`\xi` the generator of $`t \mapsto \exp(i t)`,
which changes the connection on the determinant line by $`i \theta`, changes the $`\mathrm{Spin}^c`
connection on the half-spinor bundle $`W^{\varepsilon}` by half of it:
$`\nabla^{A' + i \theta}_v \psi = \nabla^{A'}_v \psi + (i \theta(v) / 2) \psi(x)`. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle
    (θ : SmoothForm IB B ℝ 1) (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y) {x : B}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ))) ψ x v =
      AssociatedBundle.covariantDerivative (s.connectionForm hs A A') ψ x v +
        ((θ.val x ![v] : ℂ) / 2 * Complex.I) • ψ x := by
  rw [covariantDerivative_connectionForm_add_mpullback_proj_apply_halfSpinorBundle]
  congr 2
  -- Read in `ℂ`, the value `θ(v) ξ` of `i θ` is `θ(v) i`.
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, mvfderiv_coe_realToCircleLieAlgebra]
  ring

/-- *Gauge covariance of the $`\mathrm{Spin}^c` connection on the half-spinors.* For a smooth map
$`u : B \to U(1)`, with $`u^{-1} du = i \lambda_u`, translating the circle connection {lean}`A'` by
the pullback of $`-2 u^{-1} du = i (-2 \lambda_u)`, which changes the connection on the determinant
line by $`-2 u^{-1} du`, intertwines multiplication by {lean}`u` on sections of the half-spinor
bundle $`W^{\varepsilon}`: $`\nabla^{A' - 2 u^{-1} du}_v (u \psi) = u(x) \nabla^{A'}_v \psi` for a
section {lean}`ψ` differentiable at {lean}`x`. -/
theorem covariantDerivative_connectionForm_add_mpullback_proj_circleLogDeriv_smul
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • u.circleLogDeriv))))
        (fun y ↦ (u y : ℂ) • ψ y) x v =
      (u x : ℂ) • AssociatedBundle.covariantDerivative (s.connectionForm hs A A') ψ x v := by
  -- Translating the `Spinᶜ` connection form by the central lift of `-2 λ_u` intertwines `u`
  -- (`covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul`), and it
  -- changes the connection on half-spinors by the same `-i λ_u` as translating `A'` by
  -- `i (-2 λ_u)`.
  have hk : ∀ (z : Circle) (w : o.HalfSpinModel hQ b ρ hρ ε),
      ofCircle _ hpos(4) z • w = ((z : ℂ) ^ (1 : ℤ)) • w := fun z w ↦ by
    rw [Orientation.HalfSpinModel.ofCircle_smul, zpow_one]
  have h := covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul 1 hk
    (s.isConnectionForm_connectionForm hs A A' hA hA') u hψ v
  rw [AssociatedBundle.covariantDerivative_add_mpullback_proj_apply _ _ _ v
    (fundamentalLinearMap_realDetLiftForm_apply 4 hpos(4) 1 hk _ x ![v])] at h
  simp only [zpow_one] at h
  rw [covariantDerivative_connectionForm_add_mpullback_proj_mapCoeff_apply_halfSpinorBundle, ← h]
  congr 2
  push_cast
  ring

end HalfSpinor

end TauCeti.SpinCStructure
