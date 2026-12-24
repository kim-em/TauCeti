/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Connection
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Geometry.Lie.FundamentalVectorField.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The connection form of a metric connection induces the connection

Let $`E \to B` be a smooth Riemannian vector bundle of rank $`n` with a metric-compatible
$`C^{\infty}` covariant derivative $`\nabla`, and let $`V` be a real inner product space of
dimension $`n`. The orthonormal frames linear isometric equivalences from $`V` to $`E_b` form a
smooth principal bundle $`\operatorname{Fr}(E)` with structure group the orthogonal group
$`O(V) = \operatorname{unitary}(V \to_{L[\mathbb{R}]} V)` ({name}`unitary`), and $`\nabla`
determines a connection form $`\omega` on it
({name}`CovariantDerivative.orthonormalFrameConnectionForm`), whose local potential along a smooth
local orthonormal frame $`s` is the connection matrix $`\Gamma_s` of $`\nabla`. Conversely,
$`\omega` induces a covariant derivative $`\nabla^{\omega}` on every associated vector bundle
({name}`TauCeti.AssociatedBundle.covariantDerivative`), in particular on the bundle
$`\operatorname{Fr}(E) \times_{O(V)} V` associated with the defining representation of $`O(V)`. That
bundle is $`E` again: evaluating frames on vectors, $`[\varphi, v] \mapsto \varphi v`, identifies
its fibres with those of $`E` by linear isometries $`\Phi_b`
({name}`TauCeti.OrthonormalFrameBundle.associatedLinearIsometryEquiv`).

This file proves that under this identification the induced covariant derivative is $`\nabla`:

$`\Phi_x(\nabla^{\omega}_X \sigma) = \nabla_X(\Phi \sigma)`

for every section $`\sigma` of $`\operatorname{Fr}(E) \times_{O(V)} V` differentiable at $`x`
({forward (full := CovariantDerivative.associatedLinearIsometryEquiv_covariantDerivative_orthonormalFrameConnectionForm)}`associatedLinearIsometryEquiv_covariantDerivative_orthonormalFrameConnectionForm`,
in the namespace {name}`CovariantDerivative`), equivalently
$`\nabla^{\omega}_X(\Phi^{-1} \tau) = \Phi^{-1}(\nabla_X \tau)` for every section $`\tau` of $`E`
differentiable at $`x`
({forward (full := CovariantDerivative.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm)}`covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm`,
in the namespace {name}`CovariantDerivative`). So the connection on $`E` is recovered from its
connection form on the orthonormal frame bundle. Applied to the Levi-Civita connection of a
Riemannian manifold, which is metric-compatible, this says that the Levi-Civita connection is the
connection induced by the Levi-Civita connection form.

*Proof.* Near $`x`, read a section $`\tau` of $`E` in a smooth local orthonormal frame $`s`, the
Gram–Schmidt frame of the chart at $`x`, as $`\tau = s \cdot u` with $`u = s^{-1} \tau : B \to V`.
Then $`\Phi^{-1} \tau = [s, u]`, and the local expression of the induced connection
({name}`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`) gives
$`\nabla^{\omega}(\Phi^{-1} \tau) = [s, du + (s^* \omega)_V u]`. The infinitesimal action of the Lie
algebra of $`O(V)` on $`V` is that of the skew-adjoint endomorphisms
({name}`TauCeti.fundamentalLinearMap_unitary_apply`), and $`s^* \omega` is the connection matrix
$`\Gamma_s`
({name}`CovariantDerivative.coe_lieAlgebraEquiv_mpullback_orthonormalFrameConnectionForm`), so this
is $`[s, du + \Gamma_s u]`, which $`\Phi` sends to
$`s(du + \Gamma_s u) = \nabla(s \cdot u) = \nabla \tau`
({name}`CovariantDerivative.frame_mvfderiv_add_orthonormalFrameConnectionMatrix_apply`).

## Main results

* {forward (full := CovariantDerivative.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm)}`covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm`
  (in the namespace {name}`CovariantDerivative`): the connection induced on
  $`\operatorname{Fr}(E) \times_{O(V)} V` by the connection form of $`\nabla` is $`\nabla`, read on
  sections of $`E`.
* {forward (full := CovariantDerivative.associatedLinearIsometryEquiv_covariantDerivative_orthonormalFrameConnectionForm)}`associatedLinearIsometryEquiv_covariantDerivative_orthonormalFrameConnectionForm`
  (in the namespace {name}`CovariantDerivative`): the same, read on sections of the associated
  bundle.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter III, §1 (the covariant derivative on $`E` determined by the connection in its bundle of
  frames) and Chapter IV, §2 (the Levi-Civita connection).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer, 1993,
  §11.10 (induced connections).
-/

public section

noncomputable section

open Bundle Filter Manifold TauCeti TauCeti.OrthonormalFrameBundle
open scoped ContDiff Manifold Topology InnerProductSpace

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace CovariantDerivative

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (Module.finrank ℝ V = Module.finrank ℝ F)]
  (cov : CovariantDerivative IB F E) [ContMDiffCovariantDerivative cov ∞]

variable (V) in
/-- *The connection form of a metric connection induces the connection*, read on sections of
{lean}`E`. Let $`\Phi_b` identify the fibres of the bundle $`\operatorname{Fr}(E) \times_{O(V)} V`
associated with the orthonormal frame bundle with those of {lean}`E`,
$`[\varphi, v] \mapsto \varphi v`. For a section {lean}`τ` of {lean}`E` differentiable at {lean}`x`,
the covariant derivative that the connection form of $`\nabla` induces on
$`\operatorname{Fr}(E) \times_{O(V)} V` satisfies
$`\nabla^{\omega}_X(\Phi^{-1} \tau) = \Phi^{-1}(\nabla_X \tau)` at {lean}`x`. -/
theorem covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm
    (hcov : cov.IsMetricCompatible) {τ : ∀ y, E y} {x : B} (hτ : MDiffAt (T% τ) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov)
        (fun y ↦ (associatedLinearIsometryEquiv ℝ F E V y).symm (τ y)) x X =
      (associatedLinearIsometryEquiv ℝ F E V x).symm (cov τ x X) := by
  -- The Gram–Schmidt frame `s` of the chart of `E` at `x`, a smooth local orthonormal frame.
  let e := trivializationAt F E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
  let o := (stdOrthonormalBasis ℝ V).reindex (finCongr (Fact.out :
    Module.finrank ℝ V = Module.finrank ℝ F))
  let s : ∀ y, Fiber ℝ F E V y := fun y ↦ .ofFrame (e.orthonormalFrameAt (Module.finBasis ℝ F) o y)
  have hs : ContMDiffOn IB (IB.prod (Unitary.model (V →L[ℝ] V))) ∞
      (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, s y⟩)
      e.baseSet :=
    e.contMDiffOn_orthonormalFrameAt (Module.finBasis ℝ F) o
  have hsx := ((hs x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hframe (w : V) : MDiffAt (T% fun y ↦ (s y).frame w) x :=
    (((contMDiffOn_totalSpace_iff.1 hs w) x hx).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  -- The coordinates `u = s⁻¹ τ` of `τ` in the frame, `u = ∑ₖ ⟪s oₖ, τ⟫ • oₖ`.
  set u : B → V := fun y ↦ (s y).frame.symm (τ y)
  have hu : MDiffAt u x := by
    have hu' : u = ∑ k, fun y ↦ ⟪(s y).frame (o k), τ y⟫_ℝ • o k := by
      funext y
      simp only [u, Finset.sum_apply, LinearIsometryEquiv.symm_apply_eq_sum_inner _ o]
    rw [hu']
    exact MDifferentiableAt.sum fun k _ ↦
      ((hframe (o k)).inner_bundle hτ).smul mdifferentiableAt_const
  have hτu : (fun y ↦ (s y).frame (u y)) = τ :=
    funext fun y ↦ LinearIsometryEquiv.apply_symm_apply _ _
  rw [AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk
      (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hsx hu
      (.of_forall fun y ↦ associatedLinearIsometryEquiv_symm_apply (s y) (τ y)) X,
    associatedLinearIsometryEquiv_symm_apply (s x)]
  congr 1
  rw [LinearIsometryEquiv.eq_symm_apply, ← hτu,
    ← cov.frame_mvfderiv_add_orthonormalFrameConnectionMatrix_apply hframe hu X]
  -- The local potential acts on `V` through the connection matrix.
  refine congrArg (fun w ↦ (s x).frame (mvfderiv IB u x X + w)) ?_
  exact (fundamentalLinearMap_unitary_apply _ _).trans <| by
    rw [cov.coe_lieAlgebraEquiv_mpullback_orthonormalFrameConnectionForm hcov e.open_baseSet hs hx
      X]

/-- *The connection form of a metric connection induces the connection*, read on sections of the
associated bundle. Let $`\Phi_b` identify the fibres of the bundle
$`\operatorname{Fr}(E) \times_{O(V)} V` associated with the orthonormal frame bundle with those of
{lean}`E`, $`[\varphi, v] \mapsto \varphi v`. For a section {lean}`σ` of
$`\operatorname{Fr}(E) \times_{O(V)} V` differentiable at {lean}`x`, the covariant derivative that
the connection form of $`\nabla` induces on $`\operatorname{Fr}(E) \times_{O(V)} V` satisfies
$`\Phi_x(\nabla^{\omega}_X \sigma) = \nabla_X(\Phi \sigma)` at {lean}`x`. -/
theorem associatedLinearIsometryEquiv_covariantDerivative_orthonormalFrameConnectionForm
    (hcov : cov.IsMetricCompatible)
    {σ : ∀ y, AssociatedBundle (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) V y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y (σ y)) x)
    (X : TangentSpace IB x) :
    associatedLinearIsometryEquiv ℝ F E V x
        (AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov) σ x X) =
      cov (fun y ↦ associatedLinearIsometryEquiv ℝ F E V y (σ y)) x X := by
  -- `Φ σ` is differentiable, since `Φ` is a diffeomorphism of total spaces.
  have hτ : MDiffAt (T% fun y ↦ associatedLinearIsometryEquiv ℝ F E V y (σ y)) x :=
    (mdifferentiableAt_associatedLinearIsometryEquiv_iff (n := ∞) (by simp)).2 hσ
  have h :=
    cov.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm V
      hcov hτ X
  simp only [LinearIsometryEquiv.symm_apply_apply] at h
  rw [h, LinearIsometryEquiv.apply_symm_apply]

end CovariantDerivative
