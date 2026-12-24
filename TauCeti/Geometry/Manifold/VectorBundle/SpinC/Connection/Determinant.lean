/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Equivariant
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Spin}^c` connections are compatible with the connection on the determinant line

Let $`E \to B` be a smooth Riemannian vector bundle of rank $`n`, with orthonormal frame bundle
$`\operatorname{Fr}(E)`, and let $`s` be a smooth $`\operatorname{Spin}^c` structure on $`E`: a
principal $`\operatorname{Spin}^c(n)`-bundle $`P` with a smooth frame map
$`f : P \to \operatorname{Fr}(E)`, equivariant along the rotation part
$`\pi : \operatorname{Spin}^c(n) \to O(n)`. Its determinant circle bundle is
$`Q = P \times_{\det} U(1)` ({name}`TauCeti.PrincipalBundle.spinCDetCircleBundle`), the extension of
$`P` along the determinant character $`\det [s, z] = z^2`, and $`\iota : p \mapsto [p, 1]` is the
canonical map $`P \to Q`, equivariant along $`\det`. A connection form $`A` on
$`\operatorname{Fr}(E)` and a connection form $`A'` on $`Q` give the $`\operatorname{Spin}^c`
connection form $`\omega` on $`P` ({name}`TauCeti.SpinCStructure.connectionForm`).

*The determinant part of $`\omega`.* Reading $`\omega` through the differential $`d\det` of the
determinant gives the pullback of $`A'` along $`\iota`:

$`\iota^* A' = d\det \circ \omega`

({forward}`TauCeti.SpinCStructure.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm`). This is
the determinant counterpart of the rotation part $`f^* A = d\pi \circ \omega`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Clifford")}`TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm`).

*The determinant line.* For every representation $`W` of $`U(1)` on which
$`\operatorname{Spin}^c(n)` acts through $`\det`, the map $`\iota` identifies
$`P \times_{\operatorname{Spin}^c(n)} W` with $`Q \times_{U(1)} W`, $`[p, w] \mapsto [[p, 1], w]`
({name}`TauCeti.AssociatedBundle.equivOfEquivariant`), and the covariant derivatives induced by
$`\omega` and by $`A'` agree under this identification
({forward}`TauCeti.SpinCStructure.covariantDerivative_equivOfEquivariant_inl_connectionForm`). The
determinant line $`L = P \times_{\det} \mathbb{C}` of $`s`
({name}`TauCeti.SpinCStructure.determinantLine`) is such a bundle: its model $`\mathbb{C}` is the
standard line of $`U(1)`, on which $`\operatorname{Spin}^c(n)` acts through $`\det`
({name}`TauCeti.SpinCStructure.DeterminantModel.smul_eq_det_smul`). So the connection that the
$`\operatorname{Spin}^c` connection induces on $`L` is the connection of $`A'` on the line
$`Q \times_{U(1)} \mathbb{C}` associated with $`Q` by the standard character
({forward}`TauCeti.SpinCStructure.covariantDerivative_determinantLine_connectionForm`): the
$`\operatorname{Spin}^c` connection is compatible with the unitary connection on the determinant
line.

## Main results

* {forward}`TauCeti.SpinCStructure.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm`: the
  determinant part of the $`\operatorname{Spin}^c` connection form is the pullback of the circle
  connection.
* {forward}`TauCeti.SpinCStructure.covariantDerivative_equivOfEquivariant_inl_connectionForm`: the
  $`\operatorname{Spin}^c` connection and the circle connection induce the same covariant derivative
  on representations of $`U(1)`.
* {forward}`TauCeti.SpinCStructure.covariantDerivative_determinantLine_connectionForm`: the
  $`\operatorname{Spin}^c` connection induces the circle connection on the determinant line.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The canonical map `p ↦ [p, 1]` from the principal bundle of a `Spinᶜ` structure to its
determinant circle bundle. -/
local notation "detInl(" n ")" =>
  fun b p ↦ Extend.inl (ContinuousMonoidHom.toMonoidHom (detContinuousMonoidHom
    (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))
    (ContinuousMonoidHom.continuous_toFun (detContinuousMonoidHom (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))
    (b := b) p

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1)

/-- *The determinant part of the $`\operatorname{Spin}^c` connection form is the circle connection.*
The $`\operatorname{Spin}^c` connection form $`\omega` of {lean}`A` and {lean}`A'`, read through the
differential $`d\det` of the determinant character $`\det : \operatorname{Spin}^c(n) \to U(1)`, is
the pullback of {lean}`A'` along the canonical map $`\iota : p \mapsto [p, 1]` from $`P` to the
determinant circle bundle:

$`\iota^* A' = d\det \circ \omega`.

So $`\omega` and {lean}`A'` are related by {name}`ι` in the sense of
{name}`TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`. -/
theorem mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm :
    SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ) A' =
      SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := EuclideanSpace ℝ (Fin 1))
        ((det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC(n) (𝓡 1))
        (s.connectionForm hs A A') := by
  have hf := (contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs
  -- The second component of `e ∘ ω` is the pullback of `A'` along `p ↦ (frame of p, [p, 1])`
  -- followed by the second projection, which is `ι`.
  have h₁ : SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
      (s.connectionForm hs A A') =
        SmoothForm.mpullback _ hf
          (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd A') :=
    (congrArg _ (s.connectionForm_eq_liftForm hs A A')).trans
      (FiberProd.mapCoeff_snd_comp_liftForm hf _ A A')
  have h₂ : SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
      A' = SmoothForm.mpullback _ hf
        (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd A') := by
    rw [SmoothForm.mpullback_mpullback]
    refine SmoothForm.mpullback_congr _ _ ?_ _
    rw [← ManifoldTotalSpace.fiberwiseMap_comp]
    exact congrArg fiberwiseMap (funext fun b ↦ funext fun p ↦
      (snd_spinCToProdDetCircle n hQ s.frameFiber b p).symm)
  -- `d det` is the second component of `e`.
  exact h₂.trans (h₁.symm.trans (congrArg (fun L ↦ SmoothForm.mapCoeff L
    (s.connectionForm hs A A')) (groupLieAlgebraMap_det n hQ).symm))

section Representation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ W]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [ContMDiffSMul IC(n) 𝓘(ℝ, W) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [DistribMulAction Circle W] [SMulCommClass Circle ℝ W] [ContinuousSMul Circle W]
  [ContMDiffSMul (𝓡 1) 𝓘(ℝ, W) 1 Circle W]

/-- *The $`\operatorname{Spin}^c` connection induces the circle connection.* Let {lean}`W` be a
representation of $`U(1)` on which $`\operatorname{Spin}^c(n)` acts through its determinant
{name}`det`. The canonical map $`\iota : p \mapsto [p, 1]` identifies
$`P \times_{\operatorname{Spin}^c(n)} W` with $`Q \times_{U(1)} W`, $`[p, w] \mapsto [[p, 1], w]`
({name}`TauCeti.AssociatedBundle.equivOfEquivariant`), where $`Q` is the determinant circle bundle.
For connection forms {lean}`A` on $`\operatorname{Fr}(E)` and {lean}`A'` on $`Q`, with
$`\operatorname{Spin}^c` connection form $`\omega`, and a section {lean}`σ` of
$`P \times_{\operatorname{Spin}^c(n)} W` differentiable at {lean}`x`,

$`\nabla^{A'}_X (\iota_* \sigma) = \iota_* (\nabla^\omega_X \sigma)`. -/
theorem covariantDerivative_equivOfEquivariant_inl_connectionForm
    (hW : ∀ (g : spinCGroup (realCliffordForm n 0) hQ) (w : W), g • w = det _ hQ g • w)
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {σ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) s.P W y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, W)) (fun y ↦ TotalSpace.mk' W y (σ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A'
        (fun y ↦ AssociatedBundle.equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
          (det _ hQ) detInl(n) (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ) hW y (σ y)) x X =
      AssociatedBundle.equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
        (det _ hQ) detInl(n) (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ) hW x
        (AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x X) :=
  AssociatedBundle.covariantDerivative_equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
    (det _ hQ) ((contMDiff_realDet n hQ).mdifferentiableAt (by simp)) detInl(n)
    (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ)
    (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ) hW
    (s.isConnectionForm_connectionForm hs A A' hA hA') hA'
    (s.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm hs A A') hσ X

end Representation

/-- *The $`\operatorname{Spin}^c` connection induces the circle connection on the determinant line.*
The canonical map $`\iota : p \mapsto [p, 1]` identifies the determinant line
$`L = P \times_{\det} \mathbb{C}` of {lean}`s` with the line $`Q \times_{U(1)} \mathbb{C}`
associated with the determinant circle bundle $`Q` by the standard character,
$`[p, w] \mapsto [[p, 1], w]`. For connection forms {lean}`A` on $`\operatorname{Fr}(E)` and
{lean}`A'` on $`Q`, with $`\operatorname{Spin}^c` connection form $`\omega`, and a section {lean}`σ`
of $`L` differentiable at {lean}`x`,

$`\nabla^{A'}_X (\iota_* \sigma) = \iota_* (\nabla^\omega_X \sigma)`:

the connection that the $`\operatorname{Spin}^c` connection induces on its determinant line is
{lean}`A'`. -/
theorem covariantDerivative_determinantLine_connectionForm
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') {σ : ∀ y, s.determinantLine y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DeterminantModel n))
      (fun y ↦ TotalSpace.mk' (DeterminantModel n) y (σ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A'
        (fun y ↦ AssociatedBundle.equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
          (det _ hQ) detInl(n) (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ)
          DeterminantModel.smul_eq_det_smul y (σ y)) x X =
      AssociatedBundle.equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
        (det _ hQ) detInl(n) (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ)
        DeterminantModel.smul_eq_det_smul x
        (AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x X) :=
  covariantDerivative_equivOfEquivariant_inl_connectionForm s hs A A'
    DeterminantModel.smul_eq_det_smul hA hA' hσ X

end TauCeti.SpinCStructure
