/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Principal
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Equivariant
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Connection.Associated
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Spin}^c` connections are compatible with the frame connection and Clifford
multiplication

Let $`E \to B` be a smooth Riemannian vector bundle of rank $`n`, with orthonormal frame bundle
$`\operatorname{Fr}(E)` and structure group $`O(n)`, and let $`s` be a smooth
$`\operatorname{Spin}^c` structure on $`E`, a principal $`\operatorname{Spin}^c(n)`-bundle $`P` with
a smooth frame map $`P \to \operatorname{Fr}(E)` equivariant along the rotation part
$`\pi : \operatorname{Spin}^c(n) \to SO(n) \subseteq O(n)`. A connection form $`A` on
$`\operatorname{Fr}(E)` and a connection form $`A'` on the determinant circle bundle give the
$`\operatorname{Spin}^c` connection form $`\omega` on $`P`
({name}`TauCeti.SpinCStructure.connectionForm`).

*The rotation part of $`\omega`.* Reading $`\omega` through the differential $`d\pi` of the rotation
part gives the pullback of $`A` along the frame map
({forward}`TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm`):
$`\omega` and $`A` are related by the frame map, whatever $`A'` is.

*Vectors.* Consequently, for every representation $`W` of $`O(n)`, on which
$`\operatorname{Spin}^c(n)` acts through $`\pi`, the frame map identifies
$`P \times_{\operatorname{Spin}^c(n)} W` with $`\operatorname{Fr}(E) \times_{O(n)} W`, and the
covariant derivatives induced by $`\omega` and by $`A` agree under this identification
({forward}`TauCeti.SpinCStructure.covariantDerivative_equivOfEquivariant_connectionForm`). For the
defining representation $`W = \mathbb{R}^n`, $`\operatorname{Fr}(E) \times_{O(n)} \mathbb{R}^n` is
$`E` itself, and when $`A` is the connection form of a metric connection $`\nabla` on $`E`, for
instance the Levi-Civita connection of a Riemannian manifold with $`E = TB`, the connection induced
by $`A` is $`\nabla`. So, writing
$`\Psi_x : E(x) \simeq P \times_{\operatorname{Spin}^c(n)} \mathbb{R}^n` for the composite
identification, the connection that $`\omega` induces on vectors is $`\nabla`:

$`\nabla^\omega_X (\Psi Y) = \Psi (\nabla_X Y)`

({forward}`TauCeti.SpinCStructure.covariantDerivative_connectionForm_orthonormalFrameConnectionForm`).
The identification $`\Psi` is smooth as a map of total spaces, since the frame map is
({forward}`TauCeti.SpinCStructure.contMDiff_totalSpace_equivOfEquivariant_symm`).

*Clifford compatibility.* Let $`\beta : \mathbb{R}^n \times S \to S` be a
$`\operatorname{Spin}^c(n)`-equivariant bilinear map, such as Clifford multiplication of vectors on
spinors, and $`c(Y) \psi = \beta(\Psi Y, \psi)` the Clifford multiplication it induces on
$`P \times_{\operatorname{Spin}^c(n)} S`. Then the $`\operatorname{Spin}^c` connection on
$`P \times_{\operatorname{Spin}^c(n)} S` satisfies the Leibniz rule

$`\nabla^\omega_X (c(Y) \psi) = c(\nabla_X Y) \psi + c(Y) \nabla^\omega_X \psi`

({forward}`TauCeti.SpinCStructure.covariantDerivative_bilinearMap_connectionForm`): the
$`\operatorname{Spin}^c` connection is compatible with Clifford multiplication and with the
Levi-Civita connection. This holds for every connection $`A'` on the determinant line: the central
circle of $`\operatorname{Spin}^c(n)`, through which $`A'` enters, acts trivially on vectors.

## Main results

* {forward}`TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm`:
  the rotation part of the $`\operatorname{Spin}^c` connection form is the pullback of the frame
  connection.
* {forward}`TauCeti.SpinCStructure.covariantDerivative_equivOfEquivariant_connectionForm`: the
  $`\operatorname{Spin}^c` connection and the frame connection induce the same covariant derivative
  on representations of $`O(n)`.
* {forward}`TauCeti.SpinCStructure.contMDiff_totalSpace_equivOfEquivariant_symm`: the identification
  of $`E` with $`P \times_{\operatorname{Spin}^c(n)} \mathbb{R}^n` is smooth.
* {forward}`TauCeti.SpinCStructure.covariantDerivative_connectionForm_orthonormalFrameConnectionForm`:
  for the connection form of a metric connection $`\nabla`, the $`\operatorname{Spin}^c` connection
  induces $`\nabla` on vectors.
* {forward}`TauCeti.SpinCStructure.covariantDerivative_bilinearMap_connectionForm`: the
  $`\operatorname{Spin}^c` connection is compatible with Clifford multiplication.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, Theorem 4.14 and Appendix D.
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

/-- The rotation part `π : Spinᶜ(n) → SO(n) ⊆ O(n)`, along which the frame map of a `Spinᶜ`
structure is equivariant. -/
local notation "rot(" n ")" =>
  ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.comp
    (realCliffordSpecialOrthogonalToOrthogonal n) (realToSpecialOrthogonalRange n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))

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

/-- *The rotation part of the $`\operatorname{Spin}^c` connection form is the frame connection.* The
$`\operatorname{Spin}^c` connection form $`\omega` of {lean}`A` and {lean}`A'`, read through the
differential $`d\pi` of the rotation part $`\pi : \operatorname{Spin}^c(n) \to O(n)`, is the
pullback of {lean}`A` along the frame map $`f` of {lean}`s`:

$`f^* A = d\pi \circ \omega`.

So $`\omega` and {lean}`A` are related by $`f` in the sense of
{name}`TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`. -/
theorem mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm :
    SmoothForm.mpullback _ hs A =
      SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := OrthogonalLieAlgebra(n)) (rot(n).groupLieAlgebraMap IC(n) IO(n))
        (s.connectionForm hs A A') := by
  have hf := (contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs
  -- The first component of `e ∘ ω` is the pullback of `A` along `f : p ↦ (frame of p, [p, 1])`
  -- followed by the first projection, which is the frame map.
  have h₁ : SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
      ((ContinuousLinearMap.fst ℝ _ _).comp
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
      (s.connectionForm hs A A') =
        SmoothForm.mpullback _ hf
          (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst A) := by
    exact (congrArg _ (s.connectionForm_eq_liftForm hs A A')).trans
      (FiberProd.mapCoeff_fst_comp_liftForm hf _ A A')
  have h₂ : SmoothForm.mpullback _ hs A =
      SmoothForm.mpullback _ hf
        (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst A) := by
    rw [SmoothForm.mpullback_mpullback]
    refine SmoothForm.mpullback_congr _ _ ?_ _
    rw [← ManifoldTotalSpace.fiberwiseMap_comp]
    exact congrArg fiberwiseMap (funext fun b ↦ funext fun p ↦
      (fst_spinCToProdDetCircle n hQ s.frameFiber b p).symm)
  -- `dπ` is the first component of `e` (`rw [h₁]` fails: the coefficient map `pr₁ ∘ e` lands in
  -- `o(n)` read as a factor of the Lie algebra of `O(n) × U(1)`, which is the model space only up
  -- to unfolding).
  exact h₂.trans (h₁.symm.trans (congrArg (fun L ↦ SmoothForm.mapCoeff L
    (s.connectionForm hs A A')) (groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp
      n hQ).symm))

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
  [DistribMulAction EuclideanOrthogonal(n) W] [SMulCommClass EuclideanOrthogonal(n) ℝ W]
  [ContinuousSMul EuclideanOrthogonal(n) W] [ContMDiffSMul IO(n) 𝓘(ℝ, W) 1 EuclideanOrthogonal(n) W]

/-- *The $`\operatorname{Spin}^c` connection induces the frame connection.* Let {lean}`W` be a
representation of $`O(n)` on which $`\operatorname{Spin}^c(n)` acts through its rotation part
$`\pi`. The frame map $`f` of {lean}`s` identifies $`P \times_{\operatorname{Spin}^c(n)} W` with
$`\operatorname{Fr}(E) \times_{O(n)} W`, $`[p, w] \mapsto [f p, w]`
({name}`TauCeti.AssociatedBundle.equivOfEquivariant`). For connection forms {lean}`A` on
$`\operatorname{Fr}(E)` and {lean}`A'` on the determinant circle bundle, with
$`\operatorname{Spin}^c` connection form $`\omega`, and a section {lean}`σ` of
$`P \times_{\operatorname{Spin}^c(n)} W` differentiable at {lean}`x`,

$`\nabla^A_X (f_* \sigma) = f_* (\nabla^\omega_X \sigma)`. -/
theorem covariantDerivative_equivOfEquivariant_connectionForm
    (hW : ∀ (g : spinCGroup (realCliffordForm n 0) hQ) (w : W), g • w = rot(n) g • w)
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {σ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) s.P W y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, W)) (fun y ↦ TotalSpace.mk' W y (σ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A
        (fun y ↦ AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hW y
          (σ y)) x X =
      AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hW x
        (AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x X) :=
  AssociatedBundle.covariantDerivative_equivOfEquivariant rot(n)
    ((contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange
      n hQ).mdifferentiableAt (by simp)) s.frameFiber s.frameFiber_op_smul hs hW
    (s.isConnectionForm_connectionForm hs A A' hA hA') hA
    (s.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm hs A A') hσ X

end Representation

/-! ### Vectors and Clifford multiplication -/

section Vector

variable [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ
    (EuclideanSpace ℝ (Fin n))]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))]
  [ContMDiffSMul IC(n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))]
  (hV : ∀ (g : spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (v : EuclideanSpace ℝ (Fin n)), g • v = rot(n) g • v)

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ
    (EuclideanSpace ℝ (Fin n))]
  [ContMDiffSMul IC(n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))] in
include hs in
/-- *The vectors as a smooth bundle map.* The identification
$`\Psi_y : E(y) \simeq P \times_{\operatorname{Spin}^c(n)} \mathbb{R}^n`, through
$`\operatorname{Fr}(E) \times_{O(n)} \mathbb{R}^n` and the frame map, is smooth as a map of total
spaces $`v \mapsto \Psi_{\pi v} v`. -/
theorem contMDiff_totalSpace_equivOfEquivariant_symm :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun v : TotalSpace F E ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) v.proj
        ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV
          v.proj).symm
          ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) v.proj).symm
            v.snd))) := by
  have hs' : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
      (fun x ↦ ManifoldTotalSpace.homeomorph EuclideanOrthogonal(n)
        (Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))
        ⟨((ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) s.P).symm x).proj,
          s.frameFiber _
            ((ManifoldTotalSpace.homeomorph (spinCGroup (realCliffordForm n 0) hQ) s.P).symm
              x).snd⟩) := by
    rw [← ManifoldTotalSpace.fiberwiseMap_eq]
    exact hs
  -- Along `E ≃ Fr(E) ×_{O(n)} ℝⁿ`, then across to the charts through the fibre, then along the
  -- inverse of the smooth comparison `P ×_{Spinᶜ(n)} ℝⁿ ≃ Fr(E) ×_{O(n)} ℝⁿ`, and back.
  have h := (ManifoldTotalSpace.contMDiff_homeomorph_symm ∞ (EuclideanSpace ℝ (Fin n)) _ IB).comp
    ((AssociatedBundle.diffeomorphOfEquivariant (IF := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) rot(n)
      s.frameFiber s.frameFiber_op_smul hs' hV).symm.contMDiff.comp
      ((ManifoldTotalSpace.contMDiff_homeomorph ∞ (EuclideanSpace ℝ (Fin n)) _ IB).comp
        (associatedBundleDiffeomorph ∞ IB F E (EuclideanSpace ℝ (Fin n))).symm.contMDiff))
  refine h.congr fun v ↦ ?_
  simp only [Function.comp_apply, associatedBundleDiffeomorph_symm_apply,
    AssociatedBundle.homeomorph_symm_diffeomorphOfEquivariant_symm_apply]
  -- The base point occurs in the type of the fibre component, so `simp` cannot rewrite it.
  rw [Homeomorph.symm_apply_apply]

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ
    (EuclideanSpace ℝ (Fin n))]
  [ContMDiffSMul IC(n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
    (EuclideanSpace ℝ (Fin n))] in
include hs in
/-- A section {lean}`Y` of {lean}`E` differentiable at {lean}`x` gives the section $`\Psi Y` of
$`P \times_{\operatorname{Spin}^c(n)} \mathbb{R}^n` differentiable at {lean}`x`, where $`\Psi`
identifies {lean}`E` with $`\operatorname{Fr}(E) \times_{O(n)} \mathbb{R}^n` and then with
$`P \times_{\operatorname{Spin}^c(n)} \mathbb{R}^n` through the frame map. -/
private theorem mdifferentiableAt_equivOfEquivariant_symm {Y : ∀ y, E y} {x : B}
    (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV y).symm
          ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) y).symm (Y y)))) x :=
  ((contMDiff_totalSpace_equivOfEquivariant_symm s hs hV).mdifferentiableAt (by simp)).comp x hY

variable (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- *The $`\operatorname{Spin}^c` connection induces the metric connection on vectors.* Let
$`\nabla` be a metric connection on {lean}`E` with connection form $`A` on $`\operatorname{Fr}(E)`,
such as the Levi-Civita connection of a Riemannian manifold with $`E = TB`, and let $`\omega` be the
$`\operatorname{Spin}^c` connection form of $`A` and of a connection form {lean}`A'` on the
determinant circle bundle. Let
$`\Psi_y : E(y) \simeq P \times_{\operatorname{Spin}^c(n)} \mathbb{R}^n` identify {lean}`E` with
$`\operatorname{Fr}(E) \times_{O(n)} \mathbb{R}^n`,
$`\varphi(v) \leftarrow\!\shortmid [\varphi, v]`, and then with
$`P \times_{\operatorname{Spin}^c(n)} \mathbb{R}^n` through the frame map. For a section {lean}`Y`
of {lean}`E` differentiable at {lean}`x`,

$`\nabla^\omega_X (\Psi Y) = \Psi (\nabla_X Y)`. -/
theorem covariantDerivative_connectionForm_orthonormalFrameConnectionForm
    (hcov : cov.IsMetricCompatible) (hA' : IsConnectionForm A') {Y : ∀ y, E y} {x : B}
    (hY : MDiffAt (T% Y) x) (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative
        (s.connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin n)) hcov) A')
        (fun y ↦ (AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV
          y).symm ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) y).symm (Y y)))
        x X =
      (AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV x).symm
        ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) x).symm (cov Y x X)) := by
  rw [Equiv.eq_symm_apply, ← covariantDerivative_equivOfEquivariant_connectionForm s hs _ A' hV
    (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hA'
    (mdifferentiableAt_equivOfEquivariant_symm s hs hV hY) X]
  simp only [Equiv.apply_symm_apply]
  exact cov.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm _
    hcov hY X

variable {S₁ S₂ : Type*}
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₁]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ S₁]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₁]
  [ContMDiffSMul IC(n) 𝓘(ℝ, S₁) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₂]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ S₂]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₂]
  [ContMDiffSMul IC(n) 𝓘(ℝ, S₂) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) S₂]

/-- *The $`\operatorname{Spin}^c` connection is compatible with Clifford multiplication.* Let
$`\beta : \mathbb{R}^n \times S_1 \to S_2` be a continuous bilinear map, equivariant for
$`\operatorname{Spin}^c(n)`, such as Clifford multiplication of vectors on spinors, and let
$`c(Y) \psi = \beta(\Psi Y, \psi)` be the multiplication it induces from sections {lean}`Y` of
{lean}`E` and {lean}`ψ` of $`P \times_{\operatorname{Spin}^c(n)} S_1` to sections of
$`P \times_{\operatorname{Spin}^c(n)} S_2`, where $`\Psi` identifies {lean}`E` with
$`P \times_{\operatorname{Spin}^c(n)} \mathbb{R}^n`. For a metric connection $`\nabla` on {lean}`E`
with connection form $`A`, such as the Levi-Civita connection, and the $`\operatorname{Spin}^c`
connection form $`\omega` of $`A` and {lean}`A'`, the Leibniz rule

$`\nabla^\omega_X (c(Y) \psi) = c(\nabla_X Y) \psi + c(Y) \nabla^\omega_X \psi`

holds for sections {lean}`Y` and {lean}`ψ` differentiable at {lean}`x`. -/
theorem covariantDerivative_bilinearMap_connectionForm (hcov : cov.IsMetricCompatible)
    (hA' : IsConnectionForm A') (β : EuclideanSpace ℝ (Fin n) →L[ℝ] S₁ →L[ℝ] S₂)
    (hβ : ∀ (g : spinCGroup (realCliffordForm n 0) hQ) v w, β (g • v) (g • w) = g • β v w)
    {Y : ∀ y, E y} {ψ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) s.P S₁ y}
    {x : B} (hY : MDiffAt (T% Y) x)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, S₁)) (fun y ↦ TotalSpace.mk' S₁ y (ψ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative
        (s.connectionForm hs
          (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin n)) hcov) A')
        (fun y ↦ AssociatedBundle.bilinearMap β hβ y
          ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV y).symm
            ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) y).symm (Y y)))
          (ψ y)) x X =
      AssociatedBundle.bilinearMap β hβ x
          ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV x).symm
            ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) x).symm
              (cov Y x X))) (ψ x) +
        AssociatedBundle.bilinearMap β hβ x
          ((AssociatedBundle.equivOfEquivariant rot(n) s.frameFiber s.frameFiber_op_smul hV x).symm
            ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin n)) x).symm (Y x)))
          (AssociatedBundle.covariantDerivative
            (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin n))
              hcov) A') ψ x X) := by
  rw [AssociatedBundle.covariantDerivative_bilinearMap _ β hβ
    (mdifferentiableAt_equivOfEquivariant_symm s hs hV hY) hψ X,
    covariantDerivative_connectionForm_orthonormalFrameConnectionForm s hs A' hV cov hcov hA' hY X]

end Vector

end TauCeti.SpinCStructure
