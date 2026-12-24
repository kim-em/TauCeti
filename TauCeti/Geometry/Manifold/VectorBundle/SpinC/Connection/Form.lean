/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Orthogonal
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.SpinC
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.SpinC
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\operatorname{Spin}^c` connection form of a smooth $`\operatorname{Spin}^c` structure

Let $`E \to B` be a smooth Riemannian vector bundle of rank $`n` over a manifold $`B`, with smooth
orthonormal frame bundle $`\operatorname{Fr}(E)`, the principal bundle
{name}`TauCeti.OrthonormalFrameBundle.Fiber` applied to $`\mathbb{R}`, $`F`, $`E` and
$`\mathbb{R}^n`, with structure group the orthogonal group $`O(n)`, that is, {name}`unitary` of
$`\mathbb{R}^n \to_{L[\mathbb{R}]} \mathbb{R}^n`. A $`\operatorname{Spin}^c` structure $`s` on $`E`
({name}`TauCeti.SpinCStructure`) is a principal $`\operatorname{Spin}^c(n)`-bundle $`P` with a map
to the orthonormal frames of $`E`, equivariant along the rotation part $`[s, z] \mapsto \pi(s)` of
$`\operatorname{Spin}^c(n)`.

*Smoothness of the frame map.* The frame of a point $`p` of $`P` over $`b` is a point of the fibre
of $`\operatorname{Fr}(E)` over $`b` ({name}`TauCeti.OrthonormalFrameLift.frameFiber`), for any lift
of the orthonormal frame bundle. On charted total spaces this map is $`C^k`, for $`k \le \infty`,
exactly when, for every vector $`v` of $`\mathbb{R}^n`, the map $`p \mapsto (\text{frame of } p)(v)`
into the total space of $`E` is $`C^k`
({name}`TauCeti.OrthonormalFrameLift.contMDiff_fiberwiseMap_frameFiber_iff`, in
{module}`TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame`). A _smooth_
$`\operatorname{Spin}^c` structure is one whose principal bundle $`P` is a smooth principal bundle
and whose frame map is smooth in this sense. For a $`\operatorname{Spin}^c` structure the frame map
is equivariant along $`\operatorname{Spin}^c(n) \to SO(n) \subseteq O(n)`
({forward}`TauCeti.SpinCStructure.frameFiber_op_smul`).

*The map to $`\operatorname{Fr}(E) \times_B Q`.* With the determinant circle bundle
$`Q = P \times_{\det} U(1)` ({name}`TauCeti.PrincipalBundle.spinCDetCircleBundle`), the map
$`p \mapsto (\text{frame of } p, [p, 1])` ({name}`TauCeti.PrincipalBundle.spinCToProdDetCircle`) is
smooth exactly when the frame map is
({name}`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_spinCToProdDetCircle_iff`), and it is
equivariant along the smooth homomorphism
$`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to O(n) \times U(1)`
({name}`TauCeti.PrincipalBundle.fiberwiseMap_spinCToProdDetCircle_op_smul`, for a map equivariant
along any homomorphism to the structure group), whose differential at the identity is the
isomorphism $`e : \operatorname{spin}^c(n) \simeq o(n) \times u(1)`
({name}`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv`); it sends the
central circle $`[1, z]` to $`(1, z^2)`
({name}`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth_ofCircle`).

*The $`\operatorname{Spin}^c` connection form.* A connection form $`A` on $`\operatorname{Fr}(E)`,
for instance the connection form of a metric connection on $`E`, and a connection form $`A'` on
$`Q`, a unitary connection on the determinant line, therefore lift to the *$`\operatorname{Spin}^c`
connection form*

$`\omega = e^{-1} \circ f^*(A, A')`

on $`P` ({forward}`TauCeti.SpinCStructure.connectionForm`). It is the $`\operatorname{Spin}^c`
connection form {name}`TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm` of an abstract
principal bundle along a given map, instantiated at the orthogonal group, the orthonormal frame
bundle of $`E` (the bundle on which the Levi-Civita connection of a Riemannian manifold is a
connection form) and the map built from the $`\operatorname{Spin}^c` structure itself. Hence it is a
connection form ({forward}`TauCeti.SpinCStructure.isConnectionForm_connectionForm`), and changing
$`A'` to $`A' + \pi_Q^* a` changes $`\omega` by $`a / 2` in the central direction
({forward}`TauCeti.SpinCStructure.connectionForm_add_mpullback_proj`), the factor being the inverse
of the derivative $`2` of $`z \mapsto z^2`. The rotation and determinant parts of its curvature,
under $`e`, are the pullbacks of the curvatures of $`A` and of $`A'`
({forward}`TauCeti.SpinCStructure.mapCoeff_fst_comp_gaugeCurvature_connectionForm` and
{forward}`TauCeti.SpinCStructure.mapCoeff_snd_comp_gaugeCurvature_connectionForm`).

## Main definitions

* {forward}`TauCeti.SpinCStructure.connectionForm`: the $`\operatorname{Spin}^c` connection form of
  a smooth $`\operatorname{Spin}^c` structure, an $`O(n)`-connection on the frame bundle and a
  $`U(1)`-connection on the determinant circle bundle.

## Main results

* {forward}`TauCeti.SpinCStructure.frameFiber_op_smul`: equivariance of the frame map along
  $`\operatorname{Spin}^c(n) \to SO(n) \subseteq O(n)`.
* {forward}`TauCeti.SpinCStructure.isConnectionForm_connectionForm`: the $`\operatorname{Spin}^c`
  connection form is a connection form.
* {forward}`TauCeti.SpinCStructure.connectionForm_add_mpullback_proj`: the $`\frac{1}{2}` law for
  changing the connection on the determinant line.
* {forward}`TauCeti.SpinCStructure.mapCoeff_fst_comp_gaugeCurvature_connectionForm`,
  {forward}`TauCeti.SpinCStructure.mapCoeff_snd_comp_gaugeCurvature_connectionForm`: the rotation
  and determinant parts of the curvature of the $`\operatorname{Spin}^c` connection form.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ}

/-! ### $`\operatorname{Spin}^c` structures -/

namespace SpinCStructure

variable [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- *Equivariance of the frame map of a $`\operatorname{Spin}^c` structure*: the frame of
$`p \cdot g` is the frame of {lean}`p` acted on by the rotation part of {lean}`g`, included in
$`O(n)`. The rotation part $`\operatorname{Spin}^c(n) \to SO(n) \subseteq O(n)` is written as a
monoid homomorphism, the form in which equivariance along a homomorphism is stated for maps of
principal bundles. -/
theorem frameFiber_op_smul (s : SpinCStructure F E n) (b : B) (p : s.P b)
    (g : spinCGroup (realCliffordForm n 0) hQ) :
    s.frameFiber b (op g • p) =
      op (((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom g) • s.frameFiber b p :=
  OrthonormalFrameLift.frameFiber_op_smul s
    (fun g _ ↦ coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply
      n hQ g _) b p g

/-! ### The $`\operatorname{Spin}^c` connection form -/

section Connection

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]

section Form

variable (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))

/-- The *$`\operatorname{Spin}^c` connection form* of a smooth $`\operatorname{Spin}^c` structure
{lean}`s`, of a connection form {lean}`A` on the orthonormal frame bundle $`\operatorname{Fr}(E)`
and of a connection form {lean}`A'` on the determinant circle bundle $`Q` of {lean}`s`: the
$`\operatorname{Spin}^c` connection form $`e^{-1} \circ f^*(A, A')`
({name}`TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm`) along
$`f : p \mapsto (\text{frame of } p, [p, 1])` into $`\operatorname{Fr}(E) \times_B Q`, through the
isomorphism $`e : \operatorname{spin}^c(n) \simeq o(n) \times u(1)`, the differential at the
identity of $`[s, z] \mapsto (\pi(s), z^2)`. Here {lean}`hs` is the smoothness of the frame map of
{lean}`s`. For {lean}`A` the Levi-Civita connection form of $`E = TB` this is the
$`\operatorname{Spin}^c` connection of {lean}`A'`. -/
def connectionForm
    (A : SmoothForm (IB.prod IO(n))
      (ManifoldTotalSpace EuclideanOrthogonal(n)
        (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
    (A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.P))
      (EuclideanSpace ℝ (Fin 1)) 1) :
    SmoothForm (IB.prod IC(n)) (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) s.P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1 :=
  FiberProd.spinCConnectionForm (realToOrthogonalProdDetSmooth n hQ)
    (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1)
    ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs) A A'

variable
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1)

theorem connectionForm_def :
    s.connectionForm hs A A' =
      FiberProd.spinCConnectionForm (realToOrthogonalProdDetSmooth n hQ)
        (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1)
        ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs) A A' :=
  (rfl)

/-- *The $`\operatorname{Spin}^c` connection form is a lift.* The $`\operatorname{Spin}^c`
connection form of {lean}`A` and {lean}`A'` is the lift
$`e^{-1} \circ f^*(\operatorname{pr}_1^* A, \operatorname{pr}_2^* A')` of the pair along
$`f : p \mapsto (\text{frame of } p, [p, 1])`, through the isomorphism
$`e : \operatorname{spin}^c(n) \simeq o(n) \times u(1)`. -/
theorem connectionForm_eq_liftForm :
    s.connectionForm hs A A' =
      FiberProd.liftForm ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs)
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ) A A' :=
  (connectionForm_def s hs A A').trans ((FiberProd.spinCConnectionForm_def _ _ _ A A').trans
    (by rw [realToOrthogonalProdDetGroupLieAlgebraEquiv_def]))

/-- *The $`\operatorname{Spin}^c` connection form is a connection form*, for connection forms
{lean}`A` on the orthonormal frame bundle and {lean}`A'` on the determinant circle bundle. -/
theorem isConnectionForm_connectionForm (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    IsConnectionForm (s.connectionForm hs A A') := by
  refine IsConnectionForm.spinCConnectionForm _ _ hA hA' _ fun g x ↦ ?_
  rw [realToOrthogonalProdDetSmooth_apply]
  exact fiberwiseMap_spinCToProdDetCircle_op_smul n hQ
    (ψ := ((realCliffordSpecialOrthogonalToOrthogonal n).comp
      (realToSpecialOrthogonalRange n hQ)).toMonoidHom) s.frameFiber_op_smul g x

/-- *Changing the connection on the determinant line changes the $`\operatorname{Spin}^c` connection
by half.* Replacing the circle connection {lean}`A'` by $`A' + \pi_Q^* a` adds to the
$`\operatorname{Spin}^c` connection form half of the pullback $`\pi_P^* a`, read in the central
direction through the differential $`\iota_*` of the central circle $`\iota z = [1, z]`:

$`\omega_{A' + a} = \omega_{A'} + \frac{1}{2} \iota_*(\pi_P^* a)`.

The factor $`1 / 2` is the inverse of the derivative $`2` of the determinant $`z \mapsto z^2` on the
central circle
({name}`CliffordAlgebra.spinCGroup.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod`). -/
theorem connectionForm_add_mpullback_proj (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) :
    s.connectionForm hs A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) a) =
      s.connectionForm hs A A' +
        SmoothForm.mapCoeff
          ((2 : ℝ)⁻¹ • (spinCGroup.ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1)
            IC(n))
          (SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ _ s.P IB _) a) :=
  FiberProd.spinCConnectionForm_add_mpullback_proj _ _ _ A A'
    (realToOrthogonalProdDetSmooth_ofCircle n hQ)
    (fun x ↦ by
      simp only [ManifoldTotalSpace.proj, ManifoldTotalSpace.homeomorph_symm_fiberwiseMap]) a

/-! ### The curvature of the $`\operatorname{Spin}^c` connection form -/

variable
  {βK : realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
    realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel n × EuclideanSpace ℝ (Fin 1)}
  {β : OrthogonalLieAlgebra(n) →L[ℝ] OrthogonalLieAlgebra(n) →L[ℝ] OrthogonalLieAlgebra(n)}
  {β' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}

/-- *The rotation part of the curvature of the $`\operatorname{Spin}^c` connection form.* The
$`o(n)`-component, under $`e : \operatorname{spin}^c(n) \simeq o(n) \times u(1)`, of the curvature
of the $`\operatorname{Spin}^c` connection form of {lean}`A` and {lean}`A'` is the pullback
$`f^* \operatorname{pr}_1^* F_A` of the curvature of {lean}`A` along
$`f : p \mapsto (\text{frame of } p, [p, 1])`. Here {lean}`βK` and {lean}`β` are the brackets of
$`\operatorname{spin}^c(n)` and $`o(n)`, read on the model spaces. -/
theorem mapCoeff_fst_comp_gaugeCurvature_connectionForm
    (hβK : ∀ a b : GroupLieAlgebra IC(n) (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : OrthogonalLieAlgebra(n), β a b = ⁅a, b⁆) :
    SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        ((ContinuousLinearMap.fst ℝ _ _).comp
          (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
        (gaugeCurvature βK (s.connectionForm hs A A')) =
      SmoothForm.mpullback _
        ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs)
        (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_fst (gaugeCurvature β A)) := by
  rw [connectionForm_def, realToOrthogonalProdDetGroupLieAlgebraEquiv_def]
  exact FiberProd.mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm _ _ _ A A' hβK hβ

/-- *The determinant part of the curvature of the $`\operatorname{Spin}^c` connection form.* The
$`u(1)`-component, under $`e : \operatorname{spin}^c(n) \simeq o(n) \times u(1)`, of the curvature
of the $`\operatorname{Spin}^c` connection form of {lean}`A` and {lean}`A'` is the pullback
$`f^* \operatorname{pr}_2^* F_{A'}` of the curvature of {lean}`A'` along
$`f : p \mapsto (\text{frame of } p, [p, 1])`. Here {lean}`βK` and {lean}`β'` are the brackets of
$`\operatorname{spin}^c(n)` and $`u(1)`, read on the model spaces. -/
theorem mapCoeff_snd_comp_gaugeCurvature_connectionForm
    (hβK : ∀ a b : GroupLieAlgebra IC(n) (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β' a b = ⁅a, b⁆) :
    SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := EuclideanSpace ℝ (Fin 1))
        ((ContinuousLinearMap.snd ℝ _ _).comp
          (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
        (gaugeCurvature βK (s.connectionForm hs A A')) =
      SmoothForm.mpullback _
        ((contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs)
        (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd (gaugeCurvature β' A')) := by
  rw [connectionForm_def, realToOrthogonalProdDetGroupLieAlgebraEquiv_def]
  exact FiberProd.mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm _ _ _ A A' hβK hβ'

end Form

end Connection

end SpinCStructure

end TauCeti
