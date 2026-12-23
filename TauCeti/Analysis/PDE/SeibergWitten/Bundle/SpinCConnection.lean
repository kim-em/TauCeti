/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMul
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Clifford
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathrm{Spin}^c` connection on the half-spinor bundles is Clifford compatible

Clifford multiplication is also shown to be a smooth bundle map.

Let $`E \to X` be a smooth Riemannian vector bundle of rank four with a smooth $`\mathrm{Spin}^c`
structure $`s`, whose principal $`\mathrm{Spin}^c(4)`-bundle $`P` carries a smooth frame map to the
orthonormal frames of $`E`. A metric connection $`\nabla` on $`E`, such as the Levi-Civita
connection of a Riemannian four-manifold with $`E = TX`, and a connection form $`A'` on the
determinant circle bundle give the $`\mathrm{Spin}^c` connection form $`\omega` on $`P`
({name}`TauCeti.SpinCStructure.connectionForm`), which induces a covariant derivative
$`\nabla^{\omega}` on each half-spinor bundle
$`W^{\varepsilon} = P \times_{\mathrm{Spin}^c(4)} S^{\varepsilon}`
({name}`TauCeti.SpinCStructure.halfSpinorBundle`). This file proves that $`\nabla^{\omega}` is
compatible with Clifford multiplication $`c(v) : W^{\varepsilon} \to W^{-\varepsilon}` of the
vectors of $`E` ({name}`TauCeti.SpinCStructure.cliffordMul`): for sections $`Y` of $`E` and $`\psi`
of $`W^{\varepsilon}`,

$`\nabla^{\omega}_X (c(Y) \psi) = c(\nabla_X Y) \psi + c(Y) \nabla^{\omega}_X \psi`

({forward}`TauCeti.SpinCStructure.covariantDerivative_cliffordMul_connectionForm`).

The same identification of the vectors of $`E` with $`P \times_{\mathrm{Spin}^c(4)} \mathbb{R}^4`,
which is smooth through the frame map
({name}`TauCeti.SpinCStructure.contMDiff_totalSpace_equivOfEquivariant_symm`), shows that Clifford
multiplication $`x \mapsto c_x` is a smooth section of
$`\operatorname{Hom}(E, \operatorname{Hom}(W^{\varepsilon}, W^{-\varepsilon}))`
({forward}`TauCeti.SpinCStructure.contMDiff_cliffordMulL`). This is the smoothness of the symbol
that the calculus of the Dirac operator $`\sum_i c(e_i) \nabla^{\omega}_{e_i}` asks of Clifford
multiplication.

This is the rank-four case of the Clifford compatibility of $`\mathrm{Spin}^c` connections in every
rank, {name}`TauCeti.SpinCStructure.covariantDerivative_bilinearMap_connectionForm`, which is stated
for vectors modelled on $`\mathbb{R}^n` with $`\mathrm{Spin}^c(n)` acting through its rotation part
$`\pi : \mathrm{Spin}^c(n) \to O(n)`. The half-spinor bundles instead model vectors on an oriented
Euclidean four-space $`V` with an orthonormal basis $`b`, on which $`\mathrm{Spin}^c(4)` acts by the
rotation $`\pi(g)` read through $`b` ({name}`TauCeti.SpinCStructure.vectorRepresentation`). The
coordinates of $`b` intertwine the two actions
({forward}`TauCeti.SpinCStructure.vectorRepresentation_apply_repr_symm`), so model Clifford
multiplication read in these coordinates is an equivariant bilinear map on
$`\mathbb{R}^4 \times S^{\varepsilon}`, and in each frame $`p` of $`P` the bundle Clifford
multiplication by $`v \in E x` is the descent of this map evaluated on the class of $`v` in
$`P \times_{\mathrm{Spin}^c(4)} \mathbb{R}^4`.

## Main results

* {forward}`TauCeti.SpinCStructure.vectorRepresentation_apply_repr_symm`: the vector representation
  of $`\mathrm{Spin}^c(4)` on $`V` is the rotation part $`\pi : \mathrm{Spin}^c(4) \to O(4)` read in
  the coordinates of $`b`.
* {forward}`TauCeti.SpinCStructure.covariantDerivative_cliffordMul_connectionForm`: the
  $`\mathrm{Spin}^c` connection on the half-spinor bundles satisfies the Leibniz rule for Clifford
  multiplication by the vectors of $`E` and the metric connection on $`E`.
* {forward}`TauCeti.SpinCStructure.contMDiff_cliffordMulL`: Clifford multiplication is a smooth
  section of $`\operatorname{Hom}(E, \operatorname{Hom}(W^{\varepsilon}, W^{-\varepsilon}))`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, Theorem 4.14 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The rotation part `π : Spinᶜ(4) → SO(4) ⊆ O(4)`, along which the frame map of a `Spinᶜ`
structure is equivariant. -/
local notation "rot" =>
  ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.comp
    (realCliffordSpecialOrthogonalToOrthogonal 4) (realToSpecialOrthogonalRange 4 hpos))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-! ### The vector representation in coordinates -/

omit [Fact (finrank ℝ V = 4)] in
/-- *The vector representation in the coordinates of {lean}`b`.* The rotation $`\pi(g)` of {lean}`V`
by $`g \in \mathrm{Spin}^c(4)`, read through the orthonormal basis {lean}`b`, is the rotation part
$`\pi : \mathrm{Spin}^c(4) \to O(4)` of {lean}`g` acting on the coordinates:
$`\pi(g) (b^{-1} w) = b^{-1} (\pi(g) w)`. -/
theorem vectorRepresentation_apply_repr_symm (g : SpinC) (w : EuclideanSpace ℝ (Fin 4)) :
    vectorRepresentation hQ b g (b.repr.symm w) =
      b.repr.symm ((rot g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w) := by
  have h := b.toSpecialOrthogonal_realSpinCGroupHom_apply hQ hpos (b.ne_zero_of_neg_norm_sq hQ) g
    w.ofLp
  rw [OrthonormalBasis.negRealCliffordFormIsometryEquiv_apply_eq_repr_symm,
    OrthonormalBasis.negRealCliffordFormIsometryEquiv_apply_eq_repr_symm, WithLp.toLp_ofLp] at h
  simp [coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply,
    vectorRepresentation_apply, h]

/-! ### Clifford multiplication in the coordinates of the frames -/

section Connection

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

/-- $`\mathrm{Spin}^c(4)` acts on $`\mathbb{R}^4` through its rotation part
$`\pi : \mathrm{Spin}^c(4) \to O(4)`: the action for which the frame map of a $`\mathrm{Spin}^c`
structure identifies $`P \times_{\mathrm{Spin}^c(4)} \mathbb{R}^4` with the vectors. -/
private local instance rotationAction : DistribMulAction SpinC (EuclideanSpace ℝ (Fin 4)) :=
  DistribMulAction.compHom _ rot

private local instance : SMulCommClass SpinC ℝ (EuclideanSpace ℝ (Fin 4)) where
  smul_comm g c v := smul_comm (rot g) c v

private local instance : ContMDiffSMul IC 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 1 SpinC
    (EuclideanSpace ℝ (Fin 4)) :=
  MulAction.contMDiffSMul_compHom (f := rot)
    ((contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange 4
      hpos).of_le (by simp))

private local instance : ContinuousSMul SpinC (EuclideanSpace ℝ (Fin 4)) :=
  ContMDiffSMul.continuousSMul (I := IC) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 1

omit [Fact (finrank ℝ V = 4)] in
/-- The coordinates $`\mathbb{R}^4 \simeq V` of the orthonormal basis {lean}`b`, read into the model
vectors, are equivariant for the rotation part of $`\mathrm{Spin}^c(4)`. -/
private theorem repr_symm_smul (g : SpinC) (w : EuclideanSpace ℝ (Fin 4)) :
    ((VectorModel.toVector (hQ := hQ) (b := b)).trans b.repr).symm (g • w) =
      g • ((VectorModel.toVector (hQ := hQ) (b := b)).trans b.repr).symm w := by
  apply (VectorModel.toVector (hQ := hQ) (b := b)).injective
  rw [VectorModel.toVector_smul]
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact (vectorRepresentation_apply_repr_symm g w).symm

variable (o hQ b ρ hρ) in
/-- Model Clifford multiplication $`c(b^{-1} w) \psi` of the coordinates $`w \in \mathbb{R}^4` of a
vector in the basis {lean}`b` on the model half-spinors, as a continuous real-bilinear map. -/
private def cliffordMulCoord (hε : ε' = -ε) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε' :=
  (Orientation.HalfSpinModel.cliffordMulL o hQ b ρ hρ hε).comp
    (((VectorModel.toVector (hQ := hQ) (b := b)).trans b.repr).symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] VectorModel hQ b)

private theorem cliffordMulCoord_apply_apply (hε : ε' = -ε) (w : EuclideanSpace ℝ (Fin 4))
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    cliffordMulCoord o hQ b ρ hρ hε w ψ =
      Orientation.HalfSpinModel.cliffordMul hε (b.repr.symm w) ψ := by
  simp only [cliffordMulCoord, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Orientation.HalfSpinModel.cliffordMulL_apply_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Model Clifford multiplication in coordinates is $`\mathrm{Spin}^c(4)`-equivariant. -/
private theorem cliffordMulCoord_smul_smul (hε : ε' = -ε) (g : SpinC)
    (w : EuclideanSpace ℝ (Fin 4)) (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    cliffordMulCoord o hQ b ρ hρ hε (g • w) (g • ψ) = g • cliffordMulCoord o hQ b ρ hρ hε w ψ := by
  simp only [cliffordMulCoord, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, repr_symm_smul,
    Orientation.HalfSpinModel.cliffordMulL_smul_smul]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ F)]
  (s : SpinCStructure F E 4)

omit [T2Space B] [SigmaCompactSpace B] in
/-- In the frames of {lean}`s`, Clifford multiplication by $`v \in E y` is the descent of model
Clifford multiplication in coordinates, evaluated on the class of {lean}`v` in
$`P \times_{\mathrm{Spin}^c(4)} \mathbb{R}^4`.
-/
private theorem cliffordMul_eq_bilinearMap (hε : ε' = -ε) {y : B} (v : E y)
    (φ : s.halfSpinorBundle o hQ b ρ hρ ε y) :
    s.cliffordMul o hQ b ρ hρ hε y v φ =
      AssociatedBundle.bilinearMap (cliffordMulCoord o hQ b ρ hρ hε)
        (cliffordMulCoord_smul_smul hε) y
        ((AssociatedBundle.equivOfEquivariant rot s.frameFiber s.frameFiber_op_smul
          (fun _ _ ↦ rfl) y).symm
          ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).symm v)) φ := by
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk φ
  have hv : (AssociatedBundle.equivOfEquivariant rot s.frameFiber s.frameFiber_op_smul
      (fun _ _ ↦ rfl) y).symm
        ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).symm v) =
      AssociatedBundle.mk SpinC p ((s.frameAt p).symm v) := by
    rw [Equiv.symm_apply_eq, AssociatedBundle.equivOfEquivariant_mk]
    apply (associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).injective
    rw [(associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).apply_symm_apply v,
      associatedLinearIsometryEquiv_mk, OrthonormalFrameLift.frame_frameFiber,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hv, AssociatedBundle.bilinearMap_mk, cliffordMul_mk, cliffordMulCoord_apply_apply,
    vectorFrame_apply_eq_repr_symm]

variable [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- *The $`\mathrm{Spin}^c` connection on the half-spinor bundles is Clifford compatible.* Let
$`\nabla` be a metric connection on the rank-four Riemannian bundle {lean}`E`, such as the
Levi-Civita connection of a Riemannian four-manifold, and let $`\nabla^{\omega}` be the covariant
derivative induced on the half-spinor bundles $`W^{\varepsilon}` of {lean}`s` by the
$`\mathrm{Spin}^c` connection form $`\omega` of $`\nabla` and of a connection form {lean}`A'` on the
determinant circle bundle. For Clifford multiplication
$`c(v) : W^{\varepsilon} \to W^{-\varepsilon}` by the vectors of {lean}`E`, and sections {lean}`Y`
of {lean}`E` and {lean}`ψ` of $`W^{\varepsilon}` differentiable at {lean}`x`,

$`\nabla^{\omega}_X (c(Y) \psi) = c(\nabla_X Y) \psi + c(Y) \nabla^{\omega}_X \psi`. -/
theorem covariantDerivative_cliffordMul_connectionForm (hcov : cov.IsMetricCompatible)
    (hA' : IsConnectionForm A') (hε : ε' = -ε) {Y : ∀ y, E y}
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B} (hY : MDiffAt (T% Y) x)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative
        (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
          A') (fun y ↦ s.cliffordMul o hQ b ρ hρ hε y (Y y) (ψ y)) x X =
      s.cliffordMul o hQ b ρ hρ hε x (cov Y x X) (ψ x) +
        s.cliffordMul o hQ b ρ hρ hε x (Y x)
          (AssociatedBundle.covariantDerivative
            (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4))
              hcov) A') ψ x X) := by
  have h := covariantDerivative_bilinearMap_connectionForm s hs A' (fun _ _ ↦ rfl) cov hcov hA'
    (cliffordMulCoord o hQ b ρ hρ hε) (cliffordMulCoord_smul_smul hε) hY hψ X
  rw [← cliffordMul_eq_bilinearMap, ← cliffordMul_eq_bilinearMap] at h
  rwa [funext fun y ↦ cliffordMul_eq_bilinearMap s hε (Y y) (ψ y)]


omit [SigmaCompactSpace B] in
include hs in
/-- *Clifford multiplication is a smooth bundle map.* For a smooth $`\mathrm{Spin}^c` structure on
the smooth Riemannian bundle {lean}`E`, Clifford multiplication $`x \mapsto c_x`,
$`c_x(v) \psi = c(v) \psi` for $`v \in E x` and $`\psi \in W^{\varepsilon}_x`
({name}`TauCeti.SpinCStructure.cliffordMulL`), is a smooth section of the bundle
$`\operatorname{Hom}(E, \operatorname{Hom}(W^{\varepsilon}, W^{\varepsilon'}))`,
$`\varepsilon' = -\varepsilon`. -/
theorem contMDiff_cliffordMulL (hε : ε' = -ε) :
    ContMDiff IB
      (IB.prod 𝓘(ℝ, F →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun x ↦ TotalSpace.mk'
        (F →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] o.HalfSpinModel hQ b ρ hρ ε')
        (E := fun y ↦ E y →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε y →L[ℝ]
          s.halfSpinorBundle o hQ b ρ hρ ε' y) x (s.cliffordMulL o hQ b ρ hρ hε x)) := by
  have := AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := s.P) (F := o.HalfSpinModel hQ b ρ hρ ε)
  have := AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := s.P) (F := o.HalfSpinModel hQ b ρ hρ ε')
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro Y hY
  -- `c(Y) = β(Ψ Y, -)` for the descent of model Clifford multiplication `β` in coordinates, and
  -- `Ψ Y` is a smooth section of `P ×_{Spinᶜ(4)} ℝ⁴`.
  have hΨ : ContMDiff IB (IB.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) y
        ((AssociatedBundle.equivOfEquivariant rot s.frameFiber s.frameFiber_op_smul
          (fun _ _ ↦ rfl) y).symm
          ((associatedLinearIsometryEquiv ℝ F E (EuclideanSpace ℝ (Fin 4)) y).symm (Y y)))) :=
    (contMDiff_totalSpace_equivOfEquivariant_symm s hs (fun _ _ ↦ rfl)).comp hY
  refine (hΨ.associatedBundleBilinearMapLeft (cliffordMulCoord o hQ b ρ hρ hε)
    (cliffordMulCoord_smul_smul hε)).congr fun y ↦ ?_
  congr 1
  ext φ
  rw [cliffordMulL_apply_apply, cliffordMul_eq_bilinearMap]

end Connection

end TauCeti.SpinCStructure
