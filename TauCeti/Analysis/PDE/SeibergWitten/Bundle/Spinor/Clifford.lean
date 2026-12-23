/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SpinCConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Clifford multiplication and the $`\mathrm{Spin}^c` connection on the spinor bundle
$`W = W^+ \oplus W^-`

Let $`s` be a $`\mathrm{Spin}^c` structure of rank four on a real vector bundle $`E \to X` with
fibre inner products, with half-spinor bundles $`W^+ = W^1` and $`W^- = W^{-1}`
({name}`TauCeti.SpinCStructure.halfSpinorBundle`, for an orthonormal basis $`b` positively oriented
for $`o`). Clifford multiplication by a vector $`v \in E x` exchanges them,
$`c(v) : W^{\varepsilon}_x \to W^{-\varepsilon}_x` ({name}`TauCeti.SpinCStructure.cliffordMul`).
This file assembles the two pieces into *Clifford multiplication on the spinor bundle*
$`W = W^+ \oplus W^- = W^1 \times^{\mathrm{b}} W^{-1}`,

$`c(v) (\psi^+, \psi^-) = (c(v) \psi^-, c(v) \psi^+)`

({forward}`TauCeti.SpinCStructure.spinorCliffordMul`), a continuous real-bilinear map on each fibre
that is complex linear in the spinor ({forward}`TauCeti.SpinCStructure.spinorCliffordMul_smul`), and
proves the algebraic laws that make $`W` a bundle of Clifford modules over $`E`:

* *the Clifford relation* $`c(v) c(v) = -\langle v, v \rangle`
  ({forward}`TauCeti.SpinCStructure.spinorCliffordMul_spinorCliffordMul`), the form in which the
  Dirac operator
  {name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic")}`CovariantDerivative.diracOperator`
  of $`(\nabla, c)` is elliptic;
* *skew-adjointness* for the orthogonal sum
  $`\langle \psi, \varphi \rangle = \langle \psi^+, \varphi^+ \rangle + \langle \psi^-, \varphi^- \rangle`
  of the Hermitian metrics of the half-spinor bundles
  ({forward}`TauCeti.SpinCStructure.inner_fst_add_inner_snd_spinorCliffordMul_left`);
* $`c(v)` scales norms by $`\|v\|` ({forward}`TauCeti.SpinCStructure.norm_spinorCliffordMul`);
* $`c(v)` *anticommutes with the chirality* $`\Gamma (\psi^+, \psi^-) = (\psi^+, -\psi^-)`
  ({forward}`TauCeti.SpinCStructure.spinorCliffordMul_apply_neg_snd`).

*The $`\mathrm{Spin}^c` connection on $`W`.* A metric connection $`\nabla` on $`E`, such as the
Levi-Civita connection of a Riemannian four-manifold with $`E = TX`, and a connection form $`A'` on
the determinant circle bundle give the $`\mathrm{Spin}^c` connection form $`\omega` on the principal
bundle of $`s` ({name}`TauCeti.SpinCStructure.connectionForm`). It induces a covariant derivative
$`\nabla^{\omega}` on each half-spinor bundle
({name}`TauCeti.AssociatedBundle.covariantDerivative`), and their direct sum
$`\nabla^{\omega} \oplus \nabla^{\omega}` is the $`\mathrm{Spin}^c` connection on $`W`
({forward}`TauCeti.SpinCStructure.spinorCovariantDerivative`). It is *Clifford compatible* with $`c`
and $`\nabla`:

$`\nabla^{\omega}_X (c(Y) \psi) = c(\nabla_X Y) \psi + c(Y) \nabla^{\omega}_X \psi`

for all sections $`Y` of $`E` and $`\psi` of $`W` differentiable at the base point
({forward}`TauCeti.SpinCStructure.isCliffordCompatible_spinorCovariantDerivative`). For $`E = TX`
with its Levi-Civita connection, $`(W, c, \nabla^{\omega})` is thus the input of the Dirac operator
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic")}`CovariantDerivative.diracOperator`,
$`D \psi = \sum_i c(e_i) \nabla^{\omega}_{e_i} \psi`, of a Clifford module with a Clifford
compatible connection. The direct-sum connection preserves the summands, so it commutes with
$`\Gamma` ({name}`CovariantDerivative.prod_apply_neg_snd`), and each of its summands is compatible
with the Hermitian metric of its half-spinor bundle
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric")}`TauCeti.AssociatedBundle.mvfderiv_inner_eq`).

## Main definitions

* {forward}`TauCeti.SpinCStructure.spinorCliffordMul`: Clifford multiplication
  $`E x \to \operatorname{End}_{\mathbb{R}} (W^+_x \times W^-_x)` on the spinor bundle, exchanging
  the half-spinor bundles.
* {forward}`TauCeti.SpinCStructure.spinorCovariantDerivative`: the $`\mathrm{Spin}^c` connection
  $`\nabla^{\omega} \oplus \nabla^{\omega}` on $`W`.

## Main results

* {forward}`TauCeti.SpinCStructure.spinorCliffordMul_spinorCliffordMul`: the Clifford relation.
* {forward}`TauCeti.SpinCStructure.inner_fst_add_inner_snd_spinorCliffordMul_left`:
  skew-adjointness.
* {forward}`TauCeti.SpinCStructure.spinorCliffordMul_apply_neg_snd`: anticommutation with the
  chirality.
* {forward}`TauCeti.SpinCStructure.isCliffordCompatible_spinorCovariantDerivative`: the
  $`\mathrm{Spin}^c` connection on $`W` is Clifford compatible.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles) and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

universe w

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-! ### Clifford multiplication on $`W = W^+ \oplus W^-` -/

section CliffordMul

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (o hQ b ρ hρ) in
/-- *Clifford multiplication on the spinor bundle* $`W = W^+ \oplus W^-` of a $`\mathrm{Spin}^c`
structure of rank four: a vector $`v \in E x` acts on $`W_x = W^+_x \times W^-_x` by exchanging the
half-spinors, $`c(v) (\psi^+, \psi^-) = (c(v) \psi^-, c(v) \psi^+)`
({forward}`TauCeti.SpinCStructure.spinorCliffordMul_apply`), where
$`c(v) : W^{\varepsilon}_x \to W^{-\varepsilon}_x` is Clifford multiplication between the
half-spinor bundles ({name}`TauCeti.SpinCStructure.cliffordMul`). It is a continuous real-bilinear
map, assembled from the two pieces {name}`TauCeti.SpinCStructure.cliffordMulL`. -/
def spinorCliffordMul (s : SpinCStructure F E 4) (x : X) :
    E x →L[ℝ] (s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x)
      →L[ℝ] (s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip
      (ContinuousLinearEquiv.prodComm ℝ (s.halfSpinorBundle o hQ b ρ hρ 1 x)
        (s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) : _ →L[ℝ] _) ∘L
    ContinuousLinearMap.prodMapL ℝ _ _ _ _ ∘L
      ((s.cliffordMulL o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x).prod
        (s.cliffordMulL o hQ b ρ hρ (ε := 1) rfl x))

/-- *Clifford multiplication on {lean}`W` exchanges the half-spinors*:
$`c(v) (\psi^+, \psi^-) = (c(v) \psi^-, c(v) \psi^+)`. -/
@[simp]
theorem spinorCliffordMul_apply (s : SpinCStructure F E 4) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    s.spinorCliffordMul o hQ b ρ hρ x v ψ =
      (s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x v ψ.2,
        s.cliffordMul o hQ b ρ hρ rfl x v ψ.1) := by
  -- `delta` rather than the equation lemma, whose generation is slow for this term.
  obtain ⟨ψ₁, ψ₂⟩ := ψ
  delta spinorCliffordMul
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.prodMapL_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk, Prod.map_apply,
    cliffordMulL_apply_apply]

/-- *The Clifford relation on {lean}`W`*: $`c(v) c(v) = -\langle v, v \rangle` for every vector
$`v \in E x`. -/
theorem spinorCliffordMul_spinorCliffordMul (s : SpinCStructure F E 4) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    s.spinorCliffordMul o hQ b ρ hρ x v (s.spinorCliffordMul o hQ b ρ hρ x v ψ) =
      -⟪v, v⟫_ℝ • ψ := by
  refine Prod.ext ?_ ?_ <;>
    simp only [spinorCliffordMul_apply, cliffordMul_cliffordMul, real_inner_self_eq_norm_sq,
      Prod.smul_fst, Prod.smul_snd, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal]

/-- *Clifford multiplication on {lean}`W` is complex linear*:
$`c(v) (z \cdot \psi) = z \cdot c(v) \psi` for $`z : \mathbb{C}`. -/
theorem spinorCliffordMul_smul (s : SpinCStructure F E 4) {x : X} (v : E x) (z : ℂ)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    s.spinorCliffordMul o hQ b ρ hρ x v (z • ψ) = z • s.spinorCliffordMul o hQ b ρ hρ x v ψ := by
  simp only [spinorCliffordMul_apply, Prod.smul_fst, Prod.smul_snd, _root_.map_smul, Prod.smul_mk]

/-- *Clifford multiplication on {lean}`W` is skew-adjoint* for the orthogonal sum
$`\langle \psi, \varphi \rangle = \langle \psi^+, \varphi^+ \rangle + \langle \psi^-, \varphi^- \rangle`
of the Hermitian metrics of the half-spinor bundles:
$`\langle c(v) \psi, \varphi \rangle = -\langle \psi, c(v) \varphi \rangle`. -/
theorem inner_fst_add_inner_snd_spinorCliffordMul_left (s : SpinCStructure F E 4) {x : X}
    (v : E x)
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    ⟪(s.spinorCliffordMul o hQ b ρ hρ x v ψ).1, φ.1⟫_ℂ +
        ⟪(s.spinorCliffordMul o hQ b ρ hρ x v ψ).2, φ.2⟫_ℂ =
      -(⟪ψ.1, (s.spinorCliffordMul o hQ b ρ hρ x v φ).1⟫_ℂ +
        ⟪ψ.2, (s.spinorCliffordMul o hQ b ρ hρ x v φ).2⟫_ℂ) := by
  simp only [spinorCliffordMul_apply, inner_cliffordMul_left]
  ring

/-- Clifford multiplication on {lean}`W` scales norms by $`\|v\|`:
$`\|c(v) \psi\| = \|v\| \|\psi\|`, for the sup norm of $`W^+_x \times W^-_x`. -/
theorem norm_spinorCliffordMul (s : SpinCStructure F E 4) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    ‖s.spinorCliffordMul o hQ b ρ hρ x v ψ‖ = ‖v‖ * ‖ψ‖ := by
  simp [Prod.norm_def, norm_cliffordMul, mul_max_of_nonneg _ _ (norm_nonneg v), max_comm]

/-- *Clifford multiplication anticommutes with the chirality*
$`\Gamma (\psi^+, \psi^-) = (\psi^+, -\psi^-)` of {lean}`W`:
$`c(v) (\Gamma \psi) = -\Gamma (c(v) \psi)`. -/
theorem spinorCliffordMul_apply_neg_snd (s : SpinCStructure F E 4) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) :
    s.spinorCliffordMul o hQ b ρ hρ x v (ψ.1, -ψ.2) =
      -((s.spinorCliffordMul o hQ b ρ hρ x v ψ).1, -(s.spinorCliffordMul o hQ b ρ hρ x v ψ).2) := by
  simp

end CliffordMul

/-! ### The $`\mathrm{Spin}^c` connection on $`W` is Clifford compatible -/

section Connection

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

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
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)
  (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

variable (o hQ b ρ hρ) in
/-- The *$`\mathrm{Spin}^c` connection* $`\nabla^{\omega}` on the spinor bundle
$`W = W^+ \oplus W^-` of {lean}`s`, for a metric connection $`\nabla` on {lean}`E` and a connection
form {lean}`A'` on the determinant circle bundle: the direct sum
$`\nabla^{\omega} \oplus \nabla^{\omega}` of the covariant derivatives
({name}`TauCeti.AssociatedBundle.covariantDerivative`) that the $`\mathrm{Spin}^c` connection form
$`\omega` ({name}`TauCeti.SpinCStructure.connectionForm`) induces on the half-spinor bundles
$`W^+ = W^1` and $`W^- = W^{-1}`. -/
def spinorCovariantDerivative (hcov : cov.IsMetricCompatible) :
    CovariantDerivative IB (o.HalfSpinModel hQ b ρ hρ 1 × o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
      (s.halfSpinorBundle o hQ b ρ hρ 1 ×ᵇ s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ))) :=
  (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
      (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        A')).prod
    (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
      (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
        A'))

/-- The $`\mathrm{Spin}^c` connection on $`W = W^+ \oplus W^-` is
$`\nabla^{\omega} (\psi^+, \psi^-) = (\nabla^{\omega} \psi^+, \nabla^{\omega} \psi^-)`. -/
@[simp]
theorem spinorCovariantDerivative_apply (hcov : cov.IsMetricCompatible)
    (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) y)
    (x : B) (v : TangentSpace IB x) :
    s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov ψ x v =
      (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
          (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
            A') (fun y ↦ (ψ y).1) x v,
        AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
          (s.connectionForm hs (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
            A') (fun y ↦ (ψ y).2) x v) :=
  CovariantDerivative.prod_apply _ _ ψ x v

/-- *The $`\mathrm{Spin}^c` connection on $`W = W^+ \oplus W^-` is Clifford compatible.* Let
$`\nabla` be a metric connection on the rank-four Riemannian bundle {lean}`E`, such as the
Levi-Civita connection of a Riemannian four-manifold, and {lean}`A'` a connection form on the
determinant circle bundle. The $`\mathrm{Spin}^c` connection $`\nabla^{\omega}` on {lean}`W`
({name}`TauCeti.SpinCStructure.spinorCovariantDerivative`) is Clifford compatible with Clifford
multiplication $`c` on {lean}`W` and with $`\nabla`: for sections {lean}`Y` of {lean}`E` and $`\psi`
of {lean}`W` differentiable at the base point,

$`\nabla^{\omega}_X (c(Y) \psi) = c(\nabla_X Y) \psi + c(Y) \nabla^{\omega}_X \psi`. -/
theorem isCliffordCompatible_spinorCovariantDerivative
    (hcov : cov.IsMetricCompatible) (hA' : IsConnectionForm A') :
    (s.spinorCovariantDerivative o hQ b ρ hρ hs A' cov hcov).IsCliffordCompatible cov
      (s.spinorCliffordMul o hQ b ρ hρ) := by
  rw [spinorCovariantDerivative]
  refine CovariantDerivative.isCliffordCompatible_prod
    (c₁ := s.cliffordMulL o hQ b ρ hρ (neg_neg (1 : ℂ)).symm) (c₂ := s.cliffordMulL o hQ b ρ hρ rfl)
    (fun y w ψ ↦ by simp only [spinorCliffordMul_apply, cliffordMulL_apply_apply]) ?_ ?_ <;>
  · intro Y ψ x hY hψ X
    simp only [cliffordMulL_apply_apply]
    exact covariantDerivative_cliffordMul_connectionForm s hs A' cov hcov hA' _ hY hψ X

end Connection

end TauCeti.SpinCStructure
