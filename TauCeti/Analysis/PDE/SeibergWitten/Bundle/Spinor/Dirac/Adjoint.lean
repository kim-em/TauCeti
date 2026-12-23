/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The chiral $`\operatorname{Spin}^c` Dirac operators are formal adjoints of each other

Let $`B` be a Riemannian four-manifold without boundary, with its Levi-Civita connection and
Riemannian volume, $`s` a smooth $`\operatorname{Spin}^c` structure on its tangent bundle with
half-spinor bundles $`W^+ = W^1` and $`W^- = W^{-1}`, and $`A'` a connection form on the determinant
circle bundle of $`s`. They give the chiral $`\operatorname{Spin}^c` Dirac operators
$`D_A^{\varepsilon} : \Gamma(W^{\varepsilon}) \to \Gamma(W^{-\varepsilon})`
({name}`TauCeti.SpinCStructure.halfSpinorDiracOperator`). This file proves that $`D_A^-` is the
formal $`L^2` adjoint of $`D_A^+`, and conversely: for smooth sections $`\psi` of $`W^{\varepsilon}`
and $`\varphi` of $`W^{-\varepsilon}`, one of which has compact support,

$`\int \operatorname{Re}\langle D_A^{\varepsilon} \psi, \varphi \rangle \, dV = \int \operatorname{Re}\langle \psi, D_A^{-\varepsilon} \varphi \rangle \, dV`

({forward}`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left`
and its variant
{forward (full := TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right)}`integral_re_inner_halfSpinorDiracOperator_left_eq_right`
for compactly supported $`\varphi`). The real part of the Hermitian metric of the half-spinor
bundles is the real inner product of their underlying real bundles, so this is the integration by
parts
{name}`CovariantDerivative.IsMetricCompatible.integral_inner_diracOperator_left_eq_right_of_isCompact_left`
of the Dirac operators of two Clifford multiplications
$`c(v) : W^{\varepsilon} \to W^{-\varepsilon}` and $`c'(v) : W^{-\varepsilon} \to W^{\varepsilon}`
with $`c'(v)` minus the adjoint of $`c(v)`. Its hypotheses are:

* the $`\operatorname{Spin}^c` connection on each half-spinor bundle is compatible with the
  Hermitian metric ({name}`TauCeti.AssociatedBundle.isMetricCompatible_covariantDerivative`);
* Clifford multiplication is skew-adjoint ({name}`TauCeti.SpinCStructure.inner_cliffordMul_left`)
  and a smooth section of
  $`\operatorname{Hom}(TB, \operatorname{Hom}(W^{\varepsilon}, W^{-\varepsilon}))`
  ({name}`TauCeti.SpinCStructure.contMDiff_cliffordMulL`);
* the $`\operatorname{Spin}^c` connection is compatible with Clifford multiplication and the
  Levi-Civita connection
  ({name}`TauCeti.SpinCStructure.covariantDerivative_cliffordMul_connectionForm`).

For a compactly supported smooth $`\psi`, taking $`\varphi = D_A^{\varepsilon} \psi` gives the
*energy identity*

$`\int \operatorname{Re}\langle D_A^{-\varepsilon} D_A^{\varepsilon} \psi, \psi \rangle \, dV = \int \| D_A^{\varepsilon} \psi \|^2 \, dV`

({forward}`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_self`),
through which a Weitzenböck formula for $`D_A^- D_A^+` becomes an integral identity for a solution
of the Dirac equation $`D_A^+ \psi = 0`.

## Main results

* {forward}`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left`,
  {forward}`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right`: the
  chiral Dirac operators $`D_A^{\varepsilon}` and $`D_A^{-\varepsilon}` are formal adjoints of each
  other.
* {forward}`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_self`:
  $`\int \operatorname{Re}\langle D_A^{-\varepsilon} D_A^{\varepsilon} \psi, \psi \rangle \, dV = \int \| D_A^{\varepsilon} \psi \|^2 \, dV`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §5.1.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, §5 (Proposition 5.3: Dirac operators of Dirac bundles are formally self-adjoint).
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance : IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- *The chiral $`\operatorname{Spin}^c` Dirac operators are formal adjoints of each other*, when
the first section has compact support. Let {lean}`B` be a Riemannian four-manifold without boundary
with its Levi-Civita connection and Riemannian volume, {lean}`s` a smooth $`\operatorname{Spin}^c`
structure on $`TB` and {lean}`A'` a connection form on its determinant circle bundle. For smooth
sections {lean}`ψ` of $`W^{\varepsilon}` and {lean}`φ` of $`W^{\varepsilon'}`,
$`\varepsilon' = -\varepsilon`, with {lean}`ψ` compactly supported,

$`\int \operatorname{Re}\langle D_A^{\varepsilon} \psi, \varphi \rangle \, dV = \int \operatorname{Re}\langle \psi, D_A^{\varepsilon'} \varphi \rangle \, dV`.

For $`\varepsilon = 1` this says that $`D_A^- : \Gamma(W^-) \to \Gamma(W^+)` is the formal adjoint
of $`D_A^+ : \Gamma(W^+) \to \Gamma(W^-)`. -/
theorem integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left
    (hε : ε' = -ε) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε' y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    (hφ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y (φ y)))
    (hψc : IsCompact (closure {x | ψ x ≠ 0})) :
    ∫ x, (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hε
          (isMetricCompatible_leviCivitaConnection IB) ψ x, φ x⟫_ℂ).re ∂riemannianVolume IB B =
      ∫ x, (⟪ψ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
          (neg_eq_iff_eq_neg.mp hε.symm) (isMetricCompatible_leviCivitaConnection IB) φ x⟫_ℂ).re
        ∂riemannianVolume IB B := by
  have hLC := isMetricCompatible_leviCivitaConnection IB (M := B)
  set LC := leviCivitaConnection IB B
  have hε' : ε = -ε' := neg_eq_iff_eq_neg.mp hε.symm
  -- The real inner products of the model half-spinors, and so of the half-spinor bundles, are the
  -- real parts of their Hermitian inner products.
  let (δ : ℂ) : InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ δ) :=
    InnerProductSpace.complexToReal
  have hre {δ : ℂ} {x : B} (u v : s.halfSpinorBundle o hQ b ρ hρ δ x) :
      ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
    obtain ⟨p, u, rfl⟩ := AssociatedBundle.exists_mk u
    obtain ⟨v, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) p).2 v
    rw [AssociatedBundle.inner_mk, AssociatedBundle.inner_mk]
    exact real_inner_eq_re_inner ℂ u v
  have := AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := s.P) (F := o.HalfSpinModel hQ b ρ hρ ε)
  have := AssociatedBundle.contMDiffVectorBundle (n := ∞) (IB := IB) (𝕜 := ℝ) (G := SpinC) IC
    (P := s.P) (F := o.HalfSpinModel hQ b ρ hρ ε')
  have hω := s.isConnectionForm_connectionForm hs _ A'
    (LC.isConnectionForm_orthonormalFrameConnectionForm hLC) hA'
  have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
    (F := o.HalfSpinModel hQ b ρ hρ ε) hω ⊤
  simp only [← hre]
  rw [funext (halfSpinorDiracOperator_def s hs A' LC hε hLC ψ),
    funext (halfSpinorDiracOperator_def s hs A' LC hε' hLC φ)]
  refine (AssociatedBundle.isMetricCompatible_covariantDerivative hω
    ).integral_inner_diracOperator_left_eq_right_of_isCompact_left
    (s.contMDiff_cliffordMulL hs hε') (fun x v u w ↦ ?_) (fun Y τ hY hτ x X ↦ ?_) hψ hφ hψc
  · -- Clifford multiplication is skew-adjoint.
    rw [hre, hre, cliffordMulL_apply_apply, cliffordMulL_apply_apply, inner_cliffordMul_left,
      Complex.neg_re]
  · -- The `Spinᶜ` connection is compatible with Clifford multiplication.
    simp only [cliffordMulL_apply_apply]
    exact covariantDerivative_cliffordMul_connectionForm s hs A' LC hLC hA' hε'
      (hY.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp)) X

/-- *The chiral $`\operatorname{Spin}^c` Dirac operators are formal adjoints of each other*, when
the second section has compact support. With {lean}`B`, {lean}`s` and {lean}`A'` as in
{name}`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left`,
for smooth sections {lean}`ψ` of $`W^{\varepsilon}` and {lean}`φ` of $`W^{\varepsilon'}`,
$`\varepsilon' = -\varepsilon`, with {lean}`φ` compactly supported,

$`\int \operatorname{Re}\langle D_A^{\varepsilon} \psi, \varphi \rangle \, dV = \int \operatorname{Re}\langle \psi, D_A^{\varepsilon'} \varphi \rangle \, dV`.
-/
theorem integral_re_inner_halfSpinorDiracOperator_left_eq_right
    (hε : ε' = -ε) (hA' : IsConnectionForm A')
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε' y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    (hφ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y (φ y)))
    (hφc : IsCompact (closure {x | φ x ≠ 0})) :
    ∫ x, (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hε
          (isMetricCompatible_leviCivitaConnection IB) ψ x, φ x⟫_ℂ).re ∂riemannianVolume IB B =
      ∫ x, (⟪ψ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
          (neg_eq_iff_eq_neg.mp hε.symm) (isMetricCompatible_leviCivitaConnection IB) φ x⟫_ℂ).re
        ∂riemannianVolume IB B := by
  -- Exchange the roles of `ψ` and `φ`, and the two sides of the Hermitian metric.
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
    ((integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left s hs A'
      (neg_eq_iff_eq_neg.mp hε.symm) hA' hφ hψ hφc).symm.trans
      (integral_congr_ae (.of_forall fun x ↦ ?_))) <;>
  exact inner_re_symm (𝕜 := ℂ) _ _

/-- *The energy identity of the chiral $`\operatorname{Spin}^c` Dirac operator.* With {lean}`B`,
{lean}`s` and {lean}`A'` as in
{name}`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left`,
for a compactly supported smooth section {lean}`ψ` of $`W^{\varepsilon}` and
$`\varepsilon' = -\varepsilon`,

$`\int \operatorname{Re}\langle D_A^{\varepsilon'} D_A^{\varepsilon} \psi, \psi \rangle \, dV = \int \| D_A^{\varepsilon} \psi \|^2 \, dV`.

For $`\varepsilon = 1` this is the form
$`\int \operatorname{Re}\langle D_A^- D_A^+ \psi, \psi \rangle \, dV = \int \| D_A^+ \psi \|^2 \, dV`
in which a Weitzenböck formula for $`D_A^- D_A^+` is integrated. -/
theorem integral_re_inner_halfSpinorDiracOperator_halfSpinorDiracOperator_self
    (hε : ε' = -ε) (hA' : IsConnectionForm A') {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)))
    (hψc : IsCompact (closure {x | ψ x ≠ 0})) :
    ∫ x, (⟪s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B)
          (neg_eq_iff_eq_neg.mp hε.symm) (isMetricCompatible_leviCivitaConnection IB)
          (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hε
            (isMetricCompatible_leviCivitaConnection IB) ψ) x, ψ x⟫_ℂ).re
        ∂riemannianVolume IB B =
      ∫ x, ‖s.halfSpinorDiracOperator o hQ b ρ hρ hs A' (leviCivitaConnection IB B) hε
          (isMetricCompatible_leviCivitaConnection IB) ψ x‖ ^ 2 ∂riemannianVolume IB B := by
  -- `Re⟪D' D ψ, ψ⟫ = Re⟪ψ, D' D ψ⟫`, then integrate by parts against `φ = D ψ`.
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
    ((integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left s hs A' hε hA' hψ
      (s.contMDiff_halfSpinorDiracOperator hs A' (leviCivitaConnection IB B) hε
        (isMetricCompatible_leviCivitaConnection IB) hA' hψ) hψc).symm.trans
      (integral_congr_ae (.of_forall fun x ↦ ?_)))
  · exact inner_re_symm (𝕜 := ℂ) _ _
  · exact inner_self_eq_norm_sq (𝕜 := ℂ) _

end TauCeti.SpinCStructure
