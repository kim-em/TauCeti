/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Twist
public import TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.ChargeConjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Charge conjugation of spinors from the label $`E` to the label $`K \otimes E^{-1}`

Let $`s_{\omega}` be the canonical $`\mathrm{Spin}^c` structure of a rank-four bundle with an
orthogonal complex structure $`J` ({name}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`),
$`L` a principal $`U(1)`-bundle with Hermitian line $`E`, and $`K` the canonical line
({name}`TauCeti.OrthonormalFrameBundle.canonicalBundle`). Taubes's isomorphism
$`\operatorname{conj}(s_{\omega} \otimes E) \simeq s_{\omega} \otimes (K \otimes E^{-1})`
({name}`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`) relates the
Seiberg–Witten equations of the label $`E` to those of the label $`K \otimes E^{-1}`. This file
constructs the map of spinors it induces and reads Taubes's decomposition
$`\psi = u_0 \otimes \alpha + \beta` through it.

*The map of spinors.* For a conjugate-linear isometric equivalence $`j : W \simeq W` of the model
Hermitian Clifford module commuting with Clifford multiplication, such as the quaternionic
structure of the spinors of $`\mathrm{Spin}^c(4)`, charge conjugation of spinors
({name}`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv`) followed by the isomorphism of
half-spinor bundles induced by Taubes's isomorphism is a fibrewise conjugate-linear isometric
equivalence

$`\Theta : W^{\varepsilon}(s_{\omega} \otimes E)_x \simeq W^{\varepsilon'}(s_{\omega} \otimes (K \otimes E^{-1}))_x`,
$`\varepsilon' = \operatorname{conj}(\varepsilon)`

({forward}`TauCeti.OrthonormalFrameBundle.halfSpinorBundleChargeConjTwistEquiv`). It commutes with
Clifford multiplication
({forward}`TauCeti.OrthonormalFrameBundle.cliffordMul_halfSpinorBundleChargeConjTwistEquiv`), the
symbol of the Dirac operator. On the positive half-spinors it reverses the two maps of the curvature
equation $`F_A^+ = q(\psi) + \eta`:

$`C_x(\alpha) (\Theta \psi) = -\Theta (C_x(\alpha) \psi)`,  $`q_x(\Theta \psi) = -q_x(\psi)`

({forward}`TauCeti.OrthonormalFrameBundle.cliffordRestriction_halfSpinorBundleChargeConjTwistEquiv`,
{forward}`TauCeti.OrthonormalFrameBundle.quadraticTwoForm_halfSpinorBundleChargeConjTwistEquiv`), so
it exchanges the Clifford projections, $`P_x(\omega) (\Theta \psi) = \Theta (P_x(-\omega) \psi)`
({forward}`TauCeti.OrthonormalFrameBundle.cliffordProjection_halfSpinorBundleChargeConjTwistEquiv`).

*The two components are exchanged.* Write a positive spinor of $`s_{\omega} \otimes E` as
$`\psi = u_0 \otimes \alpha + \beta`, with $`\alpha \in E_x` its $`E`-component in the twisted
splitting $`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`
({name}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd`) and
$`\beta = P_{\beta} \psi`. Then $`\Theta \psi = u_0 \otimes \alpha' + \beta'` with

$`\|\alpha'\| = \|\beta\|`,  $`\|\beta'\| = \|\alpha\|`

({forward (full := TauCeti.OrthonormalFrameBundle.norm_fst_canonicalHalfSpinorTwistEquivProd_halfSpinorBundleChargeConjTwistEquiv)}`norm_fst_canonicalHalfSpinorTwistEquivProd_halfSpinorBundleChargeConjTwistEquiv`,
{forward (full := TauCeti.OrthonormalFrameBundle.norm_cliffordProjection_neg_kahlerForm_halfSpinorBundleChargeConjTwistEquiv)}`norm_cliffordProjection_neg_kahlerForm_halfSpinorBundleChargeConjTwistEquiv`,
in {name}`TauCeti.OrthonormalFrameBundle`), and $`\Theta \psi` lies on the canonical line
$`u_0 \otimes (K \otimes E^{-1})` exactly when $`\alpha = 0`. So the projected curvature term of the
label $`K \otimes E^{-1}` at $`\Theta \psi` is that of the label $`E` at $`\psi` with the roles of
$`\alpha` and $`\beta` exchanged: the projection of $`q_x(\sqrt{r} \Theta \psi) - (r / 4) \omega`
onto $`\mathbb{R} \omega` is $`(r / 4) (\|\beta\|^2 - \|\alpha\|^2 - 1) \omega`, where for the label
$`E` it is $`(r / 4) (\|\alpha\|^2 - \|\beta\|^2 - 1) \omega`
({name}`TauCeti.OrthonormalFrameBundle.starProjection_quadraticTwoForm_twist_sqrt_smul_sub_smul`).

*Involutivity.* Applying the map twice,
$`W^{\varepsilon}(s_{\omega} \otimes E)_x \simeq W^{\varepsilon'}(s_{\omega} \otimes (K \otimes E^{-1}))_x \simeq W^{\varepsilon}(s_{\omega} \otimes (K \otimes (K \otimes E^{-1})^{-1}))_x`,
and identifying the last label with $`E` through $`K \otimes (K \otimes E^{-1})^{-1} \simeq E`
({name}`TauCeti.OrthonormalFrameBundle.twistTensorInverseTensorInverseEquiv`) gives
$`\psi \mapsto -\psi` when $`j^2 = -1` ({name}`TauCeti.OrthonormalFrameBundle`.
{forward (full := TauCeti.OrthonormalFrameBundle.twistTensorInverseTensorInverseEquiv_halfSpinorBundleChargeConjTwistEquiv_eq_neg)}`twistTensorInverseTensorInverseEquiv_halfSpinorBundleChargeConjTwistEquiv_eq_neg`):
the map is involutive modulo the central gauge transformation $`-1`. Underneath, Taubes's
isomorphism applied twice is the equivalence
$`\operatorname{conj}(\operatorname{conj}(s_{\omega} \otimes E)) \simeq s_{\omega} \otimes E` of
charge conjugation itself ({name}`TauCeti.OrthonormalFrameBundle`.
{name (full := TauCeti.OrthonormalFrameBundle.chargeConj_trans_chargeConjTwistEquivTwistCanonicalBundle_trans_eq_chargeConjChargeConjEquiv)}`chargeConj_trans_chargeConjTwistEquivTwistCanonicalBundle_trans_eq_chargeConjChargeConjEquiv`).

The map is constructed from the actual $`\mathrm{Spin}^c` structures and the actual line $`E`, so it
keeps every two-torsion label. Charge conjugation of connections and the Dirac operators on sections
are not treated here.

## Main definitions

All in the namespace {name}`TauCeti.OrthonormalFrameBundle`:

* {forward (full := TauCeti.OrthonormalFrameBundle.halfSpinorBundleChargeConjTwistEquiv)}`halfSpinorBundleChargeConjTwistEquiv`:
  the conjugate-linear isometric equivalence
  $`W^{\varepsilon}(s_{\omega} \otimes E)_x \simeq W^{\varepsilon'}(s_{\omega} \otimes (K \otimes E^{-1}))_x`.

## Main results

All in the namespace {name}`TauCeti.OrthonormalFrameBundle`:

* {forward (full := TauCeti.OrthonormalFrameBundle.cliffordRestriction_halfSpinorBundleChargeConjTwistEquiv)}`cliffordRestriction_halfSpinorBundleChargeConjTwistEquiv`,
  {forward (full := TauCeti.OrthonormalFrameBundle.quadraticTwoForm_halfSpinorBundleChargeConjTwistEquiv)}`quadraticTwoForm_halfSpinorBundleChargeConjTwistEquiv`,
  {forward (full := TauCeti.OrthonormalFrameBundle.cliffordProjection_halfSpinorBundleChargeConjTwistEquiv)}`cliffordProjection_halfSpinorBundleChargeConjTwistEquiv`:
  the map reverses $`C_x` and $`q_x` and exchanges $`P_{\alpha}` and $`P_{\beta}`.
* {forward (full := TauCeti.OrthonormalFrameBundle.cliffordMul_halfSpinorBundleChargeConjTwistEquiv)}`cliffordMul_halfSpinorBundleChargeConjTwistEquiv`:
  it commutes with Clifford multiplication.
* {forward (full := TauCeti.OrthonormalFrameBundle.norm_fst_canonicalHalfSpinorTwistEquivProd_halfSpinorBundleChargeConjTwistEquiv)}`norm_fst_canonicalHalfSpinorTwistEquivProd_halfSpinorBundleChargeConjTwistEquiv`,
  {forward (full := TauCeti.OrthonormalFrameBundle.norm_cliffordProjection_neg_kahlerForm_halfSpinorBundleChargeConjTwistEquiv)}`norm_cliffordProjection_neg_kahlerForm_halfSpinorBundleChargeConjTwistEquiv`:
  it exchanges the norms of the two components of Taubes's decomposition.
* {forward (full := TauCeti.OrthonormalFrameBundle.starProjection_quadraticTwoForm_sqrt_smul_halfSpinorBundleChargeConjTwistEquiv_sub_smul)}`starProjection_quadraticTwoForm_sqrt_smul_halfSpinorBundleChargeConjTwistEquiv_sub_smul`:
  the projected curvature term of the label $`K \otimes E^{-1}` at $`\Theta \psi`.
* {forward (full := TauCeti.OrthonormalFrameBundle.twistTensorInverseTensorInverseEquiv_halfSpinorBundleChargeConjTwistEquiv_eq_neg)}`twistTensorInverseTensorInverseEquiv_halfSpinorBundleChargeConjTwistEquiv_eq_neg`:
  if $`j^2 = -1`, applying the map twice and identifying $`K \otimes (K \otimes E^{-1})^{-1}` with
  $`E` is $`\psi \mapsto -\psi`.

## References

* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.4.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module Module.End TauCeti TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle Orientation.HalfSpinModel
open scoped InnerProductSpace

namespace TauCeti.OrthonormalFrameBundle

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  {hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)}
  {hJ₂ : ∀ x v, J x (J x v) = -v}
  {hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v}
  {hF : finrank ℝ F = 4} {e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))}
  {h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1}
  {h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  (j : W ≃ₗᵢ⋆[ℂ] W) (hj : ∀ v w, j (ρ (ι Q v) w) = ρ (ι Q v) (j w))
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance instFiniteDimensionalRealLabelConjugation : FiniteDimensional ℝ V :=
    .of_fact_finrank_eq_succ 3

/-- The canonical `Spinᶜ` structure, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The circle bundle `K ⊗ E⁻¹` of the conjugate label, abbreviated in this file. -/
local notation "𝔨" =>
  Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) (Inverse Circle L)

/-- Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`, abbreviated in this file. -/
local notation "𝔱" => chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ L

variable (hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ) in
/-- *Charge conjugation of spinors from the label {lean}`E` to the label $`K \otimes E^{-1}`*: the
fibrewise conjugate-linear isometric equivalence
$`W^{\varepsilon}(s_{\omega} \otimes E)_x \simeq W^{\varepsilon'}(s_{\omega} \otimes (K \otimes E^{-1}))_x`,
$`\varepsilon' = \operatorname{conj}(\varepsilon)`, given by charge conjugation of spinors by
{lean}`j` ({name}`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv`) followed by the
isomorphism of half-spinor bundles induced by Taubes's isomorphism
$`\operatorname{conj}(s_{\omega} \otimes E) \simeq s_{\omega} \otimes (K \otimes E^{-1})`
({name}`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`). -/
def halfSpinorBundleChargeConjTwistEquiv {ε ε' : ℂ} (hε : starRingEnd ℂ ε = ε') (x : X) :
    ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε x ≃ₗᵢ⋆[ℂ]
      ((𝔰).twist (𝔨)).halfSpinorBundle o hQ b ρ hρ ε' x :=
  (((𝔰).twist L).halfSpinorBundleChargeConjEquiv o hQ b hρ hρ j hj hε x).trans
    { toLinearEquiv :=
        ((𝔱).associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε') x).toLinearEquiv
      norm_map' := (𝔱).norm_associatedContinuousLinearEquiv }

/-- The map of spinors is charge conjugation followed by the isomorphism of half-spinor bundles
induced by Taubes's isomorphism. -/
theorem halfSpinorBundleChargeConjTwistEquiv_apply {ε ε' : ℂ} (hε : starRingEnd ℂ ε = ε') {x : X}
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε x) :
    halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x ψ =
      (𝔱).associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε') x
        (((𝔰).twist L).halfSpinorBundleChargeConjEquiv o hQ b hρ hρ j hj hε x ψ) :=
  (rfl)

/-- *The map of spinors commutes with Clifford multiplication*:
$`c(v) (\Theta \psi) = \Theta (c(v) \psi)` for $`c(v) : W^{\varepsilon}_x \to W^{-\varepsilon}_x` on
both labels. This is the symbol of the Dirac operator. -/
theorem cliffordMul_halfSpinorBundleChargeConjTwistEquiv {ε ε' δ δ' : ℂ}
    (hε : starRingEnd ℂ ε = ε') (hδ : δ = -ε) (hδ' : δ' = -ε') {x : X} (v : E x)
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε x) :
    ((𝔰).twist (𝔨)).cliffordMul o hQ b ρ hρ hδ' x v
        (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x ψ) =
      halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L
        (by rw [hδ, hδ', map_neg, hε]) x (((𝔰).twist L).cliffordMul o hQ b ρ hρ hδ x v ψ) := by
  rw [halfSpinorBundleChargeConjTwistEquiv_apply, halfSpinorBundleChargeConjTwistEquiv_apply,
    OrthonormalFrameLift.Equiv.cliffordMul_associatedContinuousLinearEquiv,
    SpinCStructure.cliffordMul_halfSpinorBundleChargeConjEquiv _ _ _ _ _ _ _ _ _ hδ hδ']

/-! ### The curvature equation -/

/-- *The map of spinors reverses the Clifford map*:
$`C_x(\alpha) (\Theta \psi) = -\Theta (C_x(\alpha) \psi)` on the positive half-spinors, for every
two-form {lean}`α` of {lean}`E x`. -/
theorem cliffordRestriction_halfSpinorBundleChargeConjTwistEquiv {x : X} (α : ⋀[ℝ]^2 (E x))
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ((𝔰).twist (𝔨)).cliffordRestriction o hQ b ρ hρ x α
        (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L (map_one _) x
          ψ) =
      -halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L (map_one _) x
        (((𝔰).twist L).cliffordRestriction o hQ b ρ hρ x α ψ) := by
  rw [halfSpinorBundleChargeConjTwistEquiv_apply, halfSpinorBundleChargeConjTwistEquiv_apply,
    OrthonormalFrameLift.Equiv.cliffordRestriction_associatedContinuousLinearEquiv,
    SpinCStructure.cliffordRestriction_halfSpinorBundleChargeConjEquiv, map_neg]

/-- *The map of spinors reverses the quadratic two-form*: $`q_x(\Theta \psi) = -q_x(\psi)`. Since
charge conjugation of connections negates the curvature, it carries the curvature equation
$`F_A^+ = q(\psi) + \eta` of the label {lean}`E` to that of the label $`K \otimes E^{-1}` with
forcing $`-\eta`. -/
theorem quadraticTwoForm_halfSpinorBundleChargeConjTwistEquiv {x : X}
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ((𝔰).twist (𝔨)).quadraticTwoForm o hQ b ρ hρ x
        (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L (map_one _) x
          ψ) =
      -((𝔰).twist L).quadraticTwoForm o hQ b ρ hρ x ψ := by
  rw [halfSpinorBundleChargeConjTwistEquiv_apply,
    OrthonormalFrameLift.Equiv.quadraticTwoForm_associatedContinuousLinearEquiv,
    SpinCStructure.quadraticTwoForm_halfSpinorBundleChargeConjEquiv]

/-- *The map of spinors exchanges the Clifford projections*:
$`P_x(\omega) (\Theta \psi) = \Theta (P_x(-\omega) \psi)` for every two-form {lean}`ω` of
{lean}`E x`. -/
theorem cliffordProjection_halfSpinorBundleChargeConjTwistEquiv {x : X} (ω : ⋀[ℝ]^2 (E x))
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ((𝔰).twist (𝔨)).cliffordProjection o hQ b ρ hρ x ω
        (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L (map_one _) x
          ψ) =
      halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L (map_one _) x
        (((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-ω) ψ) := by
  rw [halfSpinorBundleChargeConjTwistEquiv_apply, halfSpinorBundleChargeConjTwistEquiv_apply,
    OrthonormalFrameLift.Equiv.cliffordProjection_associatedContinuousLinearEquiv,
    SpinCStructure.cliffordProjection_halfSpinorBundleChargeConjEquiv]

/-! ### Involutivity -/

/-- *The map of spinors is involutive modulo the central gauge group.* If $`j^2 = -1`, as for the
quaternionic structure of the spinors, then applying the map of spinors twice,
$`W^{\varepsilon}(s_{\omega} \otimes E)_x \simeq W^{\varepsilon'}(s_{\omega} \otimes (K \otimes E^{-1}))_x \simeq W^{\varepsilon}(s_{\omega} \otimes (K \otimes (K \otimes E^{-1})^{-1}))_x`,
and reading the result in $`s_{\omega} \otimes E` through
$`K \otimes (K \otimes E^{-1})^{-1} \simeq E`
({name}`TauCeti.OrthonormalFrameBundle.twistTensorInverseTensorInverseEquiv`) is
$`\psi \mapsto -\psi`, the action of the central gauge transformation $`-1`. The equivalences of
$`\mathrm{Spin}^c` structures compose to charge conjugation's own
$`\operatorname{conj}(\operatorname{conj}(s_{\omega} \otimes E)) \simeq s_{\omega} \otimes E`
({name}`TauCeti.OrthonormalFrameBundle`.
{name}`chargeConj_trans_chargeConjTwistEquivTwistCanonicalBundle_trans_eq_chargeConjChargeConjEquiv`),
on which charge conjugating spinors twice is $`-1`
({name}`TauCeti.SpinCStructure.chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_eq_neg`).
-/
theorem twistTensorInverseTensorInverseEquiv_halfSpinorBundleChargeConjTwistEquiv_eq_neg
    (hjj : ∀ w, j (j w) = -w) {ε ε' : ℂ} (hε : starRingEnd ℂ ε = ε') {x : X}
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε x) :
    (twistTensorInverseTensorInverseEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ L).associatedContinuousLinearEquiv
        ℂ (o.HalfSpinModel hQ b ρ hρ ε) x
        (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj (𝔨)
          (by rw [← hε, Complex.conj_conj]) x
          (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x ψ)) =
      -ψ := by
  have hε' : starRingEnd ℂ ε' = ε := by rw [← hε, Complex.conj_conj]
  rw [halfSpinorBundleChargeConjTwistEquiv_apply, halfSpinorBundleChargeConjTwistEquiv_apply,
    SpinCStructure.halfSpinorBundleChargeConjEquiv_associatedContinuousLinearEquiv,
    ← ((𝔰).twist L).chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_eq_neg o hQ b hρ hρ j
      hj hε j hj hε' hjj ψ,
    ← chargeConj_trans_chargeConjTwistEquivTwistCanonicalBundle_trans_eq_chargeConjChargeConjEquiv
      hJ hJ₂ hJ₀ hF e h₀ h₂ L]
  -- The induced maps of associated bundles compose.
  rw [OrthonormalFrameLift.Equiv.trans_toPrincipalBundleEquiv,
    OrthonormalFrameLift.Equiv.trans_toPrincipalBundleEquiv,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_trans,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_trans, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply]

/-! ### Taubes's decomposition under the map of spinors -/

section Projection

variable {Jc : Bundle.ContinuousComplexStructure F E} (hJc : ∀ x v, Jc x v = J x v)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [Fact (finrank ℝ F = 2 * finrank ℂ G)]
  [FiniteDimensional ℂ G] [FiniteDimensional ℝ F]
  (hrank : finrank ℂ (eigenspace (ρ (chirality Q o)) 1) = 2)
  {ω : o.HalfSpinModel hQ b ρ hρ 1 [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0)
  {u : o.HalfSpinModel hQ b ρ hρ 1} (hu₀ : u ≠ 0)
  {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : SeibergWitten.cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)
  (hωV : o.hodgeStar (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V) JV.kahlerForm =
    JV.kahlerForm)
  {x : X} [FiniteDimensional ℝ (E x)] {Jx : AlmostComplexStructure (E x)}
  (hJx : ∀ v, Jx v = J x v)

/-- The map of spinors on the positive half-spinors over `x`, abbreviated in this section. -/
local notation "Θ" =>
  halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L (map_one _) x

/-- The twisted splitting of the label `E`, abbreviated in this section. -/
local notation "σE" =>
  canonicalHalfSpinorTwistEquivProd (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank hω hu₀ L x

/-- The twisted splitting of the label `K ⊗ E⁻¹`, abbreviated in this section. -/
local notation "σK" =>
  canonicalHalfSpinorTwistEquivProd (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank hω hu₀ (𝔨) x

include hJV hu hu₁ hωV hJx in
/-- *The {lean}`E`-component of the conjugate is the $`\beta`-component*: the component $`\alpha'`
of $`\Theta \psi` in the twisted splitting
$`W^+(s_{\omega} \otimes (K \otimes E^{-1}))_x \simeq (K \otimes E^{-1})_x \times (K^{-1}_x \otimes (K \otimes E^{-1})_x)`
has the norm of $`\beta = P_{\beta} \psi`. -/
theorem norm_fst_canonicalHalfSpinorTwistEquivProd_halfSpinorBundleChargeConjTwistEquiv
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖((σK) ((Θ) ψ)).1‖ =
      ‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ := by
  rw [← norm_cliffordProjection_twist_kahlerForm_apply (G := G) hJc hrank hω hu₀ (𝔨) hJV hu hu₁ hωV
      hJx,
    cliffordProjection_halfSpinorBundleChargeConjTwistEquiv, LinearIsometryEquiv.norm_map]

include hJV hu hu₁ hωV hJx in
/-- *The $`\beta`-component of the conjugate is the {lean}`E`-component*:
$`\beta' = P_{\beta}(\Theta \psi)` has the norm of the {lean}`E`-component $`\alpha` of {lean}`ψ` in
the twisted splitting $`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`. -/
theorem norm_cliffordProjection_neg_kahlerForm_halfSpinorBundleChargeConjTwistEquiv
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖((𝔰).twist (𝔨)).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ((Θ) ψ)‖ =
      ‖((σE) ψ).1‖ := by
  rw [cliffordProjection_halfSpinorBundleChargeConjTwistEquiv, neg_neg,
    LinearIsometryEquiv.norm_map,
    norm_cliffordProjection_twist_kahlerForm_apply (G := G) hJc hrank hω hu₀ L hJV hu hu₁ hωV hJx]

include hJV hu hu₁ hωV hJx in
/-- *The conjugate lies on the canonical line exactly when $`\alpha = 0`*: the
$`K^{-1} \otimes (K \otimes E^{-1})`-component of $`\Theta \psi` vanishes exactly when the
{lean}`E`-component of {lean}`ψ` does. So the map of spinors carries the summand $`K^{-1} \otimes E`
of $`W^+(s_{\omega} \otimes E)` onto the canonical line $`u_0 \otimes (K \otimes E^{-1})`. -/
theorem snd_canonicalHalfSpinorTwistEquivProd_halfSpinorBundleChargeConjTwistEquiv_eq_zero_iff
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ((σK) ((Θ) ψ)).2 = 0 ↔ ((σE) ψ).1 = 0 := by
  rw [← cliffordProjection_twist_kahlerForm_apply_eq_self_iff (G := G) hJc hrank hω hu₀ (𝔨) hJV
      hu hu₁ hωV hJx, cliffordProjection_halfSpinorBundleChargeConjTwistEquiv, (Θ).injective.eq_iff,
    SpinCStructure.cliffordProjection_neg_apply, sub_eq_self,
    ← norm_eq_zero (a := ((𝔰).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ),
    norm_cliffordProjection_twist_kahlerForm_apply (G := G) hJc hrank hω hu₀ L hJV hu hu₁ hωV hJx]
  exact norm_eq_zero (a := ((σE) ψ).1)

include hJV hu hu₁ hωV hJx in
/-- *The {lean}`ω`-component of $`q_x` at the conjugate*:
$`\langle q_x(\Theta \psi), \omega \rangle = (\|\beta\|^2 - \|\alpha\|^2) / 2`, with $`\alpha` the
{lean}`E`-component of {lean}`ψ` and $`\beta = P_{\beta} \psi`. -/
theorem inner_quadraticTwoForm_halfSpinorBundleChargeConjTwistEquiv_kahlerForm
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ⟪((𝔰).twist (𝔨)).quadraticTwoForm o hQ b ρ hρ x ((Θ) ψ), Jx.kahlerForm⟫_ℝ =
      (‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2 -
        ‖((σE) ψ).1‖ ^ 2) / 2 := by
  rw [quadraticTwoForm_halfSpinorBundleChargeConjTwistEquiv, inner_neg_left,
    inner_quadraticTwoForm_twist_kahlerForm (G := G) hJc hrank hω hu₀ L hJV hu hu₁ hωV hJx]
  ring

include hJV hu hu₁ hωV hJx in
/-- *The projected curvature term of the label $`K \otimes E^{-1}` at the conjugate*: for a positive
spinor {lean}`ψ` of $`s_{\omega} \otimes E`, the orthogonal projection of
$`q_x(\sqrt{r} \Theta \psi) - (r / 4) \omega` onto the line $`\mathbb{R} \omega` is
$`(r / 4) (\|\beta\|^2 - \|\alpha\|^2 - 1) \omega`, with $`\alpha \in E_x` the {lean}`E`-component
of {lean}`ψ` and $`\beta = P_{\beta} \psi`. For the label {lean}`E` at {lean}`ψ` it is
$`(r / 4) (\|\alpha\|^2 - \|\beta\|^2 - 1) \omega`
({name}`TauCeti.OrthonormalFrameBundle.starProjection_quadraticTwoForm_twist_sqrt_smul_sub_smul`):
the roles of $`\alpha` and $`\beta` in Taubes's projected curvature equation are exchanged. -/
theorem starProjection_quadraticTwoForm_sqrt_smul_halfSpinorBundleChargeConjTwistEquiv_sub_smul
    {r : ℝ} (hr : 0 ≤ r) (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (ℝ ∙ Jx.kahlerForm).starProjection
        (((𝔰).twist (𝔨)).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • (Θ) ψ) -
          (r / 4) • Jx.kahlerForm) =
      (r / 4 * (‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2 -
        ‖((σE) ψ).1‖ ^ 2 - 1)) • Jx.kahlerForm := by
  rw [SpinCStructure.starProjection_quadraticTwoForm_sqrt_smul_sub_smul _
      (norm_kahlerForm_sq_eq_two hF hJx) hr,
    norm_cliffordProjection_twist_kahlerForm_apply (G := G) hJc hrank hω hu₀ (𝔨) hJV hu hu₁ hωV hJx,
    norm_fst_canonicalHalfSpinorTwistEquivProd_halfSpinorBundleChargeConjTwistEquiv j hj L
      (G := G) hJc
      hrank hω hu₀ hJV hu hu₁ hωV hJx,
    norm_cliffordProjection_neg_kahlerForm_halfSpinorBundleChargeConjTwistEquiv j hj L
      (G := G) hJc hrank hω hu₀ hJV hu hu₁ hωV hJx]

end Projection

end TauCeti.OrthonormalFrameBundle
