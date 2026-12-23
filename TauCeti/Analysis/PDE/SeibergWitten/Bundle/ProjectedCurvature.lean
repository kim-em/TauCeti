/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Twist
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's projected curvature equation on the fibres of a $`\mathrm{Spin}^c` structure

On a symplectic four-manifold Taubes perturbs the curvature equation of the Seiberg–Witten equations
by a large multiple $`r` of the symplectic form. For $`A = A_0 + 2 a`, with $`a` a connection on the
Hermitian line $`L_{\mathbb{C}} = L \times_{U(1)} \mathbb{C}` of the label $`L`, write $`G = i F_a`,
so that $`2 G = i (F_A - F_{A_0})`. With a forcing $`\eta` the curvature equation reads, on real
two-forms,

$`G + \star G = (r / 4) \omega - q(\sqrt{r} \psi) - \eta`,

where $`q` is the quadratic two-form of the positive spinors and $`\psi` the normalized spinor. This
is the equation of {module}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature` in the flat
model. This file proves its projection onto the line $`\mathbb{R} \omega` on every fibre of a
$`\mathrm{Spin}^c` structure, by specializing the projection of
$`G + \star G = \kappa \omega - q - \eta` for any two-form $`q`
({name}`TauCeti.SeibergWitten.inner_div_two_eq_of_add_hodgeStar_eq_smul_sub_sub`) to
$`q = q_x(\sqrt{r} \psi)`.

*Any $`\mathrm{Spin}^c` structure.* Let $`\omega` be a two-form of the fibre over $`x` that is
self-dual for the Hodge star of some orientation of the fibre and has $`\|\omega\|^2 = 2`. If $`G`
and $`\eta` satisfy the equation above, then

$`\langle \omega, G \rangle / 2 = (r / 8) (1 - \|P_x(\omega) \psi\|^2 + \|P_x(-\omega) \psi\|^2) - \langle \omega, \eta \rangle / 4`

({forward}`TauCeti.SpinCStructure.inner_div_two_eq_of_add_hodgeStar_eq`), where $`P_x(\pm\omega)`
are the Clifford projections ({name}`TauCeti.SpinCStructure.cliffordProjection`). Equivalently, the
orthogonal projection of $`2 G + \eta` onto $`\mathbb{R} \omega` is
$`(r / 4) (1 - \|P_x(\omega) \psi\|^2 + \|P_x(-\omega) \psi\|^2) \omega`
({forward}`TauCeti.SpinCStructure.starProjection_two_smul_add_eq_of_add_hodgeStar_eq`), and the
$`\omega`-component of $`G` differs from
$`(r / 8) (1 - \|P_x(\omega) \psi\|^2 + \|P_x(-\omega) \psi\|^2)` by at most
$`\sqrt{2} \|\eta\| / 4`
({forward}`TauCeti.SpinCStructure.abs_inner_div_two_sub_le_of_add_hodgeStar_eq`).

*The canonical $`\mathrm{Spin}^c` structure.* For the canonical $`\mathrm{Spin}^c` structure
$`s_{\omega}` of a rank-four bundle with an orthogonal complex structure $`J`, when the Kähler form
of the model is self-dual for the orientation of the model, the Kähler two-vector $`\omega` of $`J`
is self-dual on every fibre for the orientation that $`s_{\omega}` induces
({name}`TauCeti.OrthonormalFrameBundle.hodgeStar_kahlerForm`): a frame of $`s_{\omega}` carries
$`\omega` to the Kähler form of the model and intertwines the Hodge stars. Under this assumption,
with Taubes's splitting $`\psi = \alpha u_0 + \beta`, where $`u_0` is the canonical spinor,
$`\alpha = \langle u_0, \psi \rangle` and $`\beta = P_{\beta} \psi`, the projected equation reads

$`\langle \omega, G \rangle / 2 = (r / 8) (1 - |\alpha|^2 + \|\beta\|^2) - \langle \omega, \eta \rangle / 4`,
$`\pi_{\omega} (2 G + \eta) = (r / 4) (1 - |\alpha|^2 + \|\beta\|^2) \omega`

({forward}`TauCeti.OrthonormalFrameBundle.inner_kahlerForm_div_two_eq_of_add_hodgeStar_eq`,
{forward}`TauCeti.OrthonormalFrameBundle.starProjection_two_smul_add_eq_of_add_hodgeStar_eq`). For
the twisted structure $`s_{\omega} \otimes L_{\mathbb{C}}` of a Hermitian line
$`L_{\mathbb{C}} = L \times_{U(1)} \mathbb{C}`, a positive spinor is
$`\psi = u_0 \otimes \alpha + \beta` with $`\alpha \in (L_{\mathbb{C}})_x`, and the same identities
hold with this $`\alpha`
({forward}`TauCeti.OrthonormalFrameBundle.inner_kahlerForm_div_two_eq_of_add_hodgeStar_eq_twist`,
{forward}`TauCeti.OrthonormalFrameBundle.starProjection_two_smul_add_eq_of_add_hodgeStar_eq_twist`).
The Hodge star there is the one of the orientation induced by $`s_{\omega}`, the orientation of the
symplectic manifold.

The $`\omega`-component $`\langle \omega, G \rangle / 2` is the quantity $`c` of Taubes's Hermitian
curvature estimate: the smallest eigenvalue of the Hermitian part of $`G` is
$`c - |G^-| / \sqrt{2}`. Its value $`(r / 8) (1 - |\alpha|^2 + \|\beta\|^2)` up to the forcing is
the input through which the curvature controls the defect $`1 - |\alpha|^2`.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and §3.
-/

public section

noncomputable section

open Bundle Module Module.End TauCeti CliffordAlgebra
open scoped InnerProductSpace TensorProduct

universe w

/-! ### The projected curvature equation for any $`\mathrm{Spin}^c` structure -/

namespace TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  (s : SpinCStructure F E 4) {x : X} [Fact (finrank ℝ (E x) = 4)]

/-- The dimension {name}`Fact` makes the fibre finite-dimensional. -/
local instance finiteDimensionalProjectedCurvatureFiber : FiniteDimensional ℝ (E x) :=
  .of_fact_finrank_eq_succ 3

variable {oE : Orientation ℝ (E x) (Fin 4)}
  {ω : ⋀[ℝ]^2 (E x)} (hω : oE.hodgeStar (Eq.symm (Fact.out : finrank ℝ (E x) = 4)) ω = ω)
  (hω₂ : ‖ω‖ ^ 2 = 2)
  {r : ℝ} (hr : 0 ≤ r) {G η : ⋀[ℝ]^2 (E x)} {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x}

include hω hω₂ hr

/-- *The {lean}`ω`-component of the curvature*: if
$`G + \star G = (r / 4) \omega - q_x(\sqrt{r} \psi) - \eta`, the large-parameter curvature equation
for $`G = i F_a`, on a fibre where {lean}`ω` is self-dual with $`\|\omega\|^2 = 2`, then
$`\langle \omega, G \rangle / 2 = (r / 8) (1 - \|P_x(\omega) \psi\|^2 + \|P_x(-\omega) \psi\|^2) - \langle \omega, \eta \rangle / 4`.
-/
theorem inner_div_two_eq_of_add_hodgeStar_eq
    (hG : G + oE.hodgeStar (Eq.symm (Fact.out : finrank ℝ (E x) = 4)) G =
      (r / 4) • ω - s.quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    ⟪ω, G⟫_ℝ / 2 = r / 8 * (1 - ‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 +
      ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2) - ⟪ω, η⟫_ℝ / 4 := by
  rw [SeibergWitten.inner_div_two_eq_of_add_hodgeStar_eq_smul_sub_sub _ hω hω₂ hG,
    ← real_inner_comm ω, inner_quadraticTwoForm_sqrt_smul s ω hr]
  ring

/-- *The projected curvature equation*: if
$`G + \star G = (r / 4) \omega - q_x(\sqrt{r} \psi) - \eta` on a fibre where {lean}`ω` is self-dual
with $`\|\omega\|^2 = 2`, the orthogonal projection of $`2 G + \eta` onto $`\mathbb{R} \omega` is
$`(r / 4) (1 - \|P_x(\omega) \psi\|^2 + \|P_x(-\omega) \psi\|^2) \omega`. For $`G = i F_a` and
$`A = A_0 + 2 a`, the form $`2 G` is $`i (F_A - F_{A_0})`. -/
theorem starProjection_two_smul_add_eq_of_add_hodgeStar_eq
    (hG : G + oE.hodgeStar (Eq.symm (Fact.out : finrank ℝ (E x) = 4)) G =
      (r / 4) • ω - s.quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    (ℝ ∙ ω).starProjection ((2 : ℝ) • G + η) =
      (r / 4 * (1 - ‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 +
        ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2)) • ω := by
  rw [SeibergWitten.starProjection_two_smul_add_eq_of_add_hodgeStar_eq_smul_sub_sub _ hω hω₂ hG,
    ← real_inner_comm ω, inner_quadraticTwoForm_sqrt_smul s ω hr]
  congr 1
  ring

/-- *The projected curvature equation, up to the forcing*: if
$`G + \star G = (r / 4) \omega - q_x(\sqrt{r} \psi) - \eta` on a fibre where {lean}`ω` is self-dual
with $`\|\omega\|^2 = 2`, the {lean}`ω`-component $`\langle \omega, G \rangle / 2` is
$`(r / 8) (1 - \|P_x(\omega) \psi\|^2 + \|P_x(-\omega) \psi\|^2)` up to $`\sqrt{2} \|\eta\| / 4`. -/
theorem abs_inner_div_two_sub_le_of_add_hodgeStar_eq
    (hG : G + oE.hodgeStar (Eq.symm (Fact.out : finrank ℝ (E x) = 4)) G =
      (r / 4) • ω - s.quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    |⟪ω, G⟫_ℝ / 2 - r / 8 * (1 - ‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 +
      ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2)| ≤ √2 * ‖η‖ / 4 := by
  convert SeibergWitten.abs_inner_div_two_sub_le_of_add_hodgeStar_eq_smul_sub_sub _ hω hω₂ hG
    using 3
  rw [← real_inner_comm ω, inner_quadraticTwoForm_sqrt_smul s ω hr]
  ring

end TauCeti.SpinCStructure

/-! ### The canonical $`\mathrm{Spin}^c` structure and its twists -/

namespace TauCeti.OrthonormalFrameBundle

open Orientation.HalfSpinModel SeibergWitten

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

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalProjectedCurvatureModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)
  (hωV : o.hodgeStar (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V) JV.kahlerForm =
    JV.kahlerForm)
  {x : X} [Fact (finrank ℝ (E x) = 4)] {Jx : AlmostComplexStructure (E x)}
  (hJx : ∀ v, Jx v = J x v)

/-- The dimension {name}`Fact` makes the fibre finite-dimensional. -/
local instance finiteDimensionalProjectedCurvatureCanonicalFiber : FiniteDimensional ℝ (E x) :=
  .of_fact_finrank_eq_succ 3

/-- The canonical `Spinᶜ` structure, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The Hodge star of two-forms on the fibre `E x`, for the orientation induced by the canonical
`Spinᶜ` structure, abbreviated in this file. -/
local notation "⋆ₓ" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure F E 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (E x) = 4) : 2 + 2 = finrank ℝ (E x))

/-- The canonical spinor at `x`, abbreviated in this file. -/
local notation "u₀" => canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x

variable (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2)

include hJV hu hu₁ hωV hrank hJx in
/-- *The $`\omega`-component of the curvature in Taubes's splitting*: if
$`G + \star G = (r / 4) \omega - q_x(\sqrt{r} \psi) - \eta` on the fibre of the canonical
$`\mathrm{Spin}^c` structure, for the Kähler two-vector $`\omega` of {lean}`J`, then
$`\langle \omega, G \rangle / 2 = (r / 8) (1 - |\alpha|^2 + \|\beta\|^2) - \langle \omega, \eta \rangle / 4`,
where $`\psi = \alpha u_0 + \beta`, $`\alpha = \langle u_0, \psi \rangle` and
$`\beta = P_{\beta} \psi`. -/
theorem inner_kahlerForm_div_two_eq_of_add_hodgeStar_eq {r : ℝ} (hr : 0 ≤ r)
    {G η : ⋀[ℝ]^2 (E x)} {ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x}
    (hG : G + ⋆ₓ G =
      (r / 4) • Jx.kahlerForm - (𝔰).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    ⟪Jx.kahlerForm, G⟫_ℝ / 2 = r / 8 * (1 - ‖⟪u₀, ψ⟫_ℂ‖ ^ 2 +
      ‖(𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2) -
        ⟪Jx.kahlerForm, η⟫_ℝ / 4 := by
  rw [SpinCStructure.inner_div_two_eq_of_add_hodgeStar_eq (𝔰)
      (hodgeStar_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ o b hJV hωV hJx)
      (norm_kahlerForm_sq_eq_two hF hJx) hr hG,
    norm_cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hωV hrank
      hJx]

include hJV hu hu₁ hωV hrank hJx in
/-- *Taubes's projected curvature equation*: if
$`G + \star G = (r / 4) \omega - q_x(\sqrt{r} \psi) - \eta` on the fibre of the canonical
$`\mathrm{Spin}^c` structure, for the Kähler two-vector $`\omega` of {lean}`J`, the orthogonal
projection of $`2 G + \eta` onto $`\mathbb{R} \omega` is
$`(r / 4) (1 - |\alpha|^2 + \|\beta\|^2) \omega`, where $`\psi = \alpha u_0 + \beta`,
$`\alpha = \langle u_0, \psi \rangle` and $`\beta = P_{\beta} \psi`. -/
theorem starProjection_two_smul_add_eq_of_add_hodgeStar_eq {r : ℝ} (hr : 0 ≤ r)
    {G η : ⋀[ℝ]^2 (E x)} {ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x}
    (hG : G + ⋆ₓ G =
      (r / 4) • Jx.kahlerForm - (𝔰).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    (ℝ ∙ Jx.kahlerForm).starProjection ((2 : ℝ) • G + η) =
      (r / 4 * (1 - ‖⟪u₀, ψ⟫_ℂ‖ ^ 2 +
        ‖(𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2)) • Jx.kahlerForm := by
  rw [SpinCStructure.starProjection_two_smul_add_eq_of_add_hodgeStar_eq (𝔰)
      (hodgeStar_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ o b hJV hωV hJx)
      (norm_kahlerForm_sq_eq_two hF hJx) hr hG,
    norm_cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hωV hrank
      hJx]

section Twist

variable {Jc : Bundle.ContinuousComplexStructure F E} (hJc : ∀ x v, Jc x v = J x v)
  {GK : Type*} [NormedAddCommGroup GK] [NormedSpace ℂ GK]
  [Fact (finrank ℝ F = 2 * finrank ℂ GK)] [FiniteDimensional ℂ GK] [FiniteDimensional ℝ F]
  (hrank' : finrank ℂ (eigenspace (ρ (chirality Q o)) 1) = 2)
  {ω : o.HalfSpinModel hQ b ρ hρ 1 [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0) (hu₀ : u ≠ 0)
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- The twisted splitting `W⁺(s_ω ⊗ L_ℂ)_x ≃ (L_ℂ)_x × (K⁻¹_x ⊗ (L_ℂ)_x)`, abbreviated in this
file. -/
local notation "σ'" =>
  canonicalHalfSpinorTwistEquivProd (G := GK) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank' hω hu₀ L x

include hJV hu hu₁ hωV hJx in
/-- *The {lean}`ω`-component of the curvature for the label {lean}`L`*: if
$`G + \star G = (r / 4) \omega - q_x(\sqrt{r} \psi) - \eta` on the fibre of the twisted canonical
$`\mathrm{Spin}^c` structure $`s_{\omega} \otimes L_{\mathbb{C}}`, where
$`L_{\mathbb{C}} = L \times_{U(1)} \mathbb{C}`, for the Kähler two-vector {lean}`ω` of {lean}`J` and
the Hodge star of the orientation induced by $`s_{\omega}`, then
$`\langle \omega, G \rangle / 2 = (r / 8) (1 - \|\alpha\|^2 + \|\beta\|^2) - \langle \omega, \eta \rangle / 4`,
where $`\psi = u_0 \otimes \alpha + \beta`, $`\alpha \in (L_{\mathbb{C}})_x` is the
$`L_{\mathbb{C}}`-component of {lean}`ψ` and $`\beta = P_{\beta} \psi`. -/
theorem inner_kahlerForm_div_two_eq_of_add_hodgeStar_eq_twist {r : ℝ} (hr : 0 ≤ r)
    {G η : ⋀[ℝ]^2 (E x)} {ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x}
    (hG : G + ⋆ₓ G = (r / 4) • Jx.kahlerForm -
      ((𝔰).twist L).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    ⟪Jx.kahlerForm, G⟫_ℝ / 2 = r / 8 * (1 - ‖(σ' ψ).1‖ ^ 2 +
      ‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2) -
        ⟪Jx.kahlerForm, η⟫_ℝ / 4 := by
  rw [SpinCStructure.inner_div_two_eq_of_add_hodgeStar_eq ((𝔰).twist L)
      (hodgeStar_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ o b hJV hωV hJx)
      (norm_kahlerForm_sq_eq_two hF hJx) hr hG,
    norm_cliffordProjection_twist_kahlerForm_apply (G := GK) hJc hrank' hω hu₀ L hJV hu hu₁ hωV hJx]

include hJV hu hu₁ hωV hJx in
/-- *Taubes's projected curvature equation for the label {lean}`L`*: if
$`G + \star G = (r / 4) \omega - q_x(\sqrt{r} \psi) - \eta` on the fibre of the twisted canonical
$`\mathrm{Spin}^c` structure $`s_{\omega} \otimes L_{\mathbb{C}}`, where
$`L_{\mathbb{C}} = L \times_{U(1)} \mathbb{C}`, for the Kähler two-vector {lean}`ω` of {lean}`J` and
the Hodge star of the orientation induced by $`s_{\omega}`, the orthogonal projection of
$`2 G + \eta` onto $`\mathbb{R} \omega` is $`(r / 4) (1 - \|\alpha\|^2 + \|\beta\|^2) \omega`, where
$`\psi = u_0 \otimes \alpha + \beta`, $`\alpha \in (L_{\mathbb{C}})_x` is the
$`L_{\mathbb{C}}`-component of {lean}`ψ` and $`\beta = P_{\beta} \psi`. -/
theorem starProjection_two_smul_add_eq_of_add_hodgeStar_eq_twist {r : ℝ} (hr : 0 ≤ r)
    {G η : ⋀[ℝ]^2 (E x)} {ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x}
    (hG : G + ⋆ₓ G = (r / 4) • Jx.kahlerForm -
      ((𝔰).twist L).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    (ℝ ∙ Jx.kahlerForm).starProjection ((2 : ℝ) • G + η) =
      (r / 4 * (1 - ‖(σ' ψ).1‖ ^ 2 +
        ‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2)) •
          Jx.kahlerForm := by
  rw [SpinCStructure.starProjection_two_smul_add_eq_of_add_hodgeStar_eq ((𝔰).twist L)
      (hodgeStar_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ o b hJV hωV hJx)
      (norm_kahlerForm_sq_eq_two hF hJx) hr hG,
    norm_cliffordProjection_twist_kahlerForm_apply (G := GK) hJc hrank' hω hu₀ L hJV hu hu₁ hωV hJx]

end Twist

end TauCeti.OrthonormalFrameBundle
