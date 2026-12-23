/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordProjection
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.Topology.FiberBundle.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted canonical $`\mathrm{Spin}^c` structure $`s_{\omega} \otimes E`

Let $`s` be a $`\mathrm{Spin}^c` structure of rank four and let $`L` be a principal $`U(1)`-bundle
over the same base, with Hermitian line $`E = L \times_{U(1)} \mathbb{C}`. The positive half-spinors
of the twist $`s \otimes E = \operatorname{twist}(s, L)` are
$`W^+(s \otimes E)_x \simeq W^+(s)_x \otimes E_x`
({name}`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`). This file shows that the Seiberg–Witten
algebra of the twist is that of $`s` on the first factor: the Clifford map
$`C_x : \Lambda^2 (E(x)) \to \operatorname{End}_{\mathbb{C}}(W^+_x)`
({name}`TauCeti.SpinCStructure.cliffordRestriction`) and the Clifford projection $`P_x(\omega)` act
on $`\varphi \otimes \varepsilon` through $`\varphi`, and the quadratic two-form satisfies
$`q_x(\varphi \otimes \varepsilon) = |\varepsilon|^2 q_x(\varphi)`. The key input is that the frame
$`[(p, q), 1]` of the twist has the vector frame of $`p`
({name}`TauCeti.SpinCStructure.vectorFrame_twist_inl`), since the central circle acts trivially on
vectors.

For the canonical $`\mathrm{Spin}^c` structure $`s_{\omega}` of a rank-four bundle with an
orthogonal complex structure $`J` ({name}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`),
with canonical spinor $`u_0` and fibrewise splitting
$`W^+(s_{\omega})_x \simeq \mathbb{C} \times K^{-1}_x`
({name}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorEquivProd`), this gives Taubes's
description of the twisted canonical structure $`s_{\omega} \otimes E` used for the label $`E` of
the Seiberg–Witten equations on a symplectic four-manifold:

* $`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`,
  $`\varphi \otimes \varepsilon \mapsto (\langle u_0(x), \varphi \rangle \varepsilon, \omega(u_0(x), \varphi) \otimes \varepsilon)`
  ({forward}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd`), so a positive
  spinor of the twist is $`u_0 \otimes \alpha + \beta` with $`\alpha \in E_x` and
  $`\beta \in K^{-1}_x \otimes E_x`;
* these splittings form an isomorphism of topological vector bundles
  $`W^+(s_{\omega} \otimes E) \simeq E \oplus K^{-1}E`
  ({forward}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistProdHomeomorph`): the forward
  map is continuous on total spaces, and the inverse is continuous because the fibres are
  finite-dimensional. So a positive spinor field of the twist is continuous exactly when its
  components $`\alpha` and $`\beta` are continuous sections of $`E` and $`K^{-1} \otimes E`
  ({forward}`TauCeti.OrthonormalFrameBundle.continuous_totalSpaceMk_iff_canonicalHalfSpinorTwistEquivProd`),
  and continuous sections $`\alpha` and $`\beta` give a continuous spinor field
  ({forward}`TauCeti.OrthonormalFrameBundle.continuous_canonicalHalfSpinorTwistEquivProd_symm`). The
  summand $`u_0 \otimes \alpha` alone is continuous for every continuous section $`\alpha` of $`E`,
  by {name}`TauCeti.SpinCStructure.continuous_halfSpinorBundleTwistEquiv_symm_tmul` and the
  continuity of $`u_0` ({name}`TauCeti.OrthonormalFrameBundle.continuous_canonicalSpinor`);
* $`P_{\alpha} = (1 + C(\omega) / 2) / 2` of the twist is the projection onto the summand $`E`, so
  the $`-2i`-eigenbundle of $`c_2(\omega)` on $`W^+(s_{\omega} \otimes E)` is $`u_0 \otimes E`
  ({forward (full := TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_cliffordProjection_kahlerForm)}`OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_cliffordProjection_kahlerForm`);
* $`q(u_0 \otimes \varepsilon) = |\varepsilon|^2 \omega / 4` for a unit model spinor, Taubes's
  $`q(\alpha u_0) = |\alpha|^2 i\omega / 4`
  ({forward (full := TauCeti.OrthonormalFrameBundle.quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul)}`quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul`);
* for a unit model spinor, write $`\psi = u_0 \otimes \alpha + \beta` with $`\alpha \in E_x` the
  $`E`-component of $`\psi` and $`\beta = P_{\beta} \psi`, so that
  $`P_{\alpha} \psi = u_0 \otimes \alpha`
  ({forward}`TauCeti.OrthonormalFrameBundle.cliffordProjection_twist_kahlerForm_apply`). The
  comparison $`W^+(s \otimes E)_x \simeq W^+(s)_x \otimes E_x` is isometric on pure tensors
  ({name}`TauCeti.SpinCStructure.norm_halfSpinorBundleTwistEquiv_symm_tmul`), so
  $`\|P_{\alpha} \psi\| = \|\alpha\|`
  ({forward}`TauCeti.OrthonormalFrameBundle.norm_cliffordProjection_twist_kahlerForm_apply`). The
  splitting is orthogonal, since $`P_{\beta}` is self-adjoint and kills $`u_0 \otimes E`
  ({forward (full := TauCeti.OrthonormalFrameBundle.cliffordProjection_twist_neg_kahlerForm_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul)}`cliffordProjection_twist_neg_kahlerForm_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul`),
  so $`\|\psi\|^2 = \|\alpha\|^2 + \|\beta\|^2`
  ({forward (full := TauCeti.OrthonormalFrameBundle.norm_sq_eq_norm_fst_canonicalHalfSpinorTwistEquivProd_sq_add_norm_sq)}`norm_sq_eq_norm_fst_canonicalHalfSpinorTwistEquivProd_sq_add_norm_sq`),
  and the $`\omega`-component of the quadratic two-form is
  $`\langle q(\psi), \omega \rangle = (\|\alpha\|^2 - \|\beta\|^2) / 2`
  ({forward}`TauCeti.OrthonormalFrameBundle.inner_quadraticTwoForm_twist_kahlerForm`). So the
  projection of $`q(\sqrt{r} \psi) - (r / 4) \omega` onto $`\mathbb{R} \omega` is
  $`(r / 4) (\|\alpha\|^2 - \|\beta\|^2 - 1) \omega`
  ({forward (full := TauCeti.OrthonormalFrameBundle.starProjection_quadraticTwoForm_twist_sqrt_smul_sub_smul)}`starProjection_quadraticTwoForm_twist_sqrt_smul_sub_smul`),
  the term of Taubes's projected curvature equation
  $`\pi_{\omega} (F_A - F_{A_0} - \eta) = (r / 4) (|\alpha|^2 - |\beta|^2 - 1)` for the label $`E`.

The twist keeps the line $`E` itself, not only its first Chern class: no square root of a
determinant line is taken, and two-torsion labels are kept. The determinant line
$`L(s_{\omega} \otimes E)_x \simeq K^{-1}_x \otimes (E_x \otimes E_x)` of the twist
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Twist")}`TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineTwistEquiv`)
uses no Clifford algebra and is in
{module -checked}`TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Twist`. The class
identities $`l = -\kappa + 2e` and $`d = e^2 - \kappa e` are not treated here.

## Main definitions

* {forward}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd`: the splitting
  $`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`.
* {forward}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistProdHomeomorph`: the bundle
  isomorphism $`W^+(s_{\omega} \otimes E) \simeq E \oplus K^{-1}E`.

## Main results

* {forward}`TauCeti.SpinCStructure.cliffordRestriction_twist_halfSpinorBundleTwistEquiv_symm_tmul`,
  {forward}`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv_cliffordRestriction`: the Clifford map
  of the twist is $`C_x(\alpha) \otimes id`.
* {forward}`TauCeti.SpinCStructure.cliffordProjection_twist_halfSpinorBundleTwistEquiv_symm_tmul`,
  {forward}`TauCeti.SpinCStructure.quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_tmul`: the
  Clifford projection and $`q_x(\varphi \otimes \varepsilon) = |\varepsilon|^2 q_x(\varphi)`.
* {forward (full := TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul)}`OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul`,
  {forward}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_mk`: the twisted
  splitting on pure tensors and in frames.
* {forward}`TauCeti.OrthonormalFrameBundle.continuous_fst_canonicalHalfSpinorTwistEquivProd`,
  {forward}`TauCeti.OrthonormalFrameBundle.continuous_snd_canonicalHalfSpinorTwistEquivProd`,
  {forward}`TauCeti.OrthonormalFrameBundle.continuous_totalSpaceMk_canonicalHalfSpinorTwistEquivProd`:
  continuity on total spaces.
* {forward}`TauCeti.OrthonormalFrameBundle.continuous_totalSpaceMk_iff_canonicalHalfSpinorTwistEquivProd`,
  {forward}`TauCeti.OrthonormalFrameBundle.continuous_canonicalHalfSpinorTwistEquivProd_symm`:
  continuous positive spinor fields of the twist and their components.
* {forward}`TauCeti.OrthonormalFrameBundle.cliffordProjection_twist_kahlerForm_apply_eq_self_iff`: a
  positive spinor of the twist lies on its canonical line exactly when its
  $`K^{-1} \otimes E`-component vanishes.
* {forward}`TauCeti.OrthonormalFrameBundle.norm_cliffordProjection_twist_kahlerForm_apply`:
  $`\|P_{\alpha} \psi\| = \|\alpha\|` for the twist.
* {forward (full := TauCeti.OrthonormalFrameBundle.norm_sq_eq_norm_fst_canonicalHalfSpinorTwistEquivProd_sq_add_norm_sq)}`norm_sq_eq_norm_fst_canonicalHalfSpinorTwistEquivProd_sq_add_norm_sq`,
  {forward}`TauCeti.OrthonormalFrameBundle.inner_quadraticTwoForm_twist_kahlerForm`,
  {forward (full := TauCeti.OrthonormalFrameBundle.starProjection_quadraticTwoForm_twist_sqrt_smul_sub_smul)}`starProjection_quadraticTwoForm_twist_sqrt_smul_sub_smul`:
  the norm, the $`\omega`-component of $`q` and the projected curvature term in the twisted
  splitting.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
* C. Okonek and A. Teleman, _Seiberg–Witten invariants and the Van de Ven conjecture_, 1995, §5
  ($`W^+ = E \oplus K^{-1}E` for the twisted canonical structure).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle MulOpposite Module Module.End CliffordAlgebra TauCeti TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open scoped TensorProduct TauCeti.ModuleTopology

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
/-- Multiplication by the central circle of `Spinᶜ(4)`. -/
local notation "μ" => spinCGroup.mulCircle (realCliffordForm 4 0) hpos
local notation "hμ" => spinCGroup.continuous_mulCircle (realCliffordForm 4 0) hpos

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E]
  [VectorBundle ℝ F E]
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The comparison `W⁺(s.twist L)_x ≃ W⁺(s)_x ⊗ E_x`, abbreviated in this file. -/
local notation "τ" s:max x:max =>
  SpinCStructure.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 s x

/-- *The Clifford map of a twist on pure tensors*: under
$`W^+(\operatorname{twist}(s, L))_x \simeq W^+(s)_x \otimes E_x`, the Clifford map of the twist acts
on the first factor,
$`C_x(\alpha) (\varphi \otimes \varepsilon) = C_x(\alpha) \varphi \otimes \varepsilon`. -/
@[simp]
theorem cliffordRestriction_twist_halfSpinorBundleTwistEquiv_symm_tmul (s : SpinCStructure F E 4)
    {x : X} (α : ⋀[ℝ]^2 (E x)) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x)
    (ε : AssociatedBundle Circle L ℂ x) :
    (s.twist L).cliffordRestriction o hQ b ρ hρ x α ((τ s x).symm (φ ⊗ₜ[ℂ] ε)) =
      (τ s x).symm (s.cliffordRestriction o hQ b ρ hρ x α φ ⊗ₜ[ℂ] ε) := by
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk φ
  obtain ⟨q, a, rfl⟩ := AssociatedBundle.exists_mk ε
  have h := cliffordRestriction_mk (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (s.twist L)
    (Extend.inl μ hμ (FiberProd.mk p q)) α (a • φ)
  rw [vectorFrame_twist_inl, map_smul, map_smul, map_smul] at h
  exact (congrArg _ (halfSpinorBundleTwistEquiv_symm_tmul L o hQ b ρ hρ 1 s p q φ a)).trans
    (h.trans ((halfSpinorBundleTwistEquiv_symm_tmul L o hQ b ρ hρ 1 s p q _ a).symm.trans
      (congrArg (fun z ↦ (τ s x).symm (z ⊗ₜ[ℂ] _)) (cliffordRestriction_mk s p α φ).symm)))

/-- *The Clifford map of a twist* is that of {lean}`s` tensored with the identity of $`E_x`, under
$`W^+(s \otimes E)_x \simeq W^+(s)_x \otimes E_x`, for the twist {lean}`s.twist L`. -/
theorem halfSpinorBundleTwistEquiv_cliffordRestriction (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) (ψ : (s.twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (τ s x) ((s.twist L).cliffordRestriction o hQ b ρ hρ x α ψ) =
      TensorProduct.map (s.cliffordRestriction o hQ b ρ hρ x α).toLinearMap LinearMap.id
        ((τ s x) ψ) := by
  obtain ⟨t, rfl⟩ := (τ s x).symm.surjective ψ
  rw [ContinuousLinearEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | tmul φ ε => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- *The Clifford projection of a twist on pure tensors*: under
$`W^+(s \otimes E)_x \simeq W^+(s)_x \otimes E_x`, for the twist {lean}`s.twist L`,
$`P_x(\omega) (\varphi \otimes \varepsilon) = P_x(\omega) \varphi \otimes \varepsilon`. -/
@[simp]
theorem cliffordProjection_twist_halfSpinorBundleTwistEquiv_symm_tmul (s : SpinCStructure F E 4)
    {x : X} (ω : ⋀[ℝ]^2 (E x)) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x)
    (ε : AssociatedBundle Circle L ℂ x) :
    (s.twist L).cliffordProjection o hQ b ρ hρ x ω ((τ s x).symm (φ ⊗ₜ[ℂ] ε)) =
      (τ s x).symm (s.cliffordProjection o hQ b ρ hρ x ω φ ⊗ₜ[ℂ] ε) := by
  simp only [cliffordProjection_eq_smul, smul_apply, add_apply, one_apply_eq_self,
    cliffordRestriction_twist_halfSpinorBundleTwistEquiv_symm_tmul, ← TensorProduct.smul_tmul',
    TensorProduct.add_tmul, map_add, map_smul]

/-- *The quadratic two-form of a twist on pure tensors*: under
$`W^+(s \otimes E)_x \simeq W^+(s)_x \otimes E_x`, for the twist {lean}`s.twist L`,
$`q_x(\varphi \otimes \varepsilon) = |\varepsilon|^2 q_x(\varphi)`. -/
@[simp]
theorem quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_tmul (s : SpinCStructure F E 4)
    {x : X} (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) (ε : AssociatedBundle Circle L ℂ x) :
    (s.twist L).quadraticTwoForm o hQ b ρ hρ x ((τ s x).symm (φ ⊗ₜ[ℂ] ε)) =
      ‖ε‖ ^ 2 • s.quadraticTwoForm o hQ b ρ hρ x φ := by
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk φ
  obtain ⟨q, a, rfl⟩ := AssociatedBundle.exists_mk ε
  have h := quadraticTwoForm_mk (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (x := x)
    (s.twist L) (Extend.inl μ hμ (FiberProd.mk p q)) (a • φ)
  rw [vectorFrame_twist_inl, LinearIsometryEquiv.map_smul, SeibergWitten.quadraticTwoForm_smul,
    Submodule.coe_smul, map_smul] at h
  exact (congrArg _ (halfSpinorBundleTwistEquiv_symm_tmul L o hQ b ρ hρ 1 s p q φ a)).trans
    (h.trans (by rw [AssociatedBundle.norm_mk, quadraticTwoForm_mk]))

end TauCeti.SpinCStructure

/-! ### The twisted canonical splitting -/

namespace TauCeti.OrthonormalFrameBundle

open Orientation.HalfSpinModel SeibergWitten
open scoped InnerProductSpace

local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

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
  {Jc : Bundle.ContinuousComplexStructure F E} (hJc : ∀ x v, Jc x v = J x v)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [Fact (finrank ℝ F = 2 * finrank ℂ G)]
  [FiniteDimensional ℂ G] [FiniteDimensional ℝ F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  (hrank : finrank ℂ (eigenspace (ρ (chirality Q o)) 1) = 2)
  {ω : o.HalfSpinModel hQ b ρ hρ 1 [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0)
  {u : o.HalfSpinModel hQ b ρ hρ 1} (hu₀ : u ≠ 0)
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalTwistModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The canonical `Spinᶜ` structure, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The comparison `W⁺(s_ω.twist L)_x ≃ W⁺(s_ω)_x ⊗ E_x`, abbreviated in this file. -/
local notation "τ" x:max =>
  SpinCStructure.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 (𝔰) x

/-- The splitting `W⁺(s_ω)_x ≃ ℂ × K⁻¹_x`, abbreviated in this file. -/
local notation "σ" x:max =>
  canonicalHalfSpinorEquivProd (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank hω hu₀ x

/-- The splitting $`W^+(s_{\omega})_x \simeq \mathbb{C} \times K^{-1}_x` tensored with $`E_x`,
followed by distributivity:
$`\varphi \otimes \varepsilon \mapsto (\varphi_1 \varepsilon, \varphi_2 \otimes \varepsilon)` for
$`\sigma \varphi = (\varphi_1, \varphi_2)`. -/
private def canonicalHalfSpinorTensorEquivProd (x : X) :
    (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x ⊗[ℂ] AssociatedBundle Circle L ℂ x ≃ₗ[ℂ]
      AssociatedBundle Circle L ℂ x ×
        (DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x) :=
  TensorProduct.congr (σ x).toLinearEquiv (LinearEquiv.refl ℂ _) ≪≫ₗ
    TensorProduct.prodLeft ℂ ℂ ℂ _ _ ≪≫ₗ
    (TensorProduct.lid ℂ _).prodCongr (LinearEquiv.refl ℂ _)

private theorem canonicalHalfSpinorTensorEquivProd_tmul (x : X)
    (φ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) (ε : AssociatedBundle Circle L ℂ x) :
    canonicalHalfSpinorTensorEquivProd hJc hrank hω hu₀ L x (φ ⊗ₜ[ℂ] ε) =
      (((σ x) φ).1 • ε, ((σ x) φ).2 ⊗ₜ[ℂ] ε) := by
  simp [canonicalHalfSpinorTensorEquivProd]

variable (hJ hJ₂ hJ₀ hF e h₀ h₂) in
/-- *The splitting $`W^+_x \simeq E_x \times (K^{-1}_x \otimes E_x)` of the positive half-spinors of
the twisted canonical $`\mathrm{Spin}^c` structure* $`s_{\omega} \otimes E`, for a principal
$`U(1)`-bundle {lean}`L` with Hermitian line $`E = L \times_{U(1)} \mathbb{C}`: the comparison
$`W^+(s_{\omega} \otimes E)_x \simeq W^+(s_{\omega})_x \otimes E_x`
({name}`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`), followed by the canonical splitting
$`W^+(s_{\omega})_x \simeq \mathbb{C} \times K^{-1}_x`
({name}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorEquivProd`) tensored with $`E_x`. It sends
$`\varphi \otimes \varepsilon` to
$`(\langle u_0(x), \varphi \rangle \varepsilon, \omega(u_0(x), \varphi) \otimes \varepsilon)`
({forward}`OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul`),
and its components are continuous on total spaces when {lean}`u` lies on the canonical line
({forward}`TauCeti.OrthonormalFrameBundle.continuous_fst_canonicalHalfSpinorTwistEquivProd`,
{forward}`TauCeti.OrthonormalFrameBundle.continuous_snd_canonicalHalfSpinorTwistEquivProd`). So a
positive spinor of the twist is $`u_0 \otimes \alpha + \beta` with $`\alpha` a vector of $`E_x` and
$`\beta` in $`K^{-1}_x \otimes E_x`. The bundle isomorphism
$`W^+(s_{\omega} \otimes E) \simeq E \oplus K^{-1}E` these splittings assemble into, with continuous
inverse, is {forward}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistProdHomeomorph`.
-/
def canonicalHalfSpinorTwistEquivProd (x : X) :
    ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x ≃L[ℂ]
      AssociatedBundle Circle L ℂ x ×
        (DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x) :=
  (τ x).trans (LinearEquiv.toContinuousLinearEquivOfIsModuleTopology
    (canonicalHalfSpinorTensorEquivProd hJc hrank hω hu₀ L x))

/-- The twisted splitting, abbreviated in this file. -/
local notation "σ'" x:max =>
  canonicalHalfSpinorTwistEquivProd (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank hω hu₀ L x

/-- The canonical spinor at `x`, abbreviated in this file. -/
local notation "u₀" x:max => canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x

/-- *The twisted splitting on pure tensors*:
$`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)` sends
$`\varphi \otimes \varepsilon` to $`(\varphi_1 \varepsilon, \varphi_2 \otimes \varepsilon)`, where
$`(\varphi_1, \varphi_2)` is the image of {lean}`φ` under the canonical splitting
$`W^+(s_{\omega})_x \simeq \mathbb{C} \times K^{-1}_x`, so
$`\varphi_1 = \langle u_0(x), \varphi \rangle`
({name}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorEquivProd_apply`). -/
@[simp]
theorem canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul (x : X)
    (φ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) (ε : AssociatedBundle Circle L ℂ x) :
    (σ' x) ((τ x).symm (φ ⊗ₜ[ℂ] ε)) = (((σ x) φ).1 • ε, ((σ x) φ).2 ⊗ₜ[ℂ] ε) := by
  simp [canonicalHalfSpinorTwistEquivProd, canonicalHalfSpinorTensorEquivProd_tmul]

/-- *The twisted canonical spinors span the summand {lean}`E`*: the twisted splitting sends
$`u_0(x) \otimes \varepsilon` to $`(\|u\|^2 \varepsilon, 0)`. -/
theorem canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul
    (x : X) (ε : AssociatedBundle Circle L ℂ x) :
    (σ' x) ((τ x).symm ((u₀ x) ⊗ₜ[ℂ] ε)) = ((‖u‖ : ℂ) ^ 2 • ε, 0) := by
  rw [canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul,
    canonicalHalfSpinorEquivProd_canonicalSpinor, TensorProduct.zero_tmul]

/-- *The inverse of the twisted splitting on the summand {lean}`E`*: $`(\varepsilon, 0)` comes from
$`u_0(x) \otimes (\varepsilon / \|u\|^2)`. -/
@[simp]
theorem canonicalHalfSpinorTwistEquivProd_symm_mk_zero (x : X)
    (ε : AssociatedBundle Circle L ℂ x) :
    (σ' x).symm (ε, 0) = (τ x).symm ((u₀ x) ⊗ₜ[ℂ] (((‖u‖ : ℂ) ^ 2)⁻¹ • ε)) := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul,
    smul_inv_smul₀ (by simpa using hu₀)]

/-- *The inverse of the twisted splitting on the summand $`K^{-1} \otimes E`*:
$`(0, k \otimes \varepsilon)` comes from $`\varphi \otimes \varepsilon`, where $`\varphi` is the
vector of the complement of $`u_0(x)` with component {lean}`k` in $`K^{-1}_x`. -/
@[simp]
theorem canonicalHalfSpinorTwistEquivProd_symm_zero_tmul (x : X)
    (k : DetBundle ℂ G Jc.Fiber x) (ε : AssociatedBundle Circle L ℂ x) :
    (σ' x).symm (0, k ⊗ₜ[ℂ] ε) = (τ x).symm ((σ x).symm (0, k) ⊗ₜ[ℂ] ε) := by
  rw [ContinuousLinearEquiv.symm_apply_eq,
    canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul,
    ContinuousLinearEquiv.apply_symm_apply, zero_smul]

/-- Multiplication by the central circle of `Spinᶜ(4)`. -/
local notation "μ" => spinCGroup.mulCircle (realCliffordForm 4 0) hpos
local notation "hμ" => spinCGroup.continuous_mulCircle (realCliffordForm 4 0) hpos

/-- *The twisted splitting in a frame*:
$`[[(p, q), h], \varphi] \mapsto (\varphi_1 [q, 1], \varphi_2 \otimes [q, 1])`, where
$`(\varphi_1, \varphi_2)` is the image of $`[p, h \varphi]` under the canonical splitting. -/
theorem canonicalHalfSpinorTwistEquivProd_mk {x : X} (p : (𝔰).P x) (q : L x) (h : SpinC)
    (φ : o.HalfSpinModel hQ b ρ hρ 1) :
    (σ' x) (AssociatedBundle.mk (P := Extend (FiberProd (𝔰).P L) μ hμ) SpinC
        (Extend.mk μ hμ (FiberProd.mk p q) h) φ) =
      (((σ x) (AssociatedBundle.mk SpinC p (h • φ))).1 • AssociatedBundle.mk Circle q (1 : ℂ),
        ((σ x) (AssociatedBundle.mk SpinC p (h • φ))).2 ⊗ₜ[ℂ]
          AssociatedBundle.mk Circle q (1 : ℂ)) :=
  (congrArg (σ' x) ((τ x).symm_apply_eq.2
    (SpinCStructure.halfSpinorBundleTwistEquiv_mk L o hQ b ρ hρ 1 (𝔰) p q h φ).symm)).symm.trans
    (canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul hJc hrank hω hu₀ L x _
      _)

section Continuity

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

include hJV hu in
/-- *The {lean}`E`-component of the twisted splitting is continuous* from the total space of
$`W^+(s_{\omega} \otimes E)` to that of {lean}`E`, when the model spinor lies on the canonical line.
-/
theorem continuous_fst_canonicalHalfSpinorTwistEquivProd :
    Continuous fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ 1)
        (((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1) ↦
      TotalSpace.mk' ℂ (E := AssociatedBundle Circle L ℂ) z.proj ((σ' z.proj) z.snd).1 := by
  refine (SpinCStructure.continuous_twist_associatedBundle_iff L (𝔰)).2 ?_
  -- On `((P ×_X L) × Spinᶜ(4)) × S⁺`, the component is `(((p, q), h), φ) ↦ [q, φ₁]`.
  have hc := (FiberProd.continuous_totalSpaceMk_snd.comp
    (continuous_fst.comp continuous_fst)).totalSpaceMk_associatedBundleMk
      ((continuous_fst_canonicalHalfSpinorEquivProd (G := G) hJc hrank hω hu₀ hJV hu).comp
        (SpinCStructure.continuous_twist_associatedBundleMk_fst_smul
          (M := o.HalfSpinModel hQ b ρ hρ 1) L (𝔰)))
  exact hc.congr fun y ↦ congrArg (TotalSpace.mk _)
    ((AssociatedBundle.mk_eq_smul_mk_one _ _).trans (congrArg Prod.fst
      (canonicalHalfSpinorTwistEquivProd_mk (G := G) hJc hrank hω hu₀ L ..)).symm)

include hJV hu in
/-- *The $`K^{-1} \otimes E`-component of the twisted splitting is continuous* from the total space
of $`W^+(s_{\omega} \otimes E)` to that of $`K^{-1} \otimes E`, when the model spinor lies on the
canonical line. -/
theorem continuous_snd_canonicalHalfSpinorTwistEquivProd :
    Continuous fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ 1)
        (((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1) ↦
      TotalSpace.mk' (ProjectiveTensor ℂ ℂ ℂ)
        (E := fun x ↦ DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x) z.proj
        ((σ' z.proj) z.snd).2 := by
  refine (SpinCStructure.continuous_twist_associatedBundle_iff L (𝔰)).2 ?_
  -- On `((P ×_X L) × Spinᶜ(4)) × S⁺`, the component is `(((p, q), h), φ) ↦ φ₂ ⊗ [q, 1]`.
  have hc := ((continuous_snd_canonicalHalfSpinorEquivProd (G := G) hJc hrank hω hu₀ hJV hu).comp
    (SpinCStructure.continuous_twist_associatedBundleMk_fst_smul
      (M := o.HalfSpinModel hQ b ρ hρ 1) L (𝔰))).tmul_section (𝕜 := ℂ)
    (SpinCStructure.continuous_twist_associatedBundleMk_snd_one
      (M := o.HalfSpinModel hQ b ρ hρ 1) L (𝔰))
  exact hc.congr fun y ↦ congrArg (TotalSpace.mk _)
    (congrArg Prod.snd (canonicalHalfSpinorTwistEquivProd_mk (G := G) hJc hrank hω hu₀ L ..)).symm

/-- The sum `E ⊕ K⁻¹E` of the line `E` and the line `K⁻¹ ⊗ E`, abbreviated in this file. -/
local notation "𝔼" => AssociatedBundle Circle L ℂ ×ᵇ
  fun x ↦ DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x

include hJV hu in
/-- *The twisted splitting $`W^+_x \simeq E_x \times (K^{-1}_x \otimes E_x)` is continuous on total
spaces*: the map sending $`\psi \in W^+(s_{\omega} \otimes E)_x` to its image under the twisted
splitting is continuous from the total space of $`W^+(s_{\omega} \otimes E)` to that of
$`E \oplus K^{-1}E`, when the model spinor lies on the canonical line. -/
theorem continuous_totalSpaceMk_canonicalHalfSpinorTwistEquivProd :
    Continuous fun z : TotalSpace (o.HalfSpinModel hQ b ρ hρ 1)
        (((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1) ↦
      (⟨z.proj, (σ' z.proj) z.snd⟩ : TotalSpace (ℂ × ProjectiveTensor ℂ ℂ ℂ) 𝔼) :=
  FiberBundle.Prod.continuous_iff.2
    ⟨continuous_fst_canonicalHalfSpinorTwistEquivProd (G := G) hJc hrank hω hu₀ L hJV hu,
      continuous_snd_canonicalHalfSpinorTwistEquivProd (G := G) hJc hrank hω hu₀ L hJV hu⟩

variable (hJ hJ₂ hJ₀ hF e h₀ h₂) in
include hJV hu in
/-- *The splitting $`W^+ \simeq E \oplus K^{-1}E` of the positive half-spinors of the twisted
canonical $`\mathrm{Spin}^c` structure* $`s_{\omega} \otimes E`, as an isomorphism of topological
vector bundles: the homeomorphism of total spaces that sends $`\psi \in W^+(s_{\omega} \otimes E)_x`
to its image under the twisted splitting
$`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`
({name}`TauCeti.OrthonormalFrameBundle.canonicalHalfSpinorTwistEquivProd`), in the fibre of the sum
of the line {lean}`E` and the line $`K^{-1} \otimes E`. Here the model spinor lies on the canonical
line, so that the canonical spinor $`u_0` is continuous; the inverse is continuous because the
fibres are finite-dimensional. -/
def canonicalHalfSpinorTwistProdHomeomorph :
    TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1) ≃ₜ
      TotalSpace (ℂ × ProjectiveTensor ℂ ℂ ℂ) 𝔼 :=
  -- Typeclass search does not find the circle action on `ℂ` under the binder of the fibrewise
  -- goals `∀ x, Module ℂ (𝔼 x)` of `bundleHomeomorph`, so it is supplied here and below.
  letI : DistribMulAction Circle ℂ := inferInstance
  bundleHomeomorph (E₂ := 𝔼)
    (canonicalHalfSpinorTwistEquivProd (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank hω hu₀ L)
    (continuous_totalSpaceMk_canonicalHalfSpinorTwistEquivProd (G := G) hJc hrank hω hu₀ L hJV hu)

/-- The bundle isomorphism $`W^+ \simeq E \oplus K^{-1}E` is the twisted splitting
$`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`. -/
@[simp]
theorem canonicalHalfSpinorTwistProdHomeomorph_apply
    (z : TotalSpace (o.HalfSpinModel hQ b ρ hρ 1)
      (((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1)) :
    canonicalHalfSpinorTwistProdHomeomorph (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank hω hu₀ L hJV
        hu z = ⟨z.proj, (σ' z.proj) z.snd⟩ :=
  letI : DistribMulAction Circle ℂ := inferInstance
  bundleHomeomorph_apply _ _ z

/-- The inverse of the bundle isomorphism $`W^+ \simeq E \oplus K^{-1}E` is the inverse of the
twisted splitting $`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`. -/
@[simp]
theorem canonicalHalfSpinorTwistProdHomeomorph_symm_apply
    (z : TotalSpace (ℂ × ProjectiveTensor ℂ ℂ ℂ) 𝔼) :
    (canonicalHalfSpinorTwistProdHomeomorph (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank hω hu₀ L hJV
        hu).symm z = ⟨z.proj, (σ' z.proj).symm z.snd⟩ :=
  letI : DistribMulAction Circle ℂ := inferInstance
  bundleHomeomorph_symm_apply _ _ z

include hJV hu in
/-- *A positive spinor field of the twist is continuous exactly when its components are*: a section
{lean}`ψ` of $`W^+(s_{\omega} \otimes E)` is continuous if and only if its components in the twisted
splitting are continuous sections of {lean}`E` and of $`K^{-1} \otimes E`, when the model spinor
lies on the canonical line. -/
theorem continuous_totalSpaceMk_iff_canonicalHalfSpinorTwistEquivProd
    {ψ : ∀ x, ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x} :
    Continuous (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x (ψ x)) ↔
      Continuous (fun x ↦ TotalSpace.mk' ℂ (E := AssociatedBundle Circle L ℂ) x
          ((σ' x) (ψ x)).1) ∧
        Continuous (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℂ ℂ ℂ)
          (E := fun x ↦ DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x) x
          ((σ' x) (ψ x)).2) :=
  letI : DistribMulAction Circle ℂ := inferInstance
  (continuous_totalSpaceMk_iff_bundleHomeomorph _
    (continuous_totalSpaceMk_canonicalHalfSpinorTwistEquivProd (G := G) hJc hrank hω hu₀ L hJV
      hu)).trans FiberBundle.Prod.continuous_iff

include hJV hu in
/-- *Continuous components give a continuous positive spinor field of the twist*: a continuous
section {lean}`α` of {lean}`E` and a continuous section {lean}`β` of $`K^{-1} \otimes E` give the
continuous section of $`W^+(s_{\omega} \otimes E)` with components $`(\alpha x, \beta x)` in the
twisted splitting $`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`, when the
model spinor lies on the canonical line. -/
theorem continuous_canonicalHalfSpinorTwistEquivProd_symm
    {α : ∀ x, AssociatedBundle Circle L ℂ x}
    {β : ∀ x, DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x}
    (hα : Continuous fun x ↦ TotalSpace.mk' ℂ (E := AssociatedBundle Circle L ℂ) x (α x))
    (hβ : Continuous fun x ↦ TotalSpace.mk' (ProjectiveTensor ℂ ℂ ℂ)
      (E := fun x ↦ DetBundle ℂ G Jc.Fiber x ⊗[ℂ] AssociatedBundle Circle L ℂ x) x (β x)) :
    Continuous fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) x ((σ' x).symm (α x, β x)) :=
  letI : DistribMulAction Circle ℂ := inferInstance
  continuous_totalSpaceMk_bundle_symm _
    (continuous_totalSpaceMk_canonicalHalfSpinorTwistEquivProd (G := G) hJc hrank hω hu₀ L hJV hu)
    (FiberBundle.Prod.continuous_iff.2 ⟨hα, hβ⟩)

end Continuity

/-! ### Taubes's projections on the twisted canonical structure -/

section Projection

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)
  (hωV : o.hodgeStar (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V) JV.kahlerForm =
    JV.kahlerForm)
  {x : X} [FiniteDimensional ℝ (E x)] {Jx : AlmostComplexStructure (E x)}
  (hJx : ∀ v, Jx v = J x v)

include hJV hu hu₁ hωV hJx in
/-- *$`P_{\alpha}` of the twist is the projection onto the summand {lean}`E`* of the twisted
splitting $`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`: it keeps the
{lean}`E`-component and kills the $`K^{-1} \otimes E`-component. So the $`-2i`-eigenbundle of
$`c_2(\omega)` on $`W^+(s_{\omega} \otimes E)` is $`u_0 \otimes E \simeq E`. -/
theorem canonicalHalfSpinorTwistEquivProd_cliffordProjection_kahlerForm
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (σ' x) (((𝔰).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ) =
      (((σ' x) ψ).1, 0) := by
  have hrank' : finrank ℂ (positiveHalfSpinors o ρ) = 2 := by
    rwa [positiveHalfSpinors_eq_eigenspace]
  obtain ⟨t, rfl⟩ := (τ x).symm.surjective ψ
  induction t using TensorProduct.inductionOn with
  | tmul φ ε =>
    rw [SpinCStructure.cliffordProjection_twist_halfSpinorBundleTwistEquiv_symm_tmul,
      canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul,
      canonicalHalfSpinorTwistEquivProd_halfSpinorBundleTwistEquiv_symm_tmul,
      cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hωV hrank'
        hJx, ContinuousLinearEquiv.map_smul, canonicalHalfSpinorEquivProd_canonicalSpinor, hu₁]
    refine Prod.ext ?_ ?_
    · simp [canonicalHalfSpinorEquivProd_apply]
    · rw [Prod.smul_snd]
      exact (congrArg (· ⊗ₜ[ℂ] ε) (smul_zero _)).trans (TensorProduct.zero_tmul _ _)
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, Prod.fst_add, Prod.mk_add_mk, add_zero]

include hJV hu hu₁ hωV hJx in
/-- *The canonical line of the twist*: a positive spinor of $`s_{\omega} \otimes E` is fixed by
$`P_{\alpha}`, that is, lies in the $`-2i`-eigenbundle of $`c_2(\omega)`, exactly when its
$`K^{-1} \otimes E`-component vanishes. -/
theorem cliffordProjection_twist_kahlerForm_apply_eq_self_iff
    {ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x} :
    ((𝔰).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ = ψ ↔ ((σ' x) ψ).2 = 0 := by
  rw [← (σ' x).injective.eq_iff,
    canonicalHalfSpinorTwistEquivProd_cliffordProjection_kahlerForm hJc hrank hω hu₀ L hJV hu hu₁
      hωV hJx, Prod.ext_iff]
  simp [eq_comm]

include hJV hu hu₁ hωV hJx in
/-- *$`P_{\alpha}` of the twist in the twisted splitting*:
$`P_{\alpha} \psi = u_0(x) \otimes \alpha`, where $`\alpha \in E_x` is the {lean}`E`-component of
{lean}`ψ` under $`W^+(s_{\omega} \otimes E)_x \simeq E_x \times (K^{-1}_x \otimes E_x)`. So
$`\psi = u_0 \otimes \alpha + \beta` with $`\beta = P_{\beta} \psi`. -/
theorem cliffordProjection_twist_kahlerForm_apply
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ((𝔰).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ =
      (τ x).symm ((u₀ x) ⊗ₜ[ℂ] ((σ' x) ψ).1) := by
  rw [← (σ' x).symm_apply_apply (((𝔰).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ),
    canonicalHalfSpinorTwistEquivProd_cliffordProjection_kahlerForm hJc hrank hω hu₀ L hJV hu hu₁
      hωV hJx,
    canonicalHalfSpinorTwistEquivProd_symm_mk_zero, hu₁]
  simp

include hJV hu hu₁ hωV hJx in
/-- *The norm of $`P_{\alpha}` of the twist*: $`\|P_{\alpha} \psi\| = \|\alpha\|`, where
$`\alpha \in E_x` is the {lean}`E`-component of {lean}`ψ`, since
$`P_{\alpha} \psi = u_0 \otimes \alpha` for a unit model spinor. -/
theorem norm_cliffordProjection_twist_kahlerForm_apply
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ‖ = ‖((σ' x) ψ).1‖ := by
  rw [cliffordProjection_twist_kahlerForm_apply (G := G) hJc hrank hω hu₀ L hJV hu hu₁ hωV hJx,
    SpinCStructure.norm_halfSpinorBundleTwistEquiv_symm_tmul, norm_canonicalSpinor, hu₁, one_mul]

omit [FiniteDimensional ℝ F] in
include hJV hu hJx in
/-- *$`P_{\beta}` of the twist kills the summand $`u_0 \otimes E`*:
$`P_{\beta} (u_0(x) \otimes \varepsilon) = 0`. -/
theorem cliffordProjection_twist_neg_kahlerForm_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul
    (ε : AssociatedBundle Circle L ℂ x) :
    ((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm)
      ((τ x).symm ((u₀ x) ⊗ₜ[ℂ] ε)) = 0 := by
  rw [SpinCStructure.cliffordProjection_twist_halfSpinorBundleTwistEquiv_symm_tmul,
    (SpinCStructure.cliffordProjection_apply_eq_zero_iff (𝔰)).2, TensorProduct.zero_tmul,
    map_zero]
  -- `C(-ω) u₀ = -C(ω) u₀ = -2 u₀`, since `u₀` lies on the canonical line.
  rw [map_neg, neg_apply,
    cliffordRestriction_kahlerForm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu x hJx,
    neg_smul]

include hJV hu hu₁ hωV hJx in
/-- *Pythagoras for the twisted splitting* $`\psi = u_0 \otimes \alpha + \beta`:
$`\|\psi\|^2 = \|\alpha\|^2 + \|\beta\|^2`, with $`\alpha` the {lean}`E`-component of {lean}`ψ` and
$`\beta = P_{\beta} \psi`. -/
theorem norm_sq_eq_norm_fst_canonicalHalfSpinorTwistEquivProd_sq_add_norm_sq
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖ψ‖ ^ 2 = ‖((σ' x) ψ).1‖ ^ 2 +
      ‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2 := by
  have h := SpinCStructure.cliffordProjection_apply_add_cliffordProjection_neg_apply
    (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) ((𝔰).twist L) Jx.kahlerForm ψ
  -- The two summands are orthogonal, since `P_β` is self-adjoint and kills the first.
  have horth : ⟪((𝔰).twist L).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ,
      ((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ⟫_ℂ = 0 := by
    rw [cliffordProjection_twist_kahlerForm_apply (G := G) hJc hrank hω hu₀ L hJV hu hu₁ hωV hJx]
    have hs := (SpinCStructure.isSelfAdjoint_cliffordProjection (o := o) (hQ := hQ) (b := b)
      (ρ := ρ) (hρ := hρ) ((𝔰).twist L) (-Jx.kahlerForm)).isSymmetric
      ((τ x).symm ((u₀ x) ⊗ₜ[ℂ] ((σ' x) ψ).1)) ψ
    rw [ContinuousLinearMap.coe_coe] at hs
    rw [← hs,
      cliffordProjection_twist_neg_kahlerForm_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul
        L hJV hu hJx, inner_zero_left]
  conv_lhs => rw [← h]
  rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero,
    norm_cliffordProjection_twist_kahlerForm_apply (G := G) hJc hrank hω hu₀ L hJV hu hu₁ hωV hJx]

include hJV hu hu₁ hωV hJx in
/-- *The {lean}`ω`-component of $`q_x` on the twisted splitting*:
$`\langle q_x(\psi), \omega \rangle = (\|\alpha\|^2 - \|\beta\|^2) / 2`, with $`\alpha` the
{lean}`E`-component of {lean}`ψ` and $`\beta = P_{\beta} \psi`. -/
theorem inner_quadraticTwoForm_twist_kahlerForm
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ⟪((𝔰).twist L).quadraticTwoForm o hQ b ρ hρ x ψ, Jx.kahlerForm⟫_ℝ =
      (‖((σ' x) ψ).1‖ ^ 2 -
        ‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2) / 2 := by
  rw [SpinCStructure.inner_quadraticTwoForm (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ),
    norm_cliffordProjection_twist_kahlerForm_apply (G := G) hJc hrank hω hu₀ L hJV hu hu₁ hωV hJx]

include hJV hu hu₁ hωV hJx in
/-- *The projected curvature term of Taubes's equations for the label {lean}`E`*: for a positive
spinor {lean}`ψ` of $`s_{\omega} \otimes E` and $`\Psi = \sqrt{r} \psi`, the orthogonal projection
of $`q_x(\Psi) - (r / 4) \omega` onto the line $`\mathbb{R} \omega` is
$`(r / 4) (\|\alpha\|^2 - \|\beta\|^2 - 1) \omega`, with $`\alpha \in E_x` the {lean}`E`-component
of {lean}`ψ` and $`\beta = P_{\beta} \psi`. Under the perturbed curvature equation
$`F_A^+ = q(\Psi) + F_{A_0}^+ - i r \omega / 4 + \eta`, the left side indexes
$`F_A^+ - F_{A_0}^+ - \eta`, so this is the pointwise identity behind Taubes's
$`\pi_{\omega} (F_A - F_{A_0} - \eta) = (r / 4) (|\alpha|^2 - |\beta|^2 - 1)`; that equation is not
treated here. -/
theorem starProjection_quadraticTwoForm_twist_sqrt_smul_sub_smul {r : ℝ} (hr : 0 ≤ r)
    (ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (ℝ ∙ Jx.kahlerForm).starProjection
        (((𝔰).twist L).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) -
          (r / 4) • Jx.kahlerForm) =
      (r / 4 * (‖((σ' x) ψ).1‖ ^ 2 -
        ‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2 - 1)) •
          Jx.kahlerForm := by
  rw [SpinCStructure.starProjection_quadraticTwoForm_sqrt_smul_sub_smul _
      (norm_kahlerForm_sq_eq_two hF hJx) hr,
    norm_cliffordProjection_twist_kahlerForm_apply (G := G) hJc hrank hω hu₀ L hJV hu hu₁ hωV hJx]

end Projection

omit [FiniteDimensional ℝ F] in
include hrank in
/-- *The quadratic two-form of a twisted canonical spinor*:
$`q_x(u_0(x) \otimes \varepsilon) = (|\varepsilon|^2 \|u\|^2 / 4) \omega` for the Kähler two-vector
$`\omega` of {lean}`J`. For a unit model spinor this is Taubes's
$`q(\alpha u_0) = |\alpha|^2 i\omega / 4` for a section $`\alpha` of {lean}`E`. -/
theorem quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_canonicalSpinor_tmul
    {JV : AlmostComplexStructure V}
    (hJV : ∀ w, JV (b.repr.symm w) =
      b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
    (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
      toPositiveHalfSpinors o hQ b ρ hρ u)
    (hωV : o.hodgeStar (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)
      JV.kahlerForm = JV.kahlerForm)
    (x : X) [FiniteDimensional ℝ (E x)] {Jx : AlmostComplexStructure (E x)}
    (hJx : ∀ v, Jx v = J x v) (ε : AssociatedBundle Circle L ℂ x) :
    ((𝔰).twist L).quadraticTwoForm o hQ b ρ hρ x ((τ x).symm ((u₀ x) ⊗ₜ[ℂ] ε)) =
      (‖ε‖ ^ 2 * ‖u‖ ^ 2 / 4) • Jx.kahlerForm := by
  rw [SpinCStructure.quadraticTwoForm_twist_halfSpinorBundleTwistEquiv_symm_tmul,
    quadraticTwoForm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hωV
      (by rwa [positiveHalfSpinors_eq_eigenspace]) x hJx,
    smul_smul, mul_div_assoc]

end TauCeti.OrthonormalFrameBundle
