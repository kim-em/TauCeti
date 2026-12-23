/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CanonicalSpinor
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordIsomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigenprojections $`P_{\alpha}`, $`P_{\beta}` and Taubes's splitting
$`\psi = \alpha u_0 + \beta` on the bundle

Let $`s` be a $`\operatorname{Spin}^c` structure of rank four with positive half-spinor bundle
$`W^+`, and let $`C_x : \bigwedge^2 E(x) \to \operatorname{End}_{\mathbb{C}}(W^+_x)` be its Clifford
map ({name}`TauCeti.SpinCStructure.cliffordRestriction`). For a two-form $`\omega` of the fibre over
$`x`, the *Clifford projection*

$`P_x(\omega) = (1 + C_x(\omega) / 2) / 2`

({forward}`TauCeti.SpinCStructure.cliffordProjection`) is, in every frame $`p`, the model projection
{name}`TauCeti.SeibergWitten.cliffordProjection` of $`\bigwedge^2 \kappa_p(\omega)` conjugated by
the unitary frame $`[p, -]` ({forward}`TauCeti.SpinCStructure.cliffordProjection_eq_conj`). On any
fibre:

* $`P_x(-\omega) = 1 - P_x(\omega)` ({forward}`TauCeti.SpinCStructure.cliffordProjection_neg`) and
  $`C_x(\omega) = 4 P_x(\omega) - 2`
  ({forward}`TauCeti.SpinCStructure.cliffordRestriction_eq_cliffordProjection`);
* the fixed vectors of $`P_x(\omega)` are the $`2`-eigenvectors of $`C_x(\omega)` and its kernel is
  the $`-2`-eigenspace ({forward}`TauCeti.SpinCStructure.cliffordProjection_apply_eq_self_iff`,
  {forward}`TauCeti.SpinCStructure.cliffordProjection_apply_eq_zero_iff`);
* $`P_x(\omega)` is self-adjoint
  ({forward}`TauCeti.SpinCStructure.isSelfAdjoint_cliffordProjection`);
* the $`\omega`-component of the quadratic two-form is
  $`\langle q_x(\psi), \omega \rangle = (\|P_x(\omega) \psi\|^2 - \|P_x(-\omega) \psi\|^2) / 2`
  ({forward}`TauCeti.SpinCStructure.inner_quadraticTwoForm`), so when $`\|\omega\|^2 = 2` the
  projection of $`q_x(\sqrt{r} \psi) - (r / 4) \omega` onto $`\mathbb{R} \omega` is
  $`(r / 4) (\|P_x(\omega) \psi\|^2 - \|P_x(-\omega) \psi\|^2 - 1) \omega`
  ({forward}`TauCeti.SpinCStructure.starProjection_quadraticTwoForm_sqrt_smul_sub_smul`).

*The canonical $`\operatorname{Spin}^c` structure.* On a rank-four bundle with an orthogonal complex
structure $`J`, the Kähler two-vector $`\omega` of $`J` has $`\|\omega\|^2 = 2` on every fibre
({forward}`TauCeti.OrthonormalFrameBundle.norm_kahlerForm_sq_eq_two`), and when the Kähler form of
the model is self-dual, $`\omega` is self-dual on every fibre for the orientation that the canonical
$`\operatorname{Spin}^c` structure induces
({forward}`TauCeti.OrthonormalFrameBundle.hodgeStar_kahlerForm`). Taubes writes a positive spinor of
the canonical $`\operatorname{Spin}^c` structure as $`\psi = \alpha u_0 + \beta`, where $`u_0` is
the canonical spinor ({name}`TauCeti.OrthonormalFrameBundle.canonicalSpinor`), a unit section of the
$`-2i`-eigenline of $`c_2(\omega)`, and $`\beta` lies in the complementary line $`K^{-1}`. With
$`P_{\alpha} = P_x(\omega)` and $`P_{\beta} = P_x(-\omega)`, when the Kähler form of the model is
self-dual and the positive half-spinors have complex rank two:

* $`P_{\alpha} \psi = \langle u_0, \psi \rangle u_0` and
  $`P_{\beta} \psi = \psi - \langle u_0, \psi \rangle u_0`
  ({forward}`TauCeti.OrthonormalFrameBundle.cliffordProjection_kahlerForm_apply`,
  {forward}`TauCeti.OrthonormalFrameBundle.cliffordProjection_neg_kahlerForm_apply`), hence
  $`\|P_{\alpha} \psi\| = |\langle u_0, \psi \rangle|`
  ({forward}`TauCeti.OrthonormalFrameBundle.norm_cliffordProjection_kahlerForm_apply`), so
  $`P_{\alpha}` and $`P_{\beta}` are the orthogonal projections onto the line $`\mathbb{C} u_0` and
  its orthogonal complement
  ({forward}`TauCeti.OrthonormalFrameBundle.cliffordProjection_kahlerForm`,
  {forward}`TauCeti.OrthonormalFrameBundle.cliffordProjection_neg_kahlerForm`,
  {forward}`TauCeti.OrthonormalFrameBundle.isStarProjection_cliffordProjection_kahlerForm`,
  {forward}`TauCeti.OrthonormalFrameBundle.isStarProjection_cliffordProjection_neg_kahlerForm`), and
  $`C_x(\omega) \psi = 4 \langle u_0, \psi \rangle u_0 - 2 \psi`
  ({forward}`TauCeti.OrthonormalFrameBundle.cliffordRestriction_kahlerForm_apply`);
* the $`2`-eigenspace of $`C_x(\omega)` is the line $`\mathbb{C} u_0` and its $`-2`-eigenspace is
  $`u_0\bot`
  ({forward}`TauCeti.OrthonormalFrameBundle.cliffordRestriction_kahlerForm_apply_eq_two_smul_iff`,
  {forward}`TauCeti.OrthonormalFrameBundle.cliffordRestriction_kahlerForm_apply_eq_neg_two_smul_iff`);
* the decomposition $`\psi = \alpha u_0 + \beta` with $`\langle u_0, \beta \rangle = 0` is unique,
  $`\alpha = \langle u_0, \psi \rangle` and $`\beta = P_{\beta} \psi`
  ({forward}`TauCeti.OrthonormalFrameBundle.cliffordProjection_kahlerForm_smul_add`,
  {forward}`TauCeti.OrthonormalFrameBundle.cliffordProjection_neg_kahlerForm_smul_add`), and
  $`\|\psi\|^2 = |\alpha|^2 + \|\beta\|^2`
  ({forward}`TauCeti.OrthonormalFrameBundle.norm_sq_eq_norm_inner_canonicalSpinor_sq_add_norm_sq`);
* $`\langle q_x(\psi), \omega \rangle = (|\alpha|^2 - \|\beta\|^2) / 2`
  ({forward}`TauCeti.OrthonormalFrameBundle.inner_quadraticTwoForm_kahlerForm`);
* *the projected curvature term*: for $`\Psi = \sqrt{r} \psi`, the orthogonal projection of
  $`q_x(\Psi) - (r / 4) \omega` onto $`\mathbb{R} \omega` is
  $`(r / 4) (|\alpha|^2 - \|\beta\|^2 - 1) \omega`
  ({forward}`TauCeti.OrthonormalFrameBundle.starProjection_quadraticTwoForm_sqrt_smul_sub_smul`).
  The left side indexes $`F_A^+ - F_{A_0}^+ - \eta` under the perturbed curvature equation
  $`F_A^+ = q(\Psi) + F_{A_0}^+ - i r \omega / 4 + \eta`, so this is the pointwise identity behind
  Taubes's $`\pi_{\omega} (F_A - F_{A_0} - \eta) = (r / 4) (|\alpha|^2 - |\beta|^2 - 1)` once the
  curvature equation holds.

These are the bundle-level statements of the pointwise algebra of
{module}`TauCeti.Analysis.PDE.SeibergWitten.SelfDualSplitting`. The canonical connection $`A_0` and
the continuity of the components $`\alpha` and $`\beta` along continuous sections are not treated
here.

## Main definitions

* {forward}`TauCeti.SpinCStructure.cliffordProjection`: the operator
  $`P_x(\omega) = (1 + C_x(\omega) / 2) / 2`, the element {name}`TauCeti.halfOneAdd` of
  $`C_x(\omega) / 2` ({forward}`TauCeti.SpinCStructure.cliffordProjection_def`).

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle MulOpposite Module Module.End TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-! ### The Clifford projection on the fibres of a $`\operatorname{Spin}^c` structure -/

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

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

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

variable (o hQ b ρ hρ) in
/-- *The Clifford projection* $`P_x(\omega) = (1 + C_x(\omega) / 2) / 2` on the positive
half-spinors over {lean}`x` of a $`\operatorname{Spin}^c` structure of rank four, the element
{name}`TauCeti.halfOneAdd` of $`C_x(\omega) / 2` for the Clifford map $`C_x`
({name}`TauCeti.SpinCStructure.cliffordRestriction`). In every frame it is the model projection
{name}`TauCeti.SeibergWitten.cliffordProjection`
({forward}`TauCeti.SpinCStructure.cliffordProjection_mk`). -/
def cliffordProjection (s : SpinCStructure F E 4) (x : X) (ω : ⋀[ℝ]^2 (E x)) :
    s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℂ] s.halfSpinorBundle o hQ b ρ hρ 1 x :=
  halfOneAdd ℂ ((2⁻¹ : ℂ) • s.cliffordRestriction o hQ b ρ hρ x ω)

/-- The defining formula $`P_x(\omega) = \operatorname{halfOneAdd}_{\mathbb{C}}(C_x(\omega) / 2)`
({name}`TauCeti.halfOneAdd`). -/
theorem cliffordProjection_def (s : SpinCStructure F E 4) {x : X} (ω : ⋀[ℝ]^2 (E x)) :
    s.cliffordProjection o hQ b ρ hρ x ω =
      halfOneAdd ℂ ((2⁻¹ : ℂ) • s.cliffordRestriction o hQ b ρ hρ x ω) :=
  (rfl)

/-- The explicit formula $`P_x(\omega) = (1 + C_x(\omega) / 2) / 2`. -/
theorem cliffordProjection_eq_smul (s : SpinCStructure F E 4) {x : X} (ω : ⋀[ℝ]^2 (E x)) :
    s.cliffordProjection o hQ b ρ hρ x ω =
      (2⁻¹ : ℂ) • (1 + (2⁻¹ : ℂ) • s.cliffordRestriction o hQ b ρ hρ x ω) := by
  rw [cliffordProjection_def, halfOneAdd_def, invOf_eq_inv]

/-- *The Clifford projection as a conjugate*: for every point {lean}`p` of the principal bundle over
{lean}`x`, $`P_x(\omega)` is the model projection $`P(\bigwedge^2 \kappa_p(\omega))` conjugated by
the unitary frame $`[p, -] : S^+ \simeq W^+_x`. -/
theorem cliffordProjection_eq_conj (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (ω : ⋀[ℝ]^2 (E x)) :
    s.cliffordProjection o hQ b ρ hρ x ω =
      ContinuousLinearEquiv.conjContinuousAlgEquiv
        ((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans
          (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p)).toContinuousLinearEquiv
        (SeibergWitten.cliffordProjection o ρ
          (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap ω)) := by
  rw [cliffordProjection_def, cliffordRestriction_eq_conj s p,
    SeibergWitten.cliffordProjection_def, map_halfOneAdd, map_smul]

/-- *The Clifford projection in a frame*:
$`P_x(\omega) [p, \psi] = [p, P(\bigwedge^2 \kappa_p(\omega)) \psi]` for every point {lean}`p` of
the principal bundle over {lean}`x`. -/
@[simp]
theorem cliffordProjection_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x) (ω : ⋀[ℝ]^2 (E x))
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.cliffordProjection o hQ b ρ hρ x ω (AssociatedBundle.mk SpinC p ψ) =
      AssociatedBundle.mk SpinC p ((toPositiveHalfSpinors o hQ b ρ hρ).symm
        (SeibergWitten.cliffordProjection o ρ
          (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap ω)
          (toPositiveHalfSpinors o hQ b ρ hρ ψ))) := by
  simp [cliffordProjection_eq_conj s p]

/-- $`C_x(\omega) = 4 P_x(\omega) - 2`. -/
theorem cliffordRestriction_eq_cliffordProjection (s : SpinCStructure F E 4) {x : X}
    (ω : ⋀[ℝ]^2 (E x)) :
    s.cliffordRestriction o hQ b ρ hρ x ω =
      (4 : ℂ) • s.cliffordProjection o hQ b ρ hρ x ω - (2 : ℂ) • 1 := by
  rw [cliffordProjection_eq_smul]
  module

/-- The complementary projection: $`P_x(-\omega) = 1 - P_x(\omega)`. -/
theorem cliffordProjection_neg (s : SpinCStructure F E 4) {x : X} (ω : ⋀[ℝ]^2 (E x)) :
    s.cliffordProjection o hQ b ρ hρ x (-ω) = 1 - s.cliffordProjection o hQ b ρ hρ x ω := by
  rw [cliffordProjection_def, cliffordProjection_def, map_neg, smul_neg,
    halfOneAdd_neg_eq_one_sub]

/-- $`P_x(-\omega) \psi = \psi - P_x(\omega) \psi`. -/
theorem cliffordProjection_neg_apply (s : SpinCStructure F E 4) {x : X} (ω : ⋀[ℝ]^2 (E x))
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordProjection o hQ b ρ hρ x (-ω) ψ = ψ - s.cliffordProjection o hQ b ρ hρ x ω ψ := by
  rw [cliffordProjection_neg, sub_apply, one_apply_eq_self]

/-- Taubes's splitting of a positive spinor on the fibre:
$`P_x(\omega) \psi + P_x(-\omega) \psi = \psi`. -/
theorem cliffordProjection_apply_add_cliffordProjection_neg_apply (s : SpinCStructure F E 4)
    {x : X} (ω : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordProjection o hQ b ρ hρ x ω ψ + s.cliffordProjection o hQ b ρ hρ x (-ω) ψ = ψ := by
  rw [cliffordProjection_neg_apply, add_sub_cancel]

/-- The fixed vectors of $`P_x(\omega)` are the $`2`-eigenvectors of $`C_x(\omega)`. -/
theorem cliffordProjection_apply_eq_self_iff (s : SpinCStructure F E 4) {x : X}
    {ω : ⋀[ℝ]^2 (E x)} {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x} :
    s.cliffordProjection o hQ b ρ hρ x ω ψ = ψ ↔
      s.cliffordRestriction o hQ b ρ hρ x ω ψ = (2 : ℂ) • ψ := by
  rw [cliffordProjection_def, ← ContinuousLinearMap.smul_def, halfOneAdd_smul_eq_self_iff,
    ContinuousLinearMap.smul_def, smul_apply, inv_smul_eq_iff₀ two_ne_zero]

/-- The kernel of $`P_x(\omega)` is the $`-2`-eigenspace of $`C_x(\omega)`. -/
theorem cliffordProjection_apply_eq_zero_iff (s : SpinCStructure F E 4) {x : X}
    {ω : ⋀[ℝ]^2 (E x)} {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x} :
    s.cliffordProjection o hQ b ρ hρ x ω ψ = 0 ↔
      s.cliffordRestriction o hQ b ρ hρ x ω ψ = (-2 : ℂ) • ψ := by
  rw [cliffordProjection_def, ← ContinuousLinearMap.smul_def, halfOneAdd_smul_eq_zero_iff,
    ContinuousLinearMap.smul_def, smul_apply, inv_smul_eq_iff₀ two_ne_zero, smul_neg, neg_smul]

/-- *$`P_x(\omega)` is self-adjoint*, for the Hermitian metric of the half-spinor bundle. -/
theorem isSelfAdjoint_cliffordProjection (s : SpinCStructure F E 4) {x : X}
    (ω : ⋀[ℝ]^2 (E x)) : IsSelfAdjoint (s.cliffordProjection o hQ b ρ hρ x ω) :=
  isSelfAdjoint_halfOneAdd ℂ
    (A := s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℂ] s.halfSpinorBundle o hQ b ρ hρ 1 x)
    (((IsSelfAdjoint.ofNat 2).inv₀ (R := ℂ)).smul
      (isSelfAdjoint_cliffordRestriction (o := o) (hQ := hQ) (b := b) (hρ := hρ) s ω))

/-- *The {lean}`ω`-component of $`q_x`*:
$`\langle q_x(\psi), \omega \rangle = (\|P_x(\omega) \psi\|^2 - \|P_x(-\omega) \psi\|^2) / 2` for
every two-form {lean}`ω` of the fibre. -/
theorem inner_quadraticTwoForm (s : SpinCStructure F E 4) {x : X} [FiniteDimensional ℝ (E x)]
    (ω : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ⟪s.quadraticTwoForm o hQ b ρ hρ x ψ, ω⟫_ℝ =
      (‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 -
        ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2) / 2 := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  -- Move `ω` into the frame `p`, where both sides are the model identity.
  have hω : ω = exteriorPower.map 2 (s.vectorFrame b p).symm.toLinearMap
      (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap ω) := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    simp
  rw [cliffordProjection_mk, cliffordProjection_mk, AssociatedBundle.norm_mk,
    AssociatedBundle.norm_mk, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    quadraticTwoForm_mk, map_neg, ← SeibergWitten.inner_quadraticTwoForm o hQ hkl]
  conv_lhs => rw [hω]
  exact exteriorPower.inner_map_map (s.vectorFrame b p).symm.toLinearIsometry _ _

/-- *The {lean}`ω`-component of $`q_x(\sqrt{r} \psi)`*:
$`\langle q_x(\sqrt{r} \psi), \omega \rangle = (r / 2) (\|P_x(\omega) \psi\|^2 - \|P_x(-\omega) \psi\|^2)`
for every two-form {lean}`ω` of the fibre and $`r \ge 0`. -/
theorem inner_quadraticTwoForm_sqrt_smul (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (ω : ⋀[ℝ]^2 (E x)) {r : ℝ} (hr : 0 ≤ r)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ⟪s.quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ), ω⟫_ℝ =
      r / 2 * (‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 -
        ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2) := by
  rw [quadraticTwoForm_smul, real_inner_smul_left, inner_quadraticTwoForm, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
  ring

/-- *The projection of $`q_x(\sqrt{r} \psi) - (r / 4) \omega` onto $`\mathbb{R} \omega`*: for a
two-form {lean}`ω` of the fibre with $`\|\omega\|^2 = 2`, it is
$`(r / 4) (\|P_x(\omega) \psi\|^2 - \|P_x(-\omega) \psi\|^2 - 1) \omega`.
-/
theorem starProjection_quadraticTwoForm_sqrt_smul_sub_smul (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] {ω : ⋀[ℝ]^2 (E x)} (hω : ‖ω‖ ^ 2 = 2) {r : ℝ} (hr : 0 ≤ r)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    (ℝ ∙ ω).starProjection (s.quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - (r / 4) • ω) =
      (r / 4 * (‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 -
        ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2 - 1)) • ω := by
  rw [Submodule.starProjection_singleton, real_inner_comm, inner_sub_left,
    inner_quadraticTwoForm_sqrt_smul s ω hr, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
  congr 1
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

end TauCeti.SpinCStructure

/-! ### Equivalences of $`\operatorname{Spin}^c` structures -/

namespace TauCeti.OrthonormalFrameLift.Equiv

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
  {s t : SpinCStructure F E 4}

/-- *Equivalences of $`\operatorname{Spin}^c` structures intertwine the Clifford projections*: the
isomorphism $`[p, \psi] \mapsto [\varphi p, \psi]` of positive half-spinor bundles induced by an
equivalence $`\varphi : s \simeq t` satisfies
$`P_x(\omega) (\varphi \psi) = \varphi (P_x(\omega) \psi)` for every $`\omega \in \bigwedge^2 E(x)`.
-/
@[simp]
theorem cliffordProjection_associatedContinuousLinearEquiv (φ : s.Equiv t) {x : X}
    (ω : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    t.cliffordProjection o hQ b ρ hρ x ω
        (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ 1) x ψ) =
      φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ 1) x
        (s.cliffordProjection o hQ b ρ hρ x ω ψ) := by
  simp [SpinCStructure.cliffordProjection_eq_smul]

end TauCeti.OrthonormalFrameLift.Equiv

/-! ### Taubes's splitting on the canonical $`\operatorname{Spin}^c` structure -/

namespace TauCeti.OrthonormalFrameBundle

open Orientation.HalfSpinModel SeibergWitten

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensional_halfSpinSpace : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)
  (hω : o.hodgeStar (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V) JV.kahlerForm =
    JV.kahlerForm)
  (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {x : X} [FiniteDimensional ℝ (E x)] {Jx : AlmostComplexStructure (E x)}
  (hJx : ∀ v, Jx v = J x v)

/-- The canonical `Spinᶜ` structure, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The canonical spinor at `x`, abbreviated in this file. -/
local notation "u₀" => canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x

omit [ContinuousFiberNorm F E] in
include hF hJx in
/-- The Kähler two-vector of {lean}`J` on a fibre of the rank-four bundle has $`\|\omega\|^2 = 2`.
-/
theorem norm_kahlerForm_sq_eq_two : ‖Jx.kahlerForm‖ ^ 2 = 2 := by
  rw [AlmostComplexStructure.norm_kahlerForm_sq
    (fun v w ↦ by rw [hJx, hJx, LinearIsometryEquiv.inner_map_map]),
    (VectorBundle.finrank_eq ℝ F E x).trans hF]
  norm_num

/-- The Hodge star of two-forms on the fibre `E x`, for the orientation induced by the canonical
`Spinᶜ` structure, abbreviated in this file. -/
local notation "⋆ₓ" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure F E 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (E x) = 4) : 2 + 2 = finrank ℝ (E x))

include hJV hω hJx in
/-- *The Kähler two-vector is self-dual*: when the Kähler form of the model is self-dual for
{lean}`o`, on every fibre the Kähler two-vector $`\omega` of {lean}`J` is fixed by the Hodge star of
the orientation induced by the canonical $`\operatorname{Spin}^c` structure. -/
theorem hodgeStar_kahlerForm [Fact (finrank ℝ (E x) = 4)] :
    ⋆ₓ Jx.kahlerForm = Jx.kahlerForm := by
  -- `SpinCStructure.map_vectorFrame_hodgeStar` takes the dimension of every fibre as a `Fact`.
  have hE : ∀ y, Fact (finrank ℝ (E y) = 4) := fun y ↦ ⟨(VectorBundle.finrank_eq ℝ F E y).trans hF⟩
  -- A frame of the canonical structure carries `ω` to the Kähler form of the model, which is
  -- self-dual, and it intertwines the two Hodge stars.
  obtain ⟨p⟩ : Nonempty ((unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) := inferInstance
  set q := canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p
  have hmap := map_vectorFrame_canonicalSpinCStructureInl_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ b hJV p
    hJx
  refine exteriorPower.map_injective_field ((𝔰).vectorFrame b q).injective ?_
  rw [SpinCStructure.map_vectorFrame_hodgeStar (o := o) (𝔰) q, hmap, hω]

include hJV hu hu₁ hω hrank hJx in
/-- *$`P_{\alpha}` is the projection onto the line of the canonical spinor*: on the positive
half-spinors of the canonical $`\operatorname{Spin}^c` structure,
$`P_{\alpha} \psi = \langle u_0, \psi \rangle u_0` for the Kähler two-vector $`\omega` of {lean}`J`,
so $`\psi = \alpha u_0 + \beta` with $`\alpha = \langle u_0, \psi \rangle` and
$`\beta = P_{\beta} \psi`. -/
theorem cliffordProjection_kahlerForm_apply (ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (𝔰).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ = ⟪u₀, ψ⟫_ℂ • u₀ := by
  have p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x := Classical.arbitrary _
  obtain ⟨ψ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p)).2 ψ
  rw [canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu p,
    SpinCStructure.cliffordProjection_mk,
    map_vectorFrame_canonicalSpinCStructureInl_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ b hJV p hJx,
    SeibergWitten.cliffordProjection_apply_eq_inner_smul o hQ hkl hω hρ hrank hu
      (by rw [LinearIsometryEquiv.norm_map, hu₁]),
    AssociatedBundle.inner_mk, LinearIsometryEquiv.inner_map_map, _root_.map_smul,
    LinearIsometryEquiv.symm_apply_apply, AssociatedBundle.mk_smul_scalar]

include hJV hu hu₁ hω hrank hJx in
/-- *$`P_{\alpha} \psi` has norm $`|\alpha|`*:
$`\|P_{\alpha} \psi\| = \|\langle u_0, \psi \rangle\|` for the Kähler two-vector $`\omega` of
{lean}`J`, since $`P_{\alpha} \psi = \langle u_0, \psi \rangle u_0` and $`u_0` is a unit spinor. -/
theorem norm_cliffordProjection_kahlerForm_apply (ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖(𝔰).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm ψ‖ = ‖⟪u₀, ψ⟫_ℂ‖ := by
  rw [cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx,
    norm_smul, norm_canonicalSpinor, hu₁, mul_one]

include hJV hu hu₁ hω hrank hJx in
/-- *$`P_{\beta}` is the projection onto the orthogonal complement of the canonical spinor*:
$`P_{\beta} \psi = \psi - \langle u_0, \psi \rangle u_0`. -/
theorem cliffordProjection_neg_kahlerForm_apply (ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ = ψ - ⟪u₀, ψ⟫_ℂ • u₀ := by
  rw [SpinCStructure.cliffordProjection_neg_apply,
    cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx]

include hJV hu hu₁ hω hrank hJx in
/-- *$`P_{\alpha}` is the orthogonal projection onto the line $`\mathbb{C} u_0`* of the canonical
spinor. -/
theorem cliffordProjection_kahlerForm :
    (𝔰).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm = (ℂ ∙ u₀).starProjection := by
  ext ψ
  rw [cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx,
    Submodule.starProjection_singleton, norm_canonicalSpinor, hu₁]
  simp

include hJV hu hu₁ hω hrank hJx in
/-- *$`P_{\beta}` is the orthogonal projection onto the orthogonal complement $`u_0\bot`* of the
canonical spinor. -/
theorem cliffordProjection_neg_kahlerForm :
    (𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) = (ℂ ∙ u₀)ᗮ.starProjection := by
  ext ψ
  rw [Submodule.starProjection_orthogonal_val, SpinCStructure.cliffordProjection_neg_apply,
    cliffordProjection_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx]

include hJV hu hu₁ hω hrank hJx in
/-- $`P_{\alpha}` is a star projection: idempotent and self-adjoint. -/
theorem isStarProjection_cliffordProjection_kahlerForm :
    IsStarProjection ((𝔰).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm) := by
  rw [cliffordProjection_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx]
  exact isStarProjection_starProjection

include hJV hu hu₁ hω hrank hJx in
/-- $`P_{\beta}` is a star projection: idempotent and self-adjoint. -/
theorem isStarProjection_cliffordProjection_neg_kahlerForm :
    IsStarProjection ((𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm)) := by
  rw [cliffordProjection_neg_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx]
  exact isStarProjection_starProjection

include hJV hu hu₁ hω hrank hJx in
/-- *The Clifford action of the Kähler form on the canonical splitting*:
$`C_x(\omega) \psi = 4 \langle u_0, \psi \rangle u_0 - 2 \psi`, which is $`2 \alpha u_0 - 2 \beta`
for $`\psi = \alpha u_0 + \beta`. -/
theorem cliffordRestriction_kahlerForm_apply (ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (𝔰).cliffordRestriction o hQ b ρ hρ x Jx.kahlerForm ψ =
      (4 * ⟪u₀, ψ⟫_ℂ) • u₀ - (2 : ℂ) • ψ := by
  rw [SpinCStructure.cliffordRestriction_eq_cliffordProjection, sub_apply,
    smul_apply, smul_apply,
    one_apply_eq_self,
    cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx,
    smul_smul]

include hJV hu hu₁ hω hrank hJx in
/-- *The line $`K^{-1}` is the orthogonal complement of the canonical spinor*:
$`C_x(\omega) \beta = -2 \beta`, that is $`c_2(\omega) \beta = 2i \beta`, exactly when
$`\langle u_0, \beta \rangle = 0`. -/
theorem cliffordRestriction_kahlerForm_apply_eq_neg_two_smul_iff
    {β : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x} :
    (𝔰).cliffordRestriction o hQ b ρ hρ x Jx.kahlerForm β = (-2 : ℂ) • β ↔ ⟪u₀, β⟫_ℂ = 0 := by
  have hu₀ : u₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_canonicalSpinor, hu₁]
    exact one_ne_zero
  rw [cliffordRestriction_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank
    hJx, sub_eq_iff_eq_add, ← add_smul]
  norm_num [smul_eq_zero, hu₀]

include hJV hu hu₁ hω hrank hJx in
/-- *The canonical line is spanned by the canonical spinor*: $`C_x(\omega) \varphi = 2 \varphi`,
that is $`c_2(\omega) \varphi = -2i \varphi`, exactly when {lean}`φ` is a multiple of $`u_0`. -/
theorem cliffordRestriction_kahlerForm_apply_eq_two_smul_iff
    {φ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x} :
    (𝔰).cliffordRestriction o hQ b ρ hρ x Jx.kahlerForm φ = (2 : ℂ) • φ ↔ ∃ c : ℂ, c • u₀ = φ := by
  rw [← SpinCStructure.cliffordProjection_apply_eq_self_iff,
    cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx]
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one
    ((norm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ x).trans hu₁), mul_one]

include hJV hu hu₁ hω hrank hJx in
/-- *The components of the canonical splitting, $`\alpha`*: if $`\psi = a u_0 + \beta` with
$`\langle u_0, \beta \rangle = 0`, then $`P_{\alpha} \psi = a u_0`; in particular
$`a = \langle u_0, \psi \rangle`. -/
theorem cliffordProjection_kahlerForm_smul_add (a : ℂ)
    {β : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x} (hβ : ⟪u₀, β⟫_ℂ = 0) :
    (𝔰).cliffordProjection o hQ b ρ hρ x Jx.kahlerForm (a • u₀ + β) = a • u₀ := by
  rw [cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx,
    inner_add_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one
      ((norm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ x).trans hu₁), hβ, mul_one]
  exact congrArg (· • _) (add_zero a)

include hJV hu hu₁ hω hrank hJx in
/-- *The components of the canonical splitting, {lean}`β`*: if $`\psi = a u_0 + \beta` with
$`\langle u_0, \beta \rangle = 0`, then $`P_{\beta} \psi = \beta`. -/
theorem cliffordProjection_neg_kahlerForm_smul_add (a : ℂ)
    {β : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x} (hβ : ⟪u₀, β⟫_ℂ = 0) :
    (𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) (a • u₀ + β) = β := by
  rw [SpinCStructure.cliffordProjection_neg_apply,
    cliffordProjection_kahlerForm_smul_add hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank
      hJx a hβ, add_sub_cancel_left]

include hJV hu hu₁ hω hrank hJx in
/-- $`P_{\beta} \psi` is orthogonal to the canonical spinor:
$`\langle u_0, P_{\beta} \psi \rangle = 0`. -/
theorem inner_canonicalSpinor_cliffordProjection_neg_kahlerForm_apply
    (ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ⟪u₀, (𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ⟫_ℂ = 0 := by
  rw [cliffordProjection_neg_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω
    hrank hJx, inner_sub_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one
      ((norm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ x).trans hu₁), mul_one, sub_self]

include hJV hu hu₁ hω hrank hJx in
/-- *Pythagoras for the canonical splitting* $`\psi = \alpha u_0 + \beta`:
$`\|\psi\|^2 = |\alpha|^2 + \|\beta\|^2` with $`\alpha = \langle u_0, \psi \rangle` and
$`\beta = P_{\beta} \psi`. -/
theorem norm_sq_eq_norm_inner_canonicalSpinor_sq_add_norm_sq
    (ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖ψ‖ ^ 2 = ‖⟪u₀, ψ⟫_ℂ‖ ^ 2 +
      ‖(𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2 := by
  have h := SpinCStructure.cliffordProjection_apply_add_cliffordProjection_neg_apply
    (o := o) (hQ := hQ) (b := b) (hρ := hρ) (𝔰) Jx.kahlerForm ψ
  rw [cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank
    hJx] at h
  conv_lhs => rw [← h]
  rw [@norm_add_sq ℂ, inner_smul_left,
    inner_canonicalSpinor_cliffordProjection_neg_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ
      hρ hJV hu hu₁ hω hrank hJx,
    mul_zero, map_zero, mul_zero, add_zero, norm_smul, norm_canonicalSpinor, hu₁, mul_one]

include hJV hu hu₁ hω hrank hJx in
/-- *The $`\omega`-component of $`q_x` on the canonical splitting*:
$`\langle q_x(\psi), \omega \rangle = (|\alpha|^2 - \|\beta\|^2) / 2` with
$`\alpha = \langle u_0, \psi \rangle` and $`\beta = P_{\beta} \psi`. -/
theorem inner_quadraticTwoForm_kahlerForm (ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) :
    ⟪(𝔰).quadraticTwoForm o hQ b ρ hρ x ψ, Jx.kahlerForm⟫_ℝ =
      (‖⟪u₀, ψ⟫_ℂ‖ ^ 2 - ‖(𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2) / 2 := by
  rw [SpinCStructure.inner_quadraticTwoForm, norm_cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀
    hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank hJx]

include hJV hu hu₁ hω hrank hJx in
/-- *The projected curvature term of Taubes's equations*: for $`\Psi = \sqrt{r} \psi`, the
orthogonal projection of $`q_x(\Psi) - (r / 4) \omega` onto the line $`\mathbb{R} \omega` is
$`(r / 4) (|\alpha|^2 - \|\beta\|^2 - 1) \omega`, with $`\alpha = \langle u_0, \psi \rangle` and
$`\beta = P_{\beta} \psi`. The left side indexes $`F_A^+ - F_{A_0}^+ - \eta` under the perturbed
curvature equation $`F_A^+ = q(\Psi) + F_{A_0}^+ - i r \omega / 4 + \eta`, so this is the pointwise
identity behind Taubes's
$`\pi_{\omega} (F_A - F_{A_0} - \eta) = (r / 4) (|\alpha|^2 - |\beta|^2 - 1)` once the curvature
equation holds; see
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.ProjectedCurvature")}`TauCeti.OrthonormalFrameBundle.starProjection_two_smul_add_eq_of_add_hodgeStar_eq`
and its twisted form
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.ProjectedCurvature")}`TauCeti.OrthonormalFrameBundle.starProjection_two_smul_add_eq_of_add_hodgeStar_eq_twist`
in {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.Bundle.ProjectedCurvature` for the projected
curvature equation. -/
theorem starProjection_quadraticTwoForm_sqrt_smul_sub_smul {r : ℝ} (hr : 0 ≤ r)
    (ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) :
    (ℝ ∙ Jx.kahlerForm).starProjection
        ((𝔰).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - (r / 4) • Jx.kahlerForm) =
      (r / 4 * (‖⟪u₀, ψ⟫_ℂ‖ ^ 2 -
        ‖(𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2 - 1)) • Jx.kahlerForm := by
  rw [SpinCStructure.starProjection_quadraticTwoForm_sqrt_smul_sub_smul _
      (norm_kahlerForm_sq_eq_two hF hJx) hr,
    norm_cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hω hrank
      hJx]

end TauCeti.OrthonormalFrameBundle
