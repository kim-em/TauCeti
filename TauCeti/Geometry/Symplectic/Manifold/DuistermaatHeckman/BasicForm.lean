/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Variation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman variation in basic forms on the level

Let a Lie group $`G` act smoothly on a manifold $`M` preserving a closed two-form $`\sigma`, with
moment map $`\mu : M \to \mathfrak{g}^*` for the fundamental vector fields,
$`\iota_{\xi_M} \sigma = d \mu_{\xi}`, and let $`G` also act smoothly on a manifold $`P`. Let
$`\Phi : P \times [0, 1] \to M` be a smooth $`G`-equivariant homotopy along which $`\mu` moves
linearly from $`c_0` to $`c_1`,

$`\mu (\Phi (p, t)) = c_0 + t (c_1 - c_0)`,  $`\Phi (g \cdot p, t) = g \cdot \Phi (p, t)`.

In the Duistermaat–Heckman setting $`P` is the level $`\mu^{-1}(c_0)` and $`\Phi` moves it
equivariantly through the levels $`\mu^{-1}(c_0 + t (c_1 - c_0))`. This file compares the forms
$`\Phi_0^* \sigma` and $`\Phi_1^* \sigma` induced on $`P` by the two end slices, without passing to
the orbit space $`P / G`. No freeness and no properness of the action on $`P` is assumed, so the
statements apply to locally free actions, whose orbit spaces are orbifolds rather than manifolds.

* *The variation one-form.* The homotopy operator $`\eta = h(\Phi^* \sigma)` is a $`G`-invariant
  one-form on $`P` with $`\eta(\xi_P) = -(c_1 - c_0)(\xi)` on every fundamental vector field and
  $`\Phi_1^* \sigma = \Phi_0^* \sigma + d \eta`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mextDerivₗ`).
* *The variation in basic forms.* Let $`\alpha` be any $`G`-invariant one-form on $`P` with the same
  values $`\alpha(\xi_P) = -(c_1 - c_0)(\xi)`, for instance the pairing
  $`\langle c_1 - c_0, A\rangle` with a connection form $`A`, $`A(\xi_P) = -\xi`, when $`c_1 - c_0`
  is fixed by the coadjoint action. Then $`\beta = \eta - \alpha` is _basic_, that is,
  $`G`-invariant and zero on every fundamental vector field, and

  $`\Phi_1^* \sigma = \Phi_0^* \sigma + d \alpha + d \beta`

  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mextDerivₗ_add_mextDerivₗ`).

The forms $`\Phi_i^* \sigma` and $`d \alpha` are basic as well: they are invariant, and they vanish
on the fundamental vector fields because $`\mu` is constant on each slice $`\Phi_t` and
$`\alpha(\xi_P)` is constant. So this is an identity in the complex of basic forms on $`P`, which
models the forms on the orbit space $`P / G`, a manifold when $`G` acts freely and properly and an
orbifold when $`G` acts locally freely and properly. For a free and proper action it descends to the
Duistermaat–Heckman variation $`[\omega_1] = [\omega_0] + [F]` of the reduced classes on $`P / G`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedClass")}`TauCeti.SmoothTwoForm.IsMomentMap.deRhamCohomology_mk_eq_add`).
Neither nondegeneracy of $`\sigma` nor compactness of $`P` is used.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mextDerivₗ`: an invariant
  one-form $`\eta` with $`\eta(\xi_P) = -(c_1 - c_0)(\xi)` and
  $`\Phi_1^* \sigma = \Phi_0^* \sigma + d \eta`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mpullback_eq_add_mextDerivₗ_add_mextDerivₗ`:
  $`\Phi_1^* \sigma = \Phi_0^* \sigma + d \alpha + d \beta` with $`\beta` basic, for every invariant
  $`\alpha` with $`\alpha(\xi_P) = -(c_1 - c_0)(\xi)`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [MulAction G P]
  [ContMDiffSMul I I' ∞ G P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {Φ : P × Icc (0 : ℝ) 1 → M} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- *The variation one-form of an equivariant level homotopy.* Let {lean}`σ` be a closed
{lean}`G`-invariant two-form on {lean}`M` with moment map {lean}`μ` for the fundamental vector
fields, and let $`\Phi : P \times [0, 1] \to M` be a smooth {lean}`G`-equivariant homotopy along
which {lean}`μ` moves linearly from {lean}`c₀` to {lean}`c₁`. Then some {lean}`G`-invariant one-form
$`\eta` on {lean}`P`, pairing every fundamental vector field $`\xi_P` with $`-(c_1 - c_0)(\xi)`,
satisfies $`\Phi_1^* \sigma = \Phi_0^* \sigma + d \eta`. The action of {lean}`G` on {lean}`P` need
not be free or proper. -/
theorem exists_mpullback_eq_add_mextDerivₗ
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) :
    ∃ η : SmoothForm I' P ℝ 1,
      (∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) η = η) ∧
      (∀ p ξ, η.val p ![fundamentalVectorField I' ξ p] = -(c₁ - c₀) ξ) ∧
      SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const))
          σ + mextDerivₗ I' 1 η := by
  -- The homotopy operator `η = h (Φ^* σ)`, a smooth one-form on `P`.
  have hθ : IsSmoothForm (I'.prod (𝓡∂ 1)) ∞ (SmoothForm.mpullback Φ hΦ σ).val :=
    (SmoothForm.mpullback Φ hΦ σ).isSmoothForm
  let η : SmoothForm I' P ℝ 1 :=
    ⟨homotopyOperator (SmoothForm.mpullback Φ hΦ σ).val,
      (IsSmoothForm.homotopyOperator hθ).mem_smoothBundleForms⟩
  refine ⟨η, fun g ↦ ?_, fun p ξ ↦ ?_, ?_⟩
  · -- `η` is invariant, since `Φ` is equivariant and `σ` is invariant.
    have hσg := congrArg Subtype.val (hσinv g)
    rw [SmoothForm.coe_mpullback] at hσg
    have hηval : (η : RoughForm I' P ℝ 1) =
        homotopyOperator (TauCeti.mpullback (I'.prod (𝓡∂ 1)) J Φ σ.val) := by
      rw [← SmoothForm.coe_mpullback Φ hΦ σ]
    rw [SmoothForm.coe_mpullback] at hθ
    refine Subtype.ext ?_
    rw [SmoothForm.coe_mpullback, hηval]
    exact mpullback_homotopyOperator_mpullback_of_comp_eq (hΦ.mdifferentiable (by simp))
      (hθ.of_le (by simp))
      ((ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (n := ∞) g).mdifferentiable
        (by simp))
      ((ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) (n := ∞) g).mdifferentiable
        (by simp))
      hσg (hΦG g)
  · -- `Φ` carries `ξ_P` to `ξ_M` at every time, along which `μ_ξ` grows with slope `(c₁ - c₀)(ξ)`.
    exact h.homotopyOperator_mpullback_apply_eq_neg hΦ hΦμ fun t ↦ by
      rw [InfinitesimalAction.fundamental_apply]
      exact mfderiv_fundamentalVectorField_zero_of_map_smul (hΦ.mdifferentiableAt (by simp))
        ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) p).mdifferentiableAt
          (by simp)) (fun g ↦ hΦG g p t) ξ
  · -- `d η = Φ_1^* σ - Φ_0^* σ`, by the homotopy formula read through the identity of `P`.
    have hdη := SmoothForm.mpullback_sub_eq_mextDeriv_homotopyOperator hσ hΦ contMDiff_id
      (ω₀ := SmoothForm.mpullback (fun p ↦ Φ (p, 0))
        (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ)
      (ω₁ := SmoothForm.mpullback (fun p ↦ Φ (p, 1))
        (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ)
      (by rw [SmoothForm.mpullback_id, LinearMap.id_apply])
      (by rw [SmoothForm.mpullback_id, LinearMap.id_apply])
    rw [SmoothForm.mpullback_id, LinearMap.id_apply] at hdη
    rw [← sub_eq_iff_eq_add']
    exact Subtype.ext (hdη.trans (mextDerivₗ_apply I' 1 η).symm)

/-- *The Duistermaat–Heckman variation in basic forms.* Let {lean}`σ` be a closed
{lean}`G`-invariant two-form on {lean}`M` with moment map {lean}`μ` for the fundamental vector
fields, let $`\Phi : P \times [0, 1] \to M` be a smooth {lean}`G`-equivariant homotopy along which
{lean}`μ` moves linearly from {lean}`c₀` to {lean}`c₁`, and let {lean}`α` be a {lean}`G`-invariant
one-form on {lean}`P` pairing every fundamental vector field $`\xi_P` with $`-(c_1 - c_0)(\xi)`.
Then $`\Phi_1^* \sigma = \Phi_0^* \sigma + d \alpha + d \beta` for a basic one-form $`\beta` on
{lean}`P`: one that is {lean}`G`-invariant and vanishes on every fundamental vector field. The
action of {lean}`G` on {lean}`P` need not be free or proper. -/
theorem exists_mpullback_eq_add_mextDerivₗ_add_mextDerivₗ
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ)
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t)) {α : SmoothForm I' P ℝ 1}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ p ξ, α.val p ![fundamentalVectorField I' ξ p] = -(c₁ - c₀) ξ) :
    ∃ β : SmoothForm I' P ℝ 1,
      (∀ g : G, SmoothForm.mpullback (fun p : P ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) β = β) ∧
      (∀ p (ξ : GroupLieAlgebra I G), β.val p ![fundamentalVectorField I' ξ p] = 0) ∧
      SmoothForm.mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ =
        SmoothForm.mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const))
          σ + mextDerivₗ I' 1 α + mextDerivₗ I' 1 β := by
  obtain ⟨η, hηinv, hη, hdη⟩ := h.exists_mpullback_eq_add_mextDerivₗ hσ hσinv hΦ hΦμ hΦG
  -- `β = η - α` takes the value `0` on the fundamental vector fields, and `d α + d β = d η`.
  refine ⟨η - α, fun g ↦ by rw [map_sub, hηinv, hαinv], fun p ξ ↦ ?_, ?_⟩
  · rw [Submodule.coe_sub, Pi.sub_apply, sub_apply, hη, hα, sub_self]
  · rw [hdη, map_sub, add_assoc, add_sub_cancel]

end IsMomentMap

end SmoothTwoForm

end TauCeti
