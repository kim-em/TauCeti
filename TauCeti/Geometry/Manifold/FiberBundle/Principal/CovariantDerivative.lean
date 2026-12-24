/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
public import TauCeti.Geometry.Lie.Exponential.MaurerCartan
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Leibniz
import scripts.DocRoles

set_option doc.verso true

/-!
# Covariant derivatives of tensorial forms

Let $`A` be a connection form on a smooth principal $`G`-bundle $`P \to B`, with Lie algebra
$`\mathfrak{g}` and bracket $`\beta`. The covariant derivatives $`d_A \xi = d\xi + [A, \xi]` of a
$`\mathfrak{g}`-valued function ({name}`TauCeti.gaugeCovariantDeriv`) and
$`d_A b = db + [A \land b]` of a $`\mathfrak{g}`-valued one-form
({name}`TauCeti.gaugeCovariantExtDeriv`) are defined on the total space. This file shows that they
map tensorial forms of type {name}`TauCeti.Lie.Ad`
({name}`TauCeti.PrincipalBundle.IsAdTensorialForm`) to tensorial forms, so that they are the
covariant derivatives
$`\Omega^0(B; \operatorname{ad} P) \to \Omega^1(B; \operatorname{ad} P) \to \Omega^2(B; \operatorname{ad} P)`
of the adjoint bundle. For the trivial bundle these are the maps $`\xi \mapsto d_A \xi` and
$`b \mapsto d_A b` whose interplay with the Atiyah–Bott form gives the moment map equation of the
gauge action.

* *Brackets.* The paired wedge $`[\eta \land \eta']` of two tensorial forms by the bracket is
  tensorial ({forward}`TauCeti.PrincipalBundle.IsAdTensorialForm.wedgeWith`): it is horizontal, and
  $`\operatorname{Ad}(g^{-1})` preserves brackets.
* *Infinitesimal equivariance of functions.* A tensorial zero-form, an equivariant map
  $`\xi : P \to \mathfrak{g}`, $`\xi(x \cdot g) = \operatorname{Ad}(g^{-1}) \xi(x)`, satisfies
  $`d\xi(\zeta^\sharp) = -[\zeta, \xi]`
  ({forward}`TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`):
  along the integral curve $`u \mapsto x \cdot \exp(u \zeta)` of $`\zeta^\sharp` it is
  $`\operatorname{Ad}(\exp(-u \zeta)) \xi(x)`, whose velocity at $`0` is $`[-\zeta, \xi(x)]`.
* *The covariant derivative of functions.* Hence
  $`d_A \xi (\zeta^\sharp) = -[\zeta, \xi] + [A(\zeta^\sharp), \xi] = 0`, and $`d_A \xi` is
  equivariant because pullbacks and $`\operatorname{Ad}(g^{-1})` commute with covariant derivatives
  ({forward}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantDeriv`).
* *The covariant derivative of one-forms.* For a tensorial one-form $`b`, $`A + b` is a connection
  form and $`F_{A + b} = F_A + d_A b + \frac{1}{2} [b \land b]`
  ({name}`TauCeti.gaugeCurvature_add_smul`). The curvatures and $`[b \land b]` are tensorial, so
  $`d_A b` is
  ({forward}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantExtDeriv`).
* *The infinitesimal gauge action.* For a $`\mathfrak{g}`-valued function $`\xi` on the total space,
  the maps $`x \mapsto \exp(t \xi(x))` are gauge functions when $`\xi` is tensorial
  ({name}`TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`, applied to $`t \cdot \xi`). The
  map $`\Phi_t : x \mapsto x \cdot \exp(t \xi(x))`, a gauge transformation when $`\xi` is tensorial,
  pulls a connection form back to
  $`\Phi_t^* A = \operatorname{Ad}(\exp(-t \xi)) A + \exp(t \xi)^* \theta`, for the left
  Maurer–Cartan form $`\theta`. The first term has velocity $`-[\xi, A] = [A, \xi]` at $`t = 0` and
  the second the differential $`d\xi`
  ({name}`TauCeti.hasDerivAt_mpullback_mulInvariantExp_smul_leftMaurerCartanForm`), so
  $`\left.\frac{d}{dt}\right|_{t=0} \Phi_t^* A = d_A \xi`
  ({forward}`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul`). For the
  left action $`g \cdot A = \Phi_{g^{-1}}^* A` the generator of $`\xi` is therefore $`-d_A \xi`
  ({forward}`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul`), the
  generator of the curvature moment map in
  {module -checked}`TauCeti.Geometry.Symplectic.AtiyahBott.PrincipalBundle`.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.adBracket` hβ: the bracket $`[\eta \land \eta']` of tensorial
  forms.
* {forward}`TauCeti.PrincipalBundle.adCurvature` hβ hA: the curvature $`F_A` as a tensorial
  two-form.
* {forward}`TauCeti.PrincipalBundle.adCovariantDeriv` hβ hA,
  {forward}`TauCeti.PrincipalBundle.adCovariantExtDeriv` hβ hA: the covariant derivatives $`d_A` on
  tensorial zero- and one-forms.

## Main results

* {forward}`TauCeti.PrincipalBundle.IsAdTensorialForm.wedgeWith`: brackets of tensorial forms are
  tensorial.
* {forward}`TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`:
  $`d\xi(\zeta^\sharp) = -[\zeta, \xi]` for a tensorial zero-form $`\xi`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantDeriv`,
  {forward}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCovariantExtDeriv`: the
  covariant derivatives of tensorial zero- and one-forms are tensorial.
* {forward}`TauCeti.PrincipalBundle.adCurvature_mpullback_gaugeMap`: the curvature of $`\Phi_u^* A`
  is $`\Phi_u^* F_A`.
* {forward}`TauCeti.PrincipalBundle.adCurvature_add_smul`: the curvature along a line of
  connections, $`F_{A + t b} = F_A + t d_A b + (t^2 / 2) [b \land b]`.
* {forward}`TauCeti.PrincipalBundle.adPairing_adCovariantExtDeriv`: the covariant Leibniz rule
  $`\kappa(d_A b, \xi)_B = d \kappa(b, \xi)_B + \kappa(-d_A \xi \land b)_B` for the pairing on the
  base.
* {forward}`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul`,
  {forward}`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul`: the
  infinitesimal gauge action is $`d_A \xi` for the right action and $`-d_A \xi` for the left action.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §5 (the exterior covariant derivative of tensorial forms).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  {β : EG →L[ℝ] EG →L[ℝ] EG}

/-! ### The bracket of tensorial forms -/

section Bracket

variable [CompleteSpace EG]

namespace IsAdTensorialForm

variable {k l : ℕ} {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}
  {η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG l}

/-- *Brackets of tensorial forms are tensorial*: the paired wedge $`[\eta \land \eta']` of two
tensorial forms by the bracket of the Lie algebra is tensorial of type {name}`TauCeti.Lie.Ad`. -/
theorem wedgeWith (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η') :
    IsAdTensorialForm (SmoothForm.wedgeWith β η η') := by
  refine .of_mpullback_op_smul (fun x v i ξ ↦ ?_) fun g ↦ ?_
  · refine hη.wedgeWith_apply_eq_zero_of_mfderiv_proj_eq_zero β hη' _ (j := i) ?_
    rw [update_self]
    exact mfderiv_proj_rightFundamentalVectorField x ξ
  · rw [SmoothForm.mpullback_wedgeWith, hη.mpullback_op_smul, hη'.mpullback_op_smul,
      SmoothForm.mapCoeff_wedgeWith β β _ _ _
        (Lie.adjointContinuousLinearMap_apply_of_eq_lie hβ g⁻¹)]

end IsAdTensorialForm

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {k l : ℕ}

/-- The *bracket of tensorial forms* $`(\eta, \eta') \mapsto [\eta \land \eta']`, the paired wedge
by the bracket of the Lie algebra, as a bilinear map of the spaces of tensorial forms. -/
def adBracket :
    adTensorialForms G P IB IG k →ₗ[ℝ] adTensorialForms G P IB IG l →ₗ[ℝ]
      adTensorialForms G P IB IG (k + l) :=
  LinearMap.mk₂ ℝ (fun η η' ↦ ⟨SmoothForm.wedgeWith β (η : SmoothForm _ _ EG k) η',
      mem_adTensorialForms.2 ((mem_adTensorialForms.1 η.property).wedgeWith hβ
        (mem_adTensorialForms.1 η'.property))⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_smul _ _ _))

@[simp]
theorem coe_adBracket (η : adTensorialForms G P IB IG k) (η' : adTensorialForms G P IB IG l) :
    (adBracket hβ η η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (k + l)) =
      SmoothForm.wedgeWith β (η : SmoothForm _ _ EG k) η' :=
  (rfl)

end Bracket

variable [FiniteDimensional ℝ EG]

namespace IsAdTensorialForm

variable [IB.Boundaryless] [IG.Boundaryless]

omit [IB.Boundaryless] in
/-- *Infinitesimal equivariance of a tensorial zero-form.* An equivariant map
$`\xi : P \to \mathfrak{g}`, $`\xi(x \cdot g) = \operatorname{Ad}(g^{-1}) \xi(x)`, has derivative
$`d\xi(\zeta^\sharp) = -[\zeta, \xi]` along the fundamental vector field of {lean}`ζ`: along the
integral curve $`u \mapsto x \cdot \exp(u \zeta)` it is $`\operatorname{Ad}(\exp(-u \zeta)) \xi(x)`.
-/
theorem mextDeriv_apply_rightFundamentalVectorField
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ)
    (x : ManifoldTotalSpace G P) (ζ : GroupLieAlgebra IG G) :
    mextDeriv ξ.val x ![rightFundamentalVectorField (IB.prod IG) ζ x] = -β ζ (ξ.val x 0) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  rw [← mextDerivₗ_apply (I := IB.prod IG) 0 ξ, mextDerivₗ_zero_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  set f : ManifoldTotalSpace G P → EG := fun y ↦ ξ.val y 0 with hf
  -- The orbit `γ : u ↦ x · exp(u ζ)` is an integral curve of `ζ♯` through `x`.
  set γ : ℝ → ManifoldTotalSpace G P := fun u ↦ op (mulInvariantExp (u • ζ)) • x with hγdef
  have hγ0 : γ 0 = x := by simp [hγdef]
  have hγ : HasMFDerivAt 𝓘(ℝ) (IB.prod IG) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (rightFundamentalVectorField (IB.prod IG) ζ (γ 0))) :=
    isMIntegralCurve_op_mulInvariantExp_smul (IB := IB) ζ x 0
  have hcomp := ((SmoothForm.contMDiff_apply_zero ξ (γ 0)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (0 : ℝ) hγ
  have h₁ : HasDerivAt (f ∘ γ) (mfderiv (IB.prod IG) 𝓘(ℝ, EG) f (γ 0)
      (rightFundamentalVectorField (IB.prod IG) ζ (γ 0)) : EG) 0 := by
    refine hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1 hcomp).congr_fderiv ?_)
    refine ContinuousLinearMap.ext_ring ?_
    -- Both sides are `df (1 • ζ♯) = 1 • df ζ♯`, read through the tangent spaces of `ℝ` and `EG`.
    exact (congrArg (mfderiv (IB.prod IG) 𝓘(ℝ, EG) f (γ 0)) (one_smul ℝ _)).trans
      (one_smul ℝ _).symm
  rw [hγ0] at h₁
  -- Along the orbit, `ξ` is `Ad(exp(-u ζ)) ξ(x)`, with velocity `[-ζ, ξ(x)]` at `u = 0`.
  have hfγ : f ∘ γ = fun u ↦
      Lie.tangentAd (I := IG) (mulInvariantExp (I := IG) (G := G) (u • -ζ)) (f x) := by
    funext u
    have h := hξ.apply_op_smul_zero (mulInvariantExp (u • ζ)) x
    simp only [comp_apply, hγdef, hf]
    rw [h, smul_neg, mulInvariantExp_neg]
    exact (Lie.tangentAd_apply _ _).symm
  rw [hfγ] at h₁
  exact (h₁.unique (Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) (G := G)
    (-ζ) (f x))).trans ((LieAlgebra.ad_apply ℝ (GroupLieAlgebra IG G) _ _).trans
      ((neg_lie _ _).trans (congrArg Neg.neg (hβ _ _).symm)))

end IsAdTensorialForm

namespace IsConnectionForm

variable [IB.Boundaryless] [IG.Boundaryless]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

omit [IB.Boundaryless] in
/-- *The covariant derivative of a tensorial zero-form is tensorial*: for a connection form
{lean}`A` and an equivariant map $`\xi : P \to \mathfrak{g}`, the one-form
$`d_A \xi = d\xi + [A, \xi]` vanishes on vertical vectors, since
$`d\xi(\zeta^\sharp) = -[\zeta, \xi]` and $`A(\zeta^\sharp) = \zeta`, and it is equivariant. -/
theorem isAdTensorialForm_gaugeCovariantDeriv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ) :
    IsAdTensorialForm (gaugeCovariantDeriv β A ξ) := by
  refine .of_mpullback_op_smul (fun x v i ζ ↦ ?_) fun g ↦ ?_
  · rw [show update v i (rightFundamentalVectorField (IB.prod IG) ζ x) =
        ![rightFundamentalVectorField (IB.prod IG) ζ x] from
      funext fun j ↦ by rw [Subsingleton.elim j i, update_self, Subsingleton.elim i 0,
        Matrix.cons_val_zero],
      gaugeCovariantDeriv_val, hξ.mextDeriv_apply_rightFundamentalVectorField hβ,
      hA.apply_rightFundamentalVectorField, neg_add_cancel]
  · rw [mpullback_gaugeCovariantDeriv, hA.mpullback_op_smul, hξ.mpullback_op_smul,
      mapCoeff_gaugeCovariantDeriv β β _ (Lie.adjointContinuousLinearMap_apply_of_eq_lie hβ g⁻¹)]

/-- *The covariant derivative of a tensorial one-form is tensorial*: for a connection form {lean}`A`
and a tensorial one-form {lean}`b`, $`d_A b = F_{A + b} - F_A - \frac{1}{2} [b \land b]` is a
combination of tensorial two-forms. -/
theorem isAdTensorialForm_gaugeCovariantExtDeriv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    {b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hb : IsAdTensorialForm b) :
    IsAdTensorialForm (gaugeCovariantExtDeriv β A b) := by
  have h := gaugeCurvature_add_smul β (Lie.skew_of_eq_lie hβ) A b 1
  rw [one_smul, one_smul] at h
  have hd : gaugeCovariantExtDeriv β A b = gaugeCurvature β (A + b) - gaugeCurvature β A -
      (1 ^ 2 / 2 : ℝ) • SmoothForm.wedgeWith β b b := by
    rw [h]
    abel
  rw [hd]
  exact ((((hA.add_isAdTensorialForm hb).isAdTensorialForm_gaugeCurvature hβ).sub
    (hA.isAdTensorialForm_gaugeCurvature hβ)).sub ((hb.wedgeWith hβ hb).smul _))

end IsConnectionForm

/-! ### The covariant derivatives on tensorial forms -/

section Bundled

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

variable [IB.Boundaryless] [IG.Boundaryless]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

omit [IB.Boundaryless] in
/-- The *covariant derivative* $`\xi \mapsto d_A \xi` of a connection form {lean}`A` on tensorial
zero-forms, the sections of the adjoint bundle. -/
def adCovariantDeriv (hA : IsConnectionForm A) :
    adTensorialForms G P IB IG 0 →ₗ[ℝ] adTensorialForms G P IB IG 1 :=
  (gaugeCovariantDeriv β A).restrict fun _ hξ ↦ mem_adTensorialForms.2
    (hA.isAdTensorialForm_gaugeCovariantDeriv hβ (mem_adTensorialForms.1 hξ))

omit [IB.Boundaryless] in
@[simp]
theorem coe_adCovariantDeriv (hA : IsConnectionForm A) (ξ : adTensorialForms G P IB IG 0) :
    (adCovariantDeriv hβ hA ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) =
      gaugeCovariantDeriv β A ξ :=
  (rfl)

omit [IB.Boundaryless] in
/-- A section of the adjoint bundle lies in
$`H^0_A(\operatorname{ad} P) = \ker (d_A : \Omega^0(B; \operatorname{ad} P) \to \Omega^1(B; \operatorname{ad} P))`
exactly when $`d_A \xi = 0` as a form on the total space. -/
theorem mem_ker_adCovariantDeriv_iff (hA : IsConnectionForm A) {ξ : adTensorialForms G P IB IG 0} :
    ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA) ↔ gaugeCovariantDeriv β A ξ = 0 := by
  rw [LinearMap.mem_ker, ← coe_adCovariantDeriv hβ hA]
  exact ZeroMemClass.coe_eq_zero.symm

/-- The *curvature* $`F_A` of a connection form {lean}`A`, as a tensorial two-form
({name}`TauCeti.PrincipalBundle.IsConnectionForm.isAdTensorialForm_gaugeCurvature`). -/
def adCurvature (hA : IsConnectionForm A) : adTensorialForms G P IB IG 2 :=
  ⟨gaugeCurvature β A, mem_adTensorialForms.2 (hA.isAdTensorialForm_gaugeCurvature hβ)⟩

@[simp]
theorem coe_adCurvature (hA : IsConnectionForm A) :
    (adCurvature hβ hA : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
      gaugeCurvature β A :=
  (rfl)

/-- *The curvature under the gauge action*: the curvature of $`\Phi_u^* A` is $`\Phi_u^* F_A`. -/
@[simp]
theorem adCurvature_mpullback_gaugeMap (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) :
    adCurvature hβ (hA.mpullback_gaugeMap u.property) = gaugePullback u (adCurvature hβ hA) :=
  Subtype.ext <| by
    rw [coe_adCurvature, coe_gaugePullback, coe_adCurvature]
    exact (mpullback_gaugeCurvature β _ _ A).symm

/-- The *covariant exterior derivative* $`b \mapsto d_A b` of a connection form {lean}`A` on
tensorial one-forms. -/
def adCovariantExtDeriv (hA : IsConnectionForm A) :
    adTensorialForms G P IB IG 1 →ₗ[ℝ] adTensorialForms G P IB IG 2 :=
  (gaugeCovariantExtDeriv β A).restrict fun _ hb ↦ mem_adTensorialForms.2
    (hA.isAdTensorialForm_gaugeCovariantExtDeriv hβ (mem_adTensorialForms.1 hb))

@[simp]
theorem coe_adCovariantExtDeriv (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1) :
    (adCovariantExtDeriv hβ hA b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2) =
      gaugeCovariantExtDeriv β A b :=
  (rfl)

/-- *The curvature along a line of connections*, as tensorial two-forms:
$`F_{A + t b} = F_A + t d_A b + (t^2 / 2) [b \land b]`. -/
theorem adCurvature_add_smul (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1)
    (t : ℝ) :
    adCurvature hβ (hA.add_isAdTensorialForm ((mem_adTensorialForms.1 b.property).smul t)) =
      adCurvature hβ hA + t • adCovariantExtDeriv hβ hA b + (t ^ 2 / 2) • adBracket hβ b b := by
  refine Subtype.ext ?_
  rw [coe_adCurvature, Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul, coe_adCurvature, coe_adCovariantExtDeriv, coe_adBracket]
  exact gaugeCurvature_add_smul β (Lie.skew_of_eq_lie hβ) A b t

/-- *The covariant Leibniz rule on the base*: for a symmetric bilinear form {lean}`κ` invariant
under the adjoint action, $`\kappa(d_A b, \xi)_B = d \kappa(b, \xi)_B + \kappa(-d_A \xi \land b)_B`,
the descent of the covariant Leibniz rule {name}`TauCeti.wedgeWith_gaugeCovariantExtDeriv` on the
total space. -/
theorem adPairing_adCovariantExtDeriv {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
    (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
      (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
    (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) (ξ : adTensorialForms G P IB IG 0) :
    adPairing κ hκ (adCovariantExtDeriv hβ hA b) ξ =
      mextDerivₗ IB 1 (adPairing κ hκ b ξ) + adPairing κ hκ (-adCovariantDeriv hβ hA ξ) b := by
  -- The infinitesimal invariance `κ([u, v], w) = κ(u, [v, w])` of `κ`.
  have hκβ (u v w : GroupLieAlgebra IG G) : κ (β u v) w = κ u (β v w) := by
    rw [hβ, hβ]
    exact Lie.apply_lie_apply_of_adjoint_invariant (b := κ) hκ u v w
  -- The pullbacks of the pairings on the base are the paired wedges on the total space.
  have hb := mpullback_proj_adPairing (hκ := hκ) (η := b) (η' := ξ)
  have hξ : SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (adPairing κ hκ (-adCovariantDeriv hβ hA ξ) b) =
      SmoothForm.wedgeWith κ (-gaugeCovariantDeriv β A ξ) (b : SmoothForm _ _ EG 1) := by
    rw [mpullback_proj_adPairing, Submodule.coe_neg, coe_adCovariantDeriv]
  refine (eq_adPairing_iff.2 ?_).symm
  rw [map_add, ← SmoothForm.mextDerivₗ_mpullback, hb, hξ, coe_adCovariantExtDeriv]
  exact (wedgeWith_gaugeCovariantExtDeriv β κ hκs hκβ (Lie.skew_of_eq_lie hβ) A b ξ).symm

end Bundled

/-! ### The infinitesimal gauge action -/

section Infinitesimal

variable [IB.Boundaryless] [IG.Boundaryless] [T2Space G]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

omit [IB.Boundaryless] in
/-- *The infinitesimal gauge action is the covariant derivative.* For a connection form {lean}`A`
and a smooth $`\mathfrak{g}`-valued function {lean}`ξ` on the total space, the maps
$`\Phi_t : x \mapsto x \cdot \exp(t \xi(x))` move {lean}`A` with velocity
$`d_A \xi = d\xi + [A, \xi]` at $`t = 0`:
$`\left.\frac{d}{dt}\right|_{t=0} (\Phi_t^* A)(v) = (d_A \xi)(v)`. When {lean}`ξ` is tensorial, the
$`\Phi_t` are gauge transformations ({name}`TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`,
applied to $`t \cdot \xi`). -/
theorem hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    HasDerivAt (fun t : ℝ ↦ (SmoothForm.mpullback
        (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val y 0 : GroupLieAlgebra IG G))
        (contMDiff_gaugeMap (t • ξ).contMDiff_apply_zero.mulInvariantExp) A).val
          x ![v])
      ((gaugeCovariantDeriv β A ξ).val x ![v]) 0 := by
  set X : GroupLieAlgebra IG G := ξ.val x 0
  set w : GroupLieAlgebra IG G := A.val x ![v]
  -- `Φ_t^* A = Ad(exp(t ξ)⁻¹) A + exp(t ξ)^* θ`, for the left Maurer–Cartan form `θ`.
  have hsplit (t : ℝ) := hA.mpullback_gaugeMap_apply_sub_mpullback_apply
    ((t • ξ).contMDiff_apply_zero.mulInvariantExp (G := G)) x v
  -- The adjoint term has velocity `ad(-X) w = [w, X]`.
  -- The values are read in the model space `EG` of the Lie algebra, as in `hsplit`.
  have had : HasDerivAt (fun t : ℝ ↦ show EG from Lie.adjointContinuousLinearMap (I := IG)
      (mulInvariantExp (I := IG) (G := G) (t • X))⁻¹ w) (β w X) 0 := by
    have h := Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) (G := G) (-X) w
    simp only [smul_neg, mulInvariantExp_neg, Lie.tangentAd_apply] at h
    exact h.congr_deriv ((LieAlgebra.ad_apply ℝ (GroupLieAlgebra IG G) _ _).trans
      ((neg_lie _ _).trans ((lie_skew _ _).trans (hβ _ _).symm)))
  -- The Maurer–Cartan term has velocity `dξ`.
  have hmc := hasDerivAt_mpullback_mulInvariantExp_smul_leftMaurerCartanForm (I := IG) (G := G)
    ξ.contMDiff_apply_zero x v
  refine ((had.add hmc).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun t ↦ sub_eq_iff_eq_add.1 (hsplit t))
  rw [gaugeCovariantDeriv_val, ← mextDerivₗ_apply (I := IB.prod IG) 0 ξ, mextDerivₗ_zero_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact add_comm _ _

omit [IB.Boundaryless] in
/-- *The infinitesimal generator of the left gauge action* is $`\xi_A = -d_A \xi`. With the left
convention $`g \cdot A = \Phi_{g^{-1}}^* A`, the maps $`g_t = \exp(t \xi)` move a connection form
{lean}`A` with velocity $`-d_A \xi` at $`t = 0`:
$`\left.\frac{d}{dt}\right|_{t=0} (\Phi_{g_t^{-1}}^* A)(v) = -(d_A \xi)(v)`. When {lean}`ξ` is
tensorial, the $`g_t` are gauge functions
({name}`TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`, applied to $`t \cdot \xi`). -/
theorem hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    HasDerivAt (fun t : ℝ ↦ (SmoothForm.mpullback
        (gaugeMap fun y ↦ (mulInvariantExp (I := IG) (G := G)
          (t • ξ.val y 0 : GroupLieAlgebra IG G))⁻¹)
        (contMDiff_gaugeMap (t • ξ).contMDiff_apply_zero.mulInvariantExp.inv) A).val
          x ![v])
      (-(gaugeCovariantDeriv β A ξ).val x ![v]) 0 := by
  have h := hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul hβ hA (-ξ) x v
  rw [map_neg] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
  refine congrArg (fun φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 ↦ φ.val x ![v])
    (SmoothForm.mpullback_congr _ _ (congrArg gaugeMap (funext fun y ↦ ?_)) A)
  -- `exp(t X)⁻¹ = exp(t (-X))`, stated in the Lie algebra rather than in the fibres of the trivial
  -- bundle where the values of `ξ` live.
  have key : ∀ X : GroupLieAlgebra IG G,
      (mulInvariantExp (I := IG) (G := G) (t • X))⁻¹ = mulInvariantExp (t • -X) := fun X ↦ by
    rw [smul_neg, mulInvariantExp_neg]
  exact key _

end Infinitesimal

end TauCeti.PrincipalBundle
