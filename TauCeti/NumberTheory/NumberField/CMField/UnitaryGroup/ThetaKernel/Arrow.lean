/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
import scripts.DocRoles

set_option doc.verso true

/-!
# Arrows of a theta kernel: lifts of forms

Let $`\Theta = (\omega, \theta)` be a theta kernel for hermitian spaces $`S` and $`T`, with theta
lift $`L_{\varphi} y(h) = \int \theta(\omega(g, h) \varphi) \, y(g) \, d\nu(g)`
({name}`TauCeti.FramedHermitianSpace.ThetaKernel.lift`). A datum $`\varphi` is an _arrow_ from $`e`
to $`e'` if every form $`y` of type $`e` on $`S` has rapid decay and $`L_{\varphi} y` is (the
function of) a form of type $`e'` on $`T`. The lift by an arrow is then a linear map from forms of
type $`e` to forms of type $`e'`, and the transposition and adjointness of theta lifts hold for
forms of a type. On a subspace of arrows, the lift is bilinear in the datum and the form.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow`: $`\varphi` is an arrow from $`e` to
  $`e'`.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.formLift`: the lift
  $`y \mapsto L_{\varphi} y` by an arrow, as a linear map between spaces of forms of a type.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.formLiftLinear`: on a subspace $`M` of
  arrows, the bilinear map $`(\varphi, y) \mapsto L_{\varphi} y` from $`M` and forms of type $`e` to
  forms of type $`e'`.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.omega_ofFinite`,
  {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.toRepresentation_formLift`: over
  $`\Gamma_S \backslash G(s)`, $`\omega (k, k') \varphi` is an arrow for finite points $`k`, $`k'`,
  and right translation of $`L_{\varphi} y` by $`k'` is $`L_{\omega (k, k') \varphi}` of the right
  translate of $`y` by $`k`.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.toRepresentation_formLift_of_eq_smul`:
  if $`\omega (k, k') \varphi = c \cdot \varphi`, right translation of $`L_{\varphi} y` by $`k'`
  gives $`c` times the lift by $`\varphi` of the right translate of $`y` by $`k`.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.integral_mul_formLift_swap`: if
  $`\varphi` is also an arrow from $`\varepsilon'` to $`\varepsilon` for the kernel with the groups
  exchanged, $`\int z \cdot L_{\varphi} y = \int y \cdot L^t_{\varphi} z` for forms $`y` of type
  $`e` and $`z` of type $`\varepsilon'`.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsArrow.peterssonForm_formLift`: if moreover
  $`\varepsilon' = \operatorname{conj}(e')` and $`e = \operatorname{conj}(\varepsilon)`, then
  $`\langle L_{\varphi} y, x \rangle = \langle y, \operatorname{conj}(L^t_{\varphi}(\operatorname{conj}(x))) \rangle`
  for forms $`x` of type $`e'`: the adjoint of the lift is the descent.

## Attribution

Ported from [New.formLift][Lift-767], [New.IsArrow][Lift-773], [New.conjForm][Lift-780],
[New.IsArrow.coe\_formLift][Lift-927], [New.IsArrow.formRep\_formLift][Lift-933],
[New.IsArrow.integral\_mul\_formLift\_swap][Lift-950] and
[New.IsArrow.inner\_formLift\_adjoint][Lift-960] in [src/Lib/Weil/Lift.lean][Lift] of grh-lean at
[72fead1][grhlean-72fead1] (https://github.com/lsernau/grh-lean, Apache 2.0). Here the lift of forms
is defined for each arrow, rather than for all data through left inverses, and the measures are
parameters.

[Lift]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean
[Lift-767]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean#L767
[Lift-773]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean#L773
[Lift-780]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean#L780
[Lift-927]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean#L927
[Lift-933]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean#L933
[Lift-950]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean#L950
[Lift-960]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean#L960
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open MeasureTheory NumberField
open scoped ComplexConjugate

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}

/-! ### Arrows and the lift of forms -/

namespace ThetaKernel

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (Θ : ThetaKernel S T X)
  [MeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  (μs : Measure (infiniteAdelicUnitaryGroup E s)) (μt : Measure (infiniteAdelicUnitaryGroup E t))
  (e : infiniteAdelicUnitaryGroup E s → ℂ) (e' : infiniteAdelicUnitaryGroup E t → ℂ)

/-- The datum {lean}`φ` is an *arrow* from {lean}`e` to {lean}`e'` for the theta kernel {lean}`Θ`
and the measure {lean}`ν`: every form $`y` of type {lean}`e` on {lean}`S` has rapid decay, and its
lift $`L_{\varphi} y` is the function of a form of type {lean}`e'` on {lean}`T`. -/
def IsArrow (φ : X) : Prop :=
  ∀ y : (S.formsOfType μs e).toSubmodule, S.HasRapidDecay (y.val : adelicUnitaryGroup E s → ℂ) ∧
    ∃ z : (T.formsOfType μt e').toSubmodule,
      (z.val : adelicUnitaryGroup E t → ℂ) = Θ.lift ν φ y.val

variable {Θ ν μs μt e e'} {φ : X}

namespace IsArrow

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure ν]

/-- The theta lift by an arrow is additive on forms of type {lean}`e`. -/
private theorem lift_add (hφ : Θ.IsArrow ν μs μt e e' φ) (y y' : (S.formsOfType μs e).toSubmodule)
    (h : adelicUnitaryGroup E t) :
    Θ.lift ν φ (y + y').val h = Θ.lift ν φ y.val h + Θ.lift ν φ y'.val h := by
  rw [Submodule.coe_add, Submodule.coe_add, FunLike.coe_add]
  exact Θ.lift_add ν φ
    (Θ.integrable_theta_omega_mul ν (hφ y).left y.val.continuous.aestronglyMeasurable φ h)
    (Θ.integrable_theta_omega_mul ν (hφ y').left y'.val.continuous.aestronglyMeasurable φ h)

/-- *The lift of forms by an arrow* {lean}`φ` from {lean}`e` to {lean}`e'`: the linear map
$`y \mapsto L_{\varphi} y` from forms of type {lean}`e` on {lean}`S` to forms of type {lean}`e'` on
{lean}`T`. -/
def formLift (hφ : Θ.IsArrow ν μs μt e e' φ) :
    (S.formsOfType μs e).toSubmodule →ₗ[ℂ] (T.formsOfType μt e').toSubmodule where
  toFun y := (hφ y).right.choose
  map_add' y y' := Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ by
    simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
    rw [(hφ (y + y')).right.choose_spec, (hφ y).right.choose_spec,
      (hφ y').right.choose_spec, hφ.lift_add]
  map_smul' c y := Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ by
    simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [(hφ (c • y)).right.choose_spec, (hφ y).right.choose_spec, Submodule.coe_smul,
      Submodule.coe_smul, FunLike.coe_smul]
    exact Θ.lift_smul ν φ c _ h

/-- The function of the lift {lean}`hφ.formLift y` of a form by an arrow is the theta lift
$`L_{\varphi} y`. -/
@[simp]
theorem coe_formLift (hφ : Θ.IsArrow ν μs μt e e' φ) (y : (S.formsOfType μs e).toSubmodule) :
    ((hφ.formLift y).val : adelicUnitaryGroup E t → ℂ) = Θ.lift ν φ y.val :=
  (hφ y).right.choose_spec

/-- On a subspace consisting of arrows, the lift is bilinear in the datum and the form. -/
def formLiftLinear {M : Submodule ℂ X} (hM : ∀ φ : M, Θ.IsArrow ν μs μt e e' φ.val) :
    M →ₗ[ℂ] (S.formsOfType μs e).toSubmodule →ₗ[ℂ] (T.formsOfType μt e').toSubmodule where
  toFun φ := (hM φ).formLift
  map_add' φ ψ := by
    refine LinearMap.ext fun y ↦ Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ ?_
    simp only [LinearMap.add_apply, Submodule.coe_add, FunLike.coe_add, Pi.add_apply, coe_formLift]
    have hy := (hM φ y).left
    exact Θ.lift_add_datum ν
      (Θ.integrable_theta_omega_mul ν hy y.val.continuous.aestronglyMeasurable φ.val h)
      (Θ.integrable_theta_omega_mul ν hy y.val.continuous.aestronglyMeasurable ψ.val h)
  map_smul' c φ := by
    refine LinearMap.ext fun y ↦ Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ ?_
    simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, coe_formLift, lift_smul_datum]

@[simp]
theorem formLiftLinear_apply {M : Submodule ℂ X} (hM : ∀ φ : M, Θ.IsArrow ν μs μt e e' φ.val)
    (φ : M) : formLiftLinear hM φ = (hM φ).formLift := by rfl

end IsArrow

/-! ### Equivariance -/

section Equivariance

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] [MeasurableMul₂ (adelicUnitaryGroup E s)]
  [Countable S.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
  [μ.IsMulRightInvariant] [SMulInvariantMeasure S.rationalPoints (adelicUnitaryGroup E s) μ]
  [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]

omit [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)] in
/-- The lift by $`\omega (k, k') \varphi` of the right translate of {lean}`y` by a finite point
{lean}`k` is the right translate by {lean}`k'` of the lift of {lean}`y` by {lean}`φ`, over
$`\Gamma_S \backslash G(s)`. -/
theorem lift_omega_ofFinite (y : S.BoundedAutomorphicFunction) (k : finiteAdelicUnitaryGroup E ι)
    (k' : finiteAdelicUnitaryGroup E κ) (φ : X) (h : adelicUnitaryGroup E t) :
    Θ.lift (S.rationalPoints.cutoffMeasure μ)
        (Θ.ω (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E t k') φ)
        (S.boundedAutomorphicRepresentation k y) h =
      Θ.lift (S.rationalPoints.cutoffMeasure μ) φ y (h * adelicUnitaryGroup.ofFinite E t k') := by
  have hy : (S.boundedAutomorphicRepresentation k y : adelicUnitaryGroup E s → ℂ) =
      fun g ↦ y (g * adelicUnitaryGroup.ofFinite E s k) :=
    funext fun g ↦ boundedAutomorphicRepresentation_apply k y g
  rw [hy]
  exact Θ.lift_omega_comp_mul_right y.continuous.measurable (fun γ hγ g ↦ y.rationalPoint_mul hγ g)
    φ _ _ h

namespace IsArrow

/-- If {lean}`φ` is an arrow from {lean}`e` to {lean}`e'` over $`\Gamma_S \backslash G(s)`, then so
is $`\omega (k, k') \varphi` for finite points {lean}`k` and {lean}`k'`. -/
theorem omega_ofFinite (hφ : Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ)
    (k : finiteAdelicUnitaryGroup E ι) (k' : finiteAdelicUnitaryGroup E κ) :
    Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e'
      (Θ.ω (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E t k') φ) := by
  intro y
  refine ⟨(hφ y).left, ?_⟩
  -- `y` is the right translate by `k` of the form `y (· k⁻¹)` of type `e`.
  set Y := (S.formsOfType μs e).toRepresentation k⁻¹ y
  obtain ⟨z, hz⟩ := (hφ Y).right
  refine ⟨(T.formsOfType μt e').toRepresentation k' z, funext fun h ↦ ?_⟩
  have hY : S.boundedAutomorphicRepresentation k Y.val = y.val := by
    rw [Subrepresentation.coe_toRepresentation_apply, ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel, map_one, one_apply_eq_self]
  rw [Subrepresentation.coe_toRepresentation_apply, boundedAutomorphicRepresentation_apply, hz,
    ← lift_omega_ofFinite, hY]

/-- *Equivariance of the lift of forms.* For an arrow {lean}`φ` over $`\Gamma_S \backslash G(s)` and
finite points {lean}`k`, {lean}`k'`, the right translate by {lean}`k'` of $`L_{\varphi} y` is
$`L_{\omega (k, k') \varphi}` of the right translate of {lean}`y` by {lean}`k`. -/
theorem toRepresentation_formLift [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    (hφ : Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ)
    (k : finiteAdelicUnitaryGroup E ι) (k' : finiteAdelicUnitaryGroup E κ)
    (y : (S.formsOfType μs e).toSubmodule) :
    (T.formsOfType μt e').toRepresentation k' (hφ.formLift y) =
      (hφ.omega_ofFinite k k').formLift ((S.formsOfType μs e).toRepresentation k y) := by
  refine Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ ?_
  rw [Subrepresentation.coe_toRepresentation_apply, boundedAutomorphicRepresentation_apply,
    coe_formLift, coe_formLift, Subrepresentation.coe_toRepresentation_apply,
    lift_omega_ofFinite]

/-- If the finite pair acts on the datum by a scalar, translation of the lifted form
intertwines the two finite actions up to that scalar. -/
theorem toRepresentation_formLift_of_eq_smul [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    (hφ : Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ)
    (k : finiteAdelicUnitaryGroup E ι) (k' : finiteAdelicUnitaryGroup E κ)
    (c : ℂ) (hω : Θ.ω (adelicUnitaryGroup.ofFinite E s k, adelicUnitaryGroup.ofFinite E t k') φ =
      c • φ) (y : (S.formsOfType μs e).toSubmodule) :
    (T.formsOfType μt e').toRepresentation k' (hφ.formLift y) =
      c • hφ.formLift ((S.formsOfType μs e).toRepresentation k y) := by
  rw [hφ.toRepresentation_formLift k k' y]
  refine Subtype.ext <| BoundedAutomorphicFunction.ext fun h ↦ ?_
  simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_formLift]
  rw [hω, lift_smul_datum]

end IsArrow

end Equivariance

/-! ### Transposition and adjointness -/

namespace IsArrow

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure ν]
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  {ν' : Measure (adelicUnitaryGroup E t)} [IsFiniteMeasure ν']
  {ε : infiniteAdelicUnitaryGroup E s → ℂ} {ε' : infiniteAdelicUnitaryGroup E t → ℂ}

/-- *Transposition for forms.* If {lean}`φ` is an arrow from {lean}`e` to {lean}`e'` and, for the
kernel with the groups exchanged, an arrow from {lean}`ε'` to {lean}`ε`, then
$`\int z \cdot L_{\varphi} y \, d\nu' = \int y \cdot L^t_{\varphi} z \, d\nu` for forms {lean}`y` of
type {lean}`e` and {lean}`z` of type {lean}`ε'`. -/
theorem integral_mul_formLift_swap (hφ : Θ.IsArrow ν μs μt e e' φ)
    (hφ' : Θ.swap.IsArrow ν' μt μs ε' ε φ) (y : (S.formsOfType μs e).toSubmodule)
    (z : (T.formsOfType μt ε').toSubmodule) :
    ∫ h, z.val h * (hφ.formLift y).val h ∂ν' = ∫ g, y.val g * (hφ'.formLift z).val g ∂ν := by
  rw [hφ.coe_formLift, hφ'.coe_formLift]
  exact Θ.integral_mul_lift_eq_integral_mul_swap_lift ν ν' (hφ y).left
    y.val.continuous.aestronglyMeasurable (hφ' z).left z.val.continuous.aestronglyMeasurable φ

/-- *The adjoint of the lift of forms is the descent.* If {lean}`φ` is an arrow from {lean}`e` to
{lean}`e'` and, for the kernel with the groups exchanged, an arrow from {lean}`ε' = conj e'` to
{lean}`ε` with {lean}`e = conj ε`, then
$`\langle L_{\varphi} y, x \rangle = \langle y, \operatorname{conj}(L^t_{\varphi}(\operatorname{conj}(x))) \rangle`
for the Petersson products of {lean}`ν'` and {lean}`ν`, for forms {lean}`y` of type {lean}`e` and
{lean}`x` of type {lean}`e'`. -/
theorem peterssonForm_formLift (hφ : Θ.IsArrow ν μs μt e e' φ)
    (hφ' : Θ.swap.IsArrow ν' μt μs ε' ε φ) (hε' : ε' = star e') (he : e = star ε)
    (y : (S.formsOfType μs e).toSubmodule) (x : (T.formsOfType μt e').toSubmodule) :
    T.peterssonForm ν' (hφ.formLift y).val x.val =
      S.peterssonForm ν y.val (conjForm he (hφ'.formLift (conjForm hε' x))).val := by
  have hx : T.HasRapidDecay (x.val : adelicUnitaryGroup E t → ℂ) :=
    (hφ' (conjForm hε' x)).left.of_norm_le fun h ↦ by simp
  have hD : ((conjForm he (hφ'.formLift (conjForm hε' x))).val : adelicUnitaryGroup E s → ℂ) =
      fun g ↦ conj (Θ.swap.lift ν' φ (fun h ↦ conj (x.val h)) g) := by
    rw [coe_conjForm, hφ'.coe_formLift, coe_conjForm]
  rw [peterssonForm_apply, peterssonForm_apply, hφ.coe_formLift, hD,
    ← adelicUnitaryGroup.conj_petersson,
    Θ.petersson_lift ν ν' (hφ y).left y.val.continuous.aestronglyMeasurable hx
      x.val.continuous.aestronglyMeasurable φ,
    adelicUnitaryGroup.conj_petersson]

end IsArrow

end ThetaKernel

end TauCeti.FramedHermitianSpace
