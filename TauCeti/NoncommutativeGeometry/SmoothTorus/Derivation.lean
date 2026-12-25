/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SmoothTorus.Basic
public import TauCeti.RingTheory.CyclicCohomology.Derivation
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivations of the smooth noncommutative torus and its cyclic cocycles

The gauge action of the two-torus on $`\mathcal{A}_{\theta}` multiplies the monomial $`U_1^m U_2^n`
by $`z_1^m z_2^n`. Its infinitesimal generators are the two basic derivations

$`\delta_1(U_1^m U_2^n) = 2\pi i m U_1^m U_2^n` and $`\delta_2(U_1^m U_2^n) = 2\pi i n U_1^m U_2^n`,

which play the role of the partial derivatives $`\partial/\partial x` and $`\partial/\partial y` on
the ordinary torus, the case $`\theta = 0`. More generally, every additive map
$`\mathcal{l} \colon \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}` gives a derivation
$`\delta_{\mathcal{l}}` of $`\mathcal{A}_{\theta}` multiplying the coefficient at $`x` by
$`\mathcal{l} x`: it preserves rapid decay because $`\mathcal{l}` grows linearly, and it obeys the
Leibniz rule because the twisted product of $`\mathcal{A}_{\theta}` is graded by
$`\mathbb{Z} \times \mathbb{Z}`. All these derivations commute, they kill the canonical trace
$`\tau`, and $`\delta_{\mathcal{l}}` is a star derivation when $`\mathcal{l}` takes purely imaginary
values. The basic derivations are $`\delta_1 = \delta_{\mathcal{l}}` for
$`\mathcal{l}(m, n) = 2\pi i m` and $`\delta_2 = \delta_{\mathcal{l}}` for
$`\mathcal{l}(m, n) = 2\pi i n`.

With the trace these give the cyclic cocycles of $`\mathcal{A}_{\theta}`

$`\psi_j (a_0, a_1) = \tau (a_0 \delta_j(a_1))` and
$`\varphi(a_0, a_1, a_2) = (2\pi i)^{-1} \tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))`

of degrees one and two, through the general construction {name}`TauCeti.traceDerivationCocycle` and
{name}`TauCeti.traceDerivationPairCocycle`. These are the odd and even classes in Connes'
computation of the periodic cyclic cohomology of $`\mathcal{A}_{\theta}`; Connes obtains $`\varphi`
as the character of the two-dimensional differential calculus of $`\mathcal{A}_{\theta}`, while here
it is built directly from the trace and the derivations. The factor $`(2\pi i)^{-1}` makes
$`\varphi` the noncommutative analogue of $`(2\pi i)^{-1} \int f_0 \, df_1 \wedge df_2`; on the
generators, $`\varphi(\operatorname{star}(U_1 U_2), U_1, U_2) = 2\pi i`.

## Main definitions

* {forward_lean}`TauCeti.SmoothNoncommutativeTorus.gaugeDerivation θ ℓ`: the derivation
  $`\delta_{\mathcal{l}}` of $`\mathcal{A}_{\theta}` multiplying the coefficient at $`x` by
  $`\mathcal{l} x`.
* {forward}`TauCeti.SmoothNoncommutativeTorus.derivation₁`,
  {forward}`TauCeti.SmoothNoncommutativeTorus.derivation₂`: the basic derivations $`\delta_1` and
  $`\delta_2`.
* {forward}`TauCeti.SmoothNoncommutativeTorus.oddCocycle₁`,
  {forward}`TauCeti.SmoothNoncommutativeTorus.oddCocycle₂`: the cyclic $`1`-cocycles
  $`\psi_j (a_0, a_1) = \tau (a_0 \delta_j(a_1))`.
* {forward}`TauCeti.SmoothNoncommutativeTorus.fundamentalCocycle`: the cyclic $`2`-cocycle
  $`\varphi`.

## Main statements

* {forward}`TauCeti.SmoothNoncommutativeTorus.trace_gaugeDerivation`:
  $`\tau \circ \delta_{\mathcal{l}} = 0`.
* {forward}`TauCeti.SmoothNoncommutativeTorus.gaugeDerivation_star`: $`\delta_{\mathcal{l}}`
  commutes with the involution when $`\mathcal{l}` is purely imaginary.
* {forward}`TauCeti.SmoothNoncommutativeTorus.commute_gaugeDerivation`,
  {forward}`TauCeti.SmoothNoncommutativeTorus.lie_gaugeDerivation`: the derivations
  $`\delta_{\mathcal{l}}` commute.
* {forward}`TauCeti.SmoothNoncommutativeTorus.derivation₁_U₁_zpow_mul_U₂_zpow` and
  {forward}`TauCeti.SmoothNoncommutativeTorus.derivation₂_U₁_zpow_mul_U₂_zpow`: the values of
  $`\delta_1` and $`\delta_2` on the ordered monomials.
* {forward}`TauCeti.SmoothNoncommutativeTorus.fundamentalCocycle_apply_single`: on monomials,
  $`\varphi` is $`2\pi i` times the determinant of the last two exponents times the trace of the
  product.

## References

* A. Connes, *C\*-algèbres et géométrie différentielle*, C. R. Acad. Sci. Paris Sér. A-B 290
  (1980), A599–A604.
* A. Connes, _Noncommutative Geometry_, Academic Press, 1994, Chapter III, §2.β, and Chapter IV,
  §6.
-/

public section

open Complex Real
open scoped ComplexConjugate

noncomputable section

namespace TauCeti

namespace SmoothNoncommutativeTorus

variable {θ : ℝ}

/-! ### Derivations along additive maps of the lattice -/

/-- The coefficients $`\mathcal{l}(x) \cdot a(x)` stay rapidly decreasing, because {lean}`ℓ` grows
linearly. -/
private theorem isRapidDecay_addMonoidHom_mul (ℓ : ℤ × ℤ →+ ℂ) (a : SmoothNoncommutativeTorus θ) :
    IsRapidDecay fun x ↦ ℓ x * a.coeff x :=
  a.isRapidDecay_coeff.mul_left_of_norm_le (f := fun x ↦ ℓ x) (n := 1) fun x ↦ by
    simpa using norm_addMonoidHom_apply_le_mul_weight ℓ x

/-- The linear map multiplying the coefficient at $`x` by $`\mathcal{l} x`. -/
private def gaugeDerivationLinearMap (ℓ : ℤ × ℤ →+ ℂ) :
    Module.End ℂ (SmoothNoncommutativeTorus θ) where
  toFun a := ⟨fun x ↦ ℓ x * a.coeff x, isRapidDecay_addMonoidHom_mul ℓ a⟩
  map_add' a b := by ext x; simp [mul_add]
  map_smul' c a := by ext x; simp [mul_left_comm]

private theorem coeff_gaugeDerivationLinearMap (ℓ : ℤ × ℤ →+ ℂ)
    (a : SmoothNoncommutativeTorus θ) (x : ℤ × ℤ) :
    (gaugeDerivationLinearMap ℓ a).coeff x = ℓ x * a.coeff x :=
  (rfl)

/-- Multiplication by {lean}`ℓ` obeys the Leibniz rule: the twisted convolution only combines
coefficients at $`y` and $`x - y` into the coefficient at $`x`, and
$`\mathcal{l} x = \mathcal{l} y + \mathcal{l} (x - y)`. -/
private theorem gaugeDerivationLinearMap_mul (ℓ : ℤ × ℤ →+ ℂ)
    (a b : SmoothNoncommutativeTorus θ) :
    gaugeDerivationLinearMap ℓ (a * b) =
      gaugeDerivationLinearMap ℓ a * b + a * gaugeDerivationLinearMap ℓ b := by
  ext x
  rw [coeff_add, Pi.add_apply, coeff_gaugeDerivationLinearMap, coeff_mul, coeff_mul, coeff_mul,
    ← (summable_mul_coeff _ _ x).tsum_add (summable_mul_coeff _ _ x), ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  simp only [coeff_gaugeDerivationLinearMap]
  rw [show ℓ x = ℓ y + ℓ (x - y) by rw [← map_add, add_sub_cancel]]
  ring

variable (θ) in
/-- The derivation $`\delta_{\mathcal{l}}` of $`\mathcal{A}_{\theta}` along an additive map
{lean}`ℓ : ℤ × ℤ →+ ℂ`: it multiplies the coefficient at $`x` by $`\mathcal{l} x`, so
$`\delta_{\mathcal{l}}(U_1^m U_2^n) = \mathcal{l}(m, n) U_1^m U_2^n`. For purely imaginary {lean}`ℓ`
it is the derivative at $`t = 0` of the gauge automorphisms multiplying the coefficient at $`x` by
$`\exp(t \mathcal{l} x)`. -/
def gaugeDerivation (ℓ : ℤ × ℤ →+ ℂ) : derivationLieAlgebra ℂ (SmoothNoncommutativeTorus θ) :=
  ⟨gaugeDerivationLinearMap ℓ, mem_derivationLieAlgebra.2 (gaugeDerivationLinearMap_mul ℓ)⟩

@[simp]
theorem coeff_gaugeDerivation (ℓ : ℤ × ℤ →+ ℂ) (a : SmoothNoncommutativeTorus θ) (x : ℤ × ℤ) :
    ((gaugeDerivation θ ℓ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a).coeff x =
      ℓ x * a.coeff x :=
  (rfl)

@[simp]
theorem gaugeDerivation_single (ℓ : ℤ × ℤ →+ ℂ) (x : ℤ × ℤ) (c : ℂ) :
    (gaugeDerivation θ ℓ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (single x c) =
      single x (ℓ x * c) := by
  ext y
  rcases eq_or_ne y x with rfl | hy
  · simp
  · simp [hy]

/-- The canonical trace is invariant under $`\delta_{\mathcal{l}}`:
$`\tau(\delta_{\mathcal{l}}(a)) = 0`. -/
theorem trace_gaugeDerivation (ℓ : ℤ × ℤ →+ ℂ) (a : SmoothNoncommutativeTorus θ) :
    trace θ ((gaugeDerivation θ ℓ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a) = 0 := by
  simp

/-- For purely imaginary {lean}`ℓ`, the derivation $`\delta_{\mathcal{l}}` is a star derivation. -/
@[simp]
theorem gaugeDerivation_star {ℓ : ℤ × ℤ →+ ℂ} (hℓ : ∀ x, conj (ℓ x) = -ℓ x)
    (a : SmoothNoncommutativeTorus θ) :
    (gaugeDerivation θ ℓ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (star a) =
      star ((gaugeDerivation θ ℓ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a) := by
  ext x
  simp only [coeff_gaugeDerivation, coeff_star, map_mul, map_neg, hℓ, neg_neg]
  ring

/-- Any two derivations $`\delta_{\mathcal{l}}` and $`\delta_{\mathcal{l}}'` commute. -/
theorem commute_gaugeDerivation (ℓ ℓ' : ℤ × ℤ →+ ℂ) :
    Commute (gaugeDerivation θ ℓ : Module.End ℂ (SmoothNoncommutativeTorus θ))
      (gaugeDerivation θ ℓ' : Module.End ℂ (SmoothNoncommutativeTorus θ)) := by
  refine LinearMap.ext fun a ↦ ?_
  ext x
  simp only [mul_apply_eq_comp, coeff_gaugeDerivation]
  ring

/-- The Lie bracket of any two derivations $`\delta_{\mathcal{l}}` and $`\delta_{\mathcal{l}}'`
vanishes: $`[\delta_{\mathcal{l}}, \delta_{\mathcal{l}}'] = 0`. -/
@[simp]
theorem lie_gaugeDerivation (ℓ ℓ' : ℤ × ℤ →+ ℂ) :
    ⁅gaugeDerivation θ ℓ, gaugeDerivation θ ℓ'⁆ = 0 :=
  Subtype.ext <| by
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, (commute_gaugeDerivation ℓ ℓ').eq,
      sub_self, ZeroMemClass.coe_zero]

/-- $`\delta_0 = 0`. -/
@[simp]
theorem gaugeDerivation_zero : gaugeDerivation θ 0 = 0 := by
  ext a x
  simp

/-- $`\delta_{\mathcal{l}}` is additive in {lean}`ℓ`:
$`\delta_{\mathcal{l} + \mathcal{l}'} = \delta_{\mathcal{l}} + \delta_{\mathcal{l}}'`. -/
theorem gaugeDerivation_add (ℓ ℓ' : ℤ × ℤ →+ ℂ) :
    gaugeDerivation θ (ℓ + ℓ') = gaugeDerivation θ ℓ + gaugeDerivation θ ℓ' := by
  ext a x
  simp [add_mul]

/-- $`\delta_{\mathcal{l}}` is homogeneous in {lean}`ℓ`:
$`\delta_{c \cdot \mathcal{l}} = c \cdot \delta_{\mathcal{l}}`. -/
theorem gaugeDerivation_smul (c : ℂ) (ℓ : ℤ × ℤ →+ ℂ) :
    gaugeDerivation θ (c • ℓ) = c • gaugeDerivation θ ℓ := by
  ext a x
  simp [mul_assoc]

/-! ### The two basic derivations -/

variable (θ) in
/-- The basic derivation $`\delta_1(U_1^m U_2^n) = 2\pi i m U_1^m U_2^n` of $`\mathcal{A}_{\theta}`,
the analogue of $`\partial/\partial x` on the ordinary torus. -/
def derivation₁ : derivationLieAlgebra ℂ (SmoothNoncommutativeTorus θ) :=
  gaugeDerivation θ ((2 * π * I) • (Int.castAddHom ℂ).comp (AddMonoidHom.fst ℤ ℤ))

variable (θ) in
/-- The basic derivation $`\delta_2(U_1^m U_2^n) = 2\pi i n U_1^m U_2^n` of $`\mathcal{A}_{\theta}`,
the analogue of $`\partial/\partial y` on the ordinary torus. -/
def derivation₂ : derivationLieAlgebra ℂ (SmoothNoncommutativeTorus θ) :=
  gaugeDerivation θ ((2 * π * I) • (Int.castAddHom ℂ).comp (AddMonoidHom.snd ℤ ℤ))

/-- The first coordinate derivation is the lattice derivation with weight $`2\pi i m`. -/
theorem derivation₁_def : derivation₁ θ =
    gaugeDerivation θ ((2 * π * I) • (Int.castAddHom ℂ).comp (AddMonoidHom.fst ℤ ℤ)) := (rfl)

/-- The second coordinate derivation is the lattice derivation with weight $`2\pi i n`. -/
theorem derivation₂_def : derivation₂ θ =
    gaugeDerivation θ ((2 * π * I) • (Int.castAddHom ℂ).comp (AddMonoidHom.snd ℤ ℤ)) := (rfl)

@[simp]
theorem coeff_derivation₁ (a : SmoothNoncommutativeTorus θ) (x : ℤ × ℤ) :
    ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a).coeff x =
      2 * π * I * x.1 * a.coeff x := by
  simp [derivation₁]

@[simp]
theorem coeff_derivation₂ (a : SmoothNoncommutativeTorus θ) (x : ℤ × ℤ) :
    ((derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a).coeff x =
      2 * π * I * x.2 * a.coeff x := by
  simp [derivation₂]

@[simp]
theorem derivation₁_single (x : ℤ × ℤ) (c : ℂ) :
    (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (single x c) =
      single x (2 * π * I * x.1 * c) := by
  simp [derivation₁]

@[simp]
theorem derivation₂_single (x : ℤ × ℤ) (c : ℂ) :
    (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (single x c) =
      single x (2 * π * I * x.2 * c) := by
  simp [derivation₂]

/-- $`\delta_1(U_1^m U_2^n) = 2\pi i m U_1^m U_2^n`. -/
theorem derivation₁_U₁_zpow_mul_U₂_zpow (m n : ℤ) :
    (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ))
        ((U₁ θ ^ m : unitary _) * (U₂ θ ^ n : unitary _)) =
      (2 * π * I * m) • ((U₁ θ ^ m : unitary _) * (U₂ θ ^ n : unitary _) :
        SmoothNoncommutativeTorus θ) := by
  rw [U₁_zpow_mul_U₂_zpow]
  simp

/-- $`\delta_2(U_1^m U_2^n) = 2\pi i n U_1^m U_2^n`. -/
theorem derivation₂_U₁_zpow_mul_U₂_zpow (m n : ℤ) :
    (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ))
        ((U₁ θ ^ m : unitary _) * (U₂ θ ^ n : unitary _)) =
      (2 * π * I * n) • ((U₁ θ ^ m : unitary _) * (U₂ θ ^ n : unitary _) :
        SmoothNoncommutativeTorus θ) := by
  rw [U₁_zpow_mul_U₂_zpow]
  simp

/-- $`\delta_1(U_1) = 2\pi i U_1`. -/
theorem derivation₁_U₁ :
    (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (U₁ θ) =
      (2 * π * I) • (U₁ θ : SmoothNoncommutativeTorus θ) := by
  simp

/-- $`\delta_1 U_2 = 0`. -/
theorem derivation₁_U₂ :
    (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (U₂ θ) = 0 := by
  simp

/-- $`\delta_2 U_1 = 0`. -/
theorem derivation₂_U₁ :
    (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (U₁ θ) = 0 := by
  simp

/-- $`\delta_2(U_2) = 2\pi i U_2`. -/
theorem derivation₂_U₂ :
    (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (U₂ θ) =
      (2 * π * I) • (U₂ θ : SmoothNoncommutativeTorus θ) := by
  simp

/-- The canonical trace is invariant under $`\delta_1`: $`\tau(\delta_1(a)) = 0`. -/
theorem trace_derivation₁ (a : SmoothNoncommutativeTorus θ) :
    trace θ ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a) = 0 :=
  trace_gaugeDerivation _ a

/-- The canonical trace is invariant under $`\delta_2`: $`\tau(\delta_2(a)) = 0`. -/
theorem trace_derivation₂ (a : SmoothNoncommutativeTorus θ) :
    trace θ ((derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a) = 0 :=
  trace_gaugeDerivation _ a

/-- $`\delta_1` is a star derivation:
$`\delta_1(\operatorname{star}(a)) = \operatorname{star}(\delta_1(a))`. -/
@[simp]
theorem derivation₁_star (a : SmoothNoncommutativeTorus θ) :
    (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (star a) =
      star ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a) :=
  gaugeDerivation_star (fun x ↦ by simp [map_ofNat]) a

/-- $`\delta_2` is a star derivation:
$`\delta_2(\operatorname{star}(a)) = \operatorname{star}(\delta_2(a))`. -/
@[simp]
theorem derivation₂_star (a : SmoothNoncommutativeTorus θ) :
    (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (star a) =
      star ((derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a) :=
  gaugeDerivation_star (fun x ↦ by simp [map_ofNat]) a

/-- The two basic derivations commute: $`\delta_1 \delta_2 = \delta_2 \delta_1`. -/
theorem commute_derivation₁_derivation₂ :
    Commute (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ))
      (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) :=
  commute_gaugeDerivation _ _

/-- The Lie bracket of the two basic derivations vanishes: $`[\delta_1, \delta_2] = 0`. -/
@[simp]
theorem lie_derivation₁_derivation₂ : ⁅derivation₁ θ, derivation₂ θ⁆ = 0 :=
  lie_gaugeDerivation _ _

/-! ### The odd cocycles $`\tau (a_0 \delta_j(a_1))` -/

variable (θ) in
/-- The cyclic $`1`-cocycle $`\psi_1 (a_0, a_1) = \tau (a_0 \delta_1(a_1))` of
$`\mathcal{A}_{\theta}`. -/
def oddCocycle₁ : cyclicCocycles ℂ (SmoothNoncommutativeTorus θ) ℂ 1 :=
  traceDerivationCocycle trace_mul_comm trace_derivation₁

variable (θ) in
/-- The cyclic $`1`-cocycle $`\psi_2 (a_0, a_1) = \tau (a_0 \delta_2(a_1))` of
$`\mathcal{A}_{\theta}`. -/
def oddCocycle₂ : cyclicCocycles ℂ (SmoothNoncommutativeTorus θ) ℂ 1 :=
  traceDerivationCocycle trace_mul_comm trace_derivation₂

@[simp]
theorem coe_oddCocycle₁ :
    ((oddCocycle₁ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ) =
      traceDerivationCochain (trace θ) (derivation₁ θ) :=
  coe_traceDerivationCocycle _ _

@[simp]
theorem coe_oddCocycle₂ :
    ((oddCocycle₂ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ) =
      traceDerivationCochain (trace θ) (derivation₂ θ) :=
  coe_traceDerivationCocycle _ _

/-- $`\psi_1(a_0, U_1) = 2\pi i \tau(a_0 U_1)`. -/
theorem oddCocycle₁_apply_U₁ (a₀ : SmoothNoncommutativeTorus θ) :
    ((oddCocycle₁ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ) ![a₀, U₁ θ] =
      2 * π * I * trace θ (a₀ * U₁ θ) := by
  rw [coe_oddCocycle₁, traceDerivationCochain_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, derivation₁_U₁, mul_smul_comm, map_smul,
    smul_eq_mul]

/-- $`\psi_1 (a_0, U_2) = 0`. -/
theorem oddCocycle₁_apply_U₂ (a₀ : SmoothNoncommutativeTorus θ) :
    ((oddCocycle₁ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus
          θ) ℂ) ![a₀, U₂ θ] = 0 := by
  simp

/-- $`\psi_2 (a_0, U_1) = 0`. -/
theorem oddCocycle₂_apply_U₁ (a₀ : SmoothNoncommutativeTorus θ) :
    ((oddCocycle₂ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus
          θ) ℂ) ![a₀, U₁ θ] = 0 := by
  simp

/-- $`\psi_2(a_0, U_2) = 2\pi i \tau(a_0 U_2)`. -/
theorem oddCocycle₂_apply_U₂ (a₀ : SmoothNoncommutativeTorus θ) :
    ((oddCocycle₂ θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 1) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ SmoothNoncommutativeTorus θ) ℂ) ![a₀, U₂ θ] =
      2 * π * I * trace θ (a₀ * U₂ θ) := by
  rw [coe_oddCocycle₂, traceDerivationCochain_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, derivation₂_U₂, mul_smul_comm, map_smul,
    smul_eq_mul]

/-! ### The fundamental cocycle -/

variable (θ) in
/-- The *fundamental cyclic $`2`-cocycle* of $`\mathcal{A}_{\theta}`,
$`\varphi(a_0, a_1, a_2) = (2\pi i)^{-1} \tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))`,
built from the canonical trace and the two basic derivations. -/
def fundamentalCocycle : cyclicCocycles ℂ (SmoothNoncommutativeTorus θ) ℂ 2 :=
  (2 * π * I)⁻¹ • traceDerivationPairCocycle trace_mul_comm trace_derivation₁ trace_derivation₂
    commute_derivation₁_derivation₂

/-- The defining formula
$`\varphi(a_0, a_1, a_2) = (2\pi i)^{-1} \tau(a_0 (\delta_1(a_1) \delta_2(a_2) - \delta_2(a_1) \delta_1(a_2)))`.
-/
@[simp]
theorem fundamentalCocycle_apply (a : Fin 3 → SmoothNoncommutativeTorus θ) :
    ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ) a =
      (2 * π * I)⁻¹ * trace θ (a 0 *
        ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (a 1) *
            (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (a 2) -
          (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (a 1) *
            (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (a 2))) := by
  simp [fundamentalCocycle]

/-- As a multilinear map, $`\varphi` is $`(2\pi i)^{-1}` times the cyclic cochain
{name}`TauCeti.traceDerivationPairCochain` of the canonical trace and the basic derivations. -/
theorem coe_fundamentalCocycle :
    ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ) =
      (2 * π * I)⁻¹ • traceDerivationPairCochain (trace θ) (derivation₁ θ) (derivation₂ θ) := by
  ext a
  simp

/-- On monomials,
$`\varphi(c_0 U^x, c_1 U^y, c_2 U^z) = 2\pi i (y_1 z_2 - y_2 z_1) \tau(c_0 U^x c_1 U^y c_2 U^z)`. -/
theorem fundamentalCocycle_apply_single (x y z : ℤ × ℤ) (c₀ c₁ c₂ : ℂ) :
    ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
        ![single x c₀, single y c₁, single z c₂] =
      2 * π * I * (y.1 * z.2 - y.2 * z.1) *
        trace θ (single x c₀ * single y c₁ * single z c₂) := by
  -- write the derivatives of the monomials as scalar multiples of the monomials
  have h₁ (w : ℤ × ℤ) (c : ℂ) :
      (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (single w c) =
        (2 * π * I * w.1) • single w c := by
    rw [derivation₁_single, smul_single]
  have h₂ (w : ℤ × ℤ) (c : ℂ) :
      (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (single w c) =
        (2 * π * I * w.2) • single w c := by
    rw [derivation₂_single, smul_single]
  simp only [fundamentalCocycle_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h₁, h₂, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← sub_smul, map_smul, smul_eq_mul, mul_assoc]
  field_simp

/-- The normalization of the fundamental cocycle:
$`\varphi(\operatorname{star}(U_1 U_2), U_1, U_2) = 2\pi i`. -/
theorem fundamentalCocycle_apply_star_U₁_mul_U₂ :
    ((fundamentalCocycle θ : cyclicCochains ℂ (SmoothNoncommutativeTorus θ) ℂ 2) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ SmoothNoncommutativeTorus θ) ℂ)
        ![star ((U₁ θ : SmoothNoncommutativeTorus θ) * U₂ θ), U₁ θ, U₂ θ] = 2 * π * I := by
  have hu : star ((U₁ θ : SmoothNoncommutativeTorus θ) * U₂ θ) * (U₁ θ * U₂ θ) = 1 :=
    Unitary.star_mul_self_of_mem (U₁ θ * U₂ θ).property
  simp only [fundamentalCocycle_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, derivation₁_U₁, derivation₁_U₂,
    derivation₂_U₁, derivation₂_U₂, mul_zero, sub_zero, smul_mul_assoc,
    mul_smul_comm, smul_smul, map_smul, smul_eq_mul, hu, trace_one]
  field_simp

end SmoothNoncommutativeTorus

end TauCeti
