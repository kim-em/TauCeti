/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LeftIdeal
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.RingTheory.LaurentSeries.Derivative
public import Mathlib.Algebra.Lie.Derivation.BaseChange
-- Private: the dual numbers appear only in the construction below, never in a statement.
import Mathlib.Algebra.DualNumber
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector fields and the degree derivation on currents and level enveloping algebras

A Laurent series $`h` defines the vector field $`h \frac{d}{dt}`, which acts on the formal currents
$`L((t)) = R((X)) \otimes_R L` of a Lie algebra $`L` by differentiating the scalar factor,
$`f \otimes x \mapsto h f' \otimes x`. This is a derivation of the current Lie algebra
({forward}`TauCeti.CurrentAlgebra.vectorFieldDerivation`). It is skew for the residue pairing of
every bilinear form,
$`\operatorname{Res}(\delta u \, dv) + \operatorname{Res}(u \, d(\delta v)) = 0`, because
$`\operatorname{Res}(h f' \, dg) + \operatorname{Res}(f \, d(h g'))` is the residue of the exact
differential $`d(f h g')`. Hence it lifts to a derivation of the residue central extension
$`\hat{g} = L((t)) \oplus R K` acting by $`h \frac{d}{dt}` on currents and killing $`K`
({forward}`TauCeti.CurrentAlgebra.vectorFieldExtensionDerivation`), and to a derivation of the level
enveloping algebra $`U(\hat{g}) / (\iota K - a)` acting by $`h \frac{d}{dt}` on the current
generators ({forward}`TauCeti.CurrentAlgebra.vectorFieldEnvelopingDerivation`), at every central
value $`a`, including $`a = 0`. This lift is unique, since a derivation of
$`U(\hat{g}) / (\iota K - a)` is determined by its values on the current generators
({name}`LieAlgebra.ofTwoCocycle.derivation_ext_envelopingι`).

If $`h` has order at least $`P`, the vector field $`h \frac{d}{dt}` sends currents of order at least
$`N` to currents of order at least $`P + N - 1`. So when $`h` has positive order it preserves each
order submodule $`a_N` and each left ideal $`I_N = U \cdot \iota(a_N)`
({forward}`TauCeti.CurrentAlgebra.vectorFieldEnvelopingDerivation_mem_orderLeftIdeal`). When $`h`
has order at least $`0`, that is $`h \in R[[t]]`, it preserves the power-series currents
$`a_0 = L[[t]]`, since the derivative of a power series is a power series, and hence the left ideal
$`I_0` ({forward}`TauCeti.CurrentAlgebra.vectorFieldEnvelopingDerivation_mem_orderLeftIdeal_zero`).
The lifts satisfy the commutator relations of vector fields,
$`[\delta_{h_1}, \delta_{h_2}] = \delta_{h_1 h_2' - h_2 h_1'}`
({forward}`TauCeti.CurrentAlgebra.lie_vectorFieldEnvelopingDerivation`). The lifts commute with the
level comparison {name}`TauCeti.CurrentAlgebra.levelEnvelopingEquiv` between
$`U(\hat{g}_\Psi) / (\iota K - 1)` and $`U(\hat{g}_\Phi) / (\iota K - k)` for
$`\Psi = k \cdot \Phi`, for every $`k`, including $`k = 0`
({forward}`TauCeti.CurrentAlgebra.levelEnvelopingEquiv_vectorFieldEnvelopingDerivation`).

The main example is the *degree derivation* $`d = t \frac{d}{dt}`, the vector field of $`h = t`. It
multiplies the coefficient of $`t^n` by $`n`, so on modes $`x_n = t^n \otimes x` it acts by
$`[d, x_n] = n x_n`
({forward}`TauCeti.CurrentAlgebra.vectorFieldDerivation_single_one_single_tmul`). Since $`t` has
order one, $`d` preserves every $`I_N`. The vector field $`h = 1` is the translation
$`\frac{d}{dt}`, which lowers orders by one: $`\frac{d}{dt}` sends $`x_n` to $`n x_{n - 1}`
({forward}`TauCeti.CurrentAlgebra.vectorFieldDerivation_one_single_tmul`).

The current derivation is Mathlib's {name}`Lie.Derivation.ofDerivation` of the derivation
$`h \frac{d}{dt}` of $`R((X))`, written as $`h t^{-1}` times the Euler operator
{name}`HahnSeries.weightDerivation` of the integer cast. This is a derivation for the
coefficientwise algebra structure {name}`HahnSeries.instAlgebra` used by the currents, which is not
definitionally the algebra structure for which {name}`TauCeti.laurentSeriesDerivation` is a
derivation. The lift to the enveloping algebra applies the universal property
{name}`TauCeti.CurrentAlgebra.liftOfCurrents` to $`u \mapsto \iota u + \varepsilon \iota(h u')` with
values in the dual numbers, as in
{name (scope := "TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic")}`TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation`.

## Main definitions

* {forward}`TauCeti.CurrentAlgebra.vectorFieldDerivation`: the derivation $`h \frac{d}{dt}` of
  formal currents.
* {forward}`TauCeti.CurrentAlgebra.vectorFieldExtensionDerivation`: its lift to the residue central
  extension, killing $`K`.
* {forward}`TauCeti.CurrentAlgebra.vectorFieldEnvelopingDerivation`: its lift to
  $`U(\hat{g}) / (\iota K - a)`.

## Main results

* {forward}`TauCeti.CurrentAlgebra.residuePairing_vectorFieldDerivation_add`: vector fields are skew
  for the residue pairing.
* {forward}`TauCeti.CurrentAlgebra.residuePairing_eq_residueProductPairing`: the residue pairing is
  the residue product pairing against the derivative $`\frac{d}{dt}`.
* {forward}`TauCeti.CurrentAlgebra.vectorFieldEnvelopingDerivation_envelopingι`: the lift acts by
  $`h \frac{d}{dt}` on the current generators.
* {forward}`TauCeti.CurrentAlgebra.lie_vectorFieldDerivation` and
  {forward}`TauCeti.CurrentAlgebra.lie_vectorFieldEnvelopingDerivation`: the commutator of the
  vector fields of $`h_1` and $`h_2` is the vector field of $`h_1 h_2' - h_2 h_1'`.
* {forward}`TauCeti.CurrentAlgebra.vectorFieldEnvelopingDerivation_mem_orderLeftIdeal`: vector
  fields of positive order preserve each $`I_N`.
* {forward}`TauCeti.CurrentAlgebra.vectorFieldEnvelopingDerivation_mem_orderLeftIdeal_zero`: vector
  fields of order at least $`0` preserve $`I_0`.
* {forward}`TauCeti.CurrentAlgebra.levelEnvelopingEquiv_vectorFieldEnvelopingDerivation`: the lifts
  commute with the level comparison.
* {forward}`TauCeti.CurrentAlgebra.coeff_vectorFieldDerivation_single_one`: the degree derivation
  multiplies the coefficient of $`t^n` by $`n`.

## References

* V. G. Kac, _Infinite-Dimensional Lie Algebras_, 3rd ed., Chapter 7, for the derivation
  $`t \frac{d}{dt}` of the affine algebra and the extended affine algebra it defines.
* E. Frenkel, _Langlands Correspondence for Loop Groups_, for the action of the Lie algebra of
  vector fields $`\operatorname{Der} K` on the affine Kac--Moody algebra and its enveloping
  algebras.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries
open HahnSeries LieAlgebra LieModule.Cohomology TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι ι_ofProd envelopingι_mul_sub_mul
  algHom_ext_envelopingι derivation_ext_envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

-- Mathlib does not register the Lie ring of an associative ring as a global instance; the
-- commutators in the dual numbers over an enveloping algebra are written with it.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "C" => currentAlgebra R L

/-! ### Vector fields on formal currents -/

section Currents

variable (R L) in
/-- *The vector field $`h \frac{d}{dt}` on formal currents*: the derivation
$`f \otimes x \mapsto h f' \otimes x`, which differentiates the scalar factor and multiplies by the
Laurent series {lean}`h`. For $`h = t` it is the degree derivation, and for $`h = 1` the translation
$`\frac{d}{dt}`. -/
def vectorFieldDerivation (h : R⸨X⸩) : LieDerivation R C C :=
  -- `h d/dt` is `h t⁻¹` times the Euler operator `t d/dt`, a derivation for the coefficientwise
  -- algebra structure used by the currents.
  Lie.Derivation.ofDerivation L ((h * single (-1) 1) • weightDerivation (Int.castAddHom R))

/-- The vector field $`h \frac{d}{dt}` differentiates the scalar factor of a pure tensor. -/
@[simp]
theorem vectorFieldDerivation_tmul (h f : R⸨X⸩) (x : L) :
    vectorFieldDerivation R L h (f ⊗ₜ x) = (h * LaurentSeries.derivative R f) ⊗ₜ x := by
  simp [vectorFieldDerivation, mul_smul, LaurentSeries.weightDerivation_intCastAddHom, ← mul_assoc,
    single_mul_single]

/-- *Vector fields lower orders by one less than their own order.* If {lean}`h` has order at least
{lean}`P` and {lean}`u` has order at least {lean}`N`, then $`h u'` has order at least $`P + N - 1`.
-/
theorem vectorFieldDerivation_mem_orderSubmodule {P N : ℤ} {h : R⸨X⸩}
    (hh : (P : WithTop ℤ) ≤ h.orderTop) {u : C} (hu : u ∈ orderSubmodule R L N) :
    vectorFieldDerivation R L h u ∈ orderSubmodule R L (P + N - 1) := by
  rw [orderSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, x, hf, rfl⟩ := hu
    rw [vectorFieldDerivation_tmul]
    refine tmul_mem_orderSubmodule R L _ ?_ x
    have hf' : ((N - 1 : ℤ) : WithTop ℤ) ≤ (LaurentSeries.derivative R f).orderTop := by
      have h₁ := hf.trans (LaurentSeries.orderTop_le_orderTop_derivative_add_one (R := R) f)
      cases hd : (LaurentSeries.derivative R f).orderTop with
      | top => exact le_top
      | coe k =>
        rw [hd, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe] at h₁
        exact WithTop.coe_le_coe.2 (by omega)
    have hPN : ((P + N - 1 : ℤ) : WithTop ℤ) ≤
        h.orderTop + (LaurentSeries.derivative R f).orderTop := by
      rw [add_sub_assoc, WithTop.coe_add]
      exact add_le_add hh hf'
    exact hPN.trans HahnSeries.orderTop_add_le_mul
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add] using add_mem hu hv
  | smul r u _ hu => simpa only [map_smul] using Submodule.smul_mem _ r hu

/-- *Vector fields are skew for the residue pairing*:
$`\operatorname{Res}(\delta u \, dv) + \operatorname{Res}(u \, d(\delta v)) = 0` for
$`\delta = h d/dt` and every bilinear form {lean}`Φ`. -/
theorem residuePairing_vectorFieldDerivation_add (Φ : LinearMap.BilinForm R L) (h : R⸨X⸩)
    (u v : C) :
    residuePairing R L Φ (vectorFieldDerivation R L h u) v +
      residuePairing R L Φ u (vectorFieldDerivation R L h v) = 0 := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply]
    linear_combination hu₁ + hu₂
  | tmul f x =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add]
      linear_combination hv₁ + hv₂
    | tmul g y =>
      rw [vectorFieldDerivation_tmul, vectorFieldDerivation_tmul, residuePairing_tmul,
        residuePairing_tmul, ← add_mul, LaurentSeries.residuePairing_mul_derivative_add,
        zero_mul]

/-- The residue pairing $`\operatorname{Res}(f dg) \Phi(x, y)` is the residue product pairing of
$`f \otimes x` with the derivative $`g' \otimes y`. -/
theorem residuePairing_eq_residueProductPairing (Φ : LinearMap.BilinForm R L) (u v : C) :
    residuePairing R L Φ u v = residueProductPairing R L Φ u (vectorFieldDerivation R L 1 v) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
  | tmul f x =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
    | tmul g y =>
      rw [vectorFieldDerivation_tmul, one_mul, residuePairing_tmul, residueProductPairing_tmul,
        LaurentSeries.residuePairing_eq_residueProductPairing]

/-- *Monomial vector fields on modes*: $`t^m d/dt` sends $`x_n = r t^n \otimes x` to
$`n x_{m + n - 1}`. -/
theorem vectorFieldDerivation_single_single_tmul (m n : ℤ) (r : R) (x : L) :
    vectorFieldDerivation R L (single m 1) (single n r ⊗ₜ x) =
      n • (single (m + n - 1) r ⊗ₜ x) := by
  rw [vectorFieldDerivation_tmul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_single, Ring.choose_one_right, Nat.cast_one,
    single_mul_single, one_mul, ← add_sub_assoc, TensorProduct.smul_tmul']
  exact congrArg (· ⊗ₜ x) (map_zsmul (HahnSeries.single.addMonoidHom (m + n - 1)) n r)

/-- *The degree derivation on modes*: $`t \frac{d}{dt}` sends $`x_n = r t^n \otimes x` to $`n x_n`.
-/
theorem vectorFieldDerivation_single_one_single_tmul (n : ℤ) (r : R) (x : L) :
    vectorFieldDerivation R L (single 1 1) (single n r ⊗ₜ x) = n • (single n r ⊗ₜ x) := by
  simpa only [add_comm 1 n, add_sub_cancel_right] using
    vectorFieldDerivation_single_single_tmul 1 n r x

/-- *The degree derivation multiplies the coefficient of $`t^n` by {lean}`n`.* -/
theorem coeff_vectorFieldDerivation_single_one (n : ℤ) (u : C) :
    coeff R L n (vectorFieldDerivation R L (single 1 1) u) = n • coeff R L n u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | tmul f x =>
    rw [vectorFieldDerivation_tmul, coeff_tmul, coeff_tmul,
      LaurentSeries.coeff_single_one_mul_derivative, smul_assoc]

/-- The vector field of $`-h` is the negative of the vector field of {lean}`h`. -/
@[simp]
theorem vectorFieldDerivation_neg (h : R⸨X⸩) :
    vectorFieldDerivation R L (-h) = -vectorFieldDerivation R L h := by
  ext u
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul f x => simp [TensorProduct.neg_tmul]

/-- *The translation on modes*: $`\frac{d}{dt}` sends $`x_n = r t^n \otimes x` to $`n x_{n - 1}`. -/
theorem vectorFieldDerivation_one_single_tmul (n : ℤ) (r : R) (x : L) :
    vectorFieldDerivation R L 1 (single n r ⊗ₜ x) = n • (single (n - 1) r ⊗ₜ x) := by
  simpa only [single_zero_one, zero_add] using vectorFieldDerivation_single_single_tmul 0 n r x

/-- *The commutator of vector fields*: $`[h_1 d/dt, h_2 d/dt] = (h_1 h_2' - h_2 h_1') d/dt`. -/
theorem lie_vectorFieldDerivation (h₁ h₂ : R⸨X⸩) :
    ⁅vectorFieldDerivation R L h₁, vectorFieldDerivation R L h₂⁆ =
      vectorFieldDerivation R L
        (h₁ * LaurentSeries.derivative R h₂ - h₂ * LaurentSeries.derivative R h₁) := by
  ext u
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul f x =>
    rw [LieDerivation.commutator_apply]
    simp only [vectorFieldDerivation_tmul, ← TensorProduct.sub_tmul, LaurentSeries.derivative_mul]
    congr 1
    ring

/-- *Vector fields regular at the origin preserve the power-series currents*: if {lean}`h` has order
at least $`0`, then $`h \frac{d}{dt}` maps the currents $`L[[t]]` of order at least $`0` into
themselves. -/
theorem vectorFieldDerivation_mem_orderSubmodule_zero {h : R⸨X⸩} (hh : 0 ≤ h.orderTop) {u : C}
    (hu : u ∈ orderSubmodule R L 0) : vectorFieldDerivation R L h u ∈ orderSubmodule R L 0 := by
  rw [orderSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, x, hf, rfl⟩ := hu
    rw [vectorFieldDerivation_tmul]
    exact tmul_mem_orderSubmodule R L _
      (by exact_mod_cast LaurentSeries.zero_le_orderTop_mul_derivative hh (by exact_mod_cast hf)) x
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add] using add_mem hu hv
  | smul r u _ hu => simpa only [map_smul] using Submodule.smul_mem _ r hu

end Currents

/-! ### The lift to the residue central extension -/

section Extension

variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "E" => ofTwoCocycle c

/-- *The vector field $`h \frac{d}{dt}` on the residue central extension*: the derivation
$`(u, z) \mapsto (h u', 0)`, which acts by $`h \frac{d}{dt}` on currents and kills the central line
$`R K`. -/
def vectorFieldExtensionDerivation (h : R⸨X⸩) : LieDerivation R E E :=
  ofTwoCocycle.derivation c (vectorFieldDerivation R L h) fun u v ↦ by
    simp only [twoCocycleOfBilinear_coe, twoCochainOfBilinear_apply_apply, ← map_add,
      residuePairing_vectorFieldDerivation_add, map_zero]

/-- In product coordinates the lift acts by $`h \frac{d}{dt}` on the current and kills the scalar.
-/
@[simp]
theorem vectorFieldExtensionDerivation_ofProd (h : R⸨X⸩) (u : C)
    (z : TrivialLieModule R C R) :
    vectorFieldExtensionDerivation Φ hΦ hΦs h (ofProd c (u, z)) =
      ofProd c (vectorFieldDerivation R L h u, 0) :=
  ofTwoCocycle.derivation_ofProd _ _ _ u z

/-- The product coordinates of the image under the lift. -/
@[simp]
theorem ofProd_symm_vectorFieldExtensionDerivation (h : R⸨X⸩) (v : E) :
    (ofProd c).symm (vectorFieldExtensionDerivation Φ hΦ hΦs h v) =
      (vectorFieldDerivation R L h ((ofProd c).symm v).1, 0) :=
  ofTwoCocycle.ofProd_symm_derivation _ _ _ v

/-- The lift lies over the vector field on currents. -/
theorem proj_vectorFieldExtensionDerivation (h : R⸨X⸩) (v : E) :
    ofTwoCocycle.proj c (vectorFieldExtensionDerivation Φ hΦ hΦs h v) =
      vectorFieldDerivation R L h (ofTwoCocycle.proj c v) :=
  ofTwoCocycle.proj_derivation _ _ _ v

/-- The lift kills the central element $`K`. -/
@[simp]
theorem vectorFieldExtensionDerivation_centralElement (h : R⸨X⸩) :
    vectorFieldExtensionDerivation Φ hΦ hΦs h (centralElement c) = 0 :=
  (ofProd c).symm.injective (by simp)

end Extension

/-! ### The lift to the level enveloping algebra -/

section Enveloping

variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "UK" => CentralQuotient R (centralElement c) a

/-- The linear map $`u \mapsto \iota u + \varepsilon \iota(h u')` from the currents to the dual
numbers over $`U(\hat{g}) / (\iota K - a)`. -/
private def dualMap (h : R⸨X⸩) : C →ₗ[R] DualNumber UK where
  toFun u := TrivSqZeroExt.inl (envelopingι c a u) +
    TrivSqZeroExt.inr (envelopingι c a (vectorFieldDerivation R L h u))
  map_add' u v := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_smul' r u := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp

@[simp]
private theorem fst_dualMap (h : R⸨X⸩) (u : C) :
    (dualMap Φ hΦ hΦs a h u).fst = envelopingι c a u := by
  simp [dualMap]

@[simp]
private theorem snd_dualMap (h : R⸨X⸩) (u : C) :
    (dualMap Φ hΦ hΦs a h u).snd = envelopingι c a (vectorFieldDerivation R L h u) := by
  simp [dualMap]

/-- The map $`u \mapsto \iota u + \varepsilon \iota(h u')` satisfies the commutator relations of the
currents: on $`\varepsilon`-components the residue terms cancel because $`h \frac{d}{dt}` is skew
for the residue pairing. -/
private theorem dualMap_mul_sub_mul (h : R⸨X⸩) (u v : C) :
    dualMap Φ hΦ hΦs a h u * dualMap Φ hΦ hΦs a h v -
        dualMap Φ hΦ hΦs a h v * dualMap Φ hΦ hΦs a h u =
      dualMap Φ hΦ hΦs a h ⁅u, v⁆ +
        algebraMap R (DualNumber UK) (a * residuePairing R L Φ u v) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, fst_dualMap, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.fst_inl, envelopingι_mul_sub_mul,
      twoCocycleOfBilinear_coe, twoCochainOfBilinear_apply_apply, LinearEquiv.apply_symm_apply]
  · -- The residue terms of the two commutators cancel since `h d/dt` is skew for the pairing.
    have hres : algebraMap R UK (a * residuePairing R L Φ u (vectorFieldDerivation R L h v)) +
        algebraMap R UK (a * residuePairing R L Φ (vectorFieldDerivation R L h u) v) = 0 := by
      rw [← map_add, ← mul_add, add_comm, residuePairing_vectorFieldDerivation_add, mul_zero,
        map_zero]
    simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul, fst_dualMap, snd_dualMap,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_inl, add_zero,
      LieDerivation.apply_lie_eq_add, map_add]
    have h₁ := envelopingι_mul_sub_mul c a u (vectorFieldDerivation R L h v)
    have h₂ := envelopingι_mul_sub_mul c a (vectorFieldDerivation R L h u) v
    simp only [twoCocycleOfBilinear_coe, twoCochainOfBilinear_apply_apply,
      LinearEquiv.apply_symm_apply] at h₁ h₂
    linear_combination (norm := abel) h₁ + h₂ + hres

/-- The algebra morphism $`U(\hat{g}) / (\iota K - a) \to (U(\hat{g}) / (\iota K - a))[\varepsilon]`
lifting $`u \mapsto \iota u + \varepsilon \iota(h u')`. -/
private def dualAlgHom (h : R⸨X⸩) : UK →ₐ[R] DualNumber UK :=
  liftOfCurrents Φ hΦ hΦs a (dualMap Φ hΦ hΦs a h) (dualMap_mul_sub_mul Φ hΦ hΦs a h)

/-- The first component of {name}`dualAlgHom` is the identity. -/
@[simp]
private theorem fst_dualAlgHom (h : R⸨X⸩) (x : UK) : (dualAlgHom Φ hΦ hΦs a h x).fst = x := by
  have hid : (TrivSqZeroExt.fstHom R UK UK).comp (dualAlgHom Φ hΦ hΦs a h) = AlgHom.id R UK :=
    algHom_ext_envelopingι c a fun u ↦ by simp [dualAlgHom]
  exact AlgHom.congr_fun hid x

/-- *The vector field $`h \frac{d}{dt}` on the level enveloping algebra*: the derivation of
$`U(\hat{g}) / (\iota K - a)` acting by $`\iota u \mapsto \iota(h u')` on the current generators,
for every central value {lean}`a`, including $`a = 0`. It is the unique such derivation by
{name}`LieAlgebra.ofTwoCocycle.derivation_ext_envelopingι`. -/
def vectorFieldEnvelopingDerivation (h : R⸨X⸩) : derivationLieAlgebra R UK :=
  ⟨{ toFun x := (dualAlgHom Φ hΦ hΦs a h x).snd
     map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
     map_smul' r x := by rw [RingHom.id_apply, map_smul, TrivSqZeroExt.snd_smul] },
    mem_derivationLieAlgebra.2 fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, DualNumber.snd_mul, fst_dualAlgHom]
      rw [add_comm]⟩

-- The underlying map of the lift, spelled out so that the lemmas below rewrite with it rather than
-- relying on the subtype coercion of `vectorFieldEnvelopingDerivation` to unfold.
private theorem vectorFieldEnvelopingDerivation_apply (h : R⸨X⸩) (x : UK) :
    (vectorFieldEnvelopingDerivation Φ hΦ hΦs a h : Module.End R UK) x =
      (dualAlgHom Φ hΦ hΦs a h x).snd :=
  (rfl)

/-- *The lift acts by $`h \frac{d}{dt}` on the current generators*: $`\iota u \mapsto \iota(h u')`.
-/
@[simp]
theorem vectorFieldEnvelopingDerivation_envelopingι (h : R⸨X⸩) (u : C) :
    (vectorFieldEnvelopingDerivation Φ hΦ hΦs a h : Module.End R UK) (envelopingι c a u) =
      envelopingι c a (vectorFieldDerivation R L h u) := by
  rw [vectorFieldEnvelopingDerivation_apply]
  simp [dualAlgHom]

/-- The lift to the enveloping algebra extends the lift to the residue central extension. -/
theorem vectorFieldEnvelopingDerivation_ι (h : R⸨X⸩) (x : ofTwoCocycle c) :
    (vectorFieldEnvelopingDerivation Φ hΦ hΦs a h : Module.End R UK)
        (CentralQuotient.ι (centralElement c) a x) =
      CentralQuotient.ι (centralElement c) a
        (vectorFieldExtensionDerivation Φ hΦ hΦs h x) := by
  obtain ⟨⟨u, z⟩, rfl⟩ := (ofProd c).surjective x
  rw [ι_ofProd, map_add, vectorFieldEnvelopingDerivation_envelopingι,
    vectorFieldExtensionDerivation_ofProd, ι_ofProd, Algebra.algebraMap_eq_smul_one, map_smul,
    derivationLieAlgebra.apply_one_eq_zero, smul_zero, map_zero, mul_zero, map_zero]

/-- A vector field of order at least {lean}`P` carries $`I_N` into $`I_{\min N (P + N - 1)}`.
The minimum accounts for differentiating the left factor in a left-ideal generator. -/
theorem vectorFieldEnvelopingDerivation_mem_orderLeftIdeal_min {P N : ℤ} {h : R⸨X⸩}
    (hh : (P : WithTop ℤ) ≤ h.orderTop) {x : UK} (hx : x ∈ orderLeftIdeal Φ hΦ hΦs a N) :
    (vectorFieldEnvelopingDerivation Φ hΦ hΦs a h : Module.End R UK) x ∈
      orderLeftIdeal Φ hΦ hΦs a (min N (P + N - 1)) := by
  rw [orderLeftIdeal_def] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [vectorFieldEnvelopingDerivation_envelopingι]
    exact orderLeftIdeal_antitone Φ hΦ hΦs a (min_le_right _ _)
      (envelopingι_mem_orderLeftIdeal (vectorFieldDerivation_mem_orderSubmodule hh hu))
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul y x hx' hx =>
    rw [smul_eq_mul, derivationLieAlgebra.leibniz]
    exact add_mem (Submodule.smul_mem _ _
      (orderLeftIdeal_antitone Φ hΦ hΦs a (min_le_left _ _)
        (by rwa [orderLeftIdeal_def]))) (Submodule.smul_mem _ y hx)

/-- *Vector fields of positive order preserve the left ideals.* If {lean}`h` has order at least one,
for instance for the degree derivation $`t \frac{d}{dt}`, the lift carries each
$`I_N = U \cdot \iota(a_N)` into itself. -/
theorem vectorFieldEnvelopingDerivation_mem_orderLeftIdeal {h : R⸨X⸩}
    (hh : (1 : WithTop ℤ) ≤ h.orderTop) {N : ℤ} {x : UK} (hx : x ∈ orderLeftIdeal Φ hΦ hΦs a N) :
    (vectorFieldEnvelopingDerivation Φ hΦ hΦs a h : Module.End R UK) x ∈
      orderLeftIdeal Φ hΦ hΦs a N := by
  simpa using vectorFieldEnvelopingDerivation_mem_orderLeftIdeal_min Φ hΦ hΦs a hh hx

/-- If the vector field $`h \frac{d}{dt}` maps the currents of order at least {lean}`N` into
themselves, its lift carries the left ideal $`I_N = U \cdot \iota(a_N)` into itself. -/
theorem vectorFieldEnvelopingDerivation_mem_orderLeftIdeal_of_mapsTo {h : R⸨X⸩} {N : ℤ}
    (hN : Set.MapsTo (vectorFieldDerivation R L h) (orderSubmodule R L N) (orderSubmodule R L N))
    {x : UK} (hx : x ∈ orderLeftIdeal Φ hΦ hΦs a N) :
    (vectorFieldEnvelopingDerivation Φ hΦ hΦs a h : Module.End R UK) x ∈
      orderLeftIdeal Φ hΦ hΦs a N := by
  rw [orderLeftIdeal_def] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [vectorFieldEnvelopingDerivation_envelopingι]
    exact envelopingι_mem_orderLeftIdeal (hN hu)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul y x hx' hx =>
    rw [smul_eq_mul, derivationLieAlgebra.leibniz]
    exact add_mem (Submodule.smul_mem _ _ (by rwa [orderLeftIdeal_def])) (Submodule.smul_mem _ y hx)

/-- *Vector fields regular at the origin preserve $`I_0`.* If {lean}`h` has order at least $`0`, for
instance for the translation $`\frac{d}{dt}`, the lift carries the left ideal
$`I_0 = U \cdot \iota(L[[t]])` into itself. -/
theorem vectorFieldEnvelopingDerivation_mem_orderLeftIdeal_zero {h : R⸨X⸩} (hh : 0 ≤ h.orderTop)
    {x : UK} (hx : x ∈ orderLeftIdeal Φ hΦ hΦs a 0) :
    (vectorFieldEnvelopingDerivation Φ hΦ hΦs a h : Module.End R UK) x ∈
      orderLeftIdeal Φ hΦ hΦs a 0 :=
  vectorFieldEnvelopingDerivation_mem_orderLeftIdeal_of_mapsTo Φ hΦ hΦs a
    (fun _ hu ↦ vectorFieldDerivation_mem_orderSubmodule_zero hh hu) hx

/-- *The lifts of vector fields satisfy the commutator relations of vector fields*:
$`[\delta_{h_1}, \delta_{h_2}] = \delta_{h_1 h_2' - h_2 h_1'}` on $`U(\hat{g}) / (\iota K - a)`. -/
theorem lie_vectorFieldEnvelopingDerivation (h₁ h₂ : R⸨X⸩) :
    ⁅vectorFieldEnvelopingDerivation Φ hΦ hΦs a h₁, vectorFieldEnvelopingDerivation Φ hΦ hΦs a h₂⁆ =
      vectorFieldEnvelopingDerivation Φ hΦ hΦs a
        (h₁ * LaurentSeries.derivative R h₂ - h₂ * LaurentSeries.derivative R h₁) :=
  derivation_ext_envelopingι c a fun u ↦ by
    -- The commutator of the current vector fields, then normalization of both commutators.
    rw [vectorFieldEnvelopingDerivation_envelopingι, ← lie_vectorFieldDerivation]
    simp only [LieDerivation.commutator_apply, map_sub, LieSubalgebra.coe_bracket, Ring.lie_def,
      LinearMap.sub_apply, mul_apply_eq_comp, vectorFieldEnvelopingDerivation_envelopingι]

/-- *The degree derivation on the mode generators*: $`[d, x_n] = n x_n`. -/
theorem vectorFieldEnvelopingDerivation_single_one_envelopingι_single_tmul (n : ℤ) (r : R)
    (x : L) :
    (vectorFieldEnvelopingDerivation Φ hΦ hΦs a (single 1 1) : Module.End R UK)
        (envelopingι c a (single n r ⊗ₜ x)) =
      n • envelopingι c a (single n r ⊗ₜ x) := by
  rw [vectorFieldEnvelopingDerivation_envelopingι, vectorFieldDerivation_single_one_single_tmul,
    map_zsmul]

end Enveloping

/-! ### Compatibility with the level comparison -/

section Level

variable {Φ Ψ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)
  (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm) {k : R}

local notation "cΦ" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "cΨ" => twoCocycleOfBilinear R L Ψ hΨ hΨs

/-- *Vector fields commute with the level comparison.* If $`\Psi = k \cdot \Phi`, the isomorphism
{name}`levelEnvelopingEquiv` from $`U(\hat{g}_\Psi) / (\iota K - 1)` to
$`U(\hat{g}_\Phi) / (\iota K - k)` intertwines the lifts of every vector field $`h \frac{d}{dt}`, in
particular of the degree derivation, for every {lean}`k`, including $`k = 0`. -/
theorem levelEnvelopingEquiv_vectorFieldEnvelopingDerivation (h : Ψ = k • Φ) (f : R⸨X⸩)
    (x : CentralQuotient R (centralElement cΨ) 1) :
    levelEnvelopingEquiv hΦ hΦs hΨ hΨs h
        ((vectorFieldEnvelopingDerivation Ψ hΨ hΨs 1 f :
          Module.End R (CentralQuotient R (centralElement cΨ) 1)) x) =
      (vectorFieldEnvelopingDerivation Φ hΦ hΦs k f :
          Module.End R (CentralQuotient R (centralElement cΦ) k))
        (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h x) := by
  let e := levelEnvelopingEquiv hΦ hΦs hΨ hΨs h
  -- Conjugating the lift for `Φ` by the comparison gives a derivation for `Ψ` with the same values
  -- on the current generators.
  have hconj : derivationLieAlgebraCongr e.symm.toLinearEquiv (fun x y ↦ map_mul e.symm x y)
      (vectorFieldEnvelopingDerivation Φ hΦ hΦs k f) =
        vectorFieldEnvelopingDerivation Ψ hΨ hΨs 1 f :=
    derivation_ext_envelopingι cΨ 1 fun u ↦ by
      simp [e, derivationLieAlgebraCongr_apply]
  rw [← hconj]
  simp [e]

end Level

end TauCeti.CurrentAlgebra
