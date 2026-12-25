/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.AddChar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.AddChar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

import TauCeti.Algebra.Group.AddChar.Prod
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard additive character of the adeles of a number field

Let $`K` be a number field, with adele ring $`\mathbb{A} = K_{\infty} \times \mathbb{A}^f`, integral
finite adeles {forward_lean}`Ô`, and let $`e(t) = \exp(2\pi i t)`. This file constructs the standard
additive character $`\psi` of $`\mathbb{A}`, trivial on the diagonal copy of $`K`, as the product of
a finite and an infinite part.

* The finite part $`\psi_f = \operatorname{finiteAdeleAddChar}(K)` is the character of
  $`\mathbb{A}^f` that is trivial on {forward_lean}`Ô` and equals
  $`e(\operatorname{Tr}_{K/\mathbb{Q}} a)` at $`a \in K`. It exists and is unique because
  $`\mathbb{A}^f = K + \hat{O}` and $`K \cap \hat{O} = \mathcal{O} K`, while
  $`\operatorname{Tr}_{K/\mathbb{Q}}` takes integer values on $`\mathcal{O} K`; it is the extension
  {name}`IsDedekindDomain.FiniteAdeleRing.extendAddChar` of the trace character
  {name}`TauCeti.numberFieldTraceChar` of $`K`. It is locally constant, and the
  $`z \in \mathbb{A}^f` with $`\psi_f(z u) = 1` for every $`u \in \hat{O}` form the inverse
  different times {forward_lean}`Ô`.
* The infinite part $`\psi_{\infty} = \operatorname{infiniteAdeleAddChar}(K)` is
  $`x \mapsto e(-\sum_w \operatorname{Tr}_{K_w/\mathbb{R}} x_w)`, where the local trace
  $`\operatorname{Tr}_{K_w/\mathbb{R}}` is the identity at a real place and
  $`z \mapsto z + \overline{z} = 2 \operatorname{Re} z` at a complex place, read in $`\mathbb{C}`
  through the embedding of the completion $`K_w`.
* The standard character is $`\psi (x) = \psi_{\infty} (x_{\infty}) \cdot \psi_f (x_f)`
  ({forward}`TauCeti.GlobalNumberFields.adeleAddChar` of $`K`). At $`a \in K` the two parts are
  $`e(-\operatorname{Tr}_{K/\mathbb{Q}} a)` and $`e(\operatorname{Tr}_{K/\mathbb{Q}} a)`, because
  $`\operatorname{Tr}_{K/\mathbb{Q}} a = \sum_w \operatorname{Tr}_{K_w/\mathbb{R}} a`
  ({name}`TauCeti.NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace`); so $`\psi` is
  trivial on $`K`.

When $`K` is totally complex, $`\psi (x) = e(-\sum_w 2 \operatorname{Re} x_w) \cdot \psi_f (x_f)`
({forward (full := TauCeti.GlobalNumberFields.adeleAddChar_apply_of_isTotallyComplex)}`adeleAddChar_apply_of_isTotallyComplex`).
The real part does not depend on which of the two complex embeddings above $`w` identifies $`K_w`
with $`\mathbb{C}`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.finiteAdeleAddChar`: the standard character $`\psi_f` of the
  finite adeles.
* {forward}`TauCeti.GlobalNumberFields.infiniteAdeleTrace`: the trace
  $`\sum_w \operatorname{Tr}_{K_w/\mathbb{R}}` of the infinite adeles.
* {forward}`TauCeti.GlobalNumberFields.infiniteAdeleAddChar`: the character
  $`e(-\sum_w \operatorname{Tr}_{K_w/\mathbb{R}} x_w)` of the infinite adeles.
* {forward}`TauCeti.GlobalNumberFields.adeleAddChar`: the standard character $`\psi` of the adeles.

## Main results

* {forward}`TauCeti.GlobalNumberFields.finiteAdeleAddChar_algebraMap`,
  {forward}`TauCeti.GlobalNumberFields.finiteAdeleAddChar_apply_of_mem_integralAdeles`: $`\psi_f` is
  $`e(\operatorname{Tr}_{K/\mathbb{Q}} \cdot)` on $`K` and trivial on {forward_lean}`Ô`.
* {forward}`TauCeti.GlobalNumberFields.eq_finiteAdeleAddChar_iff`: these two properties characterize
  $`\psi_f`.
* {forward}`TauCeti.GlobalNumberFields.exists_finiteAdeleAddChar_eq_fourierChar`: the values of
  $`\psi_f` are $`\exp(2\pi i q)` with $`q \in \mathbb{Q}`.
* {forward}`TauCeti.GlobalNumberFields.finiteAdeleAddChar_finiteAdeleEquiv`: $`\psi_f` is invariant
  under transport along isomorphisms of number fields.
* {forward}`TauCeti.GlobalNumberFields.continuous_finiteAdeleAddChar`: $`\psi_f` is continuous, and
  so is the pairing $`(x, y) \mapsto \psi_f(x y)`
  ({forward}`TauCeti.GlobalNumberFields.continuous_finiteAdeleAddChar_mul`).
* {forward}`TauCeti.GlobalNumberFields.forall_finiteAdeleAddChar_mul_eq_one_iff`: the annihilator of
  {forward_lean}`Ô` under $`(z, u) \mapsto \psi_f(z u)` is the finite adelic ideal of the inverse
  different.
* {forward}`TauCeti.GlobalNumberFields.algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal`:
  the elements of the different multiply that annihilator into {forward_lean}`Ô`.
* {forward}`TauCeti.GlobalNumberFields.finiteAdeleAddChar_finiteAdeleExtension_mul_eq_one`,
  {forward}`TauCeti.GlobalNumberFields.finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff`: the kernel
  of $`\psi_f` is stable under multiplication by the integral finite adeles $`\hat{O}_{\mathbb{Q}}`
  of $`\mathbb{Q}`, and units of $`\hat{O}_{\mathbb{Q}}` do not change it.
* {forward}`TauCeti.GlobalNumberFields.infiniteAdeleTrace_algebraMap`: on $`K` the trace of the
  infinite adeles is $`\operatorname{Tr}_{K/\mathbb{Q}}`.
* {forward}`TauCeti.GlobalNumberFields.adeleAddChar_algebraMap_mul`: on $`\xi y` with $`\xi \in K`,
  $`\psi` is $`\psi_{\infty}(\xi y_{\infty}) \cdot \psi_f(\xi y_f)`.
* {forward}`TauCeti.GlobalNumberFields.adeleAddChar_algebraMap`: $`\psi` is trivial on $`K`.
* {forward}`TauCeti.GlobalNumberFields.continuous_adeleAddChar`: $`\psi` is continuous.
* {forward}`TauCeti.GlobalNumberFields.adeleAddChar_apply_of_isTotallyComplex`: the formula for
  $`\psi` over a totally complex field.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in
  J. W. S. Cassels and A. Fröhlich, eds., _Algebraic Number Theory_ (1967).
* grh-lean (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic PBC), file
  [grh/src/Lib/Adelic/Adeles/StrongApproximation.lean][StrongApproximation]:
  {forward (full := TauCeti.GlobalNumberFields.exists_finiteAdeleAddChar_eq_fourierChar)}`exists_finiteAdeleAddChar_eq_fourierChar`
  is adapted from the source's lemma expressing the values of $`\psi_f` through the Fourier
  character, and
  {forward (full := TauCeti.GlobalNumberFields.adeleAddChar_algebraMap_mul)}`adeleAddChar_algebraMap_mul`
  plays the role of the source's lemma writing the standard character as a product with $`\psi_f`
  there, for the standard character of a totally complex field; file
  [grh/src/Lib/Shimura/ThetaModuli/PELThetaTori.lean][PELThetaTori]:
  {forward (full := TauCeti.GlobalNumberFields.finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff)}`finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff`
  follows the source's lemma that unit multiples do not change the kernel of $`\psi_f` and its
  density argument; file
  [grh/src/Lib/Shimura/IntegralModel/PELDataExistence.lean][PELDataExistence]:
  {forward (full := TauCeti.GlobalNumberFields.algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal)}`algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal`
  is the direction of [New.forall\_ψf\_mul\_eq\_one\_iff][StrongApproximation-177] used there in the
  source's lemma bounding the image of the dual of an integral lattice by a torsion subgroup.

[StrongApproximation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/StrongApproximation.lean
[PELThetaTori]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaModuli/PELThetaTori.lean
[PELDataExistence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/IntegralModel/PELDataExistence.lean
[StrongApproximation-177]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/StrongApproximation.lean#L177
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-! ### The finite part -/

/-- *The standard additive character $`\psi_f` of the finite adeles* of a number field {lean}`K`:
the character of $`\mathbb{A}^f[K]` that is trivial on the integral finite adeles and equals
$`\exp(2\pi i \operatorname{Tr}_{K/\mathbb{Q}} a)` at $`a \in K`
({forward}`eq_finiteAdeleAddChar_iff`). Its value at $`a` is
$`\exp(2\pi i \operatorname{Tr}_{K/\mathbb{Q}} x)` for any $`x \in K` such that $`a - x` is integral
at every finite place. -/
def finiteAdeleAddChar : AddChar (FiniteAdeleRing (𝓞 K) K) Circle :=
  extendAddChar (numberFieldTraceChar K) (numberFieldTraceChar_algebraMap K)

variable {K}

/-- The value of $`\psi_f` at a finite adele {lean}`a` is
$`\exp(2\pi i \operatorname{Tr}_{K/\mathbb{Q}} x)` for every $`x \in K` such that $`a - x` is an
integral finite adele. -/
theorem finiteAdeleAddChar_apply_of_sub_mem {a : FiniteAdeleRing (𝓞 K) K} {x : K}
    (hx : a - algebraMap K (FiniteAdeleRing (𝓞 K) K) x ∈ integralAdeles (𝓞 K) K) :
    finiteAdeleAddChar K a = numberFieldTraceChar K x :=
  extendAddChar_apply_of_sub_mem _ _ hx

/-- *The values of $`\psi_f` are rational phases*: $`\psi_f(a) = \exp(2\pi i q)` with
$`q \in \mathbb{Q}`, namely $`q = \operatorname{Tr}_{K/\mathbb{Q}} x` for any $`x \in K` with
$`a - x` integral. -/
theorem exists_finiteAdeleAddChar_eq_fourierChar (a : FiniteAdeleRing (𝓞 K) K) :
    ∃ q : ℚ, finiteAdeleAddChar K a = Real.fourierChar q := by
  obtain ⟨x, -, hx⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles a Filter.univ_mem
  exact ⟨Algebra.trace ℚ K x, by
    rw [finiteAdeleAddChar_apply_of_sub_mem (sub_mem_comm_iff.mp hx), numberFieldTraceChar_apply]⟩

/-- On the diagonal copy of {lean}`K`, $`\psi_f` is
$`x \mapsto \exp(2\pi i \operatorname{Tr}_{K/\mathbb{Q}} x)`. -/
@[simp]
theorem finiteAdeleAddChar_algebraMap (x : K) :
    finiteAdeleAddChar K (algebraMap K (FiniteAdeleRing (𝓞 K) K) x) = numberFieldTraceChar K x :=
  extendAddChar_algebraMap _ _ x

/-- $`\psi_f` is trivial on the integral finite adeles. -/
@[simp]
theorem finiteAdeleAddChar_apply_of_mem_integralAdeles {a : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∈ integralAdeles (𝓞 K) K) : finiteAdeleAddChar K a = 1 :=
  extendAddChar_apply_of_mem_integralAdeles _ _ ha

/-- $`\psi_f` is invariant under translation by an integral finite adele. -/
theorem finiteAdeleAddChar_add_of_mem_integralAdeles {a o : FiniteAdeleRing (𝓞 K) K}
    (ho : o ∈ integralAdeles (𝓞 K) K) : finiteAdeleAddChar K (a + o) = finiteAdeleAddChar K a :=
  extendAddChar_add_of_mem_integralAdeles _ _ ho

/-- $`\psi_f` is invariant under transport of finite adeles along an isomorphism $`e : K \simeq L`
of number fields: $`\psi_L(e(a)) = \psi_K(a)`. -/
theorem finiteAdeleAddChar_finiteAdeleEquiv {L : Type*} [Field L] [NumberField L] (e : K ≃+* L)
    (a : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleAddChar L (finiteAdeleEquiv K L e a) = finiteAdeleAddChar K a := by
  obtain ⟨x, -, hx⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles a Filter.univ_mem
  have hx' : a - algebraMap K _ x ∈ integralAdeles (𝓞 K) K := by
    rw [← neg_sub]
    exact neg_mem hx
  have hex : finiteAdeleEquiv K L e a - algebraMap L _ (e x) ∈ integralAdeles (𝓞 L) L := by
    rw [← finiteAdeleEquiv_algebraMap, ← map_sub]
    exact finiteAdeleEquiv_mem_integralAdeles e hx'
  rw [finiteAdeleAddChar_apply_of_sub_mem hex, finiteAdeleAddChar_apply_of_sub_mem hx',
    numberFieldTraceChar_apply, numberFieldTraceChar_apply]
  exact congrArg (fun t : ℚ ↦ Real.fourierChar (t : ℝ))
    (Algebra.trace_eq_of_algEquiv e.toRatAlgEquiv x)

/-- *Characterization of $`\psi_f`*: it is the unique additive character of the finite adeles that
is trivial on the integral finite adeles and equals
$`\exp(2\pi i \operatorname{Tr}_{K/\mathbb{Q}} x)` at every $`x \in K`. -/
theorem eq_finiteAdeleAddChar_iff {ψ : AddChar (FiniteAdeleRing (𝓞 K) K) Circle} :
    ψ = finiteAdeleAddChar K ↔ (∀ a ∈ integralAdeles (𝓞 K) K, ψ a = 1) ∧
      ∀ x : K, ψ (algebraMap K (FiniteAdeleRing (𝓞 K) K) x) = numberFieldTraceChar K x :=
  eq_extendAddChar_iff _ _

/-- $`\psi_f` is locally constant: it is constant on the cosets of the open subgroup of integral
finite adeles. -/
theorem isLocallyConstant_finiteAdeleAddChar : IsLocallyConstant (finiteAdeleAddChar K) :=
  isLocallyConstant_extendAddChar _ _

/-- $`\psi_f` is continuous. -/
@[continuity, fun_prop]
theorem continuous_finiteAdeleAddChar : Continuous (finiteAdeleAddChar K) :=
  isLocallyConstant_finiteAdeleAddChar.continuous

/-- The pairing $`(x, y) \mapsto \psi_f(x y)` is continuous. -/
theorem continuous_finiteAdeleAddChar_mul :
    Continuous fun p : FiniteAdeleRing (𝓞 K) K × FiniteAdeleRing (𝓞 K) K ↦
      finiteAdeleAddChar K (LinearMap.mul (FiniteAdeleRing (𝓞 K) K) (FiniteAdeleRing (𝓞 K) K)
        p.1 p.2) :=
  continuous_finiteAdeleAddChar.comp continuous_mul

/-- *The annihilator of the integral finite adeles under $`\psi_f`.* A finite adele {lean}`z`
satisfies $`\psi_f(z u) = 1` for every integral finite adele $`u` exactly when {lean}`z` lies in the
finite adelic ideal $`\mathfrak{D}^{-1} \hat{O}` of the inverse different $`\mathfrak{D}^{-1} =`
{lean}`FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)`. -/
theorem forall_finiteAdeleAddChar_mul_eq_one_iff (z : FiniteAdeleRing (𝓞 K) K) :
    (∀ u ∈ integralAdeles (𝓞 K) K, finiteAdeleAddChar K (z * u) = 1) ↔
      z ∈ finiteAdelicIdeal (Units.mk0 (FractionalIdeal.dual ℤ ℚ 1)
        (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) := by
  set D := Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  -- the condition on the rational part of `z` says that it lies in the inverse different
  have hdual (x : K) : (∀ r : 𝓞 K, numberFieldTraceChar K (x * algebraMap (𝓞 K) K r) = 1) ↔
      x ∈ (D : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [Units.val_mk0, FractionalIdeal.mem_dual_iff_forall_numberFieldTraceChar_eq_one _
      one_ne_zero]
    simp only [FractionalIdeal.mem_one_iff, forall_exists_index, forall_apply_eq_imp_iff]
  rw [finiteAdeleAddChar, forall_extendAddChar_mul_eq_one_iff]
  simp only [hdual]
  constructor
  · -- `z = x + (z - x)` with `x ∈ 𝔇⁻¹` and `z - x ∈ Ô = Ô · 1 ⊆ 𝔇⁻¹ Ô`
    rintro ⟨x, hx, hzx⟩
    have hone : algebraMap K (FiniteAdeleRing (𝓞 K) K) 1 ∈ finiteAdelicIdeal D :=
      (algebraMap_mem_finiteAdelicIdeal_iff D 1).mpr
        (FractionalIdeal.one_le_dual_one ℤ ℚ (FractionalIdeal.one_mem_one _))
    have hint := mul_mem_finiteAdelicIdeal (mem_finiteAdelicIdeal_one.mpr hzx) hone
    rw [one_mul, map_one, mul_one] at hint
    simpa using add_mem hint ((algebraMap_mem_finiteAdelicIdeal_iff D x).mpr hx)
  · -- `𝔇⁻¹ Ô` is the closure of `𝔇⁻¹`, and `z + Ô` is an open neighbourhood of `z`
    intro hz
    have hcl : z ∈ closure (algebraMap K (FiniteAdeleRing (𝓞 K) K) ''
        (D : FractionalIdeal (𝓞 K)⁰ K)) := by
      rwa [closure_image_algebraMap_fractionalIdeal]
    have hU : IsOpen {y : FiniteAdeleRing (𝓞 K) K | z - y ∈ integralAdeles (𝓞 K) K} :=
      (isOpen_integralAdeles (𝓞 K) K).preimage (by fun_prop)
    obtain ⟨_, hy, x, hx, rfl⟩ := mem_closure_iff.mp hcl _ hU (by simp)
    exact ⟨x, hx, hy⟩

/-- *The different times the annihilator of {forward_lean}`Ô` is integral.* If $`\psi_f(z u) = 1`
for every integral finite adele $`u`, then {lean}`algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) m * z`
is an integral finite adele for every {lean}`m` in the different $`\mathfrak{D}` of {lean}`K`:
{lean}`z` lies in $`\mathfrak{D}^{-1} \hat{O}` ({name}`forall_finiteAdeleAddChar_mul_eq_one_iff`)
and $`\mathfrak{D} \mathfrak{D}^{-1} = 1`. -/
theorem algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal {z : FiniteAdeleRing (𝓞 K) K}
    (hz : ∀ u ∈ integralAdeles (𝓞 K) K, finiteAdeleAddChar K (z * u) = 1) {m : 𝓞 K}
    (hm : m ∈ differentIdeal ℤ (𝓞 K)) :
    algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) m * z ∈ integralAdeles (𝓞 K) K := by
  set D := Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  have hm' : algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K m) ∈
      finiteAdelicIdeal D⁻¹ := by
    rw [algebraMap_mem_finiteAdelicIdeal_iff, Units.val_inv_eq_inv_val, Units.val_mk0,
      ← coeIdeal_differentIdeal ℤ ℚ]
    exact FractionalIdeal.mem_coeIdeal_of_mem _ hm
  have h := mul_mem_finiteAdelicIdeal hm' ((forall_finiteAdeleAddChar_mul_eq_one_iff z).mp hz)
  rwa [inv_mul_cancel, mem_finiteAdelicIdeal_one, ← IsScalarTower.algebraMap_apply] at h

/-- $`\psi_f` is trivial at every multiple $`c b` of a finite adele {lean}`b` at which it is trivial
by an integral finite adele $`c \in \hat{O}_{\mathbb{Q}}` of $`\mathbb{Q}`, read in
$`\mathbb{A}^f[K]` along $`\mathbb{Q} \subseteq K`: this holds for integers {lean}`c`, as
$`\psi_f (c b) = \psi_f (b)^c`, and the integers are dense in $`\hat{O}_{\mathbb{Q}}`. -/
theorem finiteAdeleAddChar_finiteAdeleExtension_mul_eq_one {b : FiniteAdeleRing (𝓞 K) K}
    (hb : finiteAdeleAddChar K b = 1) (c : integralAdeles ℤ ℚ) :
    finiteAdeleAddChar K (finiteAdeleExtension ℤ ℚ (𝓞 K) K c * b) = 1 := by
  refine (denseRange_algebraMap_integralAdeles ℤ ℚ).induction_on c
    (isClosed_eq (by fun_prop) continuous_const) fun m ↦ ?_
  rw [Subalgebra.coe_algebraMap, eq_intCast, map_intCast, ← zsmul_eq_mul,
    AddChar.map_zsmul_eq_zpow, hb, one_zpow]

/-- *Units of $`\hat{O}_{\mathbb{Q}}` do not change the kernel of $`\psi_f`*: for a unit {lean}`ε`
of the integral finite adeles of $`\mathbb{Q}`, read in $`\mathbb{A}^f[K]`
({name}`NumberField.zhatUnitsMap`), $`\psi_f(\varepsilon b) = 1` exactly when $`\psi_f (b) = 1`. -/
theorem finiteAdeleAddChar_zhatUnitsMap_mul_eq_one_iff (ε : (integralAdeles ℤ ℚ)ˣ)
    (b : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleAddChar K (zhatUnitsMap K ε * b) = 1 ↔ finiteAdeleAddChar K b = 1 := by
  constructor
  · intro h
    have hb : (zhatUnitsMap K ε⁻¹ : FiniteAdeleRing (𝓞 K) K) * (zhatUnitsMap K ε * b) = b := by
      rw [← mul_assoc, ← Units.val_mul, ← map_mul]
      simp
    rw [← hb, coe_zhatUnitsMap]
    exact finiteAdeleAddChar_finiteAdeleExtension_mul_eq_one h _
  · intro h
    rw [coe_zhatUnitsMap]
    exact finiteAdeleAddChar_finiteAdeleExtension_mul_eq_one h _

/-! ### The infinite part -/

variable (K)

/-- *The trace of the infinite adeles*, $`x \mapsto \sum_w \operatorname{Tr}_{K_w/\mathbb{R}} x_w`:
the local trace is the identity at a real place and
$`z \mapsto z + \overline{z} = 2 \operatorname{Re} z` at a complex place, read in $`\mathbb{C}`
through the embedding of the completion $`K_w`. On {lean}`K` it is the trace
$`\operatorname{Tr}_{K/\mathbb{Q}}` ({forward}`infiniteAdeleTrace_algebraMap`). -/
def infiniteAdeleTrace : InfiniteAdeleRing K →+ ℝ where
  toFun x := ∑ w, (w.mult : ℝ) * (Completion.extensionEmbedding w (x w)).re
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

variable {K}

/-- The trace of an infinite adele is $`\sum_w \operatorname{mult}(w) \cdot \operatorname{Re} x_w`,
with $`x_w` read in $`\mathbb{C}` through the embedding of the completion. -/
theorem infiniteAdeleTrace_apply (x : InfiniteAdeleRing K) :
    infiniteAdeleTrace K x = ∑ w, (w.mult : ℝ) * (Completion.extensionEmbedding w (x w)).re :=
  (rfl)

/-- On the diagonal copy of {lean}`K`, the trace of the infinite adeles is the trace
$`\operatorname{Tr}_{K/\mathbb{Q}}`. -/
@[simp]
theorem infiniteAdeleTrace_algebraMap (x : K) :
    infiniteAdeleTrace K (algebraMap K (InfiniteAdeleRing K) x) = Algebra.trace ℚ K x := by
  rw [infiniteAdeleTrace_apply, ← NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace]
  simp

/-- The trace of the infinite adeles is continuous. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleTrace : Continuous (infiniteAdeleTrace K) :=
  (continuous_finsetSum _ fun w _ ↦ continuous_const.mul <| Complex.continuous_re.comp <|
    (Completion.isometry_extensionEmbedding w).continuous.comp (continuous_apply w)).congr
    fun x ↦ (infiniteAdeleTrace_apply x).symm

variable (K)

/-- *The standard additive character of the infinite adeles*,
$`x \mapsto \exp(-2\pi i \sum_w \operatorname{Tr}_{K_w/\mathbb{R}} x_w)`, where
$`\operatorname{Tr}_{K_w/\mathbb{R}}` is the identity at a real place and $`2 \operatorname{Re}` at
a complex place. On {lean}`K` it is $`x \mapsto \exp(-2\pi i \operatorname{Tr}_{K/\mathbb{Q}} x)`
({forward}`infiniteAdeleAddChar_algebraMap`).
-/
def infiniteAdeleAddChar : AddChar (InfiniteAdeleRing K) Circle :=
  Real.fourierChar.compAddMonoidHom (-infiniteAdeleTrace K)

variable {K}

/-- The standard character of the infinite adeles is $`\exp(-2\pi i \cdot)` of their trace. -/
theorem infiniteAdeleAddChar_apply (x : InfiniteAdeleRing K) :
    infiniteAdeleAddChar K x = Real.fourierChar (-infiniteAdeleTrace K x) :=
  (rfl)

/-- On the diagonal copy of {lean}`K`, the standard character of the infinite adeles is
$`x \mapsto \exp(-2\pi i \operatorname{Tr}_{K/\mathbb{Q}} x)`, the inverse of the trace character.
-/
@[simp]
theorem infiniteAdeleAddChar_algebraMap (x : K) :
    infiniteAdeleAddChar K (algebraMap K (InfiniteAdeleRing K) x) =
      (numberFieldTraceChar K x)⁻¹ := by
  rw [infiniteAdeleAddChar_apply, infiniteAdeleTrace_algebraMap, numberFieldTraceChar_apply,
    AddChar.map_neg_eq_inv]

/-- The standard character of the infinite adeles is continuous. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleAddChar : Continuous (infiniteAdeleAddChar K) :=
  Real.continuous_fourierChar.comp continuous_infiniteAdeleTrace.neg

/-! ### The standard character of the adeles -/

variable (K)

/-- *The standard additive character $`\psi` of the adeles* of a number field {lean}`K`:
$`\psi (x) = \psi_{\infty} (x_{\infty}) \cdot \psi_f (x_f)`, with
$`\psi_{\infty}(x_{\infty}) = \exp(-2\pi i \sum_w \operatorname{Tr}_{K_w/\mathbb{R}} x_w)` and
$`\psi_f` the standard character of the finite adeles. It is trivial on the diagonal copy of
{lean}`K` ({forward}`adeleAddChar_algebraMap`). -/
def adeleAddChar : AddChar 𝔸[K] Circle :=
  AddChar.coprodEquiv (infiniteAdeleAddChar K, finiteAdeleAddChar K)

variable {K}

/-- The standard character of the adeles is the product of its infinite and finite parts. -/
theorem adeleAddChar_apply (x : 𝔸[K]) :
    adeleAddChar K x = infiniteAdeleAddChar K x.1 * finiteAdeleAddChar K x.2 :=
  AddChar.coprodEquiv_apply _ x

/-- On a multiple $`\xi y` with $`\xi \in K`, the standard character splits into its infinite and
finite factors $`\psi_{\infty}(\xi y_{\infty}) \cdot \psi_f(\xi y_f)`. -/
theorem adeleAddChar_algebraMap_mul (ξ : K) (y : 𝔸[K]) :
    adeleAddChar K (algebraMap K 𝔸[K] ξ * y) =
      infiniteAdeleAddChar K (algebraMap K (InfiniteAdeleRing K) ξ * y.1) *
        finiteAdeleAddChar K (algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ * y.2) := by
  rw [adeleAddChar_apply, Prod.fst_mul, Prod.snd_mul, AdeleRing.algebraMap_fst_def,
    AdeleRing.algebraMap_snd_def]

/-- *The standard character of the adeles is trivial on {lean}`K`*: at $`x \in K` its infinite and
finite parts are $`\exp(-2\pi i \operatorname{Tr}_{K/\mathbb{Q}} x)` and
$`\exp(2\pi i \operatorname{Tr}_{K/\mathbb{Q}} x)`. -/
@[simp]
theorem adeleAddChar_algebraMap (x : K) : adeleAddChar K (algebraMap K 𝔸[K] x) = 1 := by
  rw [adeleAddChar_apply, AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def,
    infiniteAdeleAddChar_algebraMap, finiteAdeleAddChar_algebraMap, inv_mul_cancel]

/-- The standard character of the adeles is continuous. -/
@[continuity, fun_prop]
theorem continuous_adeleAddChar : Continuous (adeleAddChar K) :=
  ((continuous_infiniteAdeleAddChar.comp continuous_fst).mul
    (continuous_finiteAdeleAddChar.comp continuous_snd)).congr fun x ↦ (adeleAddChar_apply x).symm

/-- *The standard character of the adeles of a totally complex field*:
$`\psi(x) = \exp(-2\pi i \sum_w 2 \operatorname{Re} x_w) \cdot \psi_f(x_f)`, with $`x_w` read in
$`\mathbb{C}` through the embedding of the completion at the infinite place $`w`. -/
theorem adeleAddChar_apply_of_isTotallyComplex [IsTotallyComplex K] (x : 𝔸[K]) :
    adeleAddChar K x = Real.fourierChar
      (-∑ w, 2 * (Completion.extensionEmbedding w (x.1 w)).re) * finiteAdeleAddChar K x.2 := by
  simp [adeleAddChar_apply, infiniteAdeleAddChar_apply, infiniteAdeleTrace_apply,
    IsTotallyComplex.mult_eq]

end TauCeti.GlobalNumberFields
