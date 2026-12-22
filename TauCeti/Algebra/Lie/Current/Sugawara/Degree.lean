/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.NormalOrder.Degree
public import TauCeti.Algebra.Lie.Current.Sugawara.Basic

import TauCeti.Algebra.Lie.Derivation.Continuous
import scripts.DocRoles

set_option doc.verso true

/-!
# Sugawara implementation of completed vector fields and the degree derivation

Let $`\hat{U} = \lim_N U / I_N` be the completed enveloping algebra of the residue central extension
of an invariant symmetric bilinear form $`\Phi` on $`L` at central value $`a`
({name}`TauCeti.CurrentAlgebra.CompletedEnveloping`). Every Laurent vector field $`h \, d/dt`
extends to a continuous derivation of {forward_lean}`Û`
({name}`TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation`).

This file connects those completed vector fields with the Segal--Sugawara construction.

* *Degree of Segal--Sugawara modes.* By
  {name}`TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_normalOrderedMode`,
  the completed degree derivation $`t \, d/dt` sends $`{:}x \, y{:}_n` to $`n \cdot {:}x \, y{:}_n`.
  Over a field with instances {name}`FiniteDimensional` $`K` $`L` and {name}`LieAlgebra.IsKilling`
  $`K` $`L`, summing over Killing-dual bases shows that $`t \, d/dt` sends $`S_n` to $`n \cdot S_n`
  at every level, including the critical level
  ({forward}`TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_sugawaraMode`).
* *Innerness of the Witt derivations.* When $`\Phi = c \cdot \kappa_L`, both $`ad(S_m)` and
  $`(1 - 2 a c) \cdot (-t^{m+1} d/dt)` are continuous derivations of {forward_lean}`Û` taking the
  same value $`-(1 - 2 a c) k z_{m+k}` on every current mode $`z_k`, so they agree on all of
  {forward_lean}`Û`
  ({forward}`TauCeti.CurrentAlgebra.innerDerivation_sugawaraMode_of_eq_smul_killingForm`). Away from
  the critical level ($`1 - 2 a c \ne 0`), dividing by $`1 - 2 a c` identifies $`ad(L_m)` with the
  completed Witt vector field $`-t^{m+1} d/dt`
  ({forward}`TauCeti.CurrentAlgebra.innerDerivation_sugawaraVirasoro`).
* *The Sugawara degree element.* Specialising to $`m = 0` defines $`D_{\kappa} = -L_0`
  ({forward}`TauCeti.CurrentAlgebra.sugawaraDegree`), which is homogeneous of degree $`0` under
  $`t \, d/dt` and for $`\Phi = c \cdot \kappa_L` with $`1 - 2 a c \ne 0` implements the completed
  degree derivation $`t \, d/dt` as an inner derivation of {forward_lean}`Û`
  ({forward}`TauCeti.CurrentAlgebra.innerDerivation_sugawaraDegree`). Consequently, when
  $`\Phi = c \cdot \kappa_L` and $`1 - 2 a c \ne 0`, every element of the completed center
  $`Z(\hat{U})` is annihilated by $`t \, d/dt`
  ({forward (full := TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_eq_zero_of_mem_center)}`CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_eq_zero_of_mem_center`),
  in contrast to the critical level where $`S_n \in Z(\hat{U})` has degree $`n`.

## Main definitions

* {forward}`TauCeti.CurrentAlgebra.sugawaraDegree`: the Sugawara degree element $`D_{\kappa} = -L_0`
  in {forward_lean}`Û`.

## Main results

* {forward}`TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_sugawaraMode`:
  $`t \, d/dt` acts by $`n` on $`S_n` at every level.
* {forward}`TauCeti.CurrentAlgebra.innerDerivation_sugawaraMode_of_eq_smul_killingForm`,
  {forward}`TauCeti.CurrentAlgebra.sugawaraMode_mul_sub_mul_of_eq_smul_killingForm`,
  {forward}`TauCeti.CurrentAlgebra.innerDerivation_sugawaraVirasoro`: for
  $`\Phi = c \cdot \kappa_L`, $`ad(S_m)` is $`(1 - 2 a c)` times the completed Witt vector field
  $`-t^{m+1} d/dt` on {forward_lean}`Û`, and away from the critical level ($`1 - 2 a c \ne 0`),
  $`ad(L_m)` equals $`-t^{m+1} d/dt`.
* {forward}`TauCeti.CurrentAlgebra.innerDerivation_sugawaraDegree`: for $`\Phi = c \cdot \kappa_L`
  away from the critical level ($`1 - 2 a c \ne 0`), $`D_{\kappa}` implements the completed degree
  derivation $`t \, d/dt` as an inner derivation of {forward_lean}`Û`.
* {forward (full := TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_eq_zero_of_mem_center)}`CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_eq_zero_of_mem_center`:
  for $`\Phi = c \cdot \kappa_L` away from the critical level ($`1 - 2 a c \ne 0`), $`t \, d/dt`
  annihilates the completed center $`Z(\hat{U})`.

## References

* V. G. Kac, _Infinite-Dimensional Lie Algebras_, 3rd ed., §12.8.
* E. Frenkel, _Langlands Correspondence for Loop Groups_, §3.1.1 and §4.3.9.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

/-! ### Innerness of the Witt derivations and the Sugawara degree element -/

section Sugawara

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ιK[" x ", " m "]" =>
  toCompletedEnveloping Φ hΦ hΦs a
    (envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a (HahnSeries.single m (1 : K) ⊗ₜ[K] x))

/-- *The Sugawara degree element* $`D_{\kappa} = -L_0 = -(1 - 2 a c)^{-1} S_0` in $`\hat{U}`
(totalised to $`0` at the critical parameter $`1 - 2 a c = 0`). When $`\Phi = c \cdot \kappa_L` and
$`1 - 2 a c \ne 0`, it acts on current modes by $`[D_{\kappa}, z_k] = k z_k` and implements the
completed degree derivation $`t \, d/dt` as an inner derivation of $`\hat{U}`. -/
def sugawaraDegree (c : K) : Û :=
  -sugawaraVirasoro Φ hΦ hΦs a c 0

variable {Φ hΦ hΦs a}

/-- The Sugawara degree element is $`-L_0`. -/
theorem sugawaraDegree_def (c : K) :
    sugawaraDegree Φ hΦ hΦs a c = -sugawaraVirasoro Φ hΦ hΦs a c 0 :=
  (rfl)

/-- At the critical parameter $`1 - 2 \cdot a \cdot c = 0`, the totalised Sugawara degree element
vanishes. -/
@[simp]
theorem sugawaraDegree_eq_zero_of_one_sub_two_mul_eq_zero {c : K} (hc : 1 - 2 * a * c = 0) :
    sugawaraDegree Φ hΦ hΦs a c = 0 := by
  simp [sugawaraDegree_def, hc]

/-- *The completed degree derivation $`t \, d/dt` multiplies $`S_n` by {lean}`n`*, at every level
(including the critical level and $`a = 0`) and for every invariant symmetric form {lean}`Φ`. -/
@[simp]
theorem vectorFieldCompletedEnvelopingDerivation_single_one_sugawaraMode (n : ℤ) :
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single 1 1) : Module.End K Û)
        (sugawaraMode Φ hΦ hΦs a n) =
      n • sugawaraMode Φ hΦ hΦs a n := by
  rw [sugawaraMode_eq_sum (Module.finBasis K L), map_sum, Finset.smul_sum]
  simp only [vectorFieldCompletedEnvelopingDerivation_single_one_normalOrderedMode]

/-- *The completed degree derivation $`t \, d/dt` multiplies $`L_n` by {lean}`n`.* -/
@[simp]
theorem vectorFieldCompletedEnvelopingDerivation_single_one_sugawaraVirasoro (c : K) (n : ℤ) :
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single 1 1) : Module.End K Û)
        (sugawaraVirasoro Φ hΦ hΦs a c n) =
      n • sugawaraVirasoro Φ hΦ hΦs a c n := by
  rw [sugawaraVirasoro_def, map_smul,
    vectorFieldCompletedEnvelopingDerivation_single_one_sugawaraMode, smul_comm]

/-- *The Sugawara degree element $`D_{\kappa} = -L_0` has degree $`0` under $`t \, d/dt`.* -/
@[simp]
theorem vectorFieldCompletedEnvelopingDerivation_single_one_sugawaraDegree (c : K) :
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single 1 1) : Module.End K Û)
        (sugawaraDegree Φ hΦ hΦs a c) = 0 := by
  rw [sugawaraDegree_def, map_neg,
    vectorFieldCompletedEnvelopingDerivation_single_one_sugawaraVirasoro, zero_smul, neg_zero]

/-- *The inner derivation of $`S_m` is $`(1 - 2 a c)` times the completed Witt vector field
$`-t^{m+1} d/dt`*, for $`\Phi = c \cdot \kappa_L` at every level, including the critical level. -/
theorem innerDerivation_sugawaraMode_of_eq_smul_killingForm {c : K}
    (h : Φ = c • killingForm K L) (m : ℤ) :
    innerDerivation K (sugawaraMode Φ hΦ hΦs a m) =
      (1 - 2 * a * c) •
        vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (-HahnSeries.single (m + 1) 1) := by
  refine derivationLieAlgebra_ext_single Φ hΦ hΦs a
    (mem_continuousDerivationLieAlgebra.mp (innerDerivation_mem_continuousDerivationLieAlgebra K _))
    (derivationLieAlgebra.continuous_smul (1 - 2 * a * c)
      (continuous_vectorFieldCompletedEnvelopingDerivation ..)) fun k z ↦ ?_
  simp only [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, SetLike.val_smul,
    LinearMap.smul_apply, vectorFieldCompletedEnvelopingDerivation_neg, NegMemClass.coe_neg,
    LinearMap.neg_apply,
    vectorFieldCompletedEnvelopingDerivation_single_add_one_envelopingι_single_tmul,
    ← Int.cast_smul_eq_zsmul K]
  rw [← neg_sub, toCompletedEnveloping_mul_sugawaraMode_sub_mul_of_eq_smul_killingForm h]
  module

/-- *Commutator form of the action of $`S_m` on $`\hat{U}`*: for $`\Phi = c \cdot \kappa_L`,
$`[S_m, x] = (1 - 2 a c) \cdot (-t^{m+1} d/dt)(x)` for every element {lean}`x` of the completed
enveloping algebra $`\hat{U}`. -/
theorem sugawaraMode_mul_sub_mul_of_eq_smul_killingForm {c : K}
    (h : Φ = c • killingForm K L) (m : ℤ) (x : Û) :
    sugawaraMode Φ hΦ hΦs a m * x - x * sugawaraMode Φ hΦ hΦs a m =
      (1 - 2 * a * c) •
        (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (-HahnSeries.single (m + 1) 1) :
          Module.End K Û) x := by
  have hd := congrArg (fun D : derivationLieAlgebra K Û ↦ (D : Module.End K Û) x)
    (innerDerivation_sugawaraMode_of_eq_smul_killingForm (hΦ := hΦ) (hΦs := hΦs) (a := a) h m)
  simpa only [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, SetLike.val_smul,
    LinearMap.smul_apply] using hd

/-- *For $`\Phi = c \cdot \kappa_L` away from the critical level ($`1 - 2 a c \ne 0`), $`L_m`
implements the completed Witt vector field $`-t^{m+1} d/dt` as an inner derivation of $`\hat{U}`.*
-/
theorem innerDerivation_sugawaraVirasoro {c : K}
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) (m : ℤ) :
    innerDerivation K (sugawaraVirasoro Φ hΦ hΦs a c m) =
      vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (-HahnSeries.single (m + 1) 1) := by
  rw [sugawaraVirasoro_def, map_smul, innerDerivation_sugawaraMode_of_eq_smul_killingForm h,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- *For $`\Phi = c \cdot \kappa_L` away from the critical level ($`1 - 2 a c \ne 0`), the Sugawara
degree element $`D_{\kappa} = -L_0` implements the completed degree derivation $`t \, d/dt` as an
inner derivation of $`\hat{U}`.* -/
theorem innerDerivation_sugawaraDegree {c : K}
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) :
    innerDerivation K (sugawaraDegree Φ hΦ hΦs a c) =
      vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single 1 1) := by
  rw [sugawaraDegree, map_neg, innerDerivation_sugawaraVirasoro h hc, zero_add,
    vectorFieldCompletedEnvelopingDerivation_neg, neg_neg]

/-- *Commutator form of Sugawara degree implementation*: for $`\Phi = c \cdot \kappa_L` away from
the critical level ($`1 - 2 a c \ne 0`), $`[D_{\kappa}, x] = (t d/dt)(x)` for every element
{lean}`x` of the completed enveloping algebra $`\hat{U}`. -/
theorem sugawaraDegree_mul_sub_mul {c : K}
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) (x : Û) :
    sugawaraDegree Φ hΦ hΦs a c * x - x * sugawaraDegree Φ hΦ hΦs a c =
      (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single 1 1) :
        Module.End K Û) x := by
  have hd := congrArg (fun D : derivationLieAlgebra K Û ↦ (D : Module.End K Û) x)
    (innerDerivation_sugawaraDegree h hc)
  simpa only [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def] using hd

/-- *The Sugawara degree element acts on current modes by $`[D_{\kappa}, z_k] = k z_k`*, whenever
$`\Phi = c \cdot \kappa_L` and $`1 - 2 a c \ne 0`. -/
theorem sugawaraDegree_mul_toCompletedEnveloping_sub_mul {c : K}
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) (z : L) (k : ℤ) :
    sugawaraDegree Φ hΦ hΦs a c * ιK[z, k] - ιK[z, k] * sugawaraDegree Φ hΦ hΦs a c =
      (k : K) • ιK[z, k] := by
  rw [sugawaraDegree_mul_sub_mul h hc,
    vectorFieldCompletedEnvelopingDerivation_single_one_envelopingι_single_tmul,
    Int.cast_smul_eq_zsmul]

/-- *The Sugawara degree element grades the Virasoro modes over any field*:
$`[D_{\kappa}, L_n] = n L_n` whenever $`\Phi = c \cdot \kappa_L` (including at $`1 - 2 a c = 0`,
where both $`D_{\kappa}` and $`L_n` vanish). -/
theorem sugawaraDegree_mul_sugawaraVirasoro_sub_mul {c : K}
    (h : Φ = c • killingForm K L) (n : ℤ) :
    sugawaraDegree Φ hΦ hΦs a c * sugawaraVirasoro Φ hΦ hΦs a c n -
        sugawaraVirasoro Φ hΦ hΦs a c n * sugawaraDegree Φ hΦ hΦs a c =
      (n : K) • sugawaraVirasoro Φ hΦ hΦs a c n := by
  by_cases hc : 1 - 2 * a * c = 0
  · simp [hc]
  · rw [sugawaraDegree_mul_sub_mul h hc,
      vectorFieldCompletedEnvelopingDerivation_single_one_sugawaraVirasoro,
      Int.cast_smul_eq_zsmul]

/-- *For $`\Phi = c \cdot \kappa_L` away from the critical level ($`1 - 2 a c \ne 0`), the completed
center $`Z(\hat{U})` is killed by the degree derivation $`t \, d/dt`*, because $`t \, d/dt` is the
inner derivation $`ad(D_{\kappa})`. -/
theorem vectorFieldCompletedEnvelopingDerivation_single_one_eq_zero_of_mem_center {c : K}
    (h : Φ = c • killingForm K L) (hc : 1 - 2 * a * c ≠ 0) {z : Û}
    (hz : z ∈ Subalgebra.center K Û) :
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single 1 1) :
      Module.End K Û) z = 0 := by
  rw [← sugawaraDegree_mul_sub_mul h hc, Subalgebra.mem_center_iff.1 hz, sub_self]

/-- *The completed level comparison preserves the Sugawara degree element.* -/
@[simp]
theorem levelCompletedEnvelopingEquiv_sugawaraDegree {Ψ : LinearMap.BilinForm K L}
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm)
    {k : K} (h : Ψ = k • Φ) (c : K) :
    levelCompletedEnvelopingEquiv hΦ hΦs hΨ hΨs h (sugawaraDegree Ψ hΨ hΨs 1 (k * c)) =
      sugawaraDegree Φ hΦ hΦs k c := by
  simp only [sugawaraDegree, map_neg, levelCompletedEnvelopingEquiv_sugawaraVirasoro]

end Sugawara

end TauCeti.CurrentAlgebra
