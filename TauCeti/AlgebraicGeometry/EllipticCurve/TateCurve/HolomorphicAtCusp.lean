/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm.WeaklyHolomorphic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.QExpansion
import TauCeti.RingTheory.Localization.Away.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphy at the cusp

Over the Laurent series $`\mathbb{Z}(\!(q)\!)` the Tate curve is elliptic, so every weakly
holomorphic modular form $`f \in \mathbb{Z}[a_1, a_2, a_3, a_4, a_6][\Delta^{-1}]`
({name}`WeierstrassCurve.IsWeaklyHolomorphicModularForm`) has a Tate expansion, its value under the
classifying homomorphism of {lean}`TauCeti.tateCurve.baseChange (LaurentSeries ℤ)`. This file proves
that the integral modular forms are exactly the weakly holomorphic modular forms that are
_holomorphic at the cusp_, those whose Tate expansion has no pole at $`q = 0`
({forward}`WeierstrassCurve.IsWeaklyHolomorphicModularForm.specializeElliptic_tateCurve_mem_range_iff`).
In particular a weakly holomorphic modular form of negative weight that is holomorphic at the cusp
vanishes
({forward (full := WeierstrassCurve.IsWeaklyHolomorphicModularForm.eq_zero_of_specializeElliptic_tateCurve_mem_range)}`IsWeaklyHolomorphicModularForm.eq_zero_of_specializeElliptic_tateCurve_mem_range`).
So among the weakly holomorphic modular forms, the Hopf-algebroid form of the sections of the powers
of the Hodge line on the stack of smooth curves, the integral ones, the sections on the stack of
stable curves, are cut out by the condition at the cusp; without it, $`\Delta^{-1}`, with Tate
expansion $`q^{-1} + 24 + \cdots`, would be admitted
({name}`TauCeti.tateCurve_Δ_inv_notMem_range_algebraMap`).

The proof writes $`f = p \Delta^{-n}` with $`p` an integral modular form
({name}`WeierstrassCurve.isWeaklyHolomorphicModularForm_iff`). As the Tate discriminant is $`q`
times a unit of $`\mathbb{Z}[\![q]\!]`, holomorphy says that the Tate expansion of $`p` is divisible
by $`q^n`, and then $`p` is $`\Delta^n` times an integral modular form
({name}`WeierstrassCurve.IsIntegralModularForm.exists_eq_Δ_pow_mul`).

## References

* N. M. Katz, _p-adic properties of modular schemes and modular forms_, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* P. Deligne, _Courbes elliptiques : formulaire d'après J. Tate_, in *Modular functions of one
  variable IV*, Lecture Notes in Math. 476, Springer, 1975.
-/

public section

open PowerSeries TauCeti IsLocalization.Away
open scoped LaurentSeries

namespace WeierstrassCurve

open Universal

variable {k : ℤ} {f : EllipticRing}

/-- *Holomorphy at the cusp.* A weakly holomorphic modular form {lean}`f` of weight {lean}`k` is the
image of an integral modular form, necessarily of weight {lean}`k` when $`f \ne 0`, exactly when its
Tate expansion in $`\mathbb{Z}(\!(q)\!)` is a power series in $`q`. -/
theorem IsWeaklyHolomorphicModularForm.specializeElliptic_tateCurve_mem_range_iff
    (hf : IsWeaklyHolomorphicModularForm k f) :
    (tateCurve.baseChange ℤ⸨X⸩).specializeElliptic f ∈ Set.range (algebraMap ℤ⟦X⟧ ℤ⸨X⸩) ↔
      ∃ p, IsIntegralModularForm k.toNat p ∧ f = algebraMap _ _ p := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, ?_⟩
  · obtain ⟨m, n, p, rfl, hp, rfl⟩ := isWeaklyHolomorphicModularForm_iff.mp hf
    -- The Tate expansion of `p` is `Δ(q)ⁿ P`, hence divisible by `qⁿ`.
    have hΔ' : (((tateCurve.baseChange ℤ⸨X⸩).Δ' : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) =
        algebraMap _ _ tateCurve.Δ := by
      rw [coe_Δ', baseChange, map_Δ]
    rw [map_mul, map_pow, specializeElliptic_algebraMap, specializeElliptic_invSelf,
      specialize_baseChange] at hP
    have hpP : tateCurve.specialize p = tateCurve.Δ ^ n * P := by
      refine IsLocalization.injective ℤ⸨X⸩
        (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := ℤ))) ?_
      have h : ((tateCurve.baseChange ℤ⸨X⸩).Δ' * ↑(tateCurve.baseChange ℤ⸨X⸩).Δ'⁻¹ : ℤ⸨X⸩) ^ n =
          1 := by
        rw [Units.mul_inv, one_pow]
      rw [map_mul, map_pow, hP, ← hΔ']
      linear_combination (-algebraMap ℤ⟦X⟧ ℤ⸨X⸩ (tateCurve.specialize p)) * h
    obtain ⟨u, -, -, hΔ⟩ := exists_tateCurve_Δ_eq_X_mul
    obtain ⟨p', hp', rfl⟩ := hp.exists_eq_Δ_pow_mul ⟨u ^ n * P, by rw [hpP, hΔ, mul_pow, mul_assoc]⟩
    have hf' : algebraMap _ EllipticRing (curve.Δ ^ n * p') * invSelf curve.Δ ^ n =
        algebraMap _ _ p' :=
      (eq_mul_invSelf_pow_iff.mpr (by rw [map_mul, map_pow, mul_comm])).symm
    rw [hf'] at hf ⊢
    by_cases h0 : algebraMap _ EllipticRing p' = 0
    · exact ⟨0, isIntegralModularForm_zero _, by rw [h0, map_zero]⟩
    · have := hf.inj_right h0 (isWeaklyHolomorphicModularForm_algebraMap_iff.mpr hp')
      exact ⟨p', by rwa [show (m - 12 * n : ℤ).toNat = m - 12 * n by omega], rfl⟩
  · rintro ⟨p, -, rfl⟩
    exact ⟨tateCurve.specialize p, by
      rw [specializeElliptic_algebraMap, specialize_baseChange]⟩

/-- *Holomorphic modular forms of negative weight vanish.* A weakly holomorphic modular form of
negative weight whose Tate expansion has no pole at the cusp is zero. -/
theorem IsWeaklyHolomorphicModularForm.eq_zero_of_specializeElliptic_tateCurve_mem_range
    (hf : IsWeaklyHolomorphicModularForm k f) (hk : k < 0)
    (h : (tateCurve.baseChange ℤ⸨X⸩).specializeElliptic f ∈ Set.range (algebraMap ℤ⟦X⟧ ℤ⸨X⸩)) :
    f = 0 := by
  obtain ⟨p, hp, rfl⟩ := hf.specializeElliptic_tateCurve_mem_range_iff.mp h
  by_contra h0
  have := hf.inj_right h0 (isWeaklyHolomorphicModularForm_algebraMap_iff.mpr hp)
  omega

end WeierstrassCurve
