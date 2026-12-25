/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.PeriodAlgebra
import TauCeti.NumberTheory.QuadraticOrder.Reduction
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit congruences in imaginary quadratic fields

Let $`K` be an imaginary quadratic field ({name}`NumberField.IsTotallyComplex` $`K`,
$`\operatorname{finrank}(\mathbb{Q}, K) = 2`) of discriminant $`D = \operatorname{discr}(K) < 0`.
Transporting {name}`QuadraticAlgebra.ker_unitsMap_quotient_span_natCast` along the period-algebra
presentation
{name (full := TauCeti.NumberField.exists_ringOfIntegers_periodAlgEquiv)}`exists_ringOfIntegers_periodAlgEquiv`
shows that the kernel of the monoid homomorphism
$`(\mathcal{O}_K)^\times \to (\mathcal{O}_K / (N))^\times` is $`\top` at $`N = 1`,
{name}`Subgroup.zpowers` of $`-1` at $`N = 2`, and $`\bot` for $`3 \le N`
({forward (full := TauCeti.NumberField.ker_unitsMap_ringOfIntegers_quotient_span_natCast)}`ker_unitsMap_ringOfIntegers_quotient_span_natCast`),
uniformly for all imaginary quadratic fields including $`D = -4` and $`D = -3`.

## References

* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §§2, 4.
* D. A. Cox, _Primes of the Form x² + ny²_, §7.
-/

public section

open Module NumberField Polynomial
open scoped NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

/-- Transport of {name}`QuadraticAlgebra.ker_unitsMap_quotient_span_natCast` along a
$`\mathbb{Z}`-algebra isomorphism {lean}`𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ a b` of negative discriminant.
-/
private theorem ker_unitsMap_ringOfIntegers_quotient_span_natCast_of_algEquiv {a b : ℤ}
    (e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ a b) (hd : QuadraticAlgebra.discr a b < 0)
    {N : ℕ} (hN : N ≠ 0) :
    (Units.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K)}) :
        𝓞 K →* 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})).ker =
      if N = 1 then ⊤ else if N = 2 then Subgroup.zpowers (-1) else ⊥ := by
  have hker := QuadraticAlgebra.ker_unitsMap_quotient_span_natCast hd hN
  let A := QuadraticAlgebra ℤ a b
  let eu : (𝓞 K)ˣ ≃* Aˣ := Units.mapEquiv e.toRingEquiv.toMulEquiv
  have hcomap :
      (Units.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K)}) :
          𝓞 K →* 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})).ker =
        (Units.map (Ideal.Quotient.mk (Ideal.span {(N : A)}) :
          A →* A ⧸ Ideal.span {(N : A)})).ker.comap eu.toMonoidHom := by
    ext u
    simp only [MonoidHom.mem_ker, Subgroup.mem_comap, Units.ext_iff, Units.coe_map,
      MonoidHom.coe_ofClass, Units.val_one,
      ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e w, by simpa [eu] using congrArg e hw⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa [eu] using congrArg e.symm hw⟩⟩
  rw [hcomap, hker]
  split_ifs with h1 h2
  · exact Subgroup.comap_top _
  · have heu : eu (-1) = -1 := Units.ext (by simp [eu])
    ext u
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, eu.injective (by simpa [heu] using hk)⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by simpa [heu] using congrArg eu hk⟩⟩
  · exact MonoidHom.ker_eq_bot_iff _ |>.mpr eu.injective

/-- *Kernel of the monoid homomorphism $`(\mathcal{O}_K)^\times \to (\mathcal{O}_K / (N))^\times` in
an imaginary quadratic field*: for $`N \ne 0`, the units of {lean}`𝓞 K` congruent to $`1` modulo
$`(N)` form $`\top` at $`N = 1`, {name}`Subgroup.zpowers` of $`-1` at $`N = 2`, and $`\bot` for
$`3 \le N`. -/
theorem ker_unitsMap_ringOfIntegers_quotient_span_natCast [NumberField K] [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) {N : ℕ} (hN : N ≠ 0) :
    (Units.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K)}) :
        𝓞 K →* 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})).ker =
      if N = 1 then ⊤ else if N = 2 then Subgroup.zpowers (-1) else ⊥ := by
  obtain ⟨e⟩ := exists_ringOfIntegers_periodAlgEquiv hK
  exact ker_unitsMap_ringOfIntegers_quotient_span_natCast_of_algEquiv e
    (by
      rw [QuadraticAlgebra.discr_ediv_emod (NumberField.discr_emod_four_eq_zero_or_one K)]
      exact IsTotallyComplex.discr_lt_zero hK) hN

end TauCeti.NumberField
