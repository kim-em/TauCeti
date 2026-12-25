/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Residue
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.PointMass
import scripts.DocRoles

set_option doc.verso true

/-!
# Vacuum combinations from functions modulo an ideal

Let $`W` be Weil data for a CM type of a CM field $`E`, $`S` a set of finite places disjoint from
its conjugate, $`N \ne \bot` an ideal of $`\mathcal{O}_E`, and $`\Psi` a complex function on
$`R_N^n`, where $`R_N = \hat{O} / N \hat{O}`. By finite Fourier inversion
({name}`TauCeti.WeilData.schrodingerOp_integralBoxResidueLift`), the datum named by $`\Psi` on the
integral vacuum is a finite combination of finite Heisenberg translates of the integral vacuum whose
coefficients are root-of-unity averages of $`\Psi` with denominator $`\#(R_N^n)`.

## Main results

* {forward}`TauCeti.WeilData.isVacuumCombination_schrodingerOp_integralBoxResidueLift_of_sum_le`: if
  $`\sum_a \|\sigma (\Psi a)\| \le B` for every $`\sigma : \mathbb{C} \simeq_{+*} \mathbb{C}`, the
  datum on $`\mathrm{vac}^\circ` is a vacuum combination of size $`B`.
* {forward}`TauCeti.WeilData.isVacuumCombination_schrodingerOp_integralBoxResidueLift`:
  a uniform bound $`\|\sigma (\Psi a)\| \le M` gives size $`\#(R_N^n) \cdot M`.
* {forward}`TauCeti.WeilData.isVacuumCombination_schrodingerOp_integralBoxResidueLift_single`:
  the point mass at one residue gives a vacuum combination of size $`1`.

## Provenance

Adapted from the source's admissible-combination lemma for the vacuum datum under a summed bound,
the source's vacuum-combination lemma for the vacuum datum, and
the source's admissible-combination lemma for the vacuum datum of an indicator in
[grh/src/New/UpperBound/Kernels/ThetaLiftGauge.lean][ThetaLiftGauge] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized to any set of places $`S` disjoint from its conjugate, any nonzero ideal $`N`, and
any scale $`c`.

[ThetaLiftGauge]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/ThetaLiftGauge.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}

local notation "O" => integralAdeles (𝓞 E) E

/-- If $`\sum_a \|\sigma (\Psi a)\| \le B` for every automorphism $`\sigma` of $`\mathbb{C}`, then
the datum named by the lift of {lean}`Ψ` applied to the integral vacuum is a vacuum combination of
size {lean}`B`.
-/
theorem isVacuumCombination_schrodingerOp_integralBoxResidueLift_of_sum_le
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (c : ℂ)
    {Ψ : (n → O ⧸ completedIdeal E N) → ℂ} {B : ℝ}
    (hB : ∀ σ : ℂ ≃+* ℂ, ∑ᶠ a, ‖σ (Ψ a)‖ ≤ B) :
    W.IsVacuumCombination c s B
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN Ψ) (W.integralVacuum c s)) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot N hN
  have := finite_quotient_completedIdeal E hN
  let := Fintype.ofFinite (O ⧸ completedIdeal E N)
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (K := E)
    (FractionalIdeal.mk0 E ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
  let u : (n → O ⧸ completedIdeal E N) → n → O := fun b i ↦ (b i).out
  let y (b : n → O ⧸ completedIdeal E N) : n → 𝔸ᶠ[E] :=
    star (projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (u b i : 𝔸ᶠ[E]))
  have hproj : W.projOn s S (W.integralVacuum c s) = W.integralVacuum c s := by
    rw [W.integralVacuum_def, map_smul, W.projOn_dataVacuum]
  rw [W.schrodingerOp_integralBoxResidueLift hc hN ht u (fun b i ↦ Ideal.Quotient.mk_out (b i)) Ψ,
    hproj]
  simp only [finsum_eq_sum_of_fintype]
  refine (IsVacuumCombination.sum (t := Finset.univ)
    (C := fun _ : n → O ⧸ completedIdeal E N ↦
      ((Nat.card (n → O ⧸ completedIdeal E N) : ℝ)⁻¹ * B) * 1)
    fun b _ ↦ (IsVacuumCombination.finHeisenbergOp_integralVacuum (W := W) (c := c) (s := s)
      (y b)).smul_of_le (C := (Nat.card (n → O ⧸ completedIdeal E N) : ℝ)⁻¹ * B) fun σ ↦ ?_).mono
      (le_of_eq ?_)
  · simp only [map_mul, map_inv₀, map_natCast, map_sum, norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    have hchar (z : O ⧸ completedIdeal E N) :
        ‖σ (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
          hN ht z : ℂ)‖ = 1 := by
      -- `Circle.coeHom_apply` is stated over `Submonoid.unitSphere ℂ`, not `Circle`.
      have hcoe (x : Circle) : Circle.coeHom x = (x : ℂ) := rfl
      simpa [MonoidHom.coe_compAddChar, hcoe] using
        ((σ.toMonoidHom.comp Circle.coeHom).compAddChar (completedIdealAddChar W.selfDualAddChar
          W.forall_selfDualAddChar_mul_eq_one_iff hN ht)).norm_apply z
    have hle : ∑ a, ‖σ (Ψ a) * σ (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff hN ht (-(a ⬝ᵥ b)) : ℂ)‖ = ∑ a, ‖σ (Ψ a)‖ :=
      Finset.sum_congr rfl fun a _ ↦ by rw [norm_mul, hchar, mul_one]
    rw [hle]
    simpa only [finsum_eq_sum_of_fintype] using hB σ
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← mul_assoc,
      ← Nat.card_eq_fintype_card, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

/-- If $`\|\sigma (\Psi a)\| \le M` for every automorphism $`\sigma` of $`\mathbb{C}` and every
residue vector $`a`, then the datum named by the lift of {lean}`Ψ` on the integral vacuum is a
vacuum combination of size $`\#(R_N^n) \cdot M`. -/
theorem isVacuumCombination_schrodingerOp_integralBoxResidueLift
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (c : ℂ)
    {Ψ : (n → O ⧸ completedIdeal E N) → ℂ} {M : ℝ}
    (hM : ∀ (σ : ℂ ≃+* ℂ) a, ‖σ (Ψ a)‖ ≤ M) :
    W.IsVacuumCombination c s (Nat.card (n → O ⧸ completedIdeal E N) * M)
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN Ψ) (W.integralVacuum c s)) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot N hN
  have := finite_quotient_completedIdeal E hN
  let := Fintype.ofFinite (O ⧸ completedIdeal E N)
  refine W.isVacuumCombination_schrodingerOp_integralBoxResidueLift_of_sum_le hc hN c fun σ ↦ ?_
  rw [finsum_eq_sum_of_fintype]
  simpa only [Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] using
    Finset.sum_le_card_nsmul Finset.univ (fun a ↦ ‖σ (Ψ a)‖) M (fun a _ ↦ hM σ a)

/-- The datum named by the lift of the point mass at one residue vector {lean}`a₀` on the integral
vacuum is a vacuum combination of size $`1`. -/
theorem isVacuumCombination_schrodingerOp_integralBoxResidueLift_single
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (c : ℂ)
    [DecidableEq (n → O ⧸ completedIdeal E N)] (a₀ : n → O ⧸ completedIdeal E N) :
    W.IsVacuumCombination c s 1
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN (Pi.single a₀ 1))
        (W.integralVacuum c s)) := by
  refine W.isVacuumCombination_schrodingerOp_integralBoxResidueLift_of_sum_le hc hN c fun σ ↦ ?_
  rw [finsum_eq_single _ a₀ fun a ha ↦ by simp [ha]]
  simp

end TauCeti.WeilData
