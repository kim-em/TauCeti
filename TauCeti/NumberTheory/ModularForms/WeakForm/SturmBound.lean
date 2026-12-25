/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A Sturm test for weak forms on $`\Gamma(N)`

Let $`f` be a weak form of weight $`k` on $`\Gamma(N)` such that $`f \Delta^m` is bounded at every
cusp, so that $`f \Delta^m` is a modular form of weight $`K = k + 12 m` on $`\Gamma(N)`, and let
$`B = \lfloor\max 0 (K [\operatorname{SL}_2(\mathbb{Z}) : \Gamma(N)]) / 12\rfloor` be its Sturm
bound in the parameter $`q_N = \exp(2 \pi i \tau / N)`, the strict width of $`\Gamma(N)` at
$`i\infty`; so $`B = 0` when $`K < 0`. In $`q_N` the discriminant has order $`N`
({name}`TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow`), so $`\Delta^m` has order
$`m N`. Since $`f \Delta^m` has no pole at $`i\infty`, the Laurent expansion of $`f` in $`q_N` has
no coefficient below $`-m N`. If its coefficients of index $`\mathcal{l}` with
$`-m N \le \mathcal{l} \le B - m N` all vanish, then $`f \Delta^m` vanishes to order greater than
$`B`, so it is zero by the Sturm bound {name}`ModularForm.sturm_bound_finiteIndex_SL2Z`, and so is
$`f` because $`\Delta` has no zeros on $`\mathbb{H}`. Boundedness of $`f \Delta^m` at every cusp is
needed, not only at $`i\infty`: a pole of $`f` at another cusp that $`\Delta^m` does not clear would
make $`f \Delta^m` fail to be a modular form.

## Main declarations

* {forward}`TauCeti.IsWeakForm.eq_zero_of_sturm_bound`: a weak form on $`\Gamma(N)` whose poles are
  cleared by $`\Delta^m` at every cusp, and whose Laurent coefficients at $`i\infty` vanish from
  $`-m N` up to $`B - m N`, is zero.

## References

* J. Sturm, _On the congruence of modular forms_, Number theory (New York, 1984–1985), Lecture
  Notes in Math. 1240, Springer, 1987, 275–280.
-/

public section

open UpperHalfPlane ModularForm CongruenceSubgroup
open TauCeti.UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti

variable {k : ℤ}

/-- *A Sturm test for weak forms on $`\Gamma(N)`.* Let {lean}`f` be a weak form of weight {lean}`k`
on $`\Gamma(N)` such that $`f \Delta^m` is bounded at every cusp, and let
$`B = \lfloor\max 0 ((k + 12 m) [\operatorname{SL}_2(\mathbb{Z}) : \Gamma(N)]) / 12\rfloor` be the
Sturm bound in weight $`k + 12 m` (so $`B = 0` when $`k + 12 m < 0`). If the Laurent coefficients of
{lean}`f` at $`i\infty` in $`q_N = \exp(2 \pi i \tau / N)` vanish at every index $`\mathcal{l}` with
$`-m N \le \mathcal{l} \le B - m N`, then $`f = 0`. The coefficients below $`-m N` vanish
automatically, since $`f \Delta^m` has no pole at $`i\infty`. -/
theorem IsWeakForm.eq_zero_of_sturm_bound {N : ℕ} [NeZero N] {f : ℍ → ℂ} (m : ℕ)
    (hf : IsWeakForm (Gamma N) k f)
    (hpole : ∀ g : SL(2, ℤ),
      IsBoundedAtImInfty ((f * discriminant ^ m) ∣[k + 12 * (m : ℤ)] g))
    (hcoeff : ∀ ℓ : ℤ, -(m : ℤ) * N ≤ ℓ →
      ℓ ≤ ((((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12 : ℕ) : ℤ) - m * N →
      (laurentQExpansion N f).coeff ℓ = 0) :
    f = 0 := by
  set B := ((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12
  have hΔm : IsWeakForm (Gamma N) (12 * m) (discriminant ^ m) := by
    have := (isWeakForm_discriminant.pow m).mono (le_top : Gamma N ≤ ⊤)
    rwa [mul_comm] at this
  -- `f Δᵐ` is a modular form of weight `k + 12 m` on `Γ(N)`
  obtain ⟨P, hP⟩ := exists_modularForm_coe_eq_iff.mpr ⟨hf.mul hΔm, hpole⟩
  have hPan : AnalyticAt ℂ (cuspFunction N P) 0 := by
    simpa [strictLevel_Gamma] using
      ModularFormClass.analyticAt_cuspFunction_slash (Γ := Gamma N) P 1
  have hL : laurentQExpansion N P =
      laurentQExpansion N f * laurentQExpansion N (discriminant ^ m) := by
    rw [hP, laurentQExpansion_mul hf.meromorphicAt_cuspFunction_level
      hΔm.meromorphicAt_cuspFunction_level]
  have hord : (laurentQExpansion N (discriminant ^ m)).orderTop = ((m * N : ℕ) : ℤ) := by simp
  -- the Laurent expansion of `f` has order greater than `B - m N`
  have hlt : (((B : ℤ) - m * N : ℤ) : WithTop ℤ) < (laurentQExpansion N f).orderTop := by
    by_contra! hle
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have h0 := (analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
      hPan.meromorphicAt).mp hPan
    rw [hL, HahnSeries.orderTop_mul, ← ho, hord] at h0
    have h0' : (0 : ℤ) ≤ o + ((m * N : ℕ) : ℤ) := by exact_mod_cast h0
    refine HahnSeries.coeff_orderTop_ne ho.symm (hcoeff o (by push_cast at h0'; linarith) ?_)
    exact WithTop.coe_le_coe.mp (ho ▸ hle)
  -- so `f Δᵐ` vanishes to order greater than `B` at `i∞`
  have hPord : ((B : ℤ) : WithTop ℤ) < (laurentQExpansion N P).orderTop := by
    rw [hL, HahnSeries.orderTop_mul, hord]
    calc ((B : ℤ) : WithTop ℤ) = (((B : ℤ) - m * N : ℤ) : WithTop ℤ) + ((m * N : ℕ) : ℤ) := by
          -- `WithTop ℤ` is not a ring, so `ring` cannot cancel `m N` there: prove the
          -- cancellation in `ℤ` and transport it along the coercion with `exact_mod_cast`
          exact_mod_cast (show (B : ℤ) = (B - m * N) + ((m * N : ℕ) : ℤ) by push_cast; ring)
      _ < _ := WithTop.add_lt_add_right WithTop.coe_ne_top hlt
  have hP0 : P = 0 := by
    refine ModularForm.sturm_bound_finiteIndex_SL2Z P (lt_of_lt_of_le
      (by exact_mod_cast Nat.lt_succ_self B) (PowerSeries.nat_le_order _ _ fun i hi ↦ ?_))
    have hi' : ((i : ℤ) : WithTop ℤ) < (laurentQExpansion N P).orderTop :=
      lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp hi) hPord
    have := HahnSeries.coeff_eq_zero_of_lt_orderTop hi'
    rwa [laurentQExpansion_of_analyticAt hPan, LaurentSeries.coeff_coe_powerSeries,
      ← strictWidthInfty_Gamma N] at this
  funext τ
  have hτ := congrFun hP τ
  rw [hP0] at hτ
  simpa [discriminant_ne_zero τ] using hτ.symm

end TauCeti
