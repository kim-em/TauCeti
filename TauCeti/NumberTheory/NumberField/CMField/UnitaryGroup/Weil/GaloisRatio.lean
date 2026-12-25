/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois ratio of the finite multiplier

Let $`E` be a CM field with Weil data $`W`, splitting character $`\upsilon`, and finite multiplier
$`\Delta_f` ({name}`TauCeti.WeilData.finMultiplier`) on $`\operatorname{GL}_n(\mathbb{A}_f)`. For a
ring endomorphism $`\sigma` of $`\mathbb{C}`, the *Galois ratio* of
$`g \in \operatorname{GL}_n(\mathbb{A}_f)` is $`r_{\sigma}(g) = \sigma(\Delta_f(g)) / \Delta_f(g)`.
It is the factor by which a $`\sigma`-semilinear map of the space of data that scales the finite
Heisenberg translations moves the finite Weil operator of $`g` in the Galois law of the finite Weil
representation.

Since $`|\Delta_f(g)|^2 = [\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]` is a natural number,
$`\sigma` fixes $`\Delta_f(g) \operatorname{conj}(\Delta_f(g))` and
$`\Delta_f(g) / |\Delta_f(g)|^2`, the latter up to the factor $`r_{\sigma}(g)`. On the finite
unitary group $`G_f`, where $`\upsilon(\det g) \Delta_f(g) = \operatorname{conj}(\Delta_f(g))`, this
gives $`r_{\sigma}(g)^2 = \upsilon(\det g) / \sigma(\upsilon(\det g))`.

## Main definitions

* {forward}`TauCeti.WeilData.multiplierRatio`: the ratio
  $`r_{\sigma}(g) = \sigma(\Delta_f(g)) / \Delta_f(g)`.

## Main results

* {forward}`TauCeti.WeilData.map_finMultiplier_mul_conj`: $`\sigma` fixes
  $`\Delta_f(g) \operatorname{conj}(\Delta_f(g))`.
* {forward}`TauCeti.WeilData.map_finMultiplier_div_norm_sq`:
  $`\sigma(\Delta_f(g) / |\Delta_f(g)|^2) = r_{\sigma}(g) \Delta_f(g) / |\Delta_f(g)|^2`.
* {forward}`TauCeti.WeilData.multiplierRatio_sq`:
  $`r_{\sigma}(g)^2 = \upsilon(\det g) / \sigma(\upsilon(\det g))` for $`g \in G_f`.

## Attribution

Adapts the source's Galois ratio definition, its lemma that $`\sigma` fixes the conjugate product,
its lemma on the square of the ratio and its lemma on division by the squared norm in the source
file GaloisLaw.lean (under grh/src/Lib/Weil/DualPair) of grh-lean (revision
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Matrix.GeneralLinearGroup
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] (σ : ℂ →+* ℂ)

/-- The *Galois ratio* $`r_{\sigma}(g) = \sigma(\Delta_f(g)) / \Delta_f(g)` of the finite multiplier
$`\Delta_f` at $`g \in \operatorname{GL}_n(\mathbb{A}_f)`, for a ring endomorphism {lean}`σ` of
$`\mathbb{C}`. -/
def multiplierRatio (g : GL n 𝔸ᶠ[E]) : ℂ :=
  σ (W.finMultiplier g) / W.finMultiplier g

theorem multiplierRatio_def (g : GL n 𝔸ᶠ[E]) :
    W.multiplierRatio σ g = σ (W.finMultiplier g) / W.finMultiplier g := by
  rw [multiplierRatio]

/-- $`\sigma(\Delta_f(g)) = r_{\sigma}(g) \Delta_f(g)`. -/
theorem multiplierRatio_mul_finMultiplier (g : GL n 𝔸ᶠ[E]) :
    W.multiplierRatio σ g * W.finMultiplier g = σ (W.finMultiplier g) :=
  div_mul_cancel₀ _ (W.finMultiplier_ne_zero g)

theorem multiplierRatio_ne_zero (g : GL n 𝔸ᶠ[E]) : W.multiplierRatio σ g ≠ 0 :=
  div_ne_zero (map_ne_zero σ |>.mpr (W.finMultiplier_ne_zero g)) (W.finMultiplier_ne_zero g)

@[simp]
theorem multiplierRatio_one : W.multiplierRatio σ (1 : GL n 𝔸ᶠ[E]) = 1 := by
  simp [multiplierRatio]

@[simp]
theorem multiplierRatio_id (g : GL n 𝔸ᶠ[E]) : W.multiplierRatio (RingHom.id ℂ) g = 1 :=
  div_self (W.finMultiplier_ne_zero g)

/-- $`r_{\sigma}(k g k') = r_{\sigma}(g)` for {lean}`k`, $`k' \in \operatorname{GL}_n(\hat{O})`. -/
theorem multiplierRatio_integralGL_mul_mul_integralGL (k k' : GL n (integralAdeles (𝓞 E) E))
    (g : GL n 𝔸ᶠ[E]) :
    W.multiplierRatio σ (integralGL E n k * g * integralGL E n k') = W.multiplierRatio σ g := by
  rw [multiplierRatio, finMultiplier_integralGL_mul_mul_integralGL, multiplierRatio]

/-- $`r_{\sigma}(g) = 1` for {lean}`g` in the integral subgroup $`K_0` of $`G_f`. -/
theorem multiplierRatio_eq_one_of_mem {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ integralAdelicUnitaryGroup E n) : W.multiplierRatio σ (g : GL n 𝔸ᶠ[E]) = 1 := by
  rw [multiplierRatio, W.finMultiplier_eq_one_of_mem hg, map_one, div_one]

/-- {lean}`σ` fixes the natural number
$`|\Delta_f(g)|^2 = [\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]`. -/
theorem map_norm_finMultiplier_sq (g : GL n 𝔸ᶠ[E]) :
    σ ((‖W.finMultiplier g‖ : ℂ) ^ 2) = (‖W.finMultiplier g‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, norm_finMultiplier_sq, Complex.ofReal_natCast, map_natCast]

/-- {lean}`σ` fixes $`\Delta_f(g) \operatorname{conj}(\Delta_f(g)) = |\Delta_f(g)|^2`. -/
theorem map_finMultiplier_mul_conj (g : GL n 𝔸ᶠ[E]) :
    σ (W.finMultiplier g * conj (W.finMultiplier g)) =
      W.finMultiplier g * conj (W.finMultiplier g) := by
  rw [Complex.mul_conj', map_norm_finMultiplier_sq]

/-- $`\sigma(\Delta_f(g) / |\Delta_f(g)|^2) = r_{\sigma}(g) \Delta_f(g) / |\Delta_f(g)|^2`. -/
theorem map_finMultiplier_div_norm_sq (g : GL n 𝔸ᶠ[E]) :
    σ (W.finMultiplier g / (‖W.finMultiplier g‖ : ℂ) ^ 2) =
      W.multiplierRatio σ g * (W.finMultiplier g / (‖W.finMultiplier g‖ : ℂ) ^ 2) := by
  rw [map_div₀, map_norm_finMultiplier_sq, mul_div_assoc', multiplierRatio_mul_finMultiplier]

/-- *The square of the Galois ratio.* For $`g \in G_f`,
$`r_{\sigma}(g)^2 = \upsilon(\det g) / \sigma(\upsilon(\det g))`, where {lean}`det g` is read as the
idele with infinite part $`1`. -/
theorem multiplierRatio_sq {g : GL n 𝔸ᶠ[E]} (hg : g ∈ finiteAdelicUnitaryGroup E n) :
    W.multiplierRatio σ g ^ 2 =
      (W.υ.finitePart (det g) : ℂ) / σ (W.υ.finitePart (det g) : ℂ) := by
  set Δ := W.finMultiplier g
  set υ : ℂ := (W.υ.finitePart (det g) : ℂ)
  have hΔ : Δ ≠ 0 := W.finMultiplier_ne_zero g
  have hυ : σ υ ≠ 0 := map_ne_zero σ |>.mpr (Units.ne_zero _)
  -- `σ` fixes `Δ conj Δ = υ Δ²`.
  have h := W.map_finMultiplier_mul_conj σ g
  rw [← W.finitePart_upsilon_det_mul_finMultiplier hg, map_mul, map_mul] at h
  rw [multiplierRatio, div_pow, div_eq_div_iff (pow_ne_zero 2 hΔ) hυ]
  linear_combination h

end TauCeti.WeilData
