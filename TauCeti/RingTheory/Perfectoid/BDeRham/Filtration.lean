/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`t`-adic filtration and Frobenius-shifted ring homomorphisms into $`B_{\mathrm{dR}}`

For a $`p`-adically complete ring $`R` with $`p` not a unit in $`R`, we define the $`a`-fold
Frobenius-shifted ring homomorphisms
{forward (full := TauCeti.shiftedToBDeRhamPlus)}`shiftedToBDeRhamPlus` and
{forward (full := TauCeti.shiftedToBDeRham)}`shiftedToBDeRham` from $`W(R^\flat)` into
$`\operatorname{BDeRhamPlus}(R, p)` and $`\operatorname{BDeRham}(R, p)`, together with the $`t`-adic
filtration $`\operatorname{bDeRhamFil}(ht, n) = t^n \cdot \operatorname{BDeRhamPlus}(R, p)` on
$`\operatorname{BDeRham}(R, p)` for any $`t \in \operatorname{BDeRhamPlus}(R, p)` that becomes a
unit in $`\operatorname{BDeRham}(R, p)`. When $`t` generates
$`\ker(\operatorname{fontaineThetaBDeRhamPlus}(R, p))` (for instance
$`t = \operatorname{toBDeRhamPlus}(R, p, \xi)` when
$`\ker(\operatorname{fontaineTheta}(R, p)) = (\xi)`), $`\operatorname{bDeRhamFil}(ht)` is the Hodge
filtration on $`\operatorname{BDeRham}(R, p)`. The filtration depends only on the associate class of
$`t`, is antitone and multiplicative, detects $`\varphi^a(\xi) \mid r` via $`\operatorname{Fil}^1`,
and sends $`r` with $`\varphi^a(\xi) \nmid r` to a unit of $`\operatorname{BDeRhamPlus}(R, p)` when
$`\operatorname{BDeRhamPlus}(R, p)` is local with maximal ideal
$`\ker(\operatorname{fontaineThetaBDeRhamPlus}(R, p))`.

## Provenance

Adapted from the source's Hodge filtration hodgeFil ([src/Lib/PadicHodge/TateSen.lean][TateSen]) and
the source's map phiInvToBdR, the source's lemma characterizing when the image of phiInvToBdR lies
in the first Hodge filtration step, the source's lemma on multiplying into the Hodge filtration by
elements not divisible by the shifted Frobenius of the generator
([src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean][KummerChartDeRham]) in [grh-lean](https://github.com/lsernau/grh-lean)
(commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized to Mathlib's native {name}`BDeRhamPlus`/{name}`BDeRham`.

[TateSen]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/TateSen.lean
[KummerChartDeRham]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal WittVector
open scoped nonZeroDivisors

namespace TauCeti

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The {lean}`a`-fold Frobenius-shifted ring homomorphism from $`W(R^\flat)` to
{lean}`BDeRhamPlus R p`, $`x \mapsto \varphi^{-a}(x)`. -/
noncomputable def shiftedToBDeRhamPlus (a : ℕ) : WittVector p (PreTilt R p) →+* BDeRhamPlus R p :=
  (toBDeRhamPlus R p).comp (WittVector.frobeniusEquiv p (PreTilt R p) ^ a).symm.toRingHom

/-- Evaluation of {name}`shiftedToBDeRhamPlus` via {name}`toBDeRhamPlus` and $`\varphi^{-a}`. -/
theorem shiftedToBDeRhamPlus_apply (a : ℕ) (x : WittVector p (PreTilt R p)) :
    shiftedToBDeRhamPlus R p a x =
      toBDeRhamPlus R p ((WittVector.frobeniusEquiv p (PreTilt R p) ^ a).symm x) :=
  (rfl)

/-- The {lean}`a`-fold Frobenius-shifted ring homomorphism from $`W(R^\flat)` to
{lean}`BDeRham R p`, $`\iota_a = \varphi^{-a}`. -/
noncomputable def shiftedToBDeRham (a : ℕ) : WittVector p (PreTilt R p) →+* BDeRham R p :=
  (algebraMap (BDeRhamPlus R p) (BDeRham R p)).comp (shiftedToBDeRhamPlus R p a)

/-- Evaluation of {name}`shiftedToBDeRham` via {name}`algebraMap` and {name}`shiftedToBDeRhamPlus`.
-/
theorem shiftedToBDeRham_apply (a : ℕ) (x : WittVector p (PreTilt R p)) :
    shiftedToBDeRham R p a x =
      algebraMap (BDeRhamPlus R p) (BDeRham R p) (shiftedToBDeRhamPlus R p a x) :=
  (rfl)

/-- {name}`fontaineThetaBDeRhamPlus` intertwines {name}`shiftedToBDeRhamPlus` with
{name (full := TauCeti.WittVector.fontaineThetaShifted)}`fontaineThetaShifted`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus (a : ℕ) (x : WittVector p (PreTilt R p)) :
    fontaineThetaBDeRhamPlus R p (shiftedToBDeRhamPlus R p a x) =
      algebraMap R (Localization.Away (p : R))
        (TauCeti.WittVector.fontaineThetaShifted R p a x) := by
  rw [shiftedToBDeRhamPlus_apply, fontaineThetaBDeRhamPlus_toBDeRhamPlus,
    TauCeti.WittVector.fontaineThetaShifted_apply]

section Filtration
variable {R p} {t : BDeRhamPlus R p}
  (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))

/-- The {lean}`t`-adic filtration
$`t^n \cdot \operatorname{BDeRhamPlus}(R, p) \subseteq \operatorname{BDeRham}(R, p)` attached to any
element {lean}`t : BDeRhamPlus R p` that becomes a unit in {lean}`BDeRham R p`. When {lean}`t`
generates $`\ker(\operatorname{fontaineThetaBDeRhamPlus}(R, p))` (e.g.
$`t = \operatorname{toBDeRhamPlus}(R, p, \xi)` for a generator $`\xi` of
$`\ker(\operatorname{fontaineTheta}(R, p))`), this is the Hodge filtration on {lean}`BDeRham R p`.
-/
noncomputable def bDeRhamFil (n : ℤ) : Submodule (BDeRhamPlus R p) (BDeRham R p) :=
  Submodule.span (BDeRhamPlus R p) {((ht.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p)}

/-- Membership in {lean}`bDeRhamFil ht n` is characterized as a {lean}`BDeRhamPlus R p`-multiple of
$`t^n`. -/
theorem mem_bDeRhamFil_iff {n : ℤ} {x : BDeRham R p} :
    x ∈ bDeRhamFil ht n ↔
      ∃ y : BDeRhamPlus R p,
        algebraMap (BDeRhamPlus R p) (BDeRham R p) y *
          ((ht.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p) = x := by
  simp only [bDeRhamFil, Submodule.mem_span_singleton, Algebra.smul_def]

/-- Associated elements {lean}`t` and {lean}`t'` define the same filtration on {lean}`BDeRham R p`.
-/
theorem bDeRhamFil_eq_of_associated {t' : BDeRhamPlus R p}
    (ht' : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t'))
    (h : Associated t t') (n : ℤ) : bDeRhamFil ht n = bDeRhamFil ht' n := by
  obtain ⟨u, rfl⟩ := h
  have hunit : ht'.unit = Units.map (algebraMap (BDeRhamPlus R p) (BDeRham R p)) u * ht.unit := by
    ext; simp [IsUnit.unit_spec, mul_comm]
  have hu : ((ht'.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p) =
      ((u ^ n : (BDeRhamPlus R p)ˣ) : BDeRhamPlus R p) •
        ((ht.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p) := by
    rw [hunit, mul_zpow, Units.val_mul, Algebra.smul_def, ← map_zpow, Units.coe_map]
    simp
  rw [bDeRhamFil, bDeRhamFil, hu, Submodule.span_singleton_smul_eq (u ^ n).isUnit]

/-- The zeroth filtration piece {lean}`bDeRhamFil ht 0` is the image of {lean}`BDeRhamPlus R p` in
{lean}`BDeRham R p`. -/
@[simp]
theorem bDeRhamFil_zero :
    bDeRhamFil ht 0 = LinearMap.range (Algebra.linearMap (BDeRhamPlus R p) (BDeRham R p)) := by
  ext x
  simp [mem_bDeRhamFil_iff]

/-- The {lean}`t`-adic filtration is decreasing:
$`\operatorname{bDeRhamFil}(ht, n) \le \operatorname{bDeRhamFil}(ht, m)` for $`m \le n`.
-/
theorem bDeRhamFil_antitone : Antitone (bDeRhamFil ht) := by
  refine antitone_int_of_succ_le fun k x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (mem_bDeRhamFil_iff ht).mp hx
  exact (mem_bDeRhamFil_iff ht).mpr ⟨y * t, by
    rw [map_mul, mul_assoc, zpow_add_one, Units.val_mul, ht.unit_spec,
      mul_comm (algebraMap _ _ t)]⟩

/-- The {lean}`t`-adic filtration is multiplicative:
$`\operatorname{Fil}^m \cdot \operatorname{Fil}^n \subseteq \operatorname{Fil}^{m+n}`. -/
theorem mul_mem_bDeRhamFil {m n : ℤ} {x y : BDeRham R p}
    (hx : x ∈ bDeRhamFil ht m) (hy : y ∈ bDeRhamFil ht n) : x * y ∈ bDeRhamFil ht (m + n) := by
  obtain ⟨a, rfl⟩ := (mem_bDeRhamFil_iff ht).mp hx
  obtain ⟨b, rfl⟩ := (mem_bDeRhamFil_iff ht).mp hy
  exact (mem_bDeRhamFil_iff ht).mpr ⟨a * b, by
    rw [map_mul, zpow_add, Units.val_mul]
    ring⟩

/-- When {lean}`BDeRhamPlus R p → BDeRham R p` is injective,
$`y \in \operatorname{bDeRhamFil}(ht, M)` iff $`t^M \mid y`. -/
theorem algebraMap_mem_bDeRhamFil_nat_iff
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p))) (M : ℕ)
    (y : BDeRhamPlus R p) :
    algebraMap (BDeRhamPlus R p) (BDeRham R p) y ∈ bDeRhamFil ht M ↔ t ^ M ∣ y := by
  have hpow : ((ht.unit ^ (M : ℤ) : (BDeRham R p)ˣ) : BDeRham R p) =
      algebraMap (BDeRhamPlus R p) (BDeRham R p) (t ^ M) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, ht.unit_spec, map_pow]
  rw [mem_bDeRhamFil_iff, hpow]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hinj ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rw [← hc, map_mul, mul_comm]
  · rw [hc, map_mul, mul_comm]

/-- When {lean}`t` generates $`\ker(\operatorname{fontaineThetaBDeRhamPlus}(R, p))` and
{lean}`BDeRhamPlus R p → BDeRham R p` is injective, {lean}`(y : BDeRhamPlus R p)` lies in
$`\operatorname{Fil}^1` iff {lean}`fontaineThetaBDeRhamPlus R p y = 0`. -/
theorem algebraMap_mem_bDeRhamFil_one_iff_fontaineThetaBDeRhamPlus_eq_zero
    (htker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t})
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p)))
    (y : BDeRhamPlus R p) :
    algebraMap (BDeRhamPlus R p) (BDeRham R p) y ∈ bDeRhamFil ht 1 ↔
      fontaineThetaBDeRhamPlus R p y = 0 := by
  rw [← Nat.cast_one, algebraMap_mem_bDeRhamFil_nat_iff ht hinj 1, pow_one,
    ← Ideal.mem_span_singleton, ← htker, RingHom.mem_ker]
end Filtration

section Shifted
variable {R p} {ξ : WittVector p (PreTilt R p)}

/-- When $`\ker(\operatorname{fontaineTheta}(R, p)) = (\xi)` and $`p \in R^0`,
$`\theta(\varphi^{-a} r) = 0` in $`R[1/p]` iff $`\varphi^a(\xi) \mid r`. -/
theorem fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus_eq_zero_iff
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) (hp : (p : R) ∈ R⁰)
    (a : ℕ) (r : WittVector p (PreTilt R p)) :
    fontaineThetaBDeRhamPlus R p (shiftedToBDeRhamPlus R p a r) = 0 ↔
      (WittVector.frobeniusEquiv p (PreTilt R p) ^ a) ξ ∣ r := by
  have hloc := IsLocalization.injective (Localization.Away (p : R)) (Submonoid.powers_le.mpr hp)
  rw [fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus, ← map_zero (algebraMap R _), hloc.eq_iff,
    TauCeti.WittVector.frobeniusEquiv_pow_dvd_iff_fontaineThetaShifted_eq_zero hξ]

/-- When $`\ker(\operatorname{fontaineTheta}(R, p)) = (\xi)`, $`p \in R^0`, and
{lean}`BDeRhamPlus R p → BDeRham R p` is injective, $`\iota_a(r) \in \operatorname{Fil}^1` iff
$`\varphi^a(\xi) \mid r`. -/
theorem shiftedToBDeRham_mem_bDeRhamFil_one_iff
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) (hp : (p : R) ∈ R⁰)
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p)))
    (a : ℕ) (r : WittVector p (PreTilt R p)) :
    shiftedToBDeRham R p a r ∈ bDeRhamFil (isUnit_algebraMap_toBDeRhamPlus R p hξ) 1 ↔
      (WittVector.frobeniusEquiv p (PreTilt R p) ^ a) ξ ∣ r := by
  rw [shiftedToBDeRham_apply,
    algebraMap_mem_bDeRhamFil_one_iff_fontaineThetaBDeRhamPlus_eq_zero _
      (ker_fontaineThetaBDeRhamPlus_eq_span R p hξ) hinj,
    fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus_eq_zero_iff hξ hp]

/-- If {lean}`BDeRhamPlus R p` is local with maximal ideal
$`\ker(\operatorname{fontaineThetaBDeRhamPlus}(R, p))` and $`\varphi^a(\xi) \nmid r`, then
{lean}`shiftedToBDeRhamPlus R p a r` is a unit of {lean}`BDeRhamPlus R p`. -/
theorem isUnit_shiftedToBDeRhamPlus_of_not_frobeniusEquiv_pow_dvd
    [IsLocalRing (BDeRhamPlus R p)] (hξ : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p)) (hp : (p : R) ∈ R⁰) {a : ℕ}
    {r : WittVector p (PreTilt R p)} (hr : ¬(WittVector.frobeniusEquiv p (PreTilt R p) ^ a) ξ ∣ r) :
    IsUnit (shiftedToBDeRhamPlus R p a r) := by
  exact (isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero R p hmax _).mpr
    ((fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus_eq_zero_iff hξ hp a r).not.mpr hr)
end Shifted

end TauCeti
