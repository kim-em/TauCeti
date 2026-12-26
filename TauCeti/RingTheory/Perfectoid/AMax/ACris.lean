/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Frobenius
public import TauCeti.RingTheory.Perfectoid.AMax

import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.RingTheory.AdicCompletion.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison between $`A_{\mathrm{cris}}` and $`A_{\max}`

For a perfect ring $`S` of characteristic $`p`, an element $`\varepsilon : S`, and $`\xi` =
{forward_lean (ns := TauCeti.Perfectoid)}`TauCeti.Perfectoid.xi p ε`, this file constructs the
canonical comparison maps between the principal Fontaine divided-power envelope
$`\operatorname{periodPDEnvelope}(p, \operatorname{WittVector}(p, S), \xi)` (and its $`p`-adic
completion {forward_lean (ns := TauCeti.Perfectoid)}`periodPDEnvelopeCompletion`, i.e.,
$`A_{\mathrm{cris}}`) and Colmez's period rings $`\operatorname{AMaxPre}(p, \varepsilon)`,
$`\operatorname{AMax}(p, \varepsilon)`, and $`\operatorname{BMaxPlus}(p, \varepsilon)`.

Because $`(p^n / n!) \in \mathbb{Z}_p` ({name}`PadicInt.dividedPowers` at $`p`), every divided-power
generator $`\xi^n / n! = (p^n / n!) \cdot (\xi / p)^n` lies in
$`\operatorname{AMaxPre}(p, \varepsilon) = W(S)[\xi/p]`, yielding an injective inclusion
{forward (full := TauCeti.Perfectoid.toAMaxPre)}`toAMaxPre`, which extends to a $`W(S)`-algebra map
$`\operatorname{toAMax} : A_{\mathrm{cris}} \to A_{\max}` on $`p`-adic completions (injectivity of
{forward (full := TauCeti.Perfectoid.toAMax)}`toAMax` is not proved here). Conversely, since
$`\varphi(\xi) \in p \cdot \operatorname{periodPDEnvelope}`
({name (full := TauCeti.periodPDEnvelope.algebraMap_frobeniusLift_mem_span_natCast)}`periodPDEnvelope.algebraMap_frobeniusLift_mem_span_natCast`),
Frobenius on {forward_lean (ns := TauCeti.Perfectoid)}`AMaxPre`,
{forward_lean (ns := TauCeti.Perfectoid)}`AMax`, and
{forward_lean (ns := TauCeti.Perfectoid)}`BMaxPlus` factors through
{forward (full := TauCeti.Perfectoid.toAMaxPre)}`toAMaxPre`,
{forward (full := TauCeti.Perfectoid.toAMax)}`toAMax`, and
{forward (full := TauCeti.Perfectoid.toBMaxPlus)}`toBMaxPlus` via
{forward (full := TauCeti.Perfectoid.frobeniusToACrisPre)}`frobeniusToACrisPre`,
{forward (full := TauCeti.Perfectoid.frobeniusToACris)}`frobeniusToACris`, and
{forward (full := TauCeti.Perfectoid.frobeniusToBCrisPlus)}`frobeniusToBCrisPlus`, giving the
Frobenius-image inclusions $`\varphi(A_{\max}) \subseteq \iota(A_{\mathrm{cris}})` and
$`\varphi(B^+_{\max}) \subseteq \iota(B_{\mathrm{cris}}^+)`.

## Main definitions and results

* {forward}`TauCeti.Perfectoid.coe_dp_eq_dpow_mul_xiDivP_pow`,
  {forward}`TauCeti.Perfectoid.periodPDEnvelope_le_aMaxPre`,
  {forward}`TauCeti.Perfectoid.toAMaxPre`, {forward}`TauCeti.Perfectoid.coe_toAMaxPre`,
  {forward}`TauCeti.Perfectoid.toAMaxPre_injective`, {forward}`TauCeti.Perfectoid.toAMaxPre_dp`: the
  $`W(S)`-algebra inclusion
  $`\operatorname{periodPDEnvelope}(p, \operatorname{WittVector}(p, S), \operatorname{xi}(p, \varepsilon)) \le \operatorname{AMaxPre}(p, \varepsilon)`
  with the explicit formula $`\xi^n / n! \mapsto (p^n / n!) \cdot (\xi / p)^n`.
* {forward}`TauCeti.Perfectoid.frobenius_mem_periodPDEnvelope`,
  {forward}`TauCeti.Perfectoid.frobeniusToACrisPre`,
  {forward}`TauCeti.Perfectoid.toAMaxPre_frobeniusToACrisPre`,
  {forward}`TauCeti.Perfectoid.frobeniusToACrisPre_toAMaxPre`,
  {forward}`TauCeti.Perfectoid.frobenius_toAMaxPre`: factorization of
  {name (full := TauCeti.Perfectoid.AMaxPre.frobenius)}`AMaxPre.frobenius` through
  {forward (full := TauCeti.Perfectoid.toAMaxPre)}`toAMaxPre` and Frobenius compatibility.
* {forward}`TauCeti.Perfectoid.toAMax`, {forward}`TauCeti.Perfectoid.toAMax_of`,
  {forward}`TauCeti.Perfectoid.toAMax_dp`, {forward}`TauCeti.Perfectoid.toAMax_unique`: the
  completed $`W(S)`-algebra comparison map from $`A_{\mathrm{cris}}` to $`A_{\max}` and its
  uniqueness from the dense image of the uncompleted envelope.
* {forward}`TauCeti.Perfectoid.frobeniusToACris`, {forward}`TauCeti.Perfectoid.frobeniusToACris_of`,
  {forward}`TauCeti.Perfectoid.frobeniusToACris_unique`,
  {forward}`TauCeti.Perfectoid.toAMax_frobeniusToACris`,
  {forward}`TauCeti.Perfectoid.frobeniusToACris_toAMax`,
  {forward}`TauCeti.Perfectoid.frobenius_toAMax`,
  {forward}`TauCeti.Perfectoid.range_frobenius_subset_range_toAMax`: factorization of
  {name (full := TauCeti.Perfectoid.AMax.frobenius)}`AMax.frobenius` through
  {forward (full := TauCeti.Perfectoid.toAMax)}`toAMax`, uniqueness, Frobenius compatibility, and
  $`\varphi(A_{\max}) \subseteq \iota(A_{\mathrm{cris}})`.
* {forward}`TauCeti.Perfectoid.toBMaxPlus`, {forward}`TauCeti.Perfectoid.toBMaxPlus_algebraMap`,
  {forward}`TauCeti.Perfectoid.toBMaxPlus_invSelf`,
  {forward}`TauCeti.Perfectoid.frobeniusToBCrisPlus`,
  {forward}`TauCeti.Perfectoid.frobeniusToBCrisPlus_algebraMap`,
  {forward}`TauCeti.Perfectoid.frobeniusToBCrisPlus_invSelf`,
  {forward}`TauCeti.Perfectoid.toBMaxPlus_frobeniusToBCrisPlus`,
  {forward}`TauCeti.Perfectoid.frobeniusToBCrisPlus_toBMaxPlus`,
  {forward}`TauCeti.Perfectoid.frobenius_toBMaxPlus`,
  {forward}`TauCeti.Perfectoid.range_frobenius_subset_range_toBMaxPlus`: rationalized comparison
  ring homomorphism from $`B_{\mathrm{cris}}^+` to $`B^+_{\max}`, Frobenius compatibility, and
  $`\varphi(B^+_{\max}) \subseteq \iota(B_{\mathrm{cris}}^+)`.

## References

* J.-M. Fontaine, _Le corps des périodes p-adiques_, Astérisque *223* (1994), §§2.2–2.3.
* P. Colmez, _Espaces de Banach de dimension finie_, J. Inst. Math. Jussieu *1* (2002), 331–439,
  §§4–5.
-/

public section

open _root_.WittVector DividedPowers Ideal Nat

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] (ε : S)

local notation "W" => WittVector p S
local notation "D" => periodPDEnvelope p (WittVector p S) (xi p ε)
local notation "Dhat" => periodPDEnvelopeCompletion p (WittVector p S) (xi p ε)

/-- In $`W(S)[1/p]`, the divided power $`\xi^n / n!` equals $`(p^n / n!) \cdot (\xi / p)^n`. -/
theorem coe_dp_eq_dpow_mul_xiDivP_pow (n : ℕ) :
    (periodPDEnvelope.dp p W (xi p ε) n : Localization.Away (p : W)) =
      algebraMap ℤ_[p] (Localization.Away (p : W))
          ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        (AMaxPre.xiDivP p ε : Localization.Away (p : W)) ^ n := by
  apply (PadicInt.isUnit_factorial_localizationAway p W n).mul_left_cancel
  have hc : (n ! : ℤ_[p]) * (PadicInt.dividedPowers p).dpow n (p : ℤ_[p]) = (p : ℤ_[p]) ^ n :=
    DividedPowers.factorial_mul_dpow_eq_pow (PadicInt.dividedPowers p)
      (Ideal.mem_span_singleton_self (p : ℤ_[p]))
  have hmul : (n ! : Localization.Away (p : W)) *
      algebraMap ℤ_[p] (Localization.Away (p : W))
        ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) =
      (p : Localization.Away (p : W)) ^ n := by
    rw [← map_natCast (algebraMap ℤ_[p] (Localization.Away (p : W))), ← map_mul, hc, map_pow,
      map_natCast]
  have hdp : (n ! : Localization.Away (p : W)) *
      (periodPDEnvelope.dp p W (xi p ε) n : Localization.Away (p : W)) =
      algebraMap W (Localization.Away (p : W)) (xi p ε) ^ n := by
    have h := congrArg (D).val (periodPDEnvelope.factorial_mul_dp p W (xi p ε) n)
    simpa only [map_mul, map_natCast, map_pow, Subalgebra.coe_val,
      Subalgebra.coe_algebraMap] using h
  have hxi : (p : Localization.Away (p : W)) * (AMaxPre.xiDivP p ε : Localization.Away (p : W)) =
      algebraMap W (Localization.Away (p : W)) (xi p ε) := by
    have h := congrArg (AMaxPre p ε).val (AMaxPre.natCast_mul_xiDivP p ε)
    simpa only [map_mul, map_natCast, Subalgebra.coe_val, Subalgebra.coe_algebraMap] using h
  rw [hdp, ← mul_assoc, hmul, ← mul_pow, hxi]

/-- Every divided-power generator $`\xi^n / n!` lies in
$`\operatorname{AMaxPre}(p, \varepsilon) = W(S)[\xi/p]`, since $`p^n / n! \in \mathbb{Z}_p`. -/
theorem periodPDEnvelope_le_aMaxPre : D ≤ AMaxPre p ε := by
  rw [periodPDEnvelope_le_iff]
  intro n
  rw [← periodPDEnvelope.coe_dp p W (xi p ε) n, coe_dp_eq_dpow_mul_xiDivP_pow p ε n,
    IsScalarTower.algebraMap_apply ℤ_[p] W (Localization.Away (p : W))]
  exact mul_mem (algebraMap_mem (AMaxPre p ε) _) (pow_mem (AMaxPre.xiDivP p ε).property n)

/-- Canonical $`W(S)`-algebra inclusion
from {lean}`periodPDEnvelope p (WittVector p S) (xi p ε)` to {lean}`AMaxPre p ε`. -/
noncomputable def toAMaxPre : D →ₐ[W] AMaxPre p ε :=
  Subalgebra.inclusion (periodPDEnvelope_le_aMaxPre p ε)

/-- {name}`toAMaxPre` commutes with the coercions into $`W(S)[1/p]`. -/
@[simp]
theorem coe_toAMaxPre (x : D) :
    ((toAMaxPre p ε x : AMaxPre p ε) : Localization.Away (p : W)) = x := by
  simp [toAMaxPre]

/-- {name}`toAMaxPre` is injective. -/
theorem toAMaxPre_injective : Function.Injective (toAMaxPre p ε) :=
  Subalgebra.inclusion_injective (periodPDEnvelope_le_aMaxPre p ε)

/-- Explicit formula $`\operatorname{toAMaxPre}(\xi^n / n!) = (p^n / n!) \cdot (\xi / p)^n`. -/
@[simp]
theorem toAMaxPre_dp (n : ℕ) :
    toAMaxPre p ε (periodPDEnvelope.dp p W (xi p ε) n) =
      algebraMap ℤ_[p] (AMaxPre p ε) ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        AMaxPre.xiDivP p ε ^ n := by
  ext
  simp only [coe_toAMaxPre, Subalgebra.coe_mul, Subalgebra.coe_pow]
  rw [IsScalarTower.algebraMap_apply ℤ_[p] W (AMaxPre p ε), Subalgebra.coe_algebraMap,
    ← IsScalarTower.algebraMap_apply ℤ_[p] W (Localization.Away (p : W))]
  exact coe_dp_eq_dpow_mul_xiDivP_pow p ε n

/-- For every {lean}`y : AMaxPre p ε`, {lean}`AMaxPre.frobenius p ε y` lies in
{name}`periodPDEnvelope`.
-/
theorem frobenius_mem_periodPDEnvelope (y : AMaxPre p ε) :
    ((AMaxPre.frobenius p ε y : AMaxPre p ε) : Localization.Away (p : W)) ∈ D := by
  have hxi : ((AMaxPre.frobenius p ε (AMaxPre.xiDivP p ε) : AMaxPre p ε) :
      Localization.Away (p : W)) ∈ D := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
      (periodPDEnvelope.algebraMap_frobeniusLift_mem_span_natCast p W (xi p ε)
        (WittVector.frobenius (p := p) (R := S)) (WittVector.isFrobeniusLift_frobenius p S))
    have hzeq : AMaxPre.frobenius p ε (AMaxPre.xiDivP p ε) = toAMaxPre p ε z :=
      AMaxPre.isSMulRegular_natCast p ε <| by
        have hmul : (p : AMaxPre p ε) * AMaxPre.frobenius p ε (AMaxPre.xiDivP p ε) =
            (p : AMaxPre p ε) * toAMaxPre p ε z := by
          have hmap := congrArg (toAMaxPre p ε) hz
          simp only [map_mul, map_natCast, AlgHom.commutes] at hmap
          simp [xiTilde_eq, WittVector.frobeniusEquiv_apply, hmap]
        exact hmul
    simpa only [hzeq, coe_toAMaxPre] using z.property
  let T : Subalgebra W (Localization.Away (p : W)) :=
    { ((D).toSubring.comap (Localization.awayNatCastMap p
        (WittVector.frobenius (p := p) (R := S)))) with
      algebraMap_mem' := fun a ↦ by
        rw [Subring.mem_carrier, Subring.mem_comap, Localization.awayNatCastMap_algebraMap]
        exact algebraMap_mem D (WittVector.frobenius a) }
  have hsub : AMaxPre p ε ≤ T := by
    rw [AMaxPre, Ideal.affineBlowup_span_pair_eq_adjoin, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe]
    simpa only [T, Subalgebra.mem_mk, Subring.mem_toSubsemiring, Subring.mem_comap,
      Subalgebra.mem_toSubring, ← AMaxPre.coe_xiDivP, ← AMaxPre.coe_frobenius] using hxi
  have hy : (y : Localization.Away (p : W)) ∈ T := hsub y.property
  simpa only [T, Subalgebra.mem_mk, Subring.mem_toSubsemiring, Subring.mem_comap,
    Subalgebra.mem_toSubring, ← AMaxPre.coe_frobenius] using hy

/-- Factorization of {name}`AMaxPre.frobenius` through {name}`toAMaxPre`, using
$`\varphi(\xi) \in p \cdot \operatorname{periodPDEnvelope}`. -/
noncomputable def frobeniusToACrisPre : AMaxPre p ε →+* D :=
  ((AMaxPre p ε).val.toRingHom.comp (AMaxPre.frobenius p ε)).codRestrict
    (D).toSubring (frobenius_mem_periodPDEnvelope p ε)

/-- {lean}`(toAMaxPre p ε).toRingHom.comp (frobeniusToACrisPre p ε) = AMaxPre.frobenius p ε`. -/
@[simp]
theorem toAMaxPre_frobeniusToACrisPre (y : AMaxPre p ε) :
    toAMaxPre p ε (frobeniusToACrisPre p ε y) = AMaxPre.frobenius p ε y :=
  Subtype.ext (by simp [frobeniusToACrisPre])

/-- {lean}`(frobeniusToACrisPre p ε).comp (toAMaxPre p ε).toRingHom` equals
{lean}`periodPDEnvelope.wittFrobenius p S (xi p ε)`. -/
@[simp]
theorem frobeniusToACrisPre_toAMaxPre (x : D) :
    frobeniusToACrisPre p ε (toAMaxPre p ε x) = periodPDEnvelope.wittFrobenius p S (xi p ε) x := by
  have h : (frobeniusToACrisPre p ε).comp (toAMaxPre p ε).toRingHom =
      periodPDEnvelope.wittFrobenius p S (xi p ε) := by
    apply periodPDEnvelope.ringHom_ext p W (xi p ε)
      (Subalgebra.isSMulRegular_factorial_localizationAway p _)
    intro a
    apply toAMaxPre_injective p ε
    simp [WittVector.frobeniusEquiv_apply]
  exact RingHom.congr_fun h x

/-- {name}`toAMaxPre` intertwines {name}`periodPDEnvelope.wittFrobenius` with
{name}`AMaxPre.frobenius`. -/
theorem frobenius_toAMaxPre (x : D) :
    AMaxPre.frobenius p ε (toAMaxPre p ε x) =
      toAMaxPre p ε (periodPDEnvelope.wittFrobenius p S (xi p ε) x) := by
  rw [← frobeniusToACrisPre_toAMaxPre, toAMaxPre_frobeniusToACrisPre]

/-- Canonical {lean}`p`-adically completed $`W(S)`-algebra comparison map from
{lean}`periodPDEnvelopeCompletion p (WittVector p S) (xi p ε)` to {lean}`AMax p ε`. -/
noncomputable def toAMax : Dhat →ₐ[W] AMax p ε :=
  AdicCompletion.mapₐ (toAMaxPre p ε) Ideal.span_natCast_le_comap

/-- {name}`toAMax` agrees with {name}`toAMaxPre` on the uncompleted envelope. -/
@[simp]
theorem toAMax_of (x : D) :
    toAMax p ε (algebraMap D Dhat x) =
      algebraMap (AMaxPre p ε) (AMax p ε) (toAMaxPre p ε x) :=
  AdicCompletion.mapₐ_of (toAMaxPre p ε) Ideal.span_natCast_le_comap x

/-- Explicit formula $`\operatorname{toAMax}(\xi^n / n!) = (p^n / n!) \cdot (\xi / p)^n` in
$`A_{\max}`. -/
theorem toAMax_dp (n : ℕ) :
    toAMax p ε (algebraMap D Dhat (periodPDEnvelope.dp p W (xi p ε) n)) =
      algebraMap ℤ_[p] (AMax p ε) ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        AMax.xiDivP p ε ^ n := by
  rw [toAMax_of, toAMaxPre_dp, map_mul, map_pow, AMax.algebraMap_xiDivP,
    ← IsScalarTower.algebraMap_apply ℤ_[p] (AMaxPre p ε) (AMax p ε)]

/-- Uniqueness of {name}`toAMax` among ring homomorphisms extending {name}`toAMaxPre` from the dense
image of the uncompleted envelope. -/
theorem toAMax_unique (g : Dhat →+* AMax p ε)
    (hg : ∀ x : D,
      g (algebraMap D Dhat x) = algebraMap (AMaxPre p ε) (AMax p ε) (toAMaxPre p ε x)) :
    g = (toAMax p ε).toRingHom := by
  have hle (f : Dhat →+* AMax p ε) :
      (Ideal.span {(p : D)}).map (algebraMap D Dhat) ≤
        (Ideal.span {(p : AMax p ε)}).comap f :=
    (Ideal.map_span_natCast _ p).le.trans Ideal.span_natCast_le_comap
  exact AdicCompletion.ringHom_ext (J := Ideal.span {(p : AMax p ε)})
    (Submodule.fg_span_singleton _) (hle g) (hle (toAMax p ε).toRingHom)
    (RingHom.ext fun x ↦ by simp [hg])

/-- Completed factorization of {name}`AMax.frobenius`, as a ring homomorphism from {lean}`AMax p ε`
to $`A_{\mathrm{cris}}`. -/
noncomputable def frobeniusToACris : AMax p ε →+* Dhat :=
  AdicCompletion.liftOfComplete (J := Ideal.span {(p : Dhat)})
    ((algebraMap D Dhat).comp (frobeniusToACrisPre p ε))
    (Ideal.map_span_natCast _ p).le

/-- {name}`frobeniusToACris` agrees with {name}`frobeniusToACrisPre` on {lean}`AMaxPre p ε`. -/
@[simp]
theorem frobeniusToACris_of (y : AMaxPre p ε) :
    frobeniusToACris p ε (algebraMap (AMaxPre p ε) (AMax p ε) y) =
      algebraMap D Dhat (frobeniusToACrisPre p ε y) :=
  AdicCompletion.liftOfComplete_algebraMap _ _ y

/-- Uniqueness of {name}`frobeniusToACris` among ring homomorphisms extending
{name}`frobeniusToACrisPre` from {lean}`AMaxPre p ε`. -/
theorem frobeniusToACris_unique (g : AMax p ε →+* Dhat)
    (hg : ∀ y : AMaxPre p ε,
      g (algebraMap (AMaxPre p ε) (AMax p ε) y) =
        algebraMap D Dhat (frobeniusToACrisPre p ε y)) :
    g = frobeniusToACris p ε := by
  apply AMax.ringHom_ext
  · intro a
    rw [IsScalarTower.algebraMap_apply W (AMaxPre p ε) (AMax p ε), hg, frobeniusToACris_of]
  · rw [← AMax.algebraMap_xiDivP, hg, frobeniusToACris_of]

/-- {lean}`(toAMax p ε).toRingHom.comp (frobeniusToACris p ε) = AMax.frobenius p ε`. -/
@[simp]
theorem toAMax_frobeniusToACris (y : AMax p ε) :
    toAMax p ε (frobeniusToACris p ε y) = AMax.frobenius p ε y := by
  have h : (toAMax p ε).toRingHom.comp (frobeniusToACris p ε) = AMax.frobenius p ε := by
    apply AMax.ringHom_ext
    · intro a
      simp [IsScalarTower.algebraMap_apply W (AMaxPre p ε) (AMax p ε)]
    · simp [← AMax.algebraMap_xiDivP]
  exact RingHom.congr_fun h y

/-- {lean}`(frobeniusToACris p ε).comp (toAMax p ε).toRingHom` equals
{lean}`periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)`. -/
@[simp]
theorem frobeniusToACris_toAMax (x : Dhat) :
    frobeniusToACris p ε (toAMax p ε x) =
      periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) x := by
  have h : (frobeniusToACris p ε).comp (toAMax p ε).toRingHom =
      periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) := by
    apply periodPDEnvelopeCompletion.wittFrobenius_unique
    intro y
    simp
  exact RingHom.congr_fun h x

/-- {name}`toAMax` intertwines {name}`periodPDEnvelopeCompletion.wittFrobenius` with
{name}`AMax.frobenius`. -/
theorem frobenius_toAMax (x : Dhat) :
    AMax.frobenius p ε (toAMax p ε x) =
      toAMax p ε (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε) x) := by
  rw [← frobeniusToACris_toAMax, toAMax_frobeniusToACris]

/-- The Frobenius-image inclusion $`\varphi(A_{\max}) \subseteq \iota(A_{\mathrm{cris}})`. -/
theorem range_frobenius_subset_range_toAMax :
    Set.range (AMax.frobenius p ε) ⊆ Set.range (toAMax p ε) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨frobeniusToACris p ε y, toAMax_frobeniusToACris p ε y⟩

/-- Rationalized comparison map (a ring homomorphism) from
$`B_{\mathrm{cris}}^+ = A_{\mathrm{cris}}[1/p]` to $`B^+_{\max} = A_{\max}[1/p]`. -/
noncomputable def toBMaxPlus : Localization.Away (p : Dhat) →+* BMaxPlus p ε :=
  Localization.awayNatCastMap p (toAMax p ε).toRingHom

/-- {name}`toBMaxPlus` extends {name}`toAMax` along {name}`algebraMap`. -/
@[simp]
theorem toBMaxPlus_algebraMap (x : Dhat) :
    toBMaxPlus p ε (algebraMap Dhat (Localization.Away (p : Dhat)) x) =
      algebraMap (AMax p ε) (BMaxPlus p ε) (toAMax p ε x) :=
  Localization.awayNatCastMap_algebraMap p (toAMax p ε).toRingHom x

/-- {name}`toBMaxPlus` sends $`1 / p` to $`1 / p`. -/
@[simp]
theorem toBMaxPlus_invSelf :
    toBMaxPlus p ε (IsLocalization.Away.invSelf (S := Localization.Away (p : Dhat)) (p : Dhat)) =
      IsLocalization.Away.invSelf (p : AMax p ε) :=
  Localization.awayNatCastMap_invSelf p (toAMax p ε).toRingHom

/-- Rationalized factorization (a ring homomorphism from $`B^+_{\max}` to $`B_{\mathrm{cris}}^+`) of
{name}`BMaxPlus.frobenius`. -/
noncomputable def frobeniusToBCrisPlus :
    BMaxPlus p ε →+* Localization.Away (p : Dhat) :=
  Localization.awayNatCastMap p (frobeniusToACris p ε)

/-- {name}`frobeniusToBCrisPlus` extends {name}`frobeniusToACris` along {name}`algebraMap`. -/
@[simp]
theorem frobeniusToBCrisPlus_algebraMap (x : AMax p ε) :
    frobeniusToBCrisPlus p ε (algebraMap (AMax p ε) (BMaxPlus p ε) x) =
      algebraMap Dhat (Localization.Away (p : Dhat)) (frobeniusToACris p ε x) :=
  Localization.awayNatCastMap_algebraMap p (frobeniusToACris p ε) x

/-- {name}`frobeniusToBCrisPlus` sends $`1 / p` to $`1 / p`. -/
@[simp]
theorem frobeniusToBCrisPlus_invSelf :
    frobeniusToBCrisPlus p ε (IsLocalization.Away.invSelf (S := BMaxPlus p ε) (p : AMax p ε)) =
      IsLocalization.Away.invSelf (p : Dhat) :=
  Localization.awayNatCastMap_invSelf p (frobeniusToACris p ε)

/-- {lean}`(toBMaxPlus p ε).comp (frobeniusToBCrisPlus p ε) = BMaxPlus.frobenius p ε`. -/
@[simp]
theorem toBMaxPlus_frobeniusToBCrisPlus (y : BMaxPlus p ε) :
    toBMaxPlus p ε (frobeniusToBCrisPlus p ε y) = BMaxPlus.frobenius p ε y := by
  have h : (toBMaxPlus p ε).comp (frobeniusToBCrisPlus p ε) = BMaxPlus.frobenius p ε := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : AMax p ε))
    ext x
    simp
  exact RingHom.congr_fun h y

/-- {lean}`(frobeniusToBCrisPlus p ε).comp (toBMaxPlus p ε)` equals the localized
{name}`periodPDEnvelopeCompletion.wittFrobenius`. -/
@[simp]
theorem frobeniusToBCrisPlus_toBMaxPlus (x : Localization.Away (p : Dhat)) :
    frobeniusToBCrisPlus p ε (toBMaxPlus p ε x) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)) x := by
  have h : (frobeniusToBCrisPlus p ε).comp (toBMaxPlus p ε) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : Dhat))
    ext y
    simp [Localization.awayNatCastMap_algebraMap]
  exact RingHom.congr_fun h x

/-- {name}`toBMaxPlus` intertwines the localized {name}`periodPDEnvelopeCompletion.wittFrobenius`
with {name}`BMaxPlus.frobenius`. -/
theorem frobenius_toBMaxPlus (x : Localization.Away (p : Dhat)) :
    BMaxPlus.frobenius p ε (toBMaxPlus p ε x) =
      toBMaxPlus p ε
        (Localization.awayNatCastMap p
          (periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)) x) := by
  rw [← frobeniusToBCrisPlus_toBMaxPlus, toBMaxPlus_frobeniusToBCrisPlus]

/-- The rationalized Frobenius-image inclusion
$`\varphi(B^+_{\max}) \subseteq \iota(B_{\mathrm{cris}}^+)`. -/
theorem range_frobenius_subset_range_toBMaxPlus :
    Set.range (BMaxPlus.frobenius p ε) ⊆ Set.range (toBMaxPlus p ε) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨frobeniusToBCrisPlus p ε y, toBMaxPlus_frobeniusToBCrisPlus p ε y⟩

end TauCeti.Perfectoid
