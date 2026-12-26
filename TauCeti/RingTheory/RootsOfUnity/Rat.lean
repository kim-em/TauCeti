/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.GroupTheory.Divisible.Rat

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.RootsOfUnity.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclotomic compatible systems of roots of unity

A compatible system of roots of unity in a commutative ring $`A` is a homomorphism
$`\chi \colon \operatorname{Multiplicative}(\mathbb{Q}) \to A^\times` with
$`\chi(\operatorname{ofAdd}(1)) = 1`.

## Main definitions and results

* {forward}`TauCeti.apply_ofAdd_one_eq_one_of_isRoot_cyclotomic`: a root of $`\Phi_n` at
  {forward_lean (ns := Multiplicative)}`ofAdd (n : ℚ)⁻¹` forces
  $`\chi(\operatorname{ofAdd}(1)) = 1`.
* {forward}`RingHom.ratRootLog`, {forward}`RingHom.ratRootLog_self`,
  {forward}`RingHom.ratRootLog_eq_zero_iff`: for a ring homomorphism $`\psi` from $`A` to $`K` into
  a domain with $`(n : K) \ne 0`, a cyclotomic system $`\varepsilon` induces an additive map from
  $`\ker(\operatorname{eval}(1))` to $`\operatorname{ZMod}(n)` sending $`\varepsilon` to $`1` with
  kernel $`\{\chi \mid \psi(\chi(1 / n)) = 1\}`.
* {forward}`RingHom.exists_zpow_inv_mul_apply_inv_natCast_eq_one`: over a domain $`K` with
  $`(n : K) \ne 0`, every compatible system differs from $`\varepsilon^i` by one sent to $`1` at
  $`1 / n`.
* {forward}`Submonoid.exists_mem_submonoid_and_exists_pow_eq`: over a domain {name}`Localization`
  $`S` with $`(n : \operatorname{Localization}(S)) \ne 0`, this ratio becomes an $`n`-th power after
  inverting some $`a \in S`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
647eeedb4f0aad9f7b0068b7d46818b5e505f4fe, Apache 2.0, Copyright 2026 Anthropic, PBC), file
src/Lib/Cohomology/ProjectiveLine/ChernClass.lean (the source's lemma that Tate-module values at
inverses are roots of unity, the source's Tate root definition, the source's lemma that the Tate
root of the Tate generator is primitive, the source's cohomological-equivalence lemma for the tensor
point of the Tate generator).
-/

public section

universe u

open Multiplicative

namespace TauCeti

/-- If {lean}`χ (ofAdd (n : ℚ)⁻¹)` is a root of $`\Phi_n`, then {lean}`χ (ofAdd 1) = 1`. -/
theorem apply_ofAdd_one_eq_one_of_isRoot_cyclotomic {A : Type*} [CommRing A]
    {χ : Multiplicative ℚ →* Aˣ} {n : ℕ}
    (hχ : (Polynomial.cyclotomic n A).IsRoot (χ (ofAdd (n : ℚ)⁻¹) : A)) : χ (ofAdd 1) = 1 := by
  nontriviality A
  have hn : n ≠ 0 := by rintro rfl; simp at hχ
  have hu : χ (ofAdd (n : ℚ)⁻¹) ^ n = 1 := Units.ext <| by
    simpa using Polynomial.isRoot_of_unity_of_root_cyclotomic (Nat.mem_divisors_self n hn) hχ
  rwa [χ.apply_inv_natCast_pow hn] at hu

end TauCeti

namespace RingHom

section DomainLog
variable {A K : Type*} [CommRing A] [CommRing K] [IsDomain K] {n : ℕ} [NeZero (n : K)]
  (ψ : A →+* K) (ε : Multiplicative ℚ →* Aˣ)
  (hε : (Polynomial.cyclotomic n A).IsRoot (ε (ofAdd (n : ℚ)⁻¹) : A))

/-- For {lean}`ψ : A →+* K` into a domain with $`(n : K) \ne 0` and a cyclotomic system {lean}`ε`,
the discrete logarithm from $`\ker(\operatorname{eval}(1))` to $`\operatorname{ZMod}(n)` with
respect to {lean}`ψ (ε (ofAdd (n : ℚ)⁻¹))`. -/
noncomputable def ratRootLog :
    Additive (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Aˣ) →* Aˣ).ker →+ ZMod n :=
  have : NeZero n := ⟨fun h ↦ NeZero.ne (n : K) (by simp [h])⟩
  let hprim : IsPrimitiveRoot (Units.map ψ.toMonoidHom (ε (ofAdd (n : ℚ)⁻¹))) n :=
    IsPrimitiveRoot.coe_units_iff.mp (Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic hε ψ)
  let evalRoot :
      (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Aˣ) →* Aˣ).ker →* rootsOfUnity n K :=
    { toFun := fun χ ↦ ⟨Units.map ψ.toMonoidHom (χ.val (ofAdd (n : ℚ)⁻¹)), by
        rw [mem_rootsOfUnity, ← map_pow,
          TauCeti.pow_apply_inv_natCast_eq_one (χ := χ.val) (MonoidHom.mem_ker.mp χ.property) n,
          map_one]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp) }
  hprim.zmodEquivRootsOfUnity.symm.toAddMonoidHom.comp evalRoot.toAdditive

/-- The discrete logarithm {lean}`ψ.ratRootLog ε hε` sends the generator {lean}`ε` to
{lean}`1 : ZMod n`. -/
@[simp] theorem ratRootLog_self :
    ψ.ratRootLog ε hε (Additive.ofMul ⟨ε, TauCeti.apply_ofAdd_one_eq_one_of_isRoot_cyclotomic hε⟩) =
      1 := by
  have : NeZero n := ⟨fun h ↦ NeZero.ne (n : K) (by simp [h])⟩
  let hprim : IsPrimitiveRoot (Units.map ψ.toMonoidHom (ε (ofAdd (n : ℚ)⁻¹))) n :=
    IsPrimitiveRoot.coe_units_iff.mp (Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic hε ψ)
  simpa [ratRootLog] using
    hprim.zmodEquivRootsOfUnity_symm_apply_pow 1 (by simpa using hprim.mem_rootsOfUnity)

/-- {lean}`χ` lies in the kernel of {lean}`ψ.ratRootLog ε hε` iff {lean}`ψ` sends
{lean}`χ.val (ofAdd (n : ℚ)⁻¹)` to $`1`. -/
@[simp] theorem ratRootLog_eq_zero_iff
    (χ : (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Aˣ) →* Aˣ).ker) :
    ψ.ratRootLog ε hε (Additive.ofMul χ) = 0 ↔ ψ (χ.val (ofAdd (n : ℚ)⁻¹) : A) = 1 := by
  have : NeZero n := ⟨fun h ↦ NeZero.ne (n : K) (by simp [h])⟩
  simp [ratRootLog, Subtype.ext_iff, Units.ext_iff]

include hε in
/-- Over {lean}`ψ : A →+* K` into a domain with $`(n : K) \ne 0`, every compatible system {lean}`χ`
differs from $`\varepsilon^i` by a system sent to $`1` at {lean}`ofAdd (n : ℚ)⁻¹`. -/
theorem exists_zpow_inv_mul_apply_inv_natCast_eq_one {χ : Multiplicative ℚ →* Aˣ}
    (hχ₁ : χ (ofAdd 1) = 1) : ∃ i : ℤ, ψ ((χ * (ε ^ i)⁻¹) (ofAdd (n : ℚ)⁻¹) : A) = 1 := by
  have hn : n ≠ 0 := fun h ↦ NeZero.ne (n : K) (by simp [h])
  have : NeZero n := ⟨hn⟩
  let ε' : (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Aˣ) →* Aˣ).ker :=
    ⟨ε, TauCeti.apply_ofAdd_one_eq_one_of_isRoot_cyclotomic hε⟩
  let i : ℤ := (ψ.ratRootLog ε hε (Additive.ofMul ⟨χ, hχ₁⟩)).val
  exact ⟨i, (ψ.ratRootLog_eq_zero_iff ε hε (⟨χ, hχ₁⟩ * (ε' ^ i)⁻¹)).mp (by simp [i, ε', map_zsmul])⟩
end DomainLog

end RingHom

namespace Submonoid

/-- If {lean}`Localization S` is a domain with {lean}`(n : Localization S) ≠ 0`, every compatible
system {lean}`χ` differs from $`\varepsilon^i` by a system becoming an {lean}`n`-th power along any
map inverting some $`a \in S`. -/
theorem exists_mem_submonoid_and_exists_pow_eq {A : Type*} [CommRing A]
    (S : Submonoid A) [IsDomain (Localization S)] {n : ℕ} [NeZero (n : Localization S)]
    {ε χ : Multiplicative ℚ →* Aˣ}
    (hε : (Polynomial.cyclotomic n A).IsRoot (ε (ofAdd (n : ℚ)⁻¹) : A)) (hχ₁ : χ (ofAdd 1) = 1) :
    ∃ (i : ℤ) (a : A), a ∈ S ∧
      ∀ {B : Type u} [CommRing B] (f : A →+* B), IsUnit (f a) →
        ∃ τ : Multiplicative ℚ →* Bˣ,
          τ (ofAdd 1) = 1 ∧ τ ^ n = (Units.map f.toMonoidHom).comp (χ * (ε ^ i)⁻¹) := by
  have hn0 : n ≠ 0 := fun h ↦ NeZero.ne (n : Localization S) (by simp [h])
  obtain ⟨i, hi⟩ :=
    (algebraMap A (Localization S)).exists_zpow_inv_mul_apply_inv_natCast_eq_one ε hε hχ₁
  obtain ⟨a, ha⟩ := IsLocalization.exists_of_eq (M := S)
    (hi.trans (map_one (algebraMap A (Localization S))).symm)
  refine ⟨i, a.val, a.property, fun {B} _ f hfa ↦
    (TauCeti.exists_pow_eq_iff_apply_inv_natCast_eq_one hn0).mpr (Units.ext ?_)⟩
  have hfa_mul : f a.val * f ((χ * (ε ^ i)⁻¹) (ofAdd (n : ℚ)⁻¹) : A) = f a.val * 1 := by
    simpa [map_mul, map_one] using congrArg f ha
  exact hfa.mul_left_cancel hfa_mul

end Submonoid
