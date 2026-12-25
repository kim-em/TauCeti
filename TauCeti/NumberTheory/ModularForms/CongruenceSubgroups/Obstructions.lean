/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Subgroup.IsSubnormal
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Principal
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Principal
import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ZMod
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Solvable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.CompositionFactors
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition-factor obstructions for principal modular quotients

This file establishes the Jordan–Hölder composition-factor obstructions that principal congruence
quotients place on congruence subgroups of $`\operatorname{SL}_2(\mathbb{Z})` and
$`\operatorname{PSL}_2(\mathbb{Z})` (order obstructions live in
{module}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Principal` and
{module}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Principal`):

* *Composition-factor obstructions*: if $`\Gamma(N) \le \Delta` (resp.
  $`\Gamma(N) \le \operatorname{liftSL}(\Gamma)`) with $`N \ne 0`, then every nonabelian simple
  subnormal section of $`\operatorname{SL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Delta)` (resp.
  $`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma)`) is isomorphic to
  $`\operatorname{PSL}_2(\mathbb{F}_{\mathcal{l}})` for a prime $`\mathcal{l} \ge 5` dividing $`N`
  (with level-free forms for arbitrary congruence subgroups, and prime-level divisibility
  $`\mathcal{l} \mid N` when $`\operatorname{PSL}_2(\mathbb{F}_{\mathcal{l}})` occurs).
* *Alternating and symmetric noncongruence criteria*: if
  $`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma)` admits
  $`\operatorname{alternatingGroup}(\alpha)` ({forward_lean}`6 ≤ Nat.card α`) as a subnormal section
  — in particular if it is isomorphic to $`A_n` or $`S_n` for $`n \ge 6` — then
  $`\operatorname{liftSL}(\Gamma)` is noncongruence.

Explicit fixed-level obstruction checks (e.g. at levels $`6, 8, 10, 11, 12`) live in
{module -checked}`TauCeti.Examples.NumberTheory.ModularForms.CongruenceSubgroups.Obstructions`.

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, GTM 228, Springer, 2005, §1.2.
* Goro Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton, 1971,
  §1.6.
* Klaus Wohlfahrt, _An extension of F. Klein's level concept_, Illinois J. Math. 8 (1964), 529–535.
* Ling Long, _Finite index subgroups of the modular group and their modular forms_, in *Modular
  Forms and String Duality*, Fields Inst. Commun. 54, Amer. Math. Soc., 2008, 83–102.
-/

public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups

namespace CongruenceSubgroup

/-! ### Composition-factor obstructions in $`\operatorname{SL}_2(\mathbb{Z})` -/

/-- *Level-{lean}`N` composition-factor obstruction in $`\operatorname{SL}_2(\mathbb{Z})`:* if
$`\Gamma(N) \le \Delta` with $`N \ne 0`, then every nonabelian simple subnormal section {lean}`S` of
$`\operatorname{SL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Delta)` is isomorphic to
{forward_lean}`PSL(2, ZMod ℓ)` for a prime $`\mathcal{l} \ge 5` dividing {lean}`N`. -/
theorem exists_prime_dvd_and_mulEquiv_of_Gamma_le {N : ℕ} (hN : N ≠ 0) {Δ : Subgroup SL(2, ℤ)}
    (h : Gamma N ≤ Δ) {S : Type*} [Group S] [IsSimpleGroup S] (hcomm : ¬ IsMulCommutative S)
    (hsec : TauCeti.HasSubnormalSection (SL(2, ℤ) ⧸ Δ.normalCore) S) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ N ∧ Nonempty (S ≃* PSL(2, ZMod ℓ)) :=
  exists_prime_dvd_psl_mulEquiv_of_hasSubnormalSection hN hcomm
    (hsec.of_surjective (slZModToQuotientNormalCore_surjective h))

/-- *Composition-factor obstruction for congruence subgroups of $`\operatorname{SL}_2(\mathbb{Z})`:*
if $`\Delta \le \operatorname{SL}_2(\mathbb{Z})` is a congruence subgroup, then every nonabelian
simple subnormal section {lean}`S` of
$`\operatorname{SL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Delta)` is isomorphic to
{forward_lean}`PSL(2, ZMod ℓ)` for some prime $`\mathcal{l} \ge 5`. -/
theorem compositionFactor_quotient_normalCore_of_isCongruenceSubgroup {Δ : Subgroup SL(2, ℤ)}
    (hΔ : IsCongruenceSubgroup Δ) {S : Type*} [Group S] [IsSimpleGroup S]
    (hcomm : ¬ IsMulCommutative S)
    (hsec : TauCeti.HasSubnormalSection (SL(2, ℤ) ⧸ Δ.normalCore) S) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ Nonempty (S ≃* PSL(2, ZMod ℓ)) :=
  let ⟨_, hN, hle⟩ := hΔ
  let ⟨ℓ, hℓ, h5, _, heq⟩ := exists_prime_dvd_and_mulEquiv_of_Gamma_le hN hle hcomm hsec
  ⟨ℓ, hℓ, h5, heq⟩

/-- *Noncongruence criterion via alternating subnormal sections in
$`\operatorname{SL}_2(\mathbb{Z})`:* if
$`\operatorname{SL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Delta)` admits
{lean}`alternatingGroup α` ({lean}`6 ≤ Nat.card α`) as a subnormal section, then {lean}`Δ` is not a
congruence subgroup. -/
theorem not_isCongruenceSubgroup_of_hasSubnormalSection_alternatingGroup {Δ : Subgroup SL(2, ℤ)}
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 6 ≤ Nat.card α)
    (hsec : TauCeti.HasSubnormalSection (SL(2, ℤ) ⧸ Δ.normalCore) (alternatingGroup α)) :
    ¬ IsCongruenceSubgroup Δ := fun ⟨_, hN, hle⟩ ↦
  Matrix.SpecialLinearGroup.not_hasSubnormalSection_alternatingGroup hN hα
    (hsec.of_surjective (slZModToQuotientNormalCore_surjective hle))

end CongruenceSubgroup

namespace TauCeti.CongruenceSubgroup

/-! ### Composition-factor obstructions in $`\operatorname{PSL}_2(\mathbb{Z})` -/

/-- *Level-{lean}`N` composition-factor obstruction in $`\operatorname{PSL}_2(\mathbb{Z})`:* if
{lean}`CongruenceSubgroup.Gamma N ≤ Γ.liftSL` with $`N \ne 0`, then every nonabelian simple
subnormal section {lean}`S` of
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma)` is isomorphic to
{forward_lean}`PSL(2, ZMod ℓ)` for a prime $`\mathcal{l} \ge 5` dividing {lean}`N`. -/
theorem exists_prime_dvd_and_mulEquiv_of_Gamma_le_liftSL {N : ℕ} (hN : N ≠ 0)
    {Γ : Subgroup PSL(2, ℤ)} (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL)
    {S : Type*} [Group S] [IsSimpleGroup S] (hcomm : ¬ IsMulCommutative S)
    (hsec : TauCeti.HasSubnormalSection (PSL(2, ℤ) ⧸ Γ.normalCore) S) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ N ∧ Nonempty (S ≃* PSL(2, ZMod ℓ)) :=
  CongruenceSubgroup.exists_prime_dvd_and_mulEquiv_of_Gamma_le hN h hcomm
    (hsec.congr_left Γ.quotientNormalCoreLiftSLEquiv.symm)

/-- *Composition-factor obstruction for projective congruence subgroups:* if {lean}`Γ.liftSL` is a
congruence subgroup of $`\operatorname{SL}_2(\mathbb{Z})`, then every nonabelian simple subnormal
section {lean}`S` of $`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma)` is
isomorphic to {forward_lean}`PSL(2, ZMod ℓ)` for some prime $`\mathcal{l} \ge 5`. -/
theorem compositionFactor_quotient_normalCore_of_isCongruenceSubgroup_liftSL
    {Γ : Subgroup PSL(2, ℤ)} (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ.liftSL)
    {S : Type*} [Group S] [IsSimpleGroup S] (hcomm : ¬ IsMulCommutative S)
    (hsec : TauCeti.HasSubnormalSection (PSL(2, ℤ) ⧸ Γ.normalCore) S) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ Nonempty (S ≃* PSL(2, ZMod ℓ)) :=
  CongruenceSubgroup.compositionFactor_quotient_normalCore_of_isCongruenceSubgroup hΓ hcomm
    (hsec.congr_left Γ.quotientNormalCoreLiftSLEquiv.symm)

/-- *Prime-level divisibility criterion:* if
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma)` admits
{lean}`PSL(2, ZMod ℓ)` ({lean}`ℓ` prime, $`5 \le \mathcal{l}`) as a subnormal section and
{lean}`CongruenceSubgroup.Gamma N ≤ Γ.liftSL` with $`N \ne 0`, then $`\mathcal{l} \mid N`. -/
theorem dvd_of_hasSubnormalSection_psl_zmod_of_Gamma_le_liftSL {N ℓ : ℕ} (hN : N ≠ 0)
    (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL)
    (hsec : TauCeti.HasSubnormalSection (PSL(2, ℤ) ⧸ Γ.normalCore) PSL(2, ZMod ℓ)) :
    ℓ ∣ N := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : IsSimpleGroup PSL(2, ZMod ℓ) :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard (F := ZMod ℓ)
      (by rw [Nat.card_zmod]; omega)
  have hnotcomm : ¬ IsMulCommutative PSL(2, ZMod ℓ) := fun _ ↦ by
    have := (TauCeti.Matrix.ProjectiveSpecialLinearGroup.isSolvable_fin_two_iff (F := ZMod ℓ)).mp
      inferInstance |>.2
    rw [Nat.card_zmod] at this; omega
  obtain ⟨q, hq, -, hqN, ⟨e⟩⟩ :=
    exists_prime_dvd_and_mulEquiv_of_Gamma_le_liftSL hN h hnotcomm hsec
  rwa [Matrix.ProjectiveSpecialLinearGroup.eq_of_fin_two_zmod_mulEquiv hℓ hq e]

/-! ### Alternating and symmetric monodromy noncongruence criteria -/

/-- *Alternating-section noncongruence theorem:* if
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma)` admits
{lean}`alternatingGroup α` ({lean}`6 ≤ Nat.card α`) as a subnormal section, then {lean}`Γ.liftSL` is
not a congruence subgroup of $`\operatorname{SL}_2(\mathbb{Z})`. -/
theorem not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_alternatingGroup
    {Γ : Subgroup PSL(2, ℤ)} {α : Type*} [Fintype α] [DecidableEq α] (hα : 6 ≤ Nat.card α)
    (hsec : TauCeti.HasSubnormalSection (PSL(2, ℤ) ⧸ Γ.normalCore) (alternatingGroup α)) :
    ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ.liftSL :=
  CongruenceSubgroup.not_isCongruenceSubgroup_of_hasSubnormalSection_alternatingGroup hα
    (hsec.congr_left Γ.quotientNormalCoreLiftSLEquiv.symm)

/-- *Alternating monodromy noncongruence theorem ($`A_n`, $`n \ge 6`):* if
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma) \simeq_{*} \operatorname{alternatingGroup}(\alpha)`
with {lean}`6 ≤ Nat.card α`, then {lean}`Γ.liftSL` is not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_liftSL_of_quotient_normalCore_mulEquiv_alternatingGroup
    {Γ : Subgroup PSL(2, ℤ)} {α : Type*} [Fintype α] [DecidableEq α] (hα : 6 ≤ Nat.card α)
    (e : (PSL(2, ℤ) ⧸ Γ.normalCore) ≃* alternatingGroup α) :
    ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ.liftSL :=
  not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_alternatingGroup hα
    ((TauCeti.HasSubnormalSection.refl (alternatingGroup α)).congr_left e.symm)

/-- *Symmetric monodromy noncongruence theorem ($`S_n`, $`n \ge 6`):* if
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma) \simeq_{*} \operatorname{Perm}(\alpha)`
with {lean}`6 ≤ Nat.card α`, then {lean}`Γ.liftSL` is not a congruence subgroup, because
$`\operatorname{alternatingGroup}(\alpha) \trianglelefteq \operatorname{Perm}(\alpha)` is a
nonabelian simple subnormal section not isomorphic to any
$`\operatorname{PSL}_2(\mathbb{F}_{\mathcal{l}})`. -/
theorem not_isCongruenceSubgroup_liftSL_of_quotient_normalCore_mulEquiv_perm
    {Γ : Subgroup PSL(2, ℤ)} {α : Type*} [Finite α] (hα : 6 ≤ Nat.card α)
    (e : (PSL(2, ℤ) ⧸ Γ.normalCore) ≃* Equiv.Perm α) :
    ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ.liftSL := by
  classical
  cases nonempty_fintype α
  exact not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_alternatingGroup hα <|
    ((TauCeti.HasSubnormalSection.refl (alternatingGroup α)).of_isSubnormal
      (inferInstance : (alternatingGroup α).Normal).isSubnormal).congr_left e.symm

end TauCeti.CongruenceSubgroup
