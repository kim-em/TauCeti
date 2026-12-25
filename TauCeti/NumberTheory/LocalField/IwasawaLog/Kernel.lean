/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.IwasawaLog.Basic
public import TauCeti.NumberTheory.LocalField.Logarithm
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.Basic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of the logarithm on the principal units of a finite extension of $`\mathbb{Q}_p`

Let $`K` be a finite extension of $`\mathbb{Q}_p`. The logarithm series converges on the principal
units $`U(K,1) = 1 + \mathcal{m}[K]` ({name}`TauCeti.hasSum_log_of_mem_unitFiltration_one`), it is a
homomorphism there ({name}`TauCeti.log_mul_of_mem_unitFiltration_one`), and it is
$`\mathbb{Z}_p`-linear for the $`p`-adic power module structure of $`U(K,1)`
({name}`TauCeti.principalUnitIwasawaLog`). This file shows that its kernel on $`U(K,1)` is the group
$`\mu_{p^{\infty}}(K)` of $`p`-power roots of unity of $`K`.

The kernel is read off from {name}`TauCeti.finiteExtensionIwasawaLog_eq_zero_iff`, whose kernel on
$`U(K,0)` consists of the elements of finite order, and from
{name}`TauCeti.mem_pPowerRootsOfUnity_of_mem_unitFiltration_one`, by which a principal unit of
finite order has $`p`-power order. Mathematically, every $`p`-power root of unity is a principal
unit, its reduction being a $`p`-power root of unity of the residue field of characteristic $`p`,
hence $`1`; and it has logarithm $`0`, since $`p^k \cdot \log \zeta = \log (\zeta^{p^k}) = 0`.
Conversely, if $`\log u = 0`, a power of $`u` lies in a step $`U(K,i)` with $`e < (p - 1) \cdot i`,
and the logarithm is injective there, so $`u` has finite order. For instance in $`\mathbb{Q}_2` the
root of unity $`-1` is a principal unit with $`\log (-1) = 0`: the logarithm on $`U(K,1)` need not
be injective.

## Main results

* {forward}`TauCeti.log_eq_zero_iff_mem_pPowerRootsOfUnity`: a principal unit has logarithm $`0`
  exactly when it is a $`p`-power root of unity.
* {forward}`TauCeti.ker_principalUnitIwasawaLog`: the kernel of the $`\mathbb{Z}_p`-linear logarithm
  on $`U(K,1)` is $`\mu_{p^{\infty}}(K)`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter II, §5.
* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, 2nd ed., Chapter IV, §1.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField NormedSpace

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
include p

/-- *The kernel of the logarithm on principal units.* On a finite extension {lean}`K` of
$`\mathbb{Q}_p`, a principal unit has logarithm $`0` exactly when it is a {lean}`p`-power root of
unity. -/
theorem log_eq_zero_iff_mem_pPowerRootsOfUnity {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    log (u : K) = 0 ↔ u ∈ pPowerRootsOfUnity p K := by
  have := charP_residueField K p
  rw [← finiteExtensionIwasawaLog_eq_log p hu,
    finiteExtensionIwasawaLog_eq_zero_iff p (unitFiltration_antitone (Nat.zero_le 1) hu)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [ringChar.eq 𝓀[K] p] using mem_pPowerRootsOfUnity_of_mem_unitFiltration_one hu h
  · obtain ⟨k, hk⟩ := (mem_pPowerRootsOfUnity_iff p K u).1 h
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, hk⟩

/-- The kernel of the $`\mathbb{Z}_p`-linear logarithm {name}`TauCeti.principalUnitIwasawaLog` on
$`U(K,1)` is the group of {lean}`p`-power roots of unity of {lean}`K`, which lies in $`U(K,1)` by
{name}`pPowerRootsOfUnity_le_unitFiltration_one`. -/
theorem ker_principalUnitIwasawaLog :
    let _ := charP_residueField K p
    let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
    (LinearMap.ker (principalUnitIwasawaLog K p)).toAddSubgroup =
      Subgroup.toAddSubgroup ((pPowerRootsOfUnity p K).subgroupOf (unitFiltration K 1)) := by
  let _ := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  ext u
  simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, principalUnitIwasawaLog_apply,
    finiteExtensionIwasawaLog_eq_log p u.toMul.property, Additive.mem_toAddSubgroup,
    Subgroup.mem_subgroupOf]
  exact log_eq_zero_iff_mem_pPowerRootsOfUnity p u.toMul.property

end TauCeti
