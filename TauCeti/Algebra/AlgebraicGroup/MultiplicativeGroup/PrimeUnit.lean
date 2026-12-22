/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
public import TauCeti.Algebra.AlgebraicGroup.PrimeUnit
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Structure
import scripts.DocRoles

set_option doc.verso true

/-!
# Prime-units of the multiplicative group

For a prime $`l`, the $`l`-units of the multiplicative group $`\mathbb{G}_m` over $`\mathbb{Q}` are
exactly the rational numbers $`\pm l^n` with $`n \in \mathbb{Z}`. A rational point $`\gamma` with
unit $`u = \operatorname{pointsMulEquiv}(\gamma)` has relatively compact powers in
$`\mathbb{G}_m(\mathbb{Q}_v) = \mathbb{Q}_v^x` exactly when $`\|u\|_v = 1`
({name}`TauCeti.MultiplicativeGroup.isCompact_closure_zpowers_iff_norm_eq_one`), and a rational
number is a $`v`-adic unit at every prime $`v \ne l` exactly when it is $`\pm l^n`
({name}`Padic.forall_norm_rat_eq_one_iff_exists_zpow`).

The inverse powers matter: for a prime $`q \ne l`, the positive powers of $`q` are bounded in
$`\mathbb{Q}_q`, but $`q` is not an $`l`-unit, since $`q^{-n}` is unbounded.

## Main declarations

* {forward}`TauCeti.MultiplicativeGroup.isPrimeUnit_iff_exists_zpow`: the $`l`-units of
  $`\mathbb{G}_m(\mathbb{Q})` are the numbers $`\pm l^n`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, _Honda–Tate theory for Shimura varieties_, Duke Math.
  J. 171 (2022), §2.2.3.
-/

public section

open WithConv
open scoped LaurentPolynomial

namespace TauCeti.MultiplicativeGroup

/-- For a prime {lean}`l`, a rational point {lean}`γ` of the multiplicative group is an
{lean}`l`-unit exactly when its unit {lean}`pointsMulEquiv γ` is $`\pm l^n` for an integer $`n`. -/
theorem isPrimeUnit_iff_exists_zpow {l : ℕ} [Fact l.Prime] {γ : WithConv (ℚ[T;T⁻¹] →ₐ[ℚ] ℚ)} :
    HopfAlgebra.IsPrimeUnit l γ ↔
      ∃ n : ℤ, (pointsMulEquiv γ : ℚ) = (l : ℚ) ^ n ∨ (pointsMulEquiv γ : ℚ) = -(l : ℚ) ^ n := by
  -- At each prime `v`, compactness of the closure of the powers is `‖γ‖_v = 1`.
  have hv (v : ℕ) [Fact v.Prime] :
      IsCompact (closure (Subgroup.zpowers (AlgHom.mapValue (Algebra.ofId ℚ ℚ_[v]) γ) :
        Set (WithConv (ℚ[T;T⁻¹] →ₐ[ℚ] ℚ_[v])))) ↔
        ‖((pointsMulEquiv γ : ℚ) : ℚ_[v])‖ = 1 := by
    rw [isCompact_closure_zpowers_iff_norm_eq_one, pointsMulEquiv_mapValue, Units.coe_map]
    simp
  rw [← Padic.forall_norm_rat_eq_one_iff_exists_zpow, HopfAlgebra.isPrimeUnit_iff]
  exact ⟨fun h p hp ↦ (hv p).mp (h p hp), fun h v _ hv' ↦ (hv v).mpr (h ⟨v, Fact.out⟩ hv')⟩

end TauCeti.MultiplicativeGroup
