/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Torsion.Lattice
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Torsion.TateModule

set_option doc.verso true

/-!
# Torsion of the circle through its exponential lattice

For $`n = 1` both sides of {name}`TauCeti.lieExpTorsionEquiv` vanish. For the circle, the
exponential lattice contains the period $`2\pi \cdot \operatorname{circleExpGenerator}`, and the
inverse of {name}`TauCeti.lieExpTorsionEquiv` sends its class to the primitive $`n`-th root of unity
{forward_lean}`Circle.exp (2 * Real.pi / (n : ℤ))`. Passing to the limit, the inverse of
{name}`TauCeti.lieExpTateModuleEquiv` sends the image of the period in the $`p`-adic completion of
the lattice to the compatible family of $`p^n`-th roots of unity
{forward_lean}`Circle.exp (2 * Real.pi / (p ^ n : ℕ))`.
-/

public section

noncomputable section

namespace TauCeti

open Real
open scoped Manifold

/-- *The circle Check*: the level-{lean}`n` torsion isomorphism of the circle sends the class of the
period $`2\pi` to {lean}`Circle.exp (2 * Real.pi / n)`, a primitive {lean}`n`-th root of unity. -/
theorem toMul_lieExpTorsionEquiv_symm_mk_two_pi_smul_circleExpGenerator (n : ℤ) (hn : n ≠ 0) :
    Additive.toMul ((lieExpTorsionEquiv (𝓡 1) Circle n hn).symm
      (Submodule.Quotient.mk ⟨_, two_pi_smul_circleExpGenerator_mem_lieExpLattice⟩) :
        Additive Circle) = Circle.exp (2 * π / n) := by
  rw [lieExpTorsionEquiv_symm_mk, toMul_ofMul, smul_smul, lieExp_circleExpGenerator, inv_mul_eq_div]

/-- *The case `n = 1`*: only the identity of the circle is killed by `1`, matching `Λ ⧸ 1Λ = 0`
through `TauCeti.lieExpTorsionEquiv`. -/
example : Subsingleton (Submodule.torsionBy ℤ (Additive Circle) 1) := by
  have : Subsingleton (QuotSMulTop (1 : ℤ) (lieExpLattice (I := 𝓡 1) (G := Circle))) := by
    rw [Submodule.Quotient.subsingleton_iff, one_smul]
  exact (lieExpTorsionEquiv (𝓡 1) Circle 1 one_ne_zero).toEquiv.subsingleton

/-- *The circle Check for the Tate module*: the inverse of the Tate-module isomorphism of the circle
sends the period $`2\pi` to the compatible family {lean}`Circle.exp (2 * Real.pi / (p ^ n : ℕ))` of
$`p^n`-th roots of unity. -/
theorem toMul_proj_lieExpTateModuleEquiv_symm_of_two_pi_smul_circleExpGenerator (p : ℕ)
    (hp : p ≠ 0) (n : ℕ) :
    Additive.toMul (TateModule.proj n ((lieExpTateModuleEquiv (𝓡 1) Circle p hp).symm
      (AdicCompletion.of _ _ ⟨_, two_pi_smul_circleExpGenerator_mem_lieExpLattice⟩)) :
        Additive Circle) = Circle.exp (2 * π / (p ^ n : ℕ)) := by
  rw [proj_lieExpTateModuleEquiv_symm p hp _
      (by rw [AdicCompletion.of_apply, Submodule.mkQ_apply]),
    toMul_ofMul, smul_smul, lieExp_circleExpGenerator, inv_mul_eq_div]

end TauCeti
