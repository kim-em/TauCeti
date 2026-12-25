/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.Topology.ContinuousMap.Clopen
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exact division on p-adic multiples

The multiples of $`p` form a clopen subset of $`\mathbb{Z}_p`. Multiplication by $`p` is a
homeomorphism from $`\mathbb{Z}_p` onto this subset, so its inverse extends continuously by zero to
all of $`\mathbb{Z}_p`. The resulting function {forward}`PadicInt.divideByP` divides exactly on
$`p\mathbb{Z}_p` and vanishes on the units.

This continuous partial division is used to construct the left inverse of Frobenius on bounded
p-adic measures.

## Main definitions

* {forward}`PadicInt.multiplesClopen`: the clopen subset $`p\mathbb{Z}_p`.
* {forward}`PadicInt.mulPHomeomorph`: multiplication by $`p`, as a homeomorphism onto
  $`p\mathbb{Z}_p`.
* {forward}`PadicInt.divideByP`: division by $`p` on $`p\mathbb{Z}_p`, extended by zero.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §3.5.5.
-/

public noncomputable section

open ContinuousMap TopologicalSpace

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The clopen subset $`p\mathbb{Z}_p` of p-adic integers divisible by {lean}`p`. -/
def multiplesClopen : Clopens ℤ_[p] where
  carrier := (toZMod : ℤ_[p] →+* ZMod p) ⁻¹' {0}
  isClopen' := IsClopen.preimage (isClopen_discrete {0}) continuous_toZMod

/-- A p-adic integer belongs to $`p\mathbb{Z}_p` exactly when it is divisible by {lean}`p`. -/
@[simp]
theorem mem_multiplesClopen_iff {x : ℤ_[p]} : x ∈ multiplesClopen p ↔ (p : ℤ_[p]) ∣ x := by
  exact toZMod_eq_zero_iff_dvd x

/-- Multiplication by {lean}`p` is a homeomorphism from $`\mathbb{Z}_p` onto the clopen subset
$`p\mathbb{Z}_p`. -/
def mulPHomeomorph : ℤ_[p] ≃ₜ multiplesClopen p := by
  let f : ℤ_[p] → multiplesClopen p := fun x ↦
    ⟨p * x, (mem_multiplesClopen_iff (p := p)).mpr ⟨x, rfl⟩⟩
  have hf : Continuous f := continuous_induced_rng.mpr (continuous_const.mul continuous_id)
  have hinj : Function.Injective f := fun x y h ↦ by
    apply mul_left_cancel₀ (NeZero.ne (p : ℤ_[p]))
    exact congrArg Subtype.val h
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := (mem_multiplesClopen_iff (p := p)).mp y.property
    exact ⟨x, Subtype.ext hx.symm⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  exact
    { toEquiv := e
      continuous_toFun := hf
      continuous_invFun := hf.continuous_symm_of_equiv_compact_to_t2 (f := e) }

/-- Multiplication by {lean}`p`, viewed in $`p\mathbb{Z}_p`, is the forward map of
{name}`mulPHomeomorph`. -/
@[simp]
theorem mulPHomeomorph_apply (x : ℤ_[p]) :
    mulPHomeomorph p x =
      ⟨p * x, (mem_multiplesClopen_iff (p := p)).mpr ⟨x, rfl⟩⟩ :=
  (rfl)

/-- The inverse homeomorphism divides a multiple of {lean}`p` by {lean}`p`. -/
@[simp]
theorem mulPHomeomorph_symm_apply_mul (x : ℤ_[p]) :
    (mulPHomeomorph p).symm
        ⟨p * x, (mem_multiplesClopen_iff (p := p)).mpr ⟨x, rfl⟩⟩ = x :=
  (mulPHomeomorph p).symm_apply_apply x

/-- Division by {lean}`p` as a continuous map from $`p\mathbb{Z}_p` to $`\mathbb{Z}_p`. -/
private def divideOnMultiples : C(multiplesClopen p, ℤ_[p]) :=
  ⟨(mulPHomeomorph p).symm, (mulPHomeomorph p).symm.continuous⟩

/-- Division by {lean}`p` on $`p\mathbb{Z}_p`, extended continuously by zero to the p-adic units. -/
def divideByP : C(ℤ_[p], ℤ_[p]) :=
  zeroExtendClopen ℤ_[p] (multiplesClopen p) (divideOnMultiples p)

/-- Exact division by {lean}`p`: dividing $`p \cdot x` recovers {lean}`x`. -/
@[simp]
theorem divideByP_mul (x : ℤ_[p]) : divideByP p (p * x) = x := by
  rw [divideByP, zeroExtendClopen_apply_mem (multiplesClopen p)
    (divideOnMultiples p) ((mem_multiplesClopen_iff (p := p)).mpr ⟨x, rfl⟩)]
  exact mulPHomeomorph_symm_apply_mul p x

/-- Multiplying the exact quotient by {lean}`p` recovers every multiple of {lean}`p`. -/
theorem mul_divideByP {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) : p * divideByP p x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [divideByP_mul]

/-- Exact division by {lean}`p` vanishes away from $`p\mathbb{Z}_p`. -/
@[simp]
theorem divideByP_of_not_dvd {x : ℤ_[p]} (hx : ¬(p : ℤ_[p]) ∣ x) : divideByP p x = 0 :=
  zeroExtendClopen_apply_not_mem (multiplesClopen p) (divideOnMultiples p)
    (by simpa using hx)

end PadicInt
