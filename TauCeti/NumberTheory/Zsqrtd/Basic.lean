/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about $`\mathbb{Z}\sqrt{d}`: the basis over $`\mathbb{Z}`, conjugation and ring maps

As an additive group $`\mathbb{Z}\sqrt{d}` is free of rank two, with basis $`1` and $`\sqrt{d}`, so
it is not cyclic.

The file also records elementary facts about conjugation $`a + b\sqrt{d} \mapsto a - b\sqrt{d}` and
ring maps out of $`\mathbb{Z}\sqrt{d}`, and that $`2` is not a unit of $`\mathbb{Z}\sqrt{d}`.

## Main definitions

* {forward}`Zsqrtd.basis`: the basis $`1`, $`\sqrt{d}` of $`\mathbb{Z}\sqrt{d}` over $`\mathbb{Z}`,
  with coordinates the real and imaginary parts; it makes $`\mathbb{Z}\sqrt{d}` a free and finite
  $`\mathbb{Z}`-module.

## Main results

* {forward}`Zsqrtd.not_isAddCyclic`: $`\mathbb{Z}\sqrt{d}` is not an additively cyclic group.
* {forward}`Zsqrtd.eq_or_eq_comp_starRingEnd`: two ring maps from $`\mathbb{Z}\sqrt{d}` to a
  commutative ring without zero divisors agree up to conjugation.
* {forward}`Zsqrtd.comp_starRingEnd_ne`: if $`2 \ne 0` and $`d \ne 0` in a commutative ring without
  zero divisors, no ring map from $`\mathbb{Z}\sqrt{d}` to it is invariant under conjugation.
* {forward}`Zsqrtd.span_two_ne_top`: $`2` is not a unit of $`\mathbb{Z}\sqrt{d}`.
-/

public section

namespace Zsqrtd

/-- The basis $`1`, $`\sqrt{d}` of $`\mathbb{Z}\sqrt{d}` over $`\mathbb{Z}`: the coordinates of $`x`
are {name}`Zsqrtd.re` of $`x` and {name}`Zsqrtd.im` of $`x`. -/
noncomputable def basis (d : ℤ) : Module.Basis (Fin 2) ℤ (ℤ√d) :=
  .ofEquivFun
    { toFun x := ![x.re, x.im]
      invFun v := ⟨v 0, v 1⟩
      map_add' x y := by ext i; fin_cases i <;> simp
      map_smul' n x := by ext i; fin_cases i <;> simp
      left_inv x := by ext <;> simp
      right_inv v := by ext i; fin_cases i <;> simp }

variable {d : ℤ}

@[simp]
theorem basis_repr_apply_zero (x : ℤ√d) : (basis d).repr x 0 = x.re := by
  simp [basis]

@[simp]
theorem basis_repr_apply_one (x : ℤ√d) : (basis d).repr x 1 = x.im := by
  simp [basis]

@[simp]
theorem basis_zero : basis d 0 = 1 := by
  ext <;> simp [basis]

@[simp]
theorem basis_one : basis d 1 = sqrtd := by
  ext <;> simp [basis]

instance instModuleFree : Module.Free ℤ (ℤ√d) := .of_basis (basis d)

instance instModuleFinite : Module.Finite ℤ (ℤ√d) := .of_basis (basis d)

/-! ### Conjugation and ring maps out of $`\mathbb{Z}\sqrt{d}` -/

/-- Conjugation sends $`\sqrt{d}` to $`-\sqrt{d}`. -/
@[simp]
theorem star_sqrtd : star (sqrtd : ℤ√d) = -sqrtd := by
  ext <;> simp

section RingHom

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- Two ring maps from $`\mathbb{Z}\sqrt{d}` to a commutative ring without zero divisors agree up to
conjugation: they send $`\sqrt{d}` to square roots of {lean}`d`, which agree up to sign. -/
theorem eq_or_eq_comp_starRingEnd (f g : ℤ√d →+* R) :
    g = f ∨ g = f.comp (starRingEnd (ℤ√d)) := by
  have h : g sqrtd * g sqrtd = f sqrtd * f sqrtd := by simp only [← map_mul, dmuld, map_intCast]
  refine (mul_self_eq_mul_self_iff.1 h).imp (hom_ext g f) fun h ↦ hom_ext _ _ ?_
  simp [h, starRingEnd_apply]

/-- If $`2 \ne 0` and $`d \ne 0` in a commutative ring without zero divisors, then no ring map from
$`\mathbb{Z}\sqrt{d}` to it is invariant under conjugation. -/
theorem comp_starRingEnd_ne (h2 : (2 : R) ≠ 0) (hd : (d : R) ≠ 0) (f : ℤ√d →+* R) :
    f.comp (starRingEnd (ℤ√d)) ≠ f := by
  intro h
  -- `f √d = -f √d` and `2 ≠ 0` give `f √d = 0`, so `d = f (√d * √d) = 0`
  have hf : f sqrtd = 0 := by
    simpa [starRingEnd_apply, neg_eq_iff_add_eq_zero, ← two_mul, h2] using congr($h sqrtd)
  exact hd <| by
    simpa only [map_mul, hf, mul_zero, map_intCast] using congr(f $(dmuld (d := d))).symm

end RingHom

/-- $`2` is not a unit of $`\mathbb{Z}\sqrt{d}`: the real part of $`2 z` is even. -/
theorem span_two_ne_top : Ideal.span {(2 : ℤ√d)} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  rintro ⟨u, hu⟩
  have hre := congrArg re u.val_inv
  simp only [hu, re_mul, re_ofNat, im_ofNat, Nat.cast_ofNat, mul_zero, zero_mul, add_zero,
    re_one] at hre
  omega

/-- *$`\mathbb{Z}\sqrt{d}` is not a cyclic group.* As an additive group $`\mathbb{Z}\sqrt{d}` is
free of rank two, with basis $`1` and $`\sqrt{d}`. -/
theorem not_isAddCyclic {d : ℤ} : ¬IsAddCyclic (ℤ√d) := by
  intro h
  -- `1 = a • g` and `√d = b • g` for a generator `g` give `b • 1 = a • √d`, whose imaginary part
  -- forces `a = 0`, and then `1 = 0 • g = 0`
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := ℤ√d)
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg 1)
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg sqrtd)
  have hab : b • (1 : ℤ√d) = a • sqrtd := by
    rw [← ha, ← hb, smul_smul, smul_smul, mul_comm]
  have him : 0 = a := by simpa using congrArg im hab
  rw [← him, zero_smul] at ha
  exact zero_ne_one ha

end Zsqrtd
