/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Sl2
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of $`sl_2` triples

This file records that extending scalars of a Lie algebra $`L` along a commutative algebra
$`R \to A` carries an $`sl_2` triple $`(h, e, f)` in $`L` to an $`sl_2` triple
$`(1 \otimes h, 1 \otimes e, 1 \otimes f)` in $`A \otimes_{R} L`, provided $`1 \otimes h \ne 0`.

## Main results

* {forward}`IsSl2Triple.baseChange`: scalar extension of an $`sl_2` triple to $`A \otimes_{R} L`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §7.2.
-/

public section

open scoped TensorProduct

/-- *Scalar extension of an $`sl_2` triple* to $`A \otimes_{R} L` when {lean}`(1 : A) ⊗ₜ[R] h ≠ 0`.
-/
theorem IsSl2Triple.baseChange {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] {h e f : L} (t : IsSl2Triple h e f)
    (hh : ((1 : A) ⊗ₜ[R] h : A ⊗[R] L) ≠ 0) :
    IsSl2Triple ((1 : A) ⊗ₜ[R] h) ((1 : A) ⊗ₜ[R] e) ((1 : A) ⊗ₜ[R] f) :=
  ⟨hh, by simp [t.lie_e_f], by simp [t.lie_h_e_nsmul], by
    simp [t.lie_h_f_nsmul, two_nsmul, TensorProduct.tmul_add, TensorProduct.tmul_neg]⟩
