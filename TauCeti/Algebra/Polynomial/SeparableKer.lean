/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import TauCeti.RingTheory.Ideal.Radical
import scripts.DocRoles

set_option doc.verso true

/-!
# Radicality and root-determined vanishing for kernels of polynomial homomorphisms

Let $`K` be a field, $`A` a (not necessarily commutative) semiring, and $`\varphi` from $`K[X]` to
$`A` a ring homomorphism. If $`\ker \varphi` contains a separable polynomial $`S` that splits over
$`K` (e.g. when $`K` is algebraically closed), its principal generator $`G` is separable and splits
into distinct linear factors, so $`\varphi Q = 0` implies $`\varphi P = 0` for every $`P` vanishing
on all roots of $`Q` in $`K`. Taking $`S = X^n - 1` with $`(n : K) \ne 0` gives the finite-order
specialization ($`\varphi X^n = 1`), with {name}`Polynomial.aeval` corollaries for $`K`-algebras.
The underlying principal ideal squarefree-generator and radicality lemmas live in
{module}`TauCeti.RingTheory.Ideal.Radical`.

## Main results

* {forward}`RingHom.map_X_pow_sub_one_eq_zero`
* {forward}`Ideal.separable_generator`
* {forward}`RingHom.separable_generator_ker`
* {forward}`RingHom.map_eq_zero_of_isRoot_of_splits_of_separable`
* {forward}`RingHom.map_eq_zero_of_isRoot_of_separable`
* {forward}`RingHom.isRadical_ker_of_map_X_pow_eq_one`
* {forward}`RingHom.map_eq_zero_of_isRoot_of_map_X_pow_eq_one`
* {forward}`TauCeti.Polynomial.aeval_eq_zero_of_aeval_pow_eq_zero_of_squarefree`
* {forward}`TauCeti.Polynomial.aeval_eq_zero_of_isRoot_of_splits_of_separable`
* {forward}`TauCeti.Polynomial.aeval_eq_zero_of_isRoot_of_separable`
* {forward}`TauCeti.Polynomial.aeval_eq_zero_of_isRoot_of_pow_eq_one`

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file src/Lib/PadicHodge/Crystalline/Regularity.lean
(the source's lemma that a period map vanishes given its roots).
-/

public section

open Polynomial

/-- If a principal ideal {lean}`I` of $`R[X]` contains a separable polynomial {lean}`S`, then its
principal generator is separable. -/
theorem Ideal.separable_generator {R : Type*} [CommSemiring R] (I : Ideal R[X]) [I.IsPrincipal]
    {S : R[X]} (hS : S.Separable) (hSI : S ∈ I) :
    (Submodule.IsPrincipal.generator I).Separable :=
  hS.of_dvd ((Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hSI)

namespace RingHom

/-- If {lean}`φ : R[X] →+* A` satisfies {lean}`φ X ^ n = 1`, then {lean}`φ (X ^ n - 1) = 0`, even
when {lean}`A` is only a semiring. -/
theorem map_X_pow_sub_one_eq_zero {R A : Type*} [Ring R] [Semiring A] (φ : R[X] →+* A)
    {n : ℕ} (hX : φ X ^ n = 1) : φ (X ^ n - 1) = 0 := by
  rw [sub_eq_add_neg, map_add, map_pow, hX, ← map_one φ]
  exact map_add_eq_zero φ (add_neg_cancel (1 : R[X]))

/-- If a ring homomorphism {lean}`φ : R[X] →+* A` with principal kernel vanishes on a separable
polynomial {lean}`S`, then the principal generator of {lean}`RingHom.ker φ` is separable. -/
theorem separable_generator_ker {R A : Type*} [CommSemiring R] [Semiring A] (φ : R[X] →+* A)
    [(RingHom.ker φ).IsPrincipal] {S : R[X]} (hS : S.Separable) (hφS : φ S = 0) :
    (Submodule.IsPrincipal.generator (RingHom.ker φ)).Separable :=
  (RingHom.ker φ).separable_generator hS (RingHom.mem_ker.mpr hφS)

section Field

variable {K A : Type*} [Field K] [Semiring A] (φ : K[X] →+* A)

/-- If {lean}`φ : K[X] →+* A` vanishes on a separable polynomial {lean}`S` that splits over
{lean}`K`, and {lean}`φ Q = 0`, then {lean}`φ P = 0` for every polynomial {lean}`P` vanishing at all
roots of {lean}`Q` in {lean}`K`. -/
theorem map_eq_zero_of_isRoot_of_splits_of_separable {S P Q : K[X]}
    (hS : S.Separable) (hsplit : S.Splits) (hφS : φ S = 0) (hQ : φ Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · exact map_zero φ
  let G : K[X] := Submodule.IsPrincipal.generator (RingHom.ker φ)
  have hGS : G ∣ S :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd (RingHom.ker φ)).mp (RingHom.mem_ker.mpr hφS)
  have hGQ : G ∣ Q :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd (RingHom.ker φ)).mp (RingHom.mem_ker.mpr hQ)
  have hG_sep : G.Separable := φ.separable_generator_ker hS hφS
  have hG_split : G.Splits := hsplit.of_dvd hS.ne_zero hGS
  have hG_le : G.roots ≤ P.roots := by
    rw [Multiset.le_iff_subset (nodup_roots hG_sep)]
    intro x hx
    exact (mem_roots hP).mpr (hroots x ((isRoot_of_mem_roots hx).dvd hGQ))
  have hGP : G ∣ P := hG_split.dvd_of_roots_le_roots hG_sep.ne_zero hG_le
  exact RingHom.mem_ker.mp ((Submodule.IsPrincipal.mem_iff_generator_dvd (RingHom.ker φ)).mpr hGP)

/-- Over an algebraically closed field {lean}`K`, if {lean}`φ : K[X] →+* A` vanishes on a separable
polynomial {lean}`S` and on {lean}`Q`, then {lean}`φ P = 0` for every {lean}`P` vanishing at all
roots of {lean}`Q`. -/
theorem map_eq_zero_of_isRoot_of_separable [IsAlgClosed K] {S P Q : K[X]}
    (hS : S.Separable) (hφS : φ S = 0) (hQ : φ Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 :=
  φ.map_eq_zero_of_isRoot_of_splits_of_separable hS (IsAlgClosed.splits S) hφS hQ hroots

/-- If {lean}`φ : K[X] →+* A` satisfies {lean}`φ X ^ n = 1` with $`(n : K) \ne 0`, then
{lean}`RingHom.ker φ` is a radical ideal. -/
theorem isRadical_ker_of_map_X_pow_eq_one {n : ℕ} (hn : (n : K) ≠ 0) (hX : φ X ^ n = 1) :
    (RingHom.ker φ).IsRadical :=
  φ.isRadical_ker_of_map_squarefree_eq_zero (X_pow_sub_one_separable_iff.mpr hn).squarefree
    (φ.map_X_pow_sub_one_eq_zero hX)

/-- If {lean}`φ : K[X] →+* A` satisfies {lean}`φ X ^ n = 1` with $`(n : K) \ne 0`, $`X^n - 1` splits
over {lean}`K`, and {lean}`φ Q = 0`, then {lean}`φ P = 0` for every {lean}`P` vanishing at all roots
of {lean}`Q` in {lean}`K`. -/
theorem map_eq_zero_of_isRoot_of_map_X_pow_eq_one {n : ℕ} (hn : (n : K) ≠ 0)
    (hsplit : (X ^ n - 1 : K[X]).Splits) (hX : φ X ^ n = 1) {P Q : K[X]} (hQ : φ Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 :=
  φ.map_eq_zero_of_isRoot_of_splits_of_separable (X_pow_sub_one_separable_iff.mpr hn) hsplit
    (φ.map_X_pow_sub_one_eq_zero hX) hQ hroots

end Field

end RingHom

namespace TauCeti.Polynomial

section Aeval

variable {K A : Type*} [Field K] [Semiring A] [Algebra K A]

/-- If $`a : A` is annihilated by a squarefree polynomial $`S : K[X]`, then
{lean}`aeval a (P ^ n) = 0` implies {lean}`aeval a P = 0`. -/
theorem aeval_eq_zero_of_aeval_pow_eq_zero_of_squarefree {a : A} {S P : K[X]} {n : ℕ}
    (hS : Squarefree S) (haS : aeval a S = 0) (haP : aeval a (P ^ n) = 0) :
    aeval a P = 0 :=
  (aeval a).toRingHom.map_eq_zero_of_map_pow_eq_zero_of_squarefree hS haS haP

/-- If $`a : A` is annihilated by a separable polynomial $`S : K[X]` that splits over {lean}`K` and
by $`Q : K[X]`, then {lean}`aeval a P = 0` for every {lean}`P` vanishing at all roots of {lean}`Q`
in {lean}`K`. -/
theorem aeval_eq_zero_of_isRoot_of_splits_of_separable {a : A} {S P Q : K[X]}
    (hS : S.Separable) (hsplit : S.Splits) (haS : aeval a S = 0) (haQ : aeval a Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    aeval a P = 0 :=
  (aeval a).toRingHom.map_eq_zero_of_isRoot_of_splits_of_separable hS hsplit haS haQ hroots

/-- Over an algebraically closed field {lean}`K`, if $`a : A` is annihilated by a separable
polynomial $`S : K[X]` and by $`Q : K[X]`, then {lean}`aeval a P = 0` for every {lean}`P` vanishing
at all roots of {lean}`Q`. -/
theorem aeval_eq_zero_of_isRoot_of_separable [IsAlgClosed K] {a : A} {S P Q : K[X]}
    (hS : S.Separable) (haS : aeval a S = 0) (haQ : aeval a Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    aeval a P = 0 :=
  (aeval a).toRingHom.map_eq_zero_of_isRoot_of_separable hS haS haQ hroots

/-- If $`a : A` satisfies $`a^n = 1` with $`(n : K) \ne 0`, $`X^n - 1` splits over {lean}`K`, and
{lean}`aeval a Q = 0`, then {lean}`aeval a P = 0` for every {lean}`P` vanishing at all roots of
{lean}`Q` in {lean}`K`. -/
theorem aeval_eq_zero_of_isRoot_of_pow_eq_one {a : A} {n : ℕ} (hn : (n : K) ≠ 0)
    (hsplit : (X ^ n - 1 : K[X]).Splits) (ha : a ^ n = 1) {P Q : K[X]} (haQ : aeval a Q = 0)
    (hroots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    aeval a P = 0 :=
  (aeval a).toRingHom.map_eq_zero_of_isRoot_of_map_X_pow_eq_one hn hsplit (by simpa using ha)
    haQ hroots

end Aeval

end TauCeti.Polynomial
