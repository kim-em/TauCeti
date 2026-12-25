/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Every
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvalues of Coxeter elements: $`\exp(2\pi i e / h)` over the exponents

For each exceptional type, the characteristic polynomial of the matrix of a Coxeter element on the
simple roots is a product of cyclotomic polynomials, so the complex eigenvalues of that matrix are
roots of unity ({name}`Matrix.mem_roots_charpoly_of_charpoly_eq_cyclotomic`). They are exactly the
$`\exp(2\pi i e / h)`, $`e` running over the exponents of the type, each with multiplicity one. This
matrix describes the action on the span of the roots; the roots need not span the weight space, and
on a larger space the element can have further eigenvalues. For each type the module provides both
the membership plus simplicity characterization
({forward}`TauCeti.Coxeter.eigenvalues_of_hasCartanType_E8` and its analogues for $`E_7`, $`E_6`,
$`F_4`, $`G_2`) and the packaged {lean}`Multiset ℂ` equality
({forward}`TauCeti.Coxeter.roots_charpoly_of_hasCartanType_E8_of_actsBy` and its analogues).

## Main definitions

* {forward}`TauCeti.Coxeter.e6Exponents` (and $`e_7`, $`e_8`, $`f_4`, $`g_2`): the exponents of the
  type.

## Main results

* {forward}`TauCeti.Coxeter.eigenvalues_of_hasCartanType_E8` (and $`E_7`, $`E_6`, $`F_4`, $`G_2`):
  the eigenvalues of the matrix of every Coxeter element on the simple roots, each simple.
* {forward}`TauCeti.Coxeter.roots_charpoly_of_hasCartanType_E8_of_actsBy` (and $`E_7`, $`E_6`,
  $`F_4`, $`G_2`): the complex eigenvalue multiset ({lean}`Multiset ℂ`) of the matrix of every
  Coxeter element on the simple roots.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. V, §6, and the plates of Ch. VI.
* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, Cambridge University Press (1990),
  § 3.16.
-/

public section

open Matrix Polynomial RootPairing TauCeti

namespace TauCeti.Coxeter

/-- The exponents of $`E_6`. -/
@[expose] def e6Exponents : List ℕ := [1, 4, 5, 7, 8, 11]

/-- The exponents of $`E_7`. -/
@[expose] def e7Exponents : List ℕ := [1, 5, 7, 9, 11, 13, 17]

/-- The exponents of $`E_8`. -/
@[expose] def e8Exponents : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]

/-- The exponents of $`F_4`. -/
@[expose] def f4Exponents : List ℕ := [1, 5, 7, 11]

/-- The exponents of $`G_2`. -/
@[expose] def g2Exponents : List ℕ := [1, 5]

/-- The exponents of $`E_8` are the residues modulo $`30` coprime to $`30`. -/
theorem e8Exponents_eq_filter : e8Exponents = (List.range 30).filter (Nat.Coprime · 30) := by
  decide

/-- The exponents of $`F_4` are the residues modulo $`12` coprime to $`12`. -/
theorem f4Exponents_eq_filter : f4Exponents = (List.range 12).filter (Nat.Coprime · 12) := by
  decide

/-- The exponents of $`G_2` are the residues modulo $`6` coprime to $`6`. -/
theorem g2Exponents_eq_filter : g2Exponents = (List.range 6).filter (Nat.Coprime · 6) := by
  decide

variable {ι R M N : Type*} [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] [IsDomain R]
  [CharZero R]

/-- *Eigenvalues of the matrix of every Coxeter element of type $`E_6` on the simple roots*:
$`\exp(2\pi i e / 12)` for the exponents $`e = 1, 4, 5, 7, 8, 11`, each once. -/
theorem eigenvalues_of_hasCartanType_E6 {b : P.Base} (h : HasCartanType P b .E6)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (∀ ζ : ℂ, ζ ∈ (W.map (Int.castRingHom ℂ)).charpoly.roots ↔
      ∃ e ∈ e6Exponents, Complex.exp (2 * Real.pi * Complex.I * (e / 12)) = ζ) ∧
      (W.map (Int.castRingHom ℂ)).charpoly.roots.Nodup := by
  have hc := charpoly_of_hasCartanType_E6_of_actsBy h hnd hall hW
  refine ⟨fun ζ => ?_, nodup_roots_charpoly_of_charpoly_eq_cyclotomic_mul (by norm_num) hc⟩
  have h4 : (4 : ℂ) / 12 = 1 / 3 := by norm_num
  have h8 : (8 : ℂ) / 12 = 2 / 3 := by norm_num
  rw [mem_roots_charpoly_of_charpoly_eq_cyclotomic_mul hc,
    show (List.range 12).filter (Nat.Coprime · 12) = [1, 5, 7, 11] by decide,
    show (List.range 3).filter (Nat.Coprime · 3) = [1, 2] by decide]
  simp only [e6Exponents, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, Nat.cast_one, Nat.cast_ofNat, h4, h8]
  tauto

/-- *Eigenvalues of the matrix of every Coxeter element of type $`E_7` on the simple roots*:
$`\exp(2\pi i e / 18)` for the exponents $`e = 1, 5, 7, 9, 11, 13, 17`, each once. -/
theorem eigenvalues_of_hasCartanType_E7 {b : P.Base} (h : HasCartanType P b .E7)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (∀ ζ : ℂ, ζ ∈ (W.map (Int.castRingHom ℂ)).charpoly.roots ↔
      ∃ e ∈ e7Exponents, Complex.exp (2 * Real.pi * Complex.I * (e / 18)) = ζ) ∧
      (W.map (Int.castRingHom ℂ)).charpoly.roots.Nodup := by
  have hc := charpoly_of_hasCartanType_E7_of_actsBy h hnd hall hW
  refine ⟨fun ζ => ?_, nodup_roots_charpoly_of_charpoly_eq_cyclotomic_mul (by norm_num) hc⟩
  have h9 : (9 : ℂ) / 18 = 1 / 2 := by norm_num
  rw [mem_roots_charpoly_of_charpoly_eq_cyclotomic_mul hc,
    show (List.range 18).filter (Nat.Coprime · 18) = [1, 5, 7, 11, 13, 17] by decide,
    show (List.range 2).filter (Nat.Coprime · 2) = [1] by decide]
  simp only [e7Exponents, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, Nat.cast_one, Nat.cast_ofNat, h9]
  tauto

/-- *Eigenvalues of the matrix of every Coxeter element of type $`E_8` on the simple roots*:
$`\exp(2\pi i e / 30)` for the exponents $`e = 1, 7, 11, 13, 17, 19, 23, 29`, each once. -/
theorem eigenvalues_of_hasCartanType_E8 {b : P.Base} (h : HasCartanType P b .E8)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (∀ ζ : ℂ, ζ ∈ (W.map (Int.castRingHom ℂ)).charpoly.roots ↔
      ∃ e ∈ e8Exponents, Complex.exp (2 * Real.pi * Complex.I * (e / 30)) = ζ) ∧
      (W.map (Int.castRingHom ℂ)).charpoly.roots.Nodup := by
  have hc := charpoly_of_hasCartanType_E8_of_actsBy h hnd hall hW
  refine ⟨fun ζ => ?_, nodup_roots_charpoly_of_charpoly_eq_cyclotomic hc⟩
  rw [mem_roots_charpoly_of_charpoly_eq_cyclotomic hc, ← e8Exponents_eq_filter]
  norm_num

/-- *Eigenvalues of the matrix of every Coxeter element of type $`F_4` on the simple roots*:
$`\exp(2\pi i e / 12)` for the exponents $`e = 1, 5, 7, 11`, each once. -/
theorem eigenvalues_of_hasCartanType_F4 {b : P.Base} (h : HasCartanType P b .F4)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (∀ ζ : ℂ, ζ ∈ (W.map (Int.castRingHom ℂ)).charpoly.roots ↔
      ∃ e ∈ f4Exponents, Complex.exp (2 * Real.pi * Complex.I * (e / 12)) = ζ) ∧
      (W.map (Int.castRingHom ℂ)).charpoly.roots.Nodup := by
  have hc := charpoly_of_hasCartanType_F4_of_actsBy h hnd hall hW
  refine ⟨fun ζ => ?_, nodup_roots_charpoly_of_charpoly_eq_cyclotomic hc⟩
  rw [mem_roots_charpoly_of_charpoly_eq_cyclotomic hc, ← f4Exponents_eq_filter]
  norm_num

/-- *Eigenvalues of the matrix of every Coxeter element of type $`G_2` on the simple roots*:
$`\exp(2\pi i e / 6)` for the exponents $`e = 1, 5`, each once. -/
theorem eigenvalues_of_hasCartanType_G2 {b : P.Base} (h : HasCartanType P b .G2)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (∀ ζ : ℂ, ζ ∈ (W.map (Int.castRingHom ℂ)).charpoly.roots ↔
      ∃ e ∈ g2Exponents, Complex.exp (2 * Real.pi * Complex.I * (e / 6)) = ζ) ∧
      (W.map (Int.castRingHom ℂ)).charpoly.roots.Nodup := by
  have hc := charpoly_of_hasCartanType_G2_of_actsBy h hnd hall hW
  refine ⟨fun ζ => ?_, nodup_roots_charpoly_of_charpoly_eq_cyclotomic hc⟩
  rw [mem_roots_charpoly_of_charpoly_eq_cyclotomic hc, ← g2Exponents_eq_filter]
  norm_num

/-- *Complex eigenvalue multiset of a Coxeter element of type $`E_6` on the simple roots*:
$`\exp(2\pi i e / 12)` for $`e \in` {lean}`e6Exponents = [1, 4, 5, 7, 8, 11]`, each with
multiplicity one. -/
theorem roots_charpoly_of_hasCartanType_E6_of_actsBy {b : P.Base} (h : HasCartanType P b .E6)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (e6Exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / 12))) := by
  obtain ⟨hmem, hnd_r⟩ := eigenvalues_of_hasCartanType_E6 h hnd hall hW
  exact (Multiset.Nodup.ext hnd_r
    (by simpa using nodup_map_exp_two_pi_I_div (h := 12) (l := e6Exponents)
          (by decide) (by decide))).mpr fun ζ => by rw [hmem, Multiset.mem_coe, List.mem_map]

/-- *Complex eigenvalue multiset of a Coxeter element of type $`E_7` on the simple roots*:
$`\exp(2\pi i e / 18)` for $`e \in` {lean}`e7Exponents = [1, 5, 7, 9, 11, 13, 17]`, each with
multiplicity one. -/
theorem roots_charpoly_of_hasCartanType_E7_of_actsBy {b : P.Base} (h : HasCartanType P b .E7)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (e7Exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / 18))) := by
  obtain ⟨hmem, hnd_r⟩ := eigenvalues_of_hasCartanType_E7 h hnd hall hW
  exact (Multiset.Nodup.ext hnd_r
    (by simpa using nodup_map_exp_two_pi_I_div (h := 18) (l := e7Exponents)
          (by decide) (by decide))).mpr fun ζ => by rw [hmem, Multiset.mem_coe, List.mem_map]

/-- *Complex eigenvalue multiset of a Coxeter element of type $`E_8` on the simple roots*:
$`\exp(2\pi i e / 30)` for $`e \in` {lean}`e8Exponents = [1, 7, 11, 13, 17, 19, 23, 29]`, each with
multiplicity one. -/
theorem roots_charpoly_of_hasCartanType_E8_of_actsBy {b : P.Base} (h : HasCartanType P b .E8)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (e8Exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / 30))) := by
  obtain ⟨hmem, hnd_r⟩ := eigenvalues_of_hasCartanType_E8 h hnd hall hW
  exact (Multiset.Nodup.ext hnd_r
    (by simpa using nodup_map_exp_two_pi_I_div (h := 30) (l := e8Exponents)
          (by decide) (by decide))).mpr fun ζ => by rw [hmem, Multiset.mem_coe, List.mem_map]

/-- *Complex eigenvalue multiset of a Coxeter element of type $`F_4` on the simple roots*:
$`\exp(2\pi i e / 12)` for $`e \in` {lean}`f4Exponents = [1, 5, 7, 11]`, each with multiplicity one.
-/
theorem roots_charpoly_of_hasCartanType_F4_of_actsBy {b : P.Base} (h : HasCartanType P b .F4)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (f4Exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / 12))) := by
  obtain ⟨hmem, hnd_r⟩ := eigenvalues_of_hasCartanType_F4 h hnd hall hW
  exact (Multiset.Nodup.ext hnd_r
    (by simpa using nodup_map_exp_two_pi_I_div (h := 12) (l := f4Exponents)
          (by decide) (by decide))).mpr fun ζ => by rw [hmem, Multiset.mem_coe, List.mem_map]

/-- *Complex eigenvalue multiset of a Coxeter element of type $`G_2` on the simple roots*:
$`\exp(2\pi i e / 6)` for $`e \in` {lean}`g2Exponents = [1, 5]`, each with multiplicity one. -/
theorem roots_charpoly_of_hasCartanType_G2_of_actsBy {b : P.Base} (h : HasCartanType P b .G2)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (g2Exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / 6))) := by
  obtain ⟨hmem, hnd_r⟩ := eigenvalues_of_hasCartanType_G2 h hnd hall hW
  exact (Multiset.Nodup.ext hnd_r
    (by simpa using nodup_map_exp_two_pi_I_div (h := 6) (l := g2Exponents)
          (by decide) (by decide))).mpr fun ζ => by rw [hmem, Multiset.mem_coe, List.mem_map]

end TauCeti.Coxeter

end
