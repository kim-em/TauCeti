/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.HarishChandra
import scripts.DocRoles

set_option doc.verso true

/-!
# Harish-Chandra recursion for Green's cuspidal functions

Let $`k` be a finite field, $`K` an extension field of $`k`, and $`\eta : K \to \mathbb{C}`. In the
Hall algebra {name}`TauCeti.HallAlgebra` $`k`, Green's cuspidal function $`C_{\eta} = `
{name}`TauCeti.HallAlgebra.greenCuspidal` applied to $`K` and $`\eta` vanishes in rank $`0` and
satisfies $`C_{\eta} * 𝟙 = -\beta_{\eta}` ({name}`TauCeti.HallAlgebra.greenCuspidal_mul_constOne`),
where $`\beta_{\eta} = \operatorname{eigenvalueSum}(K, \eta)` is the eigenvalue sum.

Restricting this identity to $`\operatorname{GL}_n(k)` via
{name (full := TauCeti.HallAlgebra.toClassFunction_mul_eq_sum_harishChandraIndFin)}`toClassFunction_mul_eq_sum_harishChandraIndFin`
expresses $`\beta_{\eta}|_{\operatorname{GL}_n(k)}` as the negative of the Harish-Chandra sum
$`\sum_{1 \le a \le n} \operatorname{harishChandraIndFin}(a, C_{\eta}|_{\operatorname{GL}_a(k)}, 1)`.
Since $`𝟙` is a unit in {name}`TauCeti.HallAlgebra` $`k`
({name}`TauCeti.HallAlgebra.isUnit_constOne`), its image under
{name (full := TauCeti.HallAlgebra.toClassFunctionRingHom)}`toClassFunctionRingHom` cancels in
{name}`TauCeti.HallAlgebra.GLClassFunctionSeq` $`k`, uniquely characterizing
$`-C_{\eta}|_{\operatorname{GL}_n(k)}` among all sequences of class functions on
$`\operatorname{GL}_n(k)` ($`n \ge 1`) satisfying the same Harish-Chandra recursion. This uniqueness
statement is the tool for identifying $`C_{\eta}|_{\operatorname{GL}_n(k)}` with minus a
Deligne–Lusztig character of a Coxeter torus once that character is shown to satisfy the same
recursion.

## Main results

* {forward}`TauCeti.HallAlgebra.toClassFunction_eigenvalueSum_eq_neg_sum_harishChandraIndFin`:
  $`\beta_{\eta}|_{\operatorname{GL}_n(k)} = -\sum_{1 \le a \le n} \operatorname{harishChandraIndFin}(a, C_{\eta}|_{\operatorname{GL}_a(k)}, 1)`.
* {forward}`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_eq_neg_of_sum_harishChandraIndFin`:
  any sequence of class functions $`R` on $`\operatorname{GL}_{m+1}(k)` whose Harish-Chandra sums
  against $`1` equal $`\beta_{\eta}|_{\operatorname{GL}_n(k)}` satisfies
  $`C_{\eta}|_{\operatorname{GL}_{m+1}(k)} = -R(m)` for every $`m`.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447, Theorems 2, 12.
* P. Deligne and G. Lusztig, _Representations of reductive groups over finite fields_, Ann. of
  Math. (2) 103 (1976), 103–161.

## Provenance

Original formalization built on
{module}`TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic` and
{module}`TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.HarishChandra`.
-/

public section

open Matrix Module TauCeti.SimilarityClass

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k]
variable (K : Type*) [Field K] [Algebra k K]

/-- Restricting $`C_{\eta} * 𝟙 = -\beta_{\eta}` to {lean}`GL (Fin n) k` writes
$`\beta_{\eta}|_{\operatorname{GL}_n(k)}` as the negative of the Harish-Chandra sum
$`\sum_{1 \le a \le n} \operatorname{harishChandraIndFin}(a, C_{\eta}|_{\operatorname{GL}_a(k)}, 1)`.
-/
theorem toClassFunction_eigenvalueSum_eq_neg_sum_harishChandraIndFin [Fintype k] (η : K → ℂ)
    (n : ℕ) :
    (eigenvalueSum (k := k) K η).toClassFunction (Fin n) =
      -∑ a : Fin n,
        harishChandraIndFin a.succ
          ((greenCuspidal (k := k) K η).toClassFunction (Fin (a.val + 1)))
          ((constOne : HallAlgebra k).toClassFunction (Fin (n - (a.val + 1)))) := by
  have hmul := congrArg (fun F : HallAlgebra k ↦ F.toClassFunction (Fin n))
    (greenCuspidal_mul_constOne (k := k) K η)
  rw [toClassFunction_mul_eq_sum_harishChandraIndFin, toClassFunction_neg,
    Fin.sum_univ_succ] at hmul
  have : IsEmpty (Fin (0 : Fin (n + 1)).val) := by rw [Fin.val_zero]; infer_instance
  have hzero : (greenCuspidal (k := k) K η).toClassFunction (Fin (0 : Fin (n + 1)).val) = 0 :=
    toClassFunction_greenCuspidal_of_isEmpty K η (Fin (0 : Fin (n + 1)).val)
  rw [hzero, harishChandraIndFin_zero_left, zero_add] at hmul
  simpa only [Fin.val_succ] using neg_eq_iff_eq_neg.mp hmul.symm

/-- *Uniqueness of Green's cuspidal functions on $`\operatorname{GL}_n(k)` under Harish-Chandra
recursion:* if {lean}`R m` ($`m \ge 0`) is a sequence of class functions on
{lean}`GL (Fin (m + 1)) k` whose Harish-Chandra sums against the trivial character equal
$`\beta_{\eta}|_{\operatorname{GL}_n(k)}` for every $`n`, then
$`C_{\eta}|_{\operatorname{GL}_{m+1}(k)} = -R(m)` for every {lean}`m`. -/
theorem toClassFunction_greenCuspidal_eq_neg_of_sum_harishChandraIndFin [Fintype k] (η : K → ℂ)
    (R : ∀ m : ℕ, ClassFunction ℂ (GL (Fin (m + 1)) k))
    (hR : ∀ n : ℕ,
      ∑ a : Fin n,
        harishChandraIndFin a.succ (R a.val)
          ((constOne : HallAlgebra k).toClassFunction (Fin (n - (a.val + 1)))) =
        (eigenvalueSum (k := k) K η).toClassFunction (Fin n)) (m : ℕ) :
    (greenCuspidal (k := k) K η).toClassFunction (Fin (m + 1)) = -R m := by
  let s : GLClassFunctionSeq k := ⟨fun n ↦ Nat.casesOn n 0 R⟩
  have hs_zero : s.toFun 0 = 0 := by rfl
  have hs_succ (r : ℕ) : s.toFun (r + 1) = R r := by rfl
  have hs : s * toClassFunctionRingHom (constOne : HallAlgebra k) =
      toClassFunctionRingHom (eigenvalueSum (k := k) K η) := by
    refine GLClassFunctionSeq.ext (funext fun n ↦ ?_)
    rw [GLClassFunctionSeq.toFun_mul, Fin.sum_univ_succ, toClassFunctionRingHom_apply]
    -- `(0 : Fin (n + 1)).val = 0` definitionally, so `s.toFun (0 : Fin (n + 1)).val` reduces to
    -- `s.toFun 0 = 0` via `hs_zero`.
    have hzero : s.toFun (0 : Fin (n + 1)).val = 0 := hs_zero
    rw [hzero, harishChandraIndFin_zero_left, zero_add]
    simpa only [Fin.val_succ, hs_succ, toClassFunctionRingHom_apply] using hR n
  have hc : -toClassFunctionRingHom (greenCuspidal (k := k) K η) *
      toClassFunctionRingHom (constOne : HallAlgebra k) =
      toClassFunctionRingHom (eigenvalueSum (k := k) K η) := by
    rw [neg_mul, ← map_mul, greenCuspidal_mul_constOne, map_neg, neg_neg]
  have heq : -toClassFunctionRingHom (greenCuspidal (k := k) K η) = s :=
    (isUnit_constOne.map toClassFunctionRingHom).mul_right_cancel (hc.trans hs.symm)
  have hcomp := congrArg (fun x : GLClassFunctionSeq k ↦ x.toFun (m + 1)) heq
  rw [GLClassFunctionSeq.toFun_neg, toClassFunctionRingHom_apply] at hcomp
  exact neg_eq_iff_eq_neg.mp hcomp

end TauCeti.HallAlgebra
