/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Basis
public import TauCeti.NumberTheory.Padics.Distribution.Comul
import TauCeti.Data.Finset.NatAntidiagonal
import TauCeti.Data.Nat.Factorial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Comultiplication on Amice's basis vectors

At any analytic stage $`h` and degree $`n`, the curried stage comultiplication
{name}`TauCeti.AnalyticStage.comulCurried` splits Amice's vector
$`\operatorname{amiceTerm}(p, h, n, e)` according to Vandermonde's identity:

$`\operatorname{comulCurried}(S, \operatorname{amiceTerm}(p, h, n, e)) =`
$`\quad \sum_{i + j = n} \frac{\lfloor n / p^h\rfloor!}{\lfloor i / p^h\rfloor!\,\lfloor j / p^h\rfloor!} \bullet \operatorname{amiceTerm}(p, h, i, \operatorname{amiceTerm}(p, h, j, e))`.

For $`E = \mathbb{Z}_p`, this is proved directly from
{name (full := TauCeti.AnalyticStage.eval_eval_comulCurried)}`eval_eval_comulCurried`,
{name (full := TauCeti.AnalyticStage.eval_amiceTerm)}`eval_amiceTerm`, and
{name}`Ring.add_choose_eq` via
{name (full := TauCeti.AnalyticStage.eval_injective)}`eval_injective`. Coefficient functoriality
along $`r \mapsto r \cdot e`
({name (full := TauCeti.AnalyticStage.comulCurried_compLeft)}`comulCurried_compLeft` and
{name (full := TauCeti.AnalyticStage.compLeft_amiceTerm)}`compLeft_amiceTerm`) then transfers the
identity to arbitrary complete ultrametric $`\mathbb{Z}_p`-modules $`E`, without assuming
torsion-freeness or $`n < p^h`. For $`n < p^h`, where the factorial weight
$`\lfloor n / p^h\rfloor!` equals $`1`, uncurrying yields the Vandermonde expansion of
$`\operatorname{comul}(S, \operatorname{amiceTerm}(p, h, n, 1))` into outer products
{name (full := ZeroAtInftyContinuousMap.prodMul)}`prodMul`
({forward}`TauCeti.AnalyticStage.comul_amiceTerm_of_lt`).

## Main results

* {forward}`TauCeti.AnalyticStage.comulCurried_amiceTerm`: Vandermonde comultiplication formula for
  $`\operatorname{amiceTerm}(p, h, n, e)` at arbitrary stage level $`h` and degree $`n`.
* {forward}`TauCeti.AnalyticStage.comulCurried_amiceTerm_of_lt`: unweighted Vandermonde expansion of
  {name (full := TauCeti.AnalyticStage.comulCurried)}`comulCurried` on
  $`\operatorname{amiceTerm}(p, h, n, e)` for $`n < p^h`.
* {forward}`TauCeti.AnalyticStage.comul_amiceTerm_of_lt`: Vandermonde expansion of
  {name (full := TauCeti.AnalyticStage.comul)}`comul` on unweighted Amice basis vectors
  $`\operatorname{amiceTerm}(p, h, n, 1)` for $`n < p^h`.

## References

* Y. Amice, _Interpolation p-adique_, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §II.2.
-/

public section

open ZeroAtInftyContinuousMap
open scoped Nat ZeroAtInfty

namespace TauCeti.AnalyticStage

section Curried

variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}
  {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

private theorem comulCurried_amiceTerm_padicInt (h n : ℕ) :
    comulCurried (p := p) (h := h) ℤ_[p] (amiceTerm p h n (1 : ℤ_[p])) =
      ∑ ij ∈ Finset.antidiagonal n,
        ((n / p ^ h)! / ((ij.1 / p ^ h)! * (ij.2 / p ^ h)!)) •
          amiceTerm p h ij.1 (amiceTerm p h ij.2 (1 : ℤ_[p])) := by
  apply eval_injective ℤ_[p] PadicInt.isSMulRegular_natCast_p.zeroAtInftyContinuousMap
  ext x : 1
  apply eval_injective ℤ_[p] PadicInt.isSMulRegular_natCast_p
  ext y : 1
  simp only [eval_eval_comulCurried, eval_amiceTerm, map_sum, FunLike.coe_sum,
    Finset.sum_apply, PadicInt.mahlerTerm_apply, mahler_apply, Ring.add_choose_eq n
      (Commute.all x y),
    nsmul_eq_mul, smul_eq_mul, mul_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hdvd := Finset.mem_antidiagonal.mp hij ▸
    Nat.factorial_div_mul_factorial_div_dvd (p ^ h) ij.1 ij.2
  have hfac : (((n / p ^ h)! / ((ij.1 / p ^ h)! * (ij.2 / p ^ h)!)) : ℤ_[p]) *
      ((ij.1 / p ^ h)! : ℤ_[p]) * ((ij.2 / p ^ h)! : ℤ_[p]) = ((n / p ^ h)! : ℤ_[p]) := by
    rw [mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  simp only [map_nsmul, eval_amiceTerm, PadicInt.mahlerTerm_apply, mahler_apply, map_smul,
    _root_.smul_apply]
  simp only [nsmul_eq_mul, smul_eq_mul, mul_one]
  rw [← hfac]
  ring

/-- *Binomial comultiplication on Amice's vectors.* At any level {lean}`h`, curried comultiplication
on Amice's vector $`e_{h,n} \cdot e` splits according to Vandermonde's identity into
$`\sum_{i + j = n} (\lfloor n / p^h\rfloor! / (\lfloor i / p^h\rfloor! \lfloor j / p^h\rfloor!)) \cdot e_{h,i} \cdot (e_{h,j} \cdot e)`.
No torsion-freeness of {lean}`E` or bound $`n < p^h` is needed. -/
theorem comulCurried_amiceTerm (n : ℕ) (e : E) :
    comulCurried S (amiceTerm p h n e) =
      ∑ ij ∈ Finset.antidiagonal n,
        ((n / p ^ h)! / ((ij.1 / p ^ h)! * (ij.2 / p ^ h)!)) •
          amiceTerm p h ij.1 (amiceTerm p h ij.2 e) := by
  let u := ContinuousLinearMap.toSpanSingleton ℤ_[p] e
  have hu : ∃ C, ∀ r : ℤ_[p], ‖u r‖ ≤ C * ‖r‖ :=
    ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le ℤ_[p] e
  have he : amiceTerm p h n e =
      compLeft u hu (amiceTerm p h n (1 : ℤ_[p])) := by
    simp [u]
  rw [comulCurried_eq_comulCurried_padicInt S, he, comulCurried_compLeft ℤ_[p] u hu,
    comulCurried_amiceTerm_padicInt, map_sum (compLeft _ _)]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp [u]

/-- *Unweighted binomial comultiplication on Amice's vectors.* When $`n < p^h`, every
factorial weight in {name}`comulCurried_amiceTerm` equals $`1`, so curried comultiplication on
{lean}`amiceTerm p h n e` reduces to the unweighted Vandermonde sum. -/
theorem comulCurried_amiceTerm_of_lt {n : ℕ} (hn : n < p ^ h) (e : E) :
    comulCurried S (amiceTerm p h n e) =
      ∑ ij ∈ Finset.antidiagonal n, amiceTerm p h ij.1 (amiceTerm p h ij.2 e) := by
  rw [comulCurried_amiceTerm]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  obtain ⟨hi, hj⟩ := Finset.Nat.div_eq_zero_of_mem_antidiagonal hn hij
  simp [Nat.div_eq_of_lt hn, hi, hj]

end Curried

/-- *Vandermonde formula for {name}`comul` on unweighted Amice basis vectors.* When $`n < p^h`, so
that $`\lfloor n / p^h\rfloor! = 1` and $`\operatorname{amiceTerm}(p, h, n, 1)` represents
$`\binom{x}{n}`, stage comultiplication expands $`\operatorname{amiceTerm}(p, h, n, 1)` into
$`\sum_{i + j = n} \operatorname{prodMul}(\operatorname{amiceTerm}(p, h, i, 1), \operatorname{amiceTerm}(p, h, j, 1))`.
-/
theorem comul_amiceTerm_of_lt {p : ℕ} [Fact p.Prime] {h n : ℕ}
    {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [IsUltrametricDist R]
    [CompleteSpace R] (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R]
    [SMulCommClass ℤ_[p] S R] (hn : n < p ^ h) :
    comul S (amiceTerm p h n (1 : R)) =
      ∑ ij ∈ Finset.antidiagonal n,
        prodMul (amiceTerm p h ij.1 (1 : R)) (amiceTerm p h ij.2 (1 : R)) := by
  rw [comul_eq_comul_padicInt S, ← comul_eq_comul_padicInt R]
  apply (curryEquiv R R).injective
  rw [curryEquiv_comul, comulCurried_amiceTerm_of_lt R hn, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [curryEquiv_prodMul_eq_compLeft, compLeft_amiceTerm, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul]

end TauCeti.AnalyticStage
