/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Charpoly.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import TauCeti.Algebra.Polynomial.Coeff.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import scripts.DocRoles

set_option doc.verso true

/-!
# Characteristic polynomials of the similitudes of multiplier $`-1` in
$`\operatorname{GSp}_4(\mathbb{F}_3)`

Over $`\mathbb{F}_3` the units are $`\pm1`, and the scalars $`\pm1` are similitudes of multiplier
$`1`. So the multiplier $`\operatorname{GSp}_4(\mathbb{F}_3) \to \{\pm1\}` descends to
$`\operatorname{PGSp}_4(\mathbb{F}_3) = \operatorname{GSp}_4(\mathbb{F}_3) / \{\pm1\}`, its kernel
there is $`\operatorname{PSp}_4(\mathbb{F}_3)`, and the lifts of the elements of
$`\operatorname{PGSp}_4(\mathbb{F}_3) \setminus \operatorname{PSp}_4(\mathbb{F}_3)` are exactly the
similitudes of multiplier $`-1`. These are the possible values of Frobenius at $`2` of an unramified
mod-$`3` representation $`G_{\mathbb{Q}_2} \to \operatorname{GSp}_4(\mathbb{F}_3)` with
cyclotomic-inverse multiplier, since $`2 \equiv -1 \pmod{3}`.

This file determines the characteristic polynomials of these similitudes. By the reciprocity of
{name}`TauCeti.GSp.charpoly_of_card_eq_two` at $`c = -1`, together with Newton's identity
$`2 \chi_2 = t^2 - tr (\gamma^2)` for the coefficient $`\chi_2` of $`X^2`, a similitude $`\gamma` of
multiplier $`-1` and trace $`t` has characteristic polynomial

```
X⁴ - t X³ + (tr (γ²) - t²) X² + t X + 1,
```

so it is one of the nine polynomials $`X^4 + a X^3 + b X^2 - a X + 1` with $`a, b \in \mathbb{F}_3`.
Each of the nine occurs. Replacing a lift $`\gamma` by the other lift $`-\gamma` replaces $`a` by
$`-a` ({name (scope := "TauCeti.LinearAlgebra.Matrix.Charpoly.Neg")}`Matrix.charpoly_neg`), so up to
$`X \mapsto -X` there are six. These are the characteristic polynomials attached to the ten outer
conjugacy classes of $`\operatorname{PGSp}_4(\mathbb{F}_3)` in \[BCGP25, Lemma 9.1.3\]; for instance
$`X^4 + 2 X^2 + 1 = (X^2 + 1)^2` belongs to the three classes $`2C`, $`6G` and $`6H`, so the
characteristic polynomial of a lift does not determine its class.

## Main results

* {forward}`TauCeti.GSp.charpoly_eq_of_multiplier_eq_neg_one`: the characteristic polynomial of a
  similitude of multiplier $`-1` in $`\operatorname{GSp}_4(\mathbb{F}_3)`, in terms of $`tr \gamma`
  and $`tr (\gamma^2)`.
* {forward}`TauCeti.GSp.exists_multiplier_eq_neg_one_charpoly_eq`: each
  $`X^4 + a X^3 + b X^2 - a X + 1` is the characteristic polynomial of a similitude of multiplier
  $`-1`.
* {forward}`TauCeti.GSp.setOf_charpoly_multiplier_eq_neg_one`: the characteristic polynomials of the
  similitudes of multiplier $`-1` are exactly these nine polynomials;
  {forward}`TauCeti.GSp.ncard_setOf_charpoly_multiplier_eq_neg_one` counts them.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, _Modularity theorems for abelian surfaces_,
  arXiv:2502.20645 (2025), §9.1, Lemma 9.1.3 and the table after it.
-/

public section

open Matrix Polynomial

namespace TauCeti

namespace GSp

/-- *The characteristic polynomial of a similitude of multiplier $`-1` in
$`\operatorname{GSp}_4(\mathbb{F}_3)`*: a similitude $`\gamma` of multiplier $`-1` and trace $`t`
has characteristic polynomial $`X^4 - t X^3 + (tr (\gamma^2) - t^2) X^2 + t X + 1`. -/
theorem charpoly_eq_of_multiplier_eq_neg_one {M : GSp (Fin 2) (ZMod 3)}
    (hM : multiplier (Fin 2) (ZMod 3) M = -1) :
    ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).charpoly =
      X ^ 4 - C ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).trace * X ^ 3 +
        C ((((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
            Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)) ^ 2).trace -
          ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
            Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).trace ^ 2) * X ^ 2 +
        C ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).trace * X + 1 := by
  have h := charpoly_of_card_eq_two (Fintype.card_fin 2) M
  set A := ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3))
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
  have h₂ : A.charpolyRev.coeff 2 = A.charpoly.coeff 2 := by
    simpa [hcard] using coeff_charpolyRev_card_sub A (k := 2) (by simp)
  have h₁ : A.charpolyRev.coeff 1 = -A.trace := by
    rw [trace_eq_neg_charpoly_coeff, neg_neg, ← coeff_charpolyRev_card_sub A (by simp), hcard]
  -- Newton's identity in degree two, read off `det (1 - X γ)`.
  have hnewton : 2 * A.charpoly.coeff 2 = A.trace ^ 2 - (A ^ 2).trace := by
    have h := mul_coeff_charpolyRev_eq_neg_sum A 2
    norm_num [Finset.sum_range_succ, h₁, h₂] at h
    linear_combination h
  -- Multiplying by `2` divides by `2`, since `2 * 2 = 1` in `ZMod 3`.
  have hb : A.charpoly.coeff 2 = (A ^ 2).trace - A.trace ^ 2 := by
    linear_combination (norm := ring_nf) 2 * hnewton
    reduce_mod_char
  rw [h, hb, hM]
  simp

/-- An explicit similitude of multiplier $`-1` in $`\operatorname{GSp}_4(\mathbb{F}_3)`, written as
a matrix with given trace and trace of its square. -/
private lemma exists_mul_J_mul_transpose_eq_neg (a b : ZMod 3) :
    ∃ A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3),
      A * J (Fin 2) (ZMod 3) * Aᵀ = -J (Fin 2) (ZMod 3) ∧ A.trace = -a ∧
        (A ^ 2).trace - A.trace ^ 2 = b := by
  -- one witness for each `(a, b)`, in the coordinates `Fin 4 ≃ Fin 2 ⊕ Fin 2`
  have key : ∀ a b : ZMod 3, ∃ B ∈ ([!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2; 1, 0, 0, 0],
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2],
      !![0, 1, 0, 0; 2, 0, 0, 0; 0, 0, 0, 2; 0, 0, 1, 0],
      !![2, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 2; 1, 0, 0, 0],
      !![2, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 2],
      !![1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 2; 0, 0, 2, 1],
      !![1, 1, 0, 0; 0, 0, 1, 2; 0, 0, 0, 2; 1, 0, 0, 0],
      !![1, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 2],
      !![2, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 2; 0, 0, 2, 2]] :
        List (Matrix (Fin 4) (Fin 4) (ZMod 3))),
      let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3) :=
        B.submatrix finSumFinEquiv finSumFinEquiv
      A * J (Fin 2) (ZMod 3) * Aᵀ = -J (Fin 2) (ZMod 3) ∧ A.trace = -a ∧
        (A ^ 2).trace - A.trace ^ 2 = b := by
    decide +kernel
  obtain ⟨B, -, hB⟩ := key a b
  exact ⟨_, hB⟩

/-- *Every $`X^4 + a X^3 + b X^2 - a X + 1` over $`\mathbb{F}_3` is the characteristic polynomial of
a similitude of multiplier $`-1` in $`\operatorname{GSp}_4(\mathbb{F}_3)`.* -/
theorem exists_multiplier_eq_neg_one_charpoly_eq (a b : ZMod 3) :
    ∃ M : GSp (Fin 2) (ZMod 3), multiplier (Fin 2) (ZMod 3) M = -1 ∧
      ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).charpoly =
        X ^ 4 + C a * X ^ 3 + C b * X ^ 2 - C a * X + 1 := by
  obtain ⟨A, hJ, ht, rfl⟩ := exists_mul_J_mul_transpose_eq_neg a b
  have hJ' : A * J (Fin 2) (ZMod 3) * Aᵀ = ((-1 : (ZMod 3)ˣ) : ZMod 3) • J (Fin 2) (ZMod 3) := by
    simpa using hJ
  have hM := multiplier_ofMatrix A (-1) hJ'
  refine ⟨ofMatrix A (-1) hJ', hM, ?_⟩
  rw [charpoly_eq_of_multiplier_eq_neg_one hM, coe_ofMatrix, ht, map_neg]
  ring

/-- *The characteristic polynomials of the similitudes of multiplier $`-1` in
$`\operatorname{GSp}_4(\mathbb{F}_3)`* are exactly the nine polynomials
$`X^4 + a X^3 + b X^2 - a X + 1` with $`a, b \in \mathbb{F}_3`. -/
theorem setOf_charpoly_multiplier_eq_neg_one :
    {f : (ZMod 3)[X] | ∃ M : GSp (Fin 2) (ZMod 3), multiplier (Fin 2) (ZMod 3) M = -1 ∧
      ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).charpoly = f} =
      Set.range fun ab : ZMod 3 × ZMod 3 ↦
        X ^ 4 + C ab.1 * X ^ 3 + C ab.2 * X ^ 2 - C ab.1 * X + 1 := by
  ext f
  constructor
  · rintro ⟨M, hM, rfl⟩
    set A := ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3))
    refine ⟨(-A.trace, (A ^ 2).trace - A.trace ^ 2), ?_⟩
    rw [charpoly_eq_of_multiplier_eq_neg_one hM]
    simp only [map_neg]
    ring
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact exists_multiplier_eq_neg_one_charpoly_eq a b

/-- *There are nine characteristic polynomials of similitudes of multiplier $`-1` in
$`\operatorname{GSp}_4(\mathbb{F}_3)`.* -/
theorem ncard_setOf_charpoly_multiplier_eq_neg_one :
    {f : (ZMod 3)[X] | ∃ M : GSp (Fin 2) (ZMod 3), multiplier (Fin 2) (ZMod 3) M = -1 ∧
      ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).charpoly = f}.ncard = 9 := by
  rw [setOf_charpoly_multiplier_eq_neg_one,
    Set.ncard_range_of_injective
      injective_X_pow_four_add_C_mul_X_pow_three_add_C_mul_X_sq_sub_C_mul_X_add_one]
  simp

end GSp

end TauCeti
