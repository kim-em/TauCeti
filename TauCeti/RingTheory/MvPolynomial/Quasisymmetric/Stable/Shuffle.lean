/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
import scripts.DocRoles

set_option doc.verso true

/-!
# The product rule for the fundamental quasisymmetric functions

Let $`u` and $`v` be words of lengths $`m` and $`n` in a linear order such that the letters of $`u`
and of $`v` together are distinct. In the ring $`\operatorname{QSym}_R` of quasisymmetric functions
over a commutative semiring $`R`, the product of the fundamental quasisymmetric functions of the
descent compositions of $`u` and $`v` is the sum of those of the descent compositions of the
shuffles of $`u` and $`v`. In particular, for permutations $`u` of {forward_lean}`Fin m` and $`v` of
{forward_lean}`Fin n` the sum is over the shuffles of $`u` with $`v` shifted by $`m`. Every
composition is the descent composition of a permutation
({name}`Composition.exists_perm_ofDescentSet_descentSet_eq`), so this computes every product
$`F_{\alpha} F_{\beta}`.

A shuffle is given by a bijection $`w` of type {forward_lean}`Fin (m + n) ≃ Fin m ⊕ Fin n` whose
inverse is strictly monotone, that is, increasing on {forward_lean}`Fin m` and on
{forward_lean}`Fin n`: the letter in position $`i` of the shuffle is the letter of $`u` or of $`v`
in position $`w(i)`. For instance, the shuffles of the permutation $`0` of {lean}`Fin 1` with itself
are the words $`0\,1` and $`1\,0`, so $`F_1 F_1 = F_2 + F_{1,1}`.

## Main results

In the namespace {name}`TauCeti.QuasisymmetricFunction`:

* {forward (full := TauCeti.QuasisymmetricFunction.of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric)}`of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric`:
  the product rule for words with distinct letters.
* {forward (full := TauCeti.QuasisymmetricFunction.of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric_perm)}`of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric_perm`:
  the product rule for permutations.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, Proposition 5.2.15.
-/

public section

namespace TauCeti

namespace QuasisymmetricFunction

open Function

variable {R : Type*} [CommSemiring R] {m n : ℕ}

open Classical in
/-- *The product rule for the fundamental quasisymmetric functions*: for words {lean}`u` and
{lean}`v` whose letters are all distinct, the product of the fundamental quasisymmetric functions of
their descent compositions is the sum of those of the descent compositions of the shuffles of
{lean}`u` and {lean}`v`. A shuffle is given by a bijection $`w` of type
{forward_lean}`Fin (m + n) ≃ Fin m ⊕ Fin n` that lists the positions of {lean}`u`, and those of
{lean}`v`, in increasing order; its word is {forward_lean}`Sum.elim u v ∘ w`. -/
theorem of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric
    {L : Type*} [LinearOrder L] {u : Fin m → L} {v : Fin n → L} (h : Injective (Sum.elim u v)) :
    (DirectSum.of _ m
          (stableFundamentalQuasisymmetric R (Composition.ofDescentSet m (descentSet u))) *
        DirectSum.of _ n
          (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet v))) :
        QuasisymmetricFunction R) =
      ∑ w : {w : Fin (m + n) ≃ Fin m ⊕ Fin n // StrictMono w.symm},
        DirectSum.of _ (m + n) (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet (m + n) (descentSet (Sum.elim u v ∘ w.val)))) :=
  ext_specialization fun d => by simp [fundamentalQuasisymmetric_mul h]

open Classical in
/-- *The product rule for the fundamental quasisymmetric functions, for permutations*: for
permutations {lean}`u` of {lean}`Fin m` and {lean}`v` of {lean}`Fin n` with descent compositions
$`\alpha` and $`\beta`, the product $`F_{\alpha} F_{\beta}` is the sum of the fundamental
quasisymmetric functions of the descent compositions of the shuffles of the word of {lean}`u` with
the word of {lean}`v` shifted by {lean}`m`. The shuffle given by $`w` is the word
{forward_lean}`finSumFinEquiv ∘ Sum.map u v ∘ w`, since {name}`finSumFinEquiv` is the inclusion of
the first {lean}`m` letters on {lean}`Fin m` and the shift by {lean}`m` on {lean}`Fin n`. -/
theorem of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric_perm
    (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    (DirectSum.of _ m
          (stableFundamentalQuasisymmetric R (Composition.ofDescentSet m (descentSet u))) *
        DirectSum.of _ n
          (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet v))) :
        QuasisymmetricFunction R) =
      ∑ w : {w : Fin (m + n) ≃ Fin m ⊕ Fin n // StrictMono w.symm},
        DirectSum.of _ (m + n) (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet (m + n)
            (descentSet (finSumFinEquiv ∘ Sum.map u v ∘ w.val)))) := by
  have hword : Sum.elim (Fin.castAdd n ∘ u) (Fin.natAdd m ∘ v) = finSumFinEquiv ∘ Sum.map u v := by
    ext x; cases x <;> simp
  have hinj : Injective (Sum.elim (Fin.castAdd n ∘ u) (Fin.natAdd m ∘ v)) :=
    hword ▸ finSumFinEquiv.injective.comp (Sum.map_injective.mpr ⟨u.injective, v.injective⟩)
  simpa only [(Fin.strictMono_castAdd n).descentSet_comp,
    (Fin.strictMono_natAdd m).descentSet_comp, hword, comp_assoc] using
    of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric (R := R) hinj

end QuasisymmetricFunction

end TauCeti
