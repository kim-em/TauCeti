/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.EvensNorm
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Basic
import TauCeti.FieldTheory.GaloisCohomology.Corestriction.Exact
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.CupNorm
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.KummerCharacter
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic character of $`K(\sqrt{d})/K` is the Kummer class of $`d`

Let $`K` be a field in which $`2` is invertible and let $`L = K(x)` be a quadratic extension with
$`x \notin K` and $`x^2 = d \in K^x`. A $`K`-embedding $`\sigma : L \to K^s` cuts out the index-two
open subgroup $`G_L` of $`G_K`, and the class
$`\chi_{L/K} = \operatorname{galoisCharacter}(K, L, \sigma, hL) \in H^1(G_K, \mathbb{F}_2)` of the
character with kernel $`G_L` is the *Kummer class* $`(d)`
({forward}`TauCeti.galoisCharacter_eq_kummerClass`). Indeed $`g \in G_K` fixes $`\sigma(L)` exactly
when it fixes the generator $`\sigma(x)`, a square root of $`d`, and the Kummer class of $`d` is the
class of the character $`g \mapsto [g \sigma(x) \ne \sigma(x)]`
({name}`TauCeti.kummerClass_eq_homClass`).

This reads two index-two statements about $`\chi_{L/K}` in terms of Kummer classes over $`K`:

* the kernel of restriction $`H^2(G_K, \mathbb{F}_2) \to H^2(G_L, \mathbb{F}_2)` is
  $`(d) \cup H^1(G_K, \mathbb{F}_2)` ({forward}`TauCeti.galoisRes2_eq_zero_iff`);
* the Evens norm of a restricted class is $`N^{Ev}(\operatorname{res} y) = y \cup y + (d) \cup y`
  ({forward}`TauCeti.galoisEvens2_galoisRes1`).

The second determines the norm on the classes that come from $`K`. On the Kummer class of
$`b \in K^x`, where $`(b) \cup (b) = (-1) \cup (b)`, it gives $`N^{Ev}((b)) = (-d) \cup (b)`
({forward}`TauCeti.galoisEvens2_kummerClass_algebraMap`). The other Evens identity,
$`\operatorname{res} N^{Ev}(z) = z \cup \sigma \cdot z`, determines $`N^{Ev}(z)` only modulo the
kernel $`(d) \cup H^1(G_K, \mathbb{F}_2)` of restriction; the formula above computes $`N^{Ev}`
exactly on the restricted classes.

## Main results

* {forward}`TauCeti.galoisCharacter_eq_kummerClass`: $`\chi_{K(\sqrt{d})/K} = (d)`.
* {forward}`TauCeti.galoisRes2_eq_zero_iff`: a class in $`H^2(G_K, \mathbb{F}_2)` restricts to zero
  over $`K(\sqrt{d})` exactly when it is $`(d) \cup y` for some $`y \in H^1(G_K, \mathbb{F}_2)`.
* {forward}`TauCeti.galoisEvens2_galoisRes1`:
  $`N^{Ev}(\operatorname{res} y) = y \cup y + (d) \cup y`.
* {forward}`TauCeti.galoisEvens2_kummerClass_algebraMap`: $`N^{Ev}((b)) = (-d) \cup (b)` for
  $`b \in K^x`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (6.2.1) and
  Chapter I, §§5–6.
* J. Kr. Arason, _Cohomologische Invarianten quadratischer Formen_, J. Algebra *36* (1975),
  448–491.
* L. Evens, _A generalization of the transfer map in the cohomology of groups_, Trans. Amer. Math.
  Soc. *108* (1963), 54–65.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

universe u

section Universe

variable {K : Type u} [Field K] [Invertible (2 : K)] {L : Type u} [Field L] [Algebra K L]
  [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K) (hL : Module.finrank K L = 2)
  {d : Kˣ} {x : L}

/-- *The quadratic character of $`K(\sqrt{d})/K` is the Kummer class of {lean}`d`.* If $`L = K(x)`
with $`x \notin K` and $`x^2 = d`, the class $`\chi_{L/K}` of the character of $`G_K` with kernel
$`G_L` is $`(d) \in H^1(G_K, \mathbb{F}_2)`. -/
theorem galoisCharacter_eq_kummerClass (hx : x ∉ Set.range (algebraMap K L))
    (hx2 : x ^ 2 = algebraMap K L (d : K)) :
    galoisCharacter K L σ hL = kummerClass d := by
  have hr : σ x ^ 2 = algebraMap K (SeparableClosure K) d := by
    rw [← map_pow, hx2, AlgHom.commutes]
  rw [galoisCharacter_def, OpenSubgroup.indexTwoCharacterClass_def, ← homClass_def,
    kummerClass_eq_homClass d (σ x) hr]
  -- Both characters are `g ↦ rootSign (σ x) g`.
  congr 1
  refine MonoidHom.ext fun g => Multiplicative.toAdd.injective ?_
  rw [toAdd_kummerCharacter, toAdd_indexTwoCharacter_galoisSubgroup_eq_rootSign σ _ hx]

/-- *The kernel of restriction to $`K(\sqrt{d})` in degree two is
$`(d) \cup H^1(G_K, \mathbb{F}_2)`.* If $`L = K(x)` with $`x \notin K` and $`x^2 = d`, a class
$`z \in H^2(G_K, \mathbb{F}_2)` restricts to zero over {lean}`L` exactly when $`z = (d) \cup y` for
some $`y \in H^1(G_K, \mathbb{F}_2)`. -/
theorem galoisRes2_eq_zero_iff (hL : Module.finrank K L = 2)
    (hx : x ∉ Set.range (algebraMap K L)) (hx2 : x ^ 2 = algebraMap K L (d : K))
    (z : continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K))) :
    galoisRes K L σ 2 z = 0 ↔
      ∃ y : continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup K)),
        z = (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass d) y := by
  rw [galoisRes_eq_zero_iff K L σ hL, galoisCharacter_eq_kummerClass σ hL hx hx2]

/-- *The Evens norm of a restricted class.* If $`L = K(x)` with $`x \notin K` and $`x^2 = d`, then
for every $`y \in H^1(G_K, \mathbb{F}_2)`,

```
N^{Ev}(res y) = y ∪ y + (d) ∪ y.
``` -/
theorem galoisEvens2_galoisRes1 (hx : x ∉ Set.range (algebraMap K L))
    (hx2 : x ^ 2 = algebraMap K L (d : K))
    (y : continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup K))) :
    galoisEvens K L σ hL (galoisRes K L σ 1 y) =
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 y y +
        (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass d) y := by
  rw [galoisEvens_galoisRes, galoisCharacter_eq_kummerClass σ hL hx hx2]

end Universe

/-! ### The norm of a Kummer class from the base -/

section Base

variable {K : Type u} [Field K] [Invertible (2 : K)] {L : Type u} [Field L] [Algebra K L]
  [FiniteDimensional K L] [Invertible (2 : L)] (σ : L →ₐ[K] SeparableClosure K)
  (hL : Module.finrank K L = 2) {d : Kˣ} {x : L}

/-- *The Evens norm of the Kummer class of an element of the base.* If $`L = K(x)` with
$`x \notin K` and $`x^2 = d`, then for $`b \in K^x`, viewed in {lean}`L`,
$`N^{Ev}((b)) = (-d) \cup (b)`. -/
theorem galoisEvens2_kummerClass_algebraMap (hx : x ∉ Set.range (algebraMap K L))
    (hx2 : x ^ 2 = algebraMap K L (d : K)) (b : Kˣ) :
    galoisEvens K L σ hL (kummerClass (Units.map (algebraMap K L).toMonoidHom b)) =
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass (-d))
        (kummerClass b) := by
  -- `(b) ∪ (b) = (-1) ∪ (b)`, read off the quaternion relation `[(b, b)] = [(b, -1)]`.
  have hself : (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass b)
      (kummerClass b) =
        (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass (-1))
          (kummerClass b) :=
    (cup_kummerClass_eq_cup_kummerClass_iff_quaternionClass_eq b b (-1) b).2 <| by
      rw [BrauerGroup.quaternionClass_self, BrauerGroup.quaternionClass_comm]
  have hd : -d = -1 * d := (neg_one_mul d).symm
  rw [← galoisRes_kummerClass, galoisEvens2_galoisRes1 σ hL hx hx2, hself, hd, kummerClass_mul,
    map_add, LinearMap.add_apply]

end Base

end TauCeti
