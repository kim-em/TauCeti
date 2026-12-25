/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Galois.Group
public import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois group of a prime-radicand multiquadratic field

The field-generic isomorphism {name}`TauCeti.Multiquadratic.galoisGroupEquiv` identifies the Galois
group of a multiquadratic field $`M = K(\operatorname{root}_i : i)` with $`(\mathbb{Z}/2)^n` once
the radicands are *square-class independent*: no nonempty subset product of them is a square. This
file derives prime-indexed corollaries by supplying the square-class-independence hypothesis for the
most common concrete source of independent radicands — a family of *distinct primes*. This gives
$`\operatorname{Gal}(\mathbb{Q}(\sqrt{p}_1, \ldots, \sqrt{p}_n)/\mathbb{Q}) \simeq (\mathbb{Z}/2)^n`
(a genus-theory input), its cardinality, and the two-prime worked example
$`|\operatorname{Gal}(\mathbb{Q}(\sqrt{2}, \sqrt{3})/\mathbb{Q})| = 4`.

The prime case reuses {name}`TauCeti.Multiquadratic.not_isSquare_prod_primes`: a nonempty subset
product of distinct primes is squarefree and not a unit, hence not a square.

## Main results

* {forward}`TauCeti.Multiquadratic.galoisGroupEquivSqrtPrimes`: for a finite family of distinct
  primes $`p : \iota \to \mathbb{N}`, the explicit isomorphism
  $`\operatorname{Gal}(\mathbb{Q}(\sqrt{p_1}, \ldots, \sqrt{p_n})/\mathbb{Q}) \simeq \operatorname{Multiplicative}(\iota \to \mathbb{Z}/2)`.
* {forward}`TauCeti.Multiquadratic.card_aut_adjoin_sqrt_primes`:
  $`|\operatorname{Gal}(\mathbb{Q}(\sqrt{p_1}, \ldots, \sqrt{p_n})/\mathbb{Q})| = 2^{|\iota|}`.
* {forward}`TauCeti.Multiquadratic.card_aut_adjoin_sqrt_two_three`:
  $`|\operatorname{Gal}(\mathbb{Q}(\sqrt{2}, \sqrt{3})/\mathbb{Q})| = 4`.
-/

public section

open IntermediateField

namespace TauCeti.Multiquadratic

variable {ι : Type*}

-- A finite family of distinct primes, the source of square-class-independent radicands at which
-- these corollaries instantiate the field-generic multiquadratic results.
section PrimeFamily

variable [Finite ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)

include hp hinj

/-- *The Galois group of a prime-radicand multiquadratic field is $`(\mathbb{Z}/2)^n`.* For a finite
family of distinct primes $`p : \iota \to \mathbb{N}`, the field generated over $`\mathbb{Q}` by
their real square roots has Galois group isomorphic to
$`\operatorname{Multiplicative}(\iota \to \mathbb{Z}/2)`. This is the prime-indexed corollary of the
field-generic isomorphism {name}`galoisGroupEquiv`. -/
noncomputable def galoisGroupEquivSqrtPrimes :
    (adjoin ℚ (Set.range fun i => (Real.sqrt (p i) : ℝ)) ≃ₐ[ℚ]
        adjoin ℚ (Set.range fun i => (Real.sqrt (p i) : ℝ))) ≃*
      Multiplicative (ι → ZMod 2) :=
  galoisGroupEquiv (fun i => sq_sqrt_natCast (p i))
    (not_isSquare_prod_primes_of_injective p hp hinj)

/-- The prime-radicand Galois equivalence sends an automorphism to its sign pattern on the
generators $`\sqrt{p i}`. -/
@[simp] theorem galoisGroupEquivSqrtPrimes_apply
    (σ : adjoin ℚ (Set.range fun i => (Real.sqrt (p i) : ℝ)) ≃ₐ[ℚ]
        adjoin ℚ (Set.range fun i => (Real.sqrt (p i) : ℝ))) :
    galoisGroupEquivSqrtPrimes p hp hinj σ =
      Multiplicative.ofAdd (signPattern (fun i => (Real.sqrt (p i) : ℝ)) σ) :=
  galoisGroupEquiv_apply (fun i => sq_sqrt_natCast (p i))
    (not_isSquare_prod_primes_of_injective p hp hinj) σ

/-- The inverse prime-radicand Galois equivalence realizes a sign pattern by sending each
generator {lean}`√(p i)` to $`(-1)^{\varepsilon i} \cdot \sqrt{p i}`. -/
@[simp] theorem galoisGroupEquivSqrtPrimes_symm_apply_gen (ε : ι → ZMod 2) (i : ι) :
    ((galoisGroupEquivSqrtPrimes p hp hinj).symm (Multiplicative.ofAdd ε))
        (gen (fun i => (Real.sqrt (p i) : ℝ)) i)
      = (-1) ^ (ε i).val * gen (fun i => (Real.sqrt (p i) : ℝ)) i :=
  galoisGroupEquiv_symm_apply_gen (fun i => sq_sqrt_natCast (p i))
    (not_isSquare_prod_primes_of_injective p hp hinj) ε i

/-- *Cardinality of the Galois group of a prime-radicand multiquadratic field.* For a finite family
of distinct primes $`p : \iota \to \mathbb{N}`,
$`|\operatorname{Gal}(\mathbb{Q}(\sqrt{p_1}, \ldots, \sqrt{p_n})/\mathbb{Q})| = 2^{|\iota|}`. -/
theorem card_aut_adjoin_sqrt_primes :
    Nat.card (adjoin ℚ (Set.range fun i => (Real.sqrt (p i) : ℝ)) ≃ₐ[ℚ]
        adjoin ℚ (Set.range fun i => (Real.sqrt (p i) : ℝ))) = 2 ^ Nat.card ι :=
  card_aut_adjoin_range (fun i => sq_sqrt_natCast (p i))
    (not_isSquare_prod_primes_of_injective p hp hinj)

end PrimeFamily

/-- *Worked example: $`|\operatorname{Gal}(\mathbb{Q}(\sqrt{2}, \sqrt{3})/\mathbb{Q})| = 4`.* The
two-prime field obtained from {name}`card_aut_adjoin_sqrt_primes` with the primes $`2` and $`3`. -/
theorem card_aut_adjoin_sqrt_two_three :
    Nat.card ((adjoin ℚ {Real.sqrt 2, Real.sqrt 3} : IntermediateField ℚ ℝ) ≃ₐ[ℚ]
        (adjoin ℚ {Real.sqrt 2, Real.sqrt 3} : IntermediateField ℚ ℝ)) = 4 := by
  have h := card_aut_adjoin_sqrt_primes ![2, 3] (by decide) (by decide)
  have hset : (Set.range fun i : Fin 2 => Real.sqrt ((![2, 3] : Fin 2 → ℕ) i))
      = {Real.sqrt 2, Real.sqrt 3} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [hset] at h
  rw [h, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

end TauCeti.Multiquadratic
