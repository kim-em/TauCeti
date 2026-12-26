/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of $`A \times C` with a cyclic factor that are constant off a subgroup

Let $`A` be a finite cyclic group, $`C` a finite group, and $`\Phi` the character of a
representation of $`A \times C` over an algebraically closed field of characteristic zero. Suppose
that on the elements $`x` of $`A` outside a proper subgroup $`B`, $`\Phi (x, t) = \theta(x) L(t)`
for a linear character $`\theta` of $`A` and a function $`L` on $`C`. Then $`\Phi (1, \cdot) - L` is
$`|A : B|` times a character of $`C`
({forward}`FDRep.exists_sub_eq_index_nsmul_character_of_forall_notMem`).

For instance, if $`A` has prime order $`p` and $`B = 1`, then $`\Phi (1, \cdot) - L` is $`p` times a
character. With $`\theta = 1`, $`L = 0` and $`B = 1` it says that if $`\Phi (x, t) = 0` whenever
$`x \ne 1`, then $`\Phi (1, \cdot)` is $`|A|` times a character of $`C`.

This is the divisibility step in Glauberman's restriction formula for a coprime cyclic acting group:
there $`A` acts on a group $`\Gamma` fixing $`C`, $`\Phi` is the canonical extension of a character
$`\chi` of $`\Gamma` read on $`A \times C`, and $`L` is a signed multiple of the cyclic
correspondent of $`\chi`.

## Proof

Fix a generator $`a` of $`A`, $`n = |A|`, and a linear character $`\omega` of $`A` with $`\omega(a)`
a primitive $`n`-th root of unity, so that the linear characters of $`A` are the powers $`\omega^i`.
Pairing $`\Phi` with $`\theta \omega^i` in the variable of $`A` gives characters $`F_i` of $`C`
({name}`FDRep.exists_character_eq_inv_natCard_mul_sum_mul_apply`). The functions
$`G_i = |A|^{-1} \sum_x \omega(x)^i (\theta(x) \Phi(x^{-1}, \cdot) - L)` differ from $`F_i` by a
multiple of $`L` that vanishes when $`n \nmid i`, sum to $`\Phi(1, \cdot) - L` over $`i < n`, and
are periodic in $`i` with period $`|B|`: the summand of $`x \in B` is unchanged because
$`\omega(x)^{|B|} = 1`, and the summand of $`x \notin B` vanishes by hypothesis. So the sum over
$`i < n = |A : B| |B|` is $`|A : B|` times the sum of the characters
$`F_{|B|}, \ldots, F_{2|B| - 1}`.

## References

* G. Glauberman, _Correspondences of characters for relatively prime operator groups_,
  Canad. J. Math. 20 (1968), 1465–1488, proof of Corollary 5 (b), p. 1475.
-/

public section

open Finset Subgroup

namespace TauCeti

variable {k A C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group A] [IsCyclic A] [Finite A]
  [Group C] [Finite C]

/-- For $`1 < d` and $`r < m`, the number $`r + m` lies strictly between $`0` and $`m \cdot d`. -/
private theorem not_mul_dvd_add_self {m d r : ℕ} (hd : 1 < d) (hr : r < m) : ¬ m * d ∣ r + m :=
  fun h => by
    have := Nat.le_of_dvd (by omega) h
    nlinarith

/-- *Divisibility of a character of $`A \times C` that is constant off a subgroup of the cyclic
factor.* Let {lean}`A` be finite cyclic, {lean}`B` a proper subgroup of {lean}`A`, {lean}`θ` a
linear character of {lean}`A` and {lean}`L` a function on {lean}`C`. If the character of a
representation {lean}`V` of $`A \times C` satisfies $`\chi_V (x, t) = \theta(x) L(t)` for every
$`x \notin B`, then $`\chi_V (1, \cdot) - L` is $`|A : B|` times the character of a representation
of {lean}`C`. -/
theorem _root_.FDRep.exists_sub_eq_index_nsmul_character_of_forall_notMem (V : FDRep k (A × C))
    {B : Subgroup A} (hB : B ≠ ⊤) (θ : A →* kˣ) (L : C → k)
    (h : ∀ x ∉ B, ∀ t, V.character (x, t) = θ x * L t) :
    ∃ W : FDRep k C, (fun t => V.character (1, t)) - L = B.index • W.character := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have : NeZero (Nat.card A : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨a, ω, ha, hω⟩ := IsCyclic.exists_forall_mem_zpowers_isPrimitiveRoot A k
  set m := Nat.card B
  have hnm : m * B.index = Nat.card A := B.card_mul_index
  -- The pairings of `χ_V` with the linear characters `θ ω^i` are characters `F_i` of `C`.
  choose W hW using fun i : ℕ => V.exists_character_eq_inv_natCard_mul_sum_mul_apply
    (θ * ω ^ i).coe_mem_irreducibleCharacters
  let G : ℕ → C → k := fun i t =>
    (Nat.card A : k)⁻¹ * ∑ x, (ω x : k) ^ i * (θ x * V.character (x⁻¹, t) - L t)
  -- `G` is periodic of period `|B|`: `ω(x)^|B| = 1` on `B`, and off `B` the summand vanishes.
  have hper : Function.Periodic G m := fun i => funext fun t => by
    refine congrArg _ (sum_congr rfl fun x _ => ?_)
    by_cases hx : x ∈ B
    · have hxm : x ^ m = 1 := congrArg Subtype.val (pow_card_eq_one' (G := B) (x := ⟨x, hx⟩))
      simp [pow_add, ← Units.val_pow_eq_pow_val, ← map_pow, hxm]
    · simp [h x⁻¹ (by simpa using hx) t]
  -- Summed over `i < |A|`, `G` gives `χ_V (1, ·) - L`.
  have hsumG : ∑ i ∈ range (Nat.card A), G i = (fun t => V.character (1, t)) - L :=
    funext fun t => by
      simp only [G, Finset.sum_apply, ← mul_sum]
      rw [sum_comm]
      simp_rw [← sum_mul, hω.sum_range_monoidHom_pow_eq_ite ha, ite_mul, zero_mul,
        sum_ite_eq', mem_univ]
      simp
  -- Away from multiples of `|A|`, `G` is the character `F_i`.
  have hWG (j : ℕ) (hj : ¬ Nat.card A ∣ j) : (W j).character = G j := funext fun t => by
    rw [hW j]
    simp only [G, mul_sub, sum_sub_distrib, ← sum_mul, hω.sum_monoidHom_pow_eq_zero hj,
      zero_mul, mul_zero, sub_zero]
    refine congrArg _ (sum_congr rfl fun x _ => ?_)
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  -- The sum over `i < |B| |A : B|` is `|A : B|` times the sum of `F_{|B|}, …, F_{2|B| - 1}`.
  obtain ⟨U, hU⟩ := exists_character_eq_sum_nsmul (range m) (fun r => W (r + m)) fun _ => 1
  refine ⟨U, ?_⟩
  have hblock := sum_range_mul_eq_nsmul_of_periodic hper 0 B.index
  simp only [zero_add] at hblock
  rw [← hsumG, ← hnm, hblock, hU]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [one_smul, hWG _ (hnm ▸ not_mul_dvd_add_self (one_lt_index_of_ne_top hB) (mem_range.1 hr)),
    hper r]

end TauCeti
