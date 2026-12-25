/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruence kernels of the monoid homomorphism from
$`\operatorname{SL}_2(\mathbb{Z}/p^k\mathbb{Z})` to $`\operatorname{SL}_2(\mathbb{F}_p)`

For a prime $`p` and $`1 \le k`, the kernel of reduction modulo $`p` on
$`\operatorname{SL}_2(\mathbb{Z}/p^k\mathbb{Z})` has order $`p^{3(k - 1)}`
({forward (full := Matrix.SpecialLinearGroup.card_ker_map_zmod_prime_pow)}`card_ker_map_zmod_prime_pow`).
Consequently it is a finite $`p`-group
({forward (full := Matrix.SpecialLinearGroup.isPGroup_ker_map_zmod_prime_pow)}`isPGroup_ker_map_zmod_prime_pow`),
hence nilpotent and solvable
({forward (full := Matrix.SpecialLinearGroup.isSolvable_ker_map_zmod_prime_pow)}`isSolvable_ker_map_zmod_prime_pow`).
-/

public section

namespace Matrix.SpecialLinearGroup

open scoped MatrixGroups

/-- For prime {lean}`p` and $`1 \le k`, the kernel of reduction the monoid homomorphism from
$`\operatorname{SL}_2(\mathbb{Z}/p^k\mathbb{Z})` to $`\operatorname{SL}_2(\mathbb{F}_p)` has order
$`p^{3(k - 1)}`. -/
theorem card_ker_map_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card (map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) :
      SL(2, ZMod (p ^ k)) →* SL(2, ZMod p)).ker = p ^ (3 * (k - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlag := Subgroup.card_ker_mul_card_of_surjective
    (map_zmod_castHom_surjective (n := Fin 2)
      (dvd_pow_self p (Nat.ne_of_gt hk) : p ∣ p ^ k))
  rw [Matrix.natCard_SL_zmod_pow (by omega), Fintype.card_fin] at hlag
  refine Nat.mul_right_cancel (Nat.card_pos (α := SL(2, ZMod p))) ?_
  rw [hlag, mul_comm (k - 1)]

/-- For prime {lean}`p` and $`1 \le k`, the kernel of the monoid homomorphism from
$`\operatorname{SL}_2(\mathbb{Z}/p^k\mathbb{Z})` to $`\operatorname{SL}_2(\mathbb{F}_p)` is a
{lean}`p`-group. -/
theorem isPGroup_ker_map_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    IsPGroup p (map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) :
      SL(2, ZMod (p ^ k)) →* SL(2, ZMod p)).ker :=
  IsPGroup.of_card (card_ker_map_zmod_prime_pow hp hk)

/-- For prime {lean}`p` and $`1 \le k`, the kernel of the monoid homomorphism from
$`\operatorname{SL}_2(\mathbb{Z}/p^k\mathbb{Z})` to $`\operatorname{SL}_2(\mathbb{F}_p)` is
solvable. -/
theorem isSolvable_ker_map_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Group.IsSolvable (map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) :
      SL(2, ZMod (p ^ k)) →* SL(2, ZMod p)).ker := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  exact (isPGroup_ker_map_zmod_prime_pow hp hk).isNilpotent.to_isSolvable

end Matrix.SpecialLinearGroup
