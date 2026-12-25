/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Depletion
public import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Depletion, and twists by imprimitive characters

The $`d`-depletion $`f - V_d U_d f` of a modular form $`f` for $`\Gamma_1(N)`
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Depletion`) deletes the
$`q`-expansion terms whose index is divisible by $`d`, and lands at level $`\Gamma_1(L)` whenever
$`N \cdot d \mid L` and $`d \cdot d \mid L`. These are exactly the conditions under which
{module}`TauCeti.NumberTheory.ModularForms.Twist.Basic` places the twist $`f \otimes \Phi` of $`f`
by a function $`\Phi` modulo $`d` at level $`\Gamma_1(L)`.

The twist by a Dirichlet character $`\psi` uses its zero extension, so it already deletes the
coefficients at the indices sharing a prime with the modulus. Raising the modulus of $`\psi` by a
prime $`p` therefore deletes the multiples of $`p` as well, and that is the $`p`-depletion:

$`f \otimes \psi' = (f \otimes \psi) - V_p U_p (f \otimes \psi)`, for $`\psi'` the character $`\psi`
read modulo $`M p`.

Both sides are compared as functions on $`\mathbb{H}`, since the two constructions land at their own
levels. If $`\psi` is induced from a character $`\psi_0` of modulus $`r \mid m`, write
$`m = r p_1 \cdots p_s` with primes $`p_i`. Applying the identity once for each $`p_i`, the twist
$`f \otimes \psi` is the iterated depletion of $`f \otimes \psi_0` at $`p_1, \ldots, p_s`. A
depletion at a prime that already divides the modulus changes nothing
({forward}`ModularForm.coe_depletion_twist_of_not_coprime`), and depleting twice at the same index
is depleting once ({name}`ModularForm.coe_depletion_depletion`), so only the primes dividing $`m`
but not $`r` act, each once. The first case, $`\psi_0 = 1` modulo $`1`, says that the twist by the
trivial character modulo $`p` is the $`p`-depletion. It is not $`f`: the trivial character modulo
$`2` has conductor $`1`, but it vanishes at the even integers.

## Main results

* {forward}`ModularForm.coe_twist_changeLevel_mul_eq_coe_depletion_twist`,
  {forward}`CuspForm.coe_twist_changeLevel_mul_eq_coe_depletion_twist`: raising the modulus of the
  character by a prime $`p` replaces the twist by its $`p`-depletion.
* {forward}`ModularForm.coe_depletion_twist_of_not_coprime`,
  {forward}`CuspForm.coe_depletion_twist_of_not_coprime`: depleting at an index $`d` not coprime to
  the modulus of the character does not change the twist.
* {forward}`ModularForm.coe_twist_one_eq_coe_depletion`,
  {forward}`CuspForm.coe_twist_one_eq_coe_depletion`: the twist by the trivial character modulo a
  prime $`p` is the $`p`-depletion.

## References

* A. O. L. Atkin, W.-C. W. Li, _Twists of newforms and pseudo-eigenvalues of $`W`-operators_,
  Invent. Math. 48 (1978), 221–243, §3.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Proposition 3.64.
-/

public noncomputable section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N L M d p : ℕ} {k : ℤ}

/-! ### Twists by imprimitive characters -/

/-- *Raising the modulus of the character by a prime depletes the twist.* For a Dirichlet character
{lean}`ψ` modulo {lean}`M` and a prime {lean}`p`, the twist of {lean}`f` by {lean}`ψ` read modulo
$`M \cdot p` is the {lean}`p`-depletion of the twist of {lean}`f` by {lean}`ψ`: the zero extension
modulo $`M \cdot p` vanishes at the multiples of {lean}`p` and agrees with {lean}`ψ` elsewhere. The
two sides are compared as functions, each at its own level. -/
theorem _root_.ModularForm.coe_twist_changeLevel_mul_eq_coe_depletion_twist [NeZero M]
    [NeZero p] {L' L'' : ℕ} [NeZero L''] (hp : p.Prime) (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hNL' : N * (M * p) ∣ L') (hML' : M * p * (M * p) ∣ L')
    (hLL'' : L * p ∣ L'') (hpL'' : p * p ∣ L'')
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(ModularForm.twist (DirichletCharacter.changeLevel (dvd_mul_right M p) ψ) hNL' hML' f) =
      ⇑(ModularForm.depletion p hLL'' hpL'' (ModularForm.twist ψ hNL hML f)) := by
  refine ModularFormClass.coe_eq_of_qExpansion_eq one_pos (one_mem_strictPeriods_Gamma1_map L')
    (one_mem_strictPeriods_Gamma1_map L'') (PowerSeries.ext fun n ↦ ?_)
  rw [ModularForm.qExpansion_twist_coeff, ModularForm.qExpansion_depletion_coeff,
    ModularForm.qExpansion_twist_coeff,
    DirichletCharacter.changeLevel_mul_prime_natCast hp]
  split_ifs <;> simp

/-- *Depleting at an index not coprime to the modulus does not change the twist.* If {lean}`d` is
not coprime to {lean}`M` (for instance a divisor $`d \ne 1` of {lean}`M`), the twist of {lean}`f` by
a character modulo {lean}`M` already vanishes at the multiples of {lean}`d`, which share a factor
with {lean}`M`. -/
theorem _root_.ModularForm.coe_depletion_twist_of_not_coprime [NeZero M] [NeZero d] {L' : ℕ}
    [NeZero L'] (hdM : ¬ d.Coprime M) (ψ : DirichletCharacter ℂ M) (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (hLL' : L * d ∣ L') (hdL' : d * d ∣ L')
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(ModularForm.depletion d hLL' hdL' (ModularForm.twist ψ hNL hML f)) =
      ⇑(ModularForm.twist ψ hNL hML f) := by
  refine ModularFormClass.coe_eq_of_qExpansion_eq one_pos (one_mem_strictPeriods_Gamma1_map L')
    (one_mem_strictPeriods_Gamma1_map L) (PowerSeries.ext fun n ↦ ?_)
  rw [ModularForm.qExpansion_depletion_coeff]
  split_ifs with hdn
  · rw [ModularForm.qExpansion_twist_coeff,
      ψ.map_nonunit (fun hu ↦ hdM (Nat.Coprime.coprime_dvd_left hdn
        ((ZMod.isUnit_iff_coprime n M).mp hu))), zero_mul]
  · rfl

/-- *The twist by the trivial character modulo a prime {lean}`p` is the {lean}`p`-depletion.* The
trivial character modulo {lean}`p` has conductor $`1`, but its zero extension vanishes at the
multiples of {lean}`p`, so the twist deletes those coefficients of {lean}`f` and keeps the others.
-/
theorem _root_.ModularForm.coe_twist_one_eq_coe_depletion [NeZero p] {L' : ℕ}
    [NeZero L'] (hp : p.Prime) (hNL : N * p ∣ L) (hpL : p * p ∣ L) (hNL' : N * p ∣ L')
    (hpL' : p * p ∣ L') (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(ModularForm.twist (1 : DirichletCharacter ℂ p) hNL hpL f) =
      ⇑(ModularForm.depletion p hNL' hpL' f) := by
  refine ModularFormClass.coe_eq_of_qExpansion_eq one_pos (one_mem_strictPeriods_Gamma1_map L)
    (one_mem_strictPeriods_Gamma1_map L') (PowerSeries.ext fun n ↦ ?_)
  rw [ModularForm.qExpansion_twist_coeff, ModularForm.qExpansion_depletion_coeff,
    DirichletCharacter.one_natCast]
  split_ifs with hn hpn hpn
  · exact absurd (hn.symm.eq_one_of_dvd hpn) hp.one_lt.ne'
  · rw [one_mul]
  · rw [zero_mul]
  · exact absurd ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn))) hn

/-- *Depleting a twisted cusp form at an index not coprime to the modulus does not change
it.* The cusp-form reading of {name}`ModularForm.coe_depletion_twist_of_not_coprime`. -/
theorem _root_.CuspForm.coe_depletion_twist_of_not_coprime [NeZero M] [NeZero d] {L' : ℕ}
    [NeZero L'] (hdM : ¬ d.Coprime M) (ψ : DirichletCharacter ℂ M) (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (hLL' : L * d ∣ L') (hdL' : d * d ∣ L')
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(CuspForm.depletion d hLL' hdL' (CuspForm.twist ψ hNL hML f)) =
      ⇑(CuspForm.twist ψ hNL hML f) := by
  rw [CuspForm.coe_depletion, CuspForm.coe_twist, ← ModularForm.twist_coe_cuspForm]
  exact ModularForm.coe_depletion_twist_of_not_coprime hdM ψ hNL hML hLL' hdL' _

/-- *Raising the modulus of the character by a prime depletes the twist of a cusp form.* The
cusp-form reading of {name}`ModularForm.coe_twist_changeLevel_mul_eq_coe_depletion_twist`. -/
theorem _root_.CuspForm.coe_twist_changeLevel_mul_eq_coe_depletion_twist [NeZero M]
    [NeZero p] {L' L'' : ℕ} [NeZero L''] (hp : p.Prime) (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hNL' : N * (M * p) ∣ L') (hML' : M * p * (M * p) ∣ L')
    (hLL'' : L * p ∣ L'') (hpL'' : p * p ∣ L'')
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(CuspForm.twist (DirichletCharacter.changeLevel (dvd_mul_right M p) ψ) hNL' hML' f) =
      ⇑(CuspForm.depletion p hLL'' hpL'' (CuspForm.twist ψ hNL hML f)) := by
  rw [CuspForm.coe_twist, CuspForm.coe_depletion, ← ModularForm.twist_coe_cuspForm]
  exact ModularForm.coe_twist_changeLevel_mul_eq_coe_depletion_twist hp ψ hNL hML hNL' hML'
    hLL'' hpL'' _

/-- *The twist of a cusp form by the trivial character modulo a prime {lean}`p` is its
{lean}`p`-depletion.* -/
theorem _root_.CuspForm.coe_twist_one_eq_coe_depletion [NeZero p] {L' : ℕ}
    [NeZero L'] (hp : p.Prime) (hNL : N * p ∣ L) (hpL : p * p ∣ L) (hNL' : N * p ∣ L')
    (hpL' : p * p ∣ L') (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(CuspForm.twist (1 : DirichletCharacter ℂ p) hNL hpL f) =
      ⇑(CuspForm.depletion p hNL' hpL' f) := by
  rw [CuspForm.coe_twist, CuspForm.coe_depletion]
  exact ModularForm.coe_twist_one_eq_coe_depletion hp hNL hpL hNL' hpL' _

/-! ### Checks -/

/-- The trivial character modulo `2` has conductor `1` but vanishes at the even integers. The twist
of `Δ` by it, at level `4`, is the `2`-depletion `(1 - V₂U₂)Δ`, which turns
`q - 24q² + 252q³ + ⋯` into `q + 252q³ + ⋯`; with `a₂ = 0` it is not `Δ`. -/
example (hNL : 1 * 2 ∣ 4) (hML : 2 * 2 ∣ 4) :
    ⇑(CuspForm.twist (1 : DirichletCharacter ℂ 2) hNL hML discriminantNewform.toCuspForm) =
      ⇑(CuspForm.depletion 2 hNL hML discriminantNewform.toCuspForm) ∧
    (qExpansion 1 (CuspForm.depletion 2 hNL hML discriminantNewform.toCuspForm)).coeff 1 = 1 ∧
    (qExpansion 1 (CuspForm.depletion 2 hNL hML discriminantNewform.toCuspForm)).coeff 2 = 0 ∧
    (qExpansion 1 (CuspForm.depletion 2 hNL hML discriminantNewform.toCuspForm)).coeff 3 =
      252 := by
  refine ⟨CuspForm.coe_twist_one_eq_coe_depletion Nat.prime_two hNL hML hNL hML _, ?_, ?_, ?_⟩
  · simp [ModularForm.discriminant_qExpansion_coeff_one]
  · simp
  · simp [ModularForm.discriminant_qExpansion_coeff_three]

/-- A quadratic character `ψ` has `ψ² = 1` on units, but the raw double twist `(f ⊗ ψ) ⊗ ψ` still
deletes the coefficients at the indices not prime to the modulus of `ψ`, the primes dividing it
among them. -/
example {m L' : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (hψ : ψ ^ 2 = 1) (hNL : N * m ∣ L)
    (hmL : m * m ∣ L) (hLL' : L * m ∣ L') (hmL' : m * m ∣ L')
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (CuspForm.twist ψ hLL' hmL' (CuspForm.twist ψ hNL hmL f))).coeff n =
      if n.Coprime m then (qExpansion 1 f).coeff n else 0 := by
  rw [CuspForm.qExpansion_twist_coeff, CuspForm.qExpansion_twist_coeff, ← mul_assoc]
  split_ifs with hn
  · rw [← sq, ← MulChar.pow_apply' ψ two_ne_zero, hψ,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n m).mpr hn), one_mul]
  · rw [MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime n m).mp hn), zero_mul, zero_mul]

end TauCeti
