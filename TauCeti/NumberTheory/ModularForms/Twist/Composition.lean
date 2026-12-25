/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Identity and composition of twists

The twist $`f \otimes \Phi` of a modular form $`f` for $`\Gamma_1(N)` by a function $`\Phi` modulo
$`M` ({module}`TauCeti.NumberTheory.ModularForms.Twist.Basic`) multiplies the $`n`-th coefficient of
$`f` by $`\Phi(n)` at every index $`n`, $`n = 0` included
({name}`ModularForm.qExpansion_twist_coeff`). A modular form is determined by its $`q`-expansion, so
twisting by $`\Phi` and then by $`\Psi` is twisting by any $`\Theta` with
$`\Theta(n) = \Phi(n) \Psi(n)` for every $`n`, at a level where both sides live
({forward}`ModularForm.twist_twist_of_forall_natCast`).

For a Dirichlet character $`\psi` modulo $`M` and a Dirichlet character $`\varphi` modulo $`M'`,
such a $`\Theta` is the product $`\psi \cdot \varphi` of the two characters read modulo
$`\operatorname{lcm}(M, M')` ({name}`DirichletCharacter.mul`), so
$`(f \otimes \psi) \otimes \varphi = f \otimes (\psi \varphi)`
({forward}`ModularForm.twist_twist_lcm`); for characters of the same modulus it is their product in
the group of characters ({forward}`ModularForm.twist_twist`). The zero extensions are kept:
$`\psi \varphi` vanishes at every index sharing a prime with $`M M'`, so the composite deletes the
coefficients there, and no further twist restores them.

The trivial character modulo $`M` is not an identity on every form: it keeps the coefficients at the
indices prime to $`M` and deletes the others ({forward}`ModularForm.qExpansion_twist_one_coeff`),
and for a prime $`M = p` the twist by it is the $`p`-depletion
({name (scope := "TauCeti.NumberTheory.ModularForms.Twist.Depletion")}`ModularForm.coe_twist_one_eq_coe_depletion`).
It is an identity on the twists by characters modulo $`M`, before or after them
({forward}`ModularForm.twist_one_twist`, {forward}`ModularForm.twist_twist_one`). Twisting by
$`\psi` and then by $`\psi^{-1}` is twisting by the trivial character modulo $`M`, not $`f`
({forward}`ModularForm.twist_inv_twist_eq_twist_one`); the primitive twists of
{name (scope := "TauCeti.NumberTheory.ModularForms.Newforms.Twist")}`HeckeRing.GL2.Newform.primitiveTwist`
recover the group law.

## Main results

* {forward}`ModularForm.twist_twist_of_forall_natCast`,
  {forward}`CuspForm.twist_twist_of_forall_natCast`: twisting by $`\Phi` and then by $`\Psi` is
  twisting by any $`\Theta` with $`\Theta(n) = \Phi(n) \Psi(n)` for every $`n`.
* {forward}`ModularForm.twist_twist`, {forward}`CuspForm.twist_twist`: twisting by characters
  $`\psi` and then $`\varphi` modulo $`M` is twisting by $`\psi \varphi`.
* {forward}`ModularForm.twist_twist_lcm`, {forward}`CuspForm.twist_twist_lcm`: twisting by
  characters $`\psi` modulo $`M` and then $`\varphi` modulo $`M'` is twisting by their product
  $`\psi \cdot \varphi` modulo $`\operatorname{lcm}(M, M')`.
* {forward}`ModularForm.qExpansion_twist_one_coeff`, {forward}`CuspForm.qExpansion_twist_one_coeff`:
  the twist by the trivial character modulo $`M` deletes the coefficients at the indices not prime
  to $`M`.
* {forward}`ModularForm.twist_one_twist`, {forward}`ModularForm.twist_twist_one`,
  {forward}`CuspForm.twist_one_twist`, {forward}`CuspForm.twist_twist_one`: the trivial character
  modulo $`M` is an identity on the twists by characters modulo $`M`.
* {forward}`ModularForm.twist_inv_twist_eq_twist_one`,
  {forward}`CuspForm.twist_inv_twist_eq_twist_one`: twisting by $`\psi` and then by $`\psi^{-1}` is
  twisting by the trivial character modulo $`M`.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {M M' K N L L' : ℕ} {k : ℤ}

/-! ### Modular forms -/

/-- *Twisting twice is twisting by the product of the values.* If $`\Theta(n) = \Phi(n) \Psi(n)` for
every $`n`, then twisting by {lean}`Φ` and then by {lean}`Ψ` is twisting by {lean}`Θ`, read at the
level of the double twist. -/
theorem _root_.ModularForm.twist_twist_of_forall_natCast [NeZero M] [NeZero M'] [NeZero K]
    {Φ : ZMod M → ℂ} {Ψ : ZMod M' → ℂ} {Θ : ZMod K → ℂ} (hΘ : ∀ n : ℕ, Θ n = Φ n * Ψ n)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M' ∣ L') (hM'L' : M' * M' ∣ L')
    (hNL' : N * K ∣ L') (hKL' : K * K ∣ L')
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist Ψ hLL' hM'L' (ModularForm.twist Φ hNL hML f) =
      ModularForm.twist Θ hNL' hKL' f := by
  refine (ModularForm.qExpansion_inj one_pos (one_mem_strictPeriods_Gamma1_map L')).1
    (PowerSeries.ext fun n ↦ ?_)
  rw [ModularForm.qExpansion_twist_coeff, ModularForm.qExpansion_twist_coeff,
    ModularForm.qExpansion_twist_coeff, hΘ]
  ring

/-- *Twisting by characters of the same modulus composes by their product.* Twisting by {lean}`ψ`
and then by {lean}`φ`, both modulo {lean}`M`, is twisting by $`\psi \varphi`, which still vanishes
at the indices not prime to {lean}`M`. -/
theorem _root_.ModularForm.twist_twist [NeZero M] (ψ φ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M ∣ L') (hML' : M * M ∣ L')
    (hNL' : N * M ∣ L') (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist φ hLL' hML' (ModularForm.twist ψ hNL hML f) =
      ModularForm.twist (ψ * φ) hNL' hML' f :=
  ModularForm.twist_twist_of_forall_natCast (fun n ↦ MulChar.mul_apply ψ φ n) hNL hML hLL' hML'
    hNL' hML' f

/-- *Twisting by characters composes by their product modulo the least common multiple.* Twisting by
{lean}`ψ` modulo {lean}`M` and then by {lean}`φ` modulo {lean}`M'` is twisting by {lean}`ψ.mul φ`,
the product of the two characters read modulo $`\operatorname{lcm}(M, M')`, which vanishes at the
indices sharing a prime with $`M M'`. The instance {lean}`NeZero (M.lcm M')`, which follows from
{lean}`NeZero M` and {lean}`NeZero M'`, is an argument because the twist modulo
$`\operatorname{lcm}(M, M')` needs it. -/
theorem _root_.ModularForm.twist_twist_lcm [NeZero M] [NeZero M'] [NeZero (M.lcm M')]
    (ψ : DirichletCharacter ℂ M) (φ : DirichletCharacter ℂ M') (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (hLL' : L * M' ∣ L') (hM'L' : M' * M' ∣ L') (hNL' : N * M.lcm M' ∣ L')
    (hKL' : M.lcm M' * M.lcm M' ∣ L') (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist φ hLL' hM'L' (ModularForm.twist ψ hNL hML f) =
      ModularForm.twist (ψ.mul φ) hNL' hKL' f :=
  ModularForm.twist_twist_of_forall_natCast (fun n ↦ DirichletCharacter.mul_natCast ψ φ n) hNL
    hML hLL' hM'L' hNL' hKL' f

/-- *The twist by the trivial character modulo {lean}`M` deletes the coefficients at the indices not
prime to {lean}`M`* and keeps the others. The constant term is deleted unless $`M = 1`. -/
theorem _root_.ModularForm.qExpansion_twist_one_coeff [NeZero M] (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (ModularForm.twist (1 : DirichletCharacter ℂ M) hNL hML f)).coeff n =
      if n.Coprime M then (qExpansion 1 f).coeff n else 0 := by
  rw [ModularForm.qExpansion_twist_coeff, DirichletCharacter.one_natCast, ite_mul, one_mul,
    zero_mul]

/-- *The trivial character is an identity after a twist by a character of its modulus.* Twisting
$`f \otimes \psi` by the trivial character modulo {lean}`M` gives $`f \otimes \psi`, since {lean}`ψ`
already vanishes at the indices not prime to {lean}`M`. -/
theorem _root_.ModularForm.twist_one_twist [NeZero M] (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M ∣ L') (hML' : M * M ∣ L')
    (hNL' : N * M ∣ L') (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist (1 : DirichletCharacter ℂ M) hLL' hML' (ModularForm.twist ψ hNL hML f) =
      ModularForm.twist ψ hNL' hML' f := by
  rw [ModularForm.twist_twist ψ 1 hNL hML hLL' hML' hNL', mul_one]

/-- *The trivial character is an identity before a twist by a character of its modulus.*
Twisting $`f \otimes 1` by a character {lean}`ψ` modulo {lean}`M` gives $`f \otimes \psi`. -/
theorem _root_.ModularForm.twist_twist_one [NeZero M] (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M ∣ L') (hML' : M * M ∣ L')
    (hNL' : N * M ∣ L') (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist ψ hLL' hML' (ModularForm.twist (1 : DirichletCharacter ℂ M) hNL hML f) =
      ModularForm.twist ψ hNL' hML' f := by
  rw [ModularForm.twist_twist 1 ψ hNL hML hLL' hML' hNL', one_mul]

/-- *Twisting back by the inverse character gives the twist by the trivial character.* Twisting
$`f \otimes \psi` by $`\psi^{-1}`, both modulo {lean}`M`, is twisting {lean}`f` by the trivial
character modulo {lean}`M`, which deletes the coefficients at the indices not prime to {lean}`M`
({name}`ModularForm.qExpansion_twist_one_coeff`): the raw twist by $`\psi^{-1}` does not undo the
twist by {lean}`ψ`. -/
theorem _root_.ModularForm.twist_inv_twist_eq_twist_one [NeZero M] (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M ∣ L') (hML' : M * M ∣ L')
    (hNL' : N * M ∣ L') (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist (ψ⁻¹ : DirichletCharacter ℂ M) hLL' hML' (ModularForm.twist ψ hNL hML f) =
      ModularForm.twist (1 : DirichletCharacter ℂ M) hNL' hML' f := by
  rw [ModularForm.twist_twist ψ ψ⁻¹ hNL hML hLL' hML' hNL', mul_inv_cancel]

/-! ### Cusp forms -/

/-- *Twisting a cusp form twice is twisting by the product of the values.* The cusp-form reading
of {name}`ModularForm.twist_twist_of_forall_natCast`. -/
theorem _root_.CuspForm.twist_twist_of_forall_natCast [NeZero M] [NeZero M'] [NeZero K]
    {Φ : ZMod M → ℂ} {Ψ : ZMod M' → ℂ} {Θ : ZMod K → ℂ} (hΘ : ∀ n : ℕ, Θ n = Φ n * Ψ n)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M' ∣ L') (hM'L' : M' * M' ∣ L')
    (hNL' : N * K ∣ L') (hKL' : K * K ∣ L')
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.twist Ψ hLL' hM'L' (CuspForm.twist Φ hNL hML f) = CuspForm.twist Θ hNL' hKL' f := by
  refine DFunLike.coe_injective ?_
  rw [CuspForm.coe_twist, CuspForm.coe_twist, ← ModularForm.twist_coe_cuspForm,
    ModularForm.twist_twist_of_forall_natCast hΘ hNL hML hLL' hM'L' hNL' hKL']

/-- *Twisting a cusp form by characters of the same modulus composes by their product.* -/
theorem _root_.CuspForm.twist_twist [NeZero M] (ψ φ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M ∣ L') (hML' : M * M ∣ L')
    (hNL' : N * M ∣ L') (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.twist φ hLL' hML' (CuspForm.twist ψ hNL hML f) = CuspForm.twist (ψ * φ) hNL' hML' f :=
  CuspForm.twist_twist_of_forall_natCast (fun n ↦ MulChar.mul_apply ψ φ n) hNL hML hLL' hML'
    hNL' hML' f

/-- *Twisting a cusp form by characters composes by their product modulo the least common
multiple.* The cusp-form reading of {name}`ModularForm.twist_twist_lcm`. -/
theorem _root_.CuspForm.twist_twist_lcm [NeZero M] [NeZero M'] [NeZero (M.lcm M')]
    (ψ : DirichletCharacter ℂ M) (φ : DirichletCharacter ℂ M') (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (hLL' : L * M' ∣ L') (hM'L' : M' * M' ∣ L') (hNL' : N * M.lcm M' ∣ L')
    (hKL' : M.lcm M' * M.lcm M' ∣ L') (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.twist φ hLL' hM'L' (CuspForm.twist ψ hNL hML f) =
      CuspForm.twist (ψ.mul φ) hNL' hKL' f :=
  CuspForm.twist_twist_of_forall_natCast (fun n ↦ DirichletCharacter.mul_natCast ψ φ n) hNL
    hML hLL' hM'L' hNL' hKL' f

/-- *The twist of a cusp form by the trivial character modulo {lean}`M` deletes the coefficients at
the indices not prime to {lean}`M`* and keeps the others. -/
theorem _root_.CuspForm.qExpansion_twist_one_coeff [NeZero M] (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (CuspForm.twist (1 : DirichletCharacter ℂ M) hNL hML f)).coeff n =
      if n.Coprime M then (qExpansion 1 f).coeff n else 0 := by
  rw [CuspForm.qExpansion_twist_coeff, DirichletCharacter.one_natCast, ite_mul, one_mul,
    zero_mul]

/-- *The trivial character is an identity after a twist of a cusp form by a character of its
modulus.* -/
theorem _root_.CuspForm.twist_one_twist [NeZero M] (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M ∣ L') (hML' : M * M ∣ L')
    (hNL' : N * M ∣ L') (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.twist (1 : DirichletCharacter ℂ M) hLL' hML' (CuspForm.twist ψ hNL hML f) =
      CuspForm.twist ψ hNL' hML' f := by
  rw [CuspForm.twist_twist ψ 1 hNL hML hLL' hML' hNL', mul_one]

/-- *The trivial character is an identity before a twist of a cusp form by a character of its
modulus.* -/
theorem _root_.CuspForm.twist_twist_one [NeZero M] (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M ∣ L') (hML' : M * M ∣ L')
    (hNL' : N * M ∣ L') (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.twist ψ hLL' hML' (CuspForm.twist (1 : DirichletCharacter ℂ M) hNL hML f) =
      CuspForm.twist ψ hNL' hML' f := by
  rw [CuspForm.twist_twist 1 ψ hNL hML hLL' hML' hNL', one_mul]

/-- *Twisting a cusp form back by the inverse character gives the twist by the trivial
character.* The cusp-form reading of {name}`ModularForm.twist_inv_twist_eq_twist_one`. -/
theorem _root_.CuspForm.twist_inv_twist_eq_twist_one [NeZero M] (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (hLL' : L * M ∣ L') (hML' : M * M ∣ L')
    (hNL' : N * M ∣ L') (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.twist (ψ⁻¹ : DirichletCharacter ℂ M) hLL' hML' (CuspForm.twist ψ hNL hML f) =
      CuspForm.twist (1 : DirichletCharacter ℂ M) hNL' hML' f := by
  rw [CuspForm.twist_twist ψ ψ⁻¹ hNL hML hLL' hML' hNL', mul_inv_cancel]

end TauCeti
