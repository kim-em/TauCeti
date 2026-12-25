/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.PrimePowerOrder
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
import TauCeti.NumberTheory.DirichletCharacter.CoprimeLevel
import TauCeti.NumberTheory.DirichletCharacter.PrimePowerModulus
import scripts.DocRoles

set_option doc.verso true

/-!
# Twists of newforms by characters of $`\mathcal{l}`-power order

Let $`f` be a newform of level $`N` and nebentypus $`\chi`, and let $`\psi` be a Dirichlet character
modulo $`M` with $`\psi^{\mathcal{l}^a} = 1`. The primitive twist $`g` of $`f` by $`\psi`
({name}`HeckeRing.GL2.Newform.primitiveTwist`) has, at every prime $`p \nmid N M`,

$`a_p(g) = \psi(p) a_p(f)` and $`\chi_g(p) = \chi(p) \psi(p)^2`

({name}`HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist`,
{name}`HeckeRing.GL2.Newform.ofUnitHom_primitiveTwist_χ_natCast`).

The values of $`\psi` at integers coprime to $`M` are algebraic integers whose $`\mathcal{l}^a`-th
powers are $`1`, so they reduce to $`1`
({name}`DirichletCharacter.exists_coe_eq_apply_and_map_eq_one`) under every ring homomorphism from
the algebraic integers {lean}`integralClosure ℤ ℂ` to a reduced ring of exponential characteristic
$`\mathcal{l}`. Hence $`f` and $`g` have the same reductions of both Frobenius coordinates $`a_p`
and $`\chi(p) p^{k-1}` at every prime $`p \nmid N M`: twisting by a character of
$`\mathcal{l}`-power order does not change the residual eigensystem, although it changes the
characteristic-zero nebentypus by $`\psi^2`.

This is the first step of Ribet's removal of coefficient-prime level. Let $`\mathcal{l}` be an odd
prime, $`\mathcal{l} \nmid N` and $`r \ge 1`. The $`\mathcal{l}`-component of the nebentypus of a
newform $`f` of level $`N \mathcal{l}^r` is $`\eta \omega` with $`\eta` of order dividing
$`\mathcal{l}^{r-1}` and $`\omega` a character modulo $`\mathcal{l}`
({name}`DirichletCharacter.exists_pow_eq_one_and_eq_mul_changeLevel`). Twisting by the square root
$`\psi = \eta^{(\mathcal{l}^{r-1} - 1) / 2}` of $`\eta^{-1}`, again of order dividing
$`\mathcal{l}^{r-1}`, gives a newform of level dividing $`N \mathcal{l}^{2r}` whose nebentypus, read
at $`N \mathcal{l}^{2r}`, is pulled back from modulus $`N \mathcal{l}`; that is, it is a form on
$`\Gamma_0(N \mathcal{l}^{2r}) \cap \Gamma_1(N \mathcal{l})`. Its residual eigensystem is that of
$`f`.

## Main results

* {forward}`HeckeRing.GL2.Newform.exists_qExpansion_coeff_primitiveTwist_eq_and_map_eq`: the
  residual Hecke eigenvalues of the twist by a character of $`\mathcal{l}`-power order.
* {forward}`HeckeRing.GL2.Newform.exists_ofUnitHom_primitiveTwist_χ_eq_and_map_eq`: the residual
  nebentypus of the twist by a character of $`\mathcal{l}`-power order.
* {forward}`HeckeRing.GL2.Newform.exists_pow_eq_one_and_factorsThrough_primitiveTwist`: the twist of
  a newform of level $`N \mathcal{l}^r` by a character of $`\mathcal{l}`-power order modulo
  $`\mathcal{l}^r` that moves its nebentypus to modulus $`N \mathcal{l}`.

## References

* K. A. Ribet, _Report on mod ℓ representations of Gal(Qbar/Q)_, in _Motives_, Proc. Sympos.
  Pure Math. 55 (1994), proof of Theorem 2.1, Step 1.
-/

public section

namespace HeckeRing.GL2.Newform

open UpperHalfPlane

variable {M N : ℕ} [NeZero N] {k : ℤ}

variable {F : Type*} [CommRing F] [IsReduced F] {ℓ : ℕ} [ExpChar F ℓ]

/-- *Twisting by a character of {lean}`ℓ`-power order keeps the residual Hecke eigenvalues.* Let
$`\psi^{\mathcal{l}^a} = 1` and let {lean}`red` be a ring homomorphism from the algebraic integers
to a reduced ring of exponential characteristic {lean}`ℓ`. At a prime $`p \nmid N M`, an algebraic
integer {lean}`x` with value $`a_p(f)` gives an algebraic integer with value $`a_p` of the primitive
twist of {lean}`f` by {lean}`ψ` and with the same reduction. -/
theorem exists_qExpansion_coeff_primitiveTwist_eq_and_map_eq [NeZero M] (f : Newform N k)
    {ψ : DirichletCharacter ℂ M} {a : ℕ} (hψ : ψ ^ ℓ ^ a = 1) (red : integralClosure ℤ ℂ →+* F)
    {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) (hpM : p.Coprime M) {x : integralClosure ℤ ℂ}
    (hx : (x : ℂ) = (qExpansion 1 f.toCuspForm).coeff p) :
    ∃ y : integralClosure ℤ ℂ,
      (y : ℂ) = (qExpansion 1 (f.primitiveTwist ψ).toCuspForm).coeff p ∧ red y = red x := by
  obtain ⟨z, hz, hz1⟩ := DirichletCharacter.exists_coe_eq_apply_and_map_eq_one hψ red hpM
  refine ⟨z * x, ?_, by rw [map_mul, hz1, one_mul]⟩
  rw [f.qExpansion_coeff_primitiveTwist ψ hp hpN hpM, MulMemClass.coe_mul, hz, hx]

/-- *Twisting by a character of {lean}`ℓ`-power order keeps the residual nebentypus.* Let
$`\psi^{\mathcal{l}^a} = 1` and let {lean}`red` be a ring homomorphism from the algebraic integers
to a reduced ring of exponential characteristic {lean}`ℓ`. At {lean}`n` coprime to {lean}`N` and
{lean}`M`, an algebraic integer {lean}`x` with value $`\chi(n)`, for $`\chi` the nebentypus of
{lean}`f`, gives an algebraic integer with value the nebentypus at {lean}`n` of the primitive twist
of {lean}`f` by {lean}`ψ` and with the same reduction. -/
theorem exists_ofUnitHom_primitiveTwist_χ_eq_and_map_eq [NeZero M] (f : Newform N k)
    {ψ : DirichletCharacter ℂ M} {a : ℕ} (hψ : ψ ^ ℓ ^ a = 1) (red : integralClosure ℤ ℂ →+* F)
    {n : ℕ} (hnN : n.Coprime N) (hnM : n.Coprime M) {x : integralClosure ℤ ℂ}
    (hx : (x : ℂ) = MulChar.ofUnitHom f.χ (n : ZMod N)) :
    ∃ y : integralClosure ℤ ℂ,
      (y : ℂ) = MulChar.ofUnitHom (f.primitiveTwist ψ).χ (n : ZMod (f.primitiveTwistLevel ψ)) ∧
        red y = red x := by
  obtain ⟨z, hz, hz1⟩ := DirichletCharacter.exists_coe_eq_apply_and_map_eq_one hψ red hnM
  refine ⟨x * z ^ 2, ?_, by rw [map_mul, map_pow, hz1, one_pow, mul_one]⟩
  rw [f.ofUnitHom_primitiveTwist_χ_natCast ψ hnN hnM, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    hz, hx]

/-- *Ribet's first character normalization.* Let {lean}`ℓ` be an odd prime, $`r \ne 0` and {lean}`N`
prime to {lean}`ℓ`. For a newform {lean}`f` of level $`N \mathcal{l}^r` there is a character $`\psi`
modulo $`\mathcal{l}^r` with $`\psi^{\mathcal{l}^{r-1}} = 1` such that the primitive twist of
{lean}`f` by $`\psi` has level dividing $`N \mathcal{l}^{2r}`, and its nebentypus, read at level
$`N \mathcal{l}^{2r}`, factors through modulus $`N \mathcal{l}`. Since $`\psi` has {lean}`ℓ`-power
order, the twist has the residual eigensystem of {lean}`f`
({name}`HeckeRing.GL2.Newform.exists_qExpansion_coeff_primitiveTwist_eq_and_map_eq`,
{name}`HeckeRing.GL2.Newform.exists_ofUnitHom_primitiveTwist_χ_eq_and_map_eq`). -/
theorem exists_pow_eq_one_and_factorsThrough_primitiveTwist {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓodd : Odd ℓ) (hr : r ≠ 0) (hN : N.Coprime ℓ) (f : Newform (N * ℓ ^ r) k) :
    ∃ ψ : DirichletCharacter ℂ (ℓ ^ r), ψ ^ ℓ ^ (r - 1) = 1 ∧
      ∃ hL : f.primitiveTwistLevel ψ ∣ N * ℓ ^ (2 * r),
        DirichletCharacter.FactorsThrough
          (MulChar.ofUnitHom ((f.primitiveTwist ψ).χ.comp (ZMod.unitsMap hL))) (N * ℓ) := by
  have hcop : N.Coprime (ℓ ^ r) := hN.pow_right r
  -- split the nebentypus into its tame part `ε` and its `ℓ`-part `η ω`
  obtain ⟨⟨ε, χℓ⟩, hχ⟩ :
      ∃ e, DirichletCharacter.coprimeLevelEquiv hcop e = MulChar.ofUnitHom f.χ :=
    ⟨_, MulEquiv.apply_symm_apply _ _⟩
  rw [DirichletCharacter.coprimeLevelEquiv_apply] at hχ
  obtain ⟨η, ω, hη, rfl⟩ :=
    DirichletCharacter.exists_pow_eq_one_and_eq_mul_changeLevel hℓ.out hr χℓ
  -- twist by the square root `ψ = η^((ℓ^(r-1) - 1) / 2)` of `η⁻¹`, using that `ℓ^(r-1)` is odd
  set ψ := η ^ (ℓ ^ (r - 1) / 2)
  have hψ : ψ ^ ℓ ^ (r - 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hη, one_pow]
  have hψ2 : ψ ^ 2 = η⁻¹ := by
    rw [← pow_mul, eq_inv_iff_mul_eq_one, ← pow_succ,
      Nat.div_two_mul_two_add_one_of_odd (hℓodd.pow), hη]
  have hNL : N * ℓ ^ r ∣ N * ℓ ^ (2 * r) := mul_dvd_mul_left N (pow_dvd_pow ℓ (by omega))
  have hML : ℓ ^ r ∣ N * ℓ ^ (2 * r) := (dvd_mul_left _ N).trans hNL
  have hL : f.primitiveTwistLevel ψ ∣ N * ℓ ^ (2 * r) := by
    refine f.primitiveTwistLevel_dvd ψ hNL ?_ ?_
    · rw [two_mul, pow_add]
      exact dvd_mul_left _ N
    · refine (mul_dvd_mul_left (ℓ ^ r) ((DirichletCharacter.conductor_dvd_level _).trans
        (Nat.lcm_dvd dvd_rfl (dvd_mul_left _ N)))).trans (dvd_of_eq ?_)
      rw [two_mul, pow_add]
      ring
  -- read at `N ℓ^(2r)`, the nebentypus of the twist is `χ ψ² = ε ω`
  have key : MulChar.ofUnitHom ((f.primitiveTwist ψ).χ.comp (ZMod.unitsMap hL)) =
      DirichletCharacter.changeLevel hNL (MulChar.ofUnitHom f.χ) *
        DirichletCharacter.changeLevel hML ψ ^ 2 := by
    rw [f.primitiveTwist_χ_comp_unitsMap ψ hL hNL hML]
    ext u
    simp [DirichletCharacter.changeLevel_def, MulChar.pow_apply_coe]
  refine ⟨ψ, hψ, hL, mul_dvd_mul_left N (dvd_pow_self ℓ (by omega)),
    DirichletCharacter.changeLevel (dvd_mul_right N ℓ) ε *
      DirichletCharacter.changeLevel (dvd_mul_left ℓ N) ω, ?_⟩
  rw [key, ← hχ, ← map_pow, hψ2]
  simp only [map_mul, map_inv, ← DirichletCharacter.changeLevel_trans]
  -- the two copies of `η` are read at `N ℓ^(2r)` through different divisibility proofs
  rw [mul_assoc, mul_inv_cancel_comm]

end HeckeRing.GL2.Newform
