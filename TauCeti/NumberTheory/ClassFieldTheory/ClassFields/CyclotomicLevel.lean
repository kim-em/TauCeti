/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Conductor
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

import TauCeti.FieldTheory.IntermediateField.NormalSubfield.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RaySubgroup
import TauCeti.NumberTheory.Cyclotomic.OddLevel
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The least cyclotomic field containing an abelian extension of $`\mathbb{Q}`

By the Kronecker–Weber theorem every finite abelian extension $`E/\mathbb{Q}` embeds in some
cyclotomic field $`\mathbb{Q}(\zeta_n)`, and it does so exactly when the absolute norm $`f` of the
finite part of the conductor $`\operatorname{abelianConductor}(\mathbb{Q}, E)` divides $`n`
({name (full := TauCeti.ClassFieldTheory.nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd)}`nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd`).
In particular $`f` is the least cyclotomic level of $`E`
({forward (full := TauCeti.ClassFieldTheory.isLeast_absNorm_abelianConductor_finitePart)}`isLeast_absNorm_abelianConductor_finitePart`).
Inside an abelian number field, an intermediate field lies in an $`m`-th cyclotomic subfield exactly
when $`f` divides $`m`
({forward (full := TauCeti.ClassFieldTheory.le_iff_absNorm_abelianConductor_finitePart_dvd)}`le_iff_absNorm_abelianConductor_finitePart_dvd`).
Consequently the root discriminant of $`E` is at most $`f`
({forward (full := TauCeti.ClassFieldTheory.rootDiscr_le_absNorm_abelianConductor_finitePart)}`rootDiscr_le_absNorm_abelianConductor_finitePart`).

The level $`f` is never $`2` modulo $`4`
({forward (full := TauCeti.ClassFieldTheory.absNorm_abelianConductor_finitePart_mod_four_ne_two)}`absNorm_abelianConductor_finitePart_mod_four_ne_two`):
for odd $`m` the fields $`\mathbb{Q}(\zeta_{2m})` and $`\mathbb{Q}(\zeta_m)` coincide, so a level
$`2m` can always be halved.

For the cyclotomic field $`F = \mathbb{Q}(\zeta_n)` itself, the norm group is the ray subgroup of
$`(n)\cdot\infty`, so the conductor of $`F/\mathbb{Q}` is the conductor of the trivial subgroup of
the ray class group modulo $`(n)\cdot\infty`
({forward (full := TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_rayClassConductor_bot)}`abelianConductor_cyclotomic_eq_rayClassConductor_bot`).
So it is the conductor {name}`NumberField.Chebotarev.cyclotomicConductor` (over $`\mathbb{Q}`, at
level $`n`) of the cyclotomic Artin map
({forward (full := TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_cyclotomicConductor)}`abelianConductor_cyclotomic_eq_cyclotomicConductor`),
and hence the conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is trivial for $`n \le 2`
({forward (full := TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_one_of_le_two)}`abelianConductor_cyclotomic_eq_one_of_le_two`),
$`(n)\cdot\infty` for $`n > 2` with $`n \not\equiv 2 \pmod 4`
({forward (full := TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_ratModulus)}`abelianConductor_cyclotomic_eq_ratModulus`),
and $`(n / 2)\cdot\infty` for $`n > 2` with $`n \equiv 2 \pmod 4`
({forward (full := TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_ratModulus_of_mod_four_eq_two)}`abelianConductor_cyclotomic_eq_ratModulus_of_mod_four_eq_two`).

## Main results

* {forward}`TauCeti.ClassFieldTheory.isLeast_absNorm_abelianConductor_finitePart`: the absolute norm
  of the finite part of the conductor is the least cyclotomic level of $`E`.
* {forward}`TauCeti.ClassFieldTheory.le_iff_absNorm_abelianConductor_finitePart_dvd`: an
  intermediate field of an abelian number field lies in an $`m`-th cyclotomic subfield iff its
  finite conductor divides $`m`.
* {forward}`TauCeti.ClassFieldTheory.absNorm_abelianConductor_finitePart_mod_four_ne_two`: the least
  cyclotomic level is not $`2` modulo $`4`.
* {forward}`TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_rayClassConductor_bot`: the
  conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is the conductor of the trivial subgroup of the ray
  class group modulo $`(n)\cdot\infty`.
* {forward}`TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_cyclotomicConductor`: the
  conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is the conductor of its cyclotomic Artin map.
* {forward}`TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_one_of_le_two`,
  {forward}`TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_ratModulus` and
  {forward}`TauCeti.ClassFieldTheory.abelianConductor_cyclotomic_eq_ratModulus_of_mod_four_eq_two`:
  the conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §6 (the conductor of an abelian extension)
  and Chapter VI, Corollary 7.8.
* L. C. Washington, _Introduction to Cyclotomic Fields_, Chapter 3 (the conductor of an abelian
  number field as its least cyclotomic level).
-/

public section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField TauCeti.GlobalNumberFields

/-! ### The least cyclotomic level -/

/-- The root discriminant of an abelian number field is at most its finite conductor. -/
theorem rootDiscr_le_absNorm_abelianConductor_finitePart (E : Type) [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] :
    rootDiscr E ≤ (Ideal.absNorm (abelianConductor ℚ E).finitePart : ℝ) := by
  let f := Ideal.absNorm (abelianConductor ℚ E).finitePart
  let F := CyclotomicField f ℚ
  have : NeZero f := inferInstanceAs (NeZero (Ideal.absNorm (abelianConductor ℚ E).finitePart))
  have : IsCyclotomicExtension {f} ℚ F := CyclotomicField.isCyclotomicExtension f ℚ
  obtain ⟨g⟩ := (nonempty_algHom_cyclotomicField_iff E f).mpr dvd_rfl
  let : Algebra E F := g.toRingHom.toAlgebra
  exact (TauCeti.NumberField.rootDiscr_le_of_extension E F).trans
    (IsCyclotomicExtension.Rat.rootDiscr_le f F)

/-- An intermediate field of an abelian number field lies in an {lean}`m`-th cyclotomic subfield
{lean}`F` exactly when its finite conductor divides {lean}`m`. -/
theorem le_iff_absNorm_abelianConductor_finitePart_dvd {L : Type} [Field L] [NumberField L]
    [IsAbelianGalois ℚ L] (E F : IntermediateField ℚ L) (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ F] :
    E ≤ F ↔ Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ m := by
  rw [← nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd E m F]
  exact ⟨fun h ↦ ⟨IntermediateField.inclusion h⟩,
    fun ⟨g⟩ ↦ IntermediateField.le_of_algHom_of_normal le_rfl g⟩

section LeastLevel

variable (E : Type) [Field E] [NumberField E] [IsAbelianGalois ℚ E]

/-- *The least cyclotomic level of a finite abelian extension $`E/\mathbb{Q}`* is the absolute norm
of the finite part of its conductor: it is the least $`n \ne 0` such that {lean}`E` embeds in
$`\mathbb{Q}(\zeta_n)`. -/
theorem isLeast_absNorm_abelianConductor_finitePart :
    IsLeast {n : ℕ | n ≠ 0 ∧ Nonempty (E →ₐ[ℚ] CyclotomicField n ℚ)}
      (Ideal.absNorm (abelianConductor ℚ E).finitePart) := by
  have hf := NeZero.ne (Ideal.absNorm (abelianConductor ℚ E).finitePart)
  refine ⟨⟨hf, (nonempty_algHom_cyclotomicField_iff E _).mpr dvd_rfl⟩, fun n ⟨hn, hE⟩ ↦ ?_⟩
  have : NeZero n := ⟨hn⟩
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((nonempty_algHom_cyclotomicField_iff E n).mp hE)

/-- *The least cyclotomic level of a finite abelian extension of $`\mathbb{Q}` is not $`2` modulo
$`4`*: for odd $`m` the cyclotomic field $`\mathbb{Q}(\zeta_{2m})` is also $`\mathbb{Q}(\zeta_m)`.
-/
theorem absNorm_abelianConductor_finitePart_mod_four_ne_two :
    Ideal.absNorm (abelianConductor ℚ E).finitePart % 4 ≠ 2 := by
  generalize hf : Ideal.absNorm (abelianConductor ℚ E).finitePart = f
  intro h4
  have : NeZero f := ⟨by omega⟩
  have : NeZero (f / 2) := ⟨by omega⟩
  -- `ℚ(ζ_f)` contains `E`, and it is also the cyclotomic field of level `f / 2`.
  have hE := (nonempty_algHom_cyclotomicField_iff E f).mpr hf.dvd
  -- The cyclotomic instance of `CyclotomicField f ℚ` is supplied explicitly, as in
  -- `nonempty_algHom_cyclotomicField_iff`.
  have : IsCyclotomicExtension {f} ℚ (CyclotomicField f ℚ) :=
    CyclotomicField.isCyclotomicExtension f ℚ
  have : IsCyclotomicExtension {f / 2} ℚ (CyclotomicField f ℚ) :=
    IsCyclotomicExtension.singleton_div_two_of_mod_four_eq_two h4
  have hdvd := (nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd E (f / 2)
    (CyclotomicField f ℚ)).mp hE
  rw [hf] at hdvd
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

end LeastLevel

/-! ### The conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` -/

section Cyclotomic

variable (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]

/-- *The conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is the conductor of the trivial subgroup of
the ray class group modulo $`(n)\cdot\infty`*: the norm group of $`\mathbb{Q}(\zeta_n)` is the ray
subgroup of $`(n)\cdot\infty`. -/
theorem abelianConductor_cyclotomic_eq_rayClassConductor_bot :
    abelianConductor ℚ F =
      Subgroup.rayClassConductor (⊥ : Subgroup (RayClassGroup (ratModulus n (NeZero.ne n)))) :=
  abelianConductor_eq_rayClassConductor_bot_of_range_eq
    (range_ideleClassNormMap_eq_raySubgroup_ratModulus n F)

/-- *The conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is the conductor of its cyclotomic Artin
map*: over $`\mathbb{Q}` both are the conductor of the trivial subgroup of the ray class group
modulo $`(n)\cdot\infty`. -/
theorem abelianConductor_cyclotomic_eq_cyclotomicConductor [IsGalois ℚ F] :
    abelianConductor ℚ F = NumberField.Chebotarev.cyclotomicConductor ℚ F n :=
  (abelianConductor_cyclotomic_eq_rayClassConductor_bot n F).trans
    (NumberField.Chebotarev.cyclotomicConductor_rat_eq_rayClassConductor_bot F).symm

/-- *The conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is trivial* for $`n \le 2`. -/
theorem abelianConductor_cyclotomic_eq_one_of_le_two (h2 : n ≤ 2) :
    abelianConductor ℚ F = Modulus.one ℚ := by
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  rw [abelianConductor_cyclotomic_eq_cyclotomicConductor n F,
    NumberField.Chebotarev.cyclotomicConductor_rat_of_le_two F h2]

/-- *The conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is $`(n)\cdot\infty`* for $`n > 2` not equal
to $`2` modulo $`4`. -/
theorem abelianConductor_cyclotomic_eq_ratModulus (h2 : 2 < n) (h4 : n % 4 ≠ 2) :
    abelianConductor ℚ F = ratModulus n (NeZero.ne n) := by
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  rw [abelianConductor_cyclotomic_eq_cyclotomicConductor n F,
    NumberField.Chebotarev.cyclotomicConductor_rat F h2 h4]

omit [NeZero n] in
/-- *The conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is $`(n / 2)\cdot\infty`* for $`n > 2` equal
to $`2` modulo $`4`, as $`\mathbb{Q}(\zeta_n) = \mathbb{Q}(\zeta_{n / 2})`. -/
theorem abelianConductor_cyclotomic_eq_ratModulus_of_mod_four_eq_two (h2 : 2 < n) (h4 : n % 4 = 2) :
    abelianConductor ℚ F = ratModulus (n / 2) (by omega) := by
  have : NeZero n := ⟨by omega⟩
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  rw [abelianConductor_cyclotomic_eq_cyclotomicConductor n F,
    NumberField.Chebotarev.cyclotomicConductor_rat_of_mod_four_eq_two F h2 h4]

end Cyclotomic

end TauCeti.ClassFieldTheory
