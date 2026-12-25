/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.SubgroupConductor.Rat

import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Surjective
import TauCeti.NumberTheory.NumberField.Global.Cyclotomic.RayClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The conductor of a cyclotomic extension

Let $`F = K(\mu_m)` be an $`m`-th cyclotomic extension of a number field $`K`. Its Artin map
$`\operatorname{cyclotomicArtin}(K, F, m)` factors through the ray class group of the admissible
modulus $`\operatorname{cyclotomicModulus}(K, m)`, with finite part $`(m)` and every real place. The
*conductor* of $`F / K` is the least modulus through which the Artin map factors: the conductor
{name}`Subgroup.rayClassConductor` of the kernel of $`\operatorname{cyclotomicArtin}(K, F, m)` in
the sense of Global Number Fields. It divides $`\operatorname{cyclotomicModulus}(K, m)`, and it is
the least common multiple of the conductors of the ray class characters
$`\chi \circ \operatorname{cyclotomicArtin}(K, F, m)` for the characters $`\chi` of
$`\operatorname{Gal}(F/K)`. It depends only on the extension $`F / K` and not on the level $`m`: if
$`F` is also the $`n`-th cyclotomic extension of $`K`, the conductors of levels $`m` and $`n` agree.

Over $`\mathbb{Q}` the Artin map is injective, and the conductor of
$`\mathbb{Q}(\zeta_m)/\mathbb{Q}` is:

* the trivial modulus for $`m \le 2`, where $`\mathbb{Q}(\zeta_m) = \mathbb{Q}`;
* $`(m)\cdot\infty` for $`m > 2` with $`m` not $`2` modulo $`4`;
* $`(m / 2)\cdot\infty` for $`m > 2` with $`m` equal to $`2` modulo $`4`, where
  $`\mathbb{Q}(\zeta_m) = \mathbb{Q}(\zeta_{m/2})`.

## Main definitions

* {forward}`NumberField.Chebotarev.cyclotomicConductor`: the conductor of $`K(\mu_m) / K`.

## Main results

* {forward}`NumberField.Chebotarev.cyclotomicArtin_rat_injective`: the Artin map over $`\mathbb{Q}`
  is injective.
* {forward}`NumberField.Chebotarev.cyclotomicConductor_dvd`: the conductor divides
  $`\operatorname{cyclotomicModulus}(K, m)`.
* {forward}`NumberField.Chebotarev.cyclotomicConductor_dvd_iff`: for
  $`\mathfrak{n} \mid \operatorname{cyclotomicModulus}(K, m)`, the conductor divides $`\mathfrak{n}`
  exactly when the Artin map factors through
  {name (full := TauCeti.GlobalNumberFields.RayClassGroup)}`RayClassGroup` $`\mathfrak{n}`.
* {forward}`NumberField.Chebotarev.cyclotomicConductor_dvd_iff_forall_conductor_dvd`: the conductor
  divides $`\mathfrak{n}` exactly when the conductor of every Galois character, read on ray classes,
  does.
* {forward}`MonoidHom.conductor_comp_cyclotomicArtin_eq` and
  {forward}`NumberField.Chebotarev.cyclotomicConductor_eq_cyclotomicConductor`: the conductors of
  the Galois characters, and the conductor of $`F / K`, do not depend on the level.
* {forward}`NumberField.Chebotarev.cyclotomicConductor_rat_eq_rayClassConductor_bot`: over
  $`\mathbb{Q}`, the conductor is that of the trivial subgroup of the ray class group of
  $`(m)\cdot\infty`.
* {forward}`NumberField.Chebotarev.cyclotomicConductor_rat_of_le_two`,
  {forward}`NumberField.Chebotarev.cyclotomicConductor_rat`, and
  {forward}`NumberField.Chebotarev.cyclotomicConductor_rat_of_mod_four_eq_two`: the conductor of
  $`\mathbb{Q}(\zeta_m)/\mathbb{Q}`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §6 and Chapter VII, §6.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace NumberField.Chebotarev

open TauCeti.GlobalNumberFields Subgroup

section Conductor

variable (K : Type*) [Field K] [NumberField K] (F : Type*) [Field F] [NumberField F]
  [Algebra K F] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K F] [IsGalois K F]

/-- *The conductor of a cyclotomic extension.* For $`F = K(\mu_m)`, the least modulus through which
the Artin map {lean}`cyclotomicArtin K F m` factors ({forward}`cyclotomicConductor_dvd_iff`): the
conductor of the kernel of the Artin map. It divides {lean}`cyclotomicModulus K m`
({forward}`cyclotomicConductor_dvd`). -/
noncomputable def cyclotomicConductor : Modulus K :=
  rayClassConductor (cyclotomicArtin K F m).ker

/-- The cyclotomic conductor is the ray class conductor of the kernel of the Artin map. -/
theorem cyclotomicConductor_def :
    cyclotomicConductor K F m = (cyclotomicArtin K F m).ker.rayClassConductor := (rfl)

/-- The conductor of $`K(\mu_m) / K` divides the cyclotomic modulus $`(m)` times the real places. -/
theorem cyclotomicConductor_dvd : cyclotomicConductor K F m ∣ cyclotomicModulus K m :=
  rayClassConductor_dvd _

variable {K F m}

/-- *The conductor is the least modulus through which the Artin map factors.* For a divisor
{lean}`𝔫` of {lean}`cyclotomicModulus K m`, the conductor of $`K(\mu_m) / K` divides {lean}`𝔫`
exactly when the Artin map factors through the transition map to the ray class group of {lean}`𝔫`.
-/
theorem cyclotomicConductor_dvd_iff {𝔫 : Modulus K} (h : 𝔫 ∣ cyclotomicModulus K m) :
    cyclotomicConductor K F m ∣ 𝔫 ↔
      ∃ φ : RayClassGroup 𝔫 →* (F ≃ₐ[K] F), φ.comp (classMap h) = cyclotomicArtin K F m := by
  rw [cyclotomicConductor, rayClassConductor_dvd_iff h]
  refine ⟨fun hker ↦ ⟨(classMap h).liftOfSurjective (classMap_surjective h) ⟨_, hker⟩,
    MonoidHom.ext fun c ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]⟩, ?_⟩
  rintro ⟨φ, hφ⟩ c hc
  rw [MonoidHom.mem_ker, ← hφ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hc, map_one]

/-- *The conductor is the least common multiple of the conductors of the Galois characters.* The
conductor of $`K(\mu_m) / K` divides {lean}`𝔫` exactly when, for every character $`\chi` of
$`\operatorname{Gal}(F/K)`, the conductor of the ray class character
$`\chi \circ \operatorname{cyclotomicArtin}(K, F, m)` divides {lean}`𝔫`. -/
theorem cyclotomicConductor_dvd_iff_forall_conductor_dvd {𝔫 : Modulus K} :
    cyclotomicConductor K F m ∣ 𝔫 ↔
      ∀ χ : (F ≃ₐ[K] F) →* ℂˣ,
        RayClassCharacter.conductor (χ.comp (cyclotomicArtin K F m)) ∣ 𝔫 := by
  rw [cyclotomicConductor, rayClassConductor_dvd_iff_forall_conductor_dvd]
  refine ⟨fun h χ ↦ h _ fun c hc ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hc, map_one], fun h η hη ↦ ?_⟩
  -- A ray class character trivial on the kernel of the surjective Artin map factors through it.
  have hη' : (MonoidHom.liftOfSurjective (cyclotomicArtin K F m)
      (cyclotomicArtin_surjective K F m) ⟨η, hη⟩).comp (cyclotomicArtin K F m) = η :=
    MonoidHom.ext fun c ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]
  exact hη' ▸ h _

/-- The conductor of every Galois character of $`K(\mu_m) / K`, read on ray classes, divides the
conductor of $`K(\mu_m) / K`. -/
theorem conductor_comp_cyclotomicArtin_dvd (χ : (F ≃ₐ[K] F) →* ℂˣ) :
    RayClassCharacter.conductor (χ.comp (cyclotomicArtin K F m)) ∣ cyclotomicConductor K F m :=
  cyclotomicConductor_dvd_iff_forall_conductor_dvd.mp (Modulus.dvd_refl _) χ

end Conductor

section Level

/-! ### Independence of the level

A field can be the $`m`-th cyclotomic extension of $`K` for several levels $`m`:
$`\mathbb{Q}(\zeta_6) = \mathbb{Q}(\zeta_3)`. The cyclotomic moduli of two levels $`m` and $`n` both
divide that of $`m \cdot n`, and on its ray class group the two Artin maps agree
({name}`cyclotomicArtin_comp_classMap_eq`). So for each Galois character $`\chi`, the ray class
characters $`\chi \circ \operatorname{cyclotomicArtin}(K, F, m)` and
$`\chi \circ \operatorname{cyclotomicArtin}(K, F, n)` induce the same character of the modulus of
level $`m \cdot n`, and hence have the same conductor. The conductor of $`F / K` is therefore the
same at both levels. -/

variable {K : Type*} [Field K] [NumberField K] {F : Type*} [Field F] [NumberField F]
  [Algebra K F] [IsGalois K F] {m n : ℕ} [NeZero m] [NeZero n]
  [IsCyclotomicExtension {m} K F] [IsCyclotomicExtension {n} K F]

/-- *The conductor of a Galois character does not depend on the level.* If {lean}`F` is both the
{lean}`m`-th and the {lean}`n`-th cyclotomic extension of {lean}`K`, then for every character
{lean}`χ` of $`\operatorname{Gal}(F/K)` the ray class characters {lean}`χ ∘ cyclotomicArtin K F m`
and {lean}`χ ∘ cyclotomicArtin K F n` have the same conductor. -/
theorem _root_.MonoidHom.conductor_comp_cyclotomicArtin_eq (χ : (F ≃ₐ[K] F) →* ℂˣ) :
    RayClassCharacter.conductor (χ.comp (cyclotomicArtin K F m)) =
      RayClassCharacter.conductor (χ.comp (cyclotomicArtin K F n)) := by
  have hm := cyclotomicModulus_dvd_cyclotomicModulus (K := K) (dvd_mul_right m n)
  have hn := cyclotomicModulus_dvd_cyclotomicModulus (K := K) (dvd_mul_left n m)
  -- Both characters induce the same character of the modulus of level `m * n`.
  refine RayClassCharacter.conductor_eq_of_induced_eq hm hn <| MonoidHom.ext fun c ↦ ?_
  simp only [RayClassCharacter.induced_apply, MonoidHom.comp_apply]
  exact congrArg χ (DFunLike.congr_fun (cyclotomicArtin_comp_classMap_eq hm hn) c)

/-- *The conductor of a cyclotomic extension depends only on the extension.* If {lean}`F` is both
the {lean}`m`-th and the {lean}`n`-th cyclotomic extension of {lean}`K`, the conductors of levels
{lean}`m` and {lean}`n` agree. -/
theorem cyclotomicConductor_eq_cyclotomicConductor :
    cyclotomicConductor K F m = cyclotomicConductor K F n := by
  refine Modulus.dvd_antisymm (cyclotomicConductor_dvd_iff_forall_conductor_dvd.mpr fun χ ↦ ?_)
    (cyclotomicConductor_dvd_iff_forall_conductor_dvd.mpr fun χ ↦ ?_)
  · rw [χ.conductor_comp_cyclotomicArtin_eq (n := n)]
    exact conductor_comp_cyclotomicArtin_dvd χ
  · rw [χ.conductor_comp_cyclotomicArtin_eq (n := m)]
    exact conductor_comp_cyclotomicArtin_dvd χ

end Level

section Rat

variable (m : ℕ) [NeZero m]

/-- Over $`\mathbb{Q}`, the cyclotomic modulus of level {lean}`m` is $`(m)\cdot\infty`. -/
@[simp] theorem cyclotomicModulus_rat : cyclotomicModulus ℚ m = ratModulus m (NeZero.ne m) :=
  Modulus.ext (by rw [cyclotomicModulus_finitePart, ratModulus_finitePart]) <| Finset.ext fun w ↦
    ⟨fun _ ↦ by
      rw [ratModulus_infinitePart, Finset.mem_singleton]
      exact Subtype.ext (Subsingleton.elim _ _),
    fun _ ↦ mem_cyclotomicModulus_infinitePart ℚ m w⟩

variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {m} ℚ F] [IsGalois ℚ F]
  {m}

/-- The cyclotomic Artin map over $`\mathbb{Q}` is injective. -/
theorem cyclotomicArtin_rat_injective : Function.Injective (cyclotomicArtin ℚ F m) := by
  -- Abstract the modulus so its equality transports both the map and its unramifiedness input.
  have key (𝔪 : Modulus ℚ) (h𝔪 : 𝔪 = ratModulus m (NeZero.ne m))
      (φ : RayClassGroup 𝔪 →* (F ≃ₐ[ℚ] F))
      (hunram : ∀ (v : HeightOneSpectrum (𝓞 ℚ)), v ∉ 𝔪.support →
        ∀ (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 ℚ) Q)
      (hcomp : φ.comp (rayClassMk 𝔪) = TauCeti.NumberFieldArithmetic.artinHomAway
        (IsCyclotomicExtension.isMulCommutative {m} ℚ F).is_comm.comm 𝔪.support hunram) :
      Function.Injective φ := by
    subst 𝔪
    have heq : φ = (ratModulusEquivGal m F).toMonoidHom := by
      apply MonoidHom.ext
      intro c
      obtain ⟨I, rfl⟩ := rayClassMk_surjective (ratModulus m (NeZero.ne m)) c
      exact DFunLike.congr_fun (hcomp.trans (ratModulusEquivGal_comp_rayClassMk m F).symm) I
    rw [heq]
    exact (ratModulusEquivGal m F).injective
  exact key _ (cyclotomicModulus_rat m) _ _ (cyclotomicArtin_comp_rayClassMk (K := ℚ) F m)

/-- *Over $`\mathbb{Q}` the cyclotomic conductor is the conductor of the trivial subgroup of the ray
class group of $`(m)\cdot\infty`*: the cyclotomic Artin map over $`\mathbb{Q}` is injective. -/
theorem cyclotomicConductor_rat_eq_rayClassConductor_bot :
    cyclotomicConductor ℚ F m =
      rayClassConductor (⊥ : Subgroup (RayClassGroup (ratModulus m (NeZero.ne m)))) := by
  rw [cyclotomicConductor, (MonoidHom.ker_eq_bot_iff _).mpr (cyclotomicArtin_rat_injective F)]
  rw [cyclotomicModulus_rat]

/-- *The conductor of $`\mathbb{Q}(\zeta_m)/\mathbb{Q}` for $`m \le 2` is trivial*: then
$`\mathbb{Q}(\zeta_m) = \mathbb{Q}`. -/
@[simp] theorem cyclotomicConductor_rat_of_le_two (hm : m ≤ 2) :
    cyclotomicConductor ℚ F m = Modulus.one ℚ := by
  rw [cyclotomicConductor_rat_eq_rayClassConductor_bot,
    rayClassConductor_bot_ratModulus_of_le_two hm]

/-- *The conductor of $`\mathbb{Q}(\zeta_m)/\mathbb{Q}` is $`(m)\cdot\infty`* for $`m > 2` not equal
to $`2` modulo $`4`. -/
@[simp] theorem cyclotomicConductor_rat (h2 : 2 < m) (h4 : m % 4 ≠ 2) :
    cyclotomicConductor ℚ F m = ratModulus m (NeZero.ne m) := by
  rw [cyclotomicConductor_rat_eq_rayClassConductor_bot,
    rayClassConductor_bot_ratModulus h2 h4]

/-- *The conductor of $`\mathbb{Q}(\zeta_m)/\mathbb{Q}` is $`(m / 2)\cdot\infty`* for $`m > 2` equal
to $`2` modulo $`4`: then $`\mathbb{Q}(\zeta_m) = \mathbb{Q}(\zeta_{m/2})` with $`m / 2` odd. -/
@[simp] theorem cyclotomicConductor_rat_of_mod_four_eq_two (h2 : 2 < m) (h4 : m % 4 = 2) :
    cyclotomicConductor ℚ F m = ratModulus (m / 2) (by omega) := by
  rw [cyclotomicConductor_rat_eq_rayClassConductor_bot,
    rayClassConductor_bot_ratModulus_of_mod_four_eq_two h2 h4]

end Rat

end NumberField.Chebotarev
