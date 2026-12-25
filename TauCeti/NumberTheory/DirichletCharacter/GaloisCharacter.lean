/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import scripts.DocRoles

set_option doc.verso true

/-!
# Dirichlet characters as Galois characters

A Dirichlet character $`\varepsilon` of level $`N` with values in a commutative monoid with zero
$`R` is a character of $`(\mathbb{Z}/N)^x`. Composing it with the cyclotomic character mod $`N`, the
action of the absolute Galois group $`G_K` on the $`N`-th roots of unity, gives a character
$`\varepsilon_{\mathrm{Gal}}`, a monoid homomorphism from $`G_K` to $`R^\times` for every field $`K`
in which $`N` is nonzero. Over $`\mathbb{Q}` this is the Galois character attached to $`\varepsilon`
through $`\operatorname{Gal}(\mathbb{Q}(\zeta_N)/\mathbb{Q}) \cong (\mathbb{Z}/N)^x`
({forward}`DirichletCharacter.toGalois_apply_eq_galEquivZMod`).

The character is normalised by *arithmetic* Frobenius: for a number field $`F`, at an arithmetic
Frobenius lift $`\sigma` at a prime $`Q` of $`F^{\mathrm{alg}}` not dividing $`N`,
$`\varepsilon_{\mathrm{Gal}}(\sigma) = \varepsilon(q)` where $`q` is the norm of
$`Q \cap \mathcal{O} F`; over $`\mathbb{Q}` this reads
$`\varepsilon_{\mathrm{Gal}}(\operatorname{Frob}_p) = \varepsilon(p)`. Every complex conjugation
$`c` has $`\varepsilon_{\mathrm{Gal}}(c) = \varepsilon(-1)`, so
$`\varepsilon_{\mathrm{Gal}}(c) = -1` exactly when $`\varepsilon` is odd.

The Galois character is unchanged by raising the level
({forward}`DirichletCharacter.toGalois_changeLevel`) and its kernel is open. Over $`\mathbb{Q}` the
cyclotomic character mod $`N` is surjective, so a character of level $`N` is determined by its
Galois character, and two characters of arbitrary levels have the same Galois character exactly when
they agree at the least common multiple of the levels; in particular they then have the same
conductor.

## Main definitions

* {forward}`DirichletCharacter.toGalois`: the Galois character (a monoid homomorphism from $`G_K` to
  $`R^\times`) of a Dirichlet character.

## Main results

* {forward}`DirichletCharacter.coe_toGalois_eq_apply_absNorm`:
  $`\varepsilon_{\mathrm{Gal}}(\operatorname{Frob}_Q) = \varepsilon(N(Q \cap \mathcal{O} F))`; over
  $`\mathbb{Q}`, {forward}`DirichletCharacter.coe_toGalois_eq_apply_absNorm_rat` gives
  $`\varepsilon_{\mathrm{Gal}}(\operatorname{Frob}_p) = \varepsilon(p)` for $`p \nmid N`.
* {forward}`DirichletCharacter.coe_toGalois_eq_apply_neg_one_of_isConj`:
  $`\varepsilon_{\mathrm{Gal}}(c) = \varepsilon(-1)`.
* {forward}`DirichletCharacter.toGalois_changeLevel`: invariance under change of level.
* {forward}`DirichletCharacter.isOpen_ker_toGalois`,
  {forward}`DirichletCharacter.continuous_toGalois`: the Galois character has open kernel, so it is
  continuous for every topology on $`R`.
* {forward}`DirichletCharacter.toGalois_apply_eq_galEquivZMod`: over $`\mathbb{Q}`, the Galois
  character is $`\varepsilon` composed with restriction to $`\mathbb{Q}(\zeta_N)` and
  {name}`IsCyclotomicExtension.Rat.galEquivZMod`.
* {forward}`DirichletCharacter.toGalois_injective`,
  {forward}`DirichletCharacter.toGalois_eq_toGalois_iff`,
  {forward}`DirichletCharacter.conductor_eq_of_toGalois_eq`: over $`\mathbb{Q}`, a Dirichlet
  character is determined by its Galois character up to change of level, and primitive characters
  with the same Galois character have the same level.

## References

* P. Deligne, _Formes modulaires et représentations de GL(2)_, in *Modular functions of one
  variable II*, Lecture Notes in Math. 349 (1973), §2.3.
* L. C. Washington, _Introduction to Cyclotomic Fields_, Chapter 3.
-/

public section

open NumberField TauCeti

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {N : ℕ}

section Field

variable (ε : DirichletCharacter R N) (K : Type*) [Field K] [NeZero (N : K)]

/-- The *Galois character* of a Dirichlet character {lean}`ε` of level {lean}`N`: the composite of
the cyclotomic character mod {lean}`N` of $`G_K`, its action on the {lean}`N`-th roots of unity,
with {lean}`ε` on $`(\mathbb{Z}/N)^x`. Over $`\mathbb{Q}` it sends an arithmetic Frobenius at
$`p \nmid N` to $`\varepsilon(p)`. -/
noncomputable def toGalois : Field.absoluteGaloisGroup K →* Rˣ :=
  ε.toUnitHom.comp (localModularCyclotomicCharacter K N)

theorem toGalois_apply (σ : Field.absoluteGaloisGroup K) :
    ε.toGalois K σ = ε.toUnitHom (localModularCyclotomicCharacter K N σ) :=
  (rfl)

/-- The value of the Galois character at {lean}`σ` is {lean}`ε` at the cyclotomic character of
{lean}`σ`. -/
@[simp]
theorem coe_toGalois_apply (σ : Field.absoluteGaloisGroup K) :
    (ε.toGalois K σ : R) = ε (localModularCyclotomicCharacter K N σ) :=
  MulChar.coe_toUnitHom ε _

/-- The trivial Dirichlet character gives the trivial Galois character. -/
@[simp]
theorem toGalois_one : (1 : DirichletCharacter R N).toGalois K = 1 :=
  MonoidHom.ext fun σ ↦ Units.ext <| by simp

/-- The Galois character of a product is the product of the Galois characters. -/
@[simp]
theorem toGalois_mul (ε' : DirichletCharacter R N) :
    (ε * ε').toGalois K = ε.toGalois K * ε'.toGalois K :=
  MonoidHom.ext fun σ ↦ Units.ext <| by simp

/-- The Galois character of the inverse character is the inverse of the Galois character. -/
@[simp]
theorem toGalois_inv : ε⁻¹.toGalois K = (ε.toGalois K)⁻¹ :=
  MonoidHom.ext fun σ ↦ Units.ext <| by
    rw [coe_toGalois_apply, MulChar.inv_apply_eq_inv, ← coe_toGalois_apply, Ring.inverse_unit,
      MonoidHom.inv_apply]

/-- The Galois character is trivial on the kernel of the cyclotomic character mod {lean}`N`. -/
theorem ker_localModularCyclotomicCharacter_le_ker_toGalois :
    (localModularCyclotomicCharacter K N).ker ≤ (ε.toGalois K).ker := fun σ hσ ↦ by
  rw [MonoidHom.mem_ker, toGalois_apply, MonoidHom.mem_ker.mp hσ, map_one]

/-- The Galois character has open kernel in the Krull topology. -/
theorem isOpen_ker_toGalois :
    IsOpen ((ε.toGalois K).ker : Set (Field.absoluteGaloisGroup K)) :=
  Subgroup.isOpen_mono (ε.ker_localModularCyclotomicCharacter_le_ker_toGalois K)
    (isOpen_ker_localModularCyclotomicCharacter K N)

/-- The Galois character is continuous for the Krull topology and every topology on {lean}`R`. -/
theorem continuous_toGalois [TopologicalSpace R] : Continuous (ε.toGalois K) :=
  (ε.toGalois K).continuous_of_isOpen_ker (ε.isOpen_ker_toGalois K)

/-- *Change of level.* Raising the level of a Dirichlet character does not change its Galois
character. -/
@[simp]
theorem toGalois_changeLevel {M : ℕ} [NeZero (M : K)] (h : N ∣ M) :
    (changeLevel h ε).toGalois K = ε.toGalois K := by
  ext σ
  rw [toGalois_apply, toGalois_apply, changeLevel_toUnitHom, MonoidHom.comp_apply,
    unitsMap_localModularCyclotomicCharacter]

/-- *Complex conjugation.* Every complex conjugation $`\sigma \in G_K`, for a ring embedding
$`\iota : K^{\mathrm{alg}} \to \mathbb{C}`, has
$`\varepsilon_{\mathrm{Gal}}(\sigma) = \varepsilon(-1)`. -/
theorem coe_toGalois_eq_apply_neg_one_of_isConj {ι : AlgebraicClosure K →+* ℂ}
    {σ : Field.absoluteGaloisGroup K} (hσ : ComplexEmbedding.IsConj ι σ) :
    (ε.toGalois K σ : R) = ε (-1) := by
  rw [coe_toGalois_apply, localModularCyclotomicCharacter_eq_neg_one_of_isConj N hσ,
    Units.val_neg, Units.val_one]

end Field

/-- *Arithmetic Frobenius.* For a number field {lean}`F` and an arithmetic Frobenius lift
$`\sigma \in G_F` at a prime {lean}`Q` of the integral closure of {lean}`𝓞 F` in $`F^{\mathrm{alg}}`
with $`N \notin Q`, the Galois character takes the value $`\varepsilon(q)` at {lean}`σ`, where $`q`
is the norm of $`Q \cap \mathcal{O} F`. -/
theorem coe_toGalois_eq_apply_absNorm [NeZero N] (ε : DirichletCharacter R N) {F : Type*}
    [Field F] [NumberField F] {σ : Field.absoluteGaloisGroup F}
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}
    (hσ : GaloisRep.IsArithFrobAtIntegralPrime σ Q)
    (hN : (N : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) :
    (ε.toGalois F σ : R) = ε (Ideal.absNorm (Q.under (𝓞 F))) := by
  rw [coe_toGalois_apply, GaloisRep.localModularCyclotomicCharacter_eq_absNorm N hσ hN]

section Rat

variable [NeZero N]

/-- *Arithmetic Frobenius over $`\mathbb{Q}`.* Let $`\sigma \in G_{\mathbb{Q}}` be an arithmetic
Frobenius lift at a prime {lean}`Q` of the integral closure of {lean}`𝓞 ℚ` in
$`\mathbb{Q}^{\mathrm{alg}}` lying over a place {lean}`v` of $`\mathbb{Q}` whose rational prime
$`p = N(v)` does not divide {lean}`N`. Then $`\varepsilon_{\mathrm{Gal}}(\sigma) = \varepsilon(p)`.
-/
theorem coe_toGalois_eq_apply_absNorm_rat (ε : DirichletCharacter R N)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hv : ¬Ideal.absNorm v.asIdeal ∣ N) {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : GaloisRep.IsArithFrobAtIntegralPrime σ Q) :
    (ε.toGalois ℚ σ : R) = ε (Ideal.absNorm v.asIdeal) := by
  rw [ε.coe_toGalois_eq_apply_absNorm hσ (Rat.HeightOneSpectrum.natCast_notMem_of_under_eq hQv hv),
    hQv]

/-- Over $`\mathbb{Q}`, the Galois character of {lean}`ε` is {lean}`ε` composed with the restriction
to an {lean}`N`-th cyclotomic field $`L \subseteq \mathbb{Q}^{\mathrm{alg}}` and the isomorphism
{name}`IsCyclotomicExtension.Rat.galEquivZMod` of $`\operatorname{Gal}(L/\mathbb{Q})` with
$`(\mathbb{Z}/N)^x`. -/
theorem toGalois_apply_eq_galEquivZMod (ε : DirichletCharacter R N) (L : Type*) [Field L]
    [NumberField L] [IsCyclotomicExtension {N} ℚ L] [Algebra L (AlgebraicClosure ℚ)] [Normal ℚ L]
    (σ : Field.absoluteGaloisGroup ℚ) :
    ε.toGalois ℚ σ =
      ε.toUnitHom (IsCyclotomicExtension.Rat.galEquivZMod N L (σ.restrictNormal L)) := by
  rw [toGalois_apply, galEquivZMod_restrictNormal]

variable (R N) in
/-- Over $`\mathbb{Q}`, a Dirichlet character of level {lean}`N` is determined by its Galois
character, since the cyclotomic character mod {lean}`N` of $`G_{\mathbb{Q}}` is surjective. -/
theorem toGalois_injective :
    Function.Injective fun ε : DirichletCharacter R N ↦ ε.toGalois ℚ := fun ε ε' h ↦ by
  refine (toUnitHom_inj ε ε').mp (MonoidHom.ext fun u ↦ ?_)
  obtain ⟨σ, rfl⟩ := surjective_localModularCyclotomicCharacter_rat N u
  exact DFunLike.congr_fun h σ

/-- Over $`\mathbb{Q}`, Dirichlet characters of levels {lean}`N` and {lean}`M` have the same Galois
character exactly when they agree after raising both levels to {lean}`lcm N M`. -/
theorem toGalois_eq_toGalois_iff {M : ℕ} [NeZero M] (ε : DirichletCharacter R N)
    (ε' : DirichletCharacter R M) :
    ε.toGalois ℚ = ε'.toGalois ℚ ↔
      changeLevel (Nat.dvd_lcm_left N M) ε = changeLevel (Nat.dvd_lcm_right N M) ε' := by
  have : NeZero (Nat.lcm N M) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  rw [← (toGalois_injective R (Nat.lcm N M)).eq_iff, toGalois_changeLevel, toGalois_changeLevel]

/-- Over $`\mathbb{Q}`, Dirichlet characters with the same Galois character have the same conductor.
-/
theorem conductor_eq_of_toGalois_eq {M : ℕ} [NeZero M] {ε : DirichletCharacter R N}
    {ε' : DirichletCharacter R M} (h : ε.toGalois ℚ = ε'.toGalois ℚ) :
    ε.conductor = ε'.conductor := by
  have : NeZero (Nat.lcm N M) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  have h' := congrArg conductor ((toGalois_eq_toGalois_iff ε ε').mp h)
  rwa [conductor_changeLevel, conductor_changeLevel] at h'

/-- Over $`\mathbb{Q}`, primitive Dirichlet characters with the same Galois character have the same
level; by {name}`DirichletCharacter.toGalois_injective` they are then equal. -/
theorem IsPrimitive.level_eq_of_toGalois_eq {M : ℕ} [NeZero M] {ε : DirichletCharacter R N}
    {ε' : DirichletCharacter R M} (hε : ε.IsPrimitive) (hε' : ε'.IsPrimitive)
    (h : ε.toGalois ℚ = ε'.toGalois ℚ) : N = M :=
  hε.symm.trans ((conductor_eq_of_toGalois_eq h).trans hε')

end Rat

end DirichletCharacter
