/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.Multiquadratic.ResidueDegree
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import scripts.DocRoles

set_option doc.verso true

/-!
# Global Artin symbols of primes in quadratic extensions of $`\mathbb{Q}`

Let $`E = \mathbb{Q}(r)` be a number field generated over $`\mathbb{Q}` by a square root $`r` of an
integer $`d : \mathbb{Z}`, assumed abelian Galois over $`\mathbb{Q}` (as supplied by
{name}`TauCeti.Multiquadratic.isGalois_of_adjoin_eq_top` and
{name}`TauCeti.Multiquadratic.isMulCommutative_of_adjoin_eq_top`, or
{name}`TauCeti.Multiquadratic.isAbelianGalois` for an intermediate field). For a finite place $`v`
of $`\mathbb{Q}` unramified in $`E`, the finite global Artin symbol
$`\operatorname{ideleClassArtinMap}(\mathbb{Q}, E, \operatorname{primeIdeleClass}(\mathbb{Q}, v))`
is an arithmetic Frobenius at every prime $`Q` of $`\mathcal{O} E` above $`v`
({name (full := TauCeti.ClassFieldTheory.ideleClassArtinMap_isArithFrobAt)}`ideleClassArtinMap_isArithFrobAt`).

Evaluating that Frobenius on the generator $`r` yields the classical quadratic splitting criteria:

* at an odd rational prime $`p \nmid d` with $`N(v) = p`,
  $`\operatorname{ideleClassArtinMap}(\mathbb{Q}, E, \operatorname{primeIdeleClass}(\mathbb{Q}, v)) = 1`
  if and only if $`\operatorname{legendreSym}(p, d) = 1`
  ({forward (full := TauCeti.ClassFieldTheory.ideleClassArtinMap_sqrt_prime_odd_eq_one_iff)}`ideleClassArtinMap_sqrt_prime_odd_eq_one_iff`);
* when $`d \equiv 1 (\operatorname{mod}(4))` and $`v` is the dyadic prime ($`N(v) = 2`),
  $`\operatorname{ideleClassArtinMap}(\mathbb{Q}, E, \operatorname{primeIdeleClass}(\mathbb{Q}, v)) = 1`
  if and only if $`d \equiv 1 (\operatorname{mod}(8))`
  ({forward (full := TauCeti.ClassFieldTheory.ideleClassArtinMap_sqrt_prime_two_eq_one_iff)}`ideleClassArtinMap_sqrt_prime_two_eq_one_iff`).

Both evaluations are also provided directly for an intermediate field $`\mathbb{Q}(r)` inside a
larger number field $`L`
({forward (full := TauCeti.ClassFieldTheory.ideleClassArtinMap_adjoin_sqrt_prime_odd_eq_one_iff)}`ideleClassArtinMap_adjoin_sqrt_prime_odd_eq_one_iff`
and
{forward (full := TauCeti.ClassFieldTheory.ideleClassArtinMap_adjoin_sqrt_prime_two_eq_one_iff)}`ideleClassArtinMap_adjoin_sqrt_prime_two_eq_one_iff`).

## Main results

* {forward}`TauCeti.ClassFieldTheory.ideleClassArtinMap_sqrt_prime_odd_eq_one_iff`: Legendre-symbol
  criterion for
  $`\operatorname{ideleClassArtinMap}(\mathbb{Q}, E, \operatorname{primeIdeleClass}(\mathbb{Q}, v)) = 1`
  at an odd prime $`p \nmid d`.
* {forward}`TauCeti.ClassFieldTheory.ideleClassArtinMap_sqrt_prime_two_eq_one_iff`: mod-$`8`
  criterion for
  $`\operatorname{ideleClassArtinMap}(\mathbb{Q}, E, \operatorname{primeIdeleClass}(\mathbb{Q}, v)) = 1`
  at $`p = 2` when $`d \equiv 1 (\operatorname{mod}(4))`.
* {forward}`TauCeti.ClassFieldTheory.ideleClassArtinMap_adjoin_sqrt_prime_odd_eq_one_iff`,
  {forward}`TauCeti.ClassFieldTheory.ideleClassArtinMap_adjoin_sqrt_prime_two_eq_one_iff`: the same
  evaluations for $`\mathbb{Q}(r)` inside an ambient number field $`L`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §5.
* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, §3.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField _root_.IntermediateField

section Generated

variable {E : Type} [Field E] [NumberField E] [IsAbelianGalois ℚ E]

/-- *Global Artin symbol of an odd prime in $`\mathbb{Q}(\sqrt{d})`.* For {lean}`E` generated over
$`\mathbb{Q}` by {lean}`r` with $`r^2 = d` ($`d : \mathbb{Z}`) and an odd rational prime
$`p \nmid d` represented by {lean}`v` ($`N(v) = p`), the Artin symbol
{lean}`ideleClassArtinMap ℚ E (primeIdeleClass ℚ v)` is trivial if and only if
{lean}`legendreSym p d = 1`. -/
theorem ideleClassArtinMap_sqrt_prime_odd_eq_one_iff {r : E} {d : ℤ}
    (hr : r ^ 2 = algebraMap ℤ E d) (hgen : IntermediateField.adjoin ℚ {r} = ⊤)
    (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} [Fact p.Prime]
    (hpv : Ideal.absNorm v.asIdeal = p) (hodd : p ≠ 2) (hpd : ¬ (p : ℤ) ∣ d) :
    ideleClassArtinMap ℚ E (primeIdeleClass ℚ v) = 1 ↔ legendreSym p d = 1 := by
  have hr' : ∀ _ : Unit, r ^ 2 = algebraMap ℤ E d := fun _ ↦ hr
  have htop : IntermediateField.adjoin ℚ (Set.range fun _ : Unit ↦ r) = ⊤ := by
    rwa [Set.range_const]
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    hpv ▸ _root_.Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  have := Multiquadratic.isUnramifiedAt_of_forall_not_dvd hr' htop hodd (fun _ ↦ hpd) Q
  rw [TauCeti.IntermediateField.algEquiv_eq_one_iff_of_adjoin_eq_top hgen]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact NumberField.isArithFrobAt_apply_sqrt_eq_self_iff hodd hpd hr Q
    ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ Q).mp (ideleClassArtinMap_isArithFrobAt E v Q))

/-- *Global Artin symbol at $`2` in $`\mathbb{Q}(\sqrt{d})` when
$`d \equiv 1 (\operatorname{mod}(4))`.* For {lean}`E` generated over $`\mathbb{Q}` by {lean}`r` with
$`r^2 = d` ($`d : \mathbb{Z}`, {lean}`d % 4 = 1`) and the dyadic prime {lean}`v` of $`\mathbb{Q}`
($`N(v) = 2`), the Artin symbol {lean}`ideleClassArtinMap ℚ E (primeIdeleClass ℚ v)` is trivial if
and only if {lean}`d % 8 = 1`. -/
theorem ideleClassArtinMap_sqrt_prime_two_eq_one_iff {r : E} {d : ℤ}
    (hr : r ^ 2 = algebraMap ℤ E d) (hgen : IntermediateField.adjoin ℚ {r} = ⊤) (hd4 : d % 4 = 1)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = 2) :
    ideleClassArtinMap ℚ E (primeIdeleClass ℚ v) = 1 ↔ d % 8 = 1 := by
  have hr' : ∀ _ : Unit, r ^ 2 = algebraMap ℤ E d := fun _ ↦ hr
  have htop : IntermediateField.adjoin ℚ (Set.range fun _ : Unit ↦ r) = ⊤ := by
    rwa [Set.range_const]
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  have : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by
    have h := _root_.Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
    rwa [hv, Nat.cast_ofNat] at h
  have := Multiquadratic.isUnramifiedAt_of_forall_mod_four_eq_one hr' htop (fun _ ↦ hd4) Q
  rw [TauCeti.IntermediateField.algEquiv_eq_one_iff_of_adjoin_eq_top hgen]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight hr hd4 Q
    ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ Q).mp (ideleClassArtinMap_isArithFrobAt E v Q))

end Generated

section AdjoinSimple

variable {L : Type} [Field L] [NumberField L]

/-- For $`r \in L` with $`r^2 = d` ($`d : \mathbb{Z}`) and an odd rational prime $`p \nmid d`
represented by {lean}`v` ($`N(v) = p`), the quadratic Artin symbol
{lean}`ideleClassArtinMap ℚ ℚ⟮r⟯ (primeIdeleClass ℚ v)` is trivial if and only if
{lean}`legendreSym p d = 1`. -/
theorem ideleClassArtinMap_adjoin_sqrt_prime_odd_eq_one_iff {r : L} [IsAbelianGalois ℚ ℚ⟮r⟯]
    {d : ℤ} (hr : r ^ 2 = algebraMap ℤ L d) (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} [Fact p.Prime]
    (hpv : Ideal.absNorm v.asIdeal = p) (hodd : p ≠ 2) (hpd : ¬ (p : ℤ) ∣ d) :
    ideleClassArtinMap ℚ ℚ⟮r⟯ (primeIdeleClass ℚ v) = 1 ↔ legendreSym p d = 1 :=
  ideleClassArtinMap_sqrt_prime_odd_eq_one_iff (r := AdjoinSimple.gen ℚ r)
    (Subtype.ext (by simpa using hr)) (IntermediateField.adjoin_adjoinSimple_gen_eq_top r)
    v hpv hodd hpd

/-- For $`r \in L` with $`r^2 = d` ($`d : \mathbb{Z}`, {lean}`d % 4 = 1`) and the dyadic prime
{lean}`v` of $`\mathbb{Q}` ($`N(v) = 2`), the quadratic Artin symbol
{lean}`ideleClassArtinMap ℚ ℚ⟮r⟯ (primeIdeleClass ℚ v)` is trivial if and only if {lean}`d % 8 = 1`.
-/
theorem ideleClassArtinMap_adjoin_sqrt_prime_two_eq_one_iff {r : L} [IsAbelianGalois ℚ ℚ⟮r⟯]
    {d : ℤ} (hr : r ^ 2 = algebraMap ℤ L d) (hd4 : d % 4 = 1)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = 2) :
    ideleClassArtinMap ℚ ℚ⟮r⟯ (primeIdeleClass ℚ v) = 1 ↔ d % 8 = 1 :=
  ideleClassArtinMap_sqrt_prime_two_eq_one_iff (r := AdjoinSimple.gen ℚ r)
    (Subtype.ext (by simpa using hr)) (IntermediateField.adjoin_adjoinSimple_gen_eq_top r)
    hd4 v hv

end AdjoinSimple

end TauCeti.ClassFieldTheory
