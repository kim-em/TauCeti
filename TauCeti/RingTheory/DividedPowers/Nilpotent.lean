/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.RingTheory.DividedPowers.PDFiltration
import scripts.DocRoles

set_option doc.verso true

/-!
# PD-nilpotent divided power ideals and ordinary nilpotence

A divided power ideal $`(I, hI)` of a commutative semiring $`R` is _PD-nilpotent_
({forward}`DividedPowers.IsPDNilpotent` applied to $`hI`) if its divided power filtration vanishes
at some positive stage: $`\operatorname{pdFiltration}_{hI}(n) = \bot` for some $`n > 0`
(equivalently, for some $`n : \mathbb{N}`, since $`F^0 = \top = \bot` already implies
$`F^1 = \bot`).

Because $`I^n \le \operatorname{pdFiltration}_{hI}(n)`, the chain of implications
$`\operatorname{IsPDNilpotent}(hI) \to \operatorname{IsNilpotent}(I) \to I \le \operatorname{nilradical}(R)`
holds unconditionally. Over a $`\mathbb{Q}`-algebra (and more generally whenever
$`\operatorname{dpow}_{hI}(m, x) \in I^m` for all $`m` and $`x \in I`), PD-nilpotence coincides with
ordinary nilpotence {name}`IsNilpotent` of $`I`. In particular, the divided power structures
{name}`dividedPowersBot`,
{name (full := DividedPowers.OfInvertibleFactorial.dividedPowers)}`OfInvertibleFactorial.dividedPowers`,
{name (full := DividedPowers.OfSquareZero.dividedPowers)}`OfSquareZero.dividedPowers`,
{name}`DividedPowers.IsNilpotent.dividedPowers`, and {name}`DividedPowers.CharP.dividedPowers` are
all PD-nilpotent.

Unlike {name}`IsNilpotent` of $`I`, PD-nilpotence can strictly fail even when $`I^2 = \bot`: see
{module -checked}`TauCeti.RingTheory.DividedPowers.Padic.Filtration` for the example
$`(2) \subset \operatorname{ZMod}(4)` with the divided power structure induced from
{name (scope := "Mathlib.RingTheory.DividedPowers.Padic")}`PadicInt.dividedPowers` at $`p = 2`.

## Main definitions

* {forward}`DividedPowers.IsPDNilpotent`: a divided power ideal $`(I, hI)` is PD-nilpotent if
  $`\operatorname{pdFiltration}_{hI}(n) = \bot` for some $`n > 0`.

## Main results

* {forward}`DividedPowers.isPDNilpotent_iff`: unfolding characterization of
  {forward (full := DividedPowers.IsPDNilpotent)}`IsPDNilpotent`.
* {forward}`DividedPowers.isPDNilpotent_iff_exists_eq_bot`: equivalence with
  $`\exists n, \operatorname{pdFiltration}_{hI}(n) = \bot`.
* {forward}`DividedPowers.IsPDNilpotent.isNilpotent`: PD-nilpotence implies ordinary nilpotence
  {name}`IsNilpotent` of $`I`.
* {forward}`DividedPowers.IsPDNilpotent.le_nilradical`: PD-nilpotence implies
  $`I \le \operatorname{nilradical}(R)`.
* {forward}`DividedPowers.isPDNilpotent_of_eq_bot` and
  {forward}`DividedPowers.isPDNilpotent_iff_eq_bot`: any divided power structure on $`\bot` is
  PD-nilpotent, and over a reduced ring $`\operatorname{IsPDNilpotent} \leftrightarrow I = \bot`.
* {forward}`DividedPowers.IsPDNilpotent.map`,
  {forward}`DividedPowers.IsDPMorphism.isPDNilpotent_of_injective`, and
  {forward}`DividedPowers.IsDPMorphism.isPDNilpotent_iff_of_injective`: functoriality along divided
  power morphisms (pushforward when {name}`Ideal.map` of $`I` along $`f` is $`J`,
  reflection when $`f` is injective).
* {forward}`DividedPowers.isPDNilpotent_iff_isNilpotent_of_pdFiltration_eq_pow` and
  {forward}`DividedPowers.isPDNilpotent_iff_isNilpotent_of_dpow_mem_pow`: general equivalence with
  {name}`IsNilpotent` of $`I`.
* {forward}`DividedPowers.isPDNilpotent_iff_isNilpotent`: over a $`\mathbb{Q}`-algebra,
  $`\operatorname{IsPDNilpotent}(hI) \leftrightarrow \operatorname{IsNilpotent}(I)`.

## References

* Mathlib's {name}`DividedPowers` formalization by A. Chambert-Loir and M. I. de Frutos-Fernández.
* [Stacks Project, Section 60.5 (Tag 07HL)](https://stacks.math.columbia.edu/tag/07HL),
  Definition 60.5.2 (Tag 07HM).
* [Stacks Project, Section 60.7 (Tag 07I1)](https://stacks.math.columbia.edu/tag/07I1),
  observation before Situation 60.7.5 (Tag 07MF).
-/

public section

namespace DividedPowers

section PDNilpotent

variable {R : Type*} [CommSemiring R] {I : Ideal R} (hI : DividedPowers I)

/-- A divided power ideal {lean}`(I, hI)` is _PD-nilpotent_ if its divided power filtration vanishes
at some positive stage $`n > 0`. -/
def IsPDNilpotent : Prop :=
  ∃ n : ℕ, 0 < n ∧ hI.pdFiltration n = ⊥

/-- Unfolding characterization of {name}`DividedPowers.IsPDNilpotent`. -/
theorem isPDNilpotent_iff : hI.IsPDNilpotent ↔ ∃ n : ℕ, 0 < n ∧ hI.pdFiltration n = ⊥ :=
  (Iff.rfl)

/-- A divided power ideal is PD-nilpotent if and only if _some_ filtration step (including possibly
step $`0`, in the zero ring) vanishes. -/
theorem isPDNilpotent_iff_exists_eq_bot :
    hI.IsPDNilpotent ↔ ∃ n : ℕ, hI.pdFiltration n = ⊥ := by
  rw [isPDNilpotent_iff]
  constructor
  · rintro ⟨n, -, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    rcases eq_or_ne n 0 with rfl | hne
    · refine ⟨1, Nat.one_pos, eq_bot_iff.mpr ?_⟩
      exact (hI.pdFiltration_antitone (Nat.zero_le 1)).trans hn.le
    · exact ⟨n, Nat.pos_of_ne_zero hne, hn⟩

/-- A PD-nilpotent divided power ideal is nilpotent as an ideal. -/
theorem IsPDNilpotent.isNilpotent {hI : DividedPowers I} (h : hI.IsPDNilpotent) :
    _root_.IsNilpotent I := by
  obtain ⟨n, -, hn⟩ := hI.isPDNilpotent_iff.mp h
  exact ⟨n, by rw [Ideal.zero_eq_bot, hI.pow_eq_bot_of_pdFiltration_eq_bot hn]⟩

/-- Every element of a PD-nilpotent divided power ideal is nilpotent: {lean}`I ≤ nilradical R`. -/
theorem IsPDNilpotent.le_nilradical {hI : DividedPowers I} (h : hI.IsPDNilpotent) :
    I ≤ nilradical R := by
  obtain ⟨n, hnpos, hn⟩ := hI.isPDNilpotent_iff.mp h
  rw [nilradical, Ideal.zero_eq_bot, ← hI.pow_eq_bot_of_pdFiltration_eq_bot hn,
    Ideal.radical_pow I hnpos.ne']
  exact Ideal.le_radical

/-- Every divided power ideal in a subsingleton ring is PD-nilpotent. -/
@[simp]
theorem isPDNilpotent_of_subsingleton [Subsingleton R] : hI.IsPDNilpotent :=
  hI.isPDNilpotent_iff.mpr ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩

/-- Any divided power structure on the zero ideal is PD-nilpotent (with bound $`1`). -/
theorem isPDNilpotent_of_eq_bot (h : I = ⊥) : hI.IsPDNilpotent :=
  hI.isPDNilpotent_iff.mpr ⟨1, Nat.one_pos, by rw [pdFiltration_one, h]⟩

/-- The zero ideal equipped with {name}`dividedPowersBot` is PD-nilpotent (with bound $`1`). -/
@[simp]
theorem isPDNilpotent_dividedPowersBot (R : Type*) [CommSemiring R] :
    (dividedPowersBot R).IsPDNilpotent :=
  (dividedPowersBot R).isPDNilpotent_of_eq_bot rfl

/-- Over a reduced commutative semiring, a divided power ideal is PD-nilpotent if and only if it is
the zero ideal. -/
theorem isPDNilpotent_iff_eq_bot [IsReduced R] : hI.IsPDNilpotent ↔ I = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr ?_, hI.isPDNilpotent_of_eq_bot⟩
  simpa [Ideal.zero_eq_bot, nilradical_eq_zero R] using h.le_nilradical

section Map

variable {S : Type*} [CommSemiring S] {J : Ideal S} {hI : DividedPowers I} {hJ : DividedPowers J}

/-- PD-nilpotence pushes forward along a divided power morphism {lean}`f` satisfying
{lean}`I.map f = J`. No surjectivity hypothesis on {lean}`f` is required. -/
theorem IsPDNilpotent.map (h : hI.IsPDNilpotent) {f : R →+* S} (hf : IsDPMorphism hI hJ f)
    (hIJ : I.map f = J) : hJ.IsPDNilpotent := by
  obtain ⟨n, hnpos, hn⟩ := hI.isPDNilpotent_iff.mp h
  refine hJ.isPDNilpotent_iff.mpr ⟨n, hnpos, ?_⟩
  rw [← hf.map_pdFiltration_eq hIJ n, hn, Ideal.map_bot]

/-- Along an injective divided power morphism {lean}`f`, PD-nilpotence of {lean}`(J, hJ)` reflects
to {lean}`(I, hI)`. -/
theorem IsDPMorphism.isPDNilpotent_of_injective {f : R →+* S} (hf : IsDPMorphism hI hJ f)
    (hinj : Function.Injective f) (h : hJ.IsPDNilpotent) : hI.IsPDNilpotent := by
  obtain ⟨n, hnpos, hn⟩ := hJ.isPDNilpotent_iff.mp h
  refine hI.isPDNilpotent_iff.mpr ⟨n, hnpos, ?_⟩
  rw [← Ideal.map_eq_bot_iff_of_injective hinj]
  exact eq_bot_iff.mpr ((hf.map_pdFiltration_le n).trans hn.le)

/-- Along an injective divided power morphism {lean}`f` with {lean}`I.map f = J`, PD-nilpotence of
{lean}`(J, hJ)` is equivalent to PD-nilpotence of {lean}`(I, hI)`. -/
theorem IsDPMorphism.isPDNilpotent_iff_of_injective {f : R →+* S} (hf : IsDPMorphism hI hJ f)
    (hIJ : I.map f = J) (hinj : Function.Injective f) :
    hJ.IsPDNilpotent ↔ hI.IsPDNilpotent :=
  ⟨hf.isPDNilpotent_of_injective hinj, fun h ↦ h.map hf hIJ⟩

/-- PD-nilpotence is invariant under transfer along a ring equivalence. -/
@[simp]
theorem isPDNilpotent_ofRingEquiv {e : R ≃+* S} (h : I.map e = J) (hI : DividedPowers I) :
    (ofRingEquiv h hI).IsPDNilpotent ↔ hI.IsPDNilpotent := by
  simp only [isPDNilpotent_iff, pdFiltration_ofRingEquiv h hI,
    Ideal.map_eq_bot_iff_of_injective (f := (e : R →+* S)) e.injective]

end Map

section SpecialCases

/-- If the divided power filtration coincides with the ordinary ideal power filtration, then
PD-nilpotence is equivalent to ordinary ideal nilpotence. -/
theorem isPDNilpotent_iff_isNilpotent_of_pdFiltration_eq_pow
    (h : ∀ n : ℕ, hI.pdFiltration n = I ^ n) :
    hI.IsPDNilpotent ↔ _root_.IsNilpotent I := by
  constructor
  · exact IsPDNilpotent.isNilpotent
  · rintro ⟨n, hn⟩
    rw [isPDNilpotent_iff_exists_eq_bot]
    exact ⟨n, by rw [h n, ← Ideal.zero_eq_bot, hn]⟩

/-- If $`\operatorname{dpow}_{hI}(m, x) \in I^m` for every $`m \ge 2` and $`x \in I`, then
{lean}`hI` is PD-nilpotent if and only if {lean}`I` is nilpotent as an ideal. -/
theorem isPDNilpotent_iff_isNilpotent_of_dpow_mem_pow
    (h : ∀ m ≥ 2, ∀ x ∈ I, hI.dpow m x ∈ I ^ m) :
    hI.IsPDNilpotent ↔ _root_.IsNilpotent I :=
  hI.isPDNilpotent_iff_isNilpotent_of_pdFiltration_eq_pow
    (hI.pdFiltration_eq_pow_of_dpow_mem_pow h)

/-- Over a $`\mathbb{Q}`-algebra, PD-nilpotence is equivalent to ordinary ideal nilpotence. -/
@[simp]
theorem isPDNilpotent_iff_isNilpotent [Algebra ℚ R] :
    hI.IsPDNilpotent ↔ _root_.IsNilpotent I :=
  hI.isPDNilpotent_iff_isNilpotent_of_pdFiltration_eq_pow hI.pdFiltration_eq_pow

/-- For {name}`OfInvertibleFactorial.dividedPowers`, the divided power ideal is PD-nilpotent. -/
@[simp]
theorem OfInvertibleFactorial.isPDNilpotent [DecidablePred (fun x : R ↦ x ∈ I)] {k : ℕ}
    (hk_fac : IsUnit ((k - 1).factorial : R)) (hkI : I ^ k = 0) :
    (OfInvertibleFactorial.dividedPowers hk_fac hkI).IsPDNilpotent :=
  (isPDNilpotent_iff_isNilpotent_of_pdFiltration_eq_pow _
    (OfInvertibleFactorial.pdFiltration_eq_pow hk_fac hkI)).mpr ⟨k, hkI⟩

/-- For {name}`OfSquareZero.dividedPowers` on a square-zero ideal {lean}`I`, the divided power ideal
is PD-nilpotent. -/
@[simp]
theorem OfSquareZero.isPDNilpotent [DecidablePred (fun x : R ↦ x ∈ I)] (hI2 : I ^ 2 = 0) :
    (OfSquareZero.dividedPowers hI2).IsPDNilpotent :=
  (isPDNilpotent_iff_isNilpotent_of_pdFiltration_eq_pow _
    (OfSquareZero.pdFiltration_eq_pow hI2)).mpr ⟨2, hI2⟩

/-- For {name}`DividedPowers.IsNilpotent.dividedPowers`, the divided power ideal is PD-nilpotent. -/
@[simp]
theorem IsNilpotent.isPDNilpotent {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (hp : _root_.IsNilpotent (p : A)) {J : Ideal A} [DecidablePred (fun x ↦ x ∈ J)]
    (hJp : J ^ p = 0) :
    (DividedPowers.IsNilpotent.dividedPowers hp hJp).IsPDNilpotent :=
  (isPDNilpotent_iff_isNilpotent_of_pdFiltration_eq_pow _
    (IsNilpotent.pdFiltration_eq_pow hp hJp)).mpr ⟨p, hJp⟩

/-- For {name}`DividedPowers.CharP.dividedPowers`, the divided power ideal is PD-nilpotent. -/
@[simp]
theorem CharP.isPDNilpotent (A : Type*) [CommRing A] (p : ℕ) [_root_.CharP A p] [Fact p.Prime]
    {J : Ideal A} [DecidablePred (fun x ↦ x ∈ J)] (hJp : J ^ p = 0) :
    (DividedPowers.CharP.dividedPowers A p hJp).IsPDNilpotent :=
  (isPDNilpotent_iff_isNilpotent_of_pdFiltration_eq_pow _
    (CharP.pdFiltration_eq_pow A p hJp)).mpr ⟨p, hJp⟩

end SpecialCases

end PDNilpotent

end DividedPowers
