/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import TauCeti.NumberTheory.Multiquadratic.Subfield.Classification
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois structure and quadratic subfields of $`\mathbb{Q}(\sqrt{5}, \sqrt{13})`

Let $`L` be a field of characteristic zero generated over $`\mathbb{Q}` by $`s` and $`t` with
$`s^2 = 5` and $`t^2 = 13`. Because $`5` and $`13` are distinct primes, their nonempty subset
products are nonsquares in $`\mathbb{Q}`, so the multiquadratic structure theory gives:

* $`L/\mathbb{Q}` is abelian Galois
  ({forward (full := TauCeti.Multiquadratic.isAbelianGalois_five_thirteen)}`isAbelianGalois_five_thirteen`),
* $`\operatorname{Gal}(L/\mathbb{Q})` has exponent dividing $`2`
  ({forward (full := TauCeti.Multiquadratic.aut_exponent_dvd_two_five_thirteen)}`aut_exponent_dvd_two_five_thirteen`),
* the quadratic intermediate fields of $`L/\mathbb{Q}` are precisely $`\mathbb{Q}(s)`,
  $`\mathbb{Q}(t)`, and $`\mathbb{Q}(s t)`
  ({forward (full := TauCeti.Multiquadratic.finrank_eq_two_iff_five_thirteen)}`finrank_eq_two_iff_five_thirteen`),
  and
* these three quadratic subfields are pairwise distinct
  ({forward (full := TauCeti.Multiquadratic.adjoin_five_thirteen_ne)}`adjoin_five_thirteen_ne`).

These are purely field-theoretic facts independent of class field theory; they are consumed by the
biquadratic Artin-tower worked example in
{module -checked}`TauCeti.NumberTheory.ClassFieldTheory.Global.Tower.Examples`.

## Main results

* {forward}`TauCeti.Multiquadratic.isAbelianGalois_five_thirteen`:
  $`\mathbb{Q}(\sqrt{5}, \sqrt{13})/\mathbb{Q}` is abelian Galois.
* {forward}`TauCeti.Multiquadratic.aut_exponent_dvd_two_five_thirteen`:
  $`\operatorname{exponent}(L \simeq_{\mathbb{Q}\text{-alg}} L) \mid 2`, the exponent of the group
  of $`\mathbb{Q}`-algebra automorphisms of $`L` divides $`2`.
* {forward}`TauCeti.Multiquadratic.finrank_eq_two_iff_five_thirteen`: classification of the three
  quadratic subfields $`\mathbb{Q}(s)`, $`\mathbb{Q}(t)`, and $`\mathbb{Q}(s t)`.
* {forward}`TauCeti.Multiquadratic.adjoin_five_thirteen_ne`: pairwise distinctness of
  $`\mathbb{Q}(s)`, $`\mathbb{Q}(t)`, and $`\mathbb{Q}(s t)`.
-/

public section

open IntermediateField

namespace TauCeti.Multiquadratic

variable {L : Type*} [Field L] [CharZero L] {s t : L}

/-- The pair {lean}`![s, t]` satisfies the rational radicand equations for {lean}`![5, 13]`. -/
private lemma sq_five_thirteen (hs : s ^ 2 = 5) (ht : t ^ 2 = 13) :
    ∀ i, (![s, t] : Fin 2 → L) i ^ 2 = algebraMap ℚ L ((![5, 13] : Fin 2 → ℕ) i : ℚ) := by
  intro i
  fin_cases i <;> simp [hs, ht]

/-- Square-class independence of the prime radicands {lean}`![5, 13]`. -/
private lemma indep_five_thirteen :
    ∀ S : Finset (Fin 2), S.Nonempty → ¬ IsSquare (∏ i ∈ S, ((![5, 13] : Fin 2 → ℕ) i : ℚ)) :=
  not_isSquare_prod_primes_of_injective ![5, 13] (by decide) (by decide)

/-- A field generated over $`\mathbb{Q}` by square roots of $`5` and $`13` is abelian Galois over
$`\mathbb{Q}`. -/
theorem isAbelianGalois_five_thirteen (hs : s ^ 2 = 5) (ht : t ^ 2 = 13) (hst : ℚ⟮s, t⟯ = ⊤) :
    IsAbelianGalois ℚ L :=
  have hadj : IntermediateField.adjoin ℚ (Set.range (![s, t] : Fin 2 → L)) = ⊤ :=
    Matrix.range_cons_cons_empty s t ![] ▸ hst
  have := isGalois_of_adjoin_eq_top (sq_five_thirteen hs ht) hadj
  have := isMulCommutative_of_adjoin_eq_top (sq_five_thirteen hs ht) hadj
  {}

/-- In $`L = \mathbb{Q}(\sqrt{5}, \sqrt{13})`, the Galois group $`\operatorname{Gal}(L/\mathbb{Q})`
has exponent dividing $`2`. -/
theorem aut_exponent_dvd_two_five_thirteen (hs : s ^ 2 = 5) (ht : t ^ 2 = 13) (hst : ℚ⟮s, t⟯ = ⊤) :
    Monoid.exponent (L ≃ₐ[ℚ] L) ∣ 2 :=
  Monoid.exponent_dvd_of_forall_pow_eq_one
    (aut_pow_two_eq_one_of_adjoin_eq_top
      (sq_five_thirteen hs ht) (Matrix.range_cons_cons_empty s t ![] ▸ hst))

/-- *Classification of the quadratic subfields of $`\mathbb{Q}(\sqrt{5}, \sqrt{13})`.* If {lean}`L`
is generated over $`\mathbb{Q}` by square roots {lean}`s` of $`5` and {lean}`t` of $`13`, then an
intermediate field {lean}`E` of $`L/\mathbb{Q}` has degree $`2` over $`\mathbb{Q}` if and only if
{lean}`E = ℚ⟮s⟯`, {lean}`E = ℚ⟮t⟯`, or {lean}`E = ℚ⟮s * t⟯`. -/
theorem finrank_eq_two_iff_five_thirteen (hs : s ^ 2 = 5) (ht : t ^ 2 = 13) (hst : ℚ⟮s, t⟯ = ⊤)
    (E : IntermediateField ℚ L) :
    Module.finrank ℚ E = 2 ↔ E = ℚ⟮s⟯ ∨ E = ℚ⟮t⟯ ∨ E = ℚ⟮s * t⟯ := by
  have hroot := sq_five_thirteen hs ht
  constructor
  · intro hE
    obtain ⟨S, hS, rfl⟩ := exists_finset_of_finrank_two_of_adjoin_eq_top
      hroot indep_five_thirteen (Matrix.range_cons_cons_empty s t ![] ▸ hst) E hE
    rcases (by decide : ∀ S : Finset (Fin 2), S.Nonempty →
        S = {0} ∨ S = {1} ∨ S = {0, 1}) S hS with rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by simp))
  · have hfin {r : L} (S : Finset (Fin 2)) (hS : S.Nonempty)
        (hr : ∏ i ∈ S, (![s, t] : Fin 2 → L) i = r) :
        Module.finrank ℚ ℚ⟮r⟯ = 2 :=
      hr ▸ IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
        (prod_root_sq hroot S) (indep_five_thirteen S hS)
    rintro (rfl | rfl | rfl)
    · exact hfin {0} (Finset.singleton_nonempty 0) (by simp)
    · exact hfin {1} (Finset.singleton_nonempty 1) (by simp)
    · exact hfin {0, 1} ⟨0, by simp⟩ (by simp)

/-- *Distinctness of the three quadratic subfields of $`\mathbb{Q}(\sqrt{5}, \sqrt{13})`.* The
subfields {lean}`ℚ⟮s⟯`, {lean}`ℚ⟮t⟯`, and {lean}`ℚ⟮s * t⟯` are pairwise distinct. -/
theorem adjoin_five_thirteen_ne (hs : s ^ 2 = 5) (ht : t ^ 2 = 13) :
    ℚ⟮s⟯ ≠ ℚ⟮t⟯ ∧ ℚ⟮s⟯ ≠ ℚ⟮s * t⟯ ∧ ℚ⟮t⟯ ≠ ℚ⟮s * t⟯ := by
  have hinj := adjoin_prod_root_injective (sq_five_thirteen hs ht) indep_five_thirteen
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (by decide : ({0} : Finset (Fin 2)) ≠ {1}) (hinj (by simpa using h))
  · exact (by decide : ({0} : Finset (Fin 2)) ≠ {0, 1}) (hinj (by simpa using h))
  · exact (by decide : ({1} : Finset (Fin 2)) ≠ {0, 1}) (hinj (by simpa using h))

end TauCeti.Multiquadratic
