/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Examples of algebraic fpqc covers and non-covers

The localization `ℤ → ℚ` is flat, but it does not cover `Spec ℤ` in the algebraic fpqc topology:
a single map that covers is surjective on prime spectra
(`TauCeti.CommAlgCat.comap_surjective_of_generate_singleton_mem_fpqcTopology`), and no prime of
`ℚ` lies over the prime `(2)` of `ℤ`, since `2` is a unit in `ℚ`. In particular `ℤ → ℚ` is not
faithfully flat. So flatness alone does not make a map an fpqc cover: surjectivity on prime
spectra is needed as well.

For a prime `p`, the pair `{ℤ → ℤ[1/p], ℤ → ℤ_(p)}` is an fpqc cover: both maps are flat, and
every prime of `ℤ` lies under a prime of one of the two localizations. It is not a Zariski cover:
a principal localization `ℤ → ℤ[1/f]` that factors through `ℤ[1/p]` or `ℤ_(p)` has `p ∣ f`.

## Main declarations

* `TauCeti.CommAlgCat.intToRat`: the algebra map `ℤ ⟶ ℚ` in `CommAlgCat ℤ`, with
  `TauCeti.CommAlgCat.intToRat_hom_toRingHom`.
* `TauCeti.CommAlgCat.generate_singleton_intToRat_op_notMem_fpqcTopology`: `ℤ → ℚ` is not an
  fpqc cover.
* `TauCeti.CommAlgCat.not_faithfullyFlat_intToRat`: `ℤ → ℚ` is not faithfully flat.
* `TauCeti.CommAlgCat.generate_awayAtPrime_mem_fpqcTopology`: `{ℤ → ℤ[1/p], ℤ → ℤ_(p)}` is an
  fpqc cover.
* `TauCeti.CommAlgCat.generate_awayAtPrime_notMem_zariskiTopology`: it is not a Zariski cover.
-/

public section

open CategoryTheory Opposite

open _root_.CommAlgCat

namespace TauCeti.CommAlgCat

/-- The algebra map `ℤ ⟶ ℚ` in `CommAlgCat ℤ`. -/
noncomputable abbrev intToRat : _root_.CommAlgCat.of ℤ ℤ ⟶ _root_.CommAlgCat.of ℤ ℚ :=
  _root_.CommAlgCat.ofHom (Algebra.ofId ℤ ℚ)

/-- As a ring map, `intToRat` is the algebra map `ℤ → ℚ`. -/
theorem intToRat_hom_toRingHom : intToRat.hom.toRingHom = algebraMap ℤ ℚ := by
  rw [_root_.CommAlgCat.hom_ofHom, AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId]

/-- The map `ℤ → ℚ` is flat, being a localization. -/
example : intToRat.hom.toRingHom.Flat := by
  rw [intToRat_hom_toRingHom]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ))

/-- **`ℤ → ℚ` is not an fpqc cover.** No prime of `ℚ` lies over the prime `(2)` of `ℤ`. -/
theorem generate_singleton_intToRat_op_notMem_fpqcTopology :
    Sieve.generate (Presieve.singleton intToRat.op) ∉ fpqcTopology ℤ (op (.of ℤ ℤ)) := by
  intro h
  let p : PrimeSpectrum ℤ :=
    ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two⟩
  obtain ⟨q, hq⟩ := comap_surjective_of_generate_singleton_mem_fpqcTopology intToRat h p
  have h2 : (2 : ℤ) ∈ (q.comap intToRat.hom.toRingHom).asIdeal := hq ▸ Ideal.subset_span rfl
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, intToRat_hom_toRingHom] at h2
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (by simp))

/-- The map `ℤ → ℚ` is not faithfully flat. -/
theorem not_faithfullyFlat_intToRat : ¬ intToRat.hom.toRingHom.FaithfullyFlat := fun h ↦
  generate_singleton_intToRat_op_notMem_fpqcTopology 
    (generate_singleton_op_mem_fpqcTopology _ h)

/-- A prime number that becomes a unit in `ℤ[1/f]` divides `f`. -/
theorem dvd_of_isUnit_algebraMap_away {q : ℕ} (hq : q.Prime) {f : ℤ}
    (hu : IsUnit (algebraMap ℤ (Localization.Away f) q)) : (q : ℤ) ∣ f := by
  by_contra h
  let P : PrimeSpectrum ℤ := ⟨Ideal.span {(q : ℤ)},
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)⟩
  have hP : P ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ f]
    exact fun hf ↦ h (Ideal.mem_span_singleton.mp hf)
  obtain ⟨Q, hQ⟩ := hP
  have hqQ : algebraMap ℤ (Localization.Away f) q ∈ Q.asIdeal := by
    have : (q : ℤ) ∈ P.asIdeal := Ideal.subset_span rfl
    rw [← hQ] at this
    exact this
  exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hqQ hu)

section AwayAtPrime

variable (p : ℕ) [hp : Fact p.Prime]

/-- The prime ideal `(p)` of `ℤ`. -/
abbrev intPrimeIdeal : Ideal ℤ := Ideal.span {(p : ℤ)}

instance : (intPrimeIdeal p).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible

/-- The two localizations `ℤ[1/p]` and `ℤ_(p)` of `ℤ`, indexed by `Bool`. -/
noncomputable abbrev awayAtPrimeFamily : Bool → _root_.CommAlgCat.{0} ℤ
  | true => .of ℤ (Localization.Away (p : ℤ))
  | false => .of ℤ (Localization.AtPrime (intPrimeIdeal p))

/-- The localization maps `ℤ → ℤ[1/p]` and `ℤ → ℤ_(p)`. -/
noncomputable def awayAtPrimeMap : ∀ b, _root_.CommAlgCat.of ℤ ℤ ⟶ awayAtPrimeFamily p b
  | true => _root_.CommAlgCat.ofHom (Algebra.ofId ℤ _)
  | false => _root_.CommAlgCat.ofHom (Algebra.ofId ℤ _)

theorem awayAtPrimeMap_true : (awayAtPrimeMap p true).hom.toRingHom =
    algebraMap ℤ (Localization.Away (p : ℤ)) :=
  -- `awayAtPrimeMap p true` is by definition `ofHom (Algebra.ofId ℤ _)`.
  Algebra.toRingHom_ofId _

theorem awayAtPrimeMap_false : (awayAtPrimeMap p false).hom.toRingHom =
    algebraMap ℤ (Localization.AtPrime (intPrimeIdeal p)) :=
  -- `awayAtPrimeMap p false` is by definition `ofHom (Algebra.ofId ℤ _)`.
  Algebra.toRingHom_ofId _

/-- **`{ℤ → ℤ[1/p], ℤ → ℤ_(p)}` is an fpqc cover.** Both maps are flat localizations; a prime
not containing `p` comes from `ℤ[1/p]`, and the only prime containing `p` is `(p)`, which comes
from `ℤ_(p)`. -/
theorem generate_awayAtPrime_mem_fpqcTopology :
    Sieve.generate (Presieve.ofArrows (fun b ↦ op (awayAtPrimeFamily p b))
      (fun b ↦ (awayAtPrimeMap p b).op)) ∈ fpqcTopology ℤ (op (.of ℤ ℤ)) := by
  refine generate_ofArrows_mem_fpqcTopology _ ((TauCeti.faithfullyFlat_pi_iff _).mpr ⟨?_, ?_⟩)
  · rintro (_ | _)
    · rw [awayAtPrimeMap_false]
      exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (intPrimeIdeal p).primeCompl)
    · rw [awayAtPrimeMap_true]
      exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers (p : ℤ)))
  · intro q
    by_cases hq : (p : ℤ) ∈ q.asIdeal
    · -- `q` contains the maximal ideal `(p)`, so equals it and lies under `ℤ_(p)`.
      have hle : intPrimeIdeal p ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hq
      have heq := (Ideal.IsMaximal.eq_of_le inferInstance q.isPrime.ne_top hle).symm
      have hmem : q ∈ Set.range (PrimeSpectrum.comap
          (algebraMap ℤ (Localization.AtPrime (intPrimeIdeal p)))) := by
        rw [PrimeSpectrum.localization_comap_range _ (intPrimeIdeal p).primeCompl]
        -- The complement of `(p) = q` is disjoint from `q`.
        rw [Set.mem_ofPred_eq, heq]
        exact Set.disjoint_compl_left_iff_subset.mpr le_rfl
      obtain ⟨q', hq'⟩ := hmem
      exact ⟨false, q', by rw [awayAtPrimeMap_false]; exact hq'⟩
    · have hmem : q ∈ Set.range (PrimeSpectrum.comap
          (algebraMap ℤ (Localization.Away (p : ℤ)))) := by
        rw [PrimeSpectrum.localization_away_comap_range _ (p : ℤ)]
        exact hq
      obtain ⟨q', hq'⟩ := hmem
      exact ⟨true, q', by rw [awayAtPrimeMap_true]; exact hq'⟩

/-- If `ℤ → ℤ[1/f]` factors through `ℤ → ℤ[1/p]` or `ℤ → ℤ_(p)`, then `p` divides `f`. -/
theorem dvd_of_factors_awayAtPrime {f : ℤ} (b : Bool)
    (h : _root_.CommAlgCat.of ℤ (awayAtPrimeFamily p b) ⟶
      _root_.CommAlgCat.of ℤ (Localization.Away f))
    (hfac : awayAtPrimeMap p b ≫ h =
      principalLocalizationMap (_root_.CommAlgCat.of ℤ ℤ) f) :
    (p : ℤ) ∣ f := by
  have hu (m : ℤ) (hm : IsUnit (awayAtPrimeMap p b m)) :
      IsUnit (algebraMap ℤ (Localization.Away f) m) := by
    have := congrArg (fun g ↦ g.hom m) hfac
    simp only [_root_.CommAlgCat.hom_comp, AlgHom.comp_apply] at this
    rw [principalLocalizationMap_hom_apply (_root_.CommAlgCat.of ℤ ℤ) f m] at this
    rw [← this]
    exact hm.map h.hom
  cases b with
  | true =>
    refine dvd_of_isUnit_algebraMap_away hp.out (hu p ?_)
    -- Evaluate through the ring map of `awayAtPrimeMap p true`, the algebra map to `ℤ[1/p]`.
    change IsUnit ((awayAtPrimeMap p true).hom.toRingHom (p : ℤ))
    rw [awayAtPrimeMap_true]
    exact IsLocalization.Away.algebraMap_isUnit _
  | false =>
    by_contra hpf
    have hf : f ≠ 0 := fun h0 ↦ hpf (h0 ▸ dvd_zero _)
    obtain ⟨q, hqle, hq⟩ := Nat.exists_infinite_primes (p * f.natAbs + 1)
    have hqf : ¬ (q : ℤ) ∣ f := fun hd ↦ by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hf) (Int.natCast_dvd.mp hd)
      nlinarith [hp.out.one_lt]
    have hqp : (q : ℤ) ∉ intPrimeIdeal p := fun hd ↦ by
      -- `p ∣ q` forces `p = q`, but `q > p |f| ≥ p`.
      have hpq := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp
        (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hd))
      have : 1 ≤ f.natAbs := Int.natAbs_pos.mpr hf
      nlinarith
    refine hqf (dvd_of_isUnit_algebraMap_away hq (hu q ?_))
    -- Evaluate through the ring map of `awayAtPrimeMap p false`, the algebra map to `ℤ_(p)`.
    change IsUnit ((awayAtPrimeMap p false).hom.toRingHom (q : ℤ))
    rw [awayAtPrimeMap_false]
    exact IsLocalization.map_units (Localization.AtPrime (intPrimeIdeal p))
      (⟨q, hqp⟩ : (intPrimeIdeal p).primeCompl)

/-- **`{ℤ → ℤ[1/p], ℤ → ℤ_(p)}` is not a Zariski cover.** A principal localization `ℤ → ℤ[1/f]`
factoring through `ℤ[1/p]` or `ℤ_(p)` has `p ∣ f`, so no such family of localizations has
denominators generating the unit ideal. -/
theorem generate_awayAtPrime_notMem_zariskiTopology :
    Sieve.generate (Presieve.ofArrows (fun b ↦ op (awayAtPrimeFamily p b))
      (fun b ↦ (awayAtPrimeMap p b).op)) ∉ zariskiTopology ℤ (op (.of ℤ ℤ)) := by
  intro hS
  obtain ⟨n, f, hspan, hmem⟩ := exists_away_of_mem_zariskiTopology hS
  have hle : Ideal.span (Set.range f) ≤ intPrimeIdeal p := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨b, h, hfac⟩ := Sieve.ofArrows.exists (hmem i)
    exact Ideal.mem_span_singleton.mpr (dvd_of_factors_awayAtPrime p b h.unop
      (Quiver.Hom.op_inj hfac).symm)
  exact (inferInstance : (intPrimeIdeal p).IsMaximal).ne_top (top_le_iff.mp (hspan ▸ hle))

end AwayAtPrime

end TauCeti.CommAlgCat
