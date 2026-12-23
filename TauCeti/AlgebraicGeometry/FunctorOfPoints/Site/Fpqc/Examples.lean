/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathbb{Z} \to \mathbb{Q}` is flat but not an fpqc cover

The localization $`\mathbb{Z} \to \mathbb{Q}` is flat, but it does not cover
$`\operatorname{Spec} \mathbb{Z}` in the algebraic fpqc topology: a single map that covers is
surjective on prime spectra
({name}`TauCeti.CommAlgCat.comap_surjective_of_generate_singleton_mem_fpqcTopology`), and no prime
of $`\mathbb{Q}` lies over the prime $`(2)` of $`\mathbb{Z}`, since $`2` is a unit in $`\mathbb{Q}`.
In particular $`\mathbb{Z} \to \mathbb{Q}` is not faithfully flat. So flatness alone does not make a
map an fpqc cover: surjectivity on prime spectra is needed as well.

## Main declarations

* {forward}`TauCeti.CommAlgCat.intToRat`: the algebra map $`\mathbb{Z} \longrightarrow \mathbb{Q}`
  in {lean}`CommAlgCat ℤ`, with {forward}`TauCeti.CommAlgCat.intToRat_hom_toRingHom`.
* {forward}`TauCeti.CommAlgCat.generate_singleton_intToRat_op_notMem_fpqcTopology`:
  $`\mathbb{Z} \to \mathbb{Q}` is not an fpqc cover.
* {forward}`TauCeti.CommAlgCat.not_faithfullyFlat_intToRat`: $`\mathbb{Z} \to \mathbb{Q}` is not
  faithfully flat.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.CommAlgCat

/-- The algebra map $`\mathbb{Z} \longrightarrow \mathbb{Q}` in {lean}`CommAlgCat ℤ`. -/
noncomputable abbrev intToRat : _root_.CommAlgCat.of ℤ ℤ ⟶ _root_.CommAlgCat.of ℤ ℚ :=
  _root_.CommAlgCat.ofHom (Algebra.ofId ℤ ℚ)

/-- As a ring map, {name}`intToRat` is the algebra map $`\mathbb{Z} \to \mathbb{Q}`. -/
theorem intToRat_hom_toRingHom : intToRat.hom.toRingHom = algebraMap ℤ ℚ := by
  rw [_root_.CommAlgCat.hom_ofHom, AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId]

/-- The map `ℤ → ℚ` is flat, being a localization. -/
example : intToRat.hom.toRingHom.Flat := by
  rw [intToRat_hom_toRingHom]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ))

/-- *$`\mathbb{Z} \to \mathbb{Q}` is not an fpqc cover.* No prime of $`\mathbb{Q}` lies over the
prime $`(2)` of $`\mathbb{Z}`. -/
theorem generate_singleton_intToRat_op_notMem_fpqcTopology :
    Sieve.generate (Presieve.singleton intToRat.op) ∉ fpqcTopology ℤ (op (.of ℤ ℤ)) := by
  intro h
  let p : PrimeSpectrum ℤ :=
    ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two⟩
  obtain ⟨q, hq⟩ := comap_surjective_of_generate_singleton_mem_fpqcTopology intToRat h p
  have h2 : (2 : ℤ) ∈ (q.comap intToRat.hom.toRingHom).asIdeal := hq ▸ Ideal.subset_span rfl
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, intToRat_hom_toRingHom] at h2
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (by simp))

/-- The map $`\mathbb{Z} \to \mathbb{Q}` is not faithfully flat. -/
theorem not_faithfullyFlat_intToRat : ¬ intToRat.hom.toRingHom.FaithfullyFlat := fun h ↦
  generate_singleton_intToRat_op_notMem_fpqcTopology 
    (generate_singleton_op_mem_fpqcTopology _ h)

end TauCeti.CommAlgCat
