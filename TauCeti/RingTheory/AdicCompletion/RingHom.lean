/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic

import TauCeti.RingTheory.Ideal.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Ring homomorphisms into adically separated rings

Let $`\iota` from $`R` to $`B` be a ring homomorphism whose image is dense for the $`I`-adic
topology of $`B`: every element of $`B` is congruent, modulo every power of $`I`, to an element of
the image of $`\iota`. Two ring homomorphisms $`g, h` from $`B` to $`T`, into a $`J`-adically
Hausdorff ring which carry $`I` into $`J` are equal as soon as they agree on the image of $`\iota`
({forward}`IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow`): their values at any element
differ by an element of every power of $`J`.

The typical application is to local homomorphisms out of a local ring $`B` into a Noetherian local
ring $`T`, with $`I` and $`J` the maximal ideals: a local homomorphism carries the maximal ideal
into the maximal ideal
({name (scope := "Mathlib.RingTheory.LocalRing.RingHom.Basic")}`IsLocalRing.maximalIdeal_comap`),
and by Krull's intersection theorem a Noetherian local ring is Hausdorff for its maximal ideal. For
instance, the germs of holomorphic functions at a point of $`\mathbb{C}^n` agree with polynomials to
every finite order, so a local homomorphism out of this ring of germs into a Noetherian local ring
is determined by its values on polynomials.
-/

public section

/-- *Ring homomorphisms are determined on an adically dense subring.* Let {lean}`ι : R →+* B` have
{lean}`I`-adically dense image, in the sense that every element of {lean}`B` is congruent to an
element of the image of {lean}`ι` modulo every power of {lean}`I`. Two ring homomorphisms from
{lean}`B` into a {lean}`J`-adically Hausdorff ring which carry {lean}`I` into {lean}`J` and agree on
the image of {lean}`ι` are equal. -/
theorem IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow {R B T : Type*} [Semiring R]
    [Ring B] [CommRing T] {I : Ideal B} {J : Ideal T} [IsHausdorff J T] {ι : R →+* B}
    (hι : ∀ (n : ℕ) (b : B), ∃ r : R, b - ι r ∈ I ^ n) {g h : B →+* T} (hg : I ≤ J.comap g)
    (hh : I ≤ J.comap h) (H : g.comp ι = h.comp ι) : g = h :=
  RingHom.coe_inj <| IsHausdorff.funext' J fun n b ↦ by
    obtain ⟨r, hr⟩ := hι n b
    have hdiff : g b - h b = g (b - ι r) - h (b - ι r) := by
      rw [map_sub, map_sub, ← RingHom.comp_apply g, ← RingHom.comp_apply h, H,
        sub_sub_sub_cancel_right]
    rw [Ideal.Quotient.eq, hdiff]
    exact sub_mem (Ideal.map_mem_pow_of_le_comap g hg hr) (Ideal.map_mem_pow_of_le_comap h hh hr)
