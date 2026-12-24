/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing

import Mathlib.RingTheory.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotient rings isomorphic to {forward_lean}`ZMod n`

Mathlib's {forward_lean}`Int.quotientSpanNatEquivZMod n` identifies $`\mathbb{Z} / (n)` with
{forward_lean}`ZMod n`. This file gives the version for the powers $`(p)^n` of a principal ideal,
the residue rings of the $`(p)`-adic filtration of $`\mathbb{Z}`.

It also describes, in any commutative ring $`R`, the ideals $`I` with
$`R / I \simeq_{+*} \operatorname{ZMod}(n)`. Every ring homomorphism
$`\operatorname{Hom}_{\mathrm{Ring}}(R, \operatorname{ZMod}(n))` is surjective
({name}`ZMod.ringHom_surjective`), so its kernel is such an ideal; conversely, such an ideal is the
kernel of the composite $`R \to R / I \simeq_{+*} \operatorname{ZMod}(n)`. Since
{forward_lean}`ZMod n` has no nontrivial ring automorphisms, a ring homomorphism to
{forward_lean}`ZMod n` is determined by its kernel ({name}`ZMod.ringHom_eq_of_ker_eq`),
and taking kernels is a bijection between
$`\operatorname{Hom}_{\mathrm{Ring}}(R, \operatorname{ZMod}(n))` and these ideals. This is how the
ideals of cyclic quotient $`\mathbb{Z}/N` of a quadratic order are counted by the roots modulo $`N`
of its minimal polynomial.

## Main definitions

* {forward_lean}`Int.quotientSpanNatPowEquivZMod p n`:
  $`\mathbb{Z} / (p)^n \simeq_{+*} \operatorname{ZMod}(p^n)`.
* {forward}`RingHom.zmodKerEquiv`: the bijection $`f \mapsto \ker f` from
  $`\operatorname{Hom}_{\mathrm{Ring}}(R, \operatorname{ZMod}(n))` onto the ideals $`I` of $`R` with
  $`R / I \simeq_{+*} \operatorname{ZMod}(n)`.

## Main results

* {forward}`Int.quotientSpanNatPowEquivZMod_mk`: it sends the class of $`k` to
  {forward_lean}`(k : ZMod (p ^ n))`.
* {forward}`Ideal.nonempty_quotient_ringEquiv_zmod_iff`: $`R / I \simeq_{+*} \operatorname{ZMod}(n)`
  exactly when $`I` is the kernel of a ring homomorphism
  $`\operatorname{Hom}_{\mathrm{Ring}}(R, \operatorname{ZMod}(n))`.
* {forward}`Ideal.exists_nonempty_quotient_ringEquiv_zmod_iff`: some quotient of $`R` is
  {forward_lean}`ZMod n` exactly when there is a ring homomorphism
  $`\operatorname{Hom}_{\mathrm{Ring}}(R, \operatorname{ZMod}(n))`.
-/

public section

namespace Int

/-- The residue rings of the $`(p)`-adic filtration of $`\mathbb{Z}`:
$`\mathbb{Z} / (p)^n \simeq_{+*} \operatorname{ZMod}(p^n)`. -/
noncomputable def quotientSpanNatPowEquivZMod (p n : ℕ) :
    ℤ ⧸ Ideal.span {(p : ℤ)} ^ n ≃+* ZMod (p ^ n) :=
  (Ideal.quotEquivOfEq (by rw [Ideal.span_singleton_pow, Nat.cast_pow])).trans
    (Int.quotientSpanNatEquivZMod (p ^ n))

/-- {lean}`Int.quotientSpanNatPowEquivZMod p n` sends the class of {lean}`k` to
{lean}`(k : ZMod (p ^ n))`. Not a simp lemma: {tactic}`simp` already rewrites the class to a cast
({name}`eq_intCast`) and pushes the ring equivalence through it ({name}`map_intCast`). -/
theorem quotientSpanNatPowEquivZMod_mk (p n : ℕ) (k : ℤ) :
    quotientSpanNatPowEquivZMod p n (Ideal.Quotient.mk _ k) = (k : ZMod (p ^ n)) := by
  simp

/-- The inverse of {lean}`Int.quotientSpanNatPowEquivZMod p n` sends {lean}`(k : ZMod (p ^ n))` to
the class of {lean}`k`. Not a simp lemma, for the same reason as
{name}`Int.quotientSpanNatPowEquivZMod_mk`. -/
theorem quotientSpanNatPowEquivZMod_symm_intCast (p n : ℕ) (k : ℤ) :
    (quotientSpanNatPowEquivZMod p n).symm (k : ZMod (p ^ n)) = Ideal.Quotient.mk _ k := by
  rw [RingEquiv.symm_apply_eq, quotientSpanNatPowEquivZMod_mk]

end Int

namespace RingHom

variable {R : Type*} [CommRing R] {n : ℕ}

/-- *Ring homomorphisms to {lean}`ZMod n` are their kernels*: $`f \mapsto \ker f` is a bijection
from {lean}`R →+* ZMod n` onto the ideals $`I` of {lean}`R` with
$`R / I \simeq_{+*} \operatorname{ZMod}(n)`. -/
noncomputable def zmodKerEquiv :
    (R →+* ZMod n) ≃ {I : Ideal R // Nonempty (R ⧸ I ≃+* ZMod n)} :=
  Equiv.ofBijective (fun f ↦ ⟨ker f, ⟨quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)⟩⟩)
    ⟨fun f g h ↦ ZMod.ringHom_eq_of_ker_eq f g (congrArg Subtype.val h), fun ⟨I, ⟨e⟩⟩ ↦
      ⟨e.toRingHom.comp (Ideal.Quotient.mk I), Subtype.ext <|
        (ker_comp_of_injective (Ideal.Quotient.mk I) e.injective).trans Ideal.mk_ker⟩⟩

/-- {lean}`RingHom.zmodKerEquiv f` is the kernel of {lean}`f`. -/
@[simp]
theorem coe_zmodKerEquiv_apply (f : R →+* ZMod n) : (zmodKerEquiv f : Ideal R) = ker f :=
  (rfl)

end RingHom

namespace Ideal

variable {R : Type*} [CommRing R] {n : ℕ}

/-- *The ideals with quotient {lean}`ZMod n` are the kernels of the ring homomorphisms to
{lean}`ZMod n`.* -/
theorem nonempty_quotient_ringEquiv_zmod_iff {I : Ideal R} :
    Nonempty (R ⧸ I ≃+* ZMod n) ↔ ∃ f : R →+* ZMod n, RingHom.ker f = I :=
  ⟨fun h ↦ ⟨RingHom.zmodKerEquiv.symm ⟨I, h⟩,
      congrArg Subtype.val (RingHom.zmodKerEquiv.apply_symm_apply ⟨I, h⟩)⟩,
    fun ⟨f, hf⟩ ↦ hf ▸ (RingHom.zmodKerEquiv f).property⟩

/-- *Some quotient of {lean}`R` is {lean}`ZMod n` exactly when there is a ring homomorphism
{lean}`R →+* ZMod n`.* -/
theorem exists_nonempty_quotient_ringEquiv_zmod_iff :
    (∃ I : Ideal R, Nonempty (R ⧸ I ≃+* ZMod n)) ↔ Nonempty (R →+* ZMod n) := by
  simp only [nonempty_quotient_ringEquiv_zmod_iff]
  exact ⟨fun ⟨_, f, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨_, f, rfl⟩⟩

end Ideal
