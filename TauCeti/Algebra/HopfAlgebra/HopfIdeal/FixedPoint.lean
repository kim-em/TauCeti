/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Equalizer
import TauCeti.RingTheory.Ideal.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# The fixed-point Hopf ideal of a family of bialgebra endomorphisms

For a commutative Hopf $`R`-algebra $`H` and a family $`(f(i))_{i \in \iota}` of bialgebra
endomorphisms $`f(i) \colon H \to_{ac[R]} H` ({name}`BialgHom`), this file defines the
*fixed-point Hopf ideal* {forward}`TauCeti.HopfIdeal.fixedPoint` of $`f` as the supremum over
$`i` of the equalizers {name}`TauCeti.HopfIdeal.equalizer` of $`f(i)` and the identity
{name}`BialgHom.id`. Contravariantly,
$`(\operatorname{Spec} H)^f` is a closed subgroup scheme of $`\operatorname{Spec} H`: a ring
homomorphism kills the underlying ideal ({name}`TauCeti.HopfIdeal.toIdeal`) of
{forward}`TauCeti.HopfIdeal.fixedPoint` of $`f` iff it is invariant under every $`f(i)`
({forward (full := TauCeti.HopfIdeal.fixedPoint_le_ker_iff)}`fixedPoint_le_ker_iff`), and
{forward_lean (ns := TauCeti.HopfIdeal)}`fixedPoint f = ⊥` iff every $`f(i) = \operatorname{id}`
({forward (full := TauCeti.HopfIdeal.fixedPoint_eq_bot_iff)}`fixedPoint_eq_bot_iff`). Bundled
categorical versions and Edixhoven's smoothness theorem live in
{module -checked}`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.FixedPoint`.

## Main declarations

* {forward}`TauCeti.HopfIdeal.fixedPoint`: the fixed-point Hopf ideal of a family
  $`f \colon \iota \to (H \to_{ac[R]} H)` of bialgebra endomorphisms.
* {forward}`TauCeti.HopfIdeal.fixedPoint_le_iff`,
  {forward}`TauCeti.HopfIdeal.fixedPoint_le_ker_iff`, and
  {forward}`TauCeti.HopfIdeal.fixedPoint_eq_bot_iff`: universal properties and triviality criterion.

## References

* B. Edixhoven, _Néron models and tame ramification_, Compositio Math. 81 (1992), Propositions 3.1
  and 3.4, pp. 293–295.
* J. S. Milne, _Algebraic Groups_, Cambridge University Press (2017), §1.h.
-/

public section

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H] {ι : Sort w}

/-- The *fixed-point Hopf ideal* of bialgebra endomorphisms {lean}`f : ι → (H →ₐc[R] H)`: the
supremum of {lean}`fun i ↦ equalizer (f i) (BialgHom.id R H)`, cutting out
$`(\operatorname{Spec} H)^f` as a closed subgroup scheme. -/
def fixedPoint (f : ι → (H →ₐc[R] H)) : HopfIdeal R H :=
  ⨆ i, equalizer (f i) (BialgHom.id R H)

/-- {lean}`fixedPoint f` is the supremum of {lean}`fun i ↦ equalizer (f i) (BialgHom.id R H)`. -/
theorem fixedPoint_def (f : ι → (H →ₐc[R] H)) :
    fixedPoint f = ⨆ i, equalizer (f i) (BialgHom.id R H) := (rfl)

/-- The underlying ideal of {lean}`fixedPoint f` is the supremum of the displacement ideals. -/
theorem fixedPoint_toIdeal (f : ι → (H →ₐc[R] H)) :
    (fixedPoint f).toIdeal = ⨆ i, equalizerIdeal (f i) (BialgHom.id R H) := by simp [fixedPoint_def]

/-- Every displacement {lean}`f i a - a` lies in {lean}`fixedPoint f`. -/
theorem sub_mem_fixedPoint (f : ι → (H →ₐc[R] H)) (i : ι) (a : H) : f i a - a ∈ fixedPoint f := by
  rw [← mem_toIdeal, fixedPoint_toIdeal]
  exact Submodule.mem_iSup_of_mem i (sub_mem_equalizerIdeal (f i) (BialgHom.id R H) a)

/-- {lean}`(fixedPoint f).toIdeal` is the smallest ideal containing every displacement
{lean}`fun i a ↦ f i a - a`.
-/
theorem fixedPoint_toIdeal_le_iff {f : ι → (H →ₐc[R] H)} {J : Ideal H} :
    (fixedPoint f).toIdeal ≤ J ↔ ∀ (i : ι) (a : H), f i a - a ∈ J := by
  rw [fixedPoint_toIdeal, iSup_le_iff]
  exact forall_congr' fun _ ↦ equalizerIdeal_le_iff

/-- {lean}`fixedPoint f` is the smallest Hopf ideal containing every displacement
{lean}`fun i a ↦ f i a - a`. -/
theorem fixedPoint_le_iff {f : ι → (H →ₐc[R] H)} {J : HopfIdeal R H} :
    fixedPoint f ≤ J ↔ ∀ (i : ι) (a : H), f i a - a ∈ J := by
  rw [← toIdeal_le_toIdeal, fixedPoint_toIdeal_le_iff]; simp only [mem_toIdeal]

/-- A ring homomorphism into a semiring kills {lean}`(fixedPoint f).toIdeal` iff it is
{lean}`f`-invariant. -/
theorem fixedPoint_le_ker_iff {A : Type*} [Semiring A] (f : ι → (H →ₐc[R] H)) (φ : H →+* A) :
    (fixedPoint f).toIdeal ≤ RingHom.ker φ ↔ ∀ (i : ι) (a : H), φ (f i a) = φ a := by
  simp only [fixedPoint_toIdeal_le_iff, RingHom.sub_mem_ker_iff_eq]

/-- {lean}`fixedPoint f` vanishes if and only if every $`f(i)` is the identity bialgebra morphism.
-/
@[simp]
theorem fixedPoint_eq_bot_iff {f : ι → (H →ₐc[R] H)} :
    fixedPoint f = ⊥ ↔ ∀ i, f i = BialgHom.id R H := by
  rw [eq_bot_iff, fixedPoint_le_iff]
  simp only [mem_bot, sub_eq_zero, BialgHom.id_apply, DFunLike.ext_iff]

end TauCeti.HopfIdeal
