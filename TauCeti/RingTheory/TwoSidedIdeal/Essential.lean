/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Order.Essential

set_option doc.verso true

/-!
# Essential two-sided ideals

A two-sided ideal is essential when it is an essential element ({name}`TauCeti.IsEssential`) of
the lattice of two-sided ideals, so the lattice API of {module}`TauCeti.Order.Essential` applies
to it directly. This file adds the results specific to two-sided ideals: invariance under pulling
back along ring equivalences, and bridges to essentiality of the one-sided ideals
{name}`TwoSidedIdeal.asIdeal` and {name}`TwoSidedIdeal.asIdealOpposite` of $`I`.

## Main declarations

* {forward}`TwoSidedIdeal.isEssential_comap_iff`.
* {forward}`TwoSidedIdeal.isEssential_of_isEssential_asIdeal`,
  {forward}`TwoSidedIdeal.isEssential_of_isEssential_asIdealOpposite`,
  {forward}`TwoSidedIdeal.isEssential_iff_isEssential_asIdeal`.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_, §II.5.4.7.
* G. J. Murphy, _C\*-Algebras and Operator Theory_, §3.1.
* T. Y. Lam, _Lectures on Modules and Rings_, §3D.
-/

public section

open TauCeti

namespace TwoSidedIdeal

/-- Pulling back along a ring equivalence preserves and reflects essentiality. -/
@[simp]
theorem isEssential_comap_iff {A B E : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
    [EquivLike E A B] [NonUnitalRingHomClass E A B] (e : E) {I : TwoSidedIdeal B} :
    IsEssential (I.comap e) ↔ IsEssential I := by
  let e' : A ≃+* B := { EquivLike.toEquiv e with map_mul' := map_mul e, map_add' := map_add e }
  have hcomap : e'.mapTwoSidedIdeal.symm I = I.comap e :=
    ext fun _ => (mem_comap e').trans (mem_comap e).symm
  rw [← hcomap, OrderIso.isEssential_iff]

section Ring

variable {R : Type*} [Ring R]

/-- If {lean}`I.asIdeal` is essential as a left ideal, then {lean}`I` is essential as a two-sided
ideal. -/
theorem isEssential_of_isEssential_asIdeal {I : TwoSidedIdeal R}
    (hI : IsEssential I.asIdeal) : IsEssential I :=
  isEssential_iff.mpr fun J hIJ =>
    orderIsoIsTwoSided.injective <| Subtype.ext <|
      hI.eq_bot_of_inf_eq_bot (b := J.asIdeal) (by rw [← gc.u_inf, hIJ, bot_asIdeal])

/-- If {lean}`I.asIdealOpposite` is essential as a right ideal, then {lean}`I` is essential as a
two-sided ideal. -/
theorem isEssential_of_isEssential_asIdealOpposite {I : TwoSidedIdeal R}
    (hI : IsEssential I.asIdealOpposite) : IsEssential I := by
  refine isEssential_iff.mpr fun J hIJ => ?_
  have hinf : I.asIdealOpposite ⊓ J.asIdealOpposite = ⊥ := by
    ext x
    rw [Submodule.mem_inf, mem_asIdealOpposite, mem_asIdealOpposite, Submodule.mem_bot]
    refine ⟨fun hx => MulOpposite.unop_injective ?_, fun hx => by simp [hx]⟩
    exact (mem_bot _).mp (hIJ ▸ (⟨hx.left, hx.right⟩ : x.unop ∈ I ⊓ J))
  have hJ : J.asIdealOpposite = ⊥ := hI.eq_bot_of_inf_eq_bot hinf
  ext x
  have hx : MulOpposite.op x ∈ J.asIdealOpposite ↔ MulOpposite.op x ∈ (⊥ : Ideal Rᵐᵒᵖ) :=
    SetLike.ext_iff.mp hJ (MulOpposite.op x)
  simpa [mem_asIdealOpposite, Submodule.mem_bot, mem_bot] using hx

end Ring

/-- In a commutative ring, a two-sided ideal is essential if and only if its underlying ideal is
essential as an {lean}`R`-submodule. -/
theorem isEssential_iff_isEssential_asIdeal {R : Type*} [CommRing R] {I : TwoSidedIdeal R} :
    IsEssential I ↔ IsEssential I.asIdeal :=
  (orderIsoIdeal.isEssential_iff I).symm

end TwoSidedIdeal
