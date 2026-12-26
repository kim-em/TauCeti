/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Selmer groups of a finite etale algebra

The finiteness of the Selmer group proved in
{module}`TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic` is stated for a Dedekind
domain with a fraction _field_. The arithmetic application needs it for a finite etale algebra $`A`
over a number field, which is not a field but a product of them. This file makes that step: it forms
the product of the Selmer groups of the factors and transports it along a decomposition of $`A` into
fields. The number-field case, where both finiteness hypotheses are theorems of Mathlib, is
{module -checked}`TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField`.

## Main definitions

* {forward}`IsDedekindDomain.selmerGroupPi`: the product of the Selmer groups of the factors.
* {forward}`IsDedekindDomain.selmerGroupOfEquiv`: the Selmer group of $`A`, defined by pulling
  {forward (full := IsDedekindDomain.selmerGroupPi)}`selmerGroupPi` back along a decomposition of
  $`A` into a product of fields.

## Main results

* {forward}`IsDedekindDomain.finite_selmerGroupPi` and
  {forward}`IsDedekindDomain.finite_selmerGroupOfEquiv`: both are finite, for finitely many factors
  each with finite class group and finitely generated units.
* {forward}`IsDedekindDomain.card_selmerGroupOfEquiv`: the order of the Selmer group of $`A` is the
  product of the orders of the Selmer groups of its factors.

## Implementation notes

The decomposition $`e` is an input rather than something extracted from an {name}`Algebra.Etale`
hypothesis: Mathlib does not provide the splitting of an etale algebra into fields, and at the
application site the decomposition is already in hand.

Where the source this follows takes the finiteness of each factor's Selmer group as an explicit
argument, here it is found by instance resolution: {name}`IsDedekindDomain.selmerGroup.finite` is an
{attr}`instance` whose two hypotheses are supplied by
{name}`IsDedekindDomain.finite_integer_classGroup` and {name}`Set.unit_fg_of_units`, which are
themselves instances. So a caller holding a {name}`Finite` instance on {name}`ClassGroup` of
$`B(i)`, a {name}`Monoid.FG` instance on the units of $`B(i)` and the finiteness of $`S(i)` gets it
unaided; the {name}`Set.Finite` hypotheses are converted to {name}`Finite` instances with
{name}`Set.Finite.to_subtype`.

## References

Adapted from Michael Stoll's elliptic-curves formalisation
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves],
[EllipticCurves/Mathlib/SelmerGroup.lean][SelmerGroup] at commit
[66889eada51a][EllipticCurves-66889ea], Apache 2.0, by Michael Stoll), whose treatment this follows.
The names differ: that source abbreviates the quotient $`K^x / (K^x)^n` as a dedicated abbreviation
for units modulo $`n`-th powers and states the per-factor finiteness as an explicit lemma, whereas
here the quotient is spelled out as Mathlib does and the finiteness is the instance
{name}`IsDedekindDomain.selmerGroup.finite`.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[SelmerGroup]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/SelmerGroup.lean
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
-/

public section

namespace IsDedekindDomain

open IsDedekindDomain.HeightOneSpectrum

section Etale

variable {ι : Type*} (L : ι → Type*) [(i : ι) → Field (L i)]
  (B : (i : ι) → Type*) [(i : ι) → CommRing (B i)] [(i : ι) → IsDedekindDomain (B i)]
  [(i : ι) → Algebra (B i) (L i)] [(i : ι) → IsFractionRing (B i) (L i)]
  (S : (i : ι) → Set (HeightOneSpectrum (B i))) (n : ℕ)

/-- The product of the Selmer groups of the field factors. -/
noncomputable def selmerGroupPi :
    Subgroup ((i : ι) → (L i)ˣ ⧸ (powMonoidHom n : (L i)ˣ →* (L i)ˣ).range) :=
  Subgroup.pi Set.univ fun i ↦ selmerGroup (R := B i) (K := L i) (S := S i) (n := n)

/-- Membership in the product is membership in each factor. -/
@[simp]
lemma mem_selmerGroupPi_iff
    (x : (i : ι) → (L i)ˣ ⧸ (powMonoidHom n : (L i)ˣ →* (L i)ˣ).range) :
    x ∈ selmerGroupPi L B S n ↔
      ∀ i, x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupPi, Subgroup.mem_pi]

/-- A finite product of Selmer groups is finite. -/
theorem finite_selmerGroupPi [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → Monoid.FG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n] :
    Finite (selmerGroupPi L B S n) := by
  have (i : ι) : Finite (S i) := (hS i).to_subtype
  have (i : ι) : Finite (selmerGroup (R := B i) (K := L i) (S := S i) (n := n)) := inferInstance
  exact .of_injective (fun x i ↦ (⟨x.val i, (mem_selmerGroupPi_iff L B S n x.val).mp x.property i⟩ :
    selmerGroup (R := B i) (K := L i) (S := S i) (n := n)))
    fun x y hxy ↦ Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun hxy i)

variable {A : Type*} [CommRing A]

/-- The Selmer group of the etale algebra {lean}`A`, transported along a decomposition of {lean}`A`
into a product of fields. -/
noncomputable def selmerGroupOfEquiv
    (e : Aˣ ⧸ (powMonoidHom n : Aˣ →* Aˣ).range ≃*
      ((i : ι) → (L i)ˣ ⧸ (powMonoidHom n : (L i)ˣ →* (L i)ˣ).range)) :
    Subgroup (Aˣ ⧸ (powMonoidHom n : Aˣ →* Aˣ).range) :=
  (selmerGroupPi L B S n).comap e.toMonoidHom

/-- Membership in the transported Selmer group is the Selmer condition on each factor. -/
@[simp]
lemma mem_selmerGroupOfEquiv_iff
    (e : Aˣ ⧸ (powMonoidHom n : Aˣ →* Aˣ).range ≃*
      ((i : ι) → (L i)ˣ ⧸ (powMonoidHom n : (L i)ˣ →* (L i)ˣ).range))
    (x : Aˣ ⧸ (powMonoidHom n : Aˣ →* Aˣ).range) :
    x ∈ selmerGroupOfEquiv L B S n e ↔
      ∀ i, e x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupOfEquiv, selmerGroupPi, Subgroup.mem_pi]

/-- The Selmer group of a finite etale algebra is finite. -/
theorem finite_selmerGroupOfEquiv [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → Monoid.FG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n]
    (e : Aˣ ⧸ (powMonoidHom n : Aˣ →* Aˣ).range ≃*
      ((i : ι) → (L i)ˣ ⧸ (powMonoidHom n : (L i)ˣ →* (L i)ˣ).range)) :
    Finite (selmerGroupOfEquiv L B S n e) := by
  have := finite_selmerGroupPi L B S n hS
  exact .of_injective (fun x ↦ (⟨e x.val, x.property⟩ : selmerGroupPi L B S n))
    fun x y hxy ↦ Subtype.ext <| e.injective <| congrArg Subtype.val hxy

/-- The order of the Selmer group of a finite etale algebra is the product of the orders of the
Selmer groups of its factors. -/
theorem card_selmerGroupOfEquiv [Fintype ι]
    (e : Aˣ ⧸ (powMonoidHom n : Aˣ →* Aˣ).range ≃*
      ((i : ι) → (L i)ˣ ⧸ (powMonoidHom n : (L i)ˣ →* (L i)ˣ).range)) :
    Nat.card (selmerGroupOfEquiv L B S n e) =
      ∏ i, Nat.card (selmerGroup (R := B i) (K := L i) (S := S i) (n := n)) := by
  rw [← Nat.card_pi]
  exact Nat.card_congr
    { toFun x i := ⟨e x.val i, (mem_selmerGroupOfEquiv_iff L B S n e x.val).mp x.property i⟩
      invFun y := ⟨e.symm fun i ↦ (y i).val,
        (mem_selmerGroupOfEquiv_iff L B S n e _).mpr fun i ↦ by simp⟩
      left_inv x := Subtype.ext (by simp)
      right_inv y := funext fun i ↦ Subtype.ext (by simp) }

end Etale

end IsDedekindDomain

end
