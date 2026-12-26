/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FDRep.Continuous.LinearCharacter
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Restriction
public import TauCeti.RepresentationTheory.RepresentationRing.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# The representation ring of continuous representations of the trivial group

For a topological monoid $`G` over a topological field $`k`, the virtual dimension of a virtual
continuous representation is that of its underlying virtual representation,
{name}`TauCeti.repRingFinrank` (over $`k` and $`G`) of {name}`TauCeti.contRepRingToRepRing` (over
$`k` and $`G`) applied to $`x`. This file computes the two facts about it that concern the trivial
group.

* *$`R(1) = \mathbb{Z}`.* A subsingleton monoid is discrete, so all its finite-dimensional
  representations are continuous, forgetting continuity is an isomorphism, and the virtual dimension
  identifies the representation ring with $`\mathbb{Z}`
  ({forward}`TauCeti.contRepRingFinrankEquiv`).
* *Restriction to the trivial group is the virtual dimension*
  ({forward}`TauCeti.contRepRingFinrankEquiv_contRepRingRes`). It is not injective as soon as $`G`
  has a nontrivial continuous linear character ({forward}`TauCeti.not_injective_contRepRingRes`),
  for instance the sign character of the group $`\mathbb{Z}^x` of order two over a field of
  characteristic other than $`2` ({forward}`TauCeti.not_injective_contRepRingRes_units_int`), where
  the sign representation and the trivial line have the same dimension but different classes.

## Main definitions

* {forward}`TauCeti.contRepRingFinrankEquiv`: for a subsingleton monoid, the ring isomorphism
  $`R(G) \simeq_{+*} \mathbb{Z}` given by the virtual dimension.

## Main statements

* {forward}`TauCeti.contRepRingFinrankEquiv_apply`: the isomorphism $`R(G) \simeq_{+*} \mathbb{Z}`
  is the virtual dimension of the underlying virtual representation.
* {forward}`TauCeti.contRepRingFinrankEquiv_contRepRingRes`: restriction to a subsingleton monoid is
  the virtual dimension.
* {forward}`TauCeti.not_injective_contRepRingRes` and
  {forward}`TauCeti.not_injective_contRepRingRes_units_int`: restriction to the trivial group is not
  injective in the presence of a nontrivial continuous linear character, in particular for
  $`\mathbb{Z}^x`.

## References

* G. Segal, _The representation ring of a compact Lie group_, Publ. Math. IHÉS 34 (1968),
  113–128, §1, for the augmentation $`R(G) \to \mathbb{Z}` and restriction to subgroups.
-/

public section

open CategoryTheory

universe u v v'

namespace TauCeti

variable {k : Type u} [Field k] [TopologicalSpace k] [ContinuousAdd k] [ContinuousMul k]
  {G : Type v} {H : Type v'} [Monoid G] [TopologicalSpace G] [Monoid H] [TopologicalSpace H]

section Subsingleton

variable [Subsingleton G]

variable (k G) in
/-- *The representation ring of the trivial group is $`\mathbb{Z}`*: for a subsingleton monoid,
forgetting continuity followed by the virtual dimension is a ring isomorphism
$`R(G) \simeq_{+*} \mathbb{Z}`. A subsingleton monoid is discrete, so every finite-dimensional
representation is continuous. -/
noncomputable def contRepRingFinrankEquiv : contRepRing k G ≃+* ℤ :=
  (contRepRingEquivRepRing k G).trans (repRingFinrankEquiv k G)

/-- The isomorphism $`R(G) \simeq_{+*} \mathbb{Z}` of a subsingleton monoid is the virtual dimension
of the underlying virtual representation. -/
@[simp]
theorem contRepRingFinrankEquiv_apply (x : contRepRing k G) :
    contRepRingFinrankEquiv k G x = repRingFinrank k G (contRepRingToRepRing k G x) := by
  simp [contRepRingFinrankEquiv]

end Subsingleton

/-- *Restriction to the trivial group is the virtual dimension*: read through
$`R(H) \simeq_{+*} \mathbb{Z}` for a subsingleton monoid {lean}`H`, restriction along a continuous
homomorphism {lean}`φ : H →ₜ* G` sends a virtual continuous representation of {lean}`G` to its
virtual dimension. -/
theorem contRepRingFinrankEquiv_contRepRingRes [Subsingleton H] (φ : H →ₜ* G)
    (x : contRepRing k G) :
    contRepRingFinrankEquiv k H (contRepRingRes k φ x) =
      repRingFinrank k G (contRepRingToRepRing k G x) := by
  simp [contRepRingToRepRing_contRepRingRes]

/-- *Restriction to the trivial group is not injective* in the presence of a nontrivial continuous
linear character {lean}`χ` of {lean}`G`: the virtual representation $`[\chi] - 1` has virtual
dimension zero, so it restricts to zero, but it is not zero. -/
theorem not_injective_contRepRingRes [Subsingleton H] (φ : H →ₜ* G) {χ : G →* kˣ}
    (hχc : Continuous fun g => (χ g : k)) (hχ : χ ≠ 1) :
    ¬ Function.Injective (contRepRingRes k φ) := by
  intro h
  have hV : contRepRingToRepRing k G (SplitK0.of (ContFDRep.ofLinearCharacter χ hχc)) =
      SplitK0.of (FDRep.ofLinearCharacter χ) := by
    rw [contRepRingToRepRing_of, ContFDRep.ofLinearCharacter_obj]
  have h1 : (SplitK0.of (ContFDRep.ofLinearCharacter χ hχc) : contRepRing k G) = 1 :=
    h <| (contRepRingFinrankEquiv k H).injective <| by
      rw [contRepRingFinrankEquiv_contRepRingRes, contRepRingFinrankEquiv_contRepRingRes, hV]
      simp [FDRep.finrank_ofLinearCharacter]
  exact of_ofLinearCharacter_ne_one hχ (by rw [← hV, h1, map_one])

/-- *For the group $`\mathbb{Z}^x` of order two, restriction to the trivial group is not injective*
over a field of characteristic other than $`2`: the sign representation and the trivial line have
the same dimension but different classes. -/
theorem not_injective_contRepRingRes_units_int [Subsingleton H] (φ : H →ₜ* ℤˣ)
    (hk : ringChar k ≠ 2) : ¬ Function.Injective (contRepRingRes k φ) := by
  refine not_injective_contRepRingRes φ (χ := Units.map (Int.castRingHom k).toMonoidHom)
    (continuous_of_discreteTopology) fun h => ?_
  have := congr(($h (-1 : ℤˣ) : k))
  simp only [RingHom.toMonoidHom_eq_coe, Units.map_neg, map_one, Units.val_neg, Units.val_one,
    MonoidHom.one_apply] at this
  exact hk (neg_one_eq_one_iff.mp this)

end TauCeti
