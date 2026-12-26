/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Restriction
import TauCeti.CategoryTheory.Action.Subsingleton
import scripts.DocRoles

set_option doc.verso true

/-!
# The virtual dimension on the representation ring

The dimension of a finite-dimensional representation is additive on direct sums, multiplicative on
tensor products and equal to $`1` on the trivial line, so it descends to a ring homomorphism
{forward}`TauCeti.repRingFinrank`, $`R(G) \to \mathbb{Z}`, on the representation ring of a monoid
$`G` over a field $`k`, the *virtual dimension* (or augmentation) of a virtual representation
$`[V] - [W]`, which is
$`\dim V - \dim W`. It is the character at the identity read in $`\mathbb{Z}` rather than in $`k`
({forward}`TauCeti.repRingCharacter_apply_one`), so it keeps the information the character at $`1`
loses in positive characteristic, and it is invariant under restriction along any monoid
homomorphism ({forward}`TauCeti.repRingFinrank_repRingRes`).

For the trivial group, or any subsingleton monoid, a representation is just a vector space, and the
virtual dimension identifies the representation ring with $`\mathbb{Z}`
({forward}`TauCeti.repRingFinrankEquiv`). Restriction to the trivial group is therefore the virtual
dimension ({forward}`TauCeti.repRingFinrankEquiv_repRingRes`). It is not injective as soon as $`G`
has a nontrivial linear character $`\chi`, the virtual representation $`[\chi] - 1` having dimension
zero ({forward}`TauCeti.not_injective_repRingFinrank`).

## Main definitions

* {forward}`TauCeti.repRingFinrank`: the virtual dimension from $`R(G)` to $`\mathbb{Z}`.
* {forward}`TauCeti.repRingFinrankEquiv`: for a subsingleton monoid, the ring isomorphism
  $`R(G) \simeq_{+*} \mathbb{Z}`.

## Main statements

* {forward}`TauCeti.repRingFinrank_of`: the virtual dimension of a class is the dimension of the
  representation.
* {forward}`TauCeti.repRingCharacter_apply_one`: the character at the identity is the virtual
  dimension.
* {forward}`TauCeti.repRingFinrank_repRingRes`: restriction preserves the virtual dimension.
* {forward}`TauCeti.repRingFinrank_bijective`: for a subsingleton monoid the virtual dimension is
  bijective.
* {forward}`TauCeti.repRingFinrankEquiv_repRingRes`: restriction to a subsingleton monoid is the
  virtual dimension.
* {forward}`TauCeti.of_ofLinearCharacter_ne_one` and
  {forward}`TauCeti.not_injective_repRingFinrank`: a nontrivial linear character is a class other
  than $`1` of virtual dimension $`1`, so the virtual dimension is not injective.

## References

* G. Segal, _The representation ring of a compact Lie group_, Publ. Math. IHÉS 34 (1968),
  113–128, §1, for the augmentation $`R(G) \to \mathbb{Z}` given by the dimension.
-/

public section

open CategoryTheory

universe u v v'

namespace TauCeti

section Monoid

variable {k : Type u} {G : Type v} {H : Type v'} [Field k] [Monoid G] [Monoid H]

variable (k G) in
/-- The dimension of a finite-dimensional representation, as an invariant of its isomorphism class
that is additive on biproducts. -/
private noncomputable def finrankInvariant : SplitK0.AdditiveInvariant (FDRep k G) ℤ where
  obj V := Module.finrank k V
  map_iso _ _ e := congrArg Nat.cast (FDRep.isoToLinearEquiv e).finrank_eq
  map_biprod V W := by
    have := Limits.preservesBinaryBiproducts_of_preservesBiproducts
      (Action.forget (FGModuleCat.{u} k) G)
    rw [← Nat.cast_add]
    exact congrArg Nat.cast ((FGModuleCat.isoToLinearEquiv
      ((Action.forget (FGModuleCat.{u} k) G).mapBiprod V W)).finrank_eq.trans
        (FGModuleCat.finrank_biprod k _ _))

variable (k G) in
/-- *The virtual dimension* on the representation ring: the ring homomorphism from $`R(G)` to
$`\mathbb{Z}` sending the class of a finite-dimensional representation to its dimension, so that a
virtual representation $`[V] - [W]` goes to $`\dim V - \dim W`. It is a ring homomorphism because
dimension is additive on direct sums, multiplicative on tensor products and equal to $`1` on the
trivial line. -/
noncomputable def repRingFinrank : repRing k G →+* ℤ :=
  SplitK0.liftRingHom (finrankInvariant k G)
    (by
      simp only [finrankInvariant]
      exact_mod_cast Module.finrank_self k)
    fun V W => by
      simp only [finrankInvariant]
      exact_mod_cast Module.finrank_tensorProduct

/-- The virtual dimension of the class of a representation is its dimension. -/
@[simp]
theorem repRingFinrank_of (V : FDRep k G) :
    repRingFinrank k G (SplitK0.of V) = Module.finrank k V :=
  SplitK0.liftRingHom_of _ _ _ V

/-- *The character at the identity is the virtual dimension*, read in {lean}`k`. -/
theorem repRingCharacter_apply_one (x : repRing k G) :
    repRingCharacter k G x 1 = repRingFinrank k G x := by
  have h : (Pi.evalRingHom (fun _ : G => k) 1).comp (repRingCharacter k G) =
      (Int.castRingHom k).comp (repRingFinrank k G) :=
    SplitK0.ringHom_ext fun V => by simp [FDRep.char_one]
  exact congr($h x)

/-- *Restriction preserves the virtual dimension*: restricting along a monoid homomorphism does
not change the underlying vector spaces. -/
@[simp]
theorem repRingFinrank_repRingRes (φ : G →* H) (x : repRing k H) :
    repRingFinrank k G (repRingRes k φ x) = repRingFinrank k H x := by
  have h : (repRingFinrank k G).comp (repRingRes k φ) = repRingFinrank k H :=
    SplitK0.ringHom_ext fun V => by
      simp only [RingHom.comp_apply, repRingRes_of, repRingFinrank_of]
      -- Restriction keeps the underlying vector space (`Action.res_obj_V`); `simp` cannot rewrite
      -- it under the dependent `Module.finrank`, but the two sides agree by definition.
      rfl
  exact congr($h x)

/-- A nontrivial linear character is a class of the representation ring other than $`1`: their
characters differ at an element on which the linear character is not $`1`. -/
theorem of_ofLinearCharacter_ne_one {χ : G →* kˣ} (hχ : χ ≠ 1) :
    (SplitK0.of (FDRep.ofLinearCharacter χ) : repRing k G) ≠ 1 := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hχ
  intro h
  have hχg := congrFun (repRingCharacter_of (FDRep.ofLinearCharacter χ)) g
  rw [h, map_one, Pi.one_apply, FDRep.char_ofLinearCharacter] at hχg
  exact hg (Units.ext (by simpa using hχg.symm))

/-- *The virtual dimension is not injective* as soon as there is a nontrivial linear character
{lean}`χ`: the virtual representation $`[\chi] - 1` has dimension zero. -/
theorem not_injective_repRingFinrank {χ : G →* kˣ} (hχ : χ ≠ 1) :
    ¬ Function.Injective (repRingFinrank k G) := fun h =>
  of_ofLinearCharacter_ne_one hχ (h (by simp [FDRep.finrank_ofLinearCharacter]))

section Subsingleton

variable [Subsingleton G]

/-- For a subsingleton monoid the virtual dimension factors through the identification of
representations with vector spaces. -/
private theorem repRingFinrank_eq_finrank_mapEquiv (x : repRing k G) :
    repRingFinrank k G x = SplitK0.finrank k
      (SplitK0.mapEquiv (Action.forget (FGModuleCat.{u} k) G).asEquivalence x) := by
  have h : (repRingFinrank k G : repRing k G →+ ℤ) = (SplitK0.finrank k).comp
      (SplitK0.mapEquiv (Action.forget (FGModuleCat.{u} k) G).asEquivalence).toAddMonoidHom :=
    SplitK0.hom_ext fun V => by simp
  exact congr($h x)

/-- *For the trivial group the virtual dimension is bijective*: a representation of a
subsingleton monoid is a vector space, whose class is determined by its dimension. -/
theorem repRingFinrank_bijective : Function.Bijective (repRingFinrank k G) := by
  have h : ⇑(repRingFinrank k G) = ⇑((SplitK0.mapEquiv
      (Action.forget (FGModuleCat.{u} k) G).asEquivalence).trans (SplitK0.finrankEquiv k)) := by
    funext x
    simp [repRingFinrank_eq_finrank_mapEquiv]
  rw [h]
  exact AddEquiv.bijective _

variable (k G) in
/-- *The representation ring of the trivial group is $`\mathbb{Z}`*: for a subsingleton monoid the
virtual dimension is a ring isomorphism $`R(G) \simeq_{+*} \mathbb{Z}`. -/
noncomputable def repRingFinrankEquiv : repRing k G ≃+* ℤ :=
  RingEquiv.ofBijective (repRingFinrank k G) repRingFinrank_bijective

/-- The isomorphism $`R(G) \simeq_{+*} \mathbb{Z}` of a subsingleton monoid is the virtual
dimension. -/
@[simp]
theorem repRingFinrankEquiv_apply (x : repRing k G) :
    repRingFinrankEquiv k G x = repRingFinrank k G x :=
  RingEquiv.ofBijective_apply _ _ x

end Subsingleton

/-- *Restriction to the trivial group is the virtual dimension*: read through
$`R(H) \simeq_{+*} \mathbb{Z}` for a subsingleton monoid {lean}`H`, restriction along any
{lean}`φ : H →* G` sends a virtual representation of {lean}`G` to its virtual dimension. -/
theorem repRingFinrankEquiv_repRingRes [Subsingleton H] (φ : H →* G) (x : repRing k G) :
    repRingFinrankEquiv k H (repRingRes k φ x) = repRingFinrank k G x := by
  simp

end Monoid

end TauCeti
