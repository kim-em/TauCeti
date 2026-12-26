/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.Hom
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
public import TauCeti.RingTheory.FiniteType.PointSeparation
public import TauCeti.RingTheory.Idempotents.Primitive.AlgHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Central characters of blocks

Let $`k` be a field, $`G` a finite group (or monoid) and $`e_B` a block idempotent of $`k[G]`, a
primitive idempotent of the centre $`Z(k[G])`. The centre is a finite-dimensional commutative
$`k`-algebra, hence Artinian ({name}`TauCeti.isArtinianRing_center_monoidAlgebra`), so the block's
part $`Z(k[G]) e_B` of the centre is a local ring
({name}`TauCeti.IsPrimitiveIdempotent.exists_mul_mul_eq_or`).

A *central character* of $`B` is a $`k`-algebra homomorphism $`\lambda_B \colon Z(k[G]) \to k` with
$`\lambda_B(e_B) = 1`. A block has at most one, over every field
({name}`TauCeti.IsPrimitiveIdempotent.algHom_ext`, applied to $`e_B`). Over an algebraically closed
field a central character exists ({name}`IsIdempotentElem.exists_algHom_apply_eq_one`); this file
names it {forward}`TauCeti.IsBlockIdempotent.centralCharacter`. Every character with value $`1` at
$`e_B` vanishes on every central element orthogonal to $`e_B`
({name}`MulHomClass.map_eq_zero_of_map_eq_one_of_mul_eq_zero`), in particular on the other block
idempotents. The augmentation is the central character of the principal block, over every field
({forward}`TauCeti.eq_centerAugmentation`).

## Main definitions

* {forward}`TauCeti.IsBlockIdempotent.centralCharacter`: over an algebraically closed field, the
  central character $`\lambda_B \colon Z(k[G]) \to k` (a $`k`-algebra homomorphism) of a block.

## Main results

* {forward}`TauCeti.IsBlockIdempotent.centralCharacter_self`: $`\lambda_B(e_B) = 1`.
* {forward}`TauCeti.IsBlockIdempotent.eq_centralCharacter_iff`: $`\lambda_B` is the only
  $`k`-algebra homomorphism $`Z(k[G]) \to k` taking the value $`1` at $`e_B`.
* {forward}`TauCeti.IsBlockIdempotent.apply_eq_zero_of_ne`: an $`R`-algebra homomorphism
  $`Z(R[G]) \to R` with value $`1` at a block idempotent vanishes at every other block idempotent.
* {forward}`TauCeti.eq_centerAugmentation`: a $`k`-algebra homomorphism $`Z(k[G]) \to k` taking the
  value $`1` at the principal block idempotent is the augmentation.
* {forward}`TauCeti.IsBlockIdempotent.centralCharacter_principalBlockIdempotent`: over an
  algebraically closed field, the central character of the principal block is the augmentation.

## References

* A. Martínez, _Modular representation theory of finite groups_, pp. 9–10.
* B. Sambale, _Blocks of Finite Groups and Their Invariants_, Lecture Notes in Mathematics 2127,
  Chapter 1.
-/

public section

noncomputable section

namespace TauCeti

/-- A character $`\varphi : Z(R[G]) \to R` with value $`1` at a block idempotent $`e_B` vanishes at
every other block idempotent. -/
theorem IsBlockIdempotent.apply_eq_zero_of_ne {R G : Type*} [CommRing R] [Monoid G]
    {φ : Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] R}
    {b b' : Subalgebra.center R (MonoidAlgebra R G)} (hb : IsBlockIdempotent b)
    (hb' : IsBlockIdempotent b') (hφ : φ b = 1) (h : b ≠ b') : φ b' = 0 :=
  MulHomClass.map_eq_zero_of_map_eq_one_of_mul_eq_zero φ hφ
    (hb.mul_eq_zero_of_ne hb' (Commute.all _ _) h)

variable {k G : Type*} [Field k] [Monoid G] [Finite G]

/-- *The augmentation is the central character of the principal block.* Over every field, a
{lean}`k`-algebra homomorphism $`Z(k[G]) \to k` taking the value $`1` at the principal block
idempotent is the augmentation. -/
theorem eq_centerAugmentation {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
    (hφ : φ (principalBlockIdempotent k G) = 1) : φ = centerAugmentation k G :=
  (isBlockIdempotent_principalBlockIdempotent k G).algHom_ext hφ
    (centerAugmentation_principalBlockIdempotent k G)

namespace IsBlockIdempotent

variable [IsAlgClosed k] {b : Subalgebra.center k (MonoidAlgebra k G)}

/-- The *central character* $`\lambda_B \colon Z(k[G]) \to k` of a block $`B` of $`k[G]`, over an
algebraically closed field {lean}`k`: the unique {lean}`k`-algebra homomorphism with
$`\lambda_B(e_B) = 1`. -/
noncomputable def centralCharacter (hb : IsBlockIdempotent b) :
    Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k :=
  (hb.isIdempotentElem.exists_algHom_apply_eq_one (K := k) hb.ne_zero).choose

/-- The central character of $`B` takes the value $`1` at $`e_B`. -/
@[simp]
theorem centralCharacter_self (hb : IsBlockIdempotent b) : hb.centralCharacter b = 1 :=
  (hb.isIdempotentElem.exists_algHom_apply_eq_one (K := k) hb.ne_zero).choose_spec

/-- *Characterization of the central character.* Over an algebraically closed field, the central
character of $`B` is the only {lean}`k`-algebra homomorphism $`Z(k[G]) \to k` taking the value $`1`
at $`e_B`. -/
theorem eq_centralCharacter_iff (hb : IsBlockIdempotent b)
    (φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k) :
    φ = hb.centralCharacter ↔ φ b = 1 :=
  ⟨fun h ↦ h ▸ hb.centralCharacter_self, fun h ↦ hb.algHom_ext h hb.centralCharacter_self⟩

/-- Over an algebraically closed field, the central character of the principal block is the
augmentation. -/
@[simp]
theorem centralCharacter_principalBlockIdempotent :
    (isBlockIdempotent_principalBlockIdempotent k G).centralCharacter = centerAugmentation k G :=
  eq_centerAugmentation (centralCharacter_self _)

end IsBlockIdempotent

end TauCeti
