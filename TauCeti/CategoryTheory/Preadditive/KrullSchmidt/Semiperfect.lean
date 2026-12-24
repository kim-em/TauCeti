/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic
public import TauCeti.RingTheory.Idempotents.Semiperfect
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Linear.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Krull-Schmidt categories and semiperfect endomorphism rings

An additive category is Krull-Schmidt exactly when its idempotents split and the endomorphism ring
of every object is semiperfect (Krause, Corollary 4.4). Both directions go through the ring
characterization of semiperfect rings (Lam (23.6),
{name}`TauCeti.isSemiperfectRing_iff_exists_completeOrthogonalIdempotents_isLocalRing_corner`):
$`\operatorname{End} X` is semiperfect exactly when $`\mathbb{1}_X` is a sum of orthogonal
idempotents with local corners.

* If idempotents split, such idempotents $`e_i` split through objects $`X_i` whose endomorphism
  rings are the corners $`e_i \operatorname{End}(X) e_i`
  ({name}`IsIdempotentElem.endRingEquivCorner`), and $`X \cong \bigoplus X_i`.
* Conversely, a decomposition $`X \cong \bigoplus P_i` with local $`\operatorname{End} P_i` gives
  such idempotents, the projections onto the summands.

Over a commutative Artinian ring $`R`, the endomorphism ring of an object with
$`X \longrightarrow X` finite over $`R` is semiperfect, which gives the summand decomposition of
such an object and recognizes Hom-finite idempotent-complete categories with finite biproducts as
Krull-Schmidt.

## Main results

* {forward}`TauCeti.isKrullSchmidt_of_isSemiperfectRing_end` and
  {forward}`TauCeti.IsKrullSchmidt.isSemiperfectRing_end`: the two halves of *Krause's criterion*, a
  category with finite biproducts is Krull-Schmidt exactly when idempotents split and every
  endomorphism ring is semiperfect. The criterion itself is stated with semiperfect categories as
  {name (scope := "TauCeti.CategoryTheory.Preadditive.Semiperfect")}`TauCeti.isKrullSchmidt_iff_isIdempotentComplete_and_isSemiperfectCategory`.
* {forward}`TauCeti.isSemiperfectRing_end_of_iso_biproduct`: a finite biproduct of objects with
  local endomorphism rings has semiperfect endomorphism ring.
* {forward}`TauCeti.exists_completeOrthogonalIdempotents_isLocalRing_corner_end`: the summand
  decomposition, $`\mathbb{1}_X` is a sum of orthogonal idempotents with local corners when
  $`X \longrightarrow X` is finite over a commutative Artinian ring.
* {forward}`TauCeti.isKrullSchmidt_of_module_finite`: an idempotent-complete category with finite
  biproducts that is Hom-finite over a commutative Artinian ring is Krull-Schmidt.

## References

* Henning Krause, _Krull-Schmidt categories and projective covers_, Expo. Math. 33 (2015),
  535–549, Corollary 4.4.
* T. Y. Lam, _A First Course in Noncommutative Rings_, 2nd ed., GTM 131, Springer (2001),
  Theorem (23.6).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C]

variable [HasFiniteBiproducts C]

/-- *Decomposition along local idempotents*: if idempotents split and {lean}`𝟙 X` is a sum of
orthogonal idempotents with local corners, then {lean}`X` is a finite biproduct of objects with
local endomorphism rings. -/
theorem _root_.CompleteOrthogonalIdempotents.exists_iso_biproduct_of_isLocalRing_corner
    [IsIdempotentComplete C] {X : C} {n : ℕ}
    {f : Fin n → End X} (hf : CompleteOrthogonalIdempotents f)
    (hloc : ∀ i, IsLocalRing (hf.idem i).Corner) :
    ∃ P : Fin n → C, (∀ i, IsLocalRing (End (P i))) ∧ Nonempty (X ≅ ⨁ P) := by
  classical
  choose P ι π hιπ hπι using fun i ↦
    IsIdempotentComplete.idempotents_split X (f i).asHom (congrArg End.asHom (hf.idem i).eq)
  refine ⟨P, fun i ↦ ?_, ⟨?_⟩⟩
  · have := hloc i
    exact ((hf.idem i).endRingEquivCorner (ι i) (π i) (hιπ i) (hπι i)).symm.isLocalRing
  -- `ι a ≫ π b = ι a ≫ (fₐ ≫ f_b) ≫ π b = 0` for `a ≠ b`.
  have key (a b : Fin n) (hab : a ≠ b) : ι a ≫ π b = 0 := by
    have h0 : (π a ≫ ι a) ≫ (π b ≫ ι b) = 0 := by
      rw [hπι, hπι]
      simpa using congrArg End.asHom (hf.ortho hab.symm)
    have : ι a ≫ π b = ι a ≫ ((π a ≫ ι a) ≫ (π b ≫ ι b)) ≫ π b := by
      simp [reassoc_of% (hιπ a), hιπ b]
    rw [this, h0, zero_comp, comp_zero]
  -- `X ≅ ⨁ Pᵢ`, with components `π i` and `ι i`.
  refine ⟨biproduct.lift π, biproduct.desc ι, ?_, ?_⟩
  · have := congrArg End.asHom hf.complete
    simpa [biproduct.lift_desc, End.sum_asHom, hπι] using this
  · ext j k
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π]
    split_ifs with h
    · subst h
      simp [hιπ]
    · exact key _ _ h

/-- In an idempotent-complete preadditive category with finite biproducts, an object whose
endomorphism ring is semiperfect is a finite biproduct of objects with local endomorphism rings. -/
theorem exists_iso_biproduct_of_isSemiperfectRing_end [IsIdempotentComplete C]
    (X : C) [IsSemiperfectRing (End X)] :
    ∃ (n : ℕ) (P : Fin n → C), (∀ i, IsLocalRing (End (P i))) ∧ Nonempty (X ≅ ⨁ P) := by
  obtain ⟨n, f, hf, hloc⟩ :=
    IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := End X)
  obtain ⟨P, hP, e⟩ := hf.exists_iso_biproduct_of_isLocalRing_corner hloc
  exact ⟨n, P, hP, e⟩

/-- *Split idempotents and semiperfect endomorphism rings give a Krull-Schmidt category* (Krause,
Corollary 4.4, "if"): $`\mathbb{1}_X` is a sum of orthogonal idempotents with local corners
({name}`TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner`), which
split ({name}`CompleteOrthogonalIdempotents.exists_iso_biproduct_of_isLocalRing_corner`). -/
theorem isKrullSchmidt_of_isSemiperfectRing_end [IsIdempotentComplete C]
    (h : ∀ X : C, IsSemiperfectRing (End X)) : IsKrullSchmidt C where
  exists_iso_biproduct X := by
    have := h X
    exact exists_iso_biproduct_of_isSemiperfectRing_end X

omit [HasFiniteBiproducts C] in
/-- *A finite biproduct of objects with local endomorphism rings has semiperfect endomorphism ring*:
a decomposition $`X \cong \bigoplus P_i` with local $`\operatorname{End} P_i` writes {lean}`𝟙 X` as
the sum of the projections onto the summands, orthogonal idempotents whose corners are the rings
$`\operatorname{End} P_i`, so {lean}`End X` is semiperfect by Lam (23.6)
({name}`TauCeti.IsSemiperfectRing.of_isLocalRing_corner`). -/
theorem isSemiperfectRing_end_of_iso_biproduct {X : C} {n : ℕ} (P : Fin n → C) [HasBiproduct P]
    (hP : ∀ i, IsLocalRing (End (P i))) (φ : X ≅ ⨁ P) : IsSemiperfectRing (End X) := by
  classical
  let f : Fin n → End X := fun i ↦ End.of (φ.hom ≫ biproduct.π P i ≫ biproduct.ι P i ≫ φ.inv)
  have hf : CompleteOrthogonalIdempotents f :=
    { idem := fun i ↦ End.ext (by simp [f])
      ortho := fun i j hij ↦ End.ext (by simp [f, biproduct.ι_π_ne_assoc _ hij.symm])
      complete := End.ext (by
        have : ∑ j, biproduct.π P j ≫ biproduct.ι P j ≫ φ.inv =
            (∑ j, biproduct.π P j ≫ biproduct.ι P j) ≫ φ.inv := by
          rw [Preadditive.sum_comp]
          simp only [Category.assoc]
        simp only [End.sum_asHom, f, End.one_asHom]
        rw [← Preadditive.comp_sum, this, biproduct.total]
        simp) }
  refine IsSemiperfectRing.of_isLocalRing_corner hf fun i ↦ ?_
  -- The corner at the projection onto `Pᵢ` is `End Pᵢ`.
  have := hP i
  exact ((hf.idem i).endRingEquivCorner (biproduct.ι P i ≫ φ.inv) (φ.hom ≫ biproduct.π P i)
    (by simp) (by simp [f])).isLocalRing

/-- *The endomorphism rings of a Krull-Schmidt category are semiperfect* (Krause, Corollary 4.4,
"only if"), by {name}`TauCeti.isSemiperfectRing_end_of_iso_biproduct`. -/
instance IsKrullSchmidt.isSemiperfectRing_end [IsKrullSchmidt C] (X : C) :
    IsSemiperfectRing (End X) :=
  have ⟨_, P, hP, ⟨φ⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  isSemiperfectRing_end_of_iso_biproduct P hP φ

end TauCeti

namespace TauCeti

open CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] (R : Type*) [CommRing R] [IsArtinianRing R]
  [Linear R C]

/-- *Summand decomposition*: if $`X \longrightarrow X` is finite over a commutative Artinian ring
{lean}`R`, then {lean}`𝟙 X` is a sum of orthogonal idempotents whose corners are local rings, as the
Artin {lean}`R`-algebra {lean}`End X` is semiperfect. -/
theorem exists_completeOrthogonalIdempotents_isLocalRing_corner_end (X : C)
    [Module.Finite R (X ⟶ X)] :
    ∃ (n : ℕ) (f : Fin n → End X) (hf : CompleteOrthogonalIdempotents f),
      ∀ i, IsLocalRing (hf.idem i).Corner :=
  have : Module.Finite R (End X) := Module.Finite.equiv End.linearEquiv.symm
  have := IsSemiperfectRing.of_finite R (End X)
  IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner

/-- *Recognition of Krull-Schmidt categories*: an idempotent-complete category with finite
biproducts whose endomorphisms are finite over a commutative Artinian ring is Krull-Schmidt. -/
theorem isKrullSchmidt_of_module_finite [Limits.HasFiniteBiproducts C] [IsIdempotentComplete C]
    [∀ X : C, Module.Finite R (X ⟶ X)] : IsKrullSchmidt C :=
  isKrullSchmidt_of_isSemiperfectRing_end fun X ↦
    have : Module.Finite R (End X) := Module.Finite.equiv End.linearEquiv.symm
    IsSemiperfectRing.of_finite R (End X)

end TauCeti
