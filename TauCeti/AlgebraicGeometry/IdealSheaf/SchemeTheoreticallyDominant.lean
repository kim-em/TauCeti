/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverse images of ideal sheaves along scheme-theoretically dominant morphisms

For a commutative square $`\varphi' \gg g = p \gg \varphi` whose side $`p` is scheme-theoretically
dominant, factorization through a closed subscheme can be checked after precomposition with $`p`
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.comap_le_ker_iff_of_isSchemeTheoreticallyDominant`).
In particular an ideal sheaf vanishes exactly when its inverse image along a scheme-theoretically
dominant morphism does
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_bot_iff_of_isSchemeTheoreticallyDominant`).

If moreover every base change of $`g` is scheme-theoretically dominant, then taking inverse images
along $`g` reflects inclusion of ideal sheaves
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_le_comap_iff_of_universally_isSchemeTheoreticallyDominant)}`comap_le_comap_iff_of_universally_isSchemeTheoreticallyDominant`
in the namespace {name}`AlgebraicGeometry.Scheme.IdealSheafData`), so it is injective
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_injective_of_universally_isSchemeTheoreticallyDominant)}`comap_injective_of_universally_isSchemeTheoreticallyDominant`).
This is how equalities of closed subschemes descend along flat surjective morphisms, see
{module -checked}`TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.comap_le_ker_iff_of_isSchemeTheoreticallyDominant`:
  factorization through a closed subscheme descends along scheme-theoretically dominant morphisms.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_bot_iff_of_isSchemeTheoreticallyDominant`:
  an ideal sheaf vanishes exactly when its inverse image along a scheme-theoretically dominant
  morphism does.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_le_comap_iff_of_universally_isSchemeTheoreticallyDominant)}`comap_le_comap_iff_of_universally_isSchemeTheoreticallyDominant`
  and
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_injective_of_universally_isSchemeTheoreticallyDominant)}`comap_injective_of_universally_isSchemeTheoreticallyDominant`,
  in the namespace {name}`AlgebraicGeometry.Scheme.IdealSheafData`: inverse images along a
  universally scheme-theoretically dominant morphism reflect inclusion and are injective.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- *Factorization through a closed subscheme descends along scheme-theoretically dominant
morphisms.* For a commutative square $`\varphi' \gg g = p \gg \varphi` with {lean}`p`
scheme-theoretically dominant, {lean}`φ'` factors through the inverse image of $`V(D)` along
{lean}`g` exactly when {lean}`φ` factors through $`V(D)`. -/
theorem comap_le_ker_iff_of_isSchemeTheoreticallyDominant
    {X' Y' : Scheme.{u}} (D : Y.IdealSheafData) {g : Y' ⟶ Y} (p : X' ⟶ X)
    [IsSchemeTheoreticallyDominant p] {φ' : X' ⟶ Y'} {φ : X ⟶ Y} (w : φ' ≫ g = p ≫ φ) :
    D.comap g ≤ φ'.ker ↔ D ≤ φ.ker := by
  rw [← le_map_iff_comap_le, map_ker, w, p.ker_comp_of_isSchemeTheoreticallyDominant]

/-- *A closed subscheme is everything as soon as its inverse image along a scheme-theoretically
dominant morphism is.* For {lean}`g` scheme-theoretically dominant, {lean}`I.comap g = ⊥` exactly
when $`I = \bot`. -/
@[simp]
theorem comap_eq_bot_iff_of_isSchemeTheoreticallyDominant (g : X ⟶ Y)
    [IsSchemeTheoreticallyDominant g] {I : Y.IdealSheafData} : I.comap g = ⊥ ↔ I = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ comap_bot g⟩
  rw [← le_bot_iff, ← g.ker_eq_bot, ← map_bot, le_map_iff_comap_le, h]

/-- *Inverse images along a universally scheme-theoretically dominant morphism reflect inclusion.*
If every base change of $`g : X \longrightarrow Y` is scheme-theoretically dominant, then
{lean}`I.comap g ≤ J.comap g` exactly when $`I \le J`. -/
theorem comap_le_comap_iff_of_universally_isSchemeTheoreticallyDominant
    (g : X ⟶ Y) (hg : MorphismProperty.universally @IsSchemeTheoreticallyDominant g)
    {I J : Y.IdealSheafData} : I.comap g ≤ J.comap g ↔ I ≤ J := by
  refine ⟨fun h ↦ ?_, fun h ↦ comap_mono g h⟩
  -- The projection to `V(J)` is scheme-theoretically dominant. The projection to `X` factors
  -- through `V(J.comap g)`, hence through `V(I.comap g)`.
  have hJ := IsPullback.of_hasPullback g J.subschemeι
  have : IsSchemeTheoreticallyDominant (pullback.snd g J.subschemeι) := hg _ _ _ hJ.flip
  have := (comap_le_ker_iff_of_isSchemeTheoreticallyDominant I _ pullback.condition).mp
    (by rwa [ker_eq_comap_of_isPullback J.subschemeι hJ, ker_subschemeι])
  rwa [ker_subschemeι] at this

/-- *Inverse images along a universally scheme-theoretically dominant morphism are injective.* If
every base change of {lean}`g` is scheme-theoretically dominant, then two ideal sheaves with the
same inverse image along {lean}`g` are equal. -/
theorem comap_injective_of_universally_isSchemeTheoreticallyDominant
    (g : X ⟶ Y) (hg : MorphismProperty.universally @IsSchemeTheoreticallyDominant g) :
    Function.Injective (comap · g) := fun _ _ h ↦
  le_antisymm ((comap_le_comap_iff_of_universally_isSchemeTheoreticallyDominant g hg).mp h.le)
    ((comap_le_comap_iff_of_universally_isSchemeTheoreticallyDominant g hg).mp h.ge)

end AlgebraicGeometry.Scheme.IdealSheafData
