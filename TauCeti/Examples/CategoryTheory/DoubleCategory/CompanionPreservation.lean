/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Monoidal
import scripts.DocRoles

set_option doc.verso true

/-!
# Non-normal lax double functors need not preserve companions or conjoints

Taking {forward_lean}`C = Type` and $`A` to be the multiplicative monoid $`\mathbb{N}`
({forward_lean (ns := TauCeti)}`(natMulMon : CategoryTheory.Mon Type)`) in the general
internal-monoid obstruction ({name}`CategoryTheory.Mon.not_isNormal_toLaxDoubleFunctor`,
{name}`CategoryTheory.Mon.not_exists_companion_mapLoose_looseId`,
{name}`CategoryTheory.Mon.not_exists_conjoint_mapLoose_looseId`) gives a concrete non-normal lax
double functor {forward_lean (ns := TauCeti)}`natMulMon.toLaxDoubleFunctor` that fails to preserve
the unit companion and unit conjoint.

## References

* M. Shulman, _Framed bicategories and monoidal fibrations_, Theory and Applications of Categories
  *20* (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §2 and §6.
-/

public section

universe t₁ t₂ w

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct MonoidalCategory
open scoped PseudoDoubleCategoryStruct

section NatCounterexample

/-- The multiplicative monoid $`\mathbb{N}` viewed as an internal monoid object in {lean}`Type`. -/
noncomputable def natMulMon : Mon Type :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)

/-- The underlying type of {name}`natMulMon` is $`\mathbb{N}`. -/
@[simp]
theorem natMulMon_X : natMulMon.X = ℕ := (rfl)

/-- $`\mathbb{N}` is not isomorphic in {lean}`Type` to the monoidal unit {lean}`𝟙_ Type`. -/
theorem isEmpty_natMulMon_iso_tensorUnit : IsEmpty (natMulMon.X ≅ 𝟙_ Type) := by
  refine ⟨fun iso => ?_⟩
  rw [natMulMon_X, types_tensorUnit_def] at iso
  have h01 : iso.hom (0 : ℕ) = iso.hom (1 : ℕ) := Subsingleton.elim _ _
  exact Nat.zero_ne_one ((mono_iff_injective iso.hom).mp inferInstance h01)

/-- The lax double functor induced by the multiplicative monoid $`\mathbb{N}` is not normal. -/
theorem not_isNormal_toLaxDoubleFunctor_natMulMon :
    ¬ (natMulMon.toLaxDoubleFunctor.{t₁, t₂, 0, 1, w}).IsNormal :=
  natMulMon.not_isNormal_toLaxDoubleFunctor isEmpty_natMulMon_iso_tensorUnit

/-- The lax double functor induced by $`\mathbb{N}` does not preserve the unit companion
{lean}`Companion.id (MonoidalDouble.star (Discrete PUnit))`: no companion in
{lean}`MonoidalDouble Type` has loose arrow
{lean}`natMulMon.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_companion_toLaxDoubleFunctor_natMulMon :
    ¬ ∃ F : Companion (𝟙 (MonoidalDouble.star.{t₂} Type)),
      F.loose = (natMulMon.toLaxDoubleFunctor.{t₁, t₂, 0, 1, w}).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) :=
  natMulMon.not_exists_companion_mapLoose_looseId.{t₁, t₂, 0, 1, w}
    isEmpty_natMulMon_iso_tensorUnit

/-- The lax double functor induced by $`\mathbb{N}` does not preserve the unit conjoint
{lean}`Conjoint.id (MonoidalDouble.star (Discrete PUnit))`: no conjoint in
{lean}`MonoidalDouble Type` has loose arrow
{lean}`natMulMon.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_conjoint_toLaxDoubleFunctor_natMulMon :
    ¬ ∃ F : Conjoint (𝟙 (MonoidalDouble.star.{t₂} Type)),
      F.loose = (natMulMon.toLaxDoubleFunctor.{t₁, t₂, 0, 1, w}).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) :=
  natMulMon.not_exists_conjoint_mapLoose_looseId.{t₁, t₂, 0, 1, w}
    isEmpty_natMulMon_iso_tensorUnit

end NatCounterexample

end TauCeti
