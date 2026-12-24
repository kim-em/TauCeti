/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Defect.Symmetric
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Correspondent
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.FirstMain
public import TauCeti.RepresentationTheory.GroupAlgebra.Split.NormalPSubgroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import TauCeti.GroupTheory.SpecificGroups.Alternating.Basic

set_option doc.verso true

/-!
# Examples: the Brauer correspondent of $`\mathbb{F}_3[S_3]` at $`A_3`

For $`S_3` at $`p = 3` and $`D = A_3 \cong C_3`, the defect group of the single block $`1` of
$`\mathbb{F}_3[S_3]`: $`N_{S_3}(D) = S_3`, the Brauer correspondent of $`1` is $`1`, which is the
single block of $`\mathbb{F}_3[N_{S_3}(D)]`, and its defect groups are exactly the image of $`D`
under $`S_3 \simeq_{*} N_{S_3}(D)`. This is what Brauer's first main theorem predicts: the identity
on the single block. Tau Ceti proves it as {name}`TauCeti.brauerCorrespondence` over every field
splitting $`N_G(D)`. The field $`\mathbb{F}_3` is not algebraically closed but splits $`S_3` and
$`N_{S_3}(A_3)`: $`A_3` is a normal $`3`-subgroup with quotient of exponent $`2`, and $`-1` is a
primitive square root of unity in $`\mathbb{F}_3`
({name}`TauCeti.finrank_end_eq_one_of_isPGroup_of_normal`). So {name}`TauCeti.brauerCorrespondence`
applies over $`\mathbb{F}_3`, and it sends the block $`1` to the block $`1`.
-/

public section

namespace TauCeti.Examples.BrauerCorrespondentNormal

open CategoryTheory _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples
  TauCeti.Examples.BlockDefectSymmetric

/-- $`N_{S_3}(A_3)`, the normalizer of the defect group $`A_3` of the block of $`\mathbb{F}_3[S_3]`.
-/
abbrev N : Subgroup S₃ := Subgroup.normalizer ((alternatingGroup (Fin 3) : Subgroup S₃) : Set S₃)

/-- The isomorphism $`S_3 \simeq_{*} N_{S_3}(A_3)`, $`A_3` being normal. -/
noncomputable abbrev σ : S₃ ≃* N := Subgroup.normalizerEquivOfNormal (alternatingGroup (Fin 3))

-- `N_{S₃}(A₃) = S₃`.
example : N = ⊤ :=
  Subgroup.normalizer_eq_top _

-- The Brauer correspondent of the block `1` of `𝔽₃[S₃]` at `A₃` is `1`.
example : brauerCorrespondent (Subgroup.centralizer_le_normalizer
      ((alternatingGroup (Fin 3) : Subgroup S₃) : Set S₃)) (1 : MonoidAlgebra (ZMod 3) S₃) = 1 :=
  brauerCorrespondent_one _

/-- $`1` is a block of $`\mathbb{F}_3[N_{S_3}(A_3)]`. -/
theorem isBlockIdempotent_one_normalizer :
    IsBlockIdempotent (1 : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) N)) := by
  simpa using isBlockIdempotent_one_zmod_three.domCongr σ

/-- It is the only block of $`\mathbb{F}_3[N_{S_3}(A_3)]`. -/
theorem eq_one_of_isBlockIdempotent_normalizer
    (b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) N)) (hb : IsBlockIdempotent b) :
    b = 1 := by
  have h := (isBlockIdempotent_iff_eq_one_zmod_three_s₃ _).1 (hb.domCongr σ.symm)
  exact (Subalgebra.centerCongr (MonoidAlgebra.domCongr (ZMod 3) (ZMod 3) σ.symm)).injective
    (h.trans (map_one _).symm)

-- The block `1` is the only block of `𝔽₃[N_{S₃}(A₃)]`.
example (b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) N)) :
    IsBlockIdempotent b ↔ b = 1 :=
  ⟨eq_one_of_isBlockIdempotent_normalizer b, fun h ↦ h ▸ isBlockIdempotent_one_normalizer⟩

-- Its defect groups are exactly the image of `A₃` under `S₃ ≃* N_{S₃}(A₃)`.
example {P : Subgroup N} : IsDefectGroup (ZMod 3) 3 (1 : MonoidAlgebra (ZMod 3) N) P ↔
    P = (alternatingGroup (Fin 3)).map σ.toMonoidHom := by
  have h1 : MonoidAlgebra.domCongr (ZMod 3) (ZMod 3) σ (1 : MonoidAlgebra (ZMod 3) S₃) = 1 :=
    map_one _
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have h := hP.domCongr_map σ.symm
    rw [map_one, isDefectGroup_one_zmod_three_iff] at h
    exact ((Subgroup.map_symm_eq_iff_map_eq _).1 h).symm
  · rintro rfl
    simpa [h1] using (isDefectGroup_domCongr_map_iff σ).2 (isDefectGroup_one_zmod_three_iff.2 rfl)

/-- *$`\mathbb{F}_3` splits {name}`S₃`*: every simple finite-dimensional representation of
{name}`S₃` over $`\mathbb{F}_3` has a one-dimensional endomorphism space. -/
theorem finrank_end_eq_one_s₃ (V : FDRep (ZMod 3) S₃) (hV : Simple V) :
    Module.finrank (ZMod 3) (V ⟶ V) = 1 :=
  finrank_end_eq_one_of_isPGroup_of_normal isPGroup_three_alternatingGroup_fin_three
    alternatingGroup.commutator_perm_le (IsPrimitiveRoot.neg_one 3 (by decide))
    Equiv.Perm.sq_mem_alternatingGroup V hV

/-- *$`\mathbb{F}_3` splits $`N_{S_3}(A_3)`*, with the normal $`3`-subgroup
$`A_3 \cap N_{S_3}(A_3)`. -/
theorem finrank_end_eq_one_normalizer (V : FDRep (ZMod 3) N) (hV : Simple V) :
    Module.finrank (ZMod 3) (V ⟶ V) = 1 := by
  refine finrank_end_eq_one_of_isPGroup_of_normal
    (isPGroup_three_alternatingGroup_fin_three.comap_subtype (K := N)) ?_
    (IsPrimitiveRoot.neg_one 3 (by decide)) (fun g ↦ Equiv.Perm.sq_mem_alternatingGroup (g : S₃))
    V hV
  intro x hx
  have h := Subgroup.mem_map_of_mem N.subtype hx
  rw [commutator_def, Subgroup.map_commutator] at h
  exact alternatingGroup.commutator_perm_le (Subgroup.commutator_mono le_top le_top h)

/-- The block $`1` of $`\mathbb{F}_3[S_3]` with its defect group $`A_3`. -/
noncomputable abbrev blockOne : {B : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃) //
    IsBlockIdempotent B ∧ IsDefectGroup (ZMod 3) 3 (B : MonoidAlgebra (ZMod 3) S₃)
      (alternatingGroup (Fin 3))} :=
  ⟨1, isBlockIdempotent_one_zmod_three, isDefectGroup_one_zmod_three_iff.2 rfl⟩

-- **Brauer's first main theorem over `𝔽₃` is the identity on the single block**: the Brauer
-- correspondence sends the block `1` of `𝔽₃[S₃]` to the block `1` of `𝔽₃[N_{S₃}(A₃)]`.
example : ((brauerCorrespondence (ZMod 3) 3 (alternatingGroup (Fin 3))
      finrank_end_eq_one_normalizer blockOne : Subalgebra.center (ZMod 3)
        (MonoidAlgebra (ZMod 3) N)) : MonoidAlgebra (ZMod 3) N) = 1 := by
  rw [coe_brauerCorrespondence_apply]
  exact brauerCorrespondent_one _

-- The inverse, block induction from `N_{S₃}(A₃)`, sends the block `1` back to the block `1`.
example (b : {b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) N) //
      IsBlockIdempotent b ∧ IsDefectGroup (ZMod 3) 3 (b : MonoidAlgebra (ZMod 3) N)
        ((alternatingGroup (Fin 3)).subgroupOf N)}) :
    (brauerCorrespondence (ZMod 3) 3 (alternatingGroup (Fin 3))
      finrank_end_eq_one_normalizer).symm b = blockOne :=
  (Equiv.symm_apply_eq _).2 <| Subtype.ext <| by
    rw [eq_one_of_isBlockIdempotent_normalizer _ b.property.1]
    apply Subtype.ext
    rw [coe_brauerCorrespondence_apply]
    exact (brauerCorrespondent_one _).symm

end TauCeti.Examples.BrauerCorrespondentNormal
