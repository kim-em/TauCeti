/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.GKModule.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a $`(\mathfrak{g}, K)`-module by a character of $`K`

For a $`(\mathfrak{g}, K)`-module $`M` and a character $`\chi`, a monoid homomorphism from $`K` to
$`k^\times`,, rescaling the action of $`K` by $`\chi` gives a $`(\mathfrak{g}, K)`-module
{forward}`TauCeti.GKModule.charTwist` of $`M` and χ on the same $`\mathfrak{g}`-module: scalars
commute with the action of $`\mathfrak{g}`, so covariance is kept, and the orbit of a vector only
acquires scalar factors, so local finiteness is kept. For a real reductive group this is the twist
by a character of $`K` that is trivial on the identity component, such as the determinant of
$`O(2)`, which changes the action of the component group and leaves the differentiated action
unchanged.

Since the values of $`\chi` are units, a Lie submodule is stable under the twisted action exactly
when it is stable under the original one, so the twist has the same $`(\mathfrak{g}, K)`-submodules
({forward}`TauCeti.GKModule.gkSubmoduleCharTwistOrderIso`). Hence it is irreducible, admissible or a
Harish-Chandra module exactly when $`M` is.

## Main definitions

* {forward}`TauCeti.GKModule.charTwist` of $`M` and χ: the $`(\mathfrak{g}, K)`-module $`M` with the
  action of $`K` rescaled by $`\chi`.
* {forward}`TauCeti.GKModule.gkSubmoduleCharTwistOrderIso`: the twist has the same
  $`(\mathfrak{g}, K)`-submodules.

## Main results

* {forward}`TauCeti.GKModule.isIrreducible_charTwist_iff`: the twist is irreducible exactly when
  $`M` is.
* {forward}`TauCeti.GKModule.hasFiniteMultiplicities_charTwist_iff`: the twist is admissible exactly
  when $`M` is.
* {forward}`TauCeti.GKModule.isHarishChandraModule_charTwist_iff`: the twist is a Harish-Chandra
  module exactly when $`M` is.
-/

public section

namespace TauCeti

namespace GKModule

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] (M : GKModule Ad V) (χ : K →* kˣ)

/-- *The twist of a $`(\mathfrak{g}, K)`-module by a character {lean}`χ` of {lean}`K`*: the same
{lean}`𝔤`-module, with $`g \in K` acting by {lean}`fun g => χ g • M.ρ g`. -/
def charTwist : GKModule Ad V where
  ρ := Representation.charTwist χ M.ρ
  map_lie g x v := by
    rw [charTwist_apply_apply, charTwist_apply_apply, M.map_lie, lie_smul]
  isGFinite v := by
    have := (isGFinite_iff _ _).1 (M.isGFinite v)
    exact IsGFinite.of_forall_apply_mem (W := Submodule.span k (Set.range fun g : K ↦ M.ρ g v))
      fun g ↦ by
        rw [charTwist_apply_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- The action of {lean}`K` on the twist is the twisted action. -/
@[simp]
theorem charTwist_ρ : (M.charTwist χ).ρ = Representation.charTwist χ M.ρ :=
  (rfl)

/-- *The twist has the same $`(\mathfrak{g}, K)`-submodules*, by the identity on Lie submodules: the
values of {lean}`χ` are units, so a Lie submodule is stable under {lean}`fun g => χ g • M.ρ g`
exactly when it is stable under {lean}`fun g => M.ρ g`. -/
def gkSubmoduleCharTwistOrderIso : GKSubmodule (M.charTwist χ) ≃o GKSubmodule M where
  toFun N := ⟨N.toLieSubmodule, fun g _ hv ↦
    apply_mem_of_charTwist_apply_mem (p := N.toLieSubmodule.toSubmodule)
      (fun g _ hv ↦ N.apply_mem g hv) g hv⟩
  invFun N := ⟨N.toLieSubmodule, fun g _ hv ↦
    charTwist_apply_mem_of_apply_mem (p := N.toLieSubmodule.toSubmodule)
      (fun g _ hv ↦ N.apply_mem g hv) g hv⟩
  left_inv _ := GKSubmodule.toLieSubmodule_injective rfl
  right_inv _ := GKSubmodule.toLieSubmodule_injective rfl
  map_rel_iff' := GKSubmodule.toLieSubmodule_le_toLieSubmodule.symm.trans
    GKSubmodule.toLieSubmodule_le_toLieSubmodule

/-- The order isomorphism keeps the underlying Lie submodule. -/
@[simp]
theorem toLieSubmodule_gkSubmoduleCharTwistOrderIso (N : GKSubmodule (M.charTwist χ)) :
    (M.gkSubmoduleCharTwistOrderIso χ N).toLieSubmodule = N.toLieSubmodule :=
  (rfl)

/-- The inverse order isomorphism keeps the underlying Lie submodule. -/
@[simp]
theorem toLieSubmodule_gkSubmoduleCharTwistOrderIso_symm (N : GKSubmodule M) :
    ((M.gkSubmoduleCharTwistOrderIso χ).symm N).toLieSubmodule = N.toLieSubmodule :=
  (rfl)

/-- *The twist is irreducible exactly when {lean}`M` is.* -/
@[simp]
theorem isIrreducible_charTwist_iff : (M.charTwist χ).IsIrreducible ↔ M.IsIrreducible :=
  (M.gkSubmoduleCharTwistOrderIso χ).isSimpleOrder_iff

/-- *The twist is admissible exactly when {lean}`M` is.* -/
theorem hasFiniteMultiplicities_charTwist_iff :
    (M.charTwist χ).ρ.HasFiniteMultiplicities ↔ M.ρ.HasFiniteMultiplicities := by
  rw [charTwist_ρ, Representation.hasFiniteMultiplicities_charTwist_iff]

/-- *The twist is a Harish-Chandra module exactly when {lean}`M` is*: the two have the same
{lean}`𝔤`-module, and the same multiplicities up to twisting the {lean}`K`-types. -/
@[simp]
theorem isHarishChandraModule_charTwist_iff :
    (M.charTwist χ).IsHarishChandraModule ↔ M.IsHarishChandraModule := by
  rw [isHarishChandraModule_iff, isHarishChandraModule_iff, hasFiniteMultiplicities_charTwist_iff]

end GKModule

end TauCeti
