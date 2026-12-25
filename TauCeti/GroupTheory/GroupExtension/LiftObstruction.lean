/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Cohomology.Comap
public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.GroupTheory.GroupExtension.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# The obstruction to lifting a homomorphism through a central extension

Let $`1 \to M \to E \to Q \to 1` be a central extension with $`M` abelian and let a homomorphism
$`q` from $`G` to $`Q`. The pullback $`1 \to M \to G \times_Q E \to G \to 1`
({name}`GroupExtension.pullback`) is again central, so it has a class in $`H^2(G, M)` for the
trivial action of $`G` on $`M`: the class of the factor set of any normalized section
({name}`TauCeti.GroupExtension.cohomologyClass_factorSet_eq`). This is
{forward}`GroupExtension.liftObstruction` applied to $`S`, $`hS` and $`q`. It vanishes exactly when
the pullback splits, that is, exactly when $`q` lifts to a homomorphism from $`G` to $`E`
({forward}`GroupExtension.liftObstruction_eq_zero_iff`). Two lifts then differ by a unique
homomorphism from $`G` to $`M`, by centrality
({forward}`GroupExtension.existsUnique_monoidHom_of_lifts`).

## Main definitions

* {forward}`GroupExtension.liftObstruction` applied to $`S`, $`hS` and $`q`: the class in
  $`H^2(G, M)` of the pullback of the central extension $`S` along $`q`.

## Main results

* {forward}`GroupExtension.liftObstruction_eq_cohomologyClass_factorSet`: the class may be read off
  any normalized section of the pullback.
* {forward}`GroupExtension.liftObstruction_eq_zero_iff`: *the class vanishes exactly when $`q`
  lifts.*
* {forward}`GroupExtension.existsUnique_monoidHom_of_lifts`: two lifts differ by a unique
  homomorphism to the kernel.
* {forward}`GroupExtension.liftObstruction_comp`: *naturality of the class under pullback.*
-/

public section

namespace GroupExtension

open groupCohomology TauCeti TauCeti.GroupExtension

attribute [local instance] trivialMulDistribMulAction

section Lifts

variable {M E Q G : Type*} [Group M] [Group E] [Group Q] [Group G]
  (S : GroupExtension M E Q) (hS : S.inl.range ≤ Subgroup.center E) (q : G →* Q)

include hS

/-- The pullback of a central extension induces the trivial action of {lean}`G` on the kernel. -/
theorem inducesAction_pullback :
    InducesAction (S.pullback q) :=
  (inducesAction_iff_smul_eq_self (S.range_pullback_inl_le_center q hS)).2 fun _ _ => rfl

/-- *Two lifts differ by a unique homomorphism to the kernel.* If {lean}`ℓ₁` and {lean}`ℓ₂` both
lift {lean}`q` through the central extension {lean}`S`, there is exactly one homomorphism $`\chi` :
{lean}`G →* M` with $`\ell_2(g) = \operatorname{inl}(\chi(g)) \cdot \ell_1(g)` for all $`g`. -/
theorem existsUnique_monoidHom_of_lifts {ℓ₁ ℓ₂ : G →* E} (h₁ : S.rightHom.comp ℓ₁ = q)
    (h₂ : S.rightHom.comp ℓ₂ = q) :
    ∃! χ : G →* M, ∀ g, ℓ₂ g = S.inl (χ g) * ℓ₁ g :=
  MonoidHom.existsUnique_eq_mul_of_comp_eq S.inl_injective hS S.range_inl_eq_ker_rightHom.symm
    (h₁.trans h₂.symm)

end Lifts

section Obstruction

variable {M G : Type} {E Q : Type*} [CommGroup M] [Group E] [Group Q] [Group G]
  (S : GroupExtension M E Q) (hS : S.inl.range ≤ Subgroup.center E) (q : G →* Q)

include hS

/-- *The obstruction to lifting {lean}`q : G →* Q` through the central extension {lean}`S`*: the
class in $`H^2(G, M)` (trivial action) of the pullback of {lean}`S` along {lean}`q`, read off the
factor set of a normalized section of the pullback. By
{forward}`GroupExtension.liftObstruction_eq_cohomologyClass_factorSet` any normalized section gives
the same class. -/
noncomputable def liftObstruction : H2 (Rep.ofMulDistribMulAction G M) :=
  (factorSet (normalizeSection (S.pullback q).surjInvRightHom) (normalizeSection_one _)
    (S.inducesAction_pullback hS q)).cohomologyClass

/-- The obstruction is the class of the factor set of any normalized section of the pullback. -/
theorem liftObstruction_eq_cohomologyClass_factorSet (σ : (S.pullback q).Section) (hσ : σ 1 = 1) :
    S.liftObstruction hS q =
      (factorSet σ hσ (S.inducesAction_pullback hS q)).cohomologyClass :=
  cohomologyClass_factorSet_eq _ _ _ _ _

/-- *The obstruction vanishes exactly when {lean}`q` lifts through {lean}`S`.* -/
theorem liftObstruction_eq_zero_iff :
    S.liftObstruction hS q = 0 ↔ ∃ ℓ : G →* E, S.rightHom.comp ℓ = q := by
  -- The class vanishes exactly when the pullback splits, and its splittings are the lifts of `q`.
  rw [← S.nonempty_splitting_pullback_iff q, liftObstruction,
    ← FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero]
  exact (factorSetToGroupExtensionEquiv _ (normalizeSection_one _)
    (S.inducesAction_pullback hS q)).nonempty_splitting_iff

end Obstruction

section Naturality

variable {M G G' : Type} {E Q : Type*} [CommGroup M] [Group E] [Group Q] [Group G] [Group G']
  (S : GroupExtension M E Q) (q : G →* Q) (f : G' →* G)

variable (hS : S.inl.range ≤ Subgroup.center E)

include hS

/-- The factor set of {name}`GroupExtension.pullbackSectionComap` is the factor set of the
original section, read along {lean}`f`. -/
theorem factorSet_pullbackSectionComap (σ : (S.pullback q).Section) (hσ : σ 1 = 1)
    (p : G' × G') :
    factorSet (S.pullbackSectionComap q f σ) (S.pullbackSectionComap_apply_one q f hσ)
        (S.inducesAction_pullback hS (q.comp f)) p =
      factorSet σ hσ (S.inducesAction_pullback hS q) (f p.1, f p.2) := by
  obtain ⟨a, b⟩ := p
  have h₁ := congrArg (S.pullbackSnd (q.comp f)) (inl_factorSet (S.pullbackSectionComap q f σ)
    (S.pullbackSectionComap_apply_one q f hσ) (S.inducesAction_pullback hS (q.comp f)) a b)
  have h₂ := congrArg (S.pullbackSnd q) (inl_factorSet σ hσ (S.inducesAction_pullback hS q)
    (f a) (f b))
  rw [← MonoidHom.comp_apply, pullbackSnd_comp_inl] at h₁ h₂
  apply S.inl_injective
  rw [h₁, h₂]
  simp only [map_mul, map_inv, pullbackSnd_apply, coe_pullbackSectionComap_apply]

/-- *Naturality of the lifting obstruction under pullback*: the obstruction to lifting
{lean}`q.comp f` through {lean}`S` is the image of the obstruction to lifting {lean}`q` under the
map $`H^2(G, M) \to H^2(G', M)` induced by {lean}`f` and the identity of {lean}`M`
({name}`TauCeti.Rep.resOfMulDistribMulActionHom`). -/
theorem liftObstruction_comp :
    S.liftObstruction hS (q.comp f) =
      groupCohomology.map f (Rep.resOfMulDistribMulActionHom f fun _ _ => rfl) 2
        (S.liftObstruction hS q) := by
  set σ := normalizeSection (S.pullback q).surjInvRightHom
  have hσ : σ 1 = 1 := normalizeSection_one _
  rw [S.liftObstruction_eq_cohomologyClass_factorSet hS (q.comp f) _
      (S.pullbackSectionComap_apply_one q f hσ),
    S.liftObstruction_eq_cohomologyClass_factorSet hS q σ hσ,
    ← FactorSet.cohomologyClass_comap]
  congr 1
  ext p
  rw [FactorSet.comap_apply]
  exact S.factorSet_pullbackSectionComap q f hS σ hσ p

end Naturality

end GroupExtension
