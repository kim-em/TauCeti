/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Conservative
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FieldSheaf
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.CategoryTheory.Galois.Sheaf
public import TauCeti.CategoryTheory.Sites.JointlySurjective
import scripts.DocRoles

set_option doc.verso true

/-!
# Étale sheaves on a field as continuous discrete Galois sets

Let $`K` be a field with separable closure $`\Omega`. Étale sheaves on $`\operatorname{Spec} K` are
sheaves on finite étale $`K`-schemes ({name}`TauCeti.FiniteEtaleScheme.fieldSheafEquiv`), and Galois
theory transports their topology to the topology {name}`TauCeti.FiniteEtaleScheme.galoisTopology`
on finite continuous $`\operatorname{Gal}(\Omega/K)`-sets. This file shows that this topology is
the jointly surjective topology {name}`ContAction.jointlySurjectiveTopology` for
$`\operatorname{Gal}(\Omega/K)` ({forward}`TauCeti.FiniteEtaleScheme.galoisTopology_eq`), so
that étale sheaves on $`\operatorname{Spec} K` are sheaves for the jointly surjective topology
({forward}`TauCeti.FiniteEtaleScheme.jointlySurjectiveSheafEquiv`). It then composes with
{name}`ContAction.sheafEquiv`, which identifies sheaves of sets for the jointly surjective topology
with $`\operatorname{Gal}(\Omega/K)`-sets whose stabilizers are open. The result,
{forward}`TauCeti.VanishingCycles.fieldSheavesEquiv`, identifies étale sheaves of sets on
$`\operatorname{Spec} K` with continuous discrete $`\operatorname{Gal}(\Omega/K)`-sets.

The comparison of topologies goes through geometric fibres. Over a connected base, a family of
morphisms of finite étale schemes is jointly surjective exactly when it is jointly surjective on a
geometric fibre ({name}`TauCeti.FiniteEtaleScheme.iUnion_range_eq_univ_iff`, from
{module}`TauCeti.AlgebraicGeometry.FiniteEtale.Conservative`). At the geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K`, the geometric fibre is the
underlying set of the finite Galois set attached by
{name}`TauCeti.FiniteEtaleScheme.galoisEquivalence`
({name}`TauCeti.FiniteEtaleScheme.fiberIsoFiniteEtaleFiber`).

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.jointlySurjectiveSheafEquiv`: étale sheaves on
  $`\operatorname{Spec} K` with values in $`A` are sheaves on finite continuous
  $`\operatorname{Gal}(\Omega/K)`-sets for the jointly surjective topology.
* {forward}`TauCeti.VanishingCycles.fieldSheavesEquiv`: étale sheaves of sets on
  $`\operatorname{Spec} K` are continuous discrete $`\operatorname{Gal}(\Omega/K)`-sets.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.galoisTopology_eq`: the topology
  $`\operatorname{galoisTopology}(K, \Omega)` is the jointly surjective topology.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, _SGA 4_, Exposé VIII, §2.
* The Stacks Project, Tag 03QQ.
-/

public section

open CategoryTheory Limits AlgebraicGeometry FintypeCatDiscrete

universe v u

namespace TauCeti.FiniteEtaleScheme

variable (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [IsGalois K Ω]

/-- The geometric fibre at $`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` of
the finite étale {lean}`K`-scheme of a finite continuous $`\operatorname{Gal}(\Omega/K)`-set is its
underlying set. -/
private noncomputable def inverseCompFiberIso :
    (galoisEquivalence K Ω).inverse ⋙ fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⋙
      FintypeCat.incl ≅ ContAction.fiberFunctor Gal(Ω/K) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (fiberIsoFiniteEtaleFiber K Ω ≪≫
      eqToIso (by rw [galoisEquivalence_functor, Functor.assoc, galoisFiber_comp_forget₂]) :
        _ ≅ (galoisEquivalence K Ω).functor ⋙ forget₂ _ FintypeCat) _ ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (galoisEquivalence K Ω).counitIso _ ≪≫ Functor.leftUnitor _

/-- *The Galois topology is the jointly surjective topology.* A family of morphisms of finite
continuous $`\operatorname{Gal}(\Omega/K)`-sets covers for {lean}`galoisTopology K Ω` exactly when
it is jointly surjective on underlying sets. -/
theorem galoisTopology_eq :
    galoisTopology K Ω = ContAction.jointlySurjectiveTopology Gal(Ω/K) := by
  ext X R
  obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
  rw [ofArrows_mem_galoisTopology_iff, ContAction.ofArrows_mem_jointlySurjectiveTopology_iff,
    iUnion_range_eq_univ_iff (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))]
  exact (inverseCompFiberIso K Ω).forall_exists_mem_range_map_iff _

instance isDenseSubsite_inverse_galoisEquivalence :
    (galoisEquivalence K Ω).inverse.IsDenseSubsite
      (ContAction.jointlySurjectiveTopology Gal(Ω/K)) (fieldTopology K) :=
  galoisTopology_eq K Ω ▸ inferInstance

variable (A : Type v) [Category.{u} A] [HasLimitsOfSize.{u, u} A]

/-- *Étale sheaves on a field are sheaves for the jointly surjective topology.* For a separable
closure {lean}`Ω` of {lean}`K`, étale sheaves on $`\operatorname{Spec} K` with values in {lean}`A`
are sheaves on finite continuous $`\operatorname{Gal}(\Omega/K)`-sets for the jointly surjective
topology. -/
noncomputable def jointlySurjectiveSheafEquiv :
    Sheaf (Scheme.smallEtaleTopology (Spec (.of K))) A ≌
      Sheaf (ContAction.jointlySurjectiveTopology Gal(Ω/K)) A :=
  (fieldSheafEquiv K A).trans ((galoisEquivalence K Ω).sheafCongr (fieldTopology K)
    (ContAction.jointlySurjectiveTopology Gal(Ω/K)) A)

/-- The functor of {lean}`jointlySurjectiveSheafEquiv K Ω A` restricts a sheaf to finite étale
{lean}`K`-schemes and transports it along {lean}`galoisEquivalence K Ω`. -/
@[simp] theorem jointlySurjectiveSheafEquiv_functor :
    (jointlySurjectiveSheafEquiv K Ω A).functor = (fieldSheafEquiv K A).functor ⋙
      ((galoisEquivalence K Ω).sheafCongr (fieldTopology K)
        (ContAction.jointlySurjectiveTopology Gal(Ω/K)) A).functor :=
  (rfl)

/-- The underlying presheaf of {lean}`(jointlySurjectiveSheafEquiv K Ω A).functor.obj F` is that of
{lean}`F` restricted to finite étale {lean}`K`-schemes and composed with
{lean}`galoisEquivalence K Ω`: both functors in {name}`jointlySurjectiveSheafEquiv` act on
underlying presheaves by precomposition. -/
theorem jointlySurjectiveSheafEquiv_functor_obj_obj
    (F : Sheaf (Scheme.smallEtaleTopology (Spec (.of K))) A) :
    ((jointlySurjectiveSheafEquiv K Ω A).functor.obj F).obj =
      (galoisEquivalence K Ω).inverse.op ⋙ (toEtale _).op ⋙ F.obj := by
  rw [jointlySurjectiveSheafEquiv_functor, Functor.comp_obj, fieldSheafEquiv_functor]
  rfl

/-- The inverse of {lean}`jointlySurjectiveSheafEquiv K Ω A` transports a sheaf back along
{lean}`galoisEquivalence K Ω` and then inverts the restriction to finite étale {lean}`K`-schemes. -/
@[simp] theorem jointlySurjectiveSheafEquiv_inverse :
    (jointlySurjectiveSheafEquiv K Ω A).inverse =
      ((galoisEquivalence K Ω).sheafCongr (fieldTopology K)
        (ContAction.jointlySurjectiveTopology Gal(Ω/K)) A).inverse ⋙
        (fieldSheafEquiv K A).inverse :=
  (rfl)

end TauCeti.FiniteEtaleScheme

namespace TauCeti.VanishingCycles

open FiniteEtaleScheme

variable (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [IsGalois K Ω]

/-- *Étale sheaves on a field are continuous discrete Galois sets* (SGA 4, Exposé VIII, §2). For a
separable closure {lean}`Ω` of {lean}`K`, étale sheaves of sets on $`\operatorname{Spec} K` are
equivalent to sets with an action of $`\operatorname{Gal}(\Omega/K)` whose stabilizers are open. -/
noncomputable def fieldSheavesEquiv :
    Sheaf (Scheme.smallEtaleTopology (Spec (.of K))) (Type u) ≌ Action.SmoothSet Gal(Ω/K) :=
  (jointlySurjectiveSheafEquiv K Ω (Type u)).trans (ContAction.sheafEquiv Gal(Ω/K))

/-- The functor of {lean}`fieldSheavesEquiv K Ω` restricts an étale sheaf to finite étale
{lean}`K`-schemes, transports it to finite continuous $`\operatorname{Gal}(\Omega/K)`-sets and takes
its stalk at the forgetful point. -/
@[simp] theorem fieldSheavesEquiv_functor :
    (fieldSheavesEquiv K Ω).functor = (jointlySurjectiveSheafEquiv K Ω (Type u)).functor ⋙
      ContAction.fromSheaf Gal(Ω/K) := by
  rw [fieldSheavesEquiv, Equivalence.trans_functor, ContAction.sheafEquiv_functor]

/-- The inverse of {lean}`fieldSheavesEquiv K Ω` sends a continuous discrete
$`\operatorname{Gal}(\Omega/K)`-set to the sheaf of $`\operatorname{Gal}(\Omega/K)`-maps into it and
transports that sheaf to an étale sheaf on $`\operatorname{Spec} K`. -/
@[simp] theorem fieldSheavesEquiv_inverse :
    (fieldSheavesEquiv K Ω).inverse = ContAction.toSheaf Gal(Ω/K) ⋙
      (jointlySurjectiveSheafEquiv K Ω (Type u)).inverse := by
  rw [fieldSheavesEquiv, Equivalence.trans_inverse, ContAction.sheafEquiv_inverse]

end TauCeti.VanishingCycles
