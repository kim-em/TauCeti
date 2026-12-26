/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of the completed group algebra

A continuous group homomorphism $`f` from $`\Gamma` to $`\Delta` induces an $`R`-algebra
homomorphism
{forward (full := TauCeti.completedGroupAlgebra.map)}`completedGroupAlgebra.map` from
$`R[[\Gamma]]` to $`R[[\Delta]]` between the completed group algebras.
At the level $`V` of $`R[[\Delta]]` it is the map
$`R[\Gamma / f^{-1}(V)] \to R[\Delta / V]` induced by $`f` on the quotients, applied to the level
$`f^{-1}(V)` of $`R[[\Gamma]]`
({forward (full := TauCeti.completedGroupAlgebra.proj_map)}`proj_map`); the same description holds
at every level $`U \le f^{-1}(V)` of $`R[[\Gamma]]`
({forward (full := TauCeti.completedGroupAlgebra.proj_map_of_le)}`proj_map_of_le`), which is how the
levels of a composite are compared. The map sends group elements to group elements
({forward (full := TauCeti.completedGroupAlgebra.map_of)}`map_of`) and satisfies the two functor
laws {forward (full := TauCeti.completedGroupAlgebra.map_id)}`map_id` and
{forward (full := TauCeti.completedGroupAlgebra.map_comp)}`map_comp`. A topological isomorphism $`e`
from $`\Gamma` to $`\Delta` therefore induces an isomorphism of $`R`-algebras
{forward (full := TauCeti.completedGroupAlgebra.domCongr)}`completedGroupAlgebra.domCongr` from
$`R[[\Gamma]]` to $`R[[\Delta]]`.

When the open normal quotients of $`\Gamma` are finite,
{forward (full := TauCeti.completedGroupAlgebra.map)}`map` is continuous for the inverse-limit
topologies ({forward (full := TauCeti.completedGroupAlgebra.continuous_map)}`continuous_map`). When
moreover the coefficient ring is compact Hausdorff and $`f` is surjective,
{forward (full := TauCeti.completedGroupAlgebra.map)}`map` is surjective
({forward (full := TauCeti.completedGroupAlgebra.map_surjective)}`map_surjective`); the compactness
is what lets the levelwise preimages be assembled into one element. For $`R = \mathbb{Z}_p` and
profinite $`\Gamma`, $`\Delta` these hypotheses are all instances, so a continuous surjection of
profinite groups induces a surjection of Iwasawa algebras.

## Main definitions

* {forward}`TauCeti.completedGroupAlgebra.map` applied to $`R`, $`f` and $`hf`: the $`R`-algebra
  homomorphism from $`R[[\Gamma]]` to $`R[[\Delta]]` induced by a continuous homomorphism $`f` from
  $`\Gamma` to $`\Delta`.
* {forward}`TauCeti.completedGroupAlgebra.algebraOfLeCenter` applied to $`R` and $`hc`: the
  $`R[[P]]`-algebra structure of $`R[[\Gamma]]` for a commutative subgroup $`P` contained in the
  centre of $`\Gamma`.
* {forward}`TauCeti.completedGroupAlgebra.domCongr` applied to $`R` and $`e`: the $`R`-algebra
  isomorphism from $`R[[\Gamma]]` to $`R[[\Delta]]` induced by a topological isomorphism $`e` from
  $`\Gamma` to $`\Delta`.

## Main results

* {forward}`TauCeti.completedGroupAlgebra.proj_map`,
  {forward}`TauCeti.completedGroupAlgebra.proj_map_of_le`: the levelwise description of
  {forward (full := TauCeti.completedGroupAlgebra.map)}`map`;
  {forward}`TauCeti.completedGroupAlgebra.mapDomain_map_proj_of_le` is the compatibility between the
  levels of $`R[[\Gamma]]` behind it.
* {forward}`TauCeti.completedGroupAlgebra.proj_map_eq_zero_iff`: the level $`V` of
  {forward}`TauCeti.completedGroupAlgebra.map` applied to $`R`, $`f`, $`hf` and $`x` vanishes
  exactly when the level $`f^{-1}(V)` of $`x` does.
* {forward}`TauCeti.completedGroupAlgebra.map_of`:
  {forward (full := TauCeti.completedGroupAlgebra.map)}`map` sends the group element $`\gamma` to
  the group element $`f \gamma`.
* {forward}`TauCeti.completedGroupAlgebra.map_id`,
  {forward}`TauCeti.completedGroupAlgebra.map_comp`: the functor laws.
* {forward}`TauCeti.completedGroupAlgebra.map_apply_of_forall_eq_one`: a trivial homomorphism
  induces the augmentation followed by the scalars.
* {forward}`TauCeti.completedGroupAlgebra.range_map_le_center`: the completed group algebra of a
  central subgroup is central.
* {forward}`TauCeti.completedGroupAlgebra.algebraMap_algebraOfLeCenter`: under
  {forward (full := TauCeti.completedGroupAlgebra.algebraOfLeCenter)}`algebraOfLeCenter`, an element
  of $`R[[P]]` acts through the map induced by the inclusion.
* {forward}`TauCeti.completedGroupAlgebra.continuous_map`:
  {forward (full := TauCeti.completedGroupAlgebra.map)}`map` is continuous when the open normal
  quotients of $`\Gamma` are finite.
* {forward}`TauCeti.completedGroupAlgebra.map_surjective`:
  {forward (full := TauCeti.completedGroupAlgebra.map)}`map` is surjective when $`f` is, for a
  compact Hausdorff coefficient ring.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 5.3.
* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), Section 1.5.
-/

public section

namespace TauCeti

universe u v w

variable (R : Type u) [CommRing R] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  {Δ : Type w} [Group Δ] [TopologicalSpace Δ]

namespace completedGroupAlgebra

variable (f : Γ →* Δ) (hf : Continuous f)

omit [TopologicalSpace Δ] in
/-- The image of the projection of {lean}`x` at the level {lean}`U'` of $`R[[\Gamma]]` under the map
$`R[\Gamma / U'] \to R[\Delta / V]` induced by {lean}`f` can be read from any level $`U \le U'`: it
is the image of the projection of {lean}`x` at {lean}`U` under the map
$`R[\Gamma / U] \to R[\Delta / V]` induced by {lean}`f`. This is the compatibility between the
levels of $`R[[\Gamma]]` that the levelwise description of {forward}`map` rests on. -/
theorem mapDomain_map_proj_of_le {U U' : OpenNormalSubgroup Γ} (hUU' : U ≤ U') (V : Subgroup Δ)
    [V.Normal] (h : U'.toSubgroup ≤ V.comap f) (x : completedGroupAlgebra R Γ) :
    MonoidAlgebra.mapDomain (QuotientGroup.map U'.toSubgroup V f h) (proj R Γ U' x) =
      MonoidAlgebra.mapDomain (QuotientGroup.map U.toSubgroup V f fun _ hg ↦ h (hUU' hg))
        (proj R Γ U x) := by
  rw [← mapDomain_mapOfLE_proj hUU', MonoidAlgebra.mapDomain_mapDomain, ← MonoidHom.coe_comp,
    QuotientGroup.map_comp_mapOfLE]

/-- The {lean}`R`-algebra homomorphism from $`R[[\Gamma]]` to $`R[[\Delta]]` induced by a continuous
group homomorphism {lean}`f : Γ →* Δ`: at the level $`V` of $`R[[\Delta]]` it applies the map
$`R[\Gamma / f^{-1}(V)] \to R[\Delta / V]` induced by {lean}`f` to the level $`f^{-1}(V)` of
$`R[[\Gamma]]` ({forward}`proj_map`). It sends group elements to group elements ({forward}`map_of`)
and satisfies the functor laws {forward}`map_id` and {forward}`map_comp`. -/
noncomputable def map : completedGroupAlgebra R Γ →ₐ[R] completedGroupAlgebra R Δ :=
  lift R Δ
    (fun V ↦ (MonoidAlgebra.mapDomainAlgHom R R (QuotientGroup.map (V.comap f hf).toSubgroup
      V.toSubgroup f (V.toSubgroup_comap f hf).le)).comp (proj R Γ (V.comap f hf)))
    fun V W hVW x ↦ by
      have h : V.comap f hf ≤ W.comap f hf := fun _ hg ↦
        OpenNormalSubgroup.mem_comap.mpr (hVW (OpenNormalSubgroup.mem_comap.mp hg))
      simp only [AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply]
      rw [MonoidAlgebra.mapDomain_mapDomain, ← MonoidHom.coe_comp, QuotientGroup.mapOfLE_comp_map,
        mapDomain_map_proj_of_le R f h]

/-- The projection of {lean}`map R f hf x` at the level {lean}`V` of $`R[[\Delta]]` is the image of
the projection of {lean}`x` at the level $`f^{-1}(V)` of $`R[[\Gamma]]` under the map induced by
{lean}`f` on the quotients. -/
@[simp]
theorem proj_map (V : OpenNormalSubgroup Δ) (x : completedGroupAlgebra R Γ) :
    proj R Δ V (map R f hf x) =
      MonoidAlgebra.mapDomain (QuotientGroup.map (V.comap f hf).toSubgroup V.toSubgroup f
        (V.toSubgroup_comap f hf).le) (proj R Γ (V.comap f hf) x) := by
  rw [map, proj_lift, AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply]

/-- The composite of {lean}`map R f hf` with the projection at the level {lean}`V` of $`R[[\Delta]]`
is the projection at the level $`f^{-1}(V)` of $`R[[\Gamma]]` followed by the map induced by
{lean}`f` on the quotients. -/
@[simp]
theorem proj_comp_map (V : OpenNormalSubgroup Δ) :
    (proj R Δ V).comp (map R f hf) =
      (MonoidAlgebra.mapDomainAlgHom R R (QuotientGroup.map (V.comap f hf).toSubgroup V.toSubgroup
        f (V.toSubgroup_comap f hf).le)).comp (proj R Γ (V.comap f hf)) := by
  rw [map, proj_comp_lift]

/-- The projection of {lean}`map R f hf x` at the level {lean}`V` of $`R[[\Delta]]` can be read from
any level {lean}`U` of $`R[[\Gamma]]` that {lean}`f` maps into {lean}`V`: it is the image of the
projection of {lean}`x` at {lean}`U` under the map $`R[\Gamma / U] \to R[\Delta / V]` induced by
{lean}`f`. -/
theorem proj_map_of_le (U : OpenNormalSubgroup Γ) (V : OpenNormalSubgroup Δ)
    (h : U.toSubgroup ≤ V.toSubgroup.comap f) (x : completedGroupAlgebra R Γ) :
    proj R Δ V (map R f hf x) =
      MonoidAlgebra.mapDomain (QuotientGroup.map U.toSubgroup V.toSubgroup f h) (proj R Γ U x) := by
  have hU : U ≤ V.comap f hf := fun _ hg ↦ OpenNormalSubgroup.mem_comap.mpr (h hg)
  rw [proj_map, mapDomain_map_proj_of_le R f hU]

/-- The projection of {lean}`map R f hf x` at the level {lean}`V` of $`R[[\Delta]]` vanishes exactly
when the projection of {lean}`x` at the level $`f^{-1}(V)` of $`R[[\Gamma]]` does: the map
$`R[\Gamma / f^{-1}(V)] \to R[\Delta / V]` induced by {lean}`f` is injective. -/
theorem proj_map_eq_zero_iff (V : OpenNormalSubgroup Δ) (x : completedGroupAlgebra R Γ) :
    proj R Δ V (map R f hf x) = 0 ↔ proj R Γ (V.comap f hf) x = 0 := by
  rw [proj_map]
  exact (MonoidAlgebra.mapDomain_injective
    ((_root_.QuotientGroup.map_injective_iff _ V.toSubgroup f _).mpr
      (V.toSubgroup_comap f hf).ge)).eq_iff'
      (MonoidAlgebra.mapDomain_zero (R := R) _)

/-- The induced map sends the group element {lean}`γ` to the group element {lean}`f γ`. -/
@[simp]
theorem map_of (γ : Γ) : map R f hf (of R Γ γ) = of R Δ (f γ) :=
  ext fun V ↦ by
    rw [proj_map, proj_of, proj_of, MonoidAlgebra.mapDomain_single, QuotientGroup.map_mk]

/-- *A trivial homomorphism induces the augmentation.* If {lean}`f` sends every element of {lean}`Γ`
to $`1`, the induced map sends {lean}`x` to the scalar {lean}`augmentation R Γ x`. -/
theorem map_apply_of_forall_eq_one (h : ∀ γ, f γ = 1) (x : completedGroupAlgebra R Γ) :
    map R f hf x = algebraMap R (completedGroupAlgebra R Δ) (augmentation R Γ x) := by
  refine ext fun V ↦ ?_
  have hle : (⊤ : OpenNormalSubgroup Γ).toSubgroup ≤ V.toSubgroup.comap f := fun γ _ ↦ by
    simp [h γ]
  rw [proj_map_of_le R f hf ⊤ V hle, AlgHom.commutes, ← augmentation_proj ⊤ x]
  -- Every element of `Γ ⧸ Γ` is sent to `1`, so the image is the coefficient sum at `1`.
  induction proj R Γ ⊤ x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, ha, hb, map_add, map_add]
  | single g r =>
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    simp [h γ]

/-- The map induced by the identity is the identity. -/
@[simp]
theorem map_id : map R (MonoidHom.id Γ) continuous_id = AlgHom.id R (completedGroupAlgebra R Γ) :=
  algHom_ext fun U ↦ AlgHom.ext fun x ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
      proj_map_of_le R _ _ U U (Subgroup.comap_id U.toSubgroup).ge]
    simp

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem map_comp {E : Type*} [Group E] [TopologicalSpace E] (g : Δ →* E) (hg : Continuous g) :
    map R (g.comp f) (hg.comp hf) = (map R g hg).comp (map R f hf) :=
  algHom_ext fun W ↦ AlgHom.ext fun x ↦ by
    have h : ((W.comap g hg).comap f hf).toSubgroup ≤ W.toSubgroup.comap (g.comp f) := by
      rw [OpenNormalSubgroup.toSubgroup_comap, OpenNormalSubgroup.toSubgroup_comap,
        Subgroup.comap_comap]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, proj_map_of_le R _ _ _ W h,
      proj_map, proj_map, MonoidAlgebra.mapDomain_mapDomain, ← MonoidHom.coe_comp]
    congr 2
    exact (QuotientGroup.map_comp_map _ _ _ f g _ _ h).symm

/-- *The completed group algebra of a central subgroup is central.* If {lean}`f` takes values in the
centre of {lean}`Δ`, the image of $`R[[\Gamma]]` lies in the centre of $`R[[\Delta]]`: at every
level $`V` the map $`R[\Gamma / f^{-1}(V)] \to R[\Delta / V]` lands in the group algebra of a
central subgroup of $`\Delta / V`. -/
theorem range_map_le_center (hc : f.range ≤ Subgroup.center Δ) :
    (map R f hf).range ≤ Subalgebra.center R (completedGroupAlgebra R Δ) := by
  intro z hz
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp hz
  refine Subalgebra.mem_center_iff.mpr fun y ↦ ext fun V ↦ ?_
  rw [map_mul, map_mul, proj_map]
  refine (MonoidAlgebra.mapDomain_commute (fun q n ↦ ?_) _ _).eq.symm
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective n
  rw [QuotientGroup.map_mk]
  have h : Commute (f γ) g := (Subgroup.mem_center_iff.mp (hc ⟨γ, rfl⟩) g).symm
  exact h.map (QuotientGroup.mk' V.toSubgroup)

/-- *The $`R[[P]]`-algebra structure of $`R[[\Gamma]]`* for a commutative subgroup {lean}`P`
contained in the centre of {lean}`Γ`: scalars act through the map $`R[[P]] \to R[[\Gamma]]` induced
by the inclusion, whose image is central. It is not an instance, since it depends on the hypothesis
{lean}`hc`. -/
noncomputable abbrev algebraOfLeCenter {P : Subgroup Γ} [IsMulCommutative P]
    (hc : P ≤ Subgroup.center Γ) :
    Algebra (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) :=
  (map R P.subtype P.continuous_subtype).toRingHom.toAlgebra' fun c x ↦
    (Subalgebra.mem_center_iff.mp (range_map_le_center R P.subtype P.continuous_subtype
      (by rw [Subgroup.range_subtype]; exact hc) ⟨c, rfl⟩) x).symm

variable {R} in
/-- Under {name}`algebraOfLeCenter`, an element of $`R[[P]]` acts through the map induced by the
inclusion $`P \to \Gamma`. -/
@[simp]
theorem algebraMap_algebraOfLeCenter {P : Subgroup Γ} [IsMulCommutative P]
    (hc : P ≤ Subgroup.center Γ) (c : completedGroupAlgebra R P) :
    letI := algebraOfLeCenter R hc
    algebraMap (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) c =
      map R P.subtype P.continuous_subtype c :=
  rfl

/-- The {lean}`R`-algebra isomorphism from $`R[[\Gamma]]` to $`R[[\Delta]]` induced by a topological
isomorphism {lean}`e : Γ ≃ₜ* Δ`; its underlying map is
{lean}`map R (e : Γ →* Δ) (map_continuous e)`, and its inverse is induced by {lean}`e.symm`. -/
noncomputable def domCongr (e : Γ ≃ₜ* Δ) :
    completedGroupAlgebra R Γ ≃ₐ[R] completedGroupAlgebra R Δ :=
  AlgEquiv.ofAlgHom (map R (e : Γ →* Δ) (map_continuous e))
    (map R (e.symm : Δ →* Γ) (map_continuous e.symm))
    ((map_comp R (e.symm : Δ →* Γ) (map_continuous e.symm) (e : Γ →* Δ)
      (map_continuous e)).symm.trans <| by
      convert map_id R using 2
      exact MonoidHom.ext fun x ↦ by simp)
    ((map_comp R (e : Γ →* Δ) (map_continuous e) (e.symm : Δ →* Γ)
      (map_continuous e.symm)).symm.trans <| by
      convert map_id R using 2
      exact MonoidHom.ext fun x ↦ by simp)

@[simp]
theorem coe_domCongr (e : Γ ≃ₜ* Δ) :
    ⇑(domCongr R e) = map R (e : Γ →* Δ) (map_continuous e) :=
  (rfl)

@[simp]
theorem domCongr_symm (e : Γ ≃ₜ* Δ) : (domCongr R e).symm = domCongr R e.symm :=
  (rfl)

/-- The isomorphism induced by {lean}`e` sends the group element {lean}`γ` to the group element
{lean}`e γ`. -/
@[simp]
theorem domCongr_of (e : Γ ≃ₜ* Δ) (γ : Γ) : domCongr R e (of R Γ γ) = of R Δ (e γ) :=
  map_of R (e : Γ →* Δ) (map_continuous e) γ

section TopologicalSpace

variable [TopologicalSpace R] [ContinuousAdd R]
  [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)]

/-- When the open normal quotients of {lean}`Γ` are finite, the induced map between the completed
group algebras is continuous for the inverse-limit topologies. -/
theorem continuous_map : Continuous (map R f hf) := by
  classical
  refine continuous_iff.mpr fun V g ↦ ?_
  let _ := Fintype.ofFinite (Γ ⧸ (V.comap f hf).toSubgroup)
  simp only [proj_map, MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_fintype,
    sum_apply, Finsupp.single_apply]
  exact continuous_finsetSum _ fun h _ ↦ by
    split_ifs
    · exact continuous_coeff_proj R Γ _ h
    · exact continuous_const

/-- When the open normal quotients of {lean}`Γ` are finite and the coefficient ring is compact
Hausdorff, the map induced by a continuous surjection {lean}`f : Γ →* Δ` between the completed group
algebras is surjective. For $`R = \mathbb{Z}_p` and profinite {lean}`Γ` all the hypotheses on
{lean}`R` and {lean}`Γ` are instances. -/
theorem map_surjective [T2Space R] [CompactSpace R] (hs : Function.Surjective f) :
    Function.Surjective (map R f hf) := by
  refine surjective_of_isClosed_of_exists_proj_eq (fun y V ↦ ?_) (fun y V ↦ ?_)
  · have : {x | proj R Δ V (map R f hf x) = proj R Δ V y} =
        ⋂ g, {x | (proj R Δ V (map R f hf x)).coeff g = (proj R Δ V y).coeff g} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, ← MonoidAlgebra.coeff_inj, Finsupp.ext_iff]
    rw [this]
    exact isClosed_iInter fun g ↦
      isClosed_eq ((continuous_coeff_proj R Δ V g).comp (continuous_map R f hf)) continuous_const
  · -- The level `V` is reached from the level `f⁻¹(V)`.
    obtain ⟨z, hz⟩ := MonoidAlgebra.mapDomain_surjective
      (QuotientGroup.map_surjective_of_surjective (V.comap f hf).toSubgroup V.toSubgroup f
        (QuotientGroup.mk_surjective.comp hs) (V.toSubgroup_comap f hf).le) (proj R Δ V y)
    obtain ⟨x, rfl⟩ := proj_surjective R Γ (V.comap f hf) z
    exact ⟨x, by rw [proj_map, hz]⟩

end TopologicalSpace

end completedGroupAlgebra

end TauCeti
