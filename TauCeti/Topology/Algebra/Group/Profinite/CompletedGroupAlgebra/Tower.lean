/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.QuotientTower
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed group algebra along a tower of finite quotients

The completed group algebra $`R[[\Gamma]]` is the inverse limit of the group algebras
$`R[\Gamma / U]` over all open normal subgroups $`U` of $`\Gamma`. When the compact group $`\Gamma`
carries a tower of finite quotients $`q n : \Gamma \to A n` ({name}`TauCeti.FiniteQuotientTower`),
the kernels of the levels are cofinal among the open normal subgroups, so the countably many group
algebras $`R[A n]` already describe $`R[[\Gamma]]`. This file records both directions of that
description.

* Each level gives an $`R`-algebra projection
  $`\operatorname{towerProj}(R, T, n) : R[[\Gamma]] \to R[A n]`, the projection onto
  $`R[\Gamma / \ker q n]` read through the isomorphism $`\Gamma / \ker q n \simeq A n` induced by
  $`q n`. The projections are compatible with the transition maps, the projection onto any
  $`R[\Gamma / U]` factors through a level whose kernel lies in $`U`, and an element of
  $`R[[\Gamma]]`, or an algebra map into it, is determined by its tower projections.
* A family of coefficients $`c n`, a finitely supported function from $`A n` to $`R`, compatible
  with the transition maps is the family of tower projections of an element
  {forward}`TauCeti.completedGroupAlgebra.towerMk` applied to $`T`, $`c` and $`hc` of
  $`R[[\Gamma]]`.
* A family of $`R`-algebra maps $`f n : B \to R[A n]`, compatible with the transition maps,
  assembles into an $`R`-algebra map $`\operatorname{towerLift}(T, f, hf) : B \to R[[\Gamma]]` whose
  tower projections are the $`f n`.

This is the form in which coordinates on $`R[[\Gamma]]` are usually built: for
$`\Gamma = \mathbb{Z}_p` with its congruence tower, a compatible family of maps into the group
algebras $`R[\mathbb{Z}/p^n]` is a map into the Iwasawa algebra $`R[[\mathbb{Z}_p]]`.

## Main definitions

* {forward}`TauCeti.completedGroupAlgebra.towerProj` $`R` $`T` $`n`: the projection
  $`R[[\Gamma]] \to R[A n]` (an $`R`-algebra map) onto the $`n`-th level of the tower $`T`.
* {forward}`TauCeti.completedGroupAlgebra.towerMk` $`T` $`c` $`hc`: the element of $`R[[\Gamma]]`
  with tower projections given by a compatible family of coefficients $`c`.
* {forward}`TauCeti.completedGroupAlgebra.towerLift` $`T` $`f` $`hf`: the $`R`-algebra map into
  $`R[[\Gamma]]` assembled from a compatible family $`f n : B \to R[A n]` ($`R`-algebra maps).

## Main results

* {forward}`TauCeti.completedGroupAlgebra.towerProj_of`: a group element projects to its image at
  the level.
* {forward}`TauCeti.completedGroupAlgebra.mapDomain_t_towerProj`: the projections are compatible
  with the transition maps.
* {forward}`TauCeti.completedGroupAlgebra.proj_eq_mapDomain_towerProj`: the projection onto
  $`R[\Gamma / U]` factors through any level whose kernel lies in $`U`.
* {forward}`TauCeti.completedGroupAlgebra.continuous_towerProj`: each finite-level projection is
  continuous from the inverse-limit topology to the module topology.
* {forward}`TauCeti.completedGroupAlgebra.continuous_iff_towerProj`: for compact $`\Gamma` and a
  topological coefficient ring, continuity into $`R[[\Gamma]]` can be tested on the tower
  projections.
* {forward}`TauCeti.completedGroupAlgebra.ext_towerProj`,
  {forward}`TauCeti.completedGroupAlgebra.algHom_ext_towerProj`: elements of $`R[[\Gamma]]`, and
  algebra maps into it, are determined by their tower projections.
* {forward}`TauCeti.completedGroupAlgebra.towerProj_towerMk`,
  {forward}`TauCeti.completedGroupAlgebra.proj_towerMk`: the projections of
  {forward}`TauCeti.completedGroupAlgebra.towerMk` applied to $`T`, $`c` and $`hc`.
* {forward}`TauCeti.completedGroupAlgebra.towerProj_towerLift`,
  {forward}`TauCeti.completedGroupAlgebra.proj_towerLift`: the projections of
  {forward}`TauCeti.completedGroupAlgebra.towerLift` applied to $`T`, $`f` and $`hf`.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 5.3, for completed group algebras as
  inverse limits over a cofinal system of open normal subgroups.
-/

public section

open MonoidAlgebra

namespace TauCeti.completedGroupAlgebra

variable (R : Type*) [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {A : ℕ → Type*}
  [∀ n, Group (A n)] [∀ n, TopologicalSpace (A n)] [∀ n, DiscreteTopology (A n)]
  (T : FiniteQuotientTower Γ A)

/-- The projection of the completed group algebra onto the group algebra of the {lean}`n`-th level
of a tower of finite quotients: the projection onto $`R[\Gamma / \ker q n]` followed by the
isomorphism $`\Gamma / \ker q n \simeq A n` induced by $`q n`. It sends a group element $`\gamma` to
$`q n \gamma` ({forward}`towerProj_of`). -/
noncomputable def towerProj (n : ℕ) : completedGroupAlgebra R Γ →ₐ[R] MonoidAlgebra R (A n) :=
  (mapDomainAlgHom R R (_root_.QuotientGroup.lift (T.ker n : Subgroup Γ) (T.q n : Γ →* A n)
    (T.toSubgroup_ker n).le)).comp (proj R Γ (T.ker n))

variable {R T}

/-- The projection onto the {lean}`n`-th level of a tower sends a group element to its image at that
level. -/
@[simp]
theorem towerProj_of (n : ℕ) (γ : Γ) :
    towerProj R T n (of R Γ γ) = single (T.q n γ) 1 := by
  simp [towerProj]

/-- *The projection onto a finite quotient factors through a level of the tower.* If the kernel of
the {lean}`n`-th level lies in the open normal subgroup {lean}`U`, the projection onto
$`R[\Gamma / U]` is the projection onto {lean}`R[A n]` followed by the map induced by
$`A n \to \Gamma / U`. -/
theorem proj_eq_mapDomain_towerProj {n : ℕ} {U : OpenNormalSubgroup Γ} (h : T.ker n ≤ U)
    (x : completedGroupAlgebra R Γ) :
    proj R Γ U x = mapDomain (T.toQuotient (U := U.toSubgroup) h) (towerProj R T n x) := by
  rw [towerProj, AlgHom.comp_apply, mapDomainAlgHom_apply, mapDomain_mapDomain,
    ← mapDomain_mapOfLE_proj h]
  congr 1
  funext y
  induction y using _root_.QuotientGroup.induction_on with
  | H g => simp

/-- *The tower projections are compatible with the transition maps*: for $`m \le n`, the projection
onto {lean}`R[A n]` followed by the map induced by {lean}`A n → A m` is the projection onto
{lean}`R[A m]`. -/
@[simp]
theorem mapDomain_t_towerProj {m n : ℕ} (h : m ≤ n) (x : completedGroupAlgebra R Γ) :
    mapDomain (T.t h) (towerProj R T n x) = towerProj R T m x := by
  -- Both sides are recovered from the projection onto `R[Γ ⧸ ker q m]` through the injective map
  -- induced by `A m ≃ Γ ⧸ ker q m`.
  refine mapDomain_injective (T.toQuotient_injective m) ?_
  rw [← proj_eq_mapDomain_towerProj le_rfl, mapDomain_mapDomain,
    proj_eq_mapDomain_towerProj (T.ker_antitone h)]
  congr 1
  funext a
  exact T.toQuotient_t h _ a

/-- *An element of the completed group algebra of a compact group is determined by its tower
projections.* -/
theorem ext_towerProj [CompactSpace Γ] {x y : completedGroupAlgebra R Γ}
    (h : ∀ n, towerProj R T n x = towerProj R T n y) : x = y :=
  ext fun U ↦ by
    obtain ⟨n, hn⟩ := T.exists_ker_le_of_isOpen (U := U.toSubgroup) U.isOpen
    rw [proj_eq_mapDomain_towerProj (U := U) hn, proj_eq_mapDomain_towerProj (U := U) hn, h]

section Topology

variable [TopologicalSpace R]

/-- A tower projection is continuous for the inverse-limit topology and the module topology of the
finite group algebra. -/
theorem continuous_towerProj (n : ℕ) [Finite (A n)] [TopologicalSpace (R[A n])]
    [IsModuleTopology R (R[A n])] : Continuous (towerProj R T n) := by
  let := Fintype.ofFinite (A n)
  have := IsModuleTopology.toContinuousAdd R (R[A n])
  let q := QuotientGroup.lift (T.ker n : Subgroup Γ) (T.q n : Γ →* A n) (T.toSubgroup_ker n).le
  have hq : Function.Surjective q :=
    QuotientGroup.lift_surjective_of_surjective _ _ (T.surjective_q n) (T.toSubgroup_ker n).le
  have hi : Function.Injective q :=
    (QuotientGroup.injective_lift_iff _ _ _).mpr (T.toSubgroup_ker n)
  have hc (g : A n) : Continuous fun x ↦ (towerProj R T n x).coeff g := by
    obtain ⟨a, ha⟩ := hq g
    -- At its defining quotient, a tower projection just reindexes the coefficients.
    simp only [← ha, towerProj, AlgHom.comp_apply, mapDomainAlgHom_apply, coeff_mapDomain]
    exact (continuous_coeff_proj R Γ (T.ker n) a).congr fun x ↦
      (Finsupp.mapDomain_apply_of_injective hi ((proj R Γ (T.ker n)) x).coeff a).symm
  have hs : Continuous fun x ↦ ∑ g : A n, (towerProj R T n x).coeff g • single g (1 : R) :=
    continuous_finsetSum _ fun g _ ↦ (hc g).smul continuous_const
  refine hs.congr fun x ↦ ?_
  simp only [smul_single', mul_one]
  rw [← Finsupp.sum_fintype _ _ (fun g ↦ single_zero g), sum_coeff_single]

variable [IsTopologicalRing R] [∀ n, TopologicalSpace (R[A n])]
  [∀ n, IsModuleTopology R (R[A n])]

/-- To test continuity into the completed group algebra of a compact group, it suffices to
test the projections onto a cofinal tower of finite quotients. -/
theorem continuous_iff_towerProj [CompactSpace Γ] {X : Type*} [TopologicalSpace X]
    {f : X → completedGroupAlgebra R Γ} :
    Continuous f ↔ ∀ n, Continuous (towerProj R T n ∘ f) := by
  let _ (n : ℕ) : Finite (A n) := T.finite n
  refine ⟨fun hf n ↦ (continuous_towerProj (R := R) (T := T) n).comp hf, fun hf ↦ ?_⟩
  apply completedGroupAlgebra.continuous_iff.mpr
  intro U g
  obtain ⟨n, hn⟩ := T.exists_ker_le_of_isOpen (U := U.toSubgroup) U.isOpen
  let c : MonoidAlgebra R (Γ ⧸ U.toSubgroup) →ₗ[R] R :=
    (FunLike.evalLinearMap _ _ g).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let d := MonoidAlgebra.mapDomainLinearMap R R (T.toQuotient (U := U.toSubgroup) hn)
  have hc := (IsModuleTopology.continuous_of_linearMap (c.comp d)).comp (hf n)
  exact hc.congr fun x ↦ congrArg (fun z : R[Γ ⧸ U.toSubgroup] ↦ z.coeff g)
    (proj_eq_mapDomain_towerProj hn (f x)).symm

end Topology

/-- Two {lean}`R`-algebra maps into the completed group algebra of a compact group with the same
tower projections are equal. -/
theorem algHom_ext_towerProj [CompactSpace Γ] {B : Type*} [Semiring B] [Algebra R B]
    {g₁ g₂ : B →ₐ[R] completedGroupAlgebra R Γ}
    (h : ∀ n, (towerProj R T n).comp g₁ = (towerProj R T n).comp g₂) : g₁ = g₂ :=
  AlgHom.ext fun b ↦ ext_towerProj fun n ↦ AlgHom.congr_fun (h n) b


variable [CompactSpace Γ]

section Mk

variable (T) in
/-- *The element of the completed group algebra with prescribed tower projections.* A family of
coefficients $`c n`, a finitely supported function from $`A n` to $`R`, on the levels of a tower of
finite quotients of a compact group {lean}`Γ`, compatible with the transition maps, is the family of
tower projections of an element of $`R[[\Gamma]]` ({forward}`towerProj_towerMk`). Its projection
onto $`R[\Gamma / U]` is pushed forward from any level whose kernel lies in $`U`
({forward}`proj_towerMk`). -/
noncomputable def towerMk (c : ∀ n, A n →₀ R) (hc : c ∈ T.compatibleFamilies R) :
    completedGroupAlgebra R Γ :=
  mk R Γ (fun U ↦ ofCoeff <| Finsupp.mapDomain
      (T.toQuotient (T.exists_ker_le_of_isOpen (U := U.toSubgroup) U.isOpen).choose_spec)
      (c (T.exists_ker_le_of_isOpen (U := U.toSubgroup) U.isOpen).choose))
    fun U V hUV ↦ coeff_injective <| by
      have hU := (T.exists_ker_le_of_isOpen (U := U.toSubgroup) U.isOpen).choose_spec
      rw [coeff_mapDomain, coeff_ofCoeff, coeff_ofCoeff, ← Finsupp.mapDomain_comp,
        ← FiniteQuotientTower.mapDomain_toQuotient_eq hc (le_trans (α := Subgroup Γ) hU hUV)]
      congr 1
      funext a
      exact T.mapOfLE_toQuotient hU hUV a

/-- The projection of {lean}`towerMk T c hc` onto $`R[\Gamma / U]` is {lean}`c n` pushed forward
along the map $`A n \to \Gamma / U`, for any level {lean}`n` whose kernel lies in {lean}`U`. -/
theorem proj_towerMk {c : ∀ n, A n →₀ R} (hc : c ∈ T.compatibleFamilies R) {n : ℕ}
    {U : OpenNormalSubgroup Γ} (h : T.ker n ≤ U) :
    proj R Γ U (towerMk T c hc) =
      ofCoeff ((c n).mapDomain (T.toQuotient (U := U.toSubgroup) h)) := by
  rw [towerMk, proj_mk, FiniteQuotientTower.mapDomain_toQuotient_eq hc _ h]

/-- *The tower projections of {lean}`towerMk T c hc` are the coefficients {lean}`c n`.* -/
@[simp]
theorem towerProj_towerMk {c : ∀ n, A n →₀ R} (hc : c ∈ T.compatibleFamilies R) (n : ℕ) :
    towerProj R T n (towerMk T c hc) = ofCoeff (c n) := by
  refine mapDomain_injective (T.toQuotient_injective n) (coeff_injective ?_)
  rw [← proj_eq_mapDomain_towerProj le_rfl, proj_towerMk hc le_rfl, coeff_mapDomain,
    coeff_ofCoeff, coeff_ofCoeff]

end Mk

section Lift

variable {B : Type*} [Semiring B] [Algebra R B] {f : ∀ n, B →ₐ[R] MonoidAlgebra R (A n)}
  (hf : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (b : B), mapDomain (T.t h) (f n b) = f m b)
include hf

variable (T f) in
/-- *The universal property of the completed group algebra along a tower.* A family
of {lean}`R`-algebra maps $`f_n \colon B \to R[A_n]` into the levels of a tower of finite quotients
of a compact group {lean}`Γ`, compatible with the transition maps, assembles into an
{lean}`R`-algebra map $`B \to R[[\Gamma]]` whose tower projections are the $`f n`
({forward}`towerProj_towerLift`). It is the unique such map ({name}`algHom_ext_towerProj`). -/
noncomputable def towerLift : B →ₐ[R] completedGroupAlgebra R Γ where
  toFun b := towerMk T (fun n ↦ (f n b).coeff)
    (FiniteQuotientTower.mem_compatibleFamilies.mpr fun _ _ h ↦ by rw [← coeff_mapDomain, hf h])
  map_one' := ext_towerProj (T := T) fun n ↦ by simp
  map_mul' a b := ext_towerProj (T := T) fun n ↦ by simp
  map_zero' := ext_towerProj (T := T) fun n ↦ by simp
  map_add' a b := ext_towerProj (T := T) fun n ↦ by simp
  commutes' r := ext_towerProj (T := T) fun n ↦ by simp

/-- *The tower projections of {lean}`towerLift T f hf` are the maps {lean}`f n`.* -/
@[simp]
theorem towerProj_towerLift (n : ℕ) (b : B) : towerProj R T n (towerLift T f hf b) = f n b := by
  simp [towerLift]

/-- The projection of {lean}`towerLift T f hf` onto $`R[\Gamma / U]` is {lean}`f n` followed by the
map induced by $`A n \to \Gamma / U`, for any level {lean}`n` whose kernel lies in {lean}`U`. -/
theorem proj_towerLift {n : ℕ} {U : OpenNormalSubgroup Γ} (h : T.ker n ≤ U) (b : B) :
    proj R Γ U (towerLift T f hf b) = mapDomain (T.toQuotient (U := U.toSubgroup) h) (f n b) := by
  rw [proj_eq_mapDomain_towerProj h, towerProj_towerLift]

/-- The tower projections of {lean}`towerLift T f hf` are the maps {lean}`f n`, as algebra maps. -/
@[simp]
theorem towerProj_comp_towerLift (n : ℕ) : (towerProj R T n).comp (towerLift T f hf) = f n :=
  AlgHom.ext (towerProj_towerLift hf n)

end Lift

end TauCeti.completedGroupAlgebra
