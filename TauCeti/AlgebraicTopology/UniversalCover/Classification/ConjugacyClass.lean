/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Equivalence
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Unpointed
import scripts.DocRoles

set_option doc.verso true

/-!
# Connected covers of degree $`n` are the conjugacy classes of index-$`n` subgroups

A pointed connected cover of $`(X, x_0)` recovers a subgroup of $`\pi_1(X, x_0)`, and over a locally
path-connected, semilocally simply connected base the classes of pointed connected covers of
degree $`n \ne 0` are exactly the subgroups of index $`n`
({name}`TauCeti.ConnectedPointedCoverClass.subgroupEquiv`). This file forgets the point.

Forgetting the point of two pointed covers gives the same class of covers exactly when their
recovered subgroups are conjugate
({forward}`TauCeti.ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff`), by the unpointed
comparison theorem {name}`IsCoveringMap.exists_homeomorph_comp_eq_iff_exists_range_eq_map_conj`. So
a class of connected covers of degree $`n \ne 0` determines the conjugacy class of the subgroup
recovered from any of its points ({forward}`TauCeti.ConnectedCoverClass.subgroupConjClass`), an
element of the orbit space of the conjugation action of {name}`ConjAct` π₁(X, x₀) on the index-$`n`
subgroups {name}`Subgroup.ofIndex` π₁(X, x₀) $`n`, and this is a bijection
({forward}`TauCeti.ConnectedCoverClass.subgroupConjClassEquiv`).

Conjugacy is the orbit relation of {name}`ConjAct` π₁(X, x₀) acting on subgroups by pointwise
conjugation, {name}`MulAction.orbitRel` of {name}`ConjAct` $`G` acting on {name}`Subgroup` $`G`, not
{name}`ConjClasses` of {name}`Subgroup` $`G`, which would conjugate subgroups as elements of a
monoid. That an orbit of this action consists of the images {name}`Subgroup.map` of $`H` under
{name}`MulAut.conj` γ is
{name (scope := "TauCeti.Algebra.Group.Subgroup.Conjugates")}`TauCeti.mem_orbit_conjAct_iff`.

## Main definitions

* {forward}`TauCeti.ConnectedPointedCoverClass.subgroupConjClass`: the conjugacy class of the
  recovered subgroup.
* {forward}`TauCeti.ConnectedCoverClass.subgroupConjClass`: the same, read through any point of the
  cover.
* {forward}`TauCeti.ConnectedCoverClass.subgroupConjClassEquiv`: *classes of connected covers of
  degree $`n \ne 0` are the conjugacy classes of subgroups of index $`n`.*

## Main results

* {forward}`TauCeti.ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff`: forgetting the point
  is passing to the conjugacy class of the recovered subgroup.
* {forward}`TauCeti.ConnectedCoverClass.subgroupConjClass_forgetPoint`: the conjugacy class of a
  cover is that of the subgroup recovered from any of its points.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Theorem 1.38, p. 67:
  forgetting basepoints, connected covers correspond to conjugacy classes of subgroups.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti

variable {X : TopCat.{u}} {x₀ : X} {n : ℕ}

namespace ConnectedPointedCover

/-- *Two pointed connected covers have isomorphic underlying covers exactly when the subgroups
they recover are conjugate.* -/
theorem isIsomorphic_cover_iff [LocallyPathConnectedSpace X]
    {c c' : ConnectedPointedCover x₀ n} :
    IsIsomorphic c.cover c'.cover ↔
      ∃ γ : FundamentalGroup X x₀, c.subgroup.map (MulAut.conj γ).toMonoidHom = c'.subgroup := by
  rw [subgroup_def, subgroup_def]
  constructor
  · rintro ⟨f⟩
    obtain ⟨γ, hγ⟩ := IsCoveringMap.exists_range_eq_map_conj_of_homeomorph_comp_eq
      c'.cover.isCoveringMap_proj c.e.property c'.e.property
      (TopCat.homeoOfIso ((CoveringSpace.FullSubcategory.totalSpace X _).mapIso f))
      (funext fun e ↦ ConcreteCategory.congr_hom (CoveringSpace.FullSubcategory.w f.hom) e)
      (PathConnectedSpace.joined _ _)
    exact ⟨γ, hγ.symm⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨e, he⟩ := IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq_map_conj
      c.cover.isCoveringMap_proj c'.cover.isCoveringMap_proj c.e.property c'.e.property γ hγ.symm
    exact ⟨CoveringSpace.FullSubcategory.isoMk (TopCat.isoOfHomeo e)
      (by ext x : 1; exact congrFun he x)⟩

end ConnectedPointedCover

namespace ConnectedPointedCoverClass

variable [LocallyPathConnectedSpace X]

/-- *Forgetting the point is passing to the conjugacy class of the recovered subgroup.* Two
classes of pointed connected covers have the same underlying class of covers exactly when the
subgroups they recover are conjugate in $`\pi_1(X, x_0)`. -/
theorem forgetPoint_eq_forgetPoint_iff {C C' : ConnectedPointedCoverClass x₀ n} :
    C.forgetPoint = C'.forgetPoint ↔
      ∃ γ : FundamentalGroup X x₀,
        C.subgroup.val.map (MulAut.conj γ).toMonoidHom = C'.subgroup.val := by
  induction C using ind with | h c =>
  induction C' using ind with | h c' =>
  rw [forgetPoint_mk, forgetPoint_mk, ConnectedCoverClass.mk_eq_mk_iff,
    ConnectedPointedCover.forgetPoint_cover, ConnectedPointedCover.forgetPoint_cover, subgroup_mk,
    subgroup_mk]
  exact ConnectedPointedCover.isIsomorphic_cover_iff (c := c) (c' := c')

/-- The conjugacy class of the subgroup recovered by a class of pointed connected covers of
degree {lean}`n`, an orbit of the conjugation action on the subgroups of index {lean}`n`. -/
def subgroupConjClass (C : ConnectedPointedCoverClass x₀ n) :
    MulAction.orbitRel.Quotient (ConjAct (FundamentalGroup X x₀))
      (Subgroup.ofIndex (FundamentalGroup X x₀) n) :=
  Quotient.mk'' ⟨C.subgroup.val, Subgroup.mem_ofIndex.2 C.subgroup.property⟩

/-- The conjugacy class of a class of pointed connected covers is the orbit of its recovered
subgroup. -/
theorem subgroupConjClass_def (C : ConnectedPointedCoverClass x₀ n) :
    C.subgroupConjClass =
      Quotient.mk'' ⟨C.subgroup.val, Subgroup.mem_ofIndex.2 C.subgroup.property⟩ :=
  (rfl)

/-- Two classes of pointed connected covers have the same conjugacy class of recovered subgroups
exactly when the recovered subgroups are conjugate. -/
theorem subgroupConjClass_eq_subgroupConjClass_iff {C C' : ConnectedPointedCoverClass x₀ n} :
    C.subgroupConjClass = C'.subgroupConjClass ↔
      ∃ γ : FundamentalGroup X x₀,
        C.subgroup.val.map (MulAut.conj γ).toMonoidHom = C'.subgroup.val :=
  Subgroup.ofIndex_mk_eq_mk_iff

/-- Forgetting the point of two classes of pointed connected covers gives the same class of covers
exactly when their conjugacy classes of recovered subgroups agree. -/
theorem forgetPoint_eq_forgetPoint_iff_subgroupConjClass_eq
    {C C' : ConnectedPointedCoverClass x₀ n} :
    C.forgetPoint = C'.forgetPoint ↔ C.subgroupConjClass = C'.subgroupConjClass :=
  forgetPoint_eq_forgetPoint_iff.trans subgroupConjClass_eq_subgroupConjClass_iff.symm

end ConnectedPointedCoverClass

namespace ConnectedCoverClass

variable [LocallyPathConnectedSpace X] [NeZero n]

/-- The conjugacy class of index-{lean}`n` subgroups of $`\pi_1(X, x_0)` determined by a class of
connected covers of degree $`n \ne 0`: the conjugacy class of the subgroup recovered from any point
of the fibre over {lean}`x₀` ({forward}`TauCeti.ConnectedCoverClass.subgroupConjClass_forgetPoint`).
-/
def subgroupConjClass (C : ConnectedCoverClass x₀ n) :
    MulAction.orbitRel.Quotient (ConjAct (FundamentalGroup X x₀))
      (Subgroup.ofIndex (FundamentalGroup X x₀) n) :=
  lift (fun c ↦ (ConnectedPointedCoverClass.mk (c.numbering.markLabel 0)).subgroupConjClass)
    (fun c c' h ↦
      ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff_subgroupConjClass_eq.1 <| by
        rw [ConnectedPointedCoverClass.forgetPoint_mk_markLabel,
          ConnectedPointedCoverClass.forgetPoint_mk_markLabel]
        exact mk_eq_mk_iff.2 h) C

/-- *The conjugacy class of a cover is that of the subgroup recovered from any of its points.* -/
@[simp]
theorem subgroupConjClass_forgetPoint (C : ConnectedPointedCoverClass x₀ n) :
    C.forgetPoint.subgroupConjClass = C.subgroupConjClass := by
  induction C using ConnectedPointedCoverClass.ind with | h c =>
  rw [ConnectedPointedCoverClass.forgetPoint_mk, subgroupConjClass, lift_mk]
  refine ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff_subgroupConjClass_eq.1 ?_
  rw [ConnectedPointedCoverClass.forgetPoint_mk_markLabel,
    ConnectedPointedCoverClass.forgetPoint_mk]

/-- A connected cover of degree $`n \ne 0` is determined up to isomorphism by its conjugacy class of
subgroups. -/
theorem subgroupConjClass_injective :
    Function.Injective (subgroupConjClass : ConnectedCoverClass x₀ n → _) := by
  intro C C' h
  obtain ⟨D, rfl⟩ := ConnectedPointedCoverClass.forgetPoint_surjective (NeZero.ne n) C
  obtain ⟨D', rfl⟩ := ConnectedPointedCoverClass.forgetPoint_surjective (NeZero.ne n) C'
  rw [subgroupConjClass_forgetPoint, subgroupConjClass_forgetPoint] at h
  exact ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff_subgroupConjClass_eq.2 h

/-- Over a semilocally simply connected base, every conjugacy class of subgroups of index $`n \ne 0`
is the conjugacy class of a connected cover of degree {lean}`n`. -/
theorem subgroupConjClass_surjective [SemilocallySimplyConnectedSpace X] :
    Function.Surjective (subgroupConjClass : ConnectedCoverClass x₀ n → _) := by
  rintro ⟨H, hH⟩
  obtain ⟨D, hD⟩ :=
    ConnectedPointedCoverClass.subgroup_surjective (x₀ := x₀) ⟨H, Subgroup.mem_ofIndex.1 hH⟩
  refine ⟨D.forgetPoint, ?_⟩
  rw [subgroupConjClass_forgetPoint, ConnectedPointedCoverClass.subgroupConjClass_def]
  exact congrArg Quotient.mk'' (Subtype.ext (Subtype.ext_iff.1 hD :))

/-- *Classes of connected covers of degree $`n \ne 0` are the conjugacy classes of subgroups of
index {lean}`n`.* Over a locally path-connected, semilocally simply connected base, a class of
connected covers of degree {lean}`n` goes to the conjugacy class of the subgroup of $`\pi_1(X, x_0)`
recovered from any point of its fibre over {lean}`x₀`, and this is a bijection. -/
def subgroupConjClassEquiv [SemilocallySimplyConnectedSpace X] :
    ConnectedCoverClass x₀ n ≃
      MulAction.orbitRel.Quotient (ConjAct (FundamentalGroup X x₀))
        (Subgroup.ofIndex (FundamentalGroup X x₀) n) :=
  Equiv.ofBijective subgroupConjClass ⟨subgroupConjClass_injective, subgroupConjClass_surjective⟩

/-- The classification sends a class of covers to its conjugacy class of subgroups. -/
@[simp]
theorem subgroupConjClassEquiv_apply [SemilocallySimplyConnectedSpace X]
    (C : ConnectedCoverClass x₀ n) : subgroupConjClassEquiv C = C.subgroupConjClass :=
  (rfl)

end ConnectedCoverClass

end TauCeti
