/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.CellAttachment
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.Homotopy.CellAttachment
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.DiskBoundary
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import TauCeti.AlgebraicTopology.Homotopy.SphereWedge
import TauCeti.AlgebraicTopology.Singular.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Eilenberg--Mac Lane spaces $`K(A, n + 2)` from a presentation

For every abelian group $`A` and every $`n`, there is a Hausdorff Eilenberg--Mac Lane space of type
$`K(A, n + 2)` ({forward}`TauCeti.exists_isEilenbergMacLaneSpace`), so every degree at least two is
covered. It is built from a presentation of $`A` by cells, following Hatcher:

1. Attach one $`(n + 2)`-cell to a point for each element of $`A`, along the constant map. The
   result {forward_lean}`W = TauCeti.sphereWedge A (n + 2)` is a wedge of $`(n + 2)`-spheres. It is
   $`(n + 1)`-connected, so by the Hurewicz theorem $`\pi_{n+2}(W) \cong H_{n+2}(W; \mathbb{Z})`,
   and $`H_{n+2}(W; \mathbb{Z})` is free on the cells
   ({name}`TauCeti.nonempty_singularHomology_cellAttachment_iso_sigma`). Sending the cell of $`a` to
   $`a` gives a surjection $`\psi : H_{n+2}(W; \mathbb{Z}) \to A`
   ({forward}`TauCeti.EilenbergMacLane.exists_surjective_singularHomology_wedge`).
2. Attach an $`(n + 3)`-cell along every map $`g : S^{n+2} \to W` whose class $`g_*[S^{n+2}]` lies
   in the kernel of $`\psi`. The result $`Y` =
   {forward_lean (ns := TauCeti.EilenbergMacLane)}`TauCeti.EilenbergMacLane.presentation A n ψ` is
   still $`(n + 1)`-connected. By {name}`TauCeti.ker_singularHomologyMap_cellAttachmentIncl`, the
   kernel of $`H_{n+2}(W) \to H_{n+2}(Y)` is spanned by the classes of the attaching spheres. Every
   class of $`H_{n+2}(W)` is a Hurewicz class, hence up to sign the class of the attaching sphere of
   a generalized loop
   ({name}`TauCeti.exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz`), so this
   kernel is exactly the kernel of $`\psi`
   ({forward}`TauCeti.EilenbergMacLane.ker_singularHomologyMap_presentation`). Hence
   $`\pi_{n+2}(Y) \cong H_{n+2}(Y; \mathbb{Z}) \cong H_{n+2}(W; \mathbb{Z}) / \ker \psi \cong A`.
3. Kill the homotopy groups of $`Y` above dimension $`n + 2` by attaching cells of dimension at
   least $`n + 4` ({name}`TauCeti.isEilenbergMacLaneSpace_killHomotopyGroups`).

The stages are stated for an arbitrary surjection $`\psi`, so later constructions can work with this
specific model. The construction uses the Hurewicz theorem with integer coefficients, which is
stated for spaces in the lowest universe, so $`A` is a type in {lean}`Type`.

## Main definitions

* {forward_lean (ns := TauCeti.EilenbergMacLane)}`TauCeti.EilenbergMacLane.presentation A n ψ`:
  the wedge with an $`(n + 3)`-cell attached along every map in the kernel of $`\psi`.

## Main results

* {forward}`TauCeti.EilenbergMacLane.subsingleton_homotopyGroup_presentation`: the presentation
  complex is $`(n + 1)`-connected, in particular path connected
  ({forward}`TauCeti.EilenbergMacLane.pathConnectedSpace_presentation`).
* {forward}`TauCeti.EilenbergMacLane.ker_singularHomologyMap_presentation`: attaching the relation
  cells kills exactly the kernel of $`\psi` in $`H_{n+2}`.
* {forward}`TauCeti.EilenbergMacLane.nonempty_homotopyGroup_presentation_mulEquiv`: for surjective
  $`\psi`, the presentation complex has $`\pi_{n+2} \cong A`.
* {forward}`TauCeti.EilenbergMacLane.isEilenbergMacLaneSpace_killHomotopyGroups_presentation`:
  killing its higher homotopy groups gives a $`K(A, n + 2)`.
* {forward}`TauCeti.exists_isEilenbergMacLaneSpace`: every abelian group $`A` has a Hausdorff
  $`K(A, n + 2)` for every $`n`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Example 2.40 (Moore spaces from a presentation), and Section 4.2, Theorem 4.32
  (the Hurewicz theorem) and the construction of Eilenberg--Mac Lane spaces preceding
  Proposition 4.30.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped Topology

namespace TauCeti

namespace EilenbergMacLane

variable (A : Type) (n : ℕ)

/-- Integral singular homology in degree {lean}`k`, as a functor. -/
private abbrev H (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)

/-- The generator $`[S^{n+2}]` of the integral homology of the sphere
{lean}`TopCat.diskBoundary (n + 3)`. -/
private abbrev sphereClass : (H (n + 2)).obj (TopCat.diskBoundary.{0} (n + 3)) :=
  (reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 2)).app (TopCat.diskBoundary.{0} (n + 3))
    ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 2)).inv 1)

variable [AddCommGroup A]

/-- *The homology of the wedge surjects onto {lean}`A`.* There is a surjection
$`H_{n+2}(W; \mathbb{Z}) \to A` from the homology of the wedge of $`(n + 2)`-spheres. -/
theorem exists_surjective_singularHomology_wedge :
    ∃ ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (sphereWedge A (n + 2)) →ₗ[ℤ] A, Function.Surjective ψ := by
  obtain ⟨e⟩ := nonempty_singularHomology_cellAttachment_iso_sigma
    (sphereWedgeAttachingMap A (n + 2)) ℤ (ModuleCat.of ℤ ℤ)
    (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ) (TopCat.of PUnit.{1})
      (by omega))
    (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ) (TopCat.of PUnit.{1})
      (by omega))
  let d : (∐ fun _ : A ↦ ModuleCat.of ℤ ℤ) ⟶ ModuleCat.of ℤ A :=
    Sigma.desc fun a ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)
  refine ⟨(e.hom ≫ d).hom, fun a ↦ ⟨e.inv (Sigma.ι (fun _ : A ↦ ModuleCat.of ℤ ℤ) a 1), ?_⟩⟩
  rw [ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  exact (ConcreteCategory.congr_hom
    (Sigma.ι_comp_desc (fun a ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)) a) 1).trans
      (one_smul ℤ a)

variable (ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
  (sphereWedge A (n + 2)) →ₗ[ℤ] A)

/-- The relations of the presentation: the maps $`g : S^{n+2} \to W` into the wedge of spheres whose
class $`g_*[S^{n+2}]` lies in the kernel of {lean}`ψ`. -/
abbrev Relation : Type :=
  {g : TopCat.diskBoundary.{0} (n + 3) ⟶ sphereWedge A (n + 2) //
    ψ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).map g).hom
      ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (n + 2)).app (TopCat.diskBoundary.{0} (n + 3))
        ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 2)).inv 1))) = 0}

/-- The relations of the presentation, as attaching maps of $`(n + 3)`-cells. -/
abbrev relationAttach (r : Relation A n ψ) :
    TopCat.diskBoundary.{0} (n + 3) ⟶ sphereWedge A (n + 2) :=
  r.val

/-- *The presentation complex.* The wedge of $`(n + 2)`-spheres indexed by {lean}`A`, with an
$`(n + 3)`-cell attached along every map $`S^{n+2} \to W` whose class lies in the kernel of
{lean}`ψ`. -/
abbrev presentation : TopCat.{0} :=
  cellAttachment (relationAttach A n ψ)

/-- The base point of the presentation complex, the image of the base point of the wedge. -/
abbrev presentationBase : presentation A n ψ :=
  cellAttachmentIncl (relationAttach A n ψ) (sphereWedgeBase A (n + 2))

/-- *The presentation complex is $`(n + 1)`-connected.* -/
theorem subsingleton_homotopyGroup_presentation (k : ℕ) (hk : k < n + 2) :
    Subsingleton (π_ k (presentation A n ψ) (presentationBase A n ψ)) :=
  have := subsingleton_homotopyGroup_sphereWedge A (n + 1) (Nat.le_of_lt_succ hk)
  (bijective_homotopyGroupMap_cellAttachmentIncl (N := Fin k) (relationAttach A n ψ)
    (by simpa using hk) (sphereWedgeBase A (n + 2))).2.subsingleton

/-- The presentation complex is path connected, as it is obtained from a path-connected wedge
of spheres by attaching cells. -/
instance pathConnectedSpace_presentation : PathConnectedSpace (presentation A n ψ) :=
  pathConnectedSpace_cellAttachment (relationAttach A n ψ)

/-- *Attaching the relation cells kills exactly the kernel of {lean}`ψ` in $`H_{n+2}`.* The kernel
of the map $`H_{n+2}(W; \mathbb{Z}) \to H_{n+2}(Y; \mathbb{Z})` induced by the inclusion of the
wedge into the presentation complex is the kernel of {lean}`ψ`. -/
theorem ker_singularHomologyMap_presentation :
    LinearMap.ker (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
      (ModuleCat.of ℤ ℤ)).map (cellAttachmentIncl (relationAttach A n ψ))).hom =
      LinearMap.ker ψ := by
  have hW : ∀ k < n + 2, Subsingleton (π_ k (sphereWedge A (n + 2)) (sphereWedgeBase A (n + 2))) :=
    fun k hk ↦ subsingleton_homotopyGroup_sphereWedge A (n + 1) (Nat.le_of_lt_succ hk)
  rw [ker_singularHomologyMap_cellAttachmentIncl]
  refine le_antisymm (Submodule.span_le.2 ?_) fun h hh ↦ ?_
  · rintro _ ⟨r, rfl⟩
    exact LinearMap.mem_ker.2 r.property
  -- Every class of `Hₙ₊₂(W)` is the Hurewicz class of a generalized loop, so up to sign the class
  -- of its attaching sphere, which lies in the kernel of `ψ` with the class.
  obtain ⟨a, rfl⟩ :=
    (HomotopyGroup.hurewiczAddEquiv hW).surjective h
  induction a using Additive.rec with | ofMul a => ?_
  induction a using Quotient.inductionOn with | h p => ?_
  rw [HomotopyGroup.hurewiczAddEquiv_ofMul_mk] at hh ⊢
  have hr := (GenLoop.singularHomologyMap_diskBoundaryMap_mem_iff p (LinearMap.ker ψ)).2 hh
  exact (GenLoop.singularHomologyMap_diskBoundaryMap_mem_iff p _).1
    (Submodule.subset_span ⟨⟨GenLoop.diskBoundaryMap p, LinearMap.mem_ker.1 hr⟩, rfl⟩)

/-- *The presentation complex has $`\pi_{n+2} \cong A`.* For a surjection
$`\psi : H_{n+2}(W; \mathbb{Z}) \to A`, the $`(n + 2)`-nd homotopy group of the presentation complex
is isomorphic to {lean}`A`. -/
theorem nonempty_homotopyGroup_presentation_mulEquiv (hψ : Function.Surjective ψ) :
    Nonempty (π_ (n + 2) (presentation A n ψ) (presentationBase A n ψ) ≃* Multiplicative A) := by
  let f := (H (n + 2)).map (cellAttachmentIncl (relationAttach A n ψ))
  -- `Hₙ₊₂(Y) ≅ Hₙ₊₂(W) ⧸ ker f = Hₙ₊₂(W) ⧸ ker ψ ≅ A`.
  let e : (H (n + 2)).obj (presentation A n ψ) ≃ₗ[ℤ] A :=
    (f.hom.quotKerEquivOfSurjective
      (surjective_singularHomologyMap_cellAttachmentIncl (relationAttach A n ψ) ℤ)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (ker_singularHomologyMap_presentation A n ψ)).trans
        (ψ.quotKerEquivOfSurjective hψ))
  exact ⟨AddEquiv.toMultiplicative
    ((HomotopyGroup.hurewiczAddEquiv (subsingleton_homotopyGroup_presentation A n ψ)).trans
      e.toAddEquiv)⟩

/-- *Killing the higher homotopy groups of the presentation complex gives a $`K(A, n + 2)`.* For a
surjection $`\psi : H_{n+2}(W; \mathbb{Z}) \to A`, attaching cells of dimension at least $`n + 4` to
the presentation complex to kill its homotopy groups above dimension $`n + 2` gives an
Eilenberg--Mac Lane space of type $`K(A, n + 2)`. -/
theorem isEilenbergMacLaneSpace_killHomotopyGroups_presentation (hψ : Function.Surjective ψ) :
    IsEilenbergMacLaneSpace (Multiplicative A) (n + 2)
      (killHomotopyGroups (n + 3) (presentation A n ψ) (presentationBase A n ψ))
      (killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ)
        (presentationBase A n ψ)) := by
  obtain ⟨e⟩ := nonempty_homotopyGroup_presentation_mulEquiv A n ψ hψ
  exact (isEilenbergMacLaneSpace_killHomotopyGroups (n + 2) (presentation A n ψ)
    (presentationBase A n ψ) fun k _ hk ↦
      subsingleton_homotopyGroup_presentation A n ψ k hk).of_mulEquiv e

end EilenbergMacLane

open EilenbergMacLane in
/-- *Every abelian group has a $`K(A, n + 2)`.* For an abelian group {lean}`A` and every {lean}`n`,
there is a Hausdorff based space whose homotopy groups vanish outside dimension $`n + 2` and whose
$`(n + 2)`-nd homotopy group is isomorphic to {lean}`A`. It is obtained from a presentation of
{lean}`A` by cells: a wedge of $`(n + 2)`-spheres, $`(n + 3)`-cells killing the relations, and cells
of dimension at least $`n + 4` killing the higher homotopy groups. -/
theorem exists_isEilenbergMacLaneSpace (A : Type) [AddCommGroup A] (n : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (x : X), T2Space X ∧
      IsEilenbergMacLaneSpace (Multiplicative A) (n + 2) X x := by
  obtain ⟨ψ, hψ⟩ := exists_surjective_singularHomology_wedge A n
  exact ⟨_, inferInstance, _, inferInstance,
    isEilenbergMacLaneSpace_killHomotopyGroups_presentation A n ψ hψ⟩

end TauCeti
