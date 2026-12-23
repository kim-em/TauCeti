/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps out of the presentation model of $`K(A, n + 2)`, and its uniqueness

Let $`Y`, the complex {name}`TauCeti.EilenbergMacLane.presentation` of $`A`, $`n` and $`\psi`, be
the presentation complex of an abelian group $`A`, built from the wedge $`W` of $`(n + 2)`-spheres
indexed by $`A` and a homomorphism $`\psi : H_{n+2}(W; \mathbb{Z}) \to A` by attaching an
$`(n + 3)`-cell along every map $`S^{n+2} \to W` whose class lies in the kernel of $`\psi`. Killing
its homotopy groups above dimension $`n + 2` gives the $`K(A, n + 2)` space
{forward_lean}`K = TauCeti.killHomotopyGroups (n + 3) Y y` of
{name}`TauCeti.exists_isEilenbergMacLaneSpace`.

This file maps this model into other spaces, following Hatcher's Lemma 4.31 and
Proposition 4.30, by constructing maps on the wedge and extending them with the results of
{module}`TauCeti.AlgebraicTopology.EilenbergMacLane.Extension`.

* *Skeletal extension.* For an $`(n + 1)`-connected space $`Z` and a homomorphism
  $`\theta : A \to H_{n+2}(Z; \mathbb{Z})`, there is a based map $`f : Y \longrightarrow Z` whose
  restriction to the wedge induces $`\theta \circ \psi` on $`H_{n+2}`
  ({forward}`TauCeti.EilenbergMacLane.exists_singularHomologyMap_cellAttachmentIncl_comp_eq`). The
  generator spheres are sent to representatives of the prescribed classes
  ({name}`TauCeti.exists_sphereWedge_singularHomologyMap_eq`). The induced map on $`H_{n+2}` kills
  the kernel of $`\psi`, so the map extends over the relation cells
  ({name}`TauCeti.EilenbergMacLane.exists_cellAttachmentIncl_comp_eq_iff`).
* *Uniqueness.* If moreover $`\psi` is surjective, $`\theta` is bijective and $`Z` is a
  $`K(G, n + 2)` space, the map on the wedge induces on $`H_{n+2}` a surjection with kernel the
  kernel of $`\psi`, so it extends to a weak homotopy equivalence $`K \longrightarrow Z`
  ({forward}`TauCeti.EilenbergMacLane.exists_isWeakHomotopyEquivalence_killHomotopyGroups_presentation`,
  through
  {name (full := TauCeti.EilenbergMacLane.exists_killHomotopyGroupsIncl_comp_eq_and_isWeakHomotopyEquivalence)}`exists_killHomotopyGroupsIncl_comp_eq_and_isWeakHomotopyEquivalence`
  in the namespace TauCeti.EilenbergMacLane). Every $`K(A, n + 2)` space therefore receives a weak
  homotopy equivalence from the presentation model realizing any prescribed isomorphism
  $`\pi_{n+2}(Z) \simeq A`
  ({forward}`TauCeti.IsEilenbergMacLaneSpace.exists_isWeakHomotopyEquivalence_killHomotopyGroups`),
  so any two $`K(A, n + 2)` spaces have the same weak homotopy type.
* *Homomorphisms on $`\pi_{n+2}`.* Into any based space $`Z`, every homomorphism out of
  $`\pi_{n+2}(Y)` is induced by a based map
  ({forward}`TauCeti.EilenbergMacLane.exists_presentation_mapHom_eq`). A homomorphism $`\varphi` is
  first realized on the wedge after the surjection $`\pi_{n+2}(W) \to \pi_{n+2}(Y)`
  ({name}`TauCeti.exists_sphereWedge_mapHom_eq`); each relation sphere dies in $`\pi_{n+2}(Y)`,
  hence under that map, so the map extends over the relation cells
  ({name}`TopCat.Hom.nullhomotopic_comp_of_ker_le`). If the homotopy groups of $`Z` vanish above
  dimension $`n + 2`, the map extends further over $`K`
  ({forward}`TauCeti.EilenbergMacLane.exists_killHomotopyGroups_presentation_mapHom_eq`), and when
  $`Z` is a $`K(G, n + 2)` space every isomorphism $`\pi_{n+2}(K) \simeq_{*} \pi_{n+2}(Z, z)` is
  induced by a weak homotopy equivalence $`K \longrightarrow Z`
  ({forward (full := TauCeti.EilenbergMacLane.exists_killHomotopyGroups_presentation_mapHom_eq_and_isWeakHomotopyEquivalence)}`exists_killHomotopyGroups_presentation_mapHom_eq_and_isWeakHomotopyEquivalence`,
  in the namespace TauCeti.EilenbergMacLane).

The identification of $`\pi_{n+2}(K)` with $`A` is the one through which the presentation complex is
built: the Hurewicz isomorphism of the wedge followed by $`\psi`. The map realizes the prescribed
homomorphism $`\theta` in this sense, on the homology of the wedge.

## Main results

* {forward}`TauCeti.EilenbergMacLane.exists_singularHomologyMap_cellAttachmentIncl_comp_eq`:
  Hatcher's Lemma 4.31 for the presentation complex.
* {forward}`TauCeti.EilenbergMacLane.exists_isWeakHomotopyEquivalence_killHomotopyGroups_presentation`:
  for a bijection $`\theta : A \to H_{n+2}(Z; \mathbb{Z})` into a $`K(G, n + 2)` space $`Z`, there
  is a weak homotopy equivalence from the presentation model to $`Z` whose restriction to the wedge
  induces $`\theta \circ \psi`.
* {forward}`TauCeti.IsEilenbergMacLaneSpace.exists_isWeakHomotopyEquivalence_killHomotopyGroups`:
  every $`K(A, n + 2)` space receives a weak homotopy equivalence from the presentation model,
  realizing a prescribed isomorphism $`\pi_{n+2}(Z) \simeq A`.
* {forward}`TauCeti.EilenbergMacLane.exists_presentation_mapHom_eq`: Hatcher's Lemma 4.31 on
  $`\pi_{n+2}` for the presentation complex, into any based space.
* {forward}`TauCeti.EilenbergMacLane.exists_killHomotopyGroups_presentation_mapHom_eq`: every
  homomorphism out of $`\pi_{n+2}(K)` into $`\pi_{n+2}(Z, z)` is induced by a based map when the
  homotopy groups of $`Z` vanish above dimension $`n + 2`.
* {forward (full := TauCeti.EilenbergMacLane.exists_killHomotopyGroups_presentation_mapHom_eq_and_isWeakHomotopyEquivalence)}`exists_killHomotopyGroups_presentation_mapHom_eq_and_isWeakHomotopyEquivalence`
  (in TauCeti.EilenbergMacLane): every isomorphism of $`\pi_{n+2}(K)` with $`\pi_{n+2}` of a
  $`K(G, n + 2)` space $`Z` is induced by a weak homotopy equivalence $`K \longrightarrow Z`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, Lemma 4.31 and Proposition 4.30.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Topology

namespace TauCeti

namespace EilenbergMacLane

variable {A : Type} [AddCommGroup A] {n : ℕ}
  {ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
    (sphereWedge A (n + 2)) →ₗ[ℤ] A}
  {Z : TopCat.{0}} {z : Z}

/-- *Maps out of the presentation complex* (Hatcher, Lemma 4.31). Let {lean}`Z` be a space whose
homotopy groups $`\pi_k(Z, z)` vanish for $`k < n + 2`. For every homomorphism
$`\theta : A \to H_{n+2}(Z; \mathbb{Z})` there is a map $`f` from the presentation complex to
{lean}`Z`, sending its base point to {lean}`z`, whose restriction to the wedge of spheres induces
$`\theta \circ \psi` on $`H_{n+2}`. -/
theorem exists_singularHomologyMap_cellAttachmentIncl_comp_eq
    (hZ : ∀ k < n + 2, Subsingleton (π_ k Z z))
    (θ : A →ₗ[ℤ] ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj Z) :
    ∃ f : presentation A n ψ ⟶ Z, f (presentationBase A n ψ) = z ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).map
        (cellAttachmentIncl (relationAttach A n ψ) ≫ f)).hom = θ ∘ₗ ψ := by
  -- Send the generator spheres to representatives of the prescribed classes.
  obtain ⟨g, hg, hgθ⟩ := exists_sphereWedge_singularHomologyMap_eq hZ (θ ∘ₗ ψ)
  -- The map induced by `g` kills the kernel of `ψ`, so `g` extends over the relation cells.
  obtain ⟨f, hf⟩ := (exists_cellAttachmentIncl_comp_eq_iff hZ g).2 fun h hh ↦ by
    rw [hgθ, LinearMap.comp_apply, LinearMap.mem_ker.1 hh, map_zero]
  refine ⟨f, ?_, ?_⟩
  · rw [presentationBase, ← ConcreteCategory.comp_apply, hf, hg]
  · rw [hf, hgθ]

/-- *Uniqueness of $`K(A, n + 2)`* (Hatcher, Proposition 4.30). Let {lean}`ψ` be surjective, let
{lean}`Z` be a $`K(G, n + 2)` space and let $`\theta : A \to H_{n+2}(Z; \mathbb{Z})` be bijective.
There is a weak homotopy equivalence $`F` from the presentation model
{lean}`killHomotopyGroups (n + 3) (presentation A n ψ)` of $`K(A, n + 2)` to {lean}`Z`, sending the
base point to {lean}`z`, whose restriction to the wedge of spheres induces $`\theta \circ \psi` on
$`H_{n+2}`. -/
theorem exists_isWeakHomotopyEquivalence_killHomotopyGroups_presentation
    (hψ : Function.Surjective ψ) {G : Type*} [Group G]
    (hZ : IsEilenbergMacLaneSpace G (n + 2) Z z)
    {θ : A →ₗ[ℤ] ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj Z} (hθ : Function.Bijective θ) :
    ∃ F : killHomotopyGroups (n + 3) (presentation A n ψ) (presentationBase A n ψ) ⟶ Z,
      F (killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ)
        (presentationBase A n ψ)) = z ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).map
        (cellAttachmentIncl (relationAttach A n ψ) ≫
          killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ) ≫ F)).hom =
        θ ∘ₗ ψ ∧
      F.hom.IsWeakHomotopyEquivalence := by
  -- Send the generator spheres to representatives of the prescribed classes.
  obtain ⟨g, hg, hgθ⟩ := exists_sphereWedge_singularHomologyMap_eq
    (fun k hk ↦ hZ.subsingleton_homotopyGroup hk.ne) (θ ∘ₗ ψ)
  -- Since `θ` is bijective, the map induced by `g` is onto with kernel the kernel of `ψ`.
  obtain ⟨F, hF, hFw⟩ := exists_killHomotopyGroupsIncl_comp_eq_and_isWeakHomotopyEquivalence g
    (hg ▸ hZ) (by rw [hgθ, LinearMap.ker_comp, LinearMap.ker_eq_bot.2 hθ.injective,
      Submodule.comap_bot]) (by rw [hgθ, LinearMap.coe_comp]; exact hθ.surjective.comp hψ)
  refine ⟨F, ?_, ?_, hFw⟩
  · -- The base point of the presentation complex is the image of that of the wedge.
    have h := ConcreteCategory.congr_hom hF (sphereWedgeBase A (n + 2))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hg] at h
    exact h
  · rw [hF, hgθ]

/-! ### Realizing homomorphisms on $`\pi_{n+2}` -/

/-- *Every homomorphism out of $`\pi_{n+2}` of the presentation complex is induced by a based map*
(Hatcher, Lemma 4.31). For every homomorphism $`\varphi : \pi_{n+2}(Y) \to \pi_{n+2}(Z, z)` out of
the homotopy group of the presentation complex $`Y = \operatorname{presentation}(A, n, \psi)`,
into any based space, there is a based map $`Y \longrightarrow Z` inducing {lean}`φ`. -/
theorem exists_presentation_mapHom_eq
    (φ : HomotopyGroup (Fin (n + 2)) (presentation A n ψ) (presentationBase A n ψ) →*
      HomotopyGroup (Fin (n + 2)) Z z) :
    ∃ (g : presentation A n ψ ⟶ Z) (hg : g (presentationBase A n ψ) = z),
      HomotopyGroup.mapHom g.hom hg = φ := by
  let i := cellAttachmentIncl (relationAttach A n ψ)
  -- Realize `φ` on the wedge, after the surjection `πₙ₊₂(W) → πₙ₊₂(Y)`.
  obtain ⟨gW, hgW, hφ⟩ := exists_sphereWedge_mapHom_eq (ι := A) (n := n)
    (φ.comp (HomotopyGroup.mapHom (N := Fin (n + 2)) i.hom rfl))
  -- The realizing map kills every class that dies in `Y`, so it extends over the relation cells.
  have hker : (HomotopyGroup.mapHom (N := Fin (n + 2)) i.hom rfl).ker ≤
      (HomotopyGroup.mapHom gW.hom hgW).ker := by
    rw [hφ, ← MonoidHom.comap_ker]
    exact fun a ha ↦ by rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 ha]; exact one_mem _
  have hnull (r : Relation A n ψ) : (relationAttach A n ψ r ≫ gW).hom.Nullhomotopic :=
    i.nullhomotopic_comp_of_ker_le gW rfl hgW hker _ <| by
      rw [TopCat.hom_comp]
      exact cellAttachment_attachingMap_nullhomotopic _ r
  obtain ⟨g, hig⟩ := (exists_cellAttachmentIncl_comp_eq_iff_nullhomotopic _ gW).2 hnull
  have hg : g (presentationBase A n ψ) = z := by
    rw [presentationBase, ← ConcreteCategory.comp_apply, hig]
    exact hgW
  refine ⟨g, hg, MonoidHom.ext fun a ↦ ?_⟩
  -- Both sides agree after the surjection `πₙ₊₂(W) → πₙ₊₂(Y)`.
  obtain ⟨b, rfl⟩ := surjective_homotopyGroupMap_cellAttachmentIncl (relationAttach A n ψ)
    (N := Fin (n + 2)) (by simp) (sphereWedgeBase A (n + 2)) a
  have := congrArg (· b) hφ
  simp only [HomotopyGroup.mapHom_apply, MonoidHom.comp_apply] at this ⊢
  rw [← this]
  exact congrFun (HomotopyGroup.map_comp_map_of_comp_eq (by rw [← TopCat.hom_comp, hig]) hg rfl
    hgW) b

/-- *Maps out of the presentation model of $`K(A, n + 2)` realize every homomorphism on
$`\pi_{n+2}`.* Let $`K` be the presentation complex with its homotopy groups above dimension
$`n + 2` killed. If the homotopy groups $`\pi_k(Z, z)` vanish for every $`k \ge n + 3`, every
homomorphism $`\pi_{n+2}(K) \to \pi_{n+2}(Z, z)` is induced by a based map $`K \longrightarrow Z`.
-/
theorem exists_killHomotopyGroups_presentation_mapHom_eq
    (hZ : ∀ k, n + 3 ≤ k → Subsingleton (π_ k Z z))
    (φ : HomotopyGroup (Fin (n + 2))
        (killHomotopyGroups (n + 3) (presentation A n ψ) (presentationBase A n ψ))
        (killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ)
          (presentationBase A n ψ)) →*
      HomotopyGroup (Fin (n + 2)) Z z) :
    ∃ (F : killHomotopyGroups (n + 3) (presentation A n ψ) (presentationBase A n ψ) ⟶ Z)
      (hF : F (killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ)
        (presentationBase A n ψ)) = z),
      HomotopyGroup.mapHom F.hom hF = φ := by
  let j := killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ)
  -- Realize `φ` on the presentation complex, after the isomorphism induced by its inclusion, and
  -- extend over the higher cells.
  obtain ⟨g, hg, hgφ⟩ := exists_presentation_mapHom_eq
    (φ.comp (HomotopyGroup.mapHom (N := Fin (n + 2)) j.hom rfl))
  obtain ⟨F, hF⟩ := g.exists_killHomotopyGroupsIncl_comp_eq (by rw [hg]; exact hZ)
  have hFz : F (j (presentationBase A n ψ)) = z := by
    rw [← ConcreteCategory.comp_apply, hF, hg]
  refine ⟨F, hFz, MonoidHom.ext fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (bijective_homotopyGroupMap_killHomotopyGroupsIncl (n + 3)
    (presentation A n ψ) (presentationBase A n ψ) (N := Fin (n + 2)) (by simp)).2 a
  have := congrArg (· b) hgφ
  simp only [HomotopyGroup.mapHom_apply, MonoidHom.comp_apply] at this ⊢
  rw [← this]
  exact congrFun (HomotopyGroup.map_comp_map_of_comp_eq (by rw [← TopCat.hom_comp, hF]) hFz rfl
    hg) b

/-- *The presentation model maps to every $`K(G, n + 2)` space by a weak homotopy equivalence
realizing any isomorphism on $`\pi_{n+2}`.* Let $`K` be the space obtained from the presentation
complex by killing its homotopy groups above dimension $`n + 2`. For a $`K(G, n + 2)` space
{lean}`Z` and an isomorphism $`\varphi : \pi_{n+2}(K) \simeq_{*} \pi_{n+2}(Z, z)`, there is a based
weak homotopy equivalence $`K \longrightarrow Z` inducing {lean}`φ`. Here {lean}`ψ` need not be
surjective. -/
theorem exists_killHomotopyGroups_presentation_mapHom_eq_and_isWeakHomotopyEquivalence
    {G : Type*} [Group G] (hZ : IsEilenbergMacLaneSpace G (n + 2) Z z)
    (φ : HomotopyGroup (Fin (n + 2))
        (killHomotopyGroups (n + 3) (presentation A n ψ) (presentationBase A n ψ))
        (killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ)
          (presentationBase A n ψ)) ≃*
      HomotopyGroup (Fin (n + 2)) Z z) :
    ∃ (F : killHomotopyGroups (n + 3) (presentation A n ψ) (presentationBase A n ψ) ⟶ Z)
      (hF : F (killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ)
        (presentationBase A n ψ)) = z),
      HomotopyGroup.mapHom F.hom hF = φ.toMonoidHom ∧ F.hom.IsWeakHomotopyEquivalence := by
  obtain ⟨F, hF, hFφ⟩ := exists_killHomotopyGroups_presentation_mapHom_eq
    (fun _ hk ↦ hZ.subsingleton_homotopyGroup (by omega)) φ.toMonoidHom
  -- The space `K` is a `K(πₙ₊₂(Y), n + 2)`, whether or not `ψ` is surjective.
  have hK := isEilenbergMacLaneSpace_killHomotopyGroups (n + 2) (presentation A n ψ)
    (presentationBase A n ψ) fun k _ hk ↦ subsingleton_homotopyGroup_presentation A n ψ k hk
  refine ⟨F, hF, hFφ, (hK.isWeakHomotopyEquivalence_iff hZ hF).2 ?_⟩
  have h : HomotopyGroup.map (N := Fin (n + 2)) F.hom hF = φ := congrArg (⇑) hFφ
  rw [h]
  exact φ.bijective

end EilenbergMacLane

open EilenbergMacLane in
/-- *Every $`K(A, n + 2)` space receives a weak homotopy equivalence from the presentation model.*
For a surjection $`\psi : H_{n+2}(W; \mathbb{Z}) \to A` from the homology of the wedge of spheres, a
$`K(G, n + 2)` space {lean}`Z` and an isomorphism $`e : \pi_{n+2}(Z, z) \simeq A` (making {lean}`Z`
a $`K(A, n + 2)` space), there is a weak homotopy equivalence $`F` from
{lean}`killHomotopyGroups (n + 3) (presentation A n ψ)` to {lean}`Z` sending the base point to
{lean}`z` and realizing {lean}`e`: its restriction to the wedge induces $`\theta \circ \psi` on
$`H_{n+2}`, where $`\theta : A \simeq \pi_{n+2}(Z, z) \simeq H_{n+2}(Z; \mathbb{Z})` is $`e^{-1}`
followed by the Hurewicz isomorphism. So any two $`K(A, n + 2)` spaces have the same weak homotopy
type. -/
theorem IsEilenbergMacLaneSpace.exists_isWeakHomotopyEquivalence_killHomotopyGroups
    {A : Type} [AddCommGroup A] {n : ℕ}
    {Z : TopCat.{0}} {z : Z} {G : Type*} [Group G] (hZ : IsEilenbergMacLaneSpace G (n + 2) Z z)
    (e : π_ (n + 2) Z z ≃* Multiplicative A)
    {ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (sphereWedge A (n + 2)) →ₗ[ℤ] A} (hψ : Function.Surjective ψ) :
    ∃ F : killHomotopyGroups (n + 3) (presentation A n ψ) (presentationBase A n ψ) ⟶ Z,
      F (killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ)
        (presentationBase A n ψ)) = z ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).map
        (cellAttachmentIncl (relationAttach A n ψ) ≫
          killHomotopyGroupsIncl (n + 3) (presentation A n ψ) (presentationBase A n ψ) ≫ F)).hom =
        ((MulEquiv.toAdditive e.symm).trans (HomotopyGroup.hurewiczAddEquiv fun _ hk ↦
          hZ.subsingleton_homotopyGroup hk.ne)).toIntLinearEquiv.toLinearMap ∘ₗ ψ ∧
      F.hom.IsWeakHomotopyEquivalence :=
  exists_isWeakHomotopyEquivalence_killHomotopyGroups_presentation hψ hZ
    ((MulEquiv.toAdditive e.symm).trans _).bijective

end TauCeti
