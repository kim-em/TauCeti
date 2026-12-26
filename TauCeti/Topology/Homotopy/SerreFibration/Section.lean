/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.Homotopy.Affine
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Serre fibrations with a section

Let $`p : E \to B` be a Serre fibration with a section $`s`, and let $`e = s(b)` be the base point
of the fibre $`F = p^{-1}(b)`. Then $`p` induces a split surjection $`\pi_n(E, e) \to \pi_n(B, b)`
in every degree ({forward}`TauCeti.TopCat.surjective_homotopyGroupMap_of_section`), so every
boundary map $`\pi_{n+1}(B, b) \to \pi_n(F, e)` of the exact homotopy sequence is trivial
({forward}`TauCeti.TopCat.fibrationBoundary_eq_of_section`), and the fibre inclusion is injective on
homotopy groups in positive degrees
({forward}`TauCeti.TopCat.injective_homotopyGroupMap_fiberι_of_section`). Together with exactness at
$`\pi_n(E, e)` ({name}`TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff`), the long exact
sequence thus breaks into split short exact sequences of groups

$`1 \to \pi_n(F, e) \to \pi_n(E, e) \to \pi_n(B, b) \to 1`, $`n \ge 1`.

For example, evaluation of free loops at a point of the circle has the section by constant loops,
which splits the homotopy groups of the free loop space into those of the space and of its based
loop space.

Over a disk, sections exist in abundance: a Serre fibration over the closed unit ball of a
finite-dimensional real normed space has a section through the path component of every point of the
fibre over the centre ({forward}`TauCeti.TopCat.exists_section_of_mem_serreFibrations_closedBall`),
obtained by lifting the straight-line contraction of the disk
({name}`TauCeti.HasHomotopyLiftingProperty.exists_section`).

## References

* A. Hatcher, _Algebraic Topology_, Section 4.2, the long exact sequence of a fibration.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter IV.8.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {b : B} {e : p.fiber b} {N : Type*}
  {s : B ⟶ E}

/-- *A section makes the projection surjective on homotopy groups.* If {lean}`s` is a section of
{lean}`p` through {lean}`e`, then {lean}`p` induces a surjection $`\pi_n(E, e) \to \pi_n(B, b)`,
split by the map induced by {lean}`s`. -/
theorem surjective_homotopyGroupMap_of_section (hs : s ≫ p = 𝟙 B) (hsb : s b = e.val) :
    Function.Surjective
      (HomotopyGroup.map (N := N) p.hom (Set.mem_singleton_iff.1 e.property)) := by
  have hps : p.hom.comp s.hom = ContinuousMap.id B := congrArg _root_.TopCat.Hom.hom hs
  exact fun a ↦ ⟨HomotopyGroup.map s.hom hsb a,
    HomotopyGroup.map_map_of_comp_eq_id p.hom s.hom hsb _ hps a⟩

/-- *The boundary maps of a Serre fibration with a section vanish.* If {lean}`s` is a section of
{lean}`p` through {lean}`e`, every class of $`\pi_{n+1}(B, b)` comes from {lean}`E`, so its boundary
in $`\pi_n(F, e)` is the class of the constant loop. -/
theorem fibrationBoundary_eq_of_section (hp : serreFibrations p) [Finite N] (hs : s ≫ p = 𝟙 B)
    (hsb : s b = e.val) (a : HomotopyGroup (Option N) B b) :
    fibrationBoundary hp e a = (⟦GenLoop.const⟧ : HomotopyGroup N (p.fiber b) e) :=
  (mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).1
    (surjective_homotopyGroupMap_of_section hs hsb a)

/-- *The fibre of a Serre fibration with a section injects on homotopy groups.* If {lean}`s` is a
section of {lean}`p` through {lean}`e`, the fibre inclusion induces an injection
$`\pi_n(F, e) \to \pi_n(E, e)` for $`n \ge 1`: its kernel is the image of the boundary map, which is
trivial. -/
theorem injective_homotopyGroupMap_fiberι_of_section (hp : serreFibrations p) [Finite N]
    [Nonempty N] (hs : s ≫ p = 𝟙 B) (hsb : s b = e.val) :
    Function.Injective
      (HomotopyGroup.map (N := N) (p.fiberι b).hom (_root_.TopCat.Hom.fiberι_apply p b e)) := by
  classical
  refine (injective_iff_map_eq_one
    (HomotopyGroup.mapHom (N := N) (p.fiberι b).hom (_root_.TopCat.Hom.fiberι_apply p b e))).2
    fun a ha ↦ ?_
  rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one] at ha
  obtain ⟨c, rfl⟩ := (mem_range_fibrationBoundary_iff hp).2 ha
  rw [fibrationBoundary_eq_of_section hp hs hsb, HomotopyGroup.mk_const_eq_one]

section Disk

open Metric Module

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : _root_.TopCat.{u}} {p : E ⟶ _root_.TopCat.of (closedBall (0 : V) 1)}

/-- *Sections of a Serre fibration over a disk.* A Serre fibration $`p : E \longrightarrow D^r` over
the closed unit ball of a finite-dimensional real normed space has, through the path component of
every point {lean}`y` of the fibre over the centre, a section $`s`: $`s(0)` is joined to {lean}`y`
inside that fibre. It is the end of a lift of the straight-line contraction of the disk starting at
the constant map at {lean}`y`. -/
theorem exists_section_of_mem_serreFibrations_closedBall (hp : serreFibrations p)
    (y : p.fiber ⟨0, mem_closedBall_self zero_le_one⟩) :
    ∃ (s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E) (hs : s ≫ p = 𝟙 _),
      Joined y ⟨s ⟨0, mem_closedBall_self zero_le_one⟩, ConcreteCategory.congr_hom hs _⟩ := by
  obtain ⟨φ⟩ := nonempty_homeomorph_cube_closedBall V
  have hlift : HasHomotopyLiftingProperty p (closedBall (0 : V) 1) :=
    φ.hasHomotopyLiftingProperty_iff.1 (mem_serreFibrations_iff_cube.1 hp _)
  obtain ⟨s, hs, hjoin⟩ := hlift.exists_section
    (.affineOfConvex (convex_closedBall 0 1) (.const _ _) (.id _))
    (fun t ↦ ContinuousMap.Homotopy.affineOfConvex_eq_of_eq _ t rfl) y.prop
  exact ⟨_root_.TopCat.ofHom s, ConcreteCategory.hom_ext _ _ (congrFun hs), hjoin.joined_subtype⟩

end Disk

end TauCeti.TopCat
