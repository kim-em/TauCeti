/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.SingleObj
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear functors preserve invariants of finite groups of invertible order

A functor $`J` from {name}`CategoryTheory.SingleObj` $`G` to $`C` is an object of $`C` with an
action of $`G`, and a limit of $`J` is the object of invariants of that action. Let $`G` be a finite
group whose order is a unit of a commutative ring $`k`, and let $`C` be a $`k`-linear category. The
averaging map $`|G|^{-1} \cdot \sum_{g \in G} J(g)` is a cone over the action
({name}`CategoryTheory.Limits.SingleObj.averageCone`), and its lift to a limit cone retracts the
acted-on object onto the invariants. This retraction is described by equations between morphisms,
which every additive $`k`-linear functor preserves. So every such functor $`F` sends a limit cone
over an action of $`G` to a limit cone
({forward}`CategoryTheory.Limits.SingleObj.isLimitMapConeOfIsUnit`): it preserves limits of shape
{forward_lean (ns := CategoryTheory.Limits.SingleObj)}`SingleObj G`
({forward}`CategoryTheory.Limits.SingleObj.preservesLimitsOfShape_of_isUnit`), that is,
$`F(V^G) \cong F(V)^G`.

For instance, a cohomology theory that is a $`k`-linear functor of its coefficients commutes with
invariants of finite groups of invertible order, which is how cohomology of a quotient by a finite
group is computed from the cohomology of the total space. The hypothesis on the order is needed:
over $`\mathbb{Z}`, the functor $`- \otimes \mathbb{Z}/2` sends the invariants $`0` of
$`\mathbb{Z}/2` acting on $`\mathbb{Z}` by $`-1` to $`0`, while $`\mathbb{Z}/2` acts trivially on
$`\mathbb{Z} \otimes \mathbb{Z}/2 = \mathbb{Z}/2`, whose invariants are $`\mathbb{Z}/2`.

## Main results

* {forward}`CategoryTheory.Limits.SingleObj.isLimitMapConeOfIsUnit`: an additive $`k`-linear functor
  sends a limit cone over an action of a finite group whose order is a unit of $`k` to a limit cone.
* {forward}`CategoryTheory.Limits.SingleObj.preservesLimitsOfShape_of_isUnit`: such a functor
  preserves limits of shape {forward_lean (ns := CategoryTheory.Limits.SingleObj)}`SingleObj G`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.G, Proposition 3G.1, for the averaging argument.
* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, arXiv:1309.2370v6, Appendix A, Lemma A.4.9, where Čech cohomology
  is shown to commute with the invariants of a finite group whose order is invertible.
-/

public section

namespace CategoryTheory.Limits.SingleObj

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
  {k : Type*} [CommRing k] [Linear k C] [Linear k D]
  {G : Type*} [Group G] [Fintype G] (hG : IsUnit (Fintype.card G : k))

/-- *Linear functors preserve invariants.* Let {lean}`G` be a finite group whose order is a unit of
{lean}`k`. An additive {lean}`k`-linear functor {lean}`F` sends a limit cone {lean}`c` over an
action {lean}`J` of {lean}`G`, that is, the inclusion of the invariants, to a limit cone over
{lean}`J ⋙ F`: {lean}`F` of the invariants of {lean}`J` are the invariants of {lean}`J ⋙ F`. A cone
$`s` over {lean}`J ⋙ F` factors through {lean}`F.mapCone c` by the image under {lean}`F` of the
averaging retraction. -/
noncomputable def isLimitMapConeOfIsUnit (F : C ⥤ D) [F.Additive] [F.Linear k]
    {J : SingleObj G ⥤ C} {c : Cone J} (hc : IsLimit c) : IsLimit (F.mapCone c) where
  lift s := s.π.app (SingleObj.star G) ≫ F.map (hc.lift (averageCone hG J))
  fac s Y := by
    obtain rfl : Y = SingleObj.star G := rfl
    simp [← F.map_comp, Preadditive.comp_sum, ← Functor.comp_map, s.w,
      ← Nat.cast_smul_eq_nsmul k, smul_smul]
  uniq s m hm := by
    rw [← hm (SingleObj.star G), Functor.mapCone_π_app, Category.assoc, ← F.map_comp,
      π_comp_lift_averageCone hG hc, F.map_id]
    exact (Category.comp_id m).symm

include hG in
/-- *Linear functors commute with invariants.* For a finite group {lean}`G` whose order is a unit of
{lean}`k`, every additive {lean}`k`-linear functor preserves limits of shape {lean}`SingleObj G`: it
sends the invariants of an action of {lean}`G` to the invariants of the induced action. -/
theorem preservesLimitsOfShape_of_isUnit (F : C ⥤ D) [F.Additive] [F.Linear k] :
    PreservesLimitsOfShape (SingleObj G) F :=
  ⟨⟨fun hc ↦ ⟨isLimitMapConeOfIsUnit hG F hc⟩⟩⟩

end CategoryTheory.Limits.SingleObj
