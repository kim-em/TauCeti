/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivalences in functor quasicategories are detected pointwise

Let $`C` be a quasicategory and $`K` a simplicial set. An edge $`\alpha : F \longrightarrow G` of
the functor quasicategory $`\operatorname{Fun}(K, C) = (\operatorname{ihom} K)(C)` is a natural
transformation between two maps $`K \longrightarrow C`, and its component at a vertex $`x` of $`K`
is its image under evaluation at $`x` ({forward_lean}`SSet.evalAt x C`). The main result of this
file is that $`\alpha` is an equivalence of $`\operatorname{Fun}(K, C)` exactly when all of its
components are equivalences of $`C`. This is the input for treating natural transformations with
invertible components as equivalences of functors, as needed for mapping spaces of functor
quasicategories and for the comparison of categorical equivalences with fully faithful and
essentially surjective maps. In particular, the edge of $`\operatorname{Fun}(N A, X)` induced by a
natural transformation of functors $`A \Rightarrow B` and a map $`N B \longrightarrow X` is an
equivalence exactly when the map sends the components of the natural transformation to equivalences.

The proof uses Joyal's characterization of equivalences by special outer horns
({name}`SSet.Edge.isEquivalence_iff_hornFilling_zero`): a horn
$`\Lambda[m + 2, 0] \longrightarrow \operatorname{Fun}(K, C)` with initial edge $`\alpha` is a
family of horns of $`C` parametrized by $`K`, and the initial edge of the horn at $`x` is the
component of $`\alpha` at $`x`. Such families can be filled when every member has an invertible
initial edge, by the parametrized form of Joyal's theorem
({name}`SSet.Quasicategory.exists_lift_pre_horn_zero`).

## Main results

* {forward}`SSet.Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt`: an edge of
  $`\operatorname{Fun}(K, C)` is an equivalence exactly when its components at all vertices of $`K`
  are.
* {forward}`CategoryTheory.NatTrans.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff`:
  the edge of $`\operatorname{Fun}(N A, X)` induced by a natural transformation $`\theta` and a map
  $`L : N B \longrightarrow X` is an equivalence exactly when $`L` sends every component of
  $`\theta` to an equivalence.

## References

* J. Lurie, _Kerodon_, Theorem 4.4.4.4.
* A. Joyal, _Quasi-categories and Kan complexes_, J. Pure Appl. Algebra 175 (2002).
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

variable {C : SSet.{u}}

namespace Edge

/-- *Equivalences of functors are detected pointwise* (Kerodon Theorem 4.4.4.4). Let {lean}`C` be a
quasicategory and {lean}`K` a simplicial set. An edge {lean}`α` of the functor quasicategory
$`\operatorname{Fun}(K, C)`, that is a natural transformation between maps $`K \longrightarrow C`,
is an equivalence exactly when its component at every vertex $`x` of {lean}`K`, its image under
evaluation at $`x`, is an equivalence of {lean}`C`. -/
theorem isEquivalence_iff_forall_isEquivalence_map_evalAt [Quasicategory C] {K : SSet.{u}}
    {F G : ((ihom K).obj C) _⦋0⦌} (α : Edge F G) :
    α.IsEquivalence ↔ ∀ x : K _⦋0⦌, (α.map (evalAt x C)).IsEquivalence := by
  refine ⟨fun h x ↦ h.map _, fun h ↦ (isEquivalence_iff_hornFilling_zero α).2 fun m σ₀ hσ₀ ↦ ?_⟩
  -- The horn `σ₀` of `Fun(K, C)` is a family of horns of `C` parametrized by `K`; the horn at a
  -- vertex `x` is `σ₀` followed by evaluation at `x`, whose initial edge is `α` at `x`.
  let φ : K ⟶ (ihom (Λ[m + 2, 0] : SSet.{u})).obj C := ihomSwapEquiv _ _ _ σ₀
  obtain ⟨l, -, hl⟩ := Quasicategory.exists_lift_pre_horn_zero (initial.to K) (initial.to _) φ
    (initial.hom_ext _ _) fun x ↦ (isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
      (e' := α.map (evalAt x C)) (by
        rw [ihomObj₀Equiv_ihomSwapEquiv_app]; exact congrArg ((evalAt x C).app _) hσ₀)).2 (h x)
  exact ⟨ihomSwapEquiv _ _ _ l,
    (comp_ihomSwapEquiv_eq_of_comp_pre Λ[m + 2, 0].ι (g := σ₀) hl).symm⟩

end Edge

end SSet

namespace CategoryTheory.NatTrans

open SSet

variable {A B : Type u} [Category.{v} A] [Category.{v} B] {F G : A ⥤ B}

/-- The edge of the functor quasicategory $`\operatorname{Fun}(N A, X)` from {lean}`nerveMap F ≫ L`
to {lean}`nerveMap G ≫ L` induced by a natural transformation $`\theta : F \longrightarrow G` and a
map $`L : N B \longrightarrow X` to a quasicategory is an equivalence exactly when {lean}`L` sends
every component of {lean}`θ` to an equivalence of {lean}`X`. -/
theorem isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff (θ : F ⟶ G)
    {X : SSet.{max u v}} [Quasicategory X] (L : nerve B ⟶ X) :
    ((ihomEdgeEquiv _ _).symm (θ.nerveHomotopy.postcomp L)).IsEquivalence ↔
      ∀ a, ((nerve.edgeMk (θ.app a)).map L).IsEquivalence := by
  -- The component at a vertex `x` is the image under `L` of the vertical edge over `x`.
  have hx (x : (nerve A) _⦋0⦌) :
      (((ihomEdgeEquiv _ _).symm (θ.nerveHomotopy.postcomp L)).map (evalAt x X)).edge =
        L.app _ (θ.nerveHomotopy.h.app _ (verticalEdge x)) := by
    rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.postcomp_h, ← yonedaEquiv_lift_const_id]
    -- `yonedaEquiv_comp`, twice, which holds by `rfl`.
    rfl
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  refine (nerveEquiv.symm.forall_congr fun a ↦ Edge.isEquivalence_iff_of_edge_eq ?_).symm
  exact (Edge.map_edge _ _).trans
    ((congrArg (L.app _) (nerveHomotopy_h_app_verticalEdge θ a)).symm.trans (hx _).symm)

end CategoryTheory.NatTrans
