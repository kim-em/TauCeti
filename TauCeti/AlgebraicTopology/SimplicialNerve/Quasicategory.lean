/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import TauCeti.AlgebraicTopology.SimplicialNerve.HornThickening.Gluing
import scripts.DocRoles

set_option doc.verso true

/-!
# The simplicial nerve of a locally Kan simplicial category is a quasicategory

Let $`C` be a simplicial category all of whose mapping simplicial sets are Kan complexes. We show
that its simplicial (homotopy coherent) nerve {name}`CategoryTheory.SimplicialNerve` $`C` is a
quasicategory. This is the basic source of quasicategories from simplicial categories, for instance
from simplicial categories of Kan complexes or of fibrant-cofibrant objects of a simplicial model
category.

An $`m`-simplex of {name}`CategoryTheory.SimplicialNerve` $`C` is a simplicial functor
$`C[\Delta^m] \to C` out of the simplicial thickening of {forward_lean}`Fin (m + 1)`. A map
$`\sigma_0 \colon \Lambda[n + 2, i] \to` {name}`CategoryTheory.SimplicialNerve` $`C` from an inner
horn has faces $`\sigma(j) \colon C[\Delta^{n+1}] \to C` for $`j \ne i`, which agree on the faces of
codimension two. We glue them to a simplicial functor $`C[\Lambda^{n+2}_i] \to C` out of the
rigidified horn {name}`TauCeti.HornThickening` by {name}`TauCeti.HornThickening.exists_desc`, extend
it to $`C[\Delta^{n+2}]` by {name}`TauCeti.HornThickening.exists_extension`, and obtain a filler of
$`\sigma_0`.

## Main declarations

* {forward}`CategoryTheory.SimplicialNerve.quasicategory`: the simplicial nerve of a simplicial
  category whose mapping simplicial sets are Kan complexes is a quasicategory.

## References

* J. Lurie, _Higher Topos Theory_, Proposition 1.1.5.10.
-/

public section

open CategoryTheory EnrichedCategory

universe v u

namespace CategoryTheory.SimplicialNerve

open TauCeti

/-- The simplicial nerve of a simplicial category whose mapping simplicial sets are Kan complexes
is a quasicategory. -/
instance quasicategory (C : Type u) [Category.{v} C] [SimplicialCategory C]
    [∀ a b : C, SSet.KanComplex (a ⟶[SSet] b)] : SSet.Quasicategory (SimplicialNerve C) := by
  refine SSet.quasicategory_of_filler _ fun n i σ₀ h₀ h₁ ↦ ?_
  have key (j : Fin (n + 3)) (hj : j ≠ i) (m : Fin (n + 2)) :
      SSet.yonedaEquiv (SSet.stdSimplex.δ m ≫ SSet.horn.ι i j hj ≫ σ₀) =
        (SimplicialNerve C).δ m (σ₀.app _ (SSet.horn.face i j hj)) := by
    rw [← SSet.yonedaEquiv.symm_apply_apply (SSet.horn.ι i j hj ≫ σ₀),
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      SSet.horn.yonedaEquiv_ι]
  obtain ⟨F, hF⟩ := HornThickening.exists_desc h₀ h₁ (fun j hj ↦ σ₀.app _ (SSet.horn.face i j hj))
    fun j k hj hk hjk ↦ by
      have := congrArg SSet.yonedaEquiv
        ((SSet.horn.isCompatible_iff _).1 (SSet.horn.IsCompatible.of_hom σ₀) j k hj hk hjk)
      rwa [key, key] at this
  obtain ⟨G, hG⟩ := HornThickening.exists_extension (c := (⟨i⟩ : ULift.{v} (Fin (n + 3))))
    (bot_lt_iff_ne_bot.2 fun h ↦ h₀.ne' (congrArg ULift.down h))
    (lt_top_iff_ne_top.2 fun h ↦ h₁.ne (congrArg ULift.down h)) F
  refine ⟨G, fun j hj ↦ ?_⟩
  -- The `j`-th face of `G` is `G` precomposed with the coface functor, by definition of the
  -- simplicial nerve, and composition of simplicial functors is associative by definition.
  rw [← hF j hj, ← hG]
  exact (congrArg (fun F ↦ EnrichedFunctor.comp SSet F G) (HornThickening.δ_comp_ι j hj)).symm

end CategoryTheory.SimplicialNerve

end
