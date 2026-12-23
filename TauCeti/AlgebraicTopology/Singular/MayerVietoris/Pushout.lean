/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.CategoryTheory.Abelian.CommSq.Basic

set_option doc.verso true

/-!
# When singular homology sends an open cover to a pushout

For two open sets $`U` and $`V` covering $`X`, the inclusion square of $`U \cap V`, $`U`, $`V` and
$`X` becomes a pushout on $`H_0`. On $`H_{m+1}` it becomes a pushout exactly when the Mayer–Vietoris
map $`(i_U, -i_V)` from $`H_m(U \cap V)` is mono. In particular either component being mono
suffices.

This lets one compute the homology of the union by a universal property. For example, if
$`U \cap V \longrightarrow U` induces isomorphisms in all degrees, then so does
$`V \longrightarrow X`.

This argument adapts a private Lean proof written by Codex for Ben Mares during his attempts to
formalize the [preprint by Ben Mares, Yuta Nozaki and Masaki
Taniguchi](https://arxiv.org/abs/2609.15415). It uses the exact sequence in
{name}`TopCat.mayerVietoris_exact₁` through {name}`TopCat.mayerVietoris_exact₃` and the pushout
criterion {name}`CategoryTheory.IsPushout.of_exact_shortComplex`, which uses
{name}`CategoryTheory.CommSq.isColimitEquivIsColimitCokernelCofork`.
-/

public section

open CategoryTheory Limits AlgebraicTopology TopCat

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

local notation "H" n:max => Functor.obj (singularHomologyFunctor C n) R

include hU hV hUV

-- Exactness at the biproduct leaves only the epimorphism condition for the cokernel.
private lemma isPushout_singularHomologyFunctor_map_iff_epi (n : ℕ) :
    IsPushout
      ((H n).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      ((H n).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
      ((H n).map (ofHom (ContinuousMap.subtypeVal U)))
      ((H n).map (ofHom (ContinuousMap.subtypeVal V))) ↔
    Epi (SSet.mayerVietorisFromBiprod R (toSSet.map (ofHom (ContinuousMap.subtypeVal U)))
      (toSSet.map (ofHom (ContinuousMap.subtypeVal V))) n) := by
  let sq := (commSq_ofHom_inter U V).map (H n)
  have e : sq.shortComplex ≅ ShortComplex.mk _ _
      (SSet.mayerVietorisToBiprod_fromBiprod R ((commSq_ofHom_inter U V).map toSSet) n) := by
    -- The objects agree by the definition of singular homology. Compare the two differentials.
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ <;>
      dsimp only [CommSq.shortComplex, Iso.refl_hom] <;>
      simp only [mayerVietorisToBiprod_eq_lift, mayerVietorisFromBiprod_eq_desc] <;>
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  have h := ShortComplex.exact_and_epi_g_iff_of_iso e
  constructor
  · intro hp
    exact (h.mp ⟨hp.exact_shortComplex, hp.epi_shortComplex_g⟩).2
  · intro hepi
    obtain ⟨hex, _⟩ := h.mpr ⟨mayerVietoris_exact₂ R hU hV hUV n, hepi⟩
    exact IsPushout.of_exact_shortComplex sq hex

/-- Singular homology in degree zero sends the inclusion square of a binary open cover to a
pushout, with no connectedness assumptions. -/
theorem isPushout_singularHomologyFunctor_map_zero :
    IsPushout
      ((H 0).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      ((H 0).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
      ((H 0).map (ofHom (ContinuousMap.subtypeVal U)))
      ((H 0).map (ofHom (ContinuousMap.subtypeVal V))) :=
  (isPushout_singularHomologyFunctor_map_iff_epi R hU hV hUV 0).mpr
    (epi_mayerVietorisFromBiprod_zero R hUV)

/-- Singular homology in degree $`m + 1` sends the inclusion square of a binary open cover to a
pushout if and only if the signed pair of inclusion maps in degree {lean}`m` is mono. -/
theorem isPushout_singularHomologyFunctor_map_succ_iff (m : ℕ) :
    IsPushout
      ((H (m + 1)).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      ((H (m + 1)).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
      ((H (m + 1)).map (ofHom (ContinuousMap.subtypeVal U)))
      ((H (m + 1)).map (ofHom (ContinuousMap.subtypeVal V))) ↔
    Mono (biprod.lift
      ((H m).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      (-((H m).map (ofHom (ContinuousMap.inclusion
        (Set.inter_subset_right (s := U) (t := V))))))) := by
  rw [isPushout_singularHomologyFunctor_map_iff_epi R hU hV hUV,
    ← mayerVietorisToBiprod_eq_lift R _ _ m]
  -- Both conditions are equivalent to vanishing of the same connecting morphism.
  exact (mayerVietoris_exact₃ R hU hV hUV (m + 1) m).epi_f_iff.trans
    (mayerVietoris_exact₁ R hU hV hUV (m + 1) m).mono_g_iff.symm

end TauCeti
