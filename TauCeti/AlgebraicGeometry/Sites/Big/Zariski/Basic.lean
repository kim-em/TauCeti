/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The big presheaf of a module is a Zariski sheaf

Let $`S` be a scheme and $`F` an $`\mathcal{O}_S`-module. The presheaf of modules
{name}`AlgebraicGeometry.Scheme.Modules.bigPresheaf` $`F`, which sends $`(T, h)` to
$`\Gamma(T, h^* F)`, on the big site
{forward_lean (ns := CategoryTheory)}`Over (S : AlgebraicGeometry.Scheme)` is a sheaf for the
Zariski topology ({forward}`AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_zariskiTopology`).
No quasi-coherence is needed: for an open cover $`U` of an $`S`-scheme $`T`, global sections of the
pullback of $`F` to the $`S`-scheme $`U(i)` are the sections of $`h^* F` over $`U(i)`
({name}`AlgebraicGeometry.Scheme.Modules.bijective_bigSectionsRestrictLE_ι`), so the sheaf condition
for the cover is the sheaf condition of the $`\mathcal{O}_T`-module $`h^* F`.

The Zariski sheaf property is one of the two inputs of fpqc descent of sections of quasi-coherent
modules (Stacks, Lemma 35.8.1), the other being descent along a single faithfully flat map of
affine schemes; Mathlib's {name}`AlgebraicGeometry.isSheaf_propQCTopology_iff` (Stacks, Tag 022H)
reduces fpqc sheaves on schemes to these two cases.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.isSheafFor_bigPresheaf_ofArrows_ι`: the sheaf condition
  for the inclusions of the members of an open cover of an $`S`-scheme.
* {forward}`AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_zariskiTopology`:
  {forward_lean (ns := AlgebraicGeometry.Scheme.Modules)}`bigPresheaf F` is a sheaf for the Zariski
  topology on {forward_lean (ns := CategoryTheory)}`Over (S : AlgebraicGeometry.Scheme)`.

## References

* The Stacks Project, Section 35.8, _Quasi-coherent sheaves and topologies_, Lemma 35.8.1.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} (F : S.Modules)

/-- For an open cover {lean}`U` of an {lean}`S`-scheme {lean}`T`, the presheaf
$`(T', h') \mapsto \Gamma(T', h'^* F)` satisfies the sheaf condition for the family of inclusions of
the {lean}`S`-schemes $`U(i)` into {lean}`T`. -/
theorem isSheafFor_bigPresheaf_ofArrows_ι (T : Over S) {ι : Type*} {U : ι → T.left.Opens}
    (hU : TopologicalSpace.IsOpenCover U) :
    Presieve.IsSheafFor (F.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (Presieve.ofArrows (fun i ↦ Over.mk ((U i).ι ≫ T.hom))
        (fun i ↦ (Over.homMk (U i).ι : Over.mk ((U i).ι ≫ T.hom) ⟶ T))) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  -- Read each `x i` as a section `s i` of `G = h^* F` over `U i`; compatibility of the family
  -- makes these sections agree on overlaps, so they glue in the sheaf `G` to a global section.
  let G := (pullback T.hom).obj F
  have he (V : T.left.Opens) := bijective_bigSectionsRestrictLE_ι F T.hom V rfl
  choose s hs using fun i ↦ (he (U i)).2 (x i)
  have hcompat : TopCat.Presheaf.IsCompatible G.presheaf U s := by
    intro i j
    refine (he (U i ⊓ U j)).1
      ((bigSectionsRestrict_homMk_homOfLE F T inf_le_left rfl rfl (s i)).symm.trans
        (((congrArg _ (hs i)).trans ?_).trans
          (bigSectionsRestrict_homMk_homOfLE F T inf_le_right rfl rfl (s j))))
    have hij := hx i j (Over.mk ((U i ⊓ U j).ι ≫ T.hom))
      (Over.homMk (T.left.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)) (by simp))
      (Over.homMk (T.left.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) (by simp))
      (by ext; simp)
    rw [bigPresheaf_presheaf_comp_forget_map_apply,
      bigPresheaf_presheaf_comp_forget_map_apply] at hij
    exact hij.trans (congrArg (bigSectionsRestrict F _) (hs j).symm)
  obtain ⟨t, ht, ht'⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨G.presheaf, G.isSheaf⟩ U ⊤
    (fun i ↦ homOfLE le_top) hU.iSup_eq_top.ge s hcompat
  refine ⟨t, fun i ↦ ?_, fun t' h' ↦ ht' t' fun i ↦ (he (U i)).1 ?_⟩
  · exact (bigPresheaf_presheaf_comp_forget_map_apply F _ t).trans
      ((bigSectionsRestrict_homMk_ι F T (U i) t).trans ((congrArg _ (ht i)).trans (hs i)))
  · rw [hs]
    exact (bigSectionsRestrict_homMk_ι F T (U i) t').symm.trans
      ((bigPresheaf_presheaf_comp_forget_map_apply F _ t').symm.trans (h' i))

/-- *The big presheaf of a module is a Zariski sheaf.* For every $`\mathcal{O}_S`-module {lean}`F`,
the presheaf of abelian groups $`(T, h) \mapsto \Gamma(T, h^* F)` underlying {lean}`bigPresheaf F`
is a sheaf for the Zariski topology on the big site {lean}`Over S`. -/
theorem isSheaf_bigPresheaf_zariskiTopology :
    Presheaf.IsSheaf (zariskiTopology.over S) F.bigPresheaf.presheaf := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_
  rw [isSheaf_iff_isSheaf_of_type, zariskiTopology, grothendieckTopology,
    over_toGrothendieck_eq_toGrothendieck_comap_forget,
    ← Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck, Presieve.isSheaf_pretopology]
  intro T R hR
  obtain ⟨ι, Z, g, rfl⟩ := R.exists_eq_ofArrows
  simp only [Precoverage.toPretopology_toPrecoverage, Precoverage.mem_comap_iff,
    Presieve.map_ofArrows, ofArrows_mem_precoverage_iff, Over.forget_map] at hR
  obtain ⟨hsurj, hopen⟩ := hR
  let U (i : ι) : T.left.Opens := (g i).left.opensRange
  have hU : TopologicalSpace.IsOpenCover U := by
    refine .mk (top_le_iff.mp fun x _ ↦ ?_)
    obtain ⟨i, y, rfl⟩ := hsurj x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, y, rfl⟩
  -- Each `g i` is an isomorphism onto the `S`-scheme `U i` followed by the inclusion of
  -- `U i`.
  let e (i : ι) : Z i ≅ Over.mk ((U i).ι ≫ T.hom) :=
    Over.isoMk (g i).left.isoOpensRange (by simp [U])
  have hg : g = fun i ↦ (e i).hom ≫ Over.homMk (U i).ι := by
    ext i : 2
    simp [e, U]
  rw [hg]
  exact (Presieve.isSheafFor_ofArrows_comp_iff _ e).mpr (isSheafFor_bigPresheaf_ofArrows_ι F T hU)

end AlgebraicGeometry.Scheme.Modules
