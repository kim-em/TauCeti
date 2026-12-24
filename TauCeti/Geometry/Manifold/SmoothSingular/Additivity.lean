/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.CategoryTheory.Subfunctor.Coproduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Additivity of smooth singular chains over disjoint open sets

Let $`s_i` be pairwise disjoint open subsets of a manifold $`M`. A smooth singular simplex of the
union $`\bigsqcup_i s_i` has connected image, so it lies in exactly one $`s_i`. Read in $`s_i`, it
is still smooth, because smoothness into an open submanifold is smoothness into the ambient manifold
({name}`TauCeti.smoothSingularSubcomplex_preimage_inclusion`). Restricting the coproduct
decomposition of singular simplicial sets
({name}`CategoryTheory.Subfunctor.isColimitCofanOfPreimageLE`), the smooth singular subcomplex of
the union is the coproduct of the smooth singular subcomplexes of the $`s_i`, with the maps induced
by the inclusions as the cofan legs ({forward}`TauCeti.isColimitCofanSmoothSingularOpens`). Hence in
each degree the smooth singular simplices of the union are the disjoint union of those of the $`s_i`
({forward}`TauCeti.smoothSingularSubcomplexMap_inclusion_app_bijective`).

Since the simplicial chain complex functor preserves coproducts, the smooth singular chain complex
of the union is the coproduct of the smooth singular chain complexes of the $`s_i`
({forward}`TauCeti.isColimitCofanSmoothSingularChainComplexOpens`), and when coproducts are exact in
the coefficient category, as for modules over a ring, so is smooth singular homology in every degree
({forward}`TauCeti.isColimitCofanSmoothSingularHomologyOpens`). Ordinary singular chains and
homology decompose in the same way ({name}`TauCeti.isColimitCofanSingularChainComplexOpens`),
compatibly with the inclusion of smooth chains into singular chains. So that inclusion is a
quasi-isomorphism on the union as soon as it is one on every $`s_i`
({forward}`TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_iSup`). This is the input for
countable disjoint unions to a Mayer–Vietoris induction over open sets
({name (scope := "TauCeti.Topology.MayerVietoris")}`TauCeti.mayerVietoris_induction`) comparing
smooth and singular homology.

The index type lives in the universe of $`M`, as for the additivity of singular chains; for the
induction it is $`\mathbb{N}`, and $`M` is a type in {lean}`Type`.

## Main results

* {forward}`TauCeti.smoothSingularSubcomplexMap_inclusion_app_bijective`: in each degree, the smooth
  singular simplices of $`\bigsqcup_i s_i` are those of the $`s_i`.
* {forward}`TauCeti.isColimitCofanSmoothSingularOpens`: the smooth singular subcomplex of
  $`\bigsqcup_i s_i` is the coproduct of those of the $`s_i`.
* {forward}`TauCeti.isColimitCofanSmoothSingularChainComplexOpens`,
  {forward}`TauCeti.isColimitCofanSmoothSingularHomologyOpens`: the same for smooth singular chains
  and, under exactness of coproducts, smooth singular homology.
* {forward}`TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_iSup`: if smooth chains
  include into singular chains by a quasi-isomorphism on every $`s_i`, they do so on
  $`\bigsqcup_i s_i`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Chapter 18, proof of Theorem 18.7 (the
  disjoint-union step of the comparison of smooth and singular homology).
-/

public section

noncomputable section

open CategoryTheory Limits Function Set TopologicalSpace TopCat
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type u} (s : ι → Opens M)

variable (I) in
/-- The smooth singular subcomplex of a union of pairwise disjoint open sets $`s_i` is the
coproduct of the smooth singular subcomplexes of the $`s_i`, with the maps induced by the
inclusions as the cofan legs. -/
def isColimitCofanSmoothSingularOpens (hs : Pairwise (Disjoint on s)) :
    IsColimit (Cofan.mk (smoothSingularSubcomplex I ↥(⨆ i, s i) : SSet)
      (fun i ↦ smoothSingularSubcomplexMap (Opens.inclusion (le_iSup s i))
        (contMDiff_inclusion _)) :
      Cofan fun i ↦ (smoothSingularSubcomplex I (s i) : SSet)) :=
  Subfunctor.isColimitCofanOfPreimageLE _ _ (isColimitCofanToSSetOpens s hs) _
    (fun i ↦ by
      rw [← SSet.Subcomplex.preimage_eq_subfunctor_preimage]
      exact (smoothSingularSubcomplex_preimage_inclusion (le_iSup s i)).le) _
    (fun i ↦ smoothSingularSubcomplexMap_ι (contMDiff_inclusion (le_iSup s i)))

variable (I) in
/-- In each degree, the smooth singular simplices of a union of pairwise disjoint open sets $`s_i`
are exactly the smooth singular simplices of the members: such a simplex lies in a unique $`s_i`,
and it comes from a unique smooth singular simplex there. -/
theorem smoothSingularSubcomplexMap_inclusion_app_bijective (hs : Pairwise (Disjoint on s))
    (n : SimplexCategoryᵒᵖ) : Function.Bijective
      (fun p : Σ i, (smoothSingularSubcomplex I (s i) : SSet).obj n ↦
        (smoothSingularSubcomplexMap (Opens.inclusion (le_iSup s p.1))
          (contMDiff_inclusion _)).app n p.2) :=
  (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).1
    ⟨isColimitMapCoconeCofanMkEquiv ((evaluation _ _).obj n) _ _
      (isColimitOfPreserves ((evaluation _ _).obj n) (isColimitCofanSmoothSingularOpens I s hs))⟩

section Chains

variable (C : Type v) [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] (R : C)

variable (I) in
/-- *Additivity of smooth singular chains over disjoint open sets.* The smooth singular chain
complex of a union of pairwise disjoint open sets $`s_i`, with coefficients in {lean}`R`, is the
coproduct of the smooth singular chain complexes of the $`s_i`, with the maps induced by the
inclusions as the cofan legs. -/
def isColimitCofanSmoothSingularChainComplexOpens (hs : Pairwise (Disjoint on s)) :
    IsColimit (Cofan.mk ((smoothSingularSubcomplex I ↥(⨆ i, s i) : SSet).chainComplex R)
      (fun i ↦ SSet.chainComplexMap (smoothSingularSubcomplexMap (Opens.inclusion (le_iSup s i))
        (contMDiff_inclusion _)) R) :
      Cofan fun i ↦ (smoothSingularSubcomplex I (s i) : SSet).chainComplex R) :=
  isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor C).obj R) _ _
    (isColimitCofanSmoothSingularOpens I s hs)

end Chains

section Homology

variable (C : Type v) [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete ι) C] (R : C) (k : ℕ)

variable (I) in
/-- *Additivity of smooth singular homology over disjoint open sets.* If coproducts indexed by
{lean}`ι` are exact in {lean}`C`, then in every degree the smooth singular homology of a union of
pairwise disjoint open sets $`s_i`, with coefficients in {lean}`R`, is the coproduct of the smooth
singular homologies of the $`s_i`, with the maps induced by the inclusions as the cofan legs. -/
def isColimitCofanSmoothSingularHomologyOpens (hs : Pairwise (Disjoint on s)) :
    IsColimit (Cofan.mk ((smoothSingularSubcomplex I ↥(⨆ i, s i) : SSet).homology R k)
      (fun i ↦ SSet.homologyMap (smoothSingularSubcomplexMap (Opens.inclusion (le_iSup s i))
        (contMDiff_inclusion _)) R k) :
      Cofan fun i ↦ (smoothSingularSubcomplex I (s i) : SSet).homology R k) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor C _ k) _ _
    (isColimitCofanSmoothSingularChainComplexOpens I s C R hs)

/-- *The disjoint-union step of the smoothing theorem.* If coproducts indexed by {lean}`ι` are exact
in {lean}`C` and, for every member of a family of pairwise disjoint open sets $`s_i`, the inclusion
of smooth singular chains into singular chains with coefficients in {lean}`R` is a
quasi-isomorphism, then so is the inclusion for the union {lean}`⨆ i, s i`. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_iSup (hs : Pairwise (Disjoint on s))
    (h : ∀ i, QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I (s i)).ι R)) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥(⨆ i, s i)).ι R) := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hc₁ := isColimitCofanSmoothSingularHomologyOpens I s C R k hs
  have hc₂ := isColimitCofanSingularHomologyOpens s C R k hs
  let e := hc₁.coconePointsIsoOfNatIso hc₂
    (Discrete.natIso fun i ↦ asIso (SSet.homologyMap (smoothSingularSubcomplex I (s i.as)).ι R k))
  have he : e.hom = SSet.homologyMap (smoothSingularSubcomplex I ↥(⨆ i, s i)).ι R k := by
    refine hc₁.hom_ext fun ⟨i⟩ ↦ ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    simp only [Cofan.mk_ι_app, Discrete.natIso_hom_app, asIso_hom]
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, smoothSingularSubcomplexMap_ι]
  have he' : IsIso e.hom := inferInstance
  rw [he] at he'
  exact he'

end Homology

end TauCeti
