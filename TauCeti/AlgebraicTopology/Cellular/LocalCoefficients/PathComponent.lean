/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Singular.Twisted.Additivity.PathComponent
public import TauCeti.AlgebraicTopology.Singular.Twisted.Relative
public import TauCeti.Topology.CWComplex.Classical.PathComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of a CW complex with local coefficients over its path components

Let $`B` be a space that is a CW complex, not necessarily path connected, with a basepoint
$`\beta c` chosen in each path component $`c`, and let $`S_c` be the subcomplex of the path
component of $`\beta c` ({name}`Topology.CWComplex.pathComponentInSubcomplex`). The $`S_c` partition
$`B` into pieces closed under joining by paths
({name}`Topology.CWComplex.pairwise_disjoint_pathComponentInSubcomplex`,
{name}`Topology.CWComplex.mem_pathComponentInSubcomplex_point_mk`,
{name}`Topology.CWComplex.mem_pathComponentInSubcomplex_of_joined`), so twisted homology is additive
over them ({name}`TauCeti.LocalCoefficientSystem.isColimitCofanTwistedHomologyOfJoined`). Read
relative to the empty bases of the complexes, this says that for a local coefficient system $`L` on
$`B`,

$`H_n(B; L) \cong \bigoplus_c H_n(S_c; L|_{S_c})`

({forward}`TauCeti.TopCat.complexBasePairTwistedHomologyIsoSigma`), and on the summand of $`c` its
inverse is the map induced by the inclusion $`S_c \to B`
({forward}`TauCeti.TopCat.ι_complexBasePairTwistedHomologyIsoSigma_inv`).

## Main definitions

* {forward}`TauCeti.TopCat.complexBasePairTwistedHomologyIsoSigma`: the homology of a CW complex
  with local coefficients is the direct sum of the homologies of its path components.

## Main results

* {forward}`TauCeti.TopCat.ι_complexBasePairTwistedHomologyIsoSigma_inv`: on a summand, the inverse
  is induced by the inclusion of the path component.

## References

* A. Hatcher, _Algebraic Topology_, Proposition 2.6 and Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe u v

namespace TauCeti

namespace TopCat

variable {B : Type v} [TopologicalSpace B] [T2Space B] [CWComplex (univ : Set B)] (R : Type u)
  [Ring R] (β : PathComponentBasepoints B)

/-- *The homology of a CW complex with local coefficients is the direct sum over its path
components.* For a CW complex that is all of {lean}`B`, a basepoint $`\beta c` in each path
component $`c` and a local coefficient system {lean}`L` on {lean}`B`, the homology of {lean}`B` with
coefficients in {lean}`L` is the direct sum of the homologies of the subcomplexes of the path
components with the restrictions of {lean}`L`; all are read relative to their empty bases. -/
def complexBasePairTwistedHomologyIsoSigma
    (L : LocalCoefficientSystem.{u, v, v} R (_root_.TopCat.of B)) (n : ℕ) :
    (complexBasePair (univ : Set B)).twistedHomology
        ((LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj L) n ≅
      ∐ fun c : ZerothHomotopy B ↦
        TopPair.twistedHomology
          (complexBasePair (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B))
          ((LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj L) n :=
  (asIso ((complexBasePair (univ : Set B)).twistedHomologyπ _ n)).symm ≪≫
    @asIso _ _ _ _ (LocalCoefficientSystem.twistedHomologyMap
      (_root_.TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C((univ : Set B), B))) L n)
      ((Homeomorph.Set.univ B).isWeakHomotopyEquivalence.isIso_twistedHomologyMap L n) ≪≫
    (LocalCoefficientSystem.isColimitCofanTwistedHomologyOfJoined _
      (CWComplex.pairwise_disjoint_pathComponentInSubcomplex univ β)
      (fun x ↦ ⟨_, CWComplex.mem_pathComponentInSubcomplex_point_mk univ β (mem_univ ·) x⟩)
      (fun _ _ _ hxy hx ↦ CWComplex.mem_pathComponentInSubcomplex_of_joined univ (mem_univ ·) hxy
        hx) L n).coconePointUniqueUpToIso
      (coproductIsCoproduct _) ≪≫
    Sigma.mapIso fun c ↦ @asIso _ _ _ _
      (TopPair.twistedHomologyπ
        (complexBasePair (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B))
        ((LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj L) n)
      (TopPair.isIso_twistedHomologyπ_of_isEmpty _ _ n)

/-- On the summand of a path component {lean}`c`, the inverse of
{name}`TauCeti.TopCat.complexBasePairTwistedHomologyIsoSigma` is the map induced by the inclusion of
the subcomplex $`S_c` of {lean}`c` into {lean}`B`, read through the identifications of the
homologies of $`S_c` and of {lean}`B` with the homologies of their complexes relative to the empty
bases. -/
@[reassoc (attr := simp)]
theorem ι_complexBasePairTwistedHomologyIsoSigma_inv
    (L : LocalCoefficientSystem.{u, v, v} R (_root_.TopCat.of B)) (n : ℕ) (c : ZerothHomotopy B) :
    Sigma.ι _ c ≫ (complexBasePairTwistedHomologyIsoSigma R β L n).inv =
      (@asIso _ _ _ _ (TopPair.twistedHomologyπ
        (complexBasePair (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B)) _ n)
        (TopPair.isIso_twistedHomologyπ_of_isEmpty _ _ n)).inv ≫
      LocalCoefficientSystem.twistedHomologyMap
        (_root_.TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) L n ≫
      (@asIso _ _ _ _ (LocalCoefficientSystem.twistedHomologyMap
        (_root_.TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C((univ : Set B), B))) L n)
        ((Homeomorph.Set.univ B).isWeakHomotopyEquivalence.isIso_twistedHomologyMap L n)).inv ≫
      (complexBasePair (univ : Set B)).twistedHomologyπ _ n := by
  simp only [complexBasePairTwistedHomologyIsoSigma, Iso.trans_inv, Iso.symm_inv, asIso_hom,
    Category.assoc, Sigma.ι_mapIso_inv_assoc]
  -- The leg of the coproduct at `c` is `Sigma.ι _ c`, and that of the cofan of the pieces is the
  -- map induced by the inclusion of `S_c`.
  exact congrArg (_ ≫ ·)
    (IsColimit.comp_coconePointUniqueUpToIso_inv_assoc _ (coproductIsCoproduct _) ⟨c⟩ _)

end TopCat

end TauCeti
