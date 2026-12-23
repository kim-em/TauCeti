/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Graph.Basic
public import TauCeti.AlgebraicGeometry.Birational.InversePartialIso
public import TauCeti.AlgebraicGeometry.Birational.PartialIso
import scripts.DocRoles

set_option doc.verso true

/-!
# The graph of the inverse of a birational map

Let $`\varphi` be a partial isomorphism of reduced schemes $`X` and $`Y` (Mathlib's
{name}`AlgebraicGeometry.Scheme.PartialIso`), an isomorphism $`\varphi : U \cong V` of dense opens.
The exchange of factors $`X \times Y \cong Y \times X` maps the graph $`\Gamma_{\varphi}` of the
rational map of $`\varphi` onto the graph $`\Gamma_{\varphi^{-1}}` of the rational map of
$`\varphi^{-1}`, exchanging the two projections.

The proof compares kernels. The graph morphism
$`(\iota_U, \iota_V \circ \varphi) : U \to X \times Y` followed by the exchange of factors is
$`(\iota_V \circ \varphi, \iota_U) = (\iota_V, \iota_U \circ \varphi^{-1}) \circ \varphi`, the
isomorphism $`\varphi` followed by the graph morphism of $`\varphi^{-1}` on $`V`. Composing with an
isomorphism on the source does not change the kernel, and the graphs of $`\varphi` and
$`\varphi^{-1}` do not depend on the representative
({name}`AlgebraicGeometry.Scheme.RationalMap.ker_opensGraph_eq_ker_graphLift`), so the closed
immersion $`\Gamma_{\varphi} \to X \times Y \to Y \times X` has the same kernel as
$`\Gamma_{\varphi^{-1}} \to Y \times X`. Two closed immersions with the same kernel are isomorphic
over the target (Mathlib's
{name (full := AlgebraicGeometry.IsClosedImmersion.isIso_lift)}`IsClosedImmersion.isIso_lift`). The
same argument, without comparing representatives, identifies the graph closures of $`\varphi` and
$`\varphi^{-1}` (the scheme-theoretic images of their graphs on their sources) for arbitrary
schemes.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.RationalMap.graphSwapIso`: for rational maps
  {forward_lean (ns := AlgebraicGeometry.Scheme)}`(f : X ⤏ Y)` and
  {forward_lean (ns := AlgebraicGeometry.Scheme)}`(g : Y ⤏ X)` such that the exchange of factors
  maps $`\Gamma_f` onto $`\Gamma_g` (as an equality of kernels), the isomorphism
  $`\Gamma_f \cong \Gamma_g` induced by the exchange of factors;
  {forward (full := AlgebraicGeometry.Scheme.RationalMap.graphSwapIso_hom_graphι)}`graphSwapIso_hom_graphι`,
  {forward (full := AlgebraicGeometry.Scheme.RationalMap.graphSwapIso_hom_graphFst)}`graphSwapIso_hom_graphFst`
  and their companions show it is compatible with the closed immersions and exchanges the
  projections.
* {forward}`AlgebraicGeometry.Scheme.PartialIso.graphClosureSwapIso`: for a partial isomorphism
  $`\varphi` of arbitrary schemes, the isomorphism from the graph closure of $`\varphi` on its
  source onto that of $`\varphi^{-1}` induced by the exchange of factors;
  {forward (full := AlgebraicGeometry.Scheme.PartialIso.graphClosureSwapIso_hom_graphClosureFst)}`graphClosureSwapIso_hom_graphClosureFst`
  and
  {forward (full := AlgebraicGeometry.Scheme.PartialIso.graphClosureSwapIso_hom_graphClosureSnd)}`graphClosureSwapIso_hom_graphClosureSnd`
  show it exchanges the projections.

## Main results

* {forward}`AlgebraicGeometry.Scheme.PartialIso.ker_graphLift_comp_pullbackSymmetry_hom`: the graph
  morphism of a partial isomorphism $`\varphi` followed by the exchange of factors has the kernel of
  the graph morphism of $`\varphi^{-1}`, so
  {forward (full := AlgebraicGeometry.Scheme.RationalMap.graphSwapIso)}`graphSwapIso` gives
  $`\Gamma_{\varphi} \cong \Gamma_{\varphi^{-1}}`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_comp_pullbackSymmetry_hom`: for
  mutually inverse dominant rational maps $`f` and $`g` of integral separated schemes, the exchange
  of factors maps $`\Gamma_f` onto $`\Gamma_g`. Such $`f` is the rational map of a partial
  isomorphism $`\varphi`
  ({name}`AlgebraicGeometry.Scheme.RationalMap.exists_partialIso_toRationalMap_eq`) and $`g` is that
  of $`\varphi^{-1}`
  ({name}`AlgebraicGeometry.Scheme.PartialIso.eq_symm_toRationalMap_of_comp_eq_id`).
* {forward}`AlgebraicGeometry.Scheme.RationalMap.ker_graphι_comp_pullbackSymmetry_hom`: the same
  kernel equality for the closed immersions of the graphs.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme

universe u

namespace PartialIso

variable {X Y : Scheme.{u}} (φ : X.PartialIso Y)

/-- The graph morphism $`(\iota_U, \iota_V \circ \varphi) : U \to X \times Y` of a partial
isomorphism $`\varphi : U \cong V`, followed by the exchange of factors, is {lean}`φ` followed by
the graph morphism $`(\iota_V, \iota_U \circ \varphi^{-1}) : V \to Y \times X` of {lean}`φ.symm`. -/
@[reassoc]
theorem opensGraph_comp_pullbackSymmetry_hom :
    opensGraph (terminal.from X) (terminal.from Y) φ.source (φ.iso.hom ≫ φ.target.ι)
        (terminal.hom_ext _ _) ≫ (pullbackSymmetry _ _).hom =
      φ.iso.hom ≫ opensGraph (terminal.from Y) (terminal.from X) φ.target
        (φ.iso.inv ≫ φ.source.ι) (terminal.hom_ext _ _) := by
  apply pullback.hom_ext <;> simp

/-- The closed immersion of the graph closure $`\Gamma_{\varphi} \subseteq X \times Y` of a partial
isomorphism {lean}`φ`, the scheme-theoretic image of its graph on its source, followed by the
exchange of factors, has the kernel of the closed immersion of the graph closure of {lean}`φ.symm`.
-/
theorem ker_imageι_opensGraph_comp_pullbackSymmetry_hom :
    ((opensGraph (terminal.from X) (terminal.from Y) φ.source (φ.iso.hom ≫ φ.target.ι)
        (terminal.hom_ext _ _)).imageι ≫ (pullbackSymmetry _ _).hom).ker =
      (opensGraph (terminal.from Y) (terminal.from X) φ.target
        (φ.iso.inv ≫ φ.source.ι) (terminal.hom_ext _ _)).imageι.ker := by
  rw [Hom.ker_imageι_comp, opensGraph_comp_pullbackSymmetry_hom, Hom.ker_comp_of_isIso,
    Hom.imageι, IdealSheafData.ker_subschemeι]

/-- The exchange of factors $`X \times Y \cong Y \times X` induces an isomorphism from the graph
closure of a partial isomorphism {lean}`φ`, the scheme-theoretic image of its graph on its source,
onto the graph closure of {lean}`φ.symm`. Unlike
{forward}`AlgebraicGeometry.Scheme.RationalMap.graphSwapIso`, this needs no reducedness. -/
def graphClosureSwapIso :
    graphClosure (terminal.from X) (terminal.from Y) φ.source (φ.iso.hom ≫ φ.target.ι)
        (terminal.hom_ext _ _) ≅
      graphClosure (terminal.from Y) (terminal.from X) φ.target
        (φ.iso.inv ≫ φ.source.ι) (terminal.hom_ext _ _) :=
  have := IsClosedImmersion.isIso_lift _ _
    (ker_imageι_opensGraph_comp_pullbackSymmetry_hom φ).symm
  asIso (IsClosedImmersion.lift _ _ (ker_imageι_opensGraph_comp_pullbackSymmetry_hom φ).symm.le)

/-- The isomorphism of graph closures $`\Gamma_{\varphi} \cong \Gamma_{\varphi^{-1}}` is the
exchange of factors on the ambient products. -/
@[reassoc (attr := simp)]
theorem graphClosureSwapIso_hom_imageι :
    (graphClosureSwapIso φ).hom ≫ (opensGraph (terminal.from Y) (terminal.from X) φ.target
        (φ.iso.inv ≫ φ.source.ι) (terminal.hom_ext _ _)).imageι =
      (opensGraph (terminal.from X) (terminal.from Y) φ.source (φ.iso.hom ≫ φ.target.ι)
        (terminal.hom_ext _ _)).imageι ≫ (pullbackSymmetry _ _).hom :=
  IsClosedImmersion.lift_fac _ _ _

/-- The isomorphism of graph closures $`\Gamma_{\varphi} \cong \Gamma_{\varphi^{-1}}` carries the
first projection of $`\Gamma_{\varphi^{-1}}` to the second projection of $`\Gamma_{\varphi}`. -/
@[reassoc (attr := simp)]
theorem graphClosureSwapIso_hom_graphClosureFst :
    (graphClosureSwapIso φ).hom ≫ graphClosureFst (terminal.from Y) (terminal.from X)
        φ.target (φ.iso.inv ≫ φ.source.ι) (terminal.hom_ext _ _) =
      graphClosureSnd (terminal.from X) (terminal.from Y) φ.source (φ.iso.hom ≫ φ.target.ι)
        (terminal.hom_ext _ _) := by
  rw [graphClosureFst_def, graphClosureSnd_def, graphClosureSwapIso_hom_imageι_assoc]
  simp

/-- The isomorphism of graph closures $`\Gamma_{\varphi} \cong \Gamma_{\varphi^{-1}}` carries the
second projection of $`\Gamma_{\varphi^{-1}}` to the first projection of $`\Gamma_{\varphi}`. -/
@[reassoc (attr := simp)]
theorem graphClosureSwapIso_hom_graphClosureSnd :
    (graphClosureSwapIso φ).hom ≫ graphClosureSnd (terminal.from Y) (terminal.from X)
        φ.target (φ.iso.inv ≫ φ.source.ι) (terminal.hom_ext _ _) =
      graphClosureFst (terminal.from X) (terminal.from Y) φ.source (φ.iso.hom ≫ φ.target.ι)
        (terminal.hom_ext _ _) := by
  rw [graphClosureFst_def, graphClosureSnd_def, graphClosureSwapIso_hom_imageι_assoc]
  simp

variable [IsReduced X] [IsReduced Y]

/-- The graph morphism $`\gamma_{\varphi}` of the rational map of a partial isomorphism {lean}`φ`,
followed by the exchange of factors $`X \times Y \cong Y \times X`, has the kernel of the graph
morphism of the rational map of {lean}`φ.symm`: the exchange of factors maps $`\Gamma_{\varphi}`
onto $`\Gamma_{\varphi^{-1}}`. -/
theorem ker_graphLift_comp_pullbackSymmetry_hom :
    (RationalMap.graphLift φ.toRationalMap ≫ (pullbackSymmetry _ _).hom).ker =
      (RationalMap.graphLift φ.symm.toRationalMap).ker := by
  rw [Hom.ker_comp, ← RationalMap.ker_opensGraph_eq_ker_graphLift _ φ.toPartialMap rfl,
    ← RationalMap.ker_opensGraph_eq_ker_graphLift _ φ.symm.toPartialMap rfl, ← Hom.ker_comp]
  exact (congrArg Hom.ker (opensGraph_comp_pullbackSymmetry_hom φ)).trans
    (Hom.ker_comp_of_isIso _ _)

end PartialIso

namespace RationalMap

section Swap

variable {X Y : Scheme.{u}} {f : X ⤏ Y} {g : Y ⤏ X}

/-- If the graph morphism $`\gamma_f` followed by the exchange of factors
$`X \times Y \cong Y \times X` has the kernel of $`\gamma_g`, then so does the closed immersion of
$`\Gamma_f` followed by the exchange of factors, with the closed immersion of $`\Gamma_g`. -/
theorem ker_graphι_comp_pullbackSymmetry_hom
    (hk : (graphLift f ≫ (pullbackSymmetry _ _).hom).ker = (graphLift g).ker) :
    (graphι f ≫ (pullbackSymmetry _ _).hom).ker = (graphι g).ker := by
  rw [Hom.ker_comp, ker_graphι, IdealSheafData.map_ker, hk, ker_graphι]

/-- If the exchange of factors $`X \times Y \cong Y \times X` maps the graph $`\Gamma_f` of
{lean}`f : X ⤏ Y` onto the graph $`\Gamma_g` of {lean}`g : Y ⤏ X`, that is, the graph morphism
$`\gamma_f` followed by the exchange of factors has the kernel of $`\gamma_g`, then the exchange of
factors induces an isomorphism $`\Gamma_f \cong \Gamma_g`. For a partial isomorphism $`\varphi`,
take {lean}`hk` to be {name}`PartialIso.ker_graphLift_comp_pullbackSymmetry_hom` applied to
$`\varphi`; for mutually inverse dominant rational maps of integral separated schemes, take
{lean}`hk` to be
{forward_lean}`ker_graphLift_comp_pullbackSymmetry_hom f g h h'`. -/
def graphSwapIso (hk : (graphLift f ≫ (pullbackSymmetry _ _).hom).ker = (graphLift g).ker) :
    graph f ≅ graph g :=
  have := IsClosedImmersion.isIso_lift (graphι g) (graphι f ≫ (pullbackSymmetry _ _).hom)
    (ker_graphι_comp_pullbackSymmetry_hom hk).symm
  asIso (IsClosedImmersion.lift (graphι g) (graphι f ≫ (pullbackSymmetry _ _).hom)
    (ker_graphι_comp_pullbackSymmetry_hom hk).symm.le)

variable (hk : (graphLift f ≫ (pullbackSymmetry _ _).hom).ker = (graphLift g).ker)

/-- The isomorphism $`\Gamma_f \cong \Gamma_g` is the exchange of factors on the ambient products.
-/
@[reassoc (attr := simp)]
theorem graphSwapIso_hom_graphι :
    (graphSwapIso hk).hom ≫ graphι g = graphι f ≫ (pullbackSymmetry _ _).hom :=
  IsClosedImmersion.lift_fac _ _ _

/-- The inverse of $`\Gamma_f \cong \Gamma_g` is the exchange of factors on the ambient products. -/
@[reassoc (attr := simp)]
theorem graphSwapIso_inv_graphι :
    (graphSwapIso hk).inv ≫ graphι f = graphι g ≫ (pullbackSymmetry _ _).inv := by
  rw [Iso.inv_comp_eq, graphSwapIso_hom_graphι_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The isomorphism $`\Gamma_f \cong \Gamma_g` carries the first projection of $`\Gamma_g` to the
second projection of $`\Gamma_f`. -/
@[reassoc (attr := simp)]
theorem graphSwapIso_hom_graphFst : (graphSwapIso hk).hom ≫ graphFst g = graphSnd f := by
  rw [graphFst, graphSnd, graphClosureFst_def, graphClosureSnd_def]
  simp

/-- The isomorphism $`\Gamma_f \cong \Gamma_g` carries the second projection of $`\Gamma_g` to the
first projection of $`\Gamma_f`. -/
@[reassoc (attr := simp)]
theorem graphSwapIso_hom_graphSnd : (graphSwapIso hk).hom ≫ graphSnd g = graphFst f := by
  rw [graphFst, graphSnd, graphClosureFst_def, graphClosureSnd_def]
  simp

/-- The inverse of $`\Gamma_f \cong \Gamma_g` carries the first projection of $`\Gamma_f` to the
second projection of $`\Gamma_g`. -/
@[reassoc (attr := simp)]
theorem graphSwapIso_inv_graphFst : (graphSwapIso hk).inv ≫ graphFst f = graphSnd g := by
  rw [Iso.inv_comp_eq, graphSwapIso_hom_graphSnd]

/-- The inverse of $`\Gamma_f \cong \Gamma_g` carries the second projection of $`\Gamma_f` to the
first projection of $`\Gamma_g`. -/
@[reassoc (attr := simp)]
theorem graphSwapIso_inv_graphSnd : (graphSwapIso hk).inv ≫ graphSnd f = graphFst g := by
  rw [Iso.inv_comp_eq, graphSwapIso_hom_graphFst]

end Swap

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [X.IsSeparated] [Y.IsSeparated]

/-- *The graph of the inverse of a birational map.* For mutually inverse dominant rational maps
{lean}`f : X ⤏ Y` and {lean}`g : Y ⤏ X` of integral separated schemes, the exchange of factors
$`X \times Y \cong Y \times X` maps the graph $`\Gamma_f` onto the graph $`\Gamma_g`: the graph
morphism of {lean}`f` followed by the exchange of factors has the kernel of the graph morphism of
{lean}`g`. -/
theorem ker_graphLift_comp_pullbackSymmetry_hom (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ X)
    [g.IsDominant] (h : f.comp g = RationalMap.id X) (h' : g.comp f = RationalMap.id Y) :
    (graphLift f ≫ (pullbackSymmetry _ _).hom).ker = (graphLift g).ker := by
  obtain ⟨φ, rfl⟩ := f.exists_partialIso_toRationalMap_eq g h h'
  obtain rfl := φ.eq_symm_toRationalMap_of_comp_eq_id g h
  exact φ.ker_graphLift_comp_pullbackSymmetry_hom

end AlgebraicGeometry.Scheme.RationalMap
