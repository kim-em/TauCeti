/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Over
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.NoetherianSpace.ClosedPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of rational maps and interior isomorphisms across codimension two

Let $`X'` and $`X` be schemes over a base scheme $`S`, with $`X'` locally Noetherian, normal, and
integral, and $`X` universally closed, locally of finite type, and separated over $`S`. By the
existence part of the valuative criterion, any $`S`-rational map $`f : X' \dashrightarrow X` extends
to a neighbourhood of every point of $`X'` whose local ring is a valuation ring, in particular every
point of codimension one
({forward}`AlgebraicGeometry.Scheme.RationalMap.mem_domainOver_of_coheight_eq_one`). The relative
maximal representative {name}`AlgebraicGeometry.Scheme.RationalMap.toPartialMapOver` of $`f` is
therefore defined on an open subscheme $`V'`, the
{name}`AlgebraicGeometry.Scheme.RationalMap.domainOver` of $`f` with respect to $`sX'` and $`sX`
whose complement has codimension at least two
({forward}`AlgebraicGeometry.Scheme.RationalMap.two_le_coheight_of_notMem_domainOver`), and on a
normal Noetherian surface this indeterminacy locus is a finite set of closed points.

When $`f` arises from an $`S`-isomorphism $`\varphi : U' \cong U` between a nonempty (hence dense)
open $`U' \subseteq X'` and an open $`U \subseteq X`, with $`X'` also separated over $`S`, the
inverse $`\varphi^{-1} : U \longrightarrow U'` forces the extension
$`\varphi\mathrm{Ext} : V' \longrightarrow X` to satisfy $`\varphi\mathrm{Ext}^{-1}(U) = U'`,
equivalently $`\varphi\mathrm{Ext}^{-1}(X \setminus U) = V' \cap (X' \setminus U')`, and to restrict
to an isomorphism $`\varphi\mathrm{Ext}^{-1}(U) \cong U`
({forward (full := AlgebraicGeometry.Scheme.exists_extension_of_iso_of_nonempty_opens)}`exists_extension_of_iso_of_nonempty_opens`).
This extension is the input needed to pull back logarithmic forms between proper normal crossing
compactifications of a common interior (Deligne, _Théorie de Hodge II_, Théorème (3.2.5) (ii) and
Hacking–Keel, _Mirror symmetry and cluster algebras_, Remark 2-2).

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.two_le_coheight_of_notMem_domainOver`:
  every point outside the
  domain of an $`S`-rational map from a locally Noetherian normal integral scheme into a scheme
  universally closed and locally of finite type over $`S` has codimension at least two.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.finite_compl_domainOver`:
  on a normal Noetherian surface, the indeterminacy locus is finite.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.compl_domainOver_subset_closedPoints`:
  every point of the indeterminacy locus on such a surface is closed.
* {forward}`AlgebraicGeometry.Scheme.exists_extension_of_iso_of_nonempty_opens`: extension of an
  isomorphism $`U' \cong U` to an open $`V' \subseteq X'` with codimension-at-least-two complement,
  preserving the interior and its complement.

## References

* [The Stacks Project, Tag 01KF](https://stacks.math.columbia.edu/tag/01KF) (valuative criterion
  for universal closedness).
* [The Stacks Project, Tag 0BX6](https://stacks.math.columbia.edu/tag/0BX6) (spreading out
  morphisms from local rings).
* [The Stacks Project, Tag 0A1Y](https://stacks.math.columbia.edu/tag/0A1Y) (maximal representative
  of a rational map).
* R. Hartshorne, _Algebraic Geometry_, Theorem II.4.7 and Lemma V.5.1.
* P. Deligne, _Théorie de Hodge II_, Publ. Math. IHÉS 40 (1971), Théorème (3.2.5) (ii).
* P. Hacking, S. Keel, _Mirror symmetry and cluster algebras_, Proc. ICM 2018, Vol. 2, Remark 2-2.
-/

public section

open CategoryTheory Limits Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-! ### Codimension-at-least-two indeterminacy locus -/

section CodimensionTwo

section DomainOver

variable {X Y S : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S} [IsIntegral X]
  [UniversallyClosed sY] [LocallyOfFiniteType sY] (f : X ⤏ Y) [f.IsOver sX sY]

section Normal

variable [IsLocallyNoetherian X] [IsNormalScheme X]

/-- Every codimension-one point of a locally Noetherian normal integral scheme lies in the relative
domain of definition of an {lean}`S`-rational map into a universally closed, locally of finite type
{lean}`S`-scheme. -/
theorem RationalMap.mem_domainOver_of_coheight_eq_one {x : X} (hx : Order.coheight x = 1) :
    x ∈ f.domainOver sX sY :=
  have := IsNormalScheme.isDiscreteValuationRing_stalk x hx
  f.mem_domainOver_of_valuationRing x

/-- Every point outside {lean}`f.domainOver sX sY` on a locally Noetherian normal integral scheme
has codimension at least two. -/
theorem RationalMap.two_le_coheight_of_notMem_domainOver {x : X}
    (hx : x ∉ f.domainOver sX sY) : 2 ≤ Order.coheight x :=
  TauCeti.AlgebraicGeometry.Scheme.two_le_coheight_of_notMem (f.dense_domainOver sX sY).nonempty
    (fun _ h ↦ f.mem_domainOver_of_coheight_eq_one h) hx

/-- On a locally Noetherian normal integral scheme of dimension at most two, every indeterminacy
point outside {lean}`f.domainOver sX sY` is a closed point. -/
theorem RationalMap.compl_domainOver_subset_closedPoints (hX : topologicalKrullDim X ≤ 2) :
    ((f.domainOver sX sY : Set X)ᶜ) ⊆ closedPoints X := by
  intro x hx
  exact isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight hX
    (f.two_le_coheight_of_notMem_domainOver hx)

omit [IsLocallyNoetherian X] in
/-- On a Noetherian normal integral surface, the complement of {lean}`f.domainOver sX sY` is finite.
-/
theorem RationalMap.finite_compl_domainOver [IsNoetherian X] (hX : topologicalKrullDim X ≤ 2) :
    ((f.domainOver sX sY : Set X)ᶜ).Finite :=
  (f.domainOver sX sY).isOpen.isClosed_compl.finite_of_subset_closedPoints
    (f.compl_domainOver_subset_closedPoints hX)

end Normal

end DomainOver

end CodimensionTwo

/-! ### Extending partial isomorphisms and interior isomorphisms -/

section InteriorIso

variable {X' X S : Scheme.{u}} (sX' : X' ⟶ S) (sX : X ⟶ S)

/-- *Extension of an interior isomorphism across codimension two*. Given an {lean}`S`-isomorphism
$`e : U' \cong U` between a nonempty open of {lean}`X'` and an open of {lean}`X`, with {lean}`X'`
locally Noetherian normal integral and separated over {lean}`S`, and {lean}`X` universally closed,
locally of finite type and separated over {lean}`S`, {lean}`e` extends to an {lean}`S`-morphism
$`\varphi\mathrm{Ext} : V' \longrightarrow X` on an open $`V' \ge U'` whose complement has
codimension at least two, such that $`\varphi\mathrm{Ext}^{-1}(U) = \iota_{V'}^{-1}(U')` and
$`\varphi\mathrm{Ext}|_U` is an isomorphism. -/
theorem exists_extension_of_iso_of_nonempty_opens [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormalScheme X'] [IsSeparated sX'] [UniversallyClosed sX]
    [LocallyOfFiniteType sX] [IsSeparated sX] {U' : X'.Opens}
    (hU' : (U' : Set X').Nonempty) {U : X.Opens}
    (e : U'.toScheme ≅ U.toScheme) (he : e.hom ≫ U.ι ≫ sX = U'.ι ≫ sX') :
    ∃ (V' : X'.Opens) (hU'V' : U' ≤ V') (φExt : V'.toScheme ⟶ X),
      (∀ x : X', x ∉ V' → 2 ≤ Order.coheight x) ∧
      φExt ≫ sX = V'.ι ≫ sX' ∧
      X'.homOfLE hU'V' ≫ φExt = e.hom ≫ U.ι ∧
      φExt ⁻¹ᵁ U = V'.ι ⁻¹ᵁ U' ∧
      IsIso (φExt ∣_ U) := by
  -- Only the source `U'` needs to be dense, so `e` is used as an `S`-partial map `X' ⤏ X`.
  let g : X'.PartialMap X := ⟨U', U'.isOpen.dense hU', e.hom ≫ U.ι⟩
  have : g.IsOver sX' sX := ⟨(Category.assoc _ _ _).trans he⟩
  set P := g.toRationalMap.toPartialMapOver sX' sX
  have hUV : U' ≤ P.domain :=
    (g.le_domainOver_toRationalMap sX' sX).trans_eq
      (g.toRationalMap.toPartialMapOver_domain sX' sX).symm
  have hext : X'.homOfLE hUV ≫ P.hom = e.hom ≫ U.ι :=
    g.homOfLE_comp_toPartialMapOver_hom sX' sX rfl hUV
  have hψ : e.inv ≫ U'.ι ≫ sX' = U.ι ≫ sX := by rw [← he, e.inv_hom_id_assoc]
  have hdom := Opens.isDominant_homOfLE g.dense_domain hUV
  refine ⟨P.domain, hUV, P.hom, fun x hx ↦ ?_, P.over sX' sX, hext,
    preimage_eq_of_comp_eq_id sX' sX hUV hdom hψ e.hom_inv_id (P.over sX' sX) hext,
    isIso_morphismRestrict_of_extends_isIso sX' sX hUV hdom (P.over sX' sX) hext⟩
  exact g.toRationalMap.two_le_coheight_of_notMem_domainOver
    ((g.toRationalMap.toPartialMapOver_domain sX' sX) ▸ hx)

end InteriorIso

end AlgebraicGeometry.Scheme
