/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver
public import TauCeti.AlgebraicTopology.Singular.Twisted.Functoriality
public import TauCeti.AlgebraicTopology.Singular.Twisted.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# Classes with local coefficients living over the fundamental class

Let $`p : E \to M` be a map to a manifold, for instance the projection of a fibration, let
$`b \in M`, and let $`K` be a local coefficient system on $`E`. A class $`\alpha \in H_k(E; K)`
*lives over the fundamental class* of $`M` at $`b` if its *localization at the fibre*

$`H_k(E; K) \to H_k(E, E \setminus p^{-1}(b); K)`

({forward}`TauCeti.LocalCoefficientSystem.fiberLocalization`) is nonzero
({forward}`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`). This is the form of
Definition 2.3 of Barraud, Damian, Humilière and Oancea that applies over a base $`M` which is not
orientable. Such a base has no integral fundamental class, only the twisted class
$`[M]_{or} \in H_n(M; or_M)`
({name (scope := "TauCeti.Geometry.Manifold.Orientation.Cover.FundamentalClass")}`TauCeti.Manifold.OrientationCover.twistedFundamentalClass`),
so the total space carries the pulled-back coefficients $`K = p\cdot or_M`. For a Serre fibration
and a pulled-back system the relative group is the shifted homology of the fibre, by the twisted
shriek map of the inclusion of $`b`
({name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology.Twisted")}`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyComplFiberIso_hom_ne_zero`).
As for constant coefficients ({name}`TauCeti.LivesOverFundamentalClass`), the relative group is used
in the definition because it does not depend on a chart at $`b`.

* *Naturality* (the topological form of the source's Proposition 2.12, with coefficients). A map
  $`\sigma : E \to E'` over $`M`, that is with $`p' \circ \sigma = p`, is a map of pairs
  $`(E, E \setminus p^{-1}(b)) \to (E', E' \setminus p'^{-1}(b))`, and localization commutes with
  the maps it induces with coefficients $`\sigma\cdot K'` and $`K'`
  ({forward}`TauCeti.LocalCoefficientSystem.twistedHomologyMap_comp_fiberLocalization`). So if
  $`\sigma_* \alpha` lives over the fundamental class, so does $`\alpha`
  ({forward}`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass.of_twistedHomologyMap`).
* *Maps over a base.* For maps $`p : E \longrightarrow B` and $`p' : E' \longrightarrow B` and a map
  $`\sigma : E \longrightarrow E'` with $`\sigma \gg p' = p`, the pulled-back coefficients
  $`p\cdot L` and $`\sigma\cdot(p'\cdot L)` of a local system $`L` on $`B` agree, so $`\sigma`
  induces $`H_k(E, E \setminus p^{-1}(b); p\cdot L) \to H_k(E', E' \setminus p'^{-1}(b); p'\cdot L)`
  ({forward}`TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap`), and localization at the
  fibre commutes with it and with the map $`H_k(E; p\cdot L) \to H_k(E'; p'\cdot L)` of spaces over
  $`B`
  ({forward}`TauCeti.LocalCoefficientSystem.homologyMap_overTwistedChainComplexMap_comp_fiberLocalization`).
* *Change of coefficients.* Localization commutes with morphisms of local systems
  ({forward}`TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_fiberLocalization`).
  If the image of $`\alpha` under a morphism lives over the fundamental class, so does $`\alpha`
  ({forward}`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass.of_twistedHomologyCoefficientMap`),
  and an isomorphism of local systems preserves and reflects living over the fundamental class
  ({forward}`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_twistedHomologyCoefficientMap_iff`).
* *Constant coefficients.* For a constant system with fibre $`N`, twisted homology is ordinary
  homology with coefficients in $`N`, and under this identification the two notions of living over
  the fundamental class agree
  ({forward}`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_constantFunctor_iff`).

## Main definitions

* {forward}`TauCeti.LocalCoefficientSystem.fiberLocalization`: the map
  $`H_k(E; K) \to H_k(E, E \setminus p^{-1}(b); K)`.
* {forward}`TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction`: the restriction
  $`H_k(E, E \setminus T; K) \to H_k(E, E \setminus S; K)` for $`S \subseteq T`, compatible with
  localization at the fibre
  ({forward}`TauCeti.LocalCoefficientSystem.fiberLocalization_comp_twistedHomologyComplRestriction`).
* {forward}`TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap`: the map
  $`H_k(E, E \setminus p^{-1}(b); p\cdot L) \to H_k(E', E' \setminus p'^{-1}(b); p'\cdot L)` induced
  by a map over the base.
* {forward}`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`: its value at $`\alpha` is
  nonzero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Example 2.4,
  Lemma 2.9, Proposition 2.12).
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, homology with local coefficients and the orientation local system.
-/

public section

noncomputable section

open CategoryTheory Set

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {E E' : TopCat.{v}} {M : Type*}

section Localization

variable (K : LocalCoefficientSystem.{u, v, max v w} R E)

/-- The *localization at the fibre* of a map $`p : E \to M` over a point {lean}`b`, with
coefficients in a local system {lean}`K` on {lean}`E`: the map
$`H_k(E; K) \to H_k(E, E \setminus p^{-1}(b); K)` from the twisted homology of {lean}`E` to its
twisted homology relative to the complement of the fibre. A class lives over the fundamental class
of {lean}`M` at {lean}`b` when its localization is nonzero
({forward}`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`). -/
abbrev fiberLocalization (p : E → M) (b : M) (k : ℕ) :
    K.twistedHomology k ⟶ (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomology K k :=
  (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyπ K k

/-- *Naturality of the localization at the fibre in the coefficients*: a morphism
$`\eta : K \longrightarrow K'` of local systems on {lean}`E` commutes with the localization at the
fibre of {lean}`p` over {lean}`b`. -/
@[reassoc]
theorem twistedHomologyCoefficientMap_comp_fiberLocalization
    {K K' : LocalCoefficientSystem.{u, v, max v w} R E} (η : K ⟶ K') (p : E → M) (b : M)
    (k : ℕ) :
    twistedHomologyCoefficientMap η k ≫ K'.fiberLocalization p b k =
      K.fiberLocalization p b k ≫
        (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientMap η k :=
  ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyπ_comp_twistedHomologyCoefficientMap
    η k).symm

/-- The map of pairs $`(E, E \setminus p^{-1}(b)) \longrightarrow (E', E' \setminus p'^{-1}(b))`
given by a map $`\sigma : E \longrightarrow E'` over {lean}`M`, that is with $`p' \circ \sigma = p`.
It is {lean}`TopPair.ofSubsetMap σ`, restated here so that its ambient component is {lean}`σ` by
definition: the twisted homology of its source then has the coefficients $`\sigma\cdot K'` of a
local system $`K'` on {lean}`E'`, without a transport along {name}`TopPair.ofSubsetMap_fst`. -/
abbrev fiberComplPairMap (σ : E ⟶ E') {p : E → M} {p' : E' → M} (h : p' ∘ σ = p) (b : M) :
    TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E) ⟶ TopPair.ofSubset ((p' ⁻¹' {b})ᶜ : Set E') :=
  have hσ : MapsTo σ ((p ⁻¹' {b})ᶜ) ((p' ⁻¹' {b})ᶜ) := by
    subst h
    exact fun _ hx ↦ hx
  TopPair.ofHom σ (TopCat.ofHom ⟨hσ.restrict, σ.hom.continuous.restrict hσ⟩)

/-- {name}`TauCeti.LocalCoefficientSystem.fiberComplPairMap` is the map of pairs
{lean}`TopPair.ofSubsetMap σ`. -/
theorem fiberComplPairMap_eq_ofSubsetMap (σ : E ⟶ E') {p : E → M} {p' : E' → M} (h : p' ∘ σ = p)
    (b : M) (hσ : MapsTo σ ((p ⁻¹' {b})ᶜ) ((p' ⁻¹' {b})ᶜ)) :
    fiberComplPairMap σ h b = TopPair.ofSubsetMap σ hσ := by
  ext x : 3
  · exact Subtype.ext (TopPair.ofSubsetMap_snd_apply σ hσ x).symm
  · exact (TopPair.ofSubsetMap_fst_apply σ hσ x).symm

/-- *Naturality of the localization at the fibre*: for a map $`\sigma : E \longrightarrow E'` over
{lean}`M`, that is with $`p' \circ \sigma = p`, and a local system {lean}`K'` on {lean}`E'`,
localizing $`\sigma_* \alpha` at the fibre of {lean}`p'` over {lean}`b` is the image under the map
of pairs $`(E, E \setminus p^{-1}(b)) \to (E', E' \setminus p'^{-1}(b))` of the localization of
$`\alpha` at the fibre of {lean}`p`, with coefficients $`\sigma\cdot K'`. This is the topological
form of the naturality of the shriek map of a point under maps of fibrations
(Barraud–Damian–Humilière–Oancea, Proposition 2.12), with local coefficients. -/
@[reassoc]
theorem twistedHomologyMap_comp_fiberLocalization (σ : E ⟶ E') {p : E → M} {p' : E' → M}
    (h : p' ∘ σ = p) (b : M) (K' : LocalCoefficientSystem.{u, v, max v w} R E') (k : ℕ) :
    twistedHomologyMap σ K' k ≫ K'.fiberLocalization p' b k =
      ((pullback σ.hom).obj K').fiberLocalization p b k ≫
        TopPair.twistedHomologyMap (fiberComplPairMap σ h b) K' k :=
  TopPair.twistedHomologyπ_naturality (fiberComplPairMap σ h b) K' k

/-- The *restriction of twisted local homology* along an inclusion $`S \subseteq T` of subsets of
{lean}`E`: the map $`H_k(E, E \setminus T; K) \to H_k(E, E \setminus S; K)` induced by the map of
pairs $`(E, E \setminus T) \longrightarrow (E, E \setminus S)`. That map of pairs has the identity
of {lean}`E` as ambient component by definition, so its twisted homology map has source coefficients
the pullback of {lean}`K` along the identity, identified with {lean}`K` first. This is the twisted
counterpart of {name}`TauCeti.localHomologyRestriction`. The map of pairs is
{lean}`TopPair.ofSubsetMap (𝟙 E)` written out, as for
{name}`TauCeti.LocalCoefficientSystem.fiberComplPairMap`, so that its ambient component is
{lean}`𝟙 E` by definition and the pullback of {lean}`K` along it can be identified with {lean}`K`.
-/
noncomputable def twistedHomologyComplRestriction {S T : Set E} (h : S ⊆ T) (k : ℕ) :
    (TopPair.ofSubset Tᶜ).twistedHomology K k ⟶ (TopPair.ofSubset Sᶜ).twistedHomology K k :=
  have hσ : MapsTo (𝟙 E : E ⟶ E) Tᶜ Sᶜ := fun _ hx hxS ↦ hx (h hxS)
  (TopPair.ofSubset Tᶜ).twistedHomologyCoefficientMap ((pullbackIdIso E).inv.app K) k ≫
    TopPair.twistedHomologyMap
      (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ.restrict, (𝟙 E : E ⟶ E).hom.continuous.restrict hσ⟩)
        : TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset Sᶜ) K k

/-- {name}`TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction` is the identification of
{lean}`K` with its pullback along the identity of {lean}`E`, followed by the map of pairs
$`(E, E \setminus T) \longrightarrow (E, E \setminus S)` whose ambient component is the identity of
{lean}`E`. -/
theorem twistedHomologyComplRestriction_def {S T : Set E} (h : S ⊆ T) (k : ℕ) :
    K.twistedHomologyComplRestriction h k =
      (TopPair.ofSubset Tᶜ).twistedHomologyCoefficientMap ((pullbackIdIso E).inv.app K) k ≫
        TopPair.twistedHomologyMap
          (TopPair.ofHom (𝟙 E)
              (TopCat.ofHom ⟨MapsTo.restrict (𝟙 E : E ⟶ E) Tᶜ Sᶜ (compl_subset_compl.2 h),
                (𝟙 E : E ⟶ E).hom.continuous.restrict (compl_subset_compl.2 h)⟩)
            : TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset Sᶜ) K k :=
  (rfl)

/-- Restricting twisted local homology along $`S \subseteq S` is the identity. -/
@[simp]
theorem twistedHomologyComplRestriction_refl (S : Set E) (k : ℕ) :
    K.twistedHomologyComplRestriction (subset_refl S) k = 𝟙 _ := by
  have hσ : MapsTo (𝟙 E : E ⟶ E) Sᶜ Sᶜ := fun _ hx ↦ hx
  rw [twistedHomologyComplRestriction_def K _ k, pullbackIdIso_inv_app_eq_eqToHom]
  have hg : (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ.restrict,
      (𝟙 E : E ⟶ E).hom.continuous.restrict hσ⟩) : TopPair.ofSubset Sᶜ ⟶ TopPair.ofSubset Sᶜ) =
      𝟙 _ := by
    ext x : 3 <;> rfl
  -- The coefficient systems are matched along equalities, since the ambient space
  -- `(TopPair.ofSubset _).fst` is `E` only up to unfolding.
  exact (TopPair.twistedHomologyCoefficientMap_comp_twistedHomologyMap_of_eq_id _ hg
    (N := K) (S := K) (pullback_obj_id E K).symm rfl k).trans
      (TopPair.twistedHomologyCoefficientMap_id _ _ _)

/-- Restricting twisted local homology along $`T \subseteq W` and then along $`S \subseteq T` is
restricting along $`S \subseteq W`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem twistedHomologyComplRestriction_comp {S T W : Set E} (h₁ : S ⊆ T) (h₂ : T ⊆ W) (k : ℕ) :
    K.twistedHomologyComplRestriction h₂ k ≫ K.twistedHomologyComplRestriction h₁ k =
      K.twistedHomologyComplRestriction (h₁.trans h₂) k := by
  have hσ₁ : MapsTo (𝟙 E : E ⟶ E) Tᶜ Sᶜ := fun _ hx hxS ↦ hx (h₁ hxS)
  have hσ₂ : MapsTo (𝟙 E : E ⟶ E) Wᶜ Tᶜ := fun _ hx hxS ↦ hx (h₂ hxS)
  have hσ : MapsTo (𝟙 E : E ⟶ E) Wᶜ Sᶜ := fun _ hx hxS ↦ hx (h₂ (h₁ hxS))
  rw [twistedHomologyComplRestriction_def K h₂ k,
    twistedHomologyComplRestriction_def K h₁ k,
    twistedHomologyComplRestriction_def K (h₁.trans h₂) k,
    pullbackIdIso_inv_app_eq_eqToHom]
  have hw : (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ.restrict,
      (𝟙 E : E ⟶ E).hom.continuous.restrict hσ⟩) : TopPair.ofSubset Wᶜ ⟶ TopPair.ofSubset Sᶜ) =
      (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ₂.restrict,
        (𝟙 E : E ⟶ E).hom.continuous.restrict hσ₂⟩) : TopPair.ofSubset Wᶜ ⟶ TopPair.ofSubset Tᶜ) ≫
      (TopPair.ofHom (𝟙 E) (TopCat.ofHom ⟨hσ₁.restrict,
        (𝟙 E : E ⟶ E).hom.continuous.restrict hσ₁⟩) :
        TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset Sᶜ) := by
    ext x : 3 <;> rfl
  -- As in `twistedHomologyComplRestriction_refl`, the coefficient systems are matched along
  -- equalities.
  exact (TopPair.twistedHomologyCoefficientMap_comp_twistedHomologyMap_of_eq_comp _ _ _ hw
    (N := K) (M := K) (S := K) rfl (pullback_obj_id E K).symm (pullback_obj_id E K).symm
    (pullback_obj_id E K).symm k).symm.trans
      ((TopPair.twistedHomologyCoefficientMap_id _ _ _ =≫ _).trans (Category.id_comp _))

/-- *Restriction of twisted local homology commutes with the passage from absolute homology*: for
$`S \subseteq T`, the image of a class in $`H_k(E, E \setminus T; K)` restricts to its image in
$`H_k(E, E \setminus S; K)`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem twistedHomologyπ_comp_twistedHomologyComplRestriction {S T : Set E} (h : S ⊆ T) (k : ℕ) :
    (TopPair.ofSubset Tᶜ).twistedHomologyπ K k ≫ K.twistedHomologyComplRestriction h k =
      (TopPair.ofSubset Sᶜ).twistedHomologyπ K k := by
  -- The ambient space `(TopPair.ofSubset _).fst` of the pairs is `E` only up to unfolding, so the
  -- rewrites are `erw`.
  erw [TopPair.twistedHomologyπ_comp_twistedHomologyCoefficientMap_assoc,
    ← TopPair.twistedHomologyπ_naturality, twistedHomologyMap_id]
  erw [← twistedHomologyCoefficientMap_comp_assoc, Iso.inv_hom_id_app,
    twistedHomologyCoefficientMap_id, Category.id_comp]

/-- *Localization at a fibre restricts to localization at a smaller fibre*: if the fibre of
$`q : E \to M'` over {lean}`c` lies in the fibre of $`p : E \to M` over {lean}`b`, for instance a
point of the fibre of {lean}`p` with {lean}`q` the identity, then the localization at the fibre of
{lean}`p` followed by the restriction
$`H_k(E, E \setminus p^{-1}(b); K) \to H_k(E, E \setminus q^{-1}(c); K)` is the localization at the
fibre of {lean}`q`. -/
@[reassoc, elementwise nosimp]
theorem fiberLocalization_comp_twistedHomologyComplRestriction {M' : Type*} {p : E → M}
    {q : E → M'} {b : M} {c : M'} (h : q ⁻¹' {c} ⊆ p ⁻¹' {b}) (k : ℕ) :
    K.fiberLocalization p b k ≫ K.twistedHomologyComplRestriction h k =
      K.fiberLocalization q c k :=
  K.twistedHomologyπ_comp_twistedHomologyComplRestriction h k

end Localization

section Over

variable {B : TopCat.{v}} {p : E ⟶ B} {p' : E' ⟶ B}
  (L : LocalCoefficientSystem.{u, v, max v w} R B) {σ : E ⟶ E'}

/-- The map
$`H_k(E, E \setminus p^{-1}(b); p\cdot L) \to H_k(E', E' \setminus p'^{-1}(b); p'\cdot L)` induced
by a map $`\sigma : E \longrightarrow E'` over {lean}`B`, that is with $`\sigma \gg p' = p`, for a
local system {lean}`L` on {lean}`B`. It is the change of coefficients identifying $`p\cdot L` with
$`\sigma\cdot(p'\cdot L)`, followed by the map of pairs
{name}`TauCeti.LocalCoefficientSystem.fiberComplPairMap`. It is the relative form of the map
$`H_k(E; p\cdot L) \to H_k(E'; p'\cdot L)` of spaces over {lean}`B`
({forward}`TauCeti.LocalCoefficientSystem.homologyMap_overTwistedChainComplexMap_comp_fiberLocalization`).
-/
noncomputable def fiberComplTwistedHomologyMap (hσ : σ ≫ p' = p) (b : B) (k : ℕ) :
    (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomology ((pullback p.hom).obj L) k ⟶
      (TopPair.ofSubset ((p' ⁻¹' {b})ᶜ : Set E')).twistedHomology ((pullback p'.hom).obj L) k :=
  (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientMap
      (eqToIso (congrArg (fun g : E ⟶ B ↦ (pullback g.hom).obj L) hσ.symm) ≪≫
        (pullbackCompIso (TopPair.Hom.fst (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ
          (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)).hom p'.hom).app L).hom k ≫
    TopPair.twistedHomologyMap
      (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)
      ((pullback p'.hom).obj L) k

/-- {name}`TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap` is the change of
coefficients from $`p\cdot L` to $`\sigma\cdot(p'\cdot L)` followed by the map of pairs
{name}`TauCeti.LocalCoefficientSystem.fiberComplPairMap`. -/
theorem fiberComplTwistedHomologyMap_def (hσ : σ ≫ p' = p) (b : B) (k : ℕ) :
    fiberComplTwistedHomologyMap L hσ b k =
      (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientMap
          (eqToIso (congrArg (fun g : E ⟶ B ↦ (pullback g.hom).obj L) hσ.symm) ≪≫
            (pullbackCompIso (TopPair.Hom.fst (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ
              (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)).hom p'.hom).app L).hom k ≫
        TopPair.twistedHomologyMap
          (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)
          ((pullback p'.hom).obj L) k := by
  rw [fiberComplTwistedHomologyMap]

/-- {name}`TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap_def`, followed by a further
morphism. -/
-- The coefficient systems in this composite are typed on the ambient spaces of the pairs only up to
-- unfolding, so `reassoc` cannot reassociate it; the statement is given by hand.
theorem fiberComplTwistedHomologyMap_def_assoc (hσ : σ ≫ p' = p) (b : B) (k : ℕ)
    {Z : ModuleCat.{max v w} R}
    (h : (TopPair.ofSubset ((p' ⁻¹' {b})ᶜ : Set E')).twistedHomology ((pullback p'.hom).obj L) k ⟶
      Z) :
    fiberComplTwistedHomologyMap L hσ b k ≫ h =
      (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientMap
          (eqToIso (congrArg (fun g : E ⟶ B ↦ (pullback g.hom).obj L) hσ.symm) ≪≫
            (pullbackCompIso (TopPair.Hom.fst (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ
              (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)).hom p'.hom).app L).hom k ≫
        TopPair.twistedHomologyMap
          (fiberComplPairMap (p := ⇑p) (p' := ⇑p') σ (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b)
          ((pullback p'.hom).obj L) k ≫ h :=
  (congrArg (· ≫ h) (fiberComplTwistedHomologyMap_def L hσ b k)).trans (Category.assoc _ _ _)

/-- *Localization at the fibre commutes with maps over the base.* For a map
$`\sigma : E \longrightarrow E'` with $`\sigma \gg p' = p` and a local system {lean}`L` on
{lean}`B`, localizing the image of a class of $`H_k(E; p\cdot L)` in $`H_k(E'; p'\cdot L)` at the
fibre of {lean}`p'` over {lean}`b` is the image under
{name}`TauCeti.LocalCoefficientSystem.fiberComplTwistedHomologyMap` of its localization at the fibre
of {lean}`p`. -/
@[reassoc]
theorem homologyMap_overTwistedChainComplexMap_comp_fiberLocalization (hσ : σ ≫ p' = p) (b : B)
    (k : ℕ) :
    HomologicalComplex.homologyMap (overTwistedChainComplexMap L σ hσ) k ≫
        ((pullback p'.hom).obj L).fiberLocalization p' b k =
      ((pullback p.hom).obj L).fiberLocalization p b k ≫ fiberComplTwistedHomologyMap L hσ b k := by
  rw [overTwistedChainComplexMap_def, HomologicalComplex.homologyMap_comp, Category.assoc,
    twistedHomologyMap_comp_fiberLocalization σ (congrArg (fun g : E ⟶ B ↦ ⇑g) hσ) b,
    fiberComplTwistedHomologyMap_def]
  -- The two coefficient comparisons agree up to unfolding the ambient space of the pair, so the
  -- naturality square of the localization in the coefficients applies as a term.
  exact twistedHomologyCoefficientMap_comp_fiberLocalization_assoc _ _ _ _ _

end Over

section LivesOver

variable (K : LocalCoefficientSystem.{u, v, max v w} R E)

/-- A class $`\alpha \in H_k(E; K)` with coefficients in a local system {lean}`K` *lives over the
fundamental class* of {lean}`M` at {lean}`b`, for a map $`p : E \to M`, if its localization
$`H_k(E; K) \to H_k(E, E \setminus p^{-1}(b); K)` at the fibre over {lean}`b` is nonzero.

For a Serre fibration over a manifold and a system pulled back from the base, the target is
identified with the homology of the fibre shifted by the dimension
({name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology.Twisted")}`TauCeti.TopCat.twistedHomologyComplFiberIso`),
and the localization with the twisted shriek map of the inclusion of {lean}`b`. With {lean}`K` the
pullback of the orientation local system of the base, this is Definition 2.3 of
Barraud–Damian–Humilière–Oancea over a base which need not be orientable. For a constant system it
is {name}`TauCeti.LivesOverFundamentalClass`
({forward}`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_constantFunctor_iff`). -/
def LivesOverFundamentalClass (p : E → M) (b : M) {k : ℕ} (α : K.twistedHomology k) : Prop :=
  (K.fiberLocalization p b k).hom α ≠ 0

theorem livesOverFundamentalClass_iff (p : E → M) (b : M) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p b α ↔ (K.fiberLocalization p b k).hom α ≠ 0 :=
  Iff.rfl

/-- Living over the fundamental class only depends on the fibre: for maps $`p : E \to M` and
$`p' : E \to M'` with $`p^{-1}(b) = p'^{-1}(b')`, a class lives over the fundamental class at
{lean}`b` for {lean}`p` exactly when it does at {lean}`b'` for {lean}`p'`. -/
theorem livesOverFundamentalClass_congr {M' : Type*} {p : E → M} {p' : E → M'} {b : M} {b' : M'}
    (h : p ⁻¹' {b} = p' ⁻¹' {b'}) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p b α ↔ K.LivesOverFundamentalClass p' b' α := by
  rw [livesOverFundamentalClass_iff, livesOverFundamentalClass_iff, fiberLocalization,
    fiberLocalization, h]

/-- The zero class does not live over the fundamental class. -/
@[simp]
theorem not_livesOverFundamentalClass_zero (p : E → M) (b : M) (k : ℕ) :
    ¬K.LivesOverFundamentalClass p b (0 : K.twistedHomology k) :=
  fun h ↦ h (map_zero _)

variable {K} in
/-- A class lives over the fundamental class at {lean}`b` if one of its scalar multiples does. -/
theorem LivesOverFundamentalClass.of_smul {p : E → M} {b : M} {k : ℕ} {α : K.twistedHomology k}
    (c : R) (h : K.LivesOverFundamentalClass p b (c • α)) : K.LivesOverFundamentalClass p b α :=
  fun h' ↦ h (by rw [map_smul, h', smul_zero])

variable {K} in
/-- *Classes living over the fundamental class pull back along morphisms of coefficients.* If the
image of {lean}`α` under a morphism $`\eta : K \longrightarrow K'` of local systems lives over the
fundamental class at {lean}`b`, then so does {lean}`α`. -/
theorem LivesOverFundamentalClass.of_twistedHomologyCoefficientMap
    {K' : LocalCoefficientSystem.{u, v, max v w} R E} (η : K ⟶ K') {p : E → M} {b : M} {k : ℕ}
    {α : K.twistedHomology k}
    (h : K'.LivesOverFundamentalClass p b ((twistedHomologyCoefficientMap η k).hom α)) :
    K.LivesOverFundamentalClass p b α := by
  intro h'
  apply h
  rw [← ModuleCat.comp_apply, twistedHomologyCoefficientMap_comp_fiberLocalization,
    ModuleCat.comp_apply, h', map_zero]

variable {K} in
/-- *Living over the fundamental class is invariant under isomorphisms of coefficients*: for an
isomorphism $`e : K \cong K'` of local systems on {lean}`E`, the image of {lean}`α` under {lean}`e`
lives over the fundamental class at {lean}`b` exactly when {lean}`α` does. -/
theorem livesOverFundamentalClass_twistedHomologyCoefficientMap_iff
    {K' : LocalCoefficientSystem.{u, v, max v w} R E} (e : K ≅ K') {p : E → M} {b : M} {k : ℕ}
    (α : K.twistedHomology k) :
    K'.LivesOverFundamentalClass p b ((twistedHomologyCoefficientMap e.hom k).hom α) ↔
      K.LivesOverFundamentalClass p b α := by
  rw [livesOverFundamentalClass_iff, livesOverFundamentalClass_iff, ← ModuleCat.comp_apply,
    twistedHomologyCoefficientMap_comp_fiberLocalization, ModuleCat.comp_apply]
  let P := TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)
  exact not_congr (Iso.toLinearEquiv
    ⟨P.twistedHomologyCoefficientMap e.hom k, P.twistedHomologyCoefficientMap e.inv k,
      P.twistedHomologyCoefficientMap_hom_inv_id e k,
      P.twistedHomologyCoefficientMap_inv_hom_id e k⟩).map_eq_zero_iff

/-- *Classes living over the fundamental class pull back along maps over the base.* If
$`\sigma : E \longrightarrow E'` satisfies $`p' \circ \sigma = p`, {lean}`K'` is a local system on
{lean}`E'` and $`\sigma_* \alpha` lives over the fundamental class at {lean}`b` for {lean}`p'`, then
{lean}`α`, with coefficients $`\sigma\cdot K'`, lives over the fundamental class at {lean}`b` for
{lean}`p`. -/
theorem LivesOverFundamentalClass.of_twistedHomologyMap (σ : E ⟶ E') {p : E → M} {p' : E' → M}
    (h : p' ∘ σ = p) {b : M} {K' : LocalCoefficientSystem.{u, v, max v w} R E'} {k : ℕ}
    {α : ((pullback σ.hom).obj K').twistedHomology k}
    (hα : K'.LivesOverFundamentalClass p' b ((twistedHomologyMap σ K' k).hom α)) :
    ((pullback σ.hom).obj K').LivesOverFundamentalClass p b α := by
  intro h'
  apply hα
  -- The relative group of `E'` is stated on the ambient space of a pair, which is `E'` only up to
  -- unfolding, so the naturality square is applied as a term rather than by rewriting.
  exact (congrArg (fun φ ↦ φ.hom α) (twistedHomologyMap_comp_fiberLocalization σ h b K' k)).trans
    ((congrArg (TopPair.twistedHomologyMap (fiberComplPairMap σ h b) K' k).hom h').trans
      (map_zero _))

/-- If the image $`p_* \alpha \in H_k(M; L)` of a class $`\alpha \in H_k(E; p\cdot L)` lives over
the fundamental class at {lean}`b` for the identity of $`M`, then {lean}`α` lives over the
fundamental class at {lean}`b` for {lean}`p`. -/
theorem LivesOverFundamentalClass.of_twistedHomologyMap_proj {B : TopCat.{v}} (p : E ⟶ B)
    {b : B} {L : LocalCoefficientSystem.{u, v, max v w} R B} {k : ℕ}
    {α : ((pullback p.hom).obj L).twistedHomology k}
    (hα : L.LivesOverFundamentalClass id b ((twistedHomologyMap p L k).hom α)) :
    ((pullback p.hom).obj L).LivesOverFundamentalClass p b α :=
  .of_twistedHomologyMap p (Function.id_comp _) hα

end LivesOver

section Constant

variable {E : TopCat.{v}} {M : Type v}

/-- *With constant coefficients, living over the fundamental class is the untwisted notion.* For the
constant local system with fibre {lean}`N` on {lean}`E`, a class {lean}`α` of twisted homology lives
over the fundamental class at {lean}`b` exactly when its image in ordinary homology with
coefficients in {lean}`N` ({name}`TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso`) does,
in the sense of {name}`TauCeti.LivesOverFundamentalClass`. -/
theorem livesOverFundamentalClass_constantFunctor_iff (N : ModuleCat.{v} R) (p : E → M) (b : M)
    {k : ℕ} (α : ((constantFunctor E).obj N).twistedHomology k) :
    ((constantFunctor E).obj N).LivesOverFundamentalClass p b α ↔
      TauCeti.LivesOverFundamentalClass N p b ((twistedHomologyConstantIso E N k).hom.hom α) := by
  have h := congrArg (fun φ ↦ φ.hom α)
    ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyπ_comp_twistedHomologyConstantIso_hom
      N k)
  -- The untwisted localization is stated on `TopCat.of E`, which is `E` only up to unfolding, so
  -- the two sides are compared as terms rather than by rewriting.
  exact ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyConstantIso N
    k).toLinearEquiv.map_ne_zero_iff.symm.trans <| (Iff.of_eq (congrArg (· ≠ 0) h)).trans
      (TauCeti.livesOverFundamentalClass_iff N p b _).symm

end Constant

end TauCeti.LocalCoefficientSystem
