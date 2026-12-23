/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# Classes living over the fundamental class

Let $`p : E \to M` be a map to an $`n`-manifold, for instance the projection of a fibration
$`F \hookrightarrow E \to M`, and let $`b \in M`. Barraud, Damian, Humilière and Oancea say that a
class $`\alpha \in H_k(E)` *lives over the fundamental class* of $`M` if its image under the shriek
map $`j_! : H_k(E) \to H_{k-n}(F_b)` of the inclusion $`j` of the point $`b` is nonzero (their
Definition 2.3 and Example 2.4). By their Lemma 2.9 this shriek map is the map to the homology of
$`E` relative to the part of $`E` lying over the complement of a small disc around $`b`, followed by
an identification of that relative group with $`H_{k-n}(F_b)`.

This file works with the topological form of that criterion. The *localization at the fibre*
over $`b` is the map

$`H_k(E) \to H_k(E, E \setminus p^{-1}(b))`

({forward}`TauCeti.fiberLocalization`), and a class lives over the fundamental class at $`b` if its
localization is nonzero ({forward}`TauCeti.LivesOverFundamentalClass`). Being nonzero does not
depend on the identification of the relative group with the homology of the fibre, which is
therefore not needed for the statements below. Restricting to a point $`x` of the fibre factors the
map to the local homology at $`x` through the localization, so a class whose image in
$`H_k(E, E \setminus \{x\})` is nonzero lives over the fundamental class at $`p(x)`
({forward}`TauCeti.LivesOverFundamentalClass.of_singularHomologyToLocalHomology_ne_zero`).

* *Naturality* (the topological form of the source's Proposition 2.12). A map $`\sigma : E \to E'`
  over $`M`, that is with $`p' \circ \sigma = p`, is a map of pairs
  $`(E, E \setminus p^{-1}(b)) \to (E', E' \setminus p'^{-1}(b))`, and localization commutes with it
  ({forward}`TauCeti.homologyMap_comp_fiberLocalization`). Hence if $`\sigma_* \alpha` lives over
  the fundamental class, so does $`\alpha`
  ({forward}`TauCeti.LivesOverFundamentalClass.of_homologyMap`). With $`\sigma = p` and
  $`p' = \operatorname{id}`, a class lives over the fundamental class as soon as its image in
  $`H_k(M)` does ({forward}`TauCeti.LivesOverFundamentalClass.of_homologyMap_proj`). Conversely, if
  $`\sigma` has a left inverse $`\tau` over $`M`, for instance if $`\sigma` is a homeomorphism over
  $`M`, then $`\sigma_* \alpha` lives over the fundamental class exactly when $`\alpha` does
  ({forward}`TauCeti.livesOverFundamentalClass_homologyMap_iff_of_comp_eq_id`). The same holds for a
  fibre homotopy equivalence over $`M`, whose inverse undoes it on homology
  ({forward}`TauCeti.FiberHomotopyEquiv.livesOverFundamentalClass_homologyMap_iff`). Localization
  also commutes with morphisms of coefficients
  ({forward}`TauCeti.fiberLocalization_coefficient_naturality`), so living over the fundamental
  class is unchanged by an isomorphism of coefficients
  ({forward}`TauCeti.livesOverFundamentalClass_homologyMap_coefficient_iff`).
* *Products with a second factor.* For a space $`Y`, the map
  $`p \circ \operatorname{fst} : E \times Y \to M` has fibre $`p^{-1}(b) \times Y`, and localizing a
  cross product $`\alpha \times \beta` at it is the relative cross product of the localization of
  $`\alpha` with $`\beta` ({forward}`TauCeti.fiberLocalization_singularHomologyCross_tmul`); the
  relative cross product is natural for maps of local homology in the first factor
  ({forward}`TauCeti.singularHomologyCrossRel_localHomologyMap_tmul`). So if $`\alpha \times \beta`
  lives over the fundamental class, so does $`\alpha`
  ({forward}`TauCeti.LivesOverFundamentalClass.of_singularHomologyCross`), and $`\beta \ne 0`
  ({forward}`TauCeti.LivesOverFundamentalClass.right_ne_zero_of_singularHomologyCross`). When the
  relative cross product is injective, for instance over a field by the relative Künneth theorem,
  and the homology is projective over a ring without zero divisors, the converse holds
  ({forward}`TauCeti.livesOverFundamentalClass_singularHomologyCross_iff`,
  {forward}`TauCeti.livesOverFundamentalClass_singularHomologyCross_iff_of_field`). Over the
  integers, without projectivity, the cross product $`[M] \times \alpha` of the fundamental class of
  a compact oriented $`n`-manifold $`M` with a class $`\alpha` of a space $`Y` lives over the
  fundamental class for the projection $`M \times Y \to M` exactly when $`\alpha \ne 0`, since the
  local orientation generates $`H_n(M, M \setminus \{b\}; \mathbb{Z})` and the integral relative
  cross product is injective
  ({forward (full := TauCeti.HomologicalOrientation.livesOverFundamentalClass_singularHomologyCross_fundamentalClass_iff)}`HomologicalOrientation.livesOverFundamentalClass_singularHomologyCross_fundamentalClass_iff`
  in namespace TauCeti); similarly, the relative cross product of a local orientation pulled back
  along an open embedding with any nonzero integral class is nonzero
  ({forward (full := TauCeti.HomologicalOrientation.singularHomologyCrossRel_localHomologyIsoOfIsOpenEmbedding_inv_ne_zero)}`HomologicalOrientation.singularHomologyCrossRel_localHomologyIsoOfIsOpenEmbedding_inv_ne_zero`
  in namespace TauCeti).
* *Products of two maps.* For $`p : E \to M` and $`q : Y \to N`, the fibre of
  $`p \times q : E \times Y \to M \times N` over $`(b, c)` is $`p^{-1}(b) \times q^{-1}(c)`. If
  $`\alpha \times \beta` lives over the fundamental class at $`(b, c)`, then $`\alpha` lives over it
  at $`b` and $`\beta` at $`c`
  ({forward}`TauCeti.LivesOverFundamentalClass.left_of_singularHomologyCross_prodMap`,
  {forward}`TauCeti.LivesOverFundamentalClass.right_of_singularHomologyCross_prodMap`). A map
  missing a fibre is killed by the localization at it
  ({forward}`TauCeti.homologyMap_comp_fiberLocalization_eq_zero`).
* *The trivial fibration.* For the identity of a compact oriented $`n`-manifold $`M` and integer
  coefficients, the localization of $`H_n(M)` at a point is the map to the local homology
  $`H_n(M, M \setminus \{b\})`, and the multiple $`d \cdot [M]` of the fundamental class lives over
  the fundamental class exactly when $`d \ne 0`
  ({forward}`TauCeti.HomologicalOrientation.livesOverFundamentalClass_id_zsmul_fundamentalClass_iff`).
  When $`M` is moreover connected, the classes of $`H_n(M)` that live over the fundamental class are
  exactly the nonzero ones
  ({forward}`TauCeti.HomologicalOrientation.livesOverFundamentalClass_id_iff`). This is the remark
  following the source's Definition 2.3: for trivial coefficients these are the nonzero multiples of
  the fundamental class.
* *Fundamental classes with coefficients.* With nontrivial coefficients, a fundamental class
  ({name}`TauCeti.IsFundamentalClass`) of an $`n`-manifold lives over the fundamental class for its
  identity ({forward}`TauCeti.IsFundamentalClass.livesOverFundamentalClass_id`), and a class whose
  image is a fundamental class lives over the fundamental class
  ({forward}`TauCeti.IsFundamentalClass.livesOverFundamentalClass_of_homologyMap`). No orientation
  enters: with coefficients in {lean}`ZMod 2`, every compact manifold has a fundamental class
  ({name}`TauCeti.existsUnique_isFundamentalClass_of_subsingleton_units`), and the hypothesis that
  $`(p \circ \varphi)_*[S]` is the fundamental class of $`M` is the mod $`2` degree hypothesis of
  the source's Theorem 5.15. Over a division ring, on a connected manifold, the classes of $`H_n(M)`
  living over the fundamental class for the identity are the nonzero ones
  ({forward}`TauCeti.livesOverFundamentalClass_id_iff_ne_zero`).
* *Classes of nonzero degree.* If $`\alpha \in H_n(E; \mathbb{Z})` satisfies
  $`p_* \alpha = d \cdot [M]`, then $`p` sends the localization of $`\alpha` at the fibre over $`b`
  to $`d` times the local orientation at $`b`
  ({forward}`TauCeti.HomologicalOrientation.localHomologyMap_fiberLocalization_of_homologyMap_eq_zsmul`),
  so when $`d \ne 0`, $`\alpha` lives over the fundamental class at every point
  ({forward}`TauCeti.HomologicalOrientation.livesOverFundamentalClass_of_homologyMap_eq_zsmul`). In
  particular, for a compact oriented $`n`-manifold $`S` and a map $`\varphi : S \to E` such that
  $`(p \circ \varphi)_*[S] = d \cdot [M]` with $`d \ne 0`, the class $`\varphi_*[S]` lives over the
  fundamental class
  ({forward}`TauCeti.HomologicalOrientation.livesOverFundamentalClass_mapFundamentalClass`); this is
  the degree hypothesis of the source's Theorems 5.10 and 5.14, stated homologically. For a section
  $`s` of $`p` the class $`s_*[M]` lives over the fundamental class
  ({forward}`TauCeti.HomologicalOrientation.livesOverFundamentalClass_mapFundamentalClass_of_section`),
  as for the constant spheres in the evaluation fibration $`\operatorname{Map}(S^2, Q) \to Q` of the
  source's §6.3.
* *Removing the part carried by a section.* For a section $`s` of $`p`, the class
  $`\alpha - s_* p_* \alpha` has image zero in $`H_k(M)`
  ({forward}`TauCeti.homologyMap_sub_homologyMap_section`), and its localization at the fibre over
  $`b` is that of $`\alpha` minus the image under $`s` of the local homology class of $`p_* \alpha`
  at $`b` ({forward}`TauCeti.fiberLocalization_sub_homologyMap_section`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Example 2.4,
  Lemma 2.9, Proposition 2.12) and §§5–6.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, local homology and fundamental classes.
-/

public section

noncomputable section

open CategoryTheory Limits Set MonoidalCategory

universe w v u

namespace TauCeti

section Localization

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {E E' : Type w} {M : Type*} [TopologicalSpace E] [TopologicalSpace E']

/-- The *localization at the fibre* of a map $`p : E \to M` over a point {lean}`b`: the map
$`H_k(E) \to H_k(E, E \setminus p^{-1}(b))` from the singular homology of {lean}`E` to its homology
relative to the complement of the fibre. A class lives over the fundamental class of {lean}`M` at
{lean}`b` when its localization is nonzero ({forward}`TauCeti.LivesOverFundamentalClass`). -/
abbrev fiberLocalization (p : E → M) (b : M) (k : ℕ) :
    (TopCat.toSSet.obj (TopCat.of E)).homology R k ⟶ localHomology R (p ⁻¹' {b}) k :=
  (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set (TopCat.of E))).singularHomologyπ R k

/-- *Naturality of the localization at the fibre*: for a map $`\sigma : E \to E'` over {lean}`M`,
that is with $`p' \circ \sigma = p`, localizing $`\sigma_* \alpha` at the fibre of {lean}`p'` over
{lean}`b` is the image under {lean}`σ` of the localization of $`\alpha` at the fibre of {lean}`p`.
This is the topological form of the naturality of the shriek map of a point under maps of fibrations
(Barraud–Damian–Humilière–Oancea, Proposition 2.12). -/
@[reassoc]
theorem homologyMap_comp_fiberLocalization (σ : C(E, E')) {p : E → M} {p' : E' → M}
    (h : p' ∘ σ = p) (b : M) (k : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom σ)) R k ≫ fiberLocalization R p' b k =
      fiberLocalization R p b k ≫
        localHomologyMap R σ (by rw [← preimage_comp, h]) k :=
  homologyMap_comp_singularHomologyπ_ofSubset R σ _ k

/-- For the identity of {lean}`M`, the localization at the fibre over {lean}`b` is the quotient map
to $`H_k(M, M \setminus M)` followed by restriction to the local homology
$`H_k(M, M \setminus \{b\})` at {lean}`b`. -/
theorem fiberLocalization_id {M : Type w} [TopologicalSpace M] (b : M) (k : ℕ) :
    fiberLocalization R (id : M → M) b k =
      (TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ R k ≫
        localHomologyRestriction R (subset_univ {b}) k := by
  have hB : MapsTo (𝟙 (TopCat.of M)) ((univ : Set (TopCat.of M))ᶜ) ({b}ᶜ : Set (TopCat.of M)) :=
    fun x hx ↦ compl_subset_compl.2 (subset_univ {b}) hx
  have h := TopPair.singularHomologyπ_naturality (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) hB) R k
  rw [TopPair.ofSubsetMap_fst] at h
  rw [localHomologyRestriction_def, ← h]
  erw [TopCat.toSSet.map_id, SSet.homologyMap_id, Category.id_comp]

/-- *Naturality of the localization at the fibre in the coefficients*: a morphism
$`\varphi : R \longrightarrow R'` of coefficients commutes with the localization at the fibre of
{lean}`p` over {lean}`b`. -/
@[reassoc]
theorem fiberLocalization_coefficient_naturality {R R' : A} (φ : R ⟶ R') (p : E → M) (b : M)
    (k : ℕ) :
    HomologicalComplex.homologyMap (((SSet.chainComplexFunctor A).map φ).app
        (TopCat.toSSet.obj (TopCat.of E))) k ≫ fiberLocalization R' p b k =
      fiberLocalization R p b k ≫ HomologicalComplex.homologyMap
        (((SSetPair.chainComplexFunctor A).map φ).app
          (TopPair.toSSetPair.obj (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set (TopCat.of E))))) k :=
  SSetPair.homologyπ_coefficient_naturality
    (TopPair.toSSetPair.obj (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set (TopCat.of E)))) φ k

/-- A map $`\sigma : E' \to E` missing the fibre of {lean}`p` over {lean}`b` is killed by the
localization at that fibre: $`\sigma_*` followed by $`H_k(E) \to H_k(E, E \setminus p^{-1}(b))` is
zero.
-/
@[reassoc]
theorem homologyMap_comp_fiberLocalization_eq_zero (σ : C(E', E)) {p : E → M} {b : M}
    (hσ : ∀ x, p (σ x) ≠ b) (k : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom σ)) R k ≫ fiberLocalization R p b k = 0 := by
  -- By naturality the composite is the localization of `E'` at the empty fibre of `p ∘ σ`,
  -- whose target `Hₖ(E', E')` vanishes.
  rw [homologyMap_comp_fiberLocalization R σ rfl b k]
  have he : (p ∘ σ) ⁻¹' {b} = ∅ := eq_empty_of_forall_notMem hσ
  have hz : IsZero (localHomology R ((p ∘ σ) ⁻¹' {b}) k) := by
    rw [he]
    exact isZero_localHomology_empty R k
  rw [hz.eq_of_tgt (fiberLocalization R (p ∘ σ) b k) 0, zero_comp]

end Localization

section LivesOver

variable {Λ : Type*} [Ring Λ] (R : ModuleCat.{w} Λ)
  {E E' : Type w} {M : Type*} [TopologicalSpace E] [TopologicalSpace E']

/-- A class $`\alpha \in H_k(E)` *lives over the fundamental class* of {lean}`M` at {lean}`b`, for a
map $`p : E \to M`, if its localization $`H_k(E) \to H_k(E, E \setminus p^{-1}(b))` at the fibre
over {lean}`b` is nonzero.

For a fibration over an $`n`-manifold the target is identified with $`H_{k-n}(p^{-1}(b))`, and the
localization with the shriek map of the inclusion of {lean}`b` (Barraud–Damian–Humilière–Oancea,
Lemma 2.9), so this is their Definition 2.3 for the local system of chains on the fibre (their
Example 2.4). For the identity of a compact connected oriented $`n`-manifold and integer
coefficients, the classes of $`H_n(M; \mathbb{Z})` living over the fundamental class are the nonzero
multiples of the fundamental class
({forward}`TauCeti.HomologicalOrientation.livesOverFundamentalClass_id_iff`). -/
def LivesOverFundamentalClass (p : E → M) (b : M) {k : ℕ}
    (α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)) : Prop :=
  (fiberLocalization R p b k).hom α ≠ 0

theorem livesOverFundamentalClass_iff (p : E → M) (b : M) {k : ℕ}
    (α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)) :
    LivesOverFundamentalClass R p b α ↔ (fiberLocalization R p b k).hom α ≠ 0 :=
  Iff.rfl

/-- For the identity of {lean}`M`, the localization at the fibre over {lean}`b` is the map
$`H_k(M) \to H_k(M, M \setminus \{b\})` to the local homology at {lean}`b`. -/
theorem fiberLocalization_id_apply {M : Type w} [TopologicalSpace M] (b : M) {k : ℕ}
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology R k : ModuleCat.{w} Λ)) :
    (fiberLocalization R (id : M → M) b k).hom μ = singularHomologyToLocalHomology R b k μ := by
  rw [fiberLocalization_id]
  -- After this rewrite the composite lands in `localHomology R {b} k` while the goal expects
  -- `localHomology R (id ⁻¹' {b}) k`. The two agree only after unfolding `id ⁻¹' {b}`, so the
  -- goal is not type-correct at reducible transparency and `rw` cannot match `comp_apply` or
  -- `singularHomologyToLocalHomology_apply`; `erw` matches up to this unfolding.
  erw [ModuleCat.comp_apply]
  erw [← singularHomologyToLocalHomology_apply]

/-- Living over the fundamental class only depends on the fibre: for maps $`p : E \to M` and
$`p' : E \to M'` with $`p^{-1}(b) = p'^{-1}(b')`, a class lives over the fundamental class at
{lean}`b` for {lean}`p` exactly when it does at {lean}`b'` for {lean}`p'`. -/
theorem livesOverFundamentalClass_congr {M' : Type*} {p : E → M} {p' : E → M'} {b : M} {b' : M'}
    (h : p ⁻¹' {b} = p' ⁻¹' {b'}) {k : ℕ}
    (α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)) :
    LivesOverFundamentalClass R p b α ↔ LivesOverFundamentalClass R p' b' α := by
  rw [livesOverFundamentalClass_iff, livesOverFundamentalClass_iff, fiberLocalization,
    fiberLocalization, h]

/-- The zero class does not live over the fundamental class. -/
@[simp]
theorem not_livesOverFundamentalClass_zero (p : E → M) (b : M) (k : ℕ) :
    ¬LivesOverFundamentalClass R p b
      (0 : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)) :=
  fun h ↦ h (map_zero _)

/-- A class lives over the fundamental class at {lean}`b` if one of its scalar multiples does. -/
theorem LivesOverFundamentalClass.of_smul {p : E → M} {b : M} {k : ℕ}
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)} (c : Λ)
    (h : LivesOverFundamentalClass R p b (c • α)) : LivesOverFundamentalClass R p b α :=
  fun h' ↦ h (by rw [map_smul, h', smul_zero])

/-- A class lives over the fundamental class at {lean}`p x` as soon as its image
$`H_k(E) \to H_k(E, E \setminus \{x\})` in the local homology at the point {lean}`x` is nonzero:
that image is the localization at the fibre $`p^{-1}(p x) \ni x` followed by restriction to
{lean}`({x} : Set E)`. -/
theorem LivesOverFundamentalClass.of_singularHomologyToLocalHomology_ne_zero {p : E → M} {x : E}
    {k : ℕ} {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)}
    (h : singularHomologyToLocalHomology R x k α ≠ 0) : LivesOverFundamentalClass R p (p x) α := by
  have hx : ({x} : Set E) ⊆ p ⁻¹' {p x} := singleton_subset_iff.2 rfl
  intro h'
  apply h
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ]
  exact (singularHomologyπ_localHomologyRestriction_apply R hx k α).symm.trans
    ((congrArg (localHomologyRestriction R hx k).hom h').trans (map_zero _))

/-- *Classes living over the fundamental class pull back along maps over the base.* If
$`\sigma : E \to E'` satisfies $`p' \circ \sigma = p` and $`\sigma_* \alpha` lives over the
fundamental class at {lean}`b` for {lean}`p'`, then {lean}`α` lives over the fundamental class at
{lean}`b` for {lean}`p`. -/
theorem LivesOverFundamentalClass.of_homologyMap (σ : C(E, E')) {p : E → M} {p' : E' → M}
    (h : p' ∘ σ = p) {b : M} {k : ℕ}
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)}
    (hα : LivesOverFundamentalClass R p' b
      ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom σ)) R k).hom α)) :
    LivesOverFundamentalClass R p b α := by
  intro h'
  apply hα
  rw [← ModuleCat.comp_apply, homologyMap_comp_fiberLocalization R σ h b k,
    ModuleCat.comp_apply, h', map_zero]

/-- If the image $`p_* \alpha` of a class of {lean}`E` in the homology of {lean}`M` lives over the
fundamental class at {lean}`b`, then {lean}`α` lives over the fundamental class at {lean}`b` for
{lean}`p`. -/
theorem LivesOverFundamentalClass.of_homologyMap_proj {M : Type w} [TopologicalSpace M]
    (p : C(E, M))
    {b : M} {k : ℕ}
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)}
    (hα : LivesOverFundamentalClass R id b
      ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom p)) R k).hom α)) :
    LivesOverFundamentalClass R p b α :=
  hα.of_homologyMap R p (Function.id_comp _)

/-- *Classes living over the fundamental class push forward along maps over the base with a left
inverse over the base.* If $`\sigma : E \to E'` and $`\tau : E' \to E` satisfy
$`\tau \circ \sigma = id`, $`p' \circ \sigma = p` and $`p \circ \tau = p'`, for instance a
homeomorphism over {lean}`M` and its inverse, then $`\sigma_* \alpha` lives over the fundamental
class at {lean}`b` for {lean}`p'` exactly when {lean}`α` does for {lean}`p`. -/
theorem livesOverFundamentalClass_homologyMap_iff_of_comp_eq_id (σ : C(E, E')) (τ : C(E', E))
    (hτ : τ.comp σ = ContinuousMap.id E) {p : E → M} {p' : E' → M} (h : p' ∘ σ = p)
    (h' : p ∘ τ = p') {b : M} {k : ℕ}
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)} :
    LivesOverFundamentalClass R p' b
        ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom σ)) R k).hom α) ↔
      LivesOverFundamentalClass R p b α := by
  refine ⟨fun hα ↦ hα.of_homologyMap R σ h, fun hα ↦ ?_⟩
  -- `τ_* σ_* α = α`, so `α` is the image of `σ_* α` under a map over `M`.
  have key : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom τ)) R k).hom
      ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom σ)) R k).hom α) = α := by
    simp [← ContinuousMap.homologyMap_comp_apply, hτ]
  exact LivesOverFundamentalClass.of_homologyMap R τ h' (by rwa [key])

/-- *A fibre homotopy equivalence preserves and reflects living over the fundamental class.* For a
fibre homotopy equivalence {lean}`Φ` from $`p : E \to M` to $`q : E' \to M`, the image under
{lean}`Φ` of a class $`\alpha \in H_k(E)` lives over the fundamental class at {lean}`b` for
{lean}`q` exactly when {lean}`α` does for {lean}`p`. -/
theorem FiberHomotopyEquiv.livesOverFundamentalClass_homologyMap_iff [TopologicalSpace M]
    {p : C(E, M)} {q : C(E', M)} (Φ : FiberHomotopyEquiv p q) {b : M} {k : ℕ}
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)} :
    LivesOverFundamentalClass R q b
        ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom Φ.toFun)) R k).hom α) ↔
      LivesOverFundamentalClass R p b α := by
  refine ⟨fun hα ↦ hα.of_homologyMap R Φ.toFun (congrArg DFunLike.coe Φ.comp_toFun), fun hα ↦ ?_⟩
  -- The composite `Φ⁻¹ ∘ Φ` is homotopic to the identity, so it acts trivially on homology.
  have key : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom Φ.invFun)) R k).hom
      ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom Φ.toFun)) R k).hom α) = α := by
    rw [← ContinuousMap.homologyMap_comp_apply,
      ContinuousMap.Homotopic.homologyMap_eq ⟨Φ.left_inv.some.toHomotopy⟩]
    simp
  exact LivesOverFundamentalClass.of_homologyMap R Φ.invFun
    (congrArg DFunLike.coe Φ.comp_invFun) (key.symm ▸ hα)

/-- *Living over the fundamental class does not depend on the coefficients up to isomorphism.* For
an isomorphism $`\varphi : R \cong R'` of coefficient modules, the image of $`\alpha \in H_k(E; R)`
in $`H_k(E; R')` lives over the fundamental class at {lean}`b` exactly when {lean}`α` does. -/
theorem livesOverFundamentalClass_homologyMap_coefficient_iff {R' : ModuleCat.{w} Λ}
    (φ : R ≅ R') {p : E → M} {b : M} {k : ℕ}
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)} :
    LivesOverFundamentalClass R' p b ((HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor (ModuleCat.{w} Λ)).map φ.hom).app
          (TopCat.toSSet.obj (TopCat.of E))) k).hom α) ↔
      LivesOverFundamentalClass R p b α := by
  -- The coefficient map on relative homology is an isomorphism, hence injective.
  have hinj := (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap
    (((SSetPair.chainComplexFunctor (ModuleCat.{w} Λ)).map φ.hom).app
      (TopPair.toSSetPair.obj (TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set (TopCat.of E))))) k)).1
    inferInstance
  have hc := ConcreteCategory.congr_hom (fiberLocalization_coefficient_naturality φ.hom p b k) α
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hc
  rw [livesOverFundamentalClass_iff, livesOverFundamentalClass_iff, hc]
  exact (map_ne_zero_iff _ hinj)

section Section

variable {M : Type w} [TopologicalSpace M] (p : C(E, M)) (s : C(M, E))
  (hs : p.comp s = ContinuousMap.id M)
include hs

/-- *Removing the part of a class carried by a section.* For a section {lean}`s` of $`p : E \to M`,
the class $`\alpha - s_* p_* \alpha` has image zero in $`H_k(M)`. -/
theorem homologyMap_sub_homologyMap_section {k : ℕ}
    (α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)) :
    (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom p)) R k).hom
        (α - (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom s)) R k).hom
          ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom p)) R k).hom α)) = 0 := by
  rw [map_sub, ← ContinuousMap.homologyMap_comp_apply, hs]
  simp

/-- *Localizing a class with the part carried by a section removed.* For a section {lean}`s` of
$`p : E \to M`, the localization at the fibre over {lean}`b` of $`\alpha - s_* p_* \alpha` is that
of {lean}`α` minus the image under {lean}`s` of the local homology class of $`p_* \alpha` at
{lean}`b`. -/
theorem fiberLocalization_sub_homologyMap_section (b : M) {k : ℕ}
    (α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)) :
    (fiberLocalization R p b k).hom
        (α - (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom s)) R k).hom
          ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom p)) R k).hom α)) =
      (fiberLocalization R p b k).hom α -
        (localHomologyMap R s
            (by rw [← preimage_comp, ← ContinuousMap.coe_comp, hs, ContinuousMap.coe_id]) k).hom
          ((fiberLocalization R id b k).hom
            ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom p)) R k).hom α)) := by
  rw [map_sub, ← ModuleCat.comp_apply (fiberLocalization R id b k),
    ← homologyMap_comp_fiberLocalization R s (p := id) (p' := p)
      (by rw [← ContinuousMap.coe_comp, hs, ContinuousMap.coe_id]) b k, ModuleCat.comp_apply]

end Section

end LivesOver

section FundamentalClass

variable {Λ : Type*} [Ring Λ] {N : ModuleCat.{w} Λ} {E M V : Type w} [TopologicalSpace E]
  [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V M] {n : ℕ} (hn : Module.finrank ℝ V = n)

include hn in
/-- *A fundamental class lives over itself.* On an {lean}`n`-manifold {lean}`M`, with nontrivial
coefficients, a fundamental class of $`H_n(M; N)` lives over the fundamental class at every point,
for the identity of {lean}`M`: its localization at {lean}`b` is its image in the local homology
$`H_n(M, M \setminus \{b\}; N)`, which generates that nontrivial module. No orientation is involved,
so with coefficients in {lean}`ZMod 2` this applies to every compact manifold. -/
theorem IsFundamentalClass.livesOverFundamentalClass_id [Nontrivial N]
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} Λ)}
    (hμ : IsFundamentalClass μ) (b : M) : LivesOverFundamentalClass N id b μ := by
  rw [livesOverFundamentalClass_iff, fiberLocalization_id_apply]
  exact hμ.singularHomologyToLocalHomology_ne_zero hn b

include hn in
/-- *Classes over a fundamental class live over the fundamental class.* Let $`p : E \to M` be a map
to an {lean}`n`-manifold and let $`\alpha \in H_n(E; N)`, with nontrivial coefficients, be such that
$`p_* \alpha` is a fundamental class of {lean}`M`. Then {lean}`α` lives over the fundamental class
of {lean}`M` at every point. With coefficients in {lean}`ZMod 2`, this is the mod $`2` degree
hypothesis of Barraud–Damian–Humilière–Oancea, Theorem 5.15, stated homologically. -/
theorem IsFundamentalClass.livesOverFundamentalClass_of_homologyMap [Nontrivial N]
    (p : C(E, M)) {α : ((TopCat.toSSet.obj (TopCat.of E)).homology N n : ModuleCat.{w} Λ)}
    (hα : IsFundamentalClass ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom p)) N n).hom α))
    (b : M) : LivesOverFundamentalClass N p b α :=
  LivesOverFundamentalClass.of_homologyMap_proj N p (hα.livesOverFundamentalClass_id hn b)

include hn in
/-- *The trivial fibration over a field.* On a connected {lean}`n`-manifold, with coefficients in a
division ring {lean}`K`, a class of $`H_n(M; K)` lives over the fundamental class at a point, for
the identity of {lean}`M`, exactly when it is nonzero. No orientation is needed; with coefficients
in {lean}`ZMod 2` this is the remark following Barraud–Damian–Humilière–Oancea, Definition 2.3, for
every compact connected manifold. A noncompact connected manifold has no nonzero such class. -/
theorem livesOverFundamentalClass_id_iff_ne_zero [T2Space M] [ConnectedSpace M]
    {K : Type w} [DivisionRing K] (b : M)
    (γ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)) :
    LivesOverFundamentalClass (ModuleCat.of K K) id b γ ↔ γ ≠ 0 := by
  refine ⟨fun h hγ ↦ not_livesOverFundamentalClass_zero (ModuleCat.of K K) id b n (hγ ▸ h),
    fun hγ ↦ ?_⟩
  -- A nonzero class of `Hₙ(M; K)` forces the connected manifold `M` to be compact.
  have : CompactSpace M := compactSpace_of_nontrivial_singularHomology (ModuleCat.of K K) hn le_rfl
    (h := ⟨⟨γ, 0, hγ⟩⟩)
  exact ((isFundamentalClass_iff_ne_zero hn γ).2 hγ).livesOverFundamentalClass_id hn b

end FundamentalClass

section Cross

section General

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A] [MonoidalPreadditive A]
  [HasCoproducts.{w} A]
  [∀ (T : A) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : A) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (R S : A) {E Y M : Type w} [TopologicalSpace E] [TopologicalSpace Y]

/-- *Localization of a cross product at the fibre.* For $`p : E \to M` and a space {lean}`Y`, the
fibre of $`p \circ \operatorname{fst} : E \times Y \to M` over {lean}`b` is $`p^{-1}(b) \times Y`.
Localizing the cross product of $`\alpha \in H_i(E; R)` and $`\beta \in H_j(Y; S)` at this fibre
gives the relative cross product of the localization of $`\alpha` at $`p^{-1}(b)` with $`\beta`. -/
@[reassoc]
theorem singularHomologyCross_comp_fiberLocalization (p : E → M) (b : M) (i j n : ℕ)
    (h : i + j = n)
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).homology i))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft
      (((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set (TopCat.of E))).singularChainComplex R).homology i))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopCat.toSSet.obj (TopCat.of Y)).chainComplex S).cycles j))]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight
      (((TopCat.toSSet.obj (TopCat.of Y)).chainComplex S).X ((ComplexShape.down ℕ).prev j)))] :
    TopCat.singularHomologyCross (TopCat.of E) (TopCat.of Y) R S i j n h ≫
        fiberLocalization (R ⊗ S) (p ∘ Prod.fst) b n =
      (fiberLocalization R p b i ▷ (TopCat.toSSet.obj (TopCat.of Y)).homology S j) ≫
        TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h :=
  TopCat.singularHomologyCross_comp_singularHomologyπ (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S
    i j n h

end General

variable {k : Type w} [CommRing k] (R S : ModuleCat.{w} k) {E Y M : Type w} [TopologicalSpace E]
  [TopologicalSpace Y]

/-- The localization of $`\alpha \times \beta` at the fibre of
$`p \circ \operatorname{fst} : E \times Y \to M` over {lean}`b` is the relative cross product of the
localization of {lean}`α` at the fibre of {lean}`p` with {lean}`β`. -/
theorem fiberLocalization_singularHomologyCross_tmul (p : E → M) (b : M) {i j n : ℕ}
    (h : i + j = n) (α : ((TopCat.toSSet.obj (TopCat.of E)).homology R i : ModuleCat.{w} k))
    (β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)) :
    (fiberLocalization (R ⊗ S) (p ∘ Prod.fst) b n).hom
        ((TopCat.singularHomologyCross (TopCat.of E) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β)) =
      (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h).hom
        ((fiberLocalization R p b i).hom α ⊗ₜ β) :=
  ConcreteCategory.congr_hom (singularHomologyCross_comp_fiberLocalization R S p b i j n h) (α ⊗ₜ β)

/-- Naturality of the relative cross product in the pair, read in local homology: for a map
$`f : X \to X'` with $`f^{-1}(T) \subseteq S'`, the relative cross product of $`f_* a` with
{lean}`b` is the image under $`f \times id` of the relative cross product of {lean}`a` with
{lean}`b`. -/
theorem singularHomologyCrossRel_localHomologyMap_tmul {X X' : Type w} [TopologicalSpace X]
    [TopologicalSpace X'] (f : C(X, X')) {S' : Set X} {T : Set X'} (h : f ⁻¹' T ⊆ S') {i j n : ℕ}
    (hn : i + j = n) (a : localHomology (A := ModuleCat.{w} k) R S' i)
    (b : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)) :
    (TopCat.singularHomologyCrossRel (TopCat.of X') (TopCat.of Y) Tᶜ R S i j n hn).hom
        ((localHomologyMap R f h i).hom a ⊗ₜ b) =
      (localHomologyMap (R ⊗ S) (f.prodMap (ContinuousMap.id Y)) (S := Prod.fst ⁻¹' S')
        (T := Prod.fst ⁻¹' T) (fun _ hz ↦ h hz) n).hom
        ((TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) S'ᶜ R S i j n hn).hom
          (a ⊗ₜ b)) := by
  have h' : f.prodMap (ContinuousMap.id Y) ⁻¹' (Prod.fst ⁻¹' T) ⊆ Prod.fst ⁻¹' S' :=
    fun _ hz ↦ h hz
  have hf : Set.MapsTo (TopCat.ofHom f) S'ᶜ Tᶜ := fun _ hx hfx ↦ hx (h hfx)
  -- Naturality for `f` and the identity of `Y`, with the product map read as `f × id`.
  have hnat := TopCat.singularHomologyCrossRel_naturality (TopCat.of X) (TopCat.of Y) S'ᶜ R S i j
    n hn (B' := Tᶜ) (TopCat.ofHom f) hf (𝟙 (TopCat.of Y))
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id] at hnat
  have hfg : TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f ⊗ₘ 𝟙 (TopCat.of Y))
      (TopCat.mapsTo_tensorHom_preimage_fst _ _ hf)) (R ⊗ S) n =
      localHomologyMap (R ⊗ S) (f.prodMap (ContinuousMap.id Y)) h' n := by
    -- The map underlying `f ⊗ₘ 𝟙` is the product map (`TopCat.tensor_apply`).
    have hfY : TopCat.ofHom f ⊗ₘ 𝟙 (TopCat.of Y) = TopCat.ofHom (f.prodMap (ContinuousMap.id Y)) :=
      TopCat.hom_ext (ContinuousMap.ext fun z ↦ TopCat.tensor_apply _ _ z)
    have h₁ : TopPair.ofSubsetMap (TopCat.ofHom f ⊗ₘ 𝟙 (TopCat.of Y))
        (TopCat.mapsTo_tensorHom_preimage_fst _ _ hf) =
        TopPair.ofSubsetMap (X := TopCat.of (X × Y)) (Y := TopCat.of (X' × Y))
          (B := (Prod.fst ⁻¹' S')ᶜ) (B' := (Prod.fst ⁻¹' T)ᶜ)
          (TopCat.ofHom (f.prodMap (ContinuousMap.id Y)))
          ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h')) :=
      TopPair.hom_ext_of_fst _
        (Eq.trans (TopPair.ofSubsetMap_fst _ _) (hfY.trans (TopPair.ofSubsetMap_fst _ _).symm))
    exact (congrArg (fun φ ↦ TopPair.singularHomologyMap φ _ n) h₁).trans
      (localHomologyMap_def _ (f.prodMap (ContinuousMap.id Y)) h' n).symm
  rw [hfg] at hnat
  exact (congrArg (fun x ↦ (TopCat.singularHomologyCrossRel (TopCat.of X') (TopCat.of Y) Tᶜ
    R S i j n hn).hom (x ⊗ₜ b)) (ConcreteCategory.congr_hom (localHomologyMap_def R f h i) a)).trans
    (ConcreteCategory.congr_hom hnat (a ⊗ₜ b))

/-- Naturality of the relative cross product in the second factor, read in local homology: for a map
$`g : Y \to Y'`, the relative cross product of {lean}`a` with $`g_* b` is the image under
$`id \times g` of the relative cross product of {lean}`a` with {lean}`b`. -/
theorem singularHomologyCrossRel_tmul_homologyMap {X Y Y' : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Y'] (g : C(Y, Y')) {T : Set X} {i j n : ℕ}
    (hn : i + j = n) (a : localHomology (A := ModuleCat.{w} k) R T i)
    (b : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)) :
    (TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y') Tᶜ R S i j n hn).hom
        (a ⊗ₜ (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom g)) S j).hom b) =
      (localHomologyMap (R ⊗ S) ((ContinuousMap.id X).prodMap g) (S := Prod.fst ⁻¹' T)
        (T := Prod.fst ⁻¹' T) (fun _ hz ↦ hz) n).hom
        ((TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) Tᶜ R S i j n hn).hom
          (a ⊗ₜ b)) := by
  have h' : (ContinuousMap.id X).prodMap g ⁻¹' (Prod.fst ⁻¹' T) ⊆ Prod.fst ⁻¹' T :=
    fun _ hz ↦ hz
  have hT : Set.MapsTo (𝟙 (TopCat.of X)) Tᶜ Tᶜ := fun _ hx ↦ hx
  have hnat := TopCat.singularHomologyCrossRel_naturality (TopCat.of X) (TopCat.of Y) Tᶜ R S i j
    n hn (B' := Tᶜ) (𝟙 (TopCat.of X)) hT (TopCat.ofHom g)
  rw [← localHomologyRestriction_def R (subset_refl T) i, localHomologyRestriction_refl,
    MonoidalCategory.id_tensorHom] at hnat
  have hfg : TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of X) ⊗ₘ TopCat.ofHom g)
      (TopCat.mapsTo_tensorHom_preimage_fst _ _ hT)) (R ⊗ S) n =
      localHomologyMap (R ⊗ S) ((ContinuousMap.id X).prodMap g) h' n := by
    have hXg : 𝟙 (TopCat.of X) ⊗ₘ TopCat.ofHom g =
        TopCat.ofHom ((ContinuousMap.id X).prodMap g) :=
      TopCat.hom_ext (ContinuousMap.ext fun z ↦ TopCat.tensor_apply _ _ z)
    have h₁ : TopPair.ofSubsetMap (𝟙 (TopCat.of X) ⊗ₘ TopCat.ofHom g)
        (TopCat.mapsTo_tensorHom_preimage_fst _ _ hT) =
        TopPair.ofSubsetMap (X := TopCat.of (X × Y)) (Y := TopCat.of (X × Y'))
          (B := (Prod.fst ⁻¹' T)ᶜ) (B' := (Prod.fst ⁻¹' T)ᶜ)
          (TopCat.ofHom ((ContinuousMap.id X).prodMap g))
          ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h')) :=
      TopPair.hom_ext_of_fst _
        (Eq.trans (TopPair.ofSubsetMap_fst _ _) (hXg.trans (TopPair.ofSubsetMap_fst _ _).symm))
    exact (congrArg (fun φ ↦ TopPair.singularHomologyMap φ _ n) h₁).trans
      (localHomologyMap_def _ ((ContinuousMap.id X).prodMap g) h' n).symm
  rw [hfg] at hnat
  exact ConcreteCategory.congr_hom hnat (a ⊗ₜ b)

/-- If the cross product $`\alpha \times \beta \in H_n(E \times Y; R \otimes S)` lives over the
fundamental class at {lean}`b` for $`p \circ \operatorname{fst} : E \times Y \to M`, then {lean}`α`
lives over the fundamental class at {lean}`b` for {lean}`p`. -/
theorem LivesOverFundamentalClass.of_singularHomologyCross {p : E → M} {b : M} {i j n : ℕ}
    (h : i + j = n) {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)}
    (hαβ : LivesOverFundamentalClass (R ⊗ S) (p ∘ Prod.fst) b
      ((TopCat.singularHomologyCross (TopCat.of E) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β))) :
    LivesOverFundamentalClass R p b α := by
  intro hα
  refine hαβ ((fiberLocalization_singularHomologyCross_tmul R S p b h α β).trans ?_)
  rw [hα]
  -- The tensor product of `ModuleCat` is not syntactically `TensorProduct`, so `simp` does not
  -- apply `TensorProduct.zero_tmul` here.
  exact (congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)

/-- If the cross product $`\alpha \times \beta \in H_n(E \times Y; R \otimes S)` lives over the
fundamental class at {lean}`b` for $`p \circ \operatorname{fst} : E \times Y \to M`, then
$`\beta \ne 0`. -/
theorem LivesOverFundamentalClass.right_ne_zero_of_singularHomologyCross {p : E → M} {b : M}
    {i j n : ℕ} (h : i + j = n)
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)}
    (hαβ : LivesOverFundamentalClass (R ⊗ S) (p ∘ Prod.fst) b
      ((TopCat.singularHomologyCross (TopCat.of E) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β))) :
    β ≠ 0 := by
  rintro rfl
  exact hαβ ((fiberLocalization_singularHomologyCross_tmul R S p b h α 0).trans <|
    (congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _))

/-- *Cross products living over the fundamental class.* The cross product
$`\alpha \times \beta \in H_n(E \times Y; R \otimes S)` lives over the fundamental class at
{lean}`b` for $`p \circ \operatorname{fst} : E \times Y \to M` if and only if {lean}`α` lives over
the fundamental class at {lean}`b` for {lean}`p` and $`\beta \ne 0`, provided the relative cross
product is injective and the two homology modules are projective over a ring without zero divisors.
This holds for all coefficient modules over a field, by the relative Künneth theorem
({name}`TopCat.mono_singularHomologyCrossRel`). -/
@[simp]
theorem livesOverFundamentalClass_singularHomologyCross_iff [NoZeroDivisors k] {p : E → M} {b : M}
    {i j n : ℕ} (h : i + j = n)
    [Module.Projective k (localHomology R (p ⁻¹' {b}) i : ModuleCat.{w} k)]
    [Module.Projective k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) j).obj S).obj (TopCat.of Y) :
        ModuleCat.{w} k)]
    [Mono (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h)]
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)} :
    LivesOverFundamentalClass (R ⊗ S) (p ∘ Prod.fst) b
      ((TopCat.singularHomologyCross (TopCat.of E) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β)) ↔
      LivesOverFundamentalClass R p b α ∧ β ≠ 0 := by
  refine ⟨fun hαβ ↦ ⟨hαβ.of_singularHomologyCross R S h,
    hαβ.right_ne_zero_of_singularHomologyCross R S h⟩, fun ⟨hα, hβ⟩ ↦ ?_⟩
  have hinj := (ModuleCat.mono_iff_injective
    (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h)).1
      inferInstance
  exact fun h₀ ↦ (map_ne_zero_iff _ hinj).2 (tmul_ne_zero hα hβ)
    ((fiberLocalization_singularHomologyCross_tmul R S p b h α β).symm.trans h₀)

/-- Over a field, the cross product $`\alpha \times \beta \in H_n(E \times Y; R \otimes S)` lives
over the fundamental class at {lean}`b` for $`p \circ \operatorname{fst} : E \times Y \to M` if and
only if {lean}`α` lives over the fundamental class at {lean}`b` for {lean}`p` and $`\beta \ne 0`. -/
theorem livesOverFundamentalClass_singularHomologyCross_iff_of_field {K : Type w} [Field K]
    (R S : ModuleCat.{w} K) {p : E → M} {b : M} {i j n : ℕ} (h : i + j = n)
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R i : ModuleCat.{w} K)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} K)} :
    LivesOverFundamentalClass (R ⊗ S) (p ∘ Prod.fst) b
      ((TopCat.singularHomologyCross (TopCat.of E) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β)) ↔
      LivesOverFundamentalClass R p b α ∧ β ≠ 0 :=
  -- Over a field all chain modules are semisimple, so their cycles split off; the instance is
  -- passed explicitly since synthesizing it through the singular chain complexes times out.
  have := @TopCat.mono_singularHomologyCrossRel K _ (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S
    (fun _ ↦ HomologicalComplex.isSplitMono_iCycles_of_isSemisimpleModule _ _)
    (fun _ ↦ HomologicalComplex.isSplitMono_iCycles_of_isSemisimpleModule _ _) i j n h
  livesOverFundamentalClass_singularHomologyCross_iff R S h

end Cross

section ProdMap

/-! ### Products of two maps -/

variable {E Y M N : Type w} [TopologicalSpace E] [TopologicalSpace Y]
  {k : Type w} [CommRing k] (R S : ModuleCat.{w} k)

/-- If the cross product $`\alpha \times \beta \in H_n(E \times Y; R \otimes S)` lives over the
fundamental class at $`(b, c)` for $`p \times q : E \times Y \to M \times N`, then {lean}`α` lives
over the fundamental class at {lean}`b` for {lean}`p`. -/
theorem LivesOverFundamentalClass.left_of_singularHomologyCross_prodMap {p : E → M} {q : Y → N}
    {b : M} {c : N} {i j n : ℕ} (h : i + j = n)
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)}
    (hαβ : LivesOverFundamentalClass (R ⊗ S) (Prod.map p q) (b, c)
      ((TopCat.singularHomologyCross (TopCat.of E) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β))) :
    LivesOverFundamentalClass R p b α := by
  -- The fibre `p⁻¹(b) × q⁻¹(c)` lies in the fibre `p⁻¹(b) × Y` of `p ∘ fst`.
  have hsub : Prod.map p q ⁻¹' {(b, c)} ⊆ (p ∘ Prod.fst) ⁻¹' {b} := fun x hx ↦ by
    simp_all [Prod.ext_iff]
  refine LivesOverFundamentalClass.of_singularHomologyCross (p := p) (b := b) (β := β) R S h
    fun h₀ ↦ hαβ ?_
  -- `fiberLocalization` is an abbreviation for `singularHomologyπ`, so localizing at the smaller
  -- fibre is localizing at `p⁻¹(b) × Y` followed by the restriction of local homology.
  exact (singularHomologyπ_localHomologyRestriction_apply (R ⊗ S) hsub n _).symm.trans
    ((congrArg (localHomologyRestriction (R ⊗ S) hsub n).hom h₀).trans (map_zero _))

/-- If the cross product $`\alpha \times \beta \in H_n(E \times Y; R \otimes S)` lives over the
fundamental class at $`(b, c)` for $`p \times q : E \times Y \to M \times N`, then {lean}`β` lives
over the fundamental class at {lean}`c` for {lean}`q`. -/
theorem LivesOverFundamentalClass.right_of_singularHomologyCross_prodMap {p : E → M}
    {q : Y → N} {b : M} {c : N} {i j n : ℕ} (h : i + j = n)
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)}
    (hαβ : LivesOverFundamentalClass (R ⊗ S) (Prod.map p q) (b, c)
      ((TopCat.singularHomologyCross (TopCat.of E) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β))) :
    LivesOverFundamentalClass S q c β := by
  intro hβ
  -- By the exact sequence of the pair `(Y, Y ∖ q⁻¹(c))`, `β` comes from `Y ∖ q⁻¹(c)`, so `α × β`
  -- comes from `E × (Y ∖ q⁻¹(c))`, which misses the fibre over `(b, c)`.
  let P := TopPair.ofSubset ((q ⁻¹' {c})ᶜ : Set (TopCat.of Y))
  obtain ⟨β', rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (P.singularHomology_exact_space S j) β hβ
  apply hαβ
  have key : (𝟙 _ ⊗ₘ ((AlgebraicTopology.singularHomologyFunctor _ j).obj S).map P.map) ≫
      TopCat.singularHomologyCross (TopCat.of E) (TopCat.of Y) R S i j n h ≫
        fiberLocalization (R ⊗ S) (Prod.map p q) (b, c) n = 0 := by
    have hnat := TopCat.singularHomologyCross_naturality_assoc (𝟙 (TopCat.of E)) P.map R S i j n
      h (fiberLocalization (R ⊗ S) (Prod.map p q) (b, c) n)
    rw [CategoryTheory.Functor.map_id] at hnat
    refine hnat.trans ?_
    exact (_ ≫= homologyMap_comp_fiberLocalization_eq_zero (R ⊗ S)
      (ContinuousMap.prodMap (ContinuousMap.id E)
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(((q ⁻¹' {c})ᶜ : Set Y), Y)))
      (p := Prod.map p q) (b := (b, c)) (fun x hx ↦ x.2.property (congrArg Prod.snd hx :)) n).trans
      comp_zero
  have h₁ := congrArg (fun φ ↦ φ.hom (α ⊗ₜ β')) key
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at h₁
  exact h₁

end ProdMap

namespace HomologicalOrientation

open AlgebraicTopology

section LocalCross

variable {M V : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [ChartedSpace V M]
  {n : ℕ} (o : HomologicalOrientation M V n)

/-- *The relative cross product with a local orientation pulled back along an open embedding is
nonzero.* For an open embedding $`j : U \to M`, a point $`x \in U`, and a nonzero integral class
$`\beta \in H_k(Y; \mathbb{Z})`, the relative cross product of the local orientation
{lean}`o (j x)`, read in {lean}`U` via {name}`TauCeti.localHomologyIsoOfIsOpenEmbedding`, with
{lean}`β` is nonzero: its image in $`M \times Y` is the relative cross product of {lean}`o (j x)`, a
free generator, with {lean}`β`. -/
theorem singularHomologyCrossRel_localHomologyIsoOfIsOpenEmbedding_inv_ne_zero
    (hn : Module.finrank ℝ V = n) {U Y : Type} [TopologicalSpace U] [TopologicalSpace Y]
    {j : U → M} (hj : Topology.IsOpenEmbedding j) (x : U) {k m : ℕ} (h : n + k = m)
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) k :
      ModuleCat.{0} ℤ)} (hβ : β ≠ 0) :
    (TopCat.singularHomologyCrossRel (TopCat.of U) (TopCat.of Y) {x}ᶜ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) n k m h).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hj x n).inv.hom
          (o (j x)).val ⊗ₜ β) ≠ 0 := by
  intro hX0
  have h₁ : (⟨j, hj.continuous⟩ : C(U, M)) ⁻¹' {j x} ⊆ {x} := fun _ hz ↦ hj.injective hz
  have hincl := singularHomologyCrossRel_localHomologyMap_tmul _ _ ⟨j, hj.continuous⟩ h₁ h
    ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hj x n).inv.hom
      (o (j x)).val) β
  rw [localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap_apply _ hj x h₁ n] at hincl
  exact (map_ne_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)).2
    (o.apply_tmul_ne_zero hn (j x) hβ) (hincl.trans ((congrArg _ hX0).trans (map_zero _)))

/-- *The relative cross product with a local orientation pushed forward along an open embedding is
nonzero.* For an open embedding $`\iota : M \to X`, a point $`x \in M` and a nonzero integral class
$`\beta \in H_k(Y; \mathbb{Z})`, the relative cross product of the image of the local orientation
{lean}`o x` in $`H_n(X, X \setminus \{\iota(x)\}; \mathbb{Z})` with {lean}`β` is nonzero: it is the
image of the relative cross product of {lean}`o x`, a free generator, with {lean}`β` under
$`\iota \times id`, which is an isomorphism on local homology along $`\{x\} \times Y` by excision.
-/
theorem singularHomologyCrossRel_localHomologyIsoOfIsOpenEmbedding_hom_ne_zero
    (hn : Module.finrank ℝ V = n) {X Y : Type} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] {ι : M → X} (hι : Topology.IsOpenEmbedding ι) (x : M) {k m : ℕ}
    (h : n + k = m)
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) k :
      ModuleCat.{0} ℤ)} (hβ : β ≠ 0) :
    (TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) {ι x}ᶜ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) n k m h).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n).hom
          (o x).val ⊗ₜ β) ≠ 0 := by
  intro h₀
  let j : C(M, X) := ⟨ι, hι.continuous⟩
  have h₁ : j ⁻¹' {ι x} ⊆ {x} := fun _ hz ↦ hι.injective hz
  have hcross := singularHomologyCrossRel_localHomologyMap_tmul _ _ j h₁ h (o x).val β
  -- The map `ι × id` of local homology along `{x} × Y` is an isomorphism, by excision.
  have hpre : j.prodMap (ContinuousMap.id Y) ⁻¹' (Prod.fst ⁻¹' {ι x}) = Prod.fst ⁻¹' {x} := by
    ext z
    simp [j, hι.injective.eq_iff]
  have hrange : Prod.fst ⁻¹' {ι x} ⊆ range (j.prodMap (ContinuousMap.id Y)) := by
    rintro ⟨a, y⟩ (ha : a = ι x)
    exact ⟨(x, y), by simp [j, ha]⟩
  have := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ))
    (j.prodMap (ContinuousMap.id Y)) (hι.prodMap Topology.IsOpenEmbedding.id) hpre
    (isClosed_singleton.preimage continuous_fst) hrange m
  have hinj := (ConcreteCategory.bijective_of_isIso (localHomologyMap
    (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ))
    (j.prodMap (ContinuousMap.id Y)) hpre.subset m)).1
  let c := TopCat.singularHomologyCrossRel (TopCat.of M) (TopCat.of Y) {x}ᶜ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) n k m h
  refine (map_ne_zero_iff c.hom ((ModuleCat.mono_iff_injective c).1 inferInstance)).2
    (o.apply_tmul_ne_zero hn x hβ) ?_
  refine (map_eq_zero_iff _ hinj).1 (hcross.symm.trans ?_)
  rw [localHomologyIsoOfIsOpenEmbedding_hom] at h₀
  exact h₀

end LocalCross

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [ChartedSpace V M]
  [TopologicalSpace E] {n : ℕ} (o : HomologicalOrientation M V n) (hn : Module.finrank ℝ V = n)

/-- The localization of the fundamental class at a point {lean}`b`, for the identity of {lean}`M`,
is the local orientation {lean}`o b`. -/
theorem fiberLocalization_id_fundamentalClass (b : M) :
    (fiberLocalization (ModuleCat.of ℤ (ULift.{0} ℤ)) id b n).hom (o.fundamentalClass hn) =
      (o b).val := by
  rw [fiberLocalization_id_apply, singularHomologyToLocalHomology_fundamentalClass]

/-- *The localization of a class covering $`d \cdot [M]`.* If $`p_* \alpha = d \cdot [M]`, then
{lean}`p` sends the localization of {lean}`α` at the fibre over {lean}`b` to {lean}`d` times the
local orientation {lean}`o b`. -/
theorem localHomologyMap_fiberLocalization_of_homologyMap_eq_zsmul (p : C(E, M))
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ)} {d : ℤ}
    (hα : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom p))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom α = d • o.fundamentalClass hn) (b : M) :
    (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) p subset_rfl n).hom
      ((fiberLocalization (ModuleCat.of ℤ (ULift.{0} ℤ)) p b n).hom α) = d • (o b).val := by
  have h := ConcreteCategory.congr_hom (homologyMap_comp_fiberLocalization
    (ModuleCat.of ℤ (ULift.{0} ℤ)) p (p := p) (p' := id) rfl b n) α
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hα, map_zsmul,
    o.fiberLocalization_id_fundamentalClass hn] at h
  exact h.symm

include hn in
/-- *Multiples of the fundamental class.* For the identity of a compact oriented manifold, the
multiple $`d \cdot [M]` of the fundamental class lives over the fundamental class at any point
exactly when $`d \ne 0`: its localization at {lean}`b` is {lean}`d` times the local orientation at
{lean}`b`, which has infinite order. -/
@[simp]
theorem livesOverFundamentalClass_id_zsmul_fundamentalClass_iff (b : M) (d : ℤ) :
    LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ)) id b (d • o.fundamentalClass hn) ↔
      d ≠ 0 := by
  rw [livesOverFundamentalClass_iff, map_zsmul, o.fiberLocalization_id_fundamentalClass hn,
    not_iff_not]
  exact ⟨fun h ↦ o.zsmul_left_injective hn b (h.trans (zero_smul ℤ _).symm),
    fun h ↦ h ▸ zero_smul ℤ _⟩

include hn in
/-- The fundamental class of a compact oriented manifold lives over itself at every point. -/
@[simp]
theorem livesOverFundamentalClass_id_fundamentalClass (b : M) :
    LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ)) id b (o.fundamentalClass hn) :=
  (o.isFundamentalClass_fundamentalClass hn).livesOverFundamentalClass_id hn b

include o hn in
/-- *The trivial fibration* (the remark after Barraud–Damian–Humilière–Oancea, Definition 2.3). On a
compact connected oriented manifold, a class of $`H_n(M; \mathbb{Z})` lives over the fundamental
class at a point exactly when it is nonzero, that is, when it is a nonzero multiple of the
fundamental class. -/
theorem livesOverFundamentalClass_id_iff [ConnectedSpace M] (b : M)
    (γ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ)) :
    LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ)) id b γ ↔ γ ≠ 0 := by
  obtain ⟨d, rfl⟩ := o.exists_eq_zsmul_fundamentalClass hn γ
  rw [o.livesOverFundamentalClass_id_zsmul_fundamentalClass_iff hn b d, not_iff_not]
  constructor
  · rintro rfl
    exact zero_smul ℤ _
  · intro h
    exact (o.fundamentalClassEquiv hn).injective ((o.fundamentalClassEquiv_apply hn d).trans
      (h.trans (by rw [fundamentalClassEquiv_apply, zero_smul])))

include hn in
/-- *Classes of nonzero degree live over the fundamental class.* Let $`p : E \to M` be a map to a
compact oriented {lean}`n`-manifold and let $`\alpha \in H_n(E; \mathbb{Z})` satisfy
$`p_* \alpha = d \cdot [M]` with $`d \ne 0`. Then {lean}`α` lives over the fundamental class of
{lean}`M` at every point. -/
theorem livesOverFundamentalClass_of_homologyMap_eq_zsmul (p : C(E, M))
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ)} {d : ℤ}
    (hα : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom p))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom α = d • o.fundamentalClass hn) (hd : d ≠ 0)
    (b : M) : LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ)) p b α :=
  LivesOverFundamentalClass.of_homologyMap_proj _ p <| by
    rw [hα]
    exact (o.livesOverFundamentalClass_id_zsmul_fundamentalClass_iff hn b d).2 hd

variable {Y : Type} [TopologicalSpace Y]

include hn in
/-- *Cross products with the fundamental class.* For a compact oriented {lean}`n`-manifold
{lean}`M`, a space {lean}`Y` and an integral class $`\alpha \in H_k(Y; \mathbb{Z})`, the cross
product $`[M] \times \alpha` lives over the fundamental class of {lean}`M`, at any point, for the
projection $`M \times Y \to M`, exactly when $`\alpha \ne 0`. -/
theorem livesOverFundamentalClass_singularHomologyCross_fundamentalClass_iff (b : M) {k m : ℕ}
    (h : n + k = m)
    {α : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) k :
      ModuleCat.{0} ℤ)} :
    LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ))
        (id ∘ Prod.fst) b ((TopCat.singularHomologyCross (TopCat.of M) (TopCat.of Y)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) n k m h).hom
            (o.fundamentalClass hn ⊗ₜ α)) ↔
      α ≠ 0 := by
  refine ⟨fun hα ↦ hα.right_ne_zero_of_singularHomologyCross _ _ h, fun hα ↦ ?_⟩
  -- Over the integers the relative cross product is injective, and tensoring with the local
  -- orientation `o b` is injective.
  have hx := fiberLocalization_singularHomologyCross_tmul (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (id : M → M) b h (o.fundamentalClass hn) α
  rw [o.fiberLocalization_id_fundamentalClass hn] at hx
  exact fun h₀ ↦ (map_ne_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)).2
    (o.apply_tmul_ne_zero hn b hα) (hx.symm.trans h₀)

variable {S W : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [ChartedSpace W S]
  (o' : HomologicalOrientation S W n) (hn' : Module.finrank ℝ W = n)

include hn hn' in
/-- *The image of a manifold of nonzero degree over the base.* Let $`p : E \to M` be a map to a
compact oriented {lean}`n`-manifold and $`\varphi : S \to E` a map from a compact oriented
{lean}`n`-manifold with $`(p \circ \varphi)_*[S] = d \cdot [M]` and $`d \ne 0`. Then $`\varphi_*[S]`
lives over the fundamental class of {lean}`M` at every point. This is the degree hypothesis of
Barraud–Damian–Humilière–Oancea, Theorems 5.10 and 5.14, stated homologically. -/
theorem livesOverFundamentalClass_mapFundamentalClass (p : C(E, M)) (φ : C(S, E)) {d : ℤ}
    (hφ : o'.mapFundamentalClass hn' (p.comp φ) = d • o.fundamentalClass hn) (hd : d ≠ 0)
    (b : M) :
    LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ)) p b
      (o'.mapFundamentalClass hn' φ) := by
  refine o.livesOverFundamentalClass_of_homologyMap_eq_zsmul hn p ?_ hd b
  rw [← hφ, mapFundamentalClass_comp]
  -- Both sides are the image of `φ_*[S]` under `p`; the source is read as `SSet.homology`.
  rfl

include hn in
/-- *Sections live over the fundamental class.* If $`s : M \to E` is a section of $`p : E \to M`
over a compact oriented manifold {lean}`M`, then the class $`s_*[M]` lives over the
fundamental class of {lean}`M` at every point. -/
theorem livesOverFundamentalClass_mapFundamentalClass_of_section (p : C(E, M)) (s : C(M, E))
    (hs : p.comp s = ContinuousMap.id M) (b : M) :
    LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ)) p b
      (o.mapFundamentalClass hn s) :=
  o.livesOverFundamentalClass_mapFundamentalClass hn o hn p s
    (by rw [hs, mapFundamentalClass_id, one_smul]) one_ne_zero b

end HomologicalOrientation

end TauCeti
