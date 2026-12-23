/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.HasGroupoid
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import TauCeti.Topology.Compactness.Compact
public import TauCeti.Topology.Sets.Opens
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral and rational fundamental classes of an oriented manifold

Let $`M` be a Hausdorff space modelled on a real normed space $`E` of finite dimension $`n`, that
is, a topological $`n`-manifold without boundary, and let $`o` be an orientation of $`M`
({name}`TauCeti.HomologicalOrientation` for $`M`, $`E` and $`n`).

For a compact subset $`A \subseteq M`, the local orientations of $`o` glue to a unique class
$`\mu_A` of $`H_n(M, M \setminus A; \mathbb{Z})` restricting to the local orientation $`o(x)` at
each point $`x \in A`. These classes are compatible with restriction to smaller compact subsets.
Along a finite set $`Z`, the fundamental class is the sum over $`z \in Z` of the local orientations
$`o(z)`, each read through excision in an open neighbourhood of $`z` containing no other point of
$`Z` and pushed into $`H_n(M, M \setminus Z; \mathbb{Z})`. An open embedding $`j : U \to M` carries
the fundamental class along a compact $`K \subseteq U` of the pulled-back orientation to the
fundamental class along $`j(K)`.

For $`M` compact, there is a unique class $`[M]` of $`H_n(M; \mathbb{Z})`, the *fundamental class*
of $`M` for the orientation $`o`, whose image in $`H_n(M, M \setminus \{x\}; \mathbb{Z})` is $`o(x)`
for every $`x`. Reversing the orientation negates it. Its image under the change of coefficients
$`\mathbb{Z} \to \mathbb{R}` is the real fundamental class
$`[M]_{\mathbb{R}} \in H_n(M; \mathbb{R})`. For a commutative ring $`k`, its image
$`[M]_k \in H_n(M; k)` in the homology of singular chains over $`k` is the fundamental class over
$`k`. If $`M` is moreover connected, the fundamental class generates $`H_n(M; \mathbb{Z})` freely:
sending $`c` to $`c` times the class {forward}`TauCeti.HomologicalOrientation.fundamentalClass` of
$`o` (from hn) is an isomorphism from $`\mathbb{Z}`, so every class of $`H_n(M; \mathbb{Z})` is an
integer multiple of it.

A continuous map $`f : M \to X` carries the fundamental class to a class
$`f_*[M] \in H_n(X; \mathbb{Z})`, which is functorial in $`f` and depends only on the homotopy class
of $`f`. A homeomorphism $`e : N \simeq_{t} M` carries the fundamental class of the pulled-back
orientation {name}`TauCeti.HomologicalOrientation.comap` of $`o` to that of $`o`.

The fundamental class is what cohomology classes are evaluated on, through the Kronecker map
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Kronecker")}`TopCat.singularKronecker`, and
what Poincaré duality caps with.

## Main definitions

* {forward}`TauCeti.HomologicalOrientation.fundamentalClassOn`: the fundamental class $`\mu_A` of
  $`M` along a compact subset $`A`.
* {forward}`TauCeti.HomologicalOrientation.localOrientationAlong`: the local orientation at $`z`,
  read through excision in an open neighbourhood $`U` of $`z` and pushed into
  $`H_n(M, M \setminus Z; \mathbb{Z})` for a set $`Z` meeting $`U` at most in $`z`.
* {forward}`TauCeti.HomologicalOrientation.fundamentalClass`: the fundamental class of a compact
  oriented manifold.
* {forward}`TauCeti.HomologicalOrientation.realFundamentalClass`: the image of the fundamental class
  in $`H_n(M; \mathbb{R})`.
* {forward}`TauCeti.HomologicalOrientation.fundamentalClassOver`: the image $`[M]_k` of the
  fundamental class in $`H_n(M; k)`, formed from singular chains over a commutative ring $`k`.
* {forward}`TauCeti.HomologicalOrientation.fundamentalClassEquiv`: for a compact connected oriented
  manifold, the isomorphism of $`\mathbb{Z}`-modules from $`\mathbb{Z}` onto $`H_n(M; \mathbb{Z})`
  sending $`1` to the fundamental class.
* {forward}`TauCeti.HomologicalOrientation.mapFundamentalClass`: the image
  $`f_*[M] \in H_n(X; \mathbb{Z})` of the fundamental class under a continuous map $`f : M \to X`.
* {forward}`TauCeti.HomologicalOrientation.intFundamentalClass`: the integral fundamental class
  $`[M]_{\mathbb{Z}} \in H_n(M; \mathbb{Z})`, the fundamental class read with chain coefficients
  $`\mathbb{Z}` through {name}`TauCeti.uliftIntIso`.
* {forward}`TauCeti.HomologicalOrientation.intFundamentalClassEquiv`: for a compact connected
  oriented manifold, the isomorphism of $`\mathbb{Z}`-modules from $`\mathbb{Z}` onto
  $`H_n(M; \mathbb{Z})` sending $`1` to the integral fundamental class.

For a compact connected oriented manifold, the integral top homology is freely generated by its
fundamental class. Extending scalars along the flat map $`\mathbb{Z} \to \mathbb{Q}` gives the
normalized rational fundamental-class equivalence
{forward (full := TauCeti.HomologicalOrientation.rationalFundamentalClassEquiv)}`HomologicalOrientation.rationalFundamentalClassEquiv`.
Its value at $`1` is the rational fundamental class; a rational coefficient $`c` maps to $`c` times
this class. The coefficient change uses Mathlib's native simplicial-chain comparison and
exact-functor homology isomorphism directly, without requiring Poincaré duality.

## Main results

* {forward}`TauCeti.HomologicalOrientation.rationalFundamentalClassEquiv`: the normalized
  equivalence of $`\mathbb{Q}`-modules from $`\mathbb{Q}` onto $`H_n(M; \mathbb{Q})` on a compact
  connected oriented manifold.
* {forward}`TauCeti.HomologicalOrientation.fundamentalClassOn_eq_sum_localOrientationAlong`: the
  fundamental class along a finite set is the sum of the local orientations at its points.
* {forward}`TauCeti.HomologicalOrientation.eq_localHomologyMap_fundamentalClassOn`: along an open
  embedding $`\iota : M \to X`, a class restricting to the local orientations is the image of the
  fundamental class.

* {forward}`TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_comap`: open
  embeddings carry fundamental classes along compact sets to fundamental classes.
* {forward}`TauCeti.HomologicalOrientation.fundamentalClassOn_eq_sum_localHomologyMap`: the
  fundamental class along a compact set covered by finitely many open sets meeting it in pairwise
  disjoint sets is the sum of the fundamental classes of those open sets along the parts of the set
  they contain.
* {forward}`TauCeti.HomologicalOrientation.fundamentalClassOn_eq_sum_localHomologyMap_of_isOpenEmbedding`:
  the same for finitely many open embeddings $`e i : N i \to M` whose images meet the set in
  pairwise disjoint sets, as the sum of the images of the fundamental classes of the $`N(i)` along
  the preimages.
* {forward}`TauCeti.HomologicalOrientation.eq_fundamentalClass`: the fundamental class is the only
  class restricting to the orientation at every point.
* {forward}`TauCeti.HomologicalOrientation.fundamentalClass_neg`: the fundamental class of the
  reversed orientation is the negated fundamental class.
* {forward}`TauCeti.HomologicalOrientation.mapFundamentalClass_eq_of_homotopic`: homotopic maps
  carry the fundamental class to the same class.
* {forward}`TauCeti.HomologicalOrientation.mapFundamentalClass_const`: in positive dimension,
  constant maps carry the fundamental class to zero.
* {forward}`TauCeti.HomologicalOrientation.singularHomologyπ_mapFundamentalClass`: the image of
  $`f_*[M]` in $`H_n(X, X \setminus X; \mathbb{Z})` is the image of the fundamental class along $`M`
  under the map of pairs $`f`.
* {forward}`TauCeti.HomologicalOrientation.mapFundamentalClass_comap`: a homeomorphism carries the
  fundamental class of the pulled-back orientation to the fundamental class.
* {forward}`TauCeti.HomologicalOrientation.mapFundamentalClass_comap_comp`: pushing the fundamental
  class of the pulled-back orientation forward along $`f \circ e` is pushing that of $`o` forward
  along $`f`.
* {forward}`TauCeti.HomologicalOrientation.exists_eq_zsmul_fundamentalClass`: on a compact connected
  oriented manifold, every top-dimensional class is a multiple of the fundamental class.
* {forward}`TauCeti.HomologicalOrientation.singularHomologyMap_eq_of_mapFundamentalClass_eq`: maps
  of a compact connected oriented manifold with the same image of the fundamental class induce the
  same map on top-dimensional homology.
* {forward}`TopPair.uliftIntSingularHomologyIso`: the coefficients {lean}`ULift ℤ` of fundamental
  classes and the coefficient ring $`\mathbb{Z}` give naturally isomorphic relative singular
  homology, as {name}`TauCeti.uliftIntHomologyIso` does for absolute singular homology.
* {forward}`TauCeti.tensorHom_uliftIntIso_hom_comp_leftUnitor_hom`: the isomorphism
  {lean}`ULift ℤ ≅ ℤ` carries the multiplication
  $`\operatorname{ULift}\mathbb{Z} \otimes \operatorname{ULift}\mathbb{Z} \cong \operatorname{ULift}\mathbb{Z}`
  ({name}`ModuleCat.uliftTensorSelfIso`) to the multiplication of $`\mathbb{Z}`.
* {forward}`TauCeti.HomologicalOrientation.map_uliftIntIso_mapFundamentalClass`: read with integer
  coefficients, $`f_*[M]` is the image of the integral fundamental class under $`f`.
* {forward}`TauCeti.localHomologyMap_uliftInt_eq_smul_iff`: a self-map acts on integral local
  homology by an integer scalar exactly when it does so with coefficients {lean}`ULift ℤ`.
* {forward}`TauCeti.isLocalOrientation_iff_span_uliftIntSingularHomologyIso_hom_eq_top`: read with
  coefficients $`\mathbb{Z}`, the local orientations are the generators of the local homology.
* {forward}`TauCeti.IsLocalOrientation.span_localHomologyRestriction_uliftIntSingularHomologyIso_hom_eq_top`:
  a class restricting to a local orientation restricts, read with coefficients $`\mathbb{Z}`, to a
  generator of the local homology.

## Implementation notes

The manifold lives in {lean}`Type`. The gluing results this file rests on
({name}`TauCeti.existsUnique_localHomologyRestriction_eq_of_invariant` and the top homology of a
compact manifold) take coefficients in $`\operatorname{ModuleCat}_w(\Lambda)` for a ring
$`\Lambda : \operatorname{Type}_w` in the universe of $`M`, as Mathlib's exactness of filtered
colimits of modules is stated in that generality; the integral coefficients
{lean}`ModuleCat.of ℤ (ULift ℤ)` of local orientations meet this condition in {lean}`Type`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Lemma 3.27 and Theorem 3.26.
-/

public section

noncomputable section

open CategoryTheory Module Set

namespace TauCeti

/-- The coefficient map $`\mathbb{Z} \to \mathbb{R}`, from the integral coefficients {lean}`ULift ℤ`
of the fundamental class to real coefficients, as a morphism of abelian groups. -/
def intToRealCoeff : ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ ModuleCat.of ℤ ℝ :=
  ModuleCat.ofHom ((Int.castAddHom ℝ).toIntLinearMap ∘ₗ ULift.moduleEquiv.toLinearMap)

/-- The coefficient map $`\mathbb{Z} \to \mathbb{R}` is the cast of integers to reals. -/
@[simp]
theorem intToRealCoeff_apply (m : ULift.{0} ℤ) : intToRealCoeff m = (m.down : ℝ) :=
  (rfl)

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

/-- The local orientations of {lean}`o`, as a family of local homology classes, are invariant under
transport. -/
private theorem localHomologyTransport_coe_apply {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E n f
      (o x.as).val = (o y.as).val := by
  rw [← coe_localOrientationTransport, localOrientationTransport_apply]

section Compact

variable {A : Set M} (hA : IsCompact A)

include hn hA in
private theorem existsUnique_fundamentalClassOn :
    ∃! γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) A n,
      ∀ x (hx : x ∈ A), localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 hx) n γ = (o x).val :=
  existsUnique_localHomologyRestriction_eq_of_invariant (ModuleCat.of ℤ (ULift.{0} ℤ)) hn hA
    (fun x ↦ (o x).val) o.localHomologyTransport_coe_apply

/-- *The fundamental class of {lean}`M` along a compact subset* {lean}`A`: the unique class of
$`H_n(M, M \setminus A; \mathbb{Z})` whose restriction to $`H_n(M, M \setminus \{x\}; \mathbb{Z})`
is the local orientation $`o(x)` at every point $`x \in A`. -/
def fundamentalClassOn : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) A n :=
  (o.existsUnique_fundamentalClassOn hn hA).exists.choose

/-- The fundamental class along {lean}`A` restricts to the local orientation at every point of
{lean}`A`. -/
theorem localHomologyRestriction_fundamentalClassOn {x : M} (hx : x ∈ A) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hx) n
      (o.fundamentalClassOn hn hA) = (o x).val :=
  (o.existsUnique_fundamentalClassOn hn hA).exists.choose_spec x hx

/-- *Uniqueness of the fundamental class along {lean}`A`*: a class of
$`H_n(M, M \setminus A; \mathbb{Z})` restricting to the local orientation at every point of
{lean}`A` is the fundamental class along {lean}`A`. -/
theorem eq_fundamentalClassOn
    {γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) A n}
    (hγ : ∀ x (hx : x ∈ A), localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (singleton_subset_iff.2 hx) n γ = (o x).val) :
    γ = o.fundamentalClassOn hn hA :=
  (o.existsUnique_fundamentalClassOn hn hA).unique hγ fun _ hx ↦
    o.localHomologyRestriction_fundamentalClassOn hn hA hx

/-- The fundamental classes along compact subsets are compatible with restriction: for compact
$`B \subseteq A`, the fundamental class along {lean}`A` restricts to the fundamental class along
{lean}`B`. -/
@[simp]
theorem localHomologyRestriction_fundamentalClassOn_of_subset {B : Set M} (hB : IsCompact B)
    (hBA : B ⊆ A) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hBA n (o.fundamentalClassOn hn hA) =
      o.fundamentalClassOn hn hB := by
  refine o.eq_fundamentalClassOn hn hB fun x hx ↦ ?_
  rw [localHomologyRestriction_comp_apply]
  exact o.localHomologyRestriction_fundamentalClassOn hn hA (hBA hx)

/-- The fundamental class along a point is the local orientation there. -/
@[simp]
theorem fundamentalClassOn_singleton (x : M) (hx : IsCompact ({x} : Set M)) :
    o.fundamentalClassOn hn hx = (o x).val := by
  rw [← o.localHomologyRestriction_fundamentalClassOn hn hx (mem_singleton x),
    localHomologyRestriction_refl, ModuleCat.id_apply]

/-- Reversing the orientation negates the fundamental class along {lean}`A`. -/
@[simp]
theorem fundamentalClassOn_neg :
    (-o).fundamentalClassOn hn hA = -o.fundamentalClassOn hn hA := by
  refine ((-o).eq_fundamentalClassOn hn hA fun x hx ↦ ?_).symm
  rw [map_neg, o.localHomologyRestriction_fundamentalClassOn hn hA hx, neg_apply,
    LocalOrientation.coe_neg]

end Compact

section OpenEmbedding

variable {X : Type} [TopologicalSpace X] [T1Space X] {ι : M → X} (hι : Topology.IsOpenEmbedding ι)

/-- *Fundamental classes along an open embedding.* Let $`\iota : M \to X` be an open embedding into
a $`T_1` space and let $`T \subseteq \iota(M)` be closed, with compact preimage {lean}`S = ι ⁻¹' T`.
A class of $`H_n(X, X \setminus T; \mathbb{Z})` whose restriction to every point $`\iota x` of
{lean}`T` is the image of the local orientation $`o(x)` is the image under {lean}`ι` of the
fundamental class of {lean}`M` along {lean}`S`. -/
theorem eq_localHomologyMap_fundamentalClassOn {S : Set M} (hS : IsCompact S) {T : Set X}
    (h : ι ⁻¹' T = S) (hT : IsClosed T) (hTι : T ⊆ range ι)
    {γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) T n}
    (hγ : ∀ x (hx : ι x ∈ T),
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hx) n γ =
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n).hom (o x).val) :
    γ = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩ h.subset n
      (o.fundamentalClassOn hn hS) := by
  subst h
  refine localHomology_ext_of_isOpenEmbedding _ hn hι hT hTι hS fun x hx ↦ ?_
  rw [hγ x hx, localHomologyMap_comp_localHomologyRestriction_singleton_apply _ hι _ hx,
    o.localHomologyRestriction_fundamentalClassOn hn hS hx]

open Topology

variable {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]

/-- *Open embeddings carry fundamental classes to fundamental classes*: for an open embedding
$`j : U \to M` and compact $`K \subseteq U`, the map
$`H_n(U, U \setminus K; \mathbb{Z}) \to H_n(M, M \setminus j(K); \mathbb{Z})` induced by {lean}`j`
carries the fundamental class along {lean}`K` of the pulled-back orientation {lean}`o.comap hj` to
the fundamental class of {lean}`o` along $`j(K)`. -/
theorem localHomologyMap_fundamentalClassOn_comap {j : C(U, M)} (hj : IsOpenEmbedding j)
    {K : Set U} (hK : IsCompact K) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j (hj.injective.preimage_image K).subset n
        ((o.comap hj).fundamentalClassOn hn hK) =
      o.fundamentalClassOn hn (hK.image j.continuous) := by
  refine o.eq_fundamentalClassOn hn _ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hjx : j ⁻¹' {j x} ⊆ {x} := by
    rw [← image_singleton, hj.injective.preimage_image]
  -- The map induced by `j` carries the local orientation of `o.comap hj` at `x` to that of `o`
  -- at `j x`.
  have hox : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hjx n (o.comap hj x).val =
      (o (j x)).val := by
    rw [← localOrientationEquiv_comap_apply o hj x, IsOpenEmbedding.coe_localOrientationEquiv,
      localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl : ⟨j, hj.continuous⟩ = j)]
  -- Restricting to `j x` after the map induced by `j` is restricting to `x` before it.
  rw [← hox, ← (o.comap hj).localHomologyRestriction_fundamentalClassOn hn hK hx,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    localHomologyMap_comp_localHomologyRestriction, localHomologyRestriction_comp_localHomologyMap]

/-- Let $`j : U \to M` be an open embedding and $`K \subseteq U` compact, and push the fundamental
class of {lean}`U` along {lean}`K` into $`H_n(M, M \setminus T; \mathbb{Z})` for a set {lean}`T`
with $`j^{-1}(T) \subseteq K`. At a point {lean}`j x` of {lean}`T` this class restricts to the local
orientation {lean}`o (j x)`. -/
theorem localHomologyRestriction_localHomologyMap_fundamentalClassOn_comap {j : C(U, M)}
    (hj : IsOpenEmbedding j) {K : Set U} (hK : IsCompact K) {T : Set M} (hT : j ⁻¹' T ⊆ K)
    {x : U} (hx : j x ∈ T) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hx) n
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hT n
          ((o.comap hj).fundamentalClassOn hn hK)) =
      (o (j x)).val := by
  have hxK : j x ∈ j '' K := mem_image_of_mem j (hT hx)
  -- Both classes restrict at `j x` to the image of the fundamental class of `U` along `K`.
  have h₁ := localHomologyMap_comp_localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) j
    (singleton_subset_iff.2 hx) hT n
  have h₂ := localHomologyMap_comp_localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) j
    (singleton_subset_iff.2 hxK) (hj.injective.preimage_image K).subset n
  rw [← ConcreteCategory.comp_apply, h₁, ← h₂, ConcreteCategory.comp_apply,
    o.localHomologyMap_fundamentalClassOn_comap hn hj hK,
    o.localHomologyRestriction_fundamentalClassOn hn _ hxK]

end OpenEmbedding

section DisjointOpens

variable {ι : Type*} {U : ι → TopologicalSpace.Opens M}

/-- *The fundamental class along a compact set split by open embeddings.* Let $`e i : N i \to M` be
finitely many open embeddings whose images cover the compact set {lean}`A` and meet it in pairwise
disjoint sets, so that each preimage $`e(i)^{-1}(A)` is compact
({name}`IsCompact.preimage_of_subset_iUnion_range`). Then the fundamental class along {lean}`A` is
the sum over $`i` of the images under $`e(i)` of the fundamental classes of $`N(i)`, oriented by
pulling back {lean}`o`, along $`e(i)^{-1}(A)`. -/
theorem fundamentalClassOn_eq_sum_localHomologyMap_of_isOpenEmbedding [Fintype ι] {A : Set M}
    (hA : IsCompact A) {N : ι → Type} [∀ i, TopologicalSpace (N i)] [∀ i, T2Space (N i)]
    [∀ i, ChartedSpace E (N i)] {e : ∀ i, C(N i, M)} (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hdisj : Pairwise fun i k ↦ Disjoint (A ∩ range (e i)) (A ∩ range (e k)))
    (hcov : A ⊆ ⋃ i, range (e i)) :
    o.fundamentalClassOn hn hA = ∑ i, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (e i)
      (subset_refl _) n ((o.comap (he i)).fundamentalClassOn hn
        (hA.preimage_of_subset_iUnion_range (fun i ↦ (he i)) hdisj hcov i)) := by
  refine (o.eq_fundamentalClassOn hn hA fun x hx ↦ ?_).symm
  obtain ⟨k, hxk⟩ := mem_iUnion.1 (hcov hx)
  obtain ⟨y, rfl⟩ := hxk
  rw [map_sum, Finset.sum_eq_single k]
  · exact o.localHomologyRestriction_localHomologyMap_fundamentalClassOn_comap hn (he k)
      (hA.preimage_of_subset_iUnion_range (fun i ↦ (he i)) hdisj hcov k) (subset_refl _) hx
  · refine fun i _ hik ↦ ?_
    rw [← ConcreteCategory.comp_apply,
      localHomologyMap_comp_localHomologyRestriction_eq_zero_of_notMem_range _ _ _ hx ?_]
    · simp
    rintro hxi
    exact disjoint_left.1 (hdisj hik) ⟨hx, hxi⟩ ⟨hx, y, rfl⟩
  · simp

/-- *The fundamental class along a compact set split by open sets.* Let the compact set {lean}`A` be
covered by finitely many open sets $`U(i)` meeting {lean}`A` in pairwise disjoint sets. Then the
fundamental class along {lean}`A` is the sum over $`i` of the fundamental classes of $`U(i)`,
oriented by restricting {lean}`o`, along the parts of {lean}`A` in $`U(i)`, pushed into
$`H_n(M, M \setminus A; \mathbb{Z})` by the inclusions. -/
theorem fundamentalClassOn_eq_sum_localHomologyMap [Fintype ι] {A : Set M} (hA : IsCompact A)
    (hU : Pairwise fun i k ↦ Disjoint (A ∩ U i) (A ∩ U k)) (hAU : A ⊆ ⋃ i, (U i : Set M)) :
    o.fundamentalClassOn hn hA = ∑ i, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      ⟨Subtype.val, continuous_subtypeVal⟩ (subset_refl _) n
      ((o.comap (U i).isOpenEmbedding').fundamentalClassOn hn
        (hA.preimage_val_of_pairwise_disjoint hU hAU i)) :=
  o.fundamentalClassOn_eq_sum_localHomologyMap_of_isOpenEmbedding hn hA
    (e := fun i ↦ ⟨Subtype.val, continuous_subtypeVal⟩) (fun i ↦ (U i).isOpenEmbedding')
    (by simpa only [ContinuousMap.coe_mk, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq]
      using hU)
    (by simpa only [ContinuousMap.coe_mk, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq]
      using hAU)

end DisjointOpens

section Finite

variable {Z : Set M}

/-- The local orientation $`o(z) \in H_n(M, M \setminus \{z\}; \mathbb{Z})`, read in
$`H_n(U, U \setminus \{z\}; \mathbb{Z})` through excision for an open neighbourhood {lean}`U` of
{lean}`z`, and pushed into $`H_n(M, M \setminus Z; \mathbb{Z})` along the inclusion of {lean}`U`,
for a set {lean}`Z` meeting {lean}`U` at most in {lean}`z` ({name}`TauCeti.localHomologyAlong`). -/
def localOrientationAlong {z : M} {U : Set M} (hU : IsOpen U) (hz : z ∈ U)
    (hUZ : ∀ x ∈ U, x ∈ Z → x = z) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) Z n :=
  localHomologyAlong (ModuleCat.of ℤ (ULift.{0} ℤ)) hU hz hUZ n (o z).val

/-- The class {lean}`o.localOrientationAlong` is the image of the local orientation {lean}`o z`
under the inverse of the excision isomorphism of {lean}`U`, followed by the map induced by the
inclusion of {lean}`U`. -/
theorem localOrientationAlong_def {z : M} {U : Set M} (hU : IsOpen U) (hz : z ∈ U)
    (hUZ : ∀ x ∈ U, x ∈ Z → x = z) :
    o.localOrientationAlong hU hz hUZ =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨Subtype.val, continuous_subtypeVal⟩
        (S := {(⟨z, hz⟩ : U)}) (fun x hx ↦ Subtype.ext (hUZ x.val x.property hx)) n
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ n).inv (o z).val) := by
  rw [localOrientationAlong,
    localHomologyAlong_def _ _ _ _ fun x hx ↦ Subtype.ext (hUZ x.val x.property hx),
    ConcreteCategory.comp_apply]

/-- The class {lean}`o.localOrientationAlong` at $`z \in Z` restricts to the local orientation at
{lean}`z`. -/
@[simp]
theorem localHomologyRestriction_localOrientationAlong_self {z : M} {U : Set M} (hU : IsOpen U)
    (hz : z ∈ U) (hUZ : ∀ x ∈ U, x ∈ Z → x = z) (hzZ : z ∈ Z) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hzZ) n
      (o.localOrientationAlong hU hz hUZ) = (o z).val :=
  localHomologyAlong_comp_localHomologyRestriction_self_apply _ hU hz hUZ hzZ n (o z).val

/-- The class {lean}`o.localOrientationAlong` at {lean}`z` restricts to $`0` at every point of
{lean}`Z` other than {lean}`z`. -/
theorem localHomologyRestriction_localOrientationAlong_of_ne {z : M} {U : Set M} (hU : IsOpen U)
    (hz : z ∈ U) (hUZ : ∀ x ∈ U, x ∈ Z → x = z) {x : M} (hx : x ∈ Z) (hxz : x ≠ z) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hx) n
      (o.localOrientationAlong hU hz hUZ) = 0 := by
  rw [localOrientationAlong,
    localHomologyAlong_comp_localHomologyRestriction_of_ne_apply _ hU hz hUZ hx hxz]
  simp

/-- *The fundamental class along a finite set is a sum of local orientations.* For a finite set
{lean}`Z` and open neighbourhoods $`U z \ni z` with {lean}`∀ z, U z ∩ Z ⊆ {z}`, the fundamental
class along {lean}`Z` is the sum over $`z \in Z` of the local orientations $`o(z)`, read through
excision in $`U(z)` and pushed into $`H_n(M, M \setminus Z; \mathbb{Z})`. -/
theorem fundamentalClassOn_eq_sum_localOrientationAlong (hZ : Z.Finite) {U : M → Set M}
    (hU : ∀ z, IsOpen (U z)) (hzU : ∀ z, z ∈ U z) (hUZ : ∀ z, ∀ x ∈ U z, x ∈ Z → x = z) :
    o.fundamentalClassOn hn hZ.isCompact =
      ∑ z ∈ hZ.toFinset, o.localOrientationAlong (hU z) (hzU z) (hUZ z) := by
  refine (o.eq_fundamentalClassOn hn hZ.isCompact fun x hx ↦ ?_).symm
  rw [map_sum, Finset.sum_eq_single_of_mem x (hZ.mem_toFinset.2 hx)]
  · exact o.localHomologyRestriction_localOrientationAlong_self _ _ _ hx
  · exact fun z _ hzx ↦ o.localHomologyRestriction_localOrientationAlong_of_ne _ _ _ hx hzx.symm

end Finite

section CompactSpace

variable [CompactSpace M]

include hn in
private theorem existsUnique_fundamentalClass :
    ∃! γ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
        ModuleCat.{0} ℤ),
      ∀ x : M, singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x n γ = (o x).val :=
  existsUnique_singularHomology_localHomologyRestriction_eq_of_invariant
    (ModuleCat.of ℤ (ULift.{0} ℤ)) hn (fun x ↦ (o x).val) o.localHomologyTransport_coe_apply

/-- *The fundamental class of a compact oriented manifold*: the unique class of
$`H_n(M; \mathbb{Z})` whose image in the local homology $`H_n(M, M \setminus \{x\}; \mathbb{Z})` is
the local orientation $`o(x)` at every point $`x`. The image in local homology is the quotient map
to $`H_n(M, M \setminus M; \mathbb{Z})` followed by restriction. -/
def fundamentalClass :
    ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ) :=
  (o.existsUnique_fundamentalClass hn).exists.choose

/-- The image of the fundamental class in the local homology at {lean}`x` is the local orientation
{lean}`o x`. -/
@[simp]
theorem singularHomologyToLocalHomology_fundamentalClass (x : M) :
    singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x n (o.fundamentalClass hn) =
      (o x).val :=
  (o.existsUnique_fundamentalClass hn).exists.choose_spec x

/-- *Uniqueness of the fundamental class*: a class of $`H_n(M; \mathbb{Z})` whose image in the local
homology at every point is the local orientation there is the fundamental class. -/
theorem eq_fundamentalClass
    {γ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ)}
    (hγ : ∀ x : M, singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x n γ =
      (o x).val) :
    γ = o.fundamentalClass hn :=
  (o.existsUnique_fundamentalClass hn).unique hγ
    (o.singularHomologyToLocalHomology_fundamentalClass hn)

/-- The image of the fundamental class in $`H_n(M, M \setminus A; \mathbb{Z})` is the fundamental
class along the compact set {lean}`A`. -/
theorem singularHomologyπ_fundamentalClass {A : Set M} (hA : IsCompact A) :
    ((TopPair.ofSubset (Aᶜ : Set (TopCat.of M))).singularHomologyπ
      (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom (o.fundamentalClass hn) =
      o.fundamentalClassOn hn hA := by
  refine o.eq_fundamentalClassOn hn hA fun x hx ↦ ?_
  -- `Hₙ(M) ⟶ Hₙ(M, M ∖ A)` is `Hₙ(M) ⟶ Hₙ(M, M ∖ M)` followed by restriction from `M` to `A`.
  have h := TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id_assoc
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) (S := Aᶜ) (S' := univᶜ)
    (compl_subset_compl.2 (subset_univ A)) n
    (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hx) n)
  rw [← localHomologyRestriction_def _ (subset_univ A), localHomologyRestriction_comp] at h
  exact ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom h.symm _)).trans
    ((ConcreteCategory.comp_apply _ _ _).trans
      ((singularHomologyToLocalHomology_apply _ x _).symm.trans
        (o.singularHomologyToLocalHomology_fundamentalClass hn x)))

/-- Reversing the orientation negates the fundamental class. -/
@[simp]
theorem fundamentalClass_neg : (-o).fundamentalClass hn = -o.fundamentalClass hn := by
  refine ((-o).eq_fundamentalClass hn fun x ↦ ?_).symm
  rw [map_neg, singularHomologyToLocalHomology_fundamentalClass, neg_apply,
    LocalOrientation.coe_neg]

/-- The *real fundamental class* of a compact oriented manifold: the image of the fundamental
class in the real singular homology $`H_n(M; \mathbb{R})`. -/
def realFundamentalClass :
    ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ ℝ) n : ModuleCat.{0} ℤ) :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map intToRealCoeff).app
    (TopCat.of M)).hom (o.fundamentalClass hn)

/-- The real fundamental class is the image of the fundamental class under the change of
coefficients $`\mathbb{Z} \to \mathbb{R}`. -/
theorem realFundamentalClass_def :
    o.realFundamentalClass hn =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map intToRealCoeff).app
        (TopCat.of M)).hom (o.fundamentalClass hn) :=
  (rfl)

/-- Reversing the orientation negates the real fundamental class. -/
@[simp]
theorem realFundamentalClass_neg : (-o).realFundamentalClass hn = -o.realFundamentalClass hn := by
  rw [realFundamentalClass, realFundamentalClass, fundamentalClass_neg]
  exact map_neg _ _

section CommRing

open AlgebraicTopology MonoidalCategory

variable (k : Type) [CommRing k]

/-- The *fundamental class over a commutative ring {lean}`k`* of a compact oriented manifold: the
image $`[M]_k \in H_n(M; k)` of the integral fundamental class under the change of coefficients
$`\mathbb{Z} \to k`, in the homology of singular chains over {lean}`k`. -/
def fundamentalClassOver :
    ((singularHomologyFunctor (ModuleCat k) n).obj (𝟙_ (ModuleCat k))).obj (TopCat.of M) :=
  (TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom k)
    (ModuleCat.uliftUnitToRestrictScalars _) n (o.fundamentalClass hn)

/-- The fundamental class over {lean}`k` is the image of the integral fundamental class. -/
theorem fundamentalClassOver_def :
    o.fundamentalClassOver hn k =
      (TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom k)
        (ModuleCat.uliftUnitToRestrictScalars _) n (o.fundamentalClass hn) :=
  (rfl)

/-- Reversing the orientation negates the fundamental class over {lean}`k`. -/
@[simp]
theorem fundamentalClassOver_neg :
    (-o).fundamentalClassOver hn k = -o.fundamentalClassOver hn k := by
  rw [fundamentalClassOver_def, fundamentalClassOver_def, fundamentalClass_neg]
  exact map_neg _ _

end CommRing

section Map

open AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image $`f_*[M] \in H_n(X; \mathbb{Z})` of the fundamental class of a compact oriented
manifold {lean}`M` under a continuous map $`f : M \to X`: the homology class carried by the singular
manifold {lean}`f`. -/
def mapFundamentalClass (f : C(M, X)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom f)).hom (o.fundamentalClass hn)

/-- Unfolding {name}`mapFundamentalClass`: the image of the fundamental class under the map induced
on singular homology by {lean}`f`. -/
theorem mapFundamentalClass_def (f : C(M, X)) :
    o.mapFundamentalClass hn f =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom (o.fundamentalClass hn) :=
  (rfl)

/-- The image of the fundamental class under the identity is the fundamental class. -/
@[simp]
theorem mapFundamentalClass_id : o.mapFundamentalClass hn (ContinuousMap.id M) =
    o.fundamentalClass hn := by
  rw [mapFundamentalClass_def, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  -- The identity morphism acts as the identity; its source is read as `SSet.homology`.
  rfl

/-- The image of the fundamental class under a composite $`g \circ f` is the image under {lean}`g`
of its image under {lean}`f`. -/
theorem mapFundamentalClass_comp (g : C(X, Y)) (f : C(M, X)) :
    o.mapFundamentalClass hn (g.comp f) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom g)).hom (o.mapFundamentalClass hn f) := by
  rw [mapFundamentalClass_def, mapFundamentalClass_def, TopCat.ofHom_comp,
    CategoryTheory.Functor.map_comp]
  -- The fundamental class lives in `SSet.homology`, which `rw` does not see through.
  rfl

/-- *Homotopy invariance*: homotopic maps carry the fundamental class to the same class. -/
theorem mapFundamentalClass_eq_of_homotopic {f g : C(M, X)} (h : f.Homotopic g) :
    o.mapFundamentalClass hn f = o.mapFundamentalClass hn g := by
  rw [mapFundamentalClass_def, mapFundamentalClass_def]
  congr 2
  exact h.homologyMap_eq _ n

/-- *Constant maps carry the fundamental class to zero* in positive dimension: a constant map
factors through a point, whose homology vanishes in positive degrees. -/
@[simp]
theorem mapFundamentalClass_const (hn₀ : n ≠ 0) (x : X) :
    o.mapFundamentalClass hn (ContinuousMap.const M x) = 0 := by
  rw [mapFundamentalClass_def, singularHomologyFunctor_map_const_eq_zero _ x hn₀]
  exact LinearMap.zero_apply _

/-- Reversing the orientation negates the image of the fundamental class. -/
@[simp]
theorem mapFundamentalClass_neg (f : C(M, X)) :
    (-o).mapFundamentalClass hn f = -o.mapFundamentalClass hn f := by
  rw [mapFundamentalClass_def, mapFundamentalClass_def, fundamentalClass_neg]
  exact map_neg _ _

/-- The image of $`f_*[M]` in $`H_n(X, X \setminus X; \mathbb{Z})` is the image of the fundamental
class along the whole of {lean}`M` under the map of pairs
$`f : (M, M \setminus M) \to (X, X \setminus X)`. -/
theorem singularHomologyπ_mapFundamentalClass (f : C(M, X)) :
    ((TopPair.ofSubset ((univ : Set (TopCat.of X))ᶜ)).singularHomologyπ
      (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom (o.mapFundamentalClass hn f) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f (subset_univ _) n
        (o.fundamentalClassOn hn isCompact_univ) := by
  rw [← o.singularHomologyπ_fundamentalClass hn, mapFundamentalClass_def,
    singularHomologyFunctor_obj_map_hom_apply]
  exact singularHomologyπ_univ_singularHomologyMap _ f _

/-- *Fundamental classes are natural under homeomorphisms*: a homeomorphism {lean}`e : N ≃ₜ M`
carries the fundamental class of the pulled-back orientation {lean}`o.comap e.isOpenEmbedding` of
{lean}`N` to the fundamental class of {lean}`o`. -/
@[simp]
theorem mapFundamentalClass_comap {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
    [CompactSpace N] (e : N ≃ₜ M) :
    (o.comap e.isOpenEmbedding).mapFundamentalClass hn e.toContinuousMap =
      o.fundamentalClass hn := by
  -- `f_*[N]` lies in the singular homology of `TopCat.of M`, read as `SSet.homology` here.
  refine o.eq_fundamentalClass hn
    (γ := (o.comap e.isOpenEmbedding).mapFundamentalClass hn e.toContinuousMap) fun y ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x, e.toContinuousMap x = y := e.surjective y
  have hx : e.toContinuousMap ⁻¹' {e.toContinuousMap x} ⊆ {x} := fun z hz ↦ e.injective hz
  rw [mapFundamentalClass_def, singularHomologyFunctor_obj_map_hom_apply,
    singularHomologyToLocalHomology_singularHomologyMap _ _ hx,
    singularHomologyToLocalHomology_fundamentalClass, comap_apply]
  exact e.isOpenEmbedding.localHomologyMap_localOrientationEquiv_symm x (o (e x)) hx

/-- The image of the fundamental class of the pulled-back orientation
{name}`TauCeti.HomologicalOrientation.comap` of $`o` under a composite $`f \circ e`, for a
homeomorphism {lean}`e : N ≃ₜ M`, is the image of the fundamental class of {lean}`o` under
{lean}`f`. -/
@[simp]
theorem mapFundamentalClass_comap_comp {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace E N] [CompactSpace N] (e : N ≃ₜ M) (f : C(M, X)) :
    (o.comap e.isOpenEmbedding).mapFundamentalClass hn (f.comp e.toContinuousMap) =
      o.mapFundamentalClass hn f := by
  rw [mapFundamentalClass_comp, mapFundamentalClass_comap, mapFundamentalClass_def]

end Map

/-- Multiples of the fundamental class restrict to the same multiples of the local orientation. -/
private theorem singularHomologyToLocalHomology_comp_toSpanSingleton (x : M) :
    singularHomologyToLocalHomology _ x n ∘ₗ
        LinearMap.toSpanSingleton ℤ _ (o.fundamentalClass hn) =
      LinearMap.toSpanSingleton ℤ _ (o x).val := by
  ext
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply_one,
    LinearMap.toSpanSingleton_apply_one, singularHomologyToLocalHomology_fundamentalClass]

variable [ConnectedSpace M]

/-- The map {lean}`fun c : ℤ => c • o.fundamentalClass hn` is bijective on a compact connected
manifold. -/
private theorem bijective_toSpanSingleton_fundamentalClass :
    Function.Bijective (LinearMap.toSpanSingleton ℤ _ (o.fundamentalClass hn)) := by
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := M)
  have hx (c : ℤ) : singularHomologyToLocalHomology _ x n
      (LinearMap.toSpanSingleton ℤ _ (o.fundamentalClass hn) c) = c • (o x).val := by
    rw [← LinearMap.comp_apply, o.singularHomologyToLocalHomology_comp_toSpanSingleton hn x,
      LinearMap.toSpanSingleton_apply]
    exact int_smul_eq_zsmul _ c _
  refine ⟨fun c c' h ↦ ?_, fun γ ↦ ?_⟩
  · -- Compare the images in the local homology at `x`, where `o x` has infinite order.
    have h' : (c - c') • (o x).val = 0 := by
      rw [sub_zsmul, ← hx, ← hx, h]
      simp
    subst hn
    exact sub_eq_zero.1 (((o x).property.zsmul_eq_zero_iff
      (singularHomologyComplSingletonFinrankIso _ (chartAt E x) (mem_chart_source E x))).1 h')
  · -- The image of `γ` at `x` is a multiple of the generator `o x`.
    obtain ⟨c, hc⟩ := (isLocalOrientation_iff _ _ _).1 (o x).property
      (singularHomologyToLocalHomology _ x n γ)
    exact ⟨c, singularHomologyToLocalHomology_injective _ hn x ((hx c).trans hc)⟩

/-- *The fundamental class generates the top homology freely.* For a compact connected oriented
manifold, {lean}`fun c : ℤ => c • o.fundamentalClass hn` is an isomorphism of $`\mathbb{Z}`-modules
from $`\mathbb{Z}` onto $`H_n(M; \mathbb{Z})`. -/
def fundamentalClassEquiv :
    ℤ ≃ₗ[ℤ] ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ) :=
  LinearEquiv.ofBijective _ (o.bijective_toSpanSingleton_fundamentalClass hn)

/-- The equivalence {name}`fundamentalClassEquiv` sends $`c : \mathbb{Z}` to the multiple
{lean}`c • o.fundamentalClass hn`. -/
@[simp]
theorem fundamentalClassEquiv_apply (c : ℤ) :
    o.fundamentalClassEquiv hn c = c • o.fundamentalClass hn :=
  int_smul_eq_zsmul _ c _

include o hn in
/-- The top homology $`H_n(M; \mathbb{Z})` of a compact connected oriented manifold is nontrivial,
being isomorphic to $`\mathbb{Z}` through the fundamental class. -/
theorem nontrivial_singularHomology :
    Nontrivial ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ) :=
  (o.fundamentalClassEquiv hn).symm.toEquiv.nontrivial

/-- On a compact connected oriented manifold, every class of $`H_n(M; \mathbb{Z})` is an integer
multiple of the fundamental class. -/
theorem exists_eq_zsmul_fundamentalClass
    (γ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ)) :
    ∃ d : ℤ, γ = d • o.fundamentalClass hn := by
  obtain ⟨d, rfl⟩ := (o.fundamentalClassEquiv hn).surjective γ
  exact ⟨d, fundamentalClassEquiv_apply o hn d⟩

/-- On a compact connected oriented manifold, two maps $`f, g : M \to X` with $`f_*[M] = g_*[M]`
induce the same map $`H_n(M; \mathbb{Z}) \to H_n(X; \mathbb{Z})`, since the fundamental class
generates $`H_n(M; \mathbb{Z})`. -/
theorem singularHomologyMap_eq_of_mapFundamentalClass_eq {X : Type} [TopologicalSpace X]
    {f g : C(M, X)} (h : o.mapFundamentalClass hn f = o.mapFundamentalClass hn g) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom g) := by
  ext γ
  obtain ⟨d, rfl⟩ := o.exists_eq_zsmul_fundamentalClass hn γ
  exact (map_zsmul _ d _).trans ((congrArg (d • ·) h).trans (map_zsmul _ d _).symm)

/-- *The rational fundamental class generates top homology freely.* For a compact connected oriented
manifold, rational extension of its integral fundamental-class equivalence gives of
$`\mathbb{Q}`-modules from $`\mathbb{Q}` onto $`H_n(M; \mathbb{Q})`. No finite CW model is required.
-/
def rationalFundamentalClassEquiv : ℚ ≃ₗ[ℚ]
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) := by
  let F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ := ModuleCat.extendScalars (Int.castRingHom ℚ)
  let eUnit : F.obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ :=
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toModuleIso
  let eH := (TopCat.toSSet.obj (TopCat.of M)).homologyExtendScalarsIso (Int.castRingHom ℚ) n
  exact (eUnit.symm ≪≫ F.mapIso (o.fundamentalClassEquiv hn).toModuleIso ≪≫ eH).toLinearEquiv

/-- Reversing orientation negates every value of the normalized rational equivalence. -/
theorem rationalFundamentalClassEquiv_neg_apply (c : ℚ) :
    (-o).rationalFundamentalClassEquiv hn c = -o.rationalFundamentalClassEquiv hn c := by
  let F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ := ModuleCat.extendScalars (Int.castRingHom ℚ)
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let eUnit : F.obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ :=
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toModuleIso
  let eH := (TopCat.toSSet.obj (TopCat.of M)).homologyExtendScalarsIso (Int.castRingHom ℚ) n
  -- Keep the induced integer action visible in these typed comparison maps. The original
  -- composition uses a definitionally equal canonical action in its tensor unit isomorphism.
  change eH.hom ((F.map ((-o).fundamentalClassEquiv hn).toModuleIso.hom)
    (eUnit.symm.hom c)) =
      -eH.hom ((F.map (o.fundamentalClassEquiv hn).toModuleIso.hom)
        (eUnit.symm.hom c))
  have hz : ((-o).fundamentalClassEquiv hn).toModuleIso.hom =
      -(o.fundamentalClassEquiv hn).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, ModuleCat.hom_neg,
      LinearMap.neg_apply, LinearEquiv.coe_toLinearMap, fundamentalClassEquiv_apply,
      fundamentalClass_neg]
    exact zsmul_neg (o.fundamentalClass hn) z
  rw [hz, F.map_neg]
  -- Expose evaluation of the negative module morphism as linear-map negation. This avoids
  -- asking elaboration to unfold the coefficient comparison while inferring the argument.
  change eH.hom (-((F.map (o.fundamentalClassEquiv hn).toModuleIso.hom)
    (eUnit.symm.hom c))) = _
  exact eH.hom.hom.map_neg _

/-- The rational fundamental class, normalized by rational extension of the integral fundamental
class. It is the image of $`1` under {name}`rationalFundamentalClassEquiv`. -/
def rationalFundamentalClass :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) :=
  o.rationalFundamentalClassEquiv hn 1

/-- The rational fundamental class is the normalized equivalence evaluated at one. -/
theorem rationalFundamentalClass_def :
    o.rationalFundamentalClass hn = o.rationalFundamentalClassEquiv hn 1 := by
  simp only [rationalFundamentalClass]

/-- Reversing orientation negates the rational fundamental class. -/
@[simp]
theorem rationalFundamentalClass_neg :
    (-o).rationalFundamentalClass hn = -o.rationalFundamentalClass hn := by
  rw [rationalFundamentalClass_def, rationalFundamentalClassEquiv_neg_apply,
    rationalFundamentalClass_def]

/-- The rational fundamental-class equivalence sends {lean}`c` to {lean}`c` times the rational
fundamental class. -/
@[simp]
theorem rationalFundamentalClassEquiv_apply (c : ℚ) :
    o.rationalFundamentalClassEquiv hn c = c • o.rationalFundamentalClass hn := by
  simpa only [smul_eq_mul, mul_one, rationalFundamentalClass] using
    (o.rationalFundamentalClassEquiv hn).map_smul c (1 : ℚ)

end CompactSpace

end HomologicalOrientation

/-! ### Integer coefficients -/

open MonoidalCategory in
/-- Forgetting the lifts and multiplying is multiplying {lean}`ULift ℤ` coefficients and forgetting
the lift. -/
@[reassoc]
theorem tensorHom_uliftIntIso_hom_comp_leftUnitor_hom :
    (uliftIntIso.hom ⊗ₘ uliftIntIso.hom) ≫ (λ_ (ModuleCat.of ℤ ℤ)).hom =
      (ModuleCat.uliftTensorSelfIso ℤ).hom ≫ uliftIntIso.hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  simp only [ConcreteCategory.comp_apply]
  -- `erw`: the carriers of `of ℤ (ULift ℤ) ⊗ of ℤ (ULift ℤ)` and `𝟙_ (ModuleCat ℤ)` are
  -- `ULift ℤ ⊗[ℤ] ULift ℤ` and `ℤ` only after unfolding the monoidal structure.
  erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, ModuleCat.uliftTensorSelfIso_hom_tmul,
    uliftIntIso_hom_apply, uliftIntIso_hom_apply, uliftIntIso_hom_apply]
  exact smul_eq_mul _ _

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

open AlgebraicTopology MonoidalCategory

/-- *The integral fundamental class* $`[M]_{\mathbb{Z}} \in H_n(M; \mathbb{Z})`: the fundamental
class {name}`TauCeti.HomologicalOrientation.fundamentalClass`, read with chain coefficients the unit
object $`\mathbb{Z}` of {lean}`ModuleCat ℤ` instead of {lean}`ULift ℤ`, through the coefficient
isomorphism {name}`TauCeti.uliftIntIso` (as in {name}`TauCeti.uliftIntHomologyIso`). -/
def intFundamentalClass :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of M) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map uliftIntIso.hom).app (TopCat.of M)).hom
    (o.fundamentalClass hn)

/-- The integral fundamental class is the image of the fundamental class under the coefficient
isomorphism {name}`TauCeti.uliftIntIso`. -/
theorem intFundamentalClass_def :
    o.intFundamentalClass hn =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map uliftIntIso.hom).app
        (TopCat.of M)).hom (o.fundamentalClass hn) :=
  (rfl)

/-- *The image of the fundamental class, read with integer coefficients*, is the image of the
integral fundamental class: for a continuous map $`f : M \to X`, changing the coefficients of
$`f_*[M]` from {lean}`ULift ℤ` to $`\mathbb{Z}` gives $`f_*[M]_{\mathbb{Z}}`, since the change of
coefficients is natural. -/
theorem map_uliftIntIso_mapFundamentalClass {X : Type} [TopologicalSpace X] (f : C(M, X)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map uliftIntIso.hom).app (TopCat.of X)).hom
        (o.mapFundamentalClass hn f) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (o.intFundamentalClass hn) := by
  have hnat := congrArg (fun φ ↦ φ.hom (o.fundamentalClass hn))
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map uliftIntIso.hom).naturality
      (TopCat.ofHom f))
  simp only [ModuleCat.hom_comp] at hnat
  rw [mapFundamentalClass_def, intFundamentalClass_def]
  exact hnat

/-- Reversing the orientation negates the integral fundamental class. -/
@[simp]
theorem intFundamentalClass_neg : (-o).intFundamentalClass hn = -o.intFundamentalClass hn := by
  rw [intFundamentalClass_def, intFundamentalClass_def, fundamentalClass_neg]
  exact map_neg _ _

/-- The fundamental class, carried to chain coefficients $`\mathbb{Z}` by
{name}`TauCeti.uliftIntHomologyIso`, is the integral fundamental class. -/
@[simp]
theorem uliftIntHomologyIso_hom_fundamentalClass :
    (uliftIntHomologyIso (TopCat.of M) n).hom.hom (o.fundamentalClass hn) =
      o.intFundamentalClass hn := by
  rw [uliftIntHomologyIso_hom]
  -- `exact` matches the coefficient module `ModuleCat.of ℤ ℤ` of `uliftIntHomologyIso` with the
  -- unit `𝟙_ (ModuleCat ℤ)` in the type of `intFundamentalClass`; the two agree definitionally.
  exact (o.intFundamentalClass_def hn).symm

variable [ConnectedSpace M]

/-- *The integral fundamental class generates the top homology freely.* For a compact connected
oriented manifold, {lean}`fun c : ℤ => c • o.intFundamentalClass hn` is a $`\mathbb{Z}`-linear
isomorphism $`\mathbb{Z} \simeq H_n(M; \mathbb{Z})` onto the top homology with chain coefficients
$`\mathbb{Z}`: {name}`TauCeti.HomologicalOrientation.fundamentalClassEquiv` followed by the change
of coefficients {name}`TauCeti.uliftIntHomologyIso`. -/
def intFundamentalClassEquiv :
    ℤ ≃ₗ[ℤ] ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M) :=
  (o.fundamentalClassEquiv hn).trans (uliftIntHomologyIso (TopCat.of M) n).toLinearEquiv

/-- The equivalence {name}`intFundamentalClassEquiv` sends $`c : \mathbb{Z}` to the multiple
{lean}`c • o.intFundamentalClass hn`. -/
@[simp]
theorem intFundamentalClassEquiv_apply (c : ℤ) :
    o.intFundamentalClassEquiv hn c = c • o.intFundamentalClass hn :=
  (congrArg (uliftIntHomologyIso (TopCat.of M) n).hom.hom
      (o.fundamentalClassEquiv_apply hn c)).trans <|
    (map_zsmul (uliftIntHomologyIso (TopCat.of M) n).hom.hom c (o.fundamentalClass hn)).trans
      (congrArg (c • ·) (o.uliftIntHomologyIso_hom_fundamentalClass hn))

end HomologicalOrientation

end TauCeti

namespace TopPair

/-- Relative singular homology with coefficients in {lean}`ULift ℤ` is relative singular homology
with coefficients in $`\mathbb{Z}`. It is induced by {name}`TauCeti.uliftIntIso` on relative
singular chains, and is natural in the pair
({forward}`TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom`). -/
def uliftIntSingularHomologyIso (P : TopPair.{0}) (k : ℕ) :
    P.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≅ P.singularHomology (ModuleCat.of ℤ ℤ) k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso TauCeti.uliftIntIso).app
      (toSSetPair.obj P))

/-- The change of coefficients from {lean}`ULift ℤ` to $`\mathbb{Z}` is the map of relative singular
homology induced by the coefficient isomorphism {name}`TauCeti.uliftIntIso`. -/
lemma uliftIntSingularHomologyIso_hom (P : TopPair.{0}) (k : ℕ) :
    (uliftIntSingularHomologyIso P k).hom =
      P.singularHomologyCoefficientMap TauCeti.uliftIntIso.hom k :=
  (singularHomologyCoefficientMap_def _ P k).symm

/-- Changing coefficients from {lean}`ULift ℤ` to $`\mathbb{Z}` commutes with the maps induced by
maps of pairs. -/
@[reassoc]
theorem singularHomologyMap_comp_uliftIntSingularHomologyIso_hom {P P' : TopPair.{0}} (f : P ⟶ P')
    (k : ℕ) :
    P.singularHomologyMap f (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≫
        (uliftIntSingularHomologyIso P' k).hom =
      (uliftIntSingularHomologyIso P k).hom ≫ P.singularHomologyMap f (ModuleCat.of ℤ ℤ) k := by
  rw [uliftIntSingularHomologyIso_hom, uliftIntSingularHomologyIso_hom]
  exact singularHomologyMap_singularHomologyCoefficientMap _ f k

/-- Changing coefficients from {lean}`ULift ℤ` to $`\mathbb{Z}` commutes with the map from the
singular homology of the ambient space to relative singular homology. On the ambient space it is the
change of coefficients of absolute singular homology along {name}`TauCeti.uliftIntIso`. -/
@[reassoc]
theorem singularHomologyπ_comp_uliftIntSingularHomologyIso_hom (P : TopPair.{0}) (k : ℕ) :
    P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≫ (uliftIntSingularHomologyIso P k).hom =
      HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map
          TauCeti.uliftIntIso.hom).app (toSSetPair.obj P).right) k ≫
        P.singularHomologyπ (ModuleCat.of ℤ ℤ) k :=
  ((toSSetPair.obj P).homologyπ_coefficient_naturality TauCeti.uliftIntIso.hom k).symm

/-- Elementwise form of {name}`TopPair.singularHomologyπ_comp_uliftIntSingularHomologyIso_hom`: the
change of coefficients from {lean}`ULift ℤ` to $`\mathbb{Z}` of the image of an absolute class
{lean}`x` in relative singular homology is the image of {lean}`x` read with coefficients
$`\mathbb{Z}` through {name}`TauCeti.uliftIntHomologyIso`. -/
theorem uliftIntSingularHomologyIso_hom_singularHomologyπ_apply (P : TopPair.{0}) (k : ℕ)
    (x : ((TopCat.toSSet.obj P.fst).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) k :
      ModuleCat.{0} ℤ)) :
    (P.uliftIntSingularHomologyIso k).hom
        (P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) k x) =
      P.singularHomologyπ (ModuleCat.of ℤ ℤ) k ((TauCeti.uliftIntHomologyIso P.fst k).hom x) := by
  rw [TauCeti.uliftIntHomologyIso_hom, TauCeti.singularHomologyFunctor_map_app]
  exact congrArg (fun f ↦ f.hom x) (singularHomologyπ_comp_uliftIntSingularHomologyIso_hom P k)

/-- Changing coefficients from {lean}`ULift ℤ` to $`\mathbb{Z}` commutes with the connecting
morphism of a pair. On the subspace it is the change of coefficients of absolute singular homology
along {name}`TauCeti.uliftIntIso`. -/
@[reassoc]
theorem singularHomologyδ_comp_uliftInt (P : TopPair.{0}) (n m : ℕ) (h : m + 1 = n) :
    P.singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ)) n m h ≫
        HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map
          TauCeti.uliftIntIso.hom).app (toSSetPair.obj P).left) m =
      (uliftIntSingularHomologyIso P n).hom ≫ P.singularHomologyδ (ModuleCat.of ℤ ℤ) n m h :=
  (toSSetPair.obj P).homologyδ_coefficient_naturality TauCeti.uliftIntIso.hom n m h

end TopPair

namespace TauCeti

/-- *Integral local homology and {lean}`ULift ℤ` coefficients.* A continuous self-map acts on the
local homology $`H_n(M, M \setminus S; \operatorname{ULift}\mathbb{Z})` as multiplication by an
integer {lean}`c` exactly when it acts on $`H_n(M, M \setminus S; \mathbb{Z})` as multiplication by
{lean}`c`: the change of coefficients {name}`TopPair.uliftIntSingularHomologyIso` is natural. -/
theorem localHomologyMap_uliftInt_eq_smul_iff {M : Type} [TopologicalSpace M] (j : C(M, M))
    {S : Set M} (h : j ⁻¹' S ⊆ S) (n : ℕ) (c : ℤ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j h n = c • 𝟙 _ ↔
      localHomologyMap (ModuleCat.of ℤ ℤ) j h n = c • 𝟙 _ := by
  rw [localHomologyMap_def, localHomologyMap_def]
  have hnat := TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom
    (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of M) (B := Sᶜ) (B' := Sᶜ)
      (TopCat.ofHom j) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) n
  refine ⟨fun hU ↦ ?_, fun hZ ↦ ?_⟩
  · rw [← cancel_epi (TopPair.uliftIntSingularHomologyIso _ n).hom, ← hnat, hU]
    simp
  · rw [← cancel_mono (TopPair.uliftIntSingularHomologyIso _ n).hom, hnat, hZ]
    simp

/-- A class of the integral local homology
$`H_n(M, M \setminus \{x\}; \operatorname{ULift}\mathbb{Z})` is a local orientation exactly when,
read with coefficients $`\mathbb{Z}`, it generates $`H_n(M, M \setminus \{x\}; \mathbb{Z})`. -/
theorem isLocalOrientation_iff_span_uliftIntSingularHomologyIso_hom_eq_top {M : Type}
    [TopologicalSpace M] {x : M} {d : ℕ}
    {z : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) d} :
    IsLocalOrientation x d z ↔ ℤ ∙ (TopPair.uliftIntSingularHomologyIso _ d).hom z = ⊤ := by
  rw [ModuleCat.span_singleton_apply_eq_top_iff, isLocalOrientation_iff_span_eq_top]

/-- A class of $`H_n(M, M \setminus S; \operatorname{ULift}\mathbb{Z})` restricting to a local
orientation at $`x \in S` restricts, read with coefficients $`\mathbb{Z}`, to a generator of
$`H_n(M, M \setminus \{x\}; \mathbb{Z})`, since the change of coefficients commutes with
restriction. -/
theorem IsLocalOrientation.span_localHomologyRestriction_uliftIntSingularHomologyIso_hom_eq_top
    {M : Type} [TopologicalSpace M] {x : M} {S : Set M} (hx : x ∈ S) {d : ℕ}
    {γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S d}
    (hγ : IsLocalOrientation x d (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (Set.singleton_subset_iff.2 hx) d γ)) :
    ℤ ∙ (localHomologyRestriction (ModuleCat.of ℤ ℤ) (Set.singleton_subset_iff.2 hx) d).hom
      ((TopPair.uliftIntSingularHomologyIso _ d).hom γ) = ⊤ := by
  rw [isLocalOrientation_iff_span_uliftIntSingularHomologyIso_hom_eq_top,
    localHomologyRestriction_def, ← ConcreteCategory.comp_apply,
    TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom] at hγ
  rwa [localHomologyRestriction_def]

end TauCeti
