/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.KSheaf
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
public import TauCeti.Topology.Sets.Compacts
import scripts.DocRoles

set_option doc.verso true

/-!
# The orientation K-sheaf of a manifold

For a space $`M`, the local homology groups $`H_k(M, M \setminus K)` along the compact subsets $`K`
of $`M`, with the restriction maps $`H_k(M, M \setminus K) \longrightarrow H_k(M, M \setminus K')`
for $`K' \subseteq K`, form a K-presheaf on $`M` ({forward}`TauCeti.localHomologyKPresheaf`), in the
sense of Mathlib's {name}`TopCat.KPresheaf`. For a topological manifold $`M` of dimension $`n`,
Hausdorff and modelled on a real normed space of dimension $`n`, the K-presheaf
$`K \mapsto H_n(M, M \setminus K)` is a K-sheaf
({forward}`TauCeti.isKSheaf_localHomologyKPresheaf`). This is the orientation sheaf $`o_M` of $`M`:
with integer coefficients, its value $`H_n(M, M \setminus \{x\}) \cong \mathbb{Z}` at a point is the
group of local orientations at $`x`, and its sections along a compact set $`K` are the families of
local orientations at the points of $`K` that vary continuously. In Pardon's construction of virtual
fundamental classes it is the coefficient sheaf of the duality between local homology along closed
sets and compactly supported Čech cohomology.

The three K-sheaf axioms are proved as follows.

* *The empty set.* $`H_k(M, M) = 0` ({name}`TauCeti.isZero_localHomology_empty`).
* *Unions.* For compact $`K_1` and $`K_2`, the relative Mayer–Vietoris sequence of the open sets
  $`M \setminus K_1` and $`M \setminus K_2` makes the square of restrictions from
  $`H_k(M, M \setminus (K_1 \cup K_2))` to $`H_k(M, M \setminus (K_1 \cap K_2))` a pullback square
  as soon as $`H_{k+1}(M, M \setminus (K_1 \cap K_2)) = 0`
  ({forward}`TauCeti.isPullback_localHomologyKPresheaf_map`). On an $`n`-manifold this holds for
  $`k = n`, since the local homology of a compact set vanishes above the dimension
  ({name}`TauCeti.isZero_localHomology_of_isCompact`).
* *Continuity.* On a locally compact Hausdorff space, $`H_k(M, M \setminus K)` is the colimit of the
  groups $`H_k(M, M \setminus L)` over the compact neighbourhoods $`L` of $`K`, for coefficients
  whose filtered colimits are exact
  ({forward}`TauCeti.localHomologyKPresheaf.isColimitCoconeOfCompacts`). A singular simplex of
  $`M \setminus K` has compact image, which misses some compact neighbourhood of $`K`; so the
  subspaces $`M \setminus L` exhaust $`M \setminus K` in the sense of compact supports
  ({name}`TauCeti.isColimitComplPairCocone`).

The empty set and continuity axioms hold in every degree. The union axiom fails in general below the
dimension: if two closed arcs $`K_1` and $`K_2` cover the circle $`S^1`, then
$`H_0(S^1, S^1 \setminus K_i) = 0` while $`H_0(S^1, S^1 \setminus (K_1 \cup K_2)) = H_0(S^1)` is not
zero.

## Main definitions and results

* {forward}`TauCeti.localHomologyKPresheaf` applied to $`R`, $`M` and $`k`: the K-presheaf
  $`K \mapsto H_k(M, M \setminus K)` of $`M`, with coefficients $`R`.
* {forward}`TauCeti.isPullback_localHomologyKPresheaf_map`: the union axiom, when $`H_{k+1}`
  vanishes along the intersection.
* {forward}`TauCeti.localHomologyKPresheaf.isColimitCoconeOfCompacts`: the continuity axiom.
* {forward}`TauCeti.isKSheaf_localHomologyKPresheaf_of_isZero`: on a locally compact Hausdorff
  space, the local homology K-presheaf in degree $`k` is a K-sheaf when $`H_{k+1}` vanishes along
  compact sets.
* {forward}`TauCeti.isKSheaf_localHomologyKPresheaf`: in the dimension of a manifold, the local
  homology K-presheaf is a K-sheaf.
* {forward}`TauCeti.orientationKSheaf`: the orientation K-sheaf of a manifold, as an object of
  {name}`TopCat.KSheaf`.
* {forward}`TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace`: for a manifold with boundary, the
  local homology K-presheaf in the dimension is a K-sheaf, with zero stalks at the boundary points.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A.1 (K-sheaves) and
  Definition A.6.2 (the orientation sheaf).
* A. Hatcher, _Algebraic Topology_, Section 3.3, Lemma 3.27.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TopologicalSpace

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  (M : Type w) [TopologicalSpace M]

/-- The *local homology K-presheaf* $`K \mapsto H_k(M, M \setminus K)` of a space {lean}`M`, with
coefficients {lean}`R`, whose restriction maps are the maps
$`H_k(M, M \setminus K) \longrightarrow H_k(M, M \setminus K')` for $`K' \subseteq K` induced by the
identity of {lean}`M` ({name}`TauCeti.localHomologyRestriction`). -/
-- The body is exposed so that the values are definitionally the local homology groups: the
-- statement of `localHomologyKPresheaf_map`, a map between values, typechecks only then.
@[expose]
def localHomologyKPresheaf (k : ℕ) : TopCat.KPresheaf A (TopCat.of M) where
  obj K := localHomology R (K.unop : Set M) k
  map h := localHomologyRestriction R (leOfHom h.unop) k
  map_id _ := localHomologyRestriction_refl R _ k
  map_comp _ _ := (localHomologyRestriction_comp R _ _ k).symm

@[simp]
lemma localHomologyKPresheaf_obj (k : ℕ) (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localHomologyKPresheaf R M k).obj K = localHomology R (K.unop : Set M) k :=
  (rfl)

@[simp]
lemma localHomologyKPresheaf_map (k : ℕ) {K L : (Compacts (TopCat.of M))ᵒᵖ} (h : K ⟶ L) :
    (localHomologyKPresheaf R M k).map h = localHomologyRestriction R (leOfHom h.unop) k :=
  (rfl)

variable {M}

/-- *The union axiom for local homology.* Let $`K_1 = K_2 \cap K_3` and $`K_4 = K_2 \cup K_3` for
compact subsets of a Hausdorff space. If $`H_{k+1}(M, M \setminus K_1)` vanishes, the square of
restriction maps from $`H_k(M, M \setminus K_4)` through $`H_k(M, M \setminus K_2)` and
$`H_k(M, M \setminus K_3)` to $`H_k(M, M \setminus K_1)` is a pullback square. -/
theorem isPullback_localHomologyKPresheaf_map [T2Space M] {k : ℕ}
    {K₁ K₂ K₃ K₄ : Compacts (TopCat.of M)} (sq : Lattice.BicartSq K₁ K₂ K₃ K₄)
    (h : IsZero (localHomology R (K₁ : Set M) (k + 1))) :
    IsPullback ((localHomologyKPresheaf R M k).map (opHomOfLE sq.le₂₄))
      ((localHomologyKPresheaf R M k).map (opHomOfLE sq.le₃₄))
      ((localHomologyKPresheaf R M k).map (opHomOfLE sq.le₁₂))
      ((localHomologyKPresheaf R M k).map (opHomOfLE sq.le₁₃)) := by
  obtain ⟨rfl, rfl⟩ := sq
  -- The coercions of `K₂ ⊓ K₃` and `K₂ ⊔ K₃` to sets are definitionally `↑K₂ ∩ ↑K₃` and
  -- `↑K₂ ∪ ↑K₃` (`Compacts.coe_inf`, `Compacts.coe_sup`).
  exact isPullback_localHomologyRestriction K₂.isCompact.isClosed K₃.isCompact.isClosed h

section LocallyCompact

variable [T2Space M] [LocallyCompactSpace M]

variable [HasFilteredColimitsOfSize.{w, w} A] [AB5OfSize.{w, w} A]

/-- *The continuity axiom for local homology.* On a locally compact Hausdorff space, for
coefficients in an abelian category whose filtered colimits are exact, $`H_k(M, M \setminus K)` is
the colimit of the groups $`H_k(M, M \setminus L)` over the compact neighbourhoods $`L` of
{lean}`K`, through the restriction maps. -/
def localHomologyKPresheaf.isColimitCoconeOfCompacts (k : ℕ) (K : Compacts (TopCat.of M)) :
    IsColimit ((localHomologyKPresheaf R M k).coconeOfCompacts K) := by
  -- Relative homology of the pairs `(M, M ∖ L)` over the compact neighbourhoods `L` of `K`, since
  -- a compact subset of `M ∖ K` misses some compact neighbourhood of `K`.
  have hL : ∀ ⦃L L' : (K.compactNhds)ᵒᵖ⦄, (L ⟶ L') → (L'.unop.val : Set M) ⊆ L.unop.val :=
    fun _ _ h ↦ leOfHom h.unop
  have hc := isColimitComplPairCocone hL
    (fun L ↦ Compacts.subset_of_mem_compactNhds L.unop.property) R k
    fun T hT hTK ↦
      let ⟨L, hLK, hLT⟩ := K.exists_mem_compactNhds_disjoint hT.isClosed hTK.symm
      ⟨op ⟨L, hLK⟩, hLT.symm⟩
  rw [TopPair.singularHomologyFunctor_eq_toSSetPair_comp] at hc
  -- The diagram and the cocone of `hc` are those of the K-presheaf, with components the local
  -- homology groups and the restriction maps.
  let α : complPairDiagram hL ⋙ TopPair.toSSetPair ⋙ SSetPair.homologyFunctor R k ≅
      (Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ localHomologyKPresheaf R M k :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun h ↦ (Category.comp_id _).trans
      ((localHomologyRestriction_def R (hL h) k).symm.trans (Category.id_comp _).symm)
  refine IsColimit.precomposeHomEquiv α _ (hc.ofIsoColimit (Cocone.ext (Iso.refl _) fun L ↦ ?_))
  -- Both legs are the restriction map from a compact neighbourhood of `K` to `K`.
  exact (Category.comp_id _).trans ((localHomologyRestriction_def R
    (Compacts.subset_of_mem_compactNhds L.unop.property) k).symm.trans (Category.id_comp _).symm)

/-- On a locally compact Hausdorff space, for coefficients in an abelian category whose filtered
colimits are exact, the local homology K-presheaf $`K \mapsto H_k(M, M \setminus K)` is a K-sheaf as
soon as $`H_{k+1}(M, M \setminus K)` vanishes for every compact $`K`. -/
theorem isKSheaf_localHomologyKPresheaf_of_isZero {k : ℕ}
    (h : ∀ K : Compacts (TopCat.of M), IsZero (localHomology R (K : Set M) (k + 1))) :
    (localHomologyKPresheaf R M k).IsKSheaf where
  nonempty_isTerminal := ⟨(isZero_localHomology_empty R k).isTerminal⟩
  isPullback sq := isPullback_localHomologyKPresheaf_map R sq (h _)
  nonempty_isColimit_coconeOfCompacts K :=
    ⟨localHomologyKPresheaf.isColimitCoconeOfCompacts R k K⟩

end LocallyCompact

section Manifold

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ) (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- *The orientation K-sheaf.* For a Hausdorff space {lean}`M` modelled on a real normed space
{lean}`E` of finite dimension {lean}`n`, a topological {lean}`n`-manifold without boundary, the
local homology K-presheaf $`K \mapsto H_n(M, M \setminus K)` with coefficients in a module is a
K-sheaf. -/
theorem isKSheaf_localHomologyKPresheaf {n : ℕ} (hn : Module.finrank ℝ E = n) :
    (localHomologyKPresheaf N M n).IsKSheaf :=
  have := ChartedSpace.locallyCompactSpace E M
  isKSheaf_localHomologyKPresheaf_of_isZero N fun K ↦
    isZero_localHomology_of_isCompact N hn K.isCompact (Nat.lt_succ_self n)

variable (E) in
/-- The *orientation K-sheaf* $`K \mapsto H_n(M, M \setminus K)` of a Hausdorff space {lean}`M`
modelled on a real normed space {lean}`E` of finite dimension $`n`, with coefficients in a module
{lean}`N`. -/
def orientationKSheaf : TopCat.KSheaf (ModuleCat.{w} Λ) (TopCat.of M) :=
  ⟨localHomologyKPresheaf N M (Module.finrank ℝ E), isKSheaf_localHomologyKPresheaf N M rfl⟩

variable (E) in
@[simp]
lemma orientationKSheaf_obj :
    (orientationKSheaf N M E).obj = localHomologyKPresheaf N M (Module.finrank ℝ E) :=
  (rfl)

end Manifold

section HalfSpace

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ) {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} {n : ℕ}

/-- *Local homology of a manifold with boundary in the dimension is a K-sheaf.* For a Hausdorff
space {lean}`M` charted on the half-space {lean}`{x | 0 ≤ f x}` of a real normed space of dimension
{lean}`n`, with $`f \ne 0`, the local homology K-presheaf $`K \mapsto H_n(M, M \setminus K)`, with
coefficients in a module, is a K-sheaf. Its stalks are the local orientations at the interior points
and vanish at the boundary points
({name}`TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero`), so it is a
model for the orientation sheaf $`o_{(M \operatorname{rel} \partial)}` of {lean}`M` relative to its
boundary; this file does not identify it with $`j_! o_{(M \setminus \partial M)}`. -/
theorem isKSheaf_localHomologyKPresheaf_halfSpace [ChartedSpace ↥{x : E | 0 ≤ f x} M]
    (hf : f ≠ 0) (hn : Module.finrank ℝ E = n) :
    (localHomologyKPresheaf N M n).IsKSheaf :=
  have := ChartedSpace.locallyCompactSpace ↥{x : E | 0 ≤ f x} M
  isKSheaf_localHomologyKPresheaf_of_isZero N fun K ↦
    isZero_localHomology_of_isCompact_halfSpace N hf hn K.isCompact (Nat.lt_succ_self n)

end HalfSpace

end TauCeti
