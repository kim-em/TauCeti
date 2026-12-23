/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Closed
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
public import TauCeti.Topology.Compactification.OnePoint.Compacts
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Cech
import scripts.DocRoles

set_option doc.verso true

/-!
# Local homology along a closed set as Čech cohomology on its one-point compactification

Let $`M` be a locally compact Hausdorff space and $`Z \subseteq M` a closed set, compact or not,
with one-point compactification $`Z^+ = Z \cup \{\infty\}` ({forward_lean}`OnePoint Z`). A compact
set $`K \subseteq Z^+` meets $`Z` in a closed subset of $`M` ({name}`TauCeti.onePointPreimage`), and
the relative singular chains

$`F(K) = C_{n - \cdot}(M, M \setminus (K \cap Z))`

form a K-presheaf of cochain complexes on $`Z^+`. Its value on all of $`Z^+` computes the local
homology $`H_{n - \cdot}(M, M \setminus Z)` along $`Z`, and its value at $`\infty` is
$`C(M, M) = 0`.

This file proves that $`F` is a homotopy K-sheaf on $`Z^+`
({forward}`TauCeti.isHomotopyKSheaf_localChainKPresheaf_onePointPreimage`, Pardon's Lemma A.6.3 for
the assignment $`K \mapsto K \cap Z`), and that it is _pure_ (Pardon, Definition A.5.1) when the
local homology of $`M` at the points of $`Z` is concentrated in degree $`n` and the local homology
of $`M` along compact sets vanishes above some fixed degree
({forward}`TauCeti.isPure_localChainKPresheaf_onePointPreimage_of_isZero`); the stalk at $`\infty`
is zero, and the local lower bound on the noncompact sets $`K \cap Z` comes from the vanishing of
local homology along closed sets ({name}`TauCeti.isZero_localHomology_of_isClosed`). This holds on
topological manifolds, with or without boundary
({forward}`TauCeti.isPure_localChainKPresheaf_onePointPreimage` and
{forward}`TauCeti.isPure_localChainKPresheaf_onePointPreimage_halfSpace`).

Since $`Z^+` is compact, Pardon's purity formula (Proposition A.5.4,
{name}`TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`) then identifies local
homology along $`Z` with the compact-cover Čech cohomology of the K-sheaf $`H^0 F` on $`Z^+`, which
sends $`K` to $`H_n(M, M \setminus (K \cap Z))`:

$`H_k(M, M \setminus Z) \cong H^q_{\check{C}ech}(Z^+; H^0 F)` for $`k + q = n`

({forward}`TauCeti.localHomologyIsoCompactCoverCechCohomology`). On a manifold without boundary
$`H^0 F` restricts on $`Z` to the orientation sheaf $`o_M` of $`M`, and on a manifold with boundary
to the orientation sheaf relative to the boundary, $`o_{(M \operatorname{rel} \partial)}`, while its
stalk at $`\infty` vanishes, so it is the extension by zero from $`Z` to $`Z^+` of the restriction
of the orientation sheaf to $`Z`. That identification, which is not proved here, and the comparison
of Čech cohomology of an extension by zero on $`Z^+` with compactly supported Čech cohomology on
$`Z` (Pardon, Lemma A.4.7) turn this into Pardon's duality
$`H_{n - \bullet}(M, M \setminus Z) \cong H^\bullet_c(Z; o_{(M \operatorname{rel} \partial)}|_Z)`
(Lemma A.6.4).

## Main definitions

* {forward}`TauCeti.localHomologyIsoCompactCoverCechCohomology`: local homology along a closed set
  is compact-cover Čech cohomology on its one-point compactification.

## Main results

* {forward}`TauCeti.isHomotopyKSheaf_localChainKPresheaf_onePointPreimage`: local chains along
  $`K \cap Z` form a homotopy K-sheaf on $`Z^+`.
* {forward}`TauCeti.isPure_localChainKPresheaf_onePointPreimage_of_isZero`,
  {forward}`TauCeti.isPure_localChainKPresheaf_onePointPreimage`,
  {forward}`TauCeti.isPure_localChainKPresheaf_onePointPreimage_halfSpace`: it is pure.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A: Lemma A.4.7,
  Definition A.5.1, Proposition A.5.4, Lemmas A.6.3 and A.6.4.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TopologicalSpace HomologicalComplex Module

universe w v u

namespace TauCeti

variable {M : Type w} [TopologicalSpace M] {Z : Set M}

section HomotopyKSheaf

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- *Local chains along a closed set form a homotopy K-sheaf on its one-point compactification.* Let
{lean}`M` be a Hausdorff space and $`Z \subseteq M` a closed, locally compact set, with one-point
compactification $`Z^+`. Then the relative singular chains
$`K \mapsto C_{p - \cdot}(M, M \setminus (K \cap Z))` along the compact subsets $`K` of $`Z^+` form
a homotopy K-sheaf (Pardon, Lemma A.6.3). -/
theorem isHomotopyKSheaf_localChainKPresheaf_onePointPreimage [T2Space M]
    [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z) (p : ℤ) :
    (localChainKPresheaf R (X := TopCat.of (OnePoint Z)) (onePointPreimage Z)
      p).IsHomotopyKSheaf := by
  refine isHomotopyKSheaf_localChainKPresheaf R _ p onePointPreimage_bot
    (fun K L ↦ (onePointPreimage_sup K L).subset) (fun K L ↦ (onePointPreimage_inf K L).superset)
    (isClosed_onePointPreimage hZ) fun K T hT hTK ↦ ?_
  -- The points of `Z⁺` coming from `T ∩ Z` form a compact set disjoint from `K`, so some compact
  -- neighbourhood of `K` misses it.
  have hT' : IsCompact (((↑) : Z → OnePoint Z) '' (Subtype.val ⁻¹' T)) :=
    (hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hT).image OnePoint.continuous_coe
  obtain ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT'.isClosed <| by
    rw [Set.disjoint_left]
    rintro _ hzK ⟨z, hzT, rfl⟩
    exact Set.disjoint_left.1 hTK hzT (coe_mem_onePointPreimage.2 hzK)
  refine ⟨L, hL, Set.disjoint_left.2 fun x hxT hxL ↦ ?_⟩
  obtain ⟨hxZ, hxL⟩ := mem_onePointPreimage.1 hxL
  exact Set.disjoint_left.1 hLT hxL ⟨⟨x, hxZ⟩, hxT, rfl⟩

end HomotopyKSheaf

section Pure

variable {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- *A criterion for the purity of local chains along a closed set.* Let {lean}`M` be a locally
compact Hausdorff space, $`Z \subseteq M` a closed set, with one-point compactification $`Z^+`, and
{lean}`n` and {lean}`m` natural numbers. Suppose that the local homology
$`H_k(M, M \setminus \{x\})` at every point of {lean}`Z` vanishes for $`k \ne n`, and that
$`H_k(M, M \setminus K)` vanishes for every compact $`K \subseteq M` and every $`k > m`. Then the
relative singular chains $`K \mapsto C_{n - \cdot}(M, M \setminus (K \cap Z))` along the compact
subsets of $`Z^+` form a pure homotopy K-sheaf. -/
theorem isPure_localChainKPresheaf_onePointPreimage_of_isZero [T2Space M]
    [WeaklyLocallyCompactSpace M] [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z) {n m : ℕ}
    (hx : ∀ x ∈ Z, ∀ {k : ℕ}, k ≠ n → IsZero (localHomology N {x} k))
    (hK : ∀ K : Set M, IsCompact K → ∀ k, m < k → IsZero (localHomology N K k)) :
    (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n).IsPure where
  toIsHomotopyKSheaf := isHomotopyKSheaf_localChainKPresheaf_onePointPreimage N hZ n
  exactAt_singleton x i hi := (localChainComplex_extend_exactAt_iff N _ _ _).2 fun k hk ↦ by
    induction x using OnePoint.rec with
    | infty =>
      rw [onePointPreimage_singleton_infty]
      exact isZero_localHomology_empty N k
    | coe z =>
      rw [onePointPreimage_singleton_coe]
      exact hx z z.property fun h ↦ hi (by omega)
  locallyBoundedBelow := TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦
    -- the traces `K ∩ Z` are closed, and local homology along closed sets vanishes above `m + 1`
    ⟨univ, Filter.univ_mem, (n : ℤ) - m - 2, fun K _ i hi ↦
      (localChainComplex_extend_exactAt_iff N _ _ _).2 fun k hk ↦
        isZero_localHomology_of_isClosed N hK (isClosed_onePointPreimage hZ K) (by omega)⟩

end Pure

section Manifold

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  [T2Space M]

/-- *Local chains along a closed subset of a manifold are pure on its one-point compactification.*
Let {lean}`M` be a Hausdorff space modelled on a real normed space {lean}`E` of dimension {lean}`n`,
and $`Z \subseteq M` a closed set, with one-point compactification $`Z^+`. Then the relative
singular chains $`K \mapsto C_{n - \cdot}(M, M \setminus (K \cap Z))` along the compact subsets of
$`Z^+` form a pure homotopy K-sheaf. -/
theorem isPure_localChainKPresheaf_onePointPreimage [ChartedSpace E M]
    [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z) (hn : finrank ℝ E = n) :
    (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n).IsPure :=
  have := ChartedSpace.locallyCompactSpace E M
  isPure_localChainKPresheaf_onePointPreimage_of_isZero N hZ (m := n)
    (fun x _ _ hk ↦ isZero_singularHomology_complSingleton_of_ne N (chartAt E x)
      (mem_chart_source E x) hn hk)
    fun _ hK _ hk ↦ isZero_localHomology_of_isCompact N hn hK hk

variable {f : StrongDual ℝ E}

/-- *Local chains along a closed subset of a manifold with boundary are pure on its one-point
compactification.* Let $`f \ne 0` be a continuous linear functional on a real normed space {lean}`E`
of dimension {lean}`n`, let {lean}`M` be a Hausdorff space charted on the half-space
{lean}`{x | 0 ≤ f x}`, and let $`Z \subseteq M` be a closed set, with one-point compactification
$`Z^+`. Then the relative singular chains $`K \mapsto C_{n - \cdot}(M, M \setminus (K \cap Z))`
along the compact subsets of $`Z^+` form a pure homotopy K-sheaf. -/
theorem isPure_localChainKPresheaf_onePointPreimage_halfSpace
    [ChartedSpace ↥{x : E | 0 ≤ f x} M] [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z)
    (hf : f ≠ 0) (hn : finrank ℝ E = n) :
    (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n).IsPure :=
  have := ChartedSpace.locallyCompactSpace ↥{x : E | 0 ≤ f x} M
  isPure_localChainKPresheaf_onePointPreimage_of_isZero N hZ (m := n)
    (fun x _ _ hk ↦ isZero_localHomology_singleton_of_mem_source_halfSpace N _ hf hn
      (mem_chart_source _ x) hk)
    fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_halfSpace N hf hn hK hk

end Manifold

section Duality

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- *Local homology along a closed set is Čech cohomology on its one-point compactification.* Let
{lean}`M` be a locally compact Hausdorff space, $`Z \subseteq M` a closed set, with one-point
compactification $`Z^+`, and {lean}`n`, {lean}`m` natural numbers such that the local homology
$`H_k(M, M \setminus \{x\})` at every point of {lean}`Z` vanishes for $`k \ne n` and
$`H_k(M, M \setminus K)` vanishes for every compact $`K \subseteq M` and every $`k > m`, as on a
topological {lean}`n`-manifold with or without boundary (with $`m = n`). Then for $`k + q = n` the
local homology $`H_k(M, M \setminus Z)` is the degree {lean}`q` compact-cover Čech cohomology on
$`Z^+` of the K-sheaf $`K \mapsto H^0(C_{n - \cdot}(M, M \setminus (K \cap Z)))`, that is
$`K \mapsto H_n(M, M \setminus (K \cap Z))`. -/
def localHomologyIsoCompactCoverCechCohomology [T2Space M] [WeaklyLocallyCompactSpace M]
    [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z) {n m : ℕ}
    (hx : ∀ x ∈ Z, ∀ {k : ℕ}, k ≠ n → IsZero (localHomology N {x} k))
    (hK : ∀ K : Set M, IsCompact K → ∀ k, m < k → IsZero (localHomology N K k))
    {k q : ℕ} (h : k + q = n) :
    localHomology N Z k ≅
      (Topology.compactCoverCechCohomology (TopCat.of (OnePoint Z)) (ModuleCat.{w} Λ) q).obj
        (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n ⋙
          homologyFunctor _ _ 0) :=
  eqToIso (congrArg (localHomology N · k) onePointPreimage_top).symm ≪≫
    ((localChainComplex N (onePointPreimage Z ⊤)).extendHomologyIso
      (ComplexShape.embeddingUpIntLE n) (j := k) (j' := q) (by omega : (n : ℤ) - k = q)).symm ≪≫
    (isPure_localChainKPresheaf_onePointPreimage_of_isZero N hZ hx hK
      ).homologyIsoCompactCoverCechCohomology q

end Duality

end TauCeti
