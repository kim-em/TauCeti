/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.ExactAt
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local chains on a manifold form a pure homotopy K-sheaf

On a locally compact Hausdorff space $`M`, the relative singular chains
$`F(K) = C_{n - \cdot}(M, M \setminus K)` along the compact subsets $`K` of $`M` form a homotopy
K-sheaf ({name}`TauCeti.isHomotopyKSheaf_localChainKPresheaf_coe`, Pardon's Lemma A.6.3). Its
cohomology in degree $`n - k` is the local homology $`H_k(M, M \setminus K)`, naturally in $`K`
({forward}`TauCeti.localChainKPresheafHomologyIso`). This file proves that on a topological manifold
of dimension $`n`, with or without boundary, it is _pure_ in the sense of Pardon's Definition A.5.1
({name}`TopCat.KPresheaf.IsPure`):

* its stalks $`F(\{x\}) = C_{n - \cdot}(M, M \setminus \{x\})` have cohomology only in degree $`0`,
  since the local homology $`H_k(M, M \setminus \{x\})` of a manifold vanishes for $`k \ne n`; at a
  boundary point it vanishes in every degree
  ({name}`TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero`);
* its cohomology is bounded below uniformly, since $`H_k(M, M \setminus K)` vanishes for $`k > n`
  and every compact $`K` (Hatcher, Lemma 3.27(b); {name}`TauCeti.isZero_localHomology_of_isCompact`
  and {name}`TauCeti.isZero_localHomology_of_isCompact_halfSpace`).

So {forward}`TauCeti.isPure_localChainKPresheaf_coe` (manifolds modelled on a real normed space of
dimension $`n`) and {forward}`TauCeti.isPure_localChainKPresheaf_coe_halfSpace` (manifolds modelled
on a closed half-space of such a space) hold, from the general criterion
{forward}`TauCeti.isPure_localChainKPresheaf_coe_of_isZero`. Its cohomology in degree $`0` is the
K-sheaf $`K \mapsto H_n(M, M \setminus K)`: for a manifold without boundary this is the orientation
sheaf $`o_M` ({name}`TauCeti.orientationKSheaf`), and for a manifold with boundary it is a K-sheaf
({name}`TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace`) whose stalks vanish at the boundary
points, a model for the orientation sheaf relative to the boundary,
$`o_{(M \operatorname{rel} \partial)}`; its identification with
$`o_{(M \operatorname{rel} \partial)}` is not proved here.

Purity is what identifies the cohomology of a homotopy K-sheaf with Čech cohomology of its
cohomology sheaf in degree $`0` (Pardon, Proposition A.5.4). For local chains, restricted to a
closed subset $`Z` of $`M` ({name}`TopCat.KPresheaf.IsPure.pullback`), it is the input of Pardon's
duality $`H_{n - \cdot}(M, M \setminus Z) \cong H^{\cdot}_c(Z; o_{(M \operatorname{rel} \partial)})`
between local homology along closed sets and compactly supported Čech cohomology (Pardon, Lemma
A.6.4).

## Main results

* {forward}`TauCeti.localChainKPresheafHomologyIso`: the cohomology of
  $`K \mapsto C_{p - \cdot}(M, M \setminus K)` in degree $`p - k` is the local homology K-presheaf
  $`K \mapsto H_k(M, M \setminus K)`.
* {forward}`TauCeti.isPure_localChainKPresheaf_coe_of_isZero`: local chains are pure when local
  homology at points vanishes outside degree $`n` and is locally bounded above along compact sets.
* {forward}`TauCeti.isPure_localChainKPresheaf_coe`: on a topological $`n`-manifold, local chains
  are pure.
* {forward}`TauCeti.isPure_localChainKPresheaf_coe_halfSpace`: on a topological $`n`-manifold with
  boundary, local chains are pure.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A: Definition A.5.1
  (pure homotopy K-sheaves), Lemma A.6.3 (relative singular chains), Definition A.6.2 and
  Lemma A.6.4 (the orientation sheaf and duality for closed subsets).
* A. Hatcher, _Algebraic Topology_, Section 3.3, Lemma 3.27.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TopologicalSpace HomologicalComplex Module

universe w v u

namespace TauCeti

section General

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  (M : Type w) [TopologicalSpace M]

/-- *The cohomology of local chains is local homology.* The cohomology in degree $`i = p - k` of the
K-presheaf of local chains $`K \mapsto C_{p - \cdot}(M, M \setminus K)` is the local homology
K-presheaf $`K \mapsto H_k(M, M \setminus K)`. -/
def localChainKPresheafHomologyIso (p : ℤ) (k : ℕ) {i : ℤ} (hi : p - k = i) :
    localChainKPresheaf R (Compacts.coeOrderHom (TopCat.of M)) p ⋙
        homologyFunctor A (ComplexShape.up ℤ) i ≅ localHomologyKPresheaf R M k :=
  NatIso.ofComponents
    (fun K ↦ (localChainComplex R (K.unop : Set M)).extendHomologyIso
      (ComplexShape.embeddingUpIntLE p) hi)
    fun _ ↦ (extendHomologyIso_hom_naturality _ _ hi).trans
      (congrArg (_ ≫ ·) (homologyMap_localChainRestriction R _ k))

@[simp]
lemma localChainKPresheafHomologyIso_hom_app (p : ℤ) (k : ℕ) {i : ℤ} (hi : p - k = i)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localChainKPresheafHomologyIso R M p k hi).hom.app K =
      ((localChainComplex R (K.unop : Set M)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE p) hi).hom :=
  (rfl)

@[simp]
lemma localChainKPresheafHomologyIso_inv_app (p : ℤ) (k : ℕ) {i : ℤ} (hi : p - k = i)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localChainKPresheafHomologyIso R M p k hi).inv.app K =
      ((localChainComplex R (K.unop : Set M)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE p) hi).inv :=
  (rfl)

variable {M}

/-- *Exactness of local chains.* The local chains $`C_{p - \cdot}(M, M \setminus S)` are exact in
degree {lean}`i` if and only if the local homology $`H_k(M, M \setminus S)` vanishes for every $`k`
with $`p - k = i`. -/
theorem localChainComplex_extend_exactAt_iff (S : Set M) (p i : ℤ) :
    ((localChainComplex R S).extend (ComplexShape.embeddingUpIntLE p)).ExactAt i ↔
      ∀ k : ℕ, p - k = i → IsZero (localHomology R S k) := by
  rw [extend_exactAt_iff_forall]
  exact forall_congr' fun k ↦ imp_congr_right fun _ ↦ exactAt_iff_isZero_homology _ _

/-- *A criterion for the purity of local chains.* Let {lean}`M` be a locally compact Hausdorff space
and {lean}`n` a natural number. Suppose that the local homology $`H_k(M, M \setminus \{x\})` at
every point vanishes for $`k \ne n`, and that every point has a neighbourhood $`U` and a bound $`m`
such that $`H_k(M, M \setminus K)` vanishes for all compact $`K \subseteq U` and all $`k > m`. Then
the local chains $`K \mapsto C_{n - \cdot}(M, M \setminus K)` form a pure homotopy K-sheaf. -/
theorem isPure_localChainKPresheaf_coe_of_isZero [T2Space M] [LocallyCompactSpace M] {n : ℕ}
    (hx : ∀ (x : M) {k : ℕ}, k ≠ n → IsZero (localHomology R {x} k))
    (hK : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ m : ℕ, ∀ K : Set M, IsCompact K → K ⊆ U →
      ∀ {k : ℕ}, m < k → IsZero (localHomology R K k)) :
    (localChainKPresheaf R (Compacts.coeOrderHom (TopCat.of M)) n).IsPure where
  toIsHomotopyKSheaf := isHomotopyKSheaf_localChainKPresheaf_coe R n
  exactAt_singleton x i hi := (localChainComplex_extend_exactAt_iff R _ _ _).2
    fun k hk ↦ hx x fun h ↦ hi (by omega)
  locallyBoundedBelow := TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun x ↦ by
    obtain ⟨U, hU, m, hm⟩ := hK x
    exact ⟨U, hU, (n : ℤ) - m - 1, fun K hKU i hi ↦
      (localChainComplex_extend_exactAt_iff R _ _ _).2 fun k hk ↦
        hm K K.isCompact hKU (by omega)⟩

end General

section Manifold

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type w} [TopologicalSpace M] [T2Space M]

/-- *Local chains on a manifold are pure.* Let {lean}`M` be a Hausdorff space modelled on a real
normed space {lean}`E` of dimension {lean}`n`, a topological {lean}`n`-manifold. Then the local
chains $`K \mapsto C_{n - \cdot}(M, M \setminus K)`, with coefficients in a module, form a pure
homotopy K-sheaf (Pardon, Definition A.5.1): the local homology $`H_k(M, M \setminus \{x\})`
vanishes for $`k \ne n`, and $`H_k(M, M \setminus K)` vanishes for $`k > n` and every compact $`K`.
Its cohomology in degree $`0` is the orientation sheaf $`K \mapsto H_n(M, M \setminus K)`
({name}`TauCeti.localChainKPresheafHomologyIso`). -/
theorem isPure_localChainKPresheaf_coe [ChartedSpace E M] (hn : finrank ℝ E = n) :
    (localChainKPresheaf N (Compacts.coeOrderHom (TopCat.of M)) n).IsPure :=
  have := ChartedSpace.locallyCompactSpace E M
  isPure_localChainKPresheaf_coe_of_isZero N
    (fun x _ hk ↦ isZero_singularHomology_complSingleton_of_ne N (chartAt E x)
      (mem_chart_source E x) hn hk)
    fun _ ↦ ⟨univ, Filter.univ_mem, n, fun _ hK _ _ hk ↦
      isZero_localHomology_of_isCompact N hn hK hk⟩

variable {f : StrongDual ℝ E}

/-- *Local chains on a manifold with boundary are pure.* Let $`f \ne 0` be a continuous linear
functional on a real normed space {lean}`E` of dimension {lean}`n`, and let {lean}`M` be a Hausdorff
space charted on the half-space {lean}`{x | 0 ≤ f x}`, a topological {lean}`n`-manifold with
boundary. Then the local chains $`K \mapsto C_{n - \cdot}(M, M \setminus K)`, with coefficients in a
module, form a pure homotopy K-sheaf (Pardon, Definition A.5.1). Its cohomology in degree $`0` is
$`K \mapsto H_n(M, M \setminus K)` ({name}`TauCeti.localChainKPresheafHomologyIso`), a K-sheaf whose
stalks vanish at the boundary points
({name}`TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero`). -/
theorem isPure_localChainKPresheaf_coe_halfSpace [ChartedSpace ↥{x : E | 0 ≤ f x} M]
    (hf : f ≠ 0) (hn : finrank ℝ E = n) :
    (localChainKPresheaf N (Compacts.coeOrderHom (TopCat.of M)) n).IsPure :=
  have := ChartedSpace.locallyCompactSpace ↥{x : E | 0 ≤ f x} M
  isPure_localChainKPresheaf_coe_of_isZero N
    (fun x _ hk ↦ isZero_localHomology_singleton_of_mem_source_halfSpace N _ hf hn
      (mem_chart_source _ x) hk)
    fun _ ↦ ⟨univ, Filter.univ_mem, n, fun _ hK _ _ hk ↦
      isZero_localHomology_of_isCompact_halfSpace N hf hn hK hk⟩

end Manifold

end TauCeti
