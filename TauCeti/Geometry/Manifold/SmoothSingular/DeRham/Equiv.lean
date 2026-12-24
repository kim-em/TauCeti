/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.MayerVietoris
import TauCeti.Geometry.Manifold.MayerVietoris
import TauCeti.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Theorem
import scripts.DocRoles

set_option doc.verso true

/-!
# The de Rham theorem

Let $`M` be a Hausdorff $`\sigma`-compact smooth manifold modelled on a finite-dimensional real
model with corners, possibly with boundary or corners. *The de Rham theorem* says that the de Rham
homomorphism the map {name}`TauCeti.deRhamHom` of $`I`, $`M` and $`k`, from $`H^k_{\mathrm{dR}}(M)`
to $`H^k(M; \mathbb{R})`, integration of closed forms over smooth singular simplices, is bijective
in every degree ({forward}`TauCeti.bijective_deRhamHom`). This gives the *de Rham isomorphism* the
$`\mathbb{R}`-linear equivalence {forward}`TauCeti.deRhamEquiv` of $`I`, $`M` and $`k`, from
$`H^k_{\mathrm{dR}}(M)` to $`H^k(M; \mathbb{R})` between de Rham cohomology and singular cohomology
with real coefficients: every real singular class is the image of the class of a closed form, and a
closed form whose class has zero image is exact.

*The proof* is a Mayer–Vietoris induction over the open subsets $`U` of $`M`
({name}`TauCeti.mayerVietoris_induction_extChartAt`), for the property that the de Rham homomorphism
of $`U` is bijective in every degree. Every open subset of $`M` is again a Hausdorff
$`\sigma`-compact manifold ({name}`TauCeti.Manifold.sigmaCompactSpace_opens`), and $`M` is second
countable and locally compact, so the induction applies. Its hypotheses are the following.

* *The empty set*: both cohomologies vanish ({name}`TauCeti.bijective_deRhamHom_of_isEmpty`).
* *Convex chart domains*: the extended chart at $`x` maps the open set
  $`\operatorname{source}(\operatorname{chartAt}(H, x)) \cap \operatorname{extChartAt}(I, x)^{-1}(C)`,
  for a convex open $`C` with
  $`C \cap \operatorname{range}(I) \subseteq \operatorname{target}(\operatorname{extChartAt}(I, x))`,
  onto the convex set $`C \cap \operatorname{range}(I)`. Contracting along straight lines in the
  chart, the de Rham homomorphism is bijective there
  ({name}`TauCeti.bijective_deRhamHom_of_starConvex_image_extChartAt`).
* *Binary unions*: if it is bijective on $`U`, on $`V` and on $`U \sqcap V`, the five lemma applied
  to the two Mayer–Vietoris sequences gives bijectivity on $`U \sqcup V`
  ({name}`TauCeti.bijective_deRhamHom_of_sup_eq_top`). That step is stated for a cover of the whole
  manifold, so it is applied to the manifold $`U \sqcup V`, whose open subsets lying over $`U`, $`V`
  and $`U \sqcap V` are diffeomorphic to them ({name}`Diffeomorph.nestedOpen`); bijectivity of the
  de Rham homomorphism is invariant under diffeomorphisms, by its naturality
  {name}`TauCeti.deRhamHom_map`.
* *Countable disjoint unions*: both cohomologies of a disjoint union of open sets are the
  products of those of the pieces ({name}`TauCeti.bijective_deRhamHom_iSup`).

Taking $`U = M` proves the theorem.

## Main results

* {forward}`TauCeti.bijective_deRhamHom`: the de Rham theorem, that the de Rham homomorphism is
  bijective in every degree.
* {forward}`TauCeti.deRhamEquiv`: the de Rham isomorphism
  $`H^k_{\mathrm{dR}}(M) \to H^k(M; \mathbb{R})` (an $`\mathbb{R}`-linear equivalence).
* {forward}`TauCeti.deRhamCohomology.bijective_integration`: integration is a bijection from de Rham
  cohomology onto the cohomology of the smooth singular cochains.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 18.14 and its proof.
* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics
  82, Springer, 1982, Theorem 8.9 and §5.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

variable {M} in
/-- The de Rham homomorphism is bijective in every degree on a nonempty convex chart domain
{lean}`U = (chartAt H x).source ∩ (extChartAt I x)⁻¹' C`, for a convex set {lean}`C` with
{lean}`C ∩ range I ⊆ (extChartAt I x).target`: the extended chart maps {lean}`U` onto the convex set
{lean}`C ∩ range I`. -/
private theorem bijective_deRhamHom_of_eq_inter_preimage_extChartAt {x : M} {C : Set E}
    {U : Opens M} [SigmaCompactSpace U] (hC : Convex ℝ C)
    (hCt : C ∩ range I ⊆ (extChartAt I x).target)
    (hU : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C) (hne : (U : Set M).Nonempty)
    (k : ℕ) : Function.Bijective (deRhamHom I U k) := by
  obtain ⟨c, hc⟩ := hne
  have himg : extChartAt I x '' (U : Set M) = C ∩ range I := by
    rw [hU, ← extChartAt_source I, image_inter_preimage, (extChartAt I x).image_source_eq_target]
    exact Subset.antisymm (fun y hy ↦ ⟨hy.2, extChartAt_target_subset_range x hy.1⟩)
      fun y hy ↦ ⟨hCt hy, hy.1⟩
  have hsub : (U : Set M) ⊆ (extChartAt I x).source := by
    rw [hU, extChartAt_source]
    exact inter_subset_left
  refine bijective_deRhamHom_of_starConvex_image_extChartAt I M hsub ⟨c, hc⟩ ?_ k
  rw [himg]
  exact (hC.inter I.convex_range).starConvex (himg ▸ mem_image_of_mem _ hc)

variable [SigmaCompactSpace M]

variable {I M} in
/-- Bijectivity of the de Rham homomorphism is invariant under diffeomorphisms: for a diffeomorphism
$`\Phi : M \simeq N`, the de Rham homomorphism of {lean}`M` is bijective in degree {lean}`k` exactly
when that of {lean}`N` is. By the naturality {name}`TauCeti.deRhamHom_map`, pulling back along
{lean}`Φ` intertwines them, and pullback along {lean}`Φ` is bijective on both de Rham and singular
cohomology. -/
private theorem _root_.Diffeomorph.bijective_deRhamHom_iff {E' H' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
    [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N] (Φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ) :
    Function.Bijective (deRhamHom I M k) ↔ Function.Bijective (deRhamHom J N k) := by
  have : CategoryTheory.IsIso (TopCat.ofHom ⟨Φ, Φ.continuous⟩ : TopCat.of M ⟶ TopCat.of N) :=
    TopCat.isIso_of_bijective_of_isClosedMap _ Φ.toHomeomorph.bijective
      Φ.toHomeomorph.isClosedMap
  -- The singular cohomology functor sends `Φ` to `TopCat.singularCohomologyMap Φ k` by
  -- definition, so this map is an isomorphism.
  have : CategoryTheory.IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
      (M := ModuleCat.of ℝ ℝ) (TopCat.ofHom ⟨Φ, Φ.continuous⟩) k) :=
    CategoryTheory.Functor.map_isIso
      (singularCohomologyFunctor (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k)
      (TopCat.ofHom ⟨Φ, Φ.continuous⟩).op
  have h : deRhamHom I M k ∘ deRhamCohomology.equivOfDiffeomorph Φ k =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨Φ, Φ.continuous⟩) k ∘ deRhamHom J N k :=
    funext fun c ↦ by
      rw [Function.comp_apply, deRhamCohomology.equivOfDiffeomorph_apply, deRhamHom_map]
      -- `deRhamHom_map` applies `ConcreteCategory.hom` where the goal applies the coercion of
      -- `ModuleCat.Hom.hom`; the two coercions of a morphism of modules agree by definition.
      rfl
  rw [← Function.Bijective.of_comp_iff _ (deRhamCohomology.equivOfDiffeomorph Φ k).bijective, h,
    Function.Bijective.of_comp_iff' (CategoryTheory.ConcreteCategory.bijective_of_isIso _)]

/-- *The Mayer–Vietoris step of the de Rham theorem for open subsets*: if the de Rham homomorphism
is bijective in every degree on open subsets {lean}`U`, {lean}`V` and $`U \sqcap V` of {lean}`M`, it
is bijective in every degree on $`U \sqcup V`. -/
private theorem bijective_deRhamHom_sup {U V : Opens M} [SigmaCompactSpace (U ⊔ V : Opens M)]
    (hU : ∀ [SigmaCompactSpace U] k, Function.Bijective (deRhamHom I U k))
    (hV : ∀ [SigmaCompactSpace V] k, Function.Bijective (deRhamHom I V k))
    (hUV : ∀ [SigmaCompactSpace (U ⊓ V : Opens M)] k,
      Function.Bijective (deRhamHom I (U ⊓ V : Opens M) k)) (k : ℕ) :
    Function.Bijective (deRhamHom I (U ⊔ V : Opens M) k) := by
  -- The open subsets of the manifold `U ⊔ V` lying over `U` and `V` cover it.
  let f : C((U ⊔ V : Opens M), M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hcov : Opens.comap f U ⊔ Opens.comap f V = ⊤ := by
    rw [← map_sup]
    exact eq_top_iff.2 fun x _ ↦ x.property
  have := Manifold.sigmaCompactSpace_opens I U
  have := Manifold.sigmaCompactSpace_opens I V
  have := Manifold.sigmaCompactSpace_opens I (U ⊓ V)
  have := Manifold.sigmaCompactSpace_opens I (Opens.comap f U)
  have := Manifold.sigmaCompactSpace_opens I (Opens.comap f V)
  have := Manifold.sigmaCompactSpace_opens I (Opens.comap f U ⊓ Opens.comap f V)
  -- Each of these open subsets, and their intersection, is diffeomorphic to the corresponding
  -- open subset of `M`.
  have hnested {A : Opens M} (hA : A ≤ U ⊔ V) [SigmaCompactSpace A]
      [SigmaCompactSpace (Opens.comap f A)] (h : ∀ k, Function.Bijective (deRhamHom I A k))
      (k : ℕ) :
      Function.Bijective (deRhamHom I (Opens.comap f A) k) :=
    ((Diffeomorph.nestedOpen (I := I) (n := ∞) hA).bijective_deRhamHom_iff k).2 (h k)
  have hinf : ∀ [SigmaCompactSpace (Opens.comap f U ⊓ Opens.comap f V : Opens _)] k,
      Function.Bijective (deRhamHom I (Opens.comap f U ⊓ Opens.comap f V : Opens _) k) := by
    rw [← map_inf]
    exact hnested (inf_le_left.trans le_sup_left) fun k ↦ hUV k
  exact bijective_deRhamHom_of_sup_eq_top I _ _ hcov (hnested le_sup_left fun k ↦ hU k)
    (hnested le_sup_right fun k ↦ hV k) (fun k ↦ hinf k) k

/-- *The de Rham theorem*: on a Hausdorff $`\sigma`-compact smooth manifold {lean}`M` modelled on a
finite-dimensional real model with corners, the de Rham homomorphism
$`H^k_{\mathrm{dR}}(M) \to H^k(M; \mathbb{R})`, integration of closed forms over smooth singular
simplices, is bijective in every degree. Boundary and corners are allowed. -/
theorem bijective_deRhamHom (k : ℕ) : Function.Bijective (deRhamHom I M k) := by
  have := I.locallyCompactSpace
  have := I.secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  -- Mayer–Vietoris induction over the open subsets of `M`.
  have key : ∀ U : Opens M, ∀ [SigmaCompactSpace U] k, Function.Bijective (deRhamHom I U k) := by
    refine mayerVietoris_induction_extChartAt I _ ?_ ?_ ?_ ?_
    · intro _ k
      have : IsEmpty (⊥ : Opens M) := ⟨fun x ↦ x.property⟩
      exact bijective_deRhamHom_of_isEmpty I _ k
    · intro x C U _ hC hCt hU hne _ k
      exact bijective_deRhamHom_of_eq_inter_preimage_extChartAt I hC hCt hU hne k
    · intro U V hU hV hUV _ k
      exact bijective_deRhamHom_sup I M hU hV hUV k
    · intro s hs h _ k
      have := fun n ↦ Manifold.sigmaCompactSpace_opens I (s n)
      exact bijective_deRhamHom_iSup I M (fun i j hij ↦ hs i j hij) k fun n ↦ h n k
  have := Manifold.sigmaCompactSpace_opens I (⊤ : Opens M)
  exact ((Diffeomorph.ofTop (I := I) (n := ∞) ⊤ rfl).bijective_deRhamHom_iff k).1 (key ⊤ k)

/-- *The de Rham isomorphism* $`H^k_{\mathrm{dR}}(M) \to H^k(M; \mathbb{R})` (an
$`\mathbb{R}`-linear equivalence) of a Hausdorff $`\sigma`-compact smooth manifold modelled on a
finite-dimensional real model with corners: the de Rham homomorphism {name}`TauCeti.deRhamHom`,
which is bijective by the de Rham theorem {name}`TauCeti.bijective_deRhamHom`. -/
def deRhamEquiv (k : ℕ) :
    deRhamCohomology I M k ≃ₗ[ℝ]
      (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k :=
  LinearEquiv.ofBijective (deRhamHom I M k) (bijective_deRhamHom I M k)

/-- The de Rham isomorphism is the de Rham homomorphism. -/
@[simp]
theorem deRhamEquiv_apply (k : ℕ) (c : deRhamCohomology I M k) :
    deRhamEquiv I M k c = deRhamHom I M k c :=
  (rfl)

/-- The de Rham isomorphism, as a linear map, is the de Rham homomorphism. -/
@[simp]
theorem coe_deRhamEquiv (k : ℕ) :
    (deRhamEquiv I M k : deRhamCohomology I M k →ₗ[ℝ] _) = deRhamHom I M k :=
  (rfl)

/-- The de Rham homomorphism inverts the inverse of the de Rham isomorphism. -/
@[simp]
theorem deRhamHom_deRhamEquiv_symm_apply (k : ℕ)
    (c : (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k) :
    deRhamHom I M k ((deRhamEquiv I M k).symm c) = c :=
  (deRhamEquiv I M k).apply_symm_apply c

/-- The inverse of the de Rham isomorphism inverts the de Rham homomorphism. -/
@[simp]
theorem deRhamEquiv_symm_deRhamHom_apply (k : ℕ) (c : deRhamCohomology I M k) :
    (deRhamEquiv I M k).symm (deRhamHom I M k c) = c :=
  (deRhamEquiv I M k).symm_apply_apply c

/-- *The de Rham theorem for smooth singular cochains*: integration of closed forms induces a
bijection {lean}`deRhamCohomology.integration I M k` from de Rham cohomology onto the cohomology of
the smooth singular cochains $`\operatorname{Hom}(C_*^\infty(M; \mathbb{R}), \mathbb{R})`. It is the
de Rham homomorphism followed by the smoothing isomorphism
{name}`TauCeti.smoothSingularCohomologyIso`. -/
theorem deRhamCohomology.bijective_integration (k : ℕ) :
    Function.Bijective (deRhamCohomology.integration I M k) := by
  have h : ⇑(deRhamCohomology.integration I M k) =
      (smoothSingularCohomologyIso I M (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k).hom ∘
        deRhamHom I M k := by
    funext c
    rw [Function.comp_apply, smoothSingularCohomologyIso_hom,
      homologyMap_cochainComplexMap_deRhamHom]
  rw [h]
  exact (CategoryTheory.ConcreteCategory.bijective_of_isIso _).comp (bijective_deRhamHom I M k)

/-- *The de Rham theorem on cochain complexes*: integration over smooth singular simplices is a
quasi-isomorphism {lean}`TauCeti.deRhamIntegration I M` from the de Rham complex to the complex of
real smooth singular cochains. -/
instance quasiIso_deRhamIntegration : QuasiIso (deRhamIntegration I M) := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap, deRhamCohomology.homologyMap_deRhamIntegration,
    CategoryTheory.ConcreteCategory.isIso_iff_bijective]
  exact deRhamCohomology.bijective_integration I M k

end TauCeti
