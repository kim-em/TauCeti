/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Restriction
import TauCeti.AlgebraicTopology.LocalCoefficient.Chart
import scripts.DocRoles

set_option doc.verso true

/-!
# The local homology system with local coefficients

Let $`M` be a Hausdorff space modelled on a finite-dimensional real normed space $`E`, that is, a
topological manifold without boundary, and let $`L` be a local coefficient system of modules on
$`M`, which need not be constant. This file assembles the local homology groups
$`H_k(M, M \setminus \{x\}; L)` into a functor out of the fundamental groupoid of $`M`,
{forward}`TauCeti.LocalCoefficientSystem.twistedLocalHomologySystem` applied to $`L`, $`E` and $`k`.
In the top degree $`k = \dim E` this is the local top-homology system $`T_L` of $`L`, with fibres
$`H_m(M, M \setminus \{x\}; L)`, whose sections are the local data of fundamental classes with
coefficients in $`L`.

As for constant coefficients ({name}`TauCeti.localHomologySystem`), the transport is determined by
compact convex sets of charts. Let $`\varphi : M \to E` be an open partial homeomorphism and let
$`K \subseteq \operatorname{target}(\varphi)` be compact. For every $`x` with $`\varphi x \in K`
such that $`K` is star-convex about $`\varphi x`, the restriction
$`H_k(M, M \setminus \varphi^{-1}(K); L) \to H_k(M, M \setminus \{x\}; L)` is an isomorphism
({forward}`TauCeti.LocalCoefficientSystem.isIso_twistedHomologyComplRestriction_symm_image`). If
$`K` is convex, the transport along a path inside $`\varphi^{-1}(K)` is the unique map compatible
with these restrictions at its two endpoints
({forward (full := TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport)}`twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport`),
and this property together with compatibility with composition characterizes the transport
({forward}`TauCeti.LocalCoefficientSystem.eq_twistedLocalHomologyTransport`). In particular it does
not depend on the chosen charts and sets.

For a constant system with fibre $`N`, the identification of twisted homology with constant
coefficients and ordinary singular homology carries the twisted transport to the transport of local
homology with coefficients in $`N`
({forward (full := TauCeti.LocalCoefficientSystem.twistedLocalHomologyTransport_comp_twistedHomologyConstantIso_hom)}`twistedLocalHomologyTransport_comp_twistedHomologyConstantIso_hom`),
so it is a natural isomorphism from this system to the local homology system with coefficients in
$`N` ({forward}`TauCeti.LocalCoefficientSystem.twistedLocalHomologySystemConstantIso`).

## The proofs

A thickening $`V` of $`K` in $`\operatorname{target}(\varphi)` is still star-convex about
$`\varphi x` ({name (scope := "TauCeti.Analysis.Convex.Parallel")}`StarConvex.thickening`), so
straight lines to $`\varphi x` contract the part $`U` of the source of $`\varphi` lying over $`V`
onto $`x` ({name}`OpenPartialHomeomorph.starConvexHomotopy`), and the restriction of $`L` to $`U` is
the constant system with fibre $`L_x`
({name}`TauCeti.LocalCoefficientSystem.pullbackIsoConstantOfHomotopy`); this is
{name}`TauCeti.LocalCoefficientSystem.exists_iso_constant_of_isCompact`. Relative homology modulo
the complement of a set only sees the coefficients near its closure
({name}`TopPair.twistedHomologyComplIsoOfRestrictIso`), and these identifications commute with
restriction, so the restriction for $`L` is the restriction for the constant system $`L_x`. That is
ordinary restriction of local homology with coefficients in $`L_x`, which is an isomorphism
({name}`TauCeti.isIso_localHomologyRestriction_symm_image`). The functor is then the transport
{name}`TauCeti.chartTransport` of the presheaf of local homology groups.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.3, the local homology groups $`H_n(M | x)` and the
  comparison through $`H_n(M | B)` for balls $`B` in charts, and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology

universe u' u

namespace TauCeti.LocalCoefficientSystem

variable {M : Type u} [TopologicalSpace M] [T2Space M] {R : Type u'} [Ring R]
  (L : LocalCoefficientSystem R (TopCat.of M))

section Chart

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *Twisted local homology is constant along a compact star-convex set in a chart.* If
{lean}`K ⊆ φ.target` is compact and star-convex about {lean}`φ x`, then for every local coefficient
system {lean}`L` the restriction
$`H_k(M, M \setminus \varphi^{-1}(K); L) \to H_k(M, M \setminus \{x\}; L)` is an isomorphism.
-/
theorem isIso_twistedHomologyComplRestriction_symm_image (φ : OpenPartialHomeomorph M E)
    {K : Set E} {x : M} (hK : StarConvex ℝ (φ x) K) (hKc : IsCompact K) (hKφ : K ⊆ φ.target)
    (hx : x ∈ φ.source) (hxK : φ x ∈ K) (k : ℕ) :
    IsIso (L.twistedHomologyComplRestriction
      (singleton_subset_iff.2 ⟨φ x, hxK, φ.left_inv hx⟩ : {x} ⊆ φ.symm '' K) k) := by
  have hxS : ({x} : Set M) ⊆ φ.symm '' K := singleton_subset_iff.2 ⟨φ x, hxK, φ.left_inv hx⟩
  -- Near `φ.symm '' K`, `L` is identified with a constant system with some fibre `N`.
  obtain ⟨U, hU, hKU, N, ⟨e⟩⟩ := exists_iso_constant_of_isCompact L φ hK hKc hKφ hxK
  -- So the restriction for `L` is the restriction of local homology with coefficients in `N`.
  have hc := twistedHomologyComplRestriction_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU hKU hxS e k
  have hcon := twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom
    (X := TopCat.of M) N hxS k
  have hfac := (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hc).trans <|
    (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) hcon
  have hsing := isIso_localHomologyRestriction_symm_image N φ hK hKc hKφ hx hxK k
  rw [localHomologyRestriction_def] at hsing
  have hcomp : IsIso (L.twistedHomologyComplRestriction hxS k ≫
      (TopPair.twistedHomologyComplIsoOfRestrictIso hU ((closure_mono hxS).trans hKU) e k).hom ≫
        ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N k).hom) := by
    rw [hfac]
    exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' (Iso.isIso_hom _) hsing)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
    (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom _)) hcomp

/-- *Twisted local homology is constant along compact convex sets of charts*, in the sense of
{name}`TauCeti.IsChartConstant`. -/
theorem isChartConstant_twistedLocalHomologyFunctor (k : ℕ) :
    IsChartConstant E (L.twistedLocalHomologyFunctor k) :=
  fun φ _ hK hKc hKφ _ hx hxK ↦
    L.isIso_twistedHomologyComplRestriction_symm_image φ (hK.starConvex hxK) hKc hKφ hx hxK k

variable [FiniteDimensional ℝ E] [ChartedSpace E M]

variable (E) in
/-- The transport $`H_k(M, M \setminus \{x\}; L) \to H_k(M, M \setminus \{y\}; L)` of local homology
with coefficients in {lean}`L` along a path class from {lean}`x` to {lean}`y`, for a Hausdorff space
{lean}`M` modelled on a finite-dimensional real normed space {lean}`E`: the transport
{name}`TauCeti.chartTransportMap` of the presheaf
{name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyFunctor`. Along a path inside a compact
convex set of a chart it is described by
{forward}`twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport`. -/
def twistedLocalHomologyTransport (k : ℕ) {x y : FundamentalGroupoid (TopCat.of M)} (f : x ⟶ y) :
    L.twistedLocalHomology {x.as} k ⟶ L.twistedLocalHomology {y.as} k :=
  chartTransportMap (M := TopCat.of M) E (L.twistedLocalHomologyFunctor k)
    (L.isChartConstant_twistedLocalHomologyFunctor k) f

variable (E) in
@[simp]
theorem twistedLocalHomologyTransport_id (k : ℕ) (x : FundamentalGroupoid (TopCat.of M)) :
    L.twistedLocalHomologyTransport E k (𝟙 x) = 𝟙 _ :=
  chartTransportMap_id (L.isChartConstant_twistedLocalHomologyFunctor k) x

variable (E) in
@[simp]
theorem twistedLocalHomologyTransport_comp (k : ℕ) {x y z : FundamentalGroupoid (TopCat.of M)}
    (f : x ⟶ y) (g : y ⟶ z) :
    L.twistedLocalHomologyTransport E k (f ≫ g) =
      L.twistedLocalHomologyTransport E k f ≫ L.twistedLocalHomologyTransport E k g :=
  chartTransportMap_comp (L.isChartConstant_twistedLocalHomologyFunctor k) f g

variable (E) in
/-- *The local homology system with local coefficients.* For a Hausdorff space {lean}`M` modelled on
a finite-dimensional real normed space {lean}`E` and a local coefficient system {lean}`L` on
{lean}`M`, the local homology groups $`H_k(M, M \setminus \{x\}; L)` form a functor out of the
fundamental groupoid of {lean}`M`, with the transport maps
{name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyTransport`. For $`k = \dim E` it is the
local top-homology system of {lean}`L`. -/
@[expose, simps]
def twistedLocalHomologySystem (k : ℕ) : FundamentalGroupoid (TopCat.of M) ⥤ ModuleCat.{u} R where
  obj x := L.twistedLocalHomology {x.as} k
  map f := L.twistedLocalHomologyTransport E k f
  map_id := L.twistedLocalHomologyTransport_id E k
  map_comp := L.twistedLocalHomologyTransport_comp E k

/-- *Transport of twisted local homology along a path in a chart.* Let {lean}`K ⊆ φ.target` be
compact and convex, and let {lean}`γ` be a path from {lean}`x` to {lean}`y` inside
{lean}`φ.symm '' K`. Then the transport along {lean}`γ` is compatible with the restrictions
$`H_k(M, M \setminus \varphi^{-1}(K); L) \to H_k(M, M \setminus \{x\}; L)` and
$`H_k(M, M \setminus \varphi^{-1}(K); L) \to H_k(M, M \setminus \{y\}; L)`. Since the first of these
is an isomorphism
({name}`TauCeti.LocalCoefficientSystem.isIso_twistedHomologyComplRestriction_symm_image`), this
determines the transport. -/
@[reassoc, elementwise]
theorem twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport
    (φ : OpenPartialHomeomorph M E) {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) {x y : M} (γ : Path x y) (hγ : ∀ t, γ t ∈ φ.symm '' K) (k : ℕ) :
    L.twistedHomologyComplRestriction (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
        L.twistedLocalHomologyTransport E k
          (Path.Homotopic.Quotient.mk γ :
            FundamentalGroupoid.mk (X := TopCat.of M) x ⟶ FundamentalGroupoid.mk y) =
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k :=
  map_comp_chartTransportMap (M := TopCat.of M)
    (L.isChartConstant_twistedLocalHomologyFunctor k) φ hK hKc hKφ γ hγ

/-- *Uniqueness of the transport.* A family of maps
$`H_k(M, M \setminus \{x\}; L) \to H_k(M, M \setminus \{y\}; L)` indexed by path classes from
{lean}`x` to {lean}`y`, compatible with composition and satisfying the conclusion of
{name}`twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport` along paths inside
compact convex sets of charts, is the transport
{name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyTransport`. -/
theorem eq_twistedLocalHomologyTransport (k : ℕ)
    (t : ∀ {x y : FundamentalGroupoid (TopCat.of M)}, (x ⟶ y) →
      (L.twistedLocalHomology {x.as} k ⟶ L.twistedLocalHomology {y.as} k))
    (ht : ∀ {x y z : FundamentalGroupoid (TopCat.of M)} (f : x ⟶ y) (g : y ⟶ z),
      t (f ≫ g) = t f ≫ t g)
    (hchart : ∀ (φ : OpenPartialHomeomorph M E) {K : Set E}, Convex ℝ K → IsCompact K →
      K ⊆ φ.target → ∀ {x y : M} (γ : Path x y) (hγ : ∀ s, γ s ∈ φ.symm '' K),
        L.twistedHomologyComplRestriction (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
            t (Path.Homotopic.Quotient.mk γ :
              FundamentalGroupoid.mk (X := TopCat.of M) x ⟶ FundamentalGroupoid.mk y) =
          L.twistedHomologyComplRestriction (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k)
    {x y : FundamentalGroupoid (TopCat.of M)} (f : x ⟶ y) :
    t f = L.twistedLocalHomologyTransport E k f :=
  eq_chartTransportMap (M := TopCat.of M) (L.isChartConstant_twistedLocalHomologyFunctor k) t ht
    hchart f

/-- *Restrictions of a global class are parallel.* The restrictions
$`H_k(M, M \setminus M; L) \to H_k(M, M \setminus \{x\}; L)` to the points of {lean}`M` are
compatible with the transport of twisted local homology along every path class, in every degree. -/
@[reassoc (attr := simp)]
theorem twistedHomologyComplRestriction_univ_comp_twistedLocalHomologyTransport (k : ℕ)
    {x y : FundamentalGroupoid (TopCat.of M)} (f : x ⟶ y) :
    L.twistedHomologyComplRestriction (subset_univ {x.as}) k ≫
        L.twistedLocalHomologyTransport E k f =
      L.twistedHomologyComplRestriction (subset_univ {y.as}) k :=
  map_univ_comp_chartTransportMap (M := TopCat.of M)
    (L.isChartConstant_twistedLocalHomologyFunctor k) f

/-- The identification of twisted local homology with constant coefficients {lean}`N` and ordinary
local homology with coefficients in {lean}`N`, stated with the local homology types. -/
private def twistedLocalHomologyConstantIso (N : ModuleCat.{u} R) (S : Set M) (k : ℕ) :
    ((constantFunctor (TopCat.of M)).obj N).twistedLocalHomology S k ≅ localHomology N S k :=
  (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N k

omit [T2Space M] in
private lemma twistedHomologyComplRestriction_comp_twistedLocalHomologyConstantIso_hom
    (N : ModuleCat.{u} R) {S T : Set M} (h : S ⊆ T) (k : ℕ) :
    ((constantFunctor (TopCat.of M)).obj N).twistedHomologyComplRestriction h k ≫
        (twistedLocalHomologyConstantIso N S k).hom =
      (twistedLocalHomologyConstantIso N T k).hom ≫ localHomologyRestriction N h k := by
  rw [localHomologyRestriction_def]
  exact twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom
    (X := TopCat.of M) N h k

/-- *For constant coefficients, the twisted transport is the transport of local homology.* For the
constant system with fibre {lean}`N`, the identifications of twisted and ordinary local homology
({name}`TopPair.twistedHomologyConstantIso`) carry the transport of twisted local homology along a
path class to the transport {name}`TauCeti.localHomologyTransport` of local homology with
coefficients in {lean}`N`. -/
@[reassoc]
theorem twistedLocalHomologyTransport_comp_twistedHomologyConstantIso_hom (N : ModuleCat.{u} R)
    (k : ℕ) {x y : FundamentalGroupoid (TopCat.of M)} (f : x ⟶ y) :
    ((constantFunctor (TopCat.of M)).obj N).twistedLocalHomologyTransport E k f ≫
        ((TopPair.ofSubset ({y.as}ᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N k).hom =
      ((TopPair.ofSubset ({x.as}ᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N k).hom ≫
        localHomologyTransport N M E k f := by
  -- Conjugating the twisted transport by the identifications gives a family of maps which
  -- satisfies the characterization of the transport of local homology.
  have h := eq_localHomologyTransport (E := E) N k
    (fun {x y} f ↦ (twistedLocalHomologyConstantIso N {x.as} k).inv ≫
      ((constantFunctor (TopCat.of M)).obj N).twistedLocalHomologyTransport E k f ≫
        (twistedLocalHomologyConstantIso N {y.as} k).hom)
    (fun f g ↦ by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact congrArg (_ ≫ ·) ((congrArg (· ≫ _)
        (twistedLocalHomologyTransport_comp _ E k f g)).trans (Category.assoc _ _ _)))
    (fun φ K hK hKc hKφ x y γ hγ ↦ by
      rw [(Iso.eq_inv_comp _).2
          (twistedHomologyComplRestriction_comp_twistedLocalHomologyConstantIso_hom
            N (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k).symm,
        (Iso.eq_inv_comp _).2
          (twistedHomologyComplRestriction_comp_twistedLocalHomologyConstantIso_hom
            N (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k).symm]
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport_assoc _ φ hK hKc hKφ γ
          hγ])
    f
  rw [← h]
  exact (Iso.hom_inv_id_assoc _ _).symm

variable (E) in
/-- *For constant coefficients, the twisted local homology system is the local homology system.* For
the constant system with fibre {lean}`N`, the identifications
$`H_k(M, M \setminus \{x\}; N) \cong H_k(M, M \setminus \{x\}; N)` of twisted and ordinary local
homology ({name}`TopPair.twistedHomologyConstantIso`) form a natural isomorphism from
{name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologySystem` to
{name}`TauCeti.localHomologySystem`. -/
def twistedLocalHomologySystemConstantIso (N : ModuleCat.{u} R) (k : ℕ) :
    ((constantFunctor (TopCat.of M)).obj N).twistedLocalHomologySystem E k ≅
      localHomologySystem N M E k :=
  NatIso.ofComponents (fun x ↦ twistedLocalHomologyConstantIso N {x.as} k)
    fun f ↦ twistedLocalHomologyTransport_comp_twistedHomologyConstantIso_hom N k f

@[simp]
lemma twistedLocalHomologySystemConstantIso_hom_app (N : ModuleCat.{u} R) (k : ℕ)
    (x : FundamentalGroupoid (TopCat.of M)) :
    (twistedLocalHomologySystemConstantIso (M := M) E N k).hom.app x =
      ((TopPair.ofSubset ({x.as}ᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N k).hom :=
  (rfl)

@[simp]
lemma twistedLocalHomologySystemConstantIso_inv_app (N : ModuleCat.{u} R) (k : ℕ)
    (x : FundamentalGroupoid (TopCat.of M)) :
    (twistedLocalHomologySystemConstantIso (M := M) E N k).inv.app x =
      ((TopPair.ofSubset ({x.as}ᶜ : Set (TopCat.of M))).twistedHomologyConstantIso N k).inv :=
  (rfl)

end Chart

end TauCeti.LocalCoefficientSystem
