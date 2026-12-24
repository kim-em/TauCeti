/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.FundamentalClass.Twisted
public import TauCeti.Geometry.Manifold.Orientation.Cover.LivesOver
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted fundamental class of the total space of a fibration

Let $`M` be a compact boundaryless smooth manifold of dimension $`n + 1`, orientable or not, with
orientation local system $`o(TM)` and orientation-twisted fundamental class
$`[M]_{\mathrm{or}} \in H_{n+1}(M; o(TM))`
({name}`TauCeti.Manifold.OrientationCover.twistedFundamentalClass`). Let $`p : M \longrightarrow B`
be a Serre fibration over a $`T_1` space with a chart of dimension $`r` at $`b`, and $`L` a local
system on $`B` whose pullback is the orientation system of $`M`, through an isomorphism
$`\eta : o(TM) \cong p^*L`. For $`L` the orientation system of a manifold base $`B`, such an $`\eta`
says that the fibres of $`p` are oriented coherently along $`B`. The class
$`\eta_*[M]_{\mathrm{or}} \in H_{n+1}(M; p^*L)` is the twisted top class of the total space, and the
twisted shriek map of the inclusion of $`b`

$`j_! : H_{n+1}(M; p^*L) \to H_{n+1}(M, M \setminus p^{-1}(b); p^*L) \cong H_k(p^{-1}(b); L_b)`,
$`k + r = n + 1`,

sends it to a generator of $`H_k(p^{-1}(b); L_b)` whenever that group is isomorphic to $`\mathbb{Z}`
({forward (full := TauCeti.Manifold.OrientationCover.span_twistedHomologyComplFiberIso_hom_twistedFundamentalClass_eq_top)}`span_twistedHomologyComplFiberIso_hom_twistedFundamentalClass_eq_top`
in the namespace {name}`TauCeti.Manifold.OrientationCover`): the twisted top class of the total
space restricts to the top class of the fibre, up to sign. This is the orientation-twisted form of
the identity $`j_![E] = [F]` of Barraud, Damian, Humilière and Oancea (Remark 2.10), which the
untwisted
{name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.FundamentalClass")}`TauCeti.IsFundamentalClass.span_singularHomologyComplFiberIso_hom_fiberLocalization_eq_top`
states for an integral fundamental class.

The input is local. The localization of $`[M]_{\mathrm{or}}` at a point $`y` of the fibre generates
the twisted local homology $`H_{n+1}(M, M \setminus \{y\}; o(TM))`
({name}`TauCeti.Manifold.OrientationCover.span_fiberLocalization_twistedFundamentalClass_eq_top`),
which is a copy of $`\mathbb{Z}`: it is the fibre of $`o(TM)` at $`y`
({name}`TauCeti.TopCat.twistedHomologyComplSingletonIso`), identified with $`\mathbb{Z}` by
evaluation at a local orientation over $`y`
({name}`TauCeti.Manifold.OrientationCover.nonempty_twistedLocalHomology_linearEquiv`). The
isomorphism $`\eta` carries both facts to the coefficients $`p\cdot L`
({name}`TopPair.twistedHomologyCoefficientIso`, {name}`ModuleCat.span_singleton_apply_eq_top_iff`),
and the general statement for pulled-back coefficients
({name}`TauCeti.LocalCoefficientSystem.span_twistedHomologyComplFiberIso_hom_fiberLocalization_eq_top`)
applies.

With the naturality of the twisted shriek map this gives Corollary 2.13 for the twisted top class:
for a map $`f : M \longrightarrow E'` over $`B` to a second Serre fibration whose restriction to the
fibres does not kill a generator of $`H_k(p^{-1}(b); L_b)`, the class
$`f_* \eta_*[M]_{\mathrm{or}} \in H_{n+1}(E'; p'^*L)` lives over the fundamental class at $`b`
({forward}`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_homologyMap_twistedFundamentalClass`).
No integral fundamental class of $`M` or of the base is used.

## Main results

* {forward (full := TauCeti.Manifold.OrientationCover.span_twistedHomologyComplFiberIso_hom_twistedFundamentalClass_eq_top)}`span_twistedHomologyComplFiberIso_hom_twistedFundamentalClass_eq_top`,
  in the namespace {name}`TauCeti.Manifold.OrientationCover`: the twisted shriek image of the
  twisted top class of the total space generates the homology of the fibre.
* {forward}`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_homologyMap_twistedFundamentalClass`:
  its image under a map of fibrations lives over the fundamental class when the restriction to the
  fibres does not kill a generator.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Remark 2.10 and Corollary 2.13).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.H, the orientation
  local system and the fundamental class of a nonorientable manifold with twisted coefficients.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Module TauCeti.LocalCoefficientSystem
open scoped Manifold

namespace TauCeti.Manifold.OrientationCover

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ}
  (hE : finrank ℝ E = n + 1) [CompactSpace M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : _root_.TopCat.{0}} [T1Space B] {p : _root_.TopCat.of M ⟶ B}
  {L : LocalCoefficientSystem.{0, 0, 0} ℤ B}
  (η : (isCoveringMap_projHom E M).signLocalSystem ℤ _
    VectorBundleOrientationCover.proj_comp_deck ≅ (pullback p.hom).obj L)
  (e : OpenPartialHomeomorph B V) {b : B} (hb : b ∈ e.source) {k : ℕ}
  (h : k + finrank ℝ V = n + 1)

omit [T1Space B] in
include hE in
/-- *The twisted local homology of {lean}`M` at a point is infinite cyclic, with coefficients pulled
back to the orientation system*: for $`\eta : o(TM) \cong p^*L` and a point {lean}`y` of {lean}`M`,
the twisted local homology $`H_{n+1}(M, M \setminus \{y\}; p^*L)` is a copy of $`\mathbb{Z}`, and
the localization of $`\eta_*[M]_{\mathrm{or}}` at {lean}`y` generates it. -/
private theorem exists_linearEquiv_and_span_fiberLocalization_eq_top (y : M) :
    ∃ _ : (TopPair.ofSubset (((id : M → M) ⁻¹' {y})ᶜ : Set (_root_.TopCat.of M))).twistedHomology
        ((pullback p.hom).obj L) (n + 1) ≃ₗ[ℤ] ℤ,
      (ℤ ∙ (((pullback p.hom).obj L).fiberLocalization id y (n + 1)).hom
        ((twistedHomologyCoefficientMap η.hom (n + 1)).hom (twistedFundamentalClass M hE))) =
        ⊤ := by
  obtain ⟨eM⟩ := nonempty_twistedLocalHomology_linearEquiv hE y
  -- The isomorphism `η` carries the coefficients `o(TM)` to `p*L`, compatibly with localization.
  refine ⟨((TopPair.ofSubset (((id : M → M) ⁻¹' {y})ᶜ : Set (_root_.TopCat.of M))
    ).twistedHomologyCoefficientIso η (n + 1)).toLinearEquiv.symm.trans eM, ?_⟩
  have hloc := congrArg (fun φ ↦ φ.hom (twistedFundamentalClass M hE))
    (twistedHomologyCoefficientMap_comp_fiberLocalization η.hom (id : M → M) y (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hloc
  rw [hloc, ← TopPair.twistedHomologyCoefficientIso_hom
    (P := TopPair.ofSubset (((id : M → M) ⁻¹' {y})ᶜ : Set (_root_.TopCat.of M))) η]
  exact (ModuleCat.span_singleton_apply_eq_top_iff _).2
    (span_fiberLocalization_twistedFundamentalClass_eq_top hE y)

omit [T2Space M] [CompactSpace M] [T1Space B] in
/-- A fibre whose homology in some degree is a copy of $`\mathbb{Z}` is nonempty, since a space with
nonzero singular homology is nonempty ({name}`TauCeti.nonempty_of_not_isZero_singularHomology`). -/
private theorem exists_apply_eq_of_linearEquiv {N : ModuleCat.{0} ℤ}
    (ψ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj N).obj
      (_root_.TopCat.of (p ⁻¹' {b})) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ) :
    ∃ y : M, p y = b := by
  obtain ⟨⟨y, hy⟩⟩ := nonempty_of_not_isZero_singularHomology fun hz ↦ zero_ne_one <|
    ψ.symm.injective ((ModuleCat.isZero_iff_subsingleton.1 hz).elim _ _)
  exact ⟨y, hy⟩

include hE in
/-- *The twisted shriek image of the twisted top class of the total space generates the homology of
the fibre* (the orientation-twisted form of $`j_![E] = [F]`, Barraud–Damian–Humilière–Oancea, Remark
2.10). Let {lean}`M` be a compact boundaryless manifold of dimension $`n + 1`,
$`p : M \longrightarrow B` a Serre fibration over a $`T_1` space with a chart {lean}`e` of dimension
$`r` at {lean}`b`, and {lean}`L` a local system on {lean}`B` with an isomorphism
$`\eta : o(TM) \cong p^*L`. If the homology $`H_k(p^{-1}(b); L_b)` of the fibre, $`k + r = n + 1`,
is isomorphic to $`\mathbb{Z}`, then the twisted shriek map
$`H_{n+1}(M; p^*L) \to H_{n+1}(M, M \setminus p^{-1}(b); p^*L) \cong H_k(p^{-1}(b); L_b)` sends
$`\eta_*[M]_{\mathrm{or}}` to a generator. -/
theorem span_twistedHomologyComplFiberIso_hom_twistedFundamentalClass_eq_top {ε : ℝ}
    (hε : ball (e b) ε ⊆ e.target) (hε₀ : 0 < ε) (hp : TopCat.serreFibrations p)
    (ψ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (L.obj (FundamentalGroupoid.mk b))).obj
      (_root_.TopCat.of (p ⁻¹' {b})) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ) :
    Submodule.span ℤ
        {(TopCat.twistedHomologyComplFiberIso L e hb hε hε₀ hp k (n + 1) h).hom.hom
          ((((pullback p.hom).obj L).fiberLocalization p b (n + 1)).hom
            ((twistedHomologyCoefficientMap η.hom (n + 1)).hom (twistedFundamentalClass M hE)))} =
      ⊤ := by
  obtain ⟨y, hy⟩ := exists_apply_eq_of_linearEquiv ψ
  obtain ⟨φ, hμ⟩ := exists_linearEquiv_and_span_fiberLocalization_eq_top hE η y
  exact span_twistedHomologyComplFiberIso_hom_fiberLocalization_eq_top e hb h hy hε hε₀ φ ψ hp hμ

include hE hb h in
/-- *The image of the twisted top class under a map of fibrations lives over the fundamental class*
(Barraud–Damian–Humilière–Oancea, Corollary 2.13, in its orientation-twisted form). Let {lean}`M` be
a compact boundaryless manifold of dimension $`n + 1`, $`p : M \longrightarrow B` and
$`p' : E' \longrightarrow B` Serre fibrations over a $`T_1` space with a chart {lean}`e` of
dimension $`r` at {lean}`b`, {lean}`L` a local system on {lean}`B` with an isomorphism
$`\eta : o(TM) \cong p^*L`, and $`f : M \longrightarrow E'` a map over {lean}`B`. Suppose that the
homology $`H_k(p^{-1}(b); L_b)` of the fibre, $`k + r = n + 1`, is isomorphic to $`\mathbb{Z}`. If
the restriction $`p^{-1}(b) \longrightarrow p'^{-1}(b)` of {lean}`f` does not kill a generator
{lean}`ν` of $`H_k(p^{-1}(b); L_b)`, then $`f_* \eta_*[M]_{\mathrm{or}} \in H_{n+1}(E'; p'^*L)`
lives over the fundamental class at {lean}`b`. -/
theorem livesOverFundamentalClass_homologyMap_twistedFundamentalClass
    {E' : _root_.TopCat.{0}} {p' : E' ⟶ B} {f : _root_.TopCat.of M ⟶ E'} (hf : f ≫ p' = p)
    (ψ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (L.obj (FundamentalGroupoid.mk b))).obj
      (_root_.TopCat.of (p ⁻¹' {b})) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ)
    (hp : TopCat.serreFibrations p) (hp' : TopCat.serreFibrations p')
    {ν : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (L.obj (FundamentalGroupoid.mk b))).obj (_root_.TopCat.of (p ⁻¹' {b})) : ModuleCat.{0} ℤ)}
    (hν : Submodule.span ℤ {ν} = ⊤)
    (hfν : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (L.obj (FundamentalGroupoid.mk b))).map (f.preimageMap hf {b})).hom ν ≠ 0) :
    ((pullback p'.hom).obj L).LivesOverFundamentalClass p' b
      ((HomologicalComplex.homologyMap (overTwistedChainComplexMap L f hf) (n + 1)).hom
        ((twistedHomologyCoefficientMap η.hom (n + 1)).hom (twistedFundamentalClass M hE))) := by
  obtain ⟨y, hy⟩ := exists_apply_eq_of_linearEquiv ψ
  obtain ⟨φ, hμ⟩ := exists_linearEquiv_and_span_fiberLocalization_eq_top hE η y
  exact livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap e hb h hy hf φ ψ hp hp' hμ
    hν hfν

end TauCeti.Manifold.OrientationCover
