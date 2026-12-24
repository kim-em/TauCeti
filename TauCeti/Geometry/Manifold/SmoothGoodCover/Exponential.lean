/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Cech
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Circle
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.ConstantExponential
public import TauCeti.Geometry.Manifold.SmoothGoodCover.ConstantSheaf
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Topology.Sheaves.SheafCondition.Sites
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential sequences on the Čech complexes of a smooth good cover

Let $`C` be a smooth good cover of a manifold $`M` ({name}`TauCeti.SmoothGoodCover`) and $`p > 0`.
This file shows that the two exponential sequences of sheaves of abelian groups on $`M`,

* the smooth sequence
  $`0 \to \mathbb{Z}_M \to C^{\infty}(-, \mathbb{R}) \to C^{\infty}(-, \mathbb{R}/p\mathbb{Z}) \to 0`
  ({name}`TauCeti.smoothSheafAddCommGroup.exponentialShortComplex`), and
* the sequence $`0 \to \mathbb{Z} \to \mathbb{R} \to \mathbb{R}/p\mathbb{Z} \to 0` of constant
  sheaves ({name}`CategoryTheory.Sheaf.constantAddCircleShortComplex`),

stay short exact on the native Čech complexes $`\check{C}(C, -)` of $`C`
({name}`CategoryTheory.cechComplexFunctor` applied to the cover's open sets
{name}`TauCeti.SmoothGoodCover.openSet`), in every degree and on every ordered tuple of indices,
repetitions allowed. Writing $`H^n(C; F)` for the degree $`n` cohomology of the Čech
complex $`\check{C}(C, F)`, their connecting maps

$`\delta_{\mathrm{sm}} : H^n(C; C^{\infty}(-, \mathbb{R}/p\mathbb{Z})) \to H^{n+1}(C; \mathbb{Z}_M)`
and $`\delta_{\mathrm{const}} : H^n(C; \mathbb{R}/p\mathbb{Z}) \to H^{n+1}(C; \mathbb{Z})`,

are Mathlib's connecting maps {name}`CategoryTheory.ShortComplex.ShortExact.δ` of short exact
sequences of cochain complexes, so they are computed by lifting cochains: a cocycle $`g` is lifted
degreewise to a cochain $`f`, its alternating Čech coboundary $`\delta f` comes from a cochain $`c`
of the left term, and $`\delta [g] = [c]` (Mathlib's
{name (scope := "Mathlib.Algebra.Homology.ConcreteCategory")}`CategoryTheory.ShortComplex.ShortExact.δ_apply`).

*Local lifts.* The Čech factor of a tuple $`i` is the group of sections over the intersection
$`\operatorname{openSet}(i(0)) \cap \cdots \cap \operatorname{openSet}(i(n))`, which is either empty
or smoothly contractible, hence simply connected
({name}`TauCeti.SmoothGoodCover.simplyConnectedSpace_pi_openSet`).

* On a simply connected open set every smooth function with values in $`\mathbb{R}/p\mathbb{Z}` has
  a smooth logarithm ({name}`TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_surjective`), so the
  smooth sequence is surjective on every Čech factor
  ({forward}`TauCeti.SmoothGoodCover.coeAddCircle_app_pi_surjective`). A smooth circle-valued
  function on an arbitrary open set need not have a logarithm, for instance $`z \mapsto z` on the
  circle, and the intersections of a good cover are what make the lift global on each factor.
* On a connected open set every section of a constant sheaf is constant, and a constant in
  $`\mathbb{R}/p\mathbb{Z}` lifts to a constant in $`\mathbb{R}`, so the constant sequence is
  surjective on every Čech factor as well
  ({name}`TauCeti.SmoothGoodCover.constantSheaf_map_hom_app_pi_surjective`).

Over an empty intersection every factor is zero. Together with the left exactness of sections of
sheaves ({name}`CategoryTheory.Sheaf.shortExact_map_sheafSections_of_surjective`), this gives the
short exactness of both sequences on every Čech factor, hence of the sequences of Čech complexes
({name}`TauCeti.CategoryTheory.shortExact_map_cechComplexFunctor`).

*The comparison.* Including constant functions into smooth functions maps the constant sequence to
the smooth one ({name}`TauCeti.smoothSheafAddCommGroup.constantAddCircleToExponential`), with the
identity of $`\mathbb{Z}` read through $`\mathbb{Z}_M`. By naturality of connecting maps, in every
degree $`n`,

$`\delta_{\mathrm{sm}} \circ H^n(j) = H^{n+1}(\mathbb{Z} \cong \mathbb{Z}_M) \circ \delta_{\mathrm{const}} : H^n(C; \mathbb{R}/p\mathbb{Z}) \to H^{n+1}(C; \mathbb{Z}_M)`

({forward}`TauCeti.SmoothGoodCover.δ_cechComplex_exponentialShortComplex_naturality`), where $`j` is
the inclusion of the constant sheaf $`\mathbb{R}/p\mathbb{Z}` into the smooth functions. The map
$`H^n(j)` need not be an isomorphism. This is the fixed-cover form of
{name}`TauCeti.smoothSheafAddCommGroup.δ_exponentialShortComplex_map_ofConstantSheaf` for sheaf
cohomology. In degree one, $`\delta_{\mathrm{sm}}` sends the class of the circle-valued transition
cocycle of a principal circle bundle trivialized over $`C` to the integral class through which its
first Chern class is read off.

*The positive degrees.* On a Hausdorff, $`\sigma`-compact finite-dimensional manifold the Čech
complex of $`C^{\infty}(-, \mathbb{R})` has no cohomology in positive degrees
({name}`TauCeti.smoothSheafAddCommGroup.isZero_homology_cechComplex_succ`), so
$`\delta_{\mathrm{sm}}` is an epimorphism in every degree
({forward}`TauCeti.SmoothGoodCover.epi_δ_cechComplex_exponentialShortComplex`) and an isomorphism
$`H^n(C; C^{\infty}(-, \mathbb{R}/p\mathbb{Z})) \cong H^{n+1}(C; \mathbb{Z}_M)` for $`n \ge 1`
({forward}`TauCeti.SmoothGoodCover.isIso_δ_cechComplex_exponentialShortComplex`). This is the
fixed-cover form of {name}`TauCeti.smoothSheafAddCommGroup.exponentialδAddEquiv`.

*Values in the circle.* Transported along the isomorphism
$`C^{\infty}(-, \mathbb{R}/p\mathbb{Z}) \cong C^{\infty}(-, \operatorname{Circle})` induced by
$`[t] \mapsto \exp(2\pi i t / p)`
({name}`TauCeti.smoothSheafAddCommGroup.exponentialShortComplexIsoCircle`), the same holds for the
sequence
$`0 \to \mathbb{Z}_M \to C^{\infty}(-, \mathbb{R}) \to C^{\infty}(-, \operatorname{Circle}) \to 0`,
whose third term carries the transition functions of principal circle bundles: it is short exact on
the Čech complexes of $`C`
({forward}`TauCeti.SmoothGoodCover.shortExact_cechComplex_circleExponentialShortComplex`), and its
connecting map is an isomorphism
$`H^n(C; C^{\infty}(-, \operatorname{Circle})) \cong H^{n+1}(C; \mathbb{Z}_M)` for $`n \ge 1`
({forward}`TauCeti.SmoothGoodCover.isIso_δ_cechComplex_circleExponentialShortComplex`).

## Main results

* {forward}`TauCeti.SmoothGoodCover.shortExact_cechComplex_exponentialShortComplex` and
  {forward}`TauCeti.SmoothGoodCover.shortExact_cechComplex_constantAddCircleShortComplex`: the
  smooth and the constant exponential sequences are short exact on the Čech complexes of $`C`.
* {forward}`TauCeti.SmoothGoodCover.δ_cechComplex_exponentialShortComplex_naturality`: the square
  $`\delta_{\mathrm{sm}} \circ H^n(j) = \delta_{\mathrm{const}}` on the Čech cohomology of $`C`.
* {forward}`TauCeti.SmoothGoodCover.epi_δ_cechComplex_exponentialShortComplex` and
  {forward}`TauCeti.SmoothGoodCover.isIso_δ_cechComplex_exponentialShortComplex`:
  $`\delta_{\mathrm{sm}}` is onto in every degree and an isomorphism in positive degrees.
* {forward}`TauCeti.SmoothGoodCover.shortExact_cechComplex_circleExponentialShortComplex` and
  {forward}`TauCeti.SmoothGoodCover.isIso_δ_cechComplex_circleExponentialShortComplex`: the same for
  the exponential sequence with values in {name}`Circle`.

## References

* Liviu I. Nicolaescu, _Lectures on the Geometry of Manifolds_, third edition, World Scientific,
  2021, Theorem 7.5.28 (naturality of connecting maps) and Remark 8.2.2 (the smooth exponential
  sequence and its Čech connecting map).
* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Springer GTM 82 (1982), §5 and
  §10 (Čech cohomology of good covers).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothGoodCover

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] (C : SmoothGoodCover IM (M := M))

variable (p : ℝ) [Fact (0 < p)]

/-- *Smooth logarithms on the tuple intersections of a smooth good cover.* Over every finite
intersection of members of a smooth good cover, every smooth function with values in
$`\mathbb{R}/p\mathbb{Z}` is the class of a smooth real function. -/
theorem coeAddCircle_app_pi_surjective {n : ℕ} (i : Fin (n + 1) → C.Index) :
    Function.Surjective ((smoothSheafAddCommGroup.coeAddCircle IM M p).hom.app
      (op (∏ᶜ fun j ↦ C.openSet (i j) : Opens (TopCat.of M)))) :=
  TopCat.Sheaf.surjective_app_of_nonempty_imp _ fun hW ↦
    have := C.simplyConnectedSpace_pi_openSet i hW
    smoothSheafAddCommGroup.coeAddCircle_app_surjective

/-- *The smooth exponential sequence on the Čech complexes of a smooth good cover.* The sequence
$`0 \to \check{C}(C; \mathbb{Z}_M) \to \check{C}(C; C^{\infty}(-, \mathbb{R})) \to \check{C}(C; C^{\infty}(-, \mathbb{R}/p\mathbb{Z})) \to 0`
of Čech complexes is short exact. -/
theorem shortExact_cechComplex_exponentialShortComplex :
    (((smoothSheafAddCommGroup.exponentialShortComplex IM M p).map
      (sheafToPresheaf _ _)).map
        (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet)).ShortExact :=
  CategoryTheory.shortExact_map_cechComplexFunctor _ _ fun _ i ↦
    Sheaf.shortExact_map_sheafSections_of_surjective
      (smoothSheafAddCommGroup.exponentialShortComplex_shortExact IM M p) _
      (C.coeAddCircle_app_pi_surjective p i)

/-- *The constant exponential sequence on the Čech complexes of a smooth good cover.* The sequence
$`0 \to \check{C}(C; \mathbb{Z}) \to \check{C}(C; \mathbb{R}) \to \check{C}(C; \mathbb{R}/p\mathbb{Z}) \to 0`
of Čech complexes of constant sheaves is short exact. -/
theorem shortExact_cechComplex_constantAddCircleShortComplex :
    (((Sheaf.constantAddCircleShortComplex (Opens.grothendieckTopology (TopCat.of M)) p).map
      (sheafToPresheaf _ _)).map
        (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet)).ShortExact :=
  CategoryTheory.shortExact_map_cechComplexFunctor _ _ fun _ i ↦
    Sheaf.shortExact_map_sheafSections_of_surjective
      (Sheaf.constantAddCircleShortComplex_shortExact _ (Fact.out : 0 < p).ne') _
      (C.constantSheaf_map_hom_app_pi_surjective (QuotientAddGroup.mk'_surjective _) i)

/-- *The circle-valued exponential sequence on the Čech complexes of a smooth good cover.* The
sequence
$`0 \to \check{C}(C; \mathbb{Z}_M) \to \check{C}(C; C^{\infty}(-, \mathbb{R})) \to \check{C}(C; C^{\infty}(-, \operatorname{Circle})) \to 0`
of Čech complexes, with second map $`f \mapsto \exp(2\pi i f / p)`, is short exact. -/
theorem shortExact_cechComplex_circleExponentialShortComplex :
    (((smoothSheafAddCommGroup.circleExponentialShortComplex IM M p).map
      (sheafToPresheaf _ _)).map
        (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet)).ShortExact :=
  ShortComplex.shortExact_of_iso
    ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).mapShortComplex.mapIso
      ((sheafToPresheaf _ _).mapShortComplex.mapIso
        (smoothSheafAddCommGroup.exponentialShortComplexIsoCircle IM M p)))
    (C.shortExact_cechComplex_exponentialShortComplex p)

/-- *The Čech connecting maps of the constant and smooth exponential sequences agree.* On the Čech
cohomology of a smooth good cover {lean}`C`, in every degree {lean}`n`, the smooth exponential
connecting map
$`\delta_{\mathrm{sm}} : H^n(C; C^{\infty}(-, \mathbb{R}/p\mathbb{Z})) \to H^{n+1}(C; \mathbb{Z}_M)`
after the map induced by the inclusion $`j` of constant into smooth functions is the
constant-coefficient connecting map
$`\delta_{\mathrm{const}} : H^n(C; \mathbb{R}/p\mathbb{Z}) \to H^{n+1}(C; \mathbb{Z})` read in
$`H^{n+1}(C; \mathbb{Z}_M)`: $`\delta_{\mathrm{sm}} \circ H^n(j) = \delta_{\mathrm{const}}`. -/
@[reassoc]
theorem δ_cechComplex_exponentialShortComplex_naturality (n : ℕ) :
    HomologicalComplex.homologyMap
        ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).map
          (smoothSheafAddCommGroup.ofConstantSheaf IM 𝓘(ℝ) M (AddCircle p)).hom) n ≫
      (C.shortExact_cechComplex_exponentialShortComplex p).δ n (n + 1) rfl =
    (C.shortExact_cechComplex_constantAddCircleShortComplex p).δ n (n + 1) rfl ≫
      HomologicalComplex.homologyMap
        ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).map
          (TopCat.constantSheafIsoLocallyConstant (TopCat.of M) ℤ).hom.hom) (n + 1) :=
  (HomologicalComplex.HomologySequence.δ_naturality
    ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).mapShortComplex.map
      ((sheafToPresheaf _ _).mapShortComplex.map
        (smoothSheafAddCommGroup.constantAddCircleToExponential IM M p)))
    (C.shortExact_cechComplex_constantAddCircleShortComplex p)
    (C.shortExact_cechComplex_exponentialShortComplex p) n (n + 1) rfl).symm

section Acyclic

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- *The smooth exponential connecting map is onto on the Čech cohomology of a good cover.* On a
Hausdorff, $`\sigma`-compact finite-dimensional manifold, for every smooth good cover {lean}`C` and
every {lean}`n`, the connecting map
$`\delta_{\mathrm{sm}} : H^n(C; C^{\infty}(-, \mathbb{R}/p\mathbb{Z})) \to H^{n+1}(C; \mathbb{Z}_M)`
is an epimorphism, since the Čech cohomology $`H^{n+1}(C; C^{\infty}(-, \mathbb{R}))` vanishes. -/
theorem epi_δ_cechComplex_exponentialShortComplex (n : ℕ) :
    Epi ((C.shortExact_cechComplex_exponentialShortComplex p).δ n (n + 1) rfl) :=
  (C.shortExact_cechComplex_exponentialShortComplex p).epi_δ _ _ _
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover n)

/-- *The smooth exponential connecting map is an isomorphism in positive degrees on the Čech
cohomology of a good cover.* On a Hausdorff, $`\sigma`-compact finite-dimensional manifold, for
every smooth good cover {lean}`C` and every $`n \ge 1`, the connecting map
$`\delta_{\mathrm{sm}} : H^n(C; C^{\infty}(-, \mathbb{R}/p\mathbb{Z})) \to H^{n+1}(C; \mathbb{Z}_M)`
is an isomorphism, since the Čech cohomology of $`C^{\infty}(-, \mathbb{R})` vanishes in positive
degrees. For $`n = 1` it identifies $`H^1(C; C^{\infty}(-, \mathbb{R}/p\mathbb{Z}))`, the group of
classes of smooth circle-valued Čech $`1`-cocycles on {lean}`C`, with $`H^2(C; \mathbb{Z}_M)`. -/
theorem isIso_δ_cechComplex_exponentialShortComplex {n : ℕ} (hn : 0 < n) :
    IsIso ((C.shortExact_cechComplex_exponentialShortComplex p).δ n (n + 1) rfl) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (C.shortExact_cechComplex_exponentialShortComplex p).isIso_δ _ _ _
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover m)
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover (m + 1))

/-- *The connecting map of the circle-valued exponential sequence is an isomorphism in positive
degrees on the Čech cohomology of a good cover.* On a Hausdorff, $`\sigma`-compact
finite-dimensional manifold, for every smooth good cover {lean}`C` and every $`n \ge 1`, the
connecting map $`H^n(C; C^{\infty}(-, \operatorname{Circle})) \to H^{n+1}(C; \mathbb{Z}_M)` of
$`0 \to \mathbb{Z}_M \to C^{\infty}(-, \mathbb{R}) \to C^{\infty}(-, \operatorname{Circle}) \to 0`,
with second map $`f \mapsto \exp(2\pi i f / p)`, is an isomorphism. For $`n = 1` it identifies the
classes of smooth circle-valued Čech $`1`-cocycles on {lean}`C` with $`H^2(C; \mathbb{Z}_M)`. -/
theorem isIso_δ_cechComplex_circleExponentialShortComplex {n : ℕ} (hn : 0 < n) :
    IsIso ((C.shortExact_cechComplex_circleExponentialShortComplex p).δ n (n + 1) rfl) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (C.shortExact_cechComplex_circleExponentialShortComplex p).isIso_δ _ _ _
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover m)
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover (m + 1))

end Acyclic

end SmoothGoodCover

end TauCeti
