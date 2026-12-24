/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.RiemannSurface
public import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Pseudoholomorphic
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# A closed curve factors through a somewhere injective curve

Let $`S` be a compact connected Hausdorff Riemann surface, $`N` a Hausdorff manifold with a smooth
almost complex structure $`J`, and $`u : S \to N` a nonconstant pseudoholomorphic map of class
$`C^1`, with the finite preimage $`B = u^{-1}(u(\operatorname{Crit}(u)))` of its critical values. In
McDuff–Salamon's construction of the simple curve underlying $`u` (Proposition 2.5.1), $`u` factors
as $`u = v \circ \pi` through the quotient map $`\pi : S \to S / \Gamma` by the closure $`\Gamma` of
the coincident-branch relation, a finite holomorphic map onto the compact connected Riemann surface
$`S / \Gamma` ({name}`TauCeti.CoincidentBranchQuotient.finiteHolomorphicMap`), with a smooth
pseudoholomorphic curve $`v : S / \Gamma \to N`
({name}`TauCeti.CoincidentBranchQuotient.contMDiff_curve`,
{name}`TauCeti.CoincidentBranchQuotient.isPseudoholomorphic_curve`). This file shows that $`v` is
somewhere injective ({forward}`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_curve`): it has
a point $`q` at which $`dv` is injective and with $`v^{-1}(v(q)) = \{q\}`. So every nonconstant
closed pseudoholomorphic curve factors through a finite holomorphic map onto a compact connected
Riemann surface followed by a somewhere injective curve
({forward}`TauCeti.exists_isSomewhereInjective_comp_finiteHolomorphicMap`), whatever the genus of
$`S`. The sphere case,
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Sphere")}`TauCeti.exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere`
in {module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Sphere`, is derived from
it.

*Degree one.* $`u` is somewhere injective exactly when $`\pi` is injective
({forward}`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_mk_injective`), exactly when
$`\pi` has degree one
({forward}`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_degree_mk_eq_one`). A somewhere
injective map factors only through covers of degree one
({name}`TauCeti.IsSomewhereInjective.degree_eq_one`), and a cover of degree one is a biholomorphism.
Conversely, if $`\pi` is injective, the coincident branches of $`u` at a point off $`B`, which form
the fibre of $`\pi` through it, reduce to the point itself, so $`u` has an injective point
({name}`TauCeti.isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one`).

*The counting argument.* Let $`u = w \circ \chi \circ \varphi` for finite holomorphic maps
$`\varphi : S \to Q` and $`\chi : Q \to R` of connected Riemann surfaces, where the fibres of
$`\varphi` contain the coincident branches of $`u` at the points off $`B`. At unramified points, two
points with the same image under $`\chi \circ \varphi` carry coincident branches of $`u`
({name}`TauCeti.RiemannSurface.germFactorsThrough_comp_iff`), so they have the same image under
$`\varphi`. A generic fibre of $`\chi \circ \varphi`, with $`\deg \chi \cdot \deg \varphi` points,
then lies in one fibre of $`\varphi`, with at most $`\deg \varphi` points, so $`\deg \chi = 1`
({forward}`TauCeti.degree_eq_one_of_eq_comp_comp`).

*The proof.* The curve $`v` is itself a nonconstant $`C^1` pseudoholomorphic map from a compact
connected Hausdorff Riemann surface, so it is somewhere injective exactly when its own quotient map
$`\pi_v : S / \Gamma \to (S / \Gamma) / \Gamma_v` has degree one
({forward}`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_degree_mk_eq_one`). Now
$`u = w \circ \pi_v \circ \pi` for the curve $`w` of $`v`, and the fibres of $`\pi` contain the
coincident branches of $`u` at the points off $`B`, since these are related by $`\Gamma`. A generic
fibre of $`\pi_v \circ \pi` therefore lies in a fibre of $`\pi`, which forces $`\deg \pi_v = 1`
({forward}`TauCeti.degree_eq_one_of_eq_comp_comp`).

As a consequence, $`u` is somewhere injective exactly when every factorization $`u = v' \circ \pi'`
through a finite holomorphic map $`\pi'` onto a connected Riemann surface has $`\deg \pi' = 1`
({forward}`TauCeti.isSomewhereInjective_iff_forall_degree_eq_one`): such a map is a simple curve.

## Main results

* {forward}`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_iff_degree_mk_eq_one`: $`u` is
  somewhere injective exactly when $`\pi` has degree one.
* {forward}`TauCeti.degree_eq_one_of_eq_comp_comp`: a factor through a cover whose fibres contain
  the coincident branches of $`u` is no multiple cover.
* {forward}`TauCeti.CoincidentBranchQuotient.isSomewhereInjective_curve`: the curve $`v` on
  $`S / \Gamma` with $`u = v \circ \pi` is somewhere injective.
* {forward}`TauCeti.exists_isSomewhereInjective_comp_finiteHolomorphicMap`: $`u` factors as
  $`v \circ \pi` through a finite holomorphic map $`\pi` onto a compact connected Riemann surface,
  whose fibres are the classes of $`\Gamma` and whose degree is the number of coincident branches at
  a point off $`B`, and a smooth pseudoholomorphic somewhere injective $`v`.
* {forward}`TauCeti.isSomewhereInjective_iff_forall_degree_eq_one`: $`u` is somewhere injective
  exactly when it factors through no finite holomorphic map of degree greater than one.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
* C. Wendl, _Lectures on holomorphic curves in symplectic and contact geometry_,
  arXiv:1011.1690, Definition 4.5 and Proposition 4.3.
-/

public section

open Function Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe w

namespace TauCeti

open SmoothAlmostComplexStructure CoincidentBranchQuotient RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N}
  {S Q R : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] [TopologicalSpace Q] [ChartedSpace ℂ Q]
  [IsManifold 𝓘(ℂ) 1 Q] [T2Space Q] [PreconnectedSpace Q] [TopologicalSpace R]
  [ChartedSpace ℂ R] [IsManifold 𝓘(ℂ) 1 R] [T2Space R] [PreconnectedSpace R] {u : S → N}

omit [T2Space N] in
/-- *A factor through the coincident-branch classes is no multiple cover.* Let {lean}`u` be a
nonconstant $`C^1` pseudoholomorphic map from a compact connected Riemann surface {lean}`S`, with
the preimage $`B = u^{-1}(u(\operatorname{Crit}(u)))` of its critical values, and let
$`u = w \circ \chi \circ \varphi` for finite holomorphic maps $`\varphi : S \to Q` and
$`\chi : Q \to R` of connected Riemann surfaces, where the fibres of {lean}`φ` contain the
coincident branches of {lean}`u` at the points off $`B`. Then {lean}`χ` has degree one: a generic
fibre of $`\chi \circ \varphi` lies in a fibre of {lean}`φ`, so
$`\deg \chi \cdot \deg \varphi \le \deg \varphi`. -/
theorem degree_eq_one_of_eq_comp_comp (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {φ : FiniteHolomorphicMap S Q} {χ : FiniteHolomorphicMap Q R} {w : R → N}
    (huw : u = w ∘ χ ∘ φ)
    (hφ : ∀ z ∉ criticalValuePreimage I u, ∀ ζ, GermFactorsThrough u z u ζ → φ z = φ ζ) :
    degree χ = 1 := by
  set F := χ.comp φ
  have huF : u = w ∘ F := by rw [huw, FiniteHolomorphicMap.coe_comp]
  -- A value `y` of `F` off the branch values of `F` and off `F(B)`.
  have hfin : (F.branchValues ∪ F '' criticalValuePreimage I u).Finite :=
    F.finite_branchValues.union ((finite_criticalValuePreimage hu hJu hne).image F)
  have : Nonempty R := let ⟨x₁, _, _⟩ := hne; ⟨F x₁⟩
  have : Infinite R := infinite_of_nontrivial_model (E := ℂ)
  obtain ⟨y, hy⟩ := hfin.infinite_compl.nonempty
  rw [mem_compl_iff, mem_union, not_or] at hy
  obtain ⟨z₀, rfl⟩ := F.surjective y
  have hunr := (F.notMem_branchValues_iff (F z₀)).1 hy.1
  -- The fibre of `F` through `z₀` lies in the fibre of `φ` through `z₀`: at its points, which
  -- are unramified for `F`, the branches of `u = w ∘ F` coincide.
  have hsub : F ⁻¹' {F z₀} ⊆ φ ⁻¹' {φ z₀} := fun z hz ↦ by
    rw [mem_preimage, mem_singleton_iff] at hz ⊢
    refine hφ z (fun hB ↦ hy.2 ⟨z, hB, hz⟩) z₀ ?_
    rw [huF]
    refine (germFactorsThrough_comp_iff (.of_forall fun x ↦ F.holomorphic x)
      (.of_forall fun x ↦ F.holomorphic x) (hunr z₀ rfl) (hunr z hz)).2 ?_
    rw [hz]
    exact .refl w _
  have hF : (F ⁻¹' {F z₀}).ncard = degree F := by
    rw [Set.ncard_eq_toFinset_card _ (F.finite_fiber _)]
    exact (F.card_fiber_eq_degree_iff _).2 hy.1
  have hφle : (φ ⁻¹' {φ z₀}).ncard ≤ degree φ := by
    rw [Set.ncard_eq_toFinset_card _ (φ.finite_fiber _)]
    exact φ.card_fiber_le_degree _
  have hle := (Set.ncard_le_ncard hsub (φ.finite_fiber _)).trans hφle
  have := φ.compactSpace_codomain
  rw [hF, degree_comp] at hle
  have := degree_pos χ
  have := degree_pos φ
  nlinarith

end TauCeti

namespace TauCeti.CoincidentBranchQuotient

open SmoothAlmostComplexStructure RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N}
  {S : Type w} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] {u : S → N}

/-! ### Somewhere injectivity and the degree of $`\pi` -/

/-- *A somewhere injective curve has a quotient map of degree one.* -/
private theorem degree_mk_eq_one_of_isSomewhereInjective (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (h : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) :
    letI := chartedSpace hu hJu hne
    degree (mk I u) = 1 := by
  -- `S` is nonempty since `u` takes two values, so it is connected.
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (hJu.contMDiff_two hu) hJu hne
  have hcomp : curve I hu.continuous ∘ finiteHolomorphicMap hu hJu hne = u := by
    rw [coe_finiteHolomorphicMap, curve_comp_mk]
  have hd := IsSomewhereInjective.degree_eq_one (by rwa [hcomp])
    (by rw [hcomp]; exact hu)
  rwa [coe_finiteHolomorphicMap] at hd

/-- *A quotient map of degree one is injective.* -/
private theorem mk_injective_of_degree_mk_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (h : letI := chartedSpace hu hJu hne; degree (mk I u) = 1) :
    Injective (mk I u) := by
  -- `S` is nonempty since `u` takes two values, so it is connected.
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have := t2Space (hJu.contMDiff_two hu) hJu hne
  have hinj := (degree_eq_one_iff_injective (finiteHolomorphicMap hu hJu hne)).1 <| by
    rwa [coe_finiteHolomorphicMap]
  rwa [coe_finiteHolomorphicMap] at hinj

/-- *A curve with an injective quotient map is somewhere injective*: the coincident branches of
{lean}`u` at a point off $`B`, which form the fibre of $`\pi` through it, reduce to the point
itself. -/
private theorem isSomewhereInjective_of_mk_injective (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (h : Injective (mk I u)) : IsSomewhereInjective 𝓘(ℝ, ℂ) I u := by
  -- `S` is nonempty since `u` takes two values, so it is connected.
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  have hu₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 u :=
    hJu.contMDiff_two hu
  refine (isSomewhereInjective_iff_forall_ncard_setOf_germFactorsThrough_eq_one hu₂ hJu hne).2
    fun z hz ↦ ?_
  rw [← preimage_mk_singleton_mk_of_notMem hu₂ hJu hne hz, ← image_singleton, h.preimage_image,
    ncard_singleton]

/-- *A closed curve is somewhere injective exactly when its quotient map is injective.* A
nonconstant $`C^1` pseudoholomorphic map {lean}`u` from a compact connected Hausdorff Riemann
surface into a Hausdorff almost complex manifold has an injective point if and only if the quotient
map $`\pi : S \to S / \Gamma` by the closure of its coincident-branch relation is injective. -/
theorem isSomewhereInjective_iff_mk_injective (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    IsSomewhereInjective 𝓘(ℝ, ℂ) I u ↔ Injective (mk I u) :=
  ⟨fun h ↦ mk_injective_of_degree_mk_eq_one hu hJu hne
      (degree_mk_eq_one_of_isSomewhereInjective hu hJu hne h),
    isSomewhereInjective_of_mk_injective hu hJu hne⟩

/-- *A closed curve is somewhere injective exactly when its quotient map has degree one.* A
nonconstant $`C^1` pseudoholomorphic map {lean}`u` from a compact connected Hausdorff Riemann
surface into a Hausdorff almost complex manifold has an injective point if and only if the quotient
map $`\pi : S \to S / \Gamma` by the closure of its coincident-branch relation, a finite holomorphic
map for the atlas of branch charts {name}`TauCeti.CoincidentBranchQuotient.chartedSpace`, has degree
one. -/
theorem isSomewhereInjective_iff_degree_mk_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    IsSomewhereInjective 𝓘(ℝ, ℂ) I u ↔ degree (mk I u) = 1 :=
  ⟨degree_mk_eq_one_of_isSomewhereInjective hu hJu hne, fun h ↦
    isSomewhereInjective_of_mk_injective hu hJu hne (mk_injective_of_degree_mk_eq_one hu hJu hne h)⟩

/-! ### The curve on the quotient -/

/-- *The curve underlying a closed curve is somewhere injective.* Let {lean}`u` be a nonconstant
$`C^1` pseudoholomorphic map from a compact connected Hausdorff Riemann surface {lean}`S` into a
Hausdorff almost complex manifold. Then the curve $`v : S / \Gamma \to N` with $`u = v \circ \pi`,
on the Riemann surface $`S / \Gamma` with the atlas of branch charts
{name}`TauCeti.CoincidentBranchQuotient.chartedSpace`, has an injective point. -/
theorem isSomewhereInjective_curve (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    IsSomewhereInjective 𝓘(ℝ, ℂ) I (curve I hu.continuous) := by
  -- `S` is nonempty since `u` takes two values, so it is connected.
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  have hu₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 u :=
    hJu.contMDiff_two hu
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  have := t2Space hu₂ hJu hne
  set v := curve I hu.continuous
  have hv : ContMDiff 𝓘(ℝ, ℂ) I 1 v :=
    (contMDiff_curve hu hJu hne).of_le (WithTop.coe_le_coe.2 le_top)
  have hJv := isPseudoholomorphic_curve hu hJu hne
  have hnev : ∃ q₁ q₂, v q₁ ≠ v q₂ := by
    obtain ⟨x₁, x₂, h⟩ := hne
    exact ⟨mk I u x₁, mk I u x₂, by simpa only [v, curve_mk] using h⟩
  rw [isSomewhereInjective_iff_degree_mk_eq_one hv hJv hnev]
  let := chartedSpace hv hJv hnev
  have := isManifold hv hJv hnev 1
  have := t2Space (hJv.contMDiff_two hv) hJv hnev
  rw [← coe_finiteHolomorphicMap hv hJv hnev]
  refine degree_eq_one_of_eq_comp_comp hu hJu hne (φ := finiteHolomorphicMap hu hJu hne)
    (w := curve I hv.continuous) ?_ fun z hz ζ hzζ ↦ ?_
  · ext z
    simp only [comp_apply, coe_finiteHolomorphicMap, curve_mk, v]
  · rw [coe_finiteHolomorphicMap]
    exact (mk_eq_mk_iff hu₂ hJu hne).2 (mem_coincidentBranchClosure_of_germFactorsThrough hz hzζ)

end TauCeti.CoincidentBranchQuotient

namespace TauCeti

open SmoothAlmostComplexStructure CoincidentBranchQuotient RiemannSurface

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N}
  {S : Type w} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] {u : S → N}

/-- *A closed curve factors through a somewhere injective curve.* Let {lean}`u` be a nonconstant
$`C^1` pseudoholomorphic map from a compact connected Hausdorff Riemann surface {lean}`S` into a
Hausdorff almost complex manifold, with the preimage $`B = u^{-1}(u(\operatorname{Crit}(u)))` of its
critical values. Then $`u = v \circ \pi` for a finite holomorphic map $`\pi : S \to S_0` onto a
compact connected Hausdorff Riemann surface $`S_0` and a smooth pseudoholomorphic somewhere
injective $`v : S_0 \to N`, where

* two points have the same image under $`\pi` exactly when they are related by the closure $`\Gamma`
  of the coincident-branch relation of {lean}`u`;
* the local multiplicity of $`\pi` at $`z` is the local multiplicity $`e_z` of the coincident-branch
  relation ({name}`TauCeti.coincidentBranchMultiplicity`);
* the degree of $`\pi` is the number of points whose branch the branch of {lean}`u` at a point
  $`z \notin B` factors holomorphically through.

The surface $`S_0` is the quotient $`S / \Gamma` with its atlas of branch charts. -/
theorem exists_isSomewhereInjective_comp_finiteHolomorphicMap (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ (S₀ : Type w) (_ : TopologicalSpace S₀) (_ : ChartedSpace ℂ S₀) (_ : IsManifold 𝓘(ℂ) ∞ S₀)
      (_ : CompactSpace S₀) (_ : ConnectedSpace S₀) (_ : T2Space S₀)
      (π : FiniteHolomorphicMap S S₀) (v : S₀ → N),
      u = v ∘ π ∧ ContMDiff 𝓘(ℝ, ℂ) I ∞ v ∧ IsPseudoholomorphic (ofComplexManifold ℂ S₀) J v ∧
      IsSomewhereInjective 𝓘(ℝ, ℂ) I v ∧
      (∀ z ζ, π z = π ζ ↔ (z, ζ) ∈ coincidentBranchClosure I u) ∧
      (∀ z, localMultiplicity π z = coincidentBranchMultiplicity I u z) ∧
      ∀ z ∉ criticalValuePreimage I u, degree π = {ζ | GermFactorsThrough u z u ζ}.ncard := by
  have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
  have hu₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 u :=
    hJu.contMDiff_two hu
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  have := t2Space hu₂ hJu hne
  refine ⟨CoincidentBranchQuotient I u, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, finiteHolomorphicMap hu hJu hne, curve I hu.continuous, ?_,
    contMDiff_curve hu hJu hne, isPseudoholomorphic_curve hu hJu hne,
    isSomewhereInjective_curve hu hJu hne, fun z ζ ↦ ?_, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [coe_finiteHolomorphicMap, curve_comp_mk]
  · rw [coe_finiteHolomorphicMap]
    exact mk_eq_mk_iff hu₂ hJu hne
  · rw [coe_finiteHolomorphicMap]
    exact localMultiplicity_mk hu hJu hne z
  · rw [coe_finiteHolomorphicMap]
    exact degree_mk_eq_ncard_setOf_germFactorsThrough hu hJu hne hz

/-- *A closed curve is somewhere injective exactly when it is simple*: a nonconstant $`C^1`
pseudoholomorphic map {lean}`u` from a compact connected Hausdorff Riemann surface {lean}`S` into a
Hausdorff almost complex manifold has an injective point if and only if every factorization
$`u = v \circ \pi` through a finite holomorphic map $`\pi` onto a connected Hausdorff Riemann
surface has $`\deg \pi = 1`. The cover $`\pi` is taken in the universe of {lean}`S`, which contains
the quotient $`S / \Gamma`. -/
theorem isSomewhereInjective_iff_forall_degree_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    IsSomewhereInjective 𝓘(ℝ, ℂ) I u ↔
      ∀ (Q : Type w) [TopologicalSpace Q] [ChartedSpace ℂ Q] [IsManifold 𝓘(ℂ) 1 Q] [T2Space Q]
        [PreconnectedSpace Q] (π : FiniteHolomorphicMap S Q) (v : Q → N), u = v ∘ π →
          degree π = 1 := by
  refine ⟨fun h Q _ _ _ _ _ π v huv ↦ ?_, fun h ↦ ?_⟩
  · subst huv
    exact h.degree_eq_one hu
  · let := chartedSpace hu hJu hne
    have := isManifold hu hJu hne 1
    have := t2Space (hJu.contMDiff_two hu) hJu hne
    have : ConnectedSpace S := { toNonempty := ⟨hne.choose⟩ }
    rw [isSomewhereInjective_iff_degree_mk_eq_one hu hJu hne,
      ← coe_finiteHolomorphicMap hu hJu hne]
    refine h _ (finiteHolomorphicMap hu hJu hne) (curve I hu.continuous) ?_
    rw [coe_finiteHolomorphicMap, curve_comp_mk]

end TauCeti
