/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov
import scripts.DocRoles

set_option doc.verso true

/-!
# Local Hölder regularity of distributions on manifolds

Let $`V \to M` be a smooth real vector bundle over a smooth manifold modelled on a
finite-dimensional real inner product space $`E`, and let $`T` be a real continuous linear
functional on the bundle tests {name}`TauCeti.BundleTest` of $`I`, $`F` and $`V`, for instance a
distributional section of a bundle ({name}`TauCeti.BundleDistribution`). In a smooth chart $`c` with
smooth inverse and a bundle frame $`t` over its source, the component of $`T` along $`v : F`
({name}`Bundle.Trivialization.chartComponent`) is the complex distribution
$`\psi \mapsto T (\psi \cdot v)` on the chart target.

The functional $`T` is *$`C^{k,\alpha}` near $`x`*
({forward}`TauCeti.BundleTest.IsLocallyCkHolderAt`) when, in some such chart at $`x` and frame, all
its components are $`C^{k,\alpha}` functions near $`c(x)`
({name}`Distribution.IsLocallyCkHolderAt`). For $`0 < \alpha < 1` neither the chart nor the frame
matters: $`T` is $`C^{k,\alpha}` near $`x` exactly when its components are $`C^{k,\alpha}` near
$`c(x)` in any chart $`c` at $`x` and any frame
({forward}`TauCeti.BundleTest.isLocallyCkHolderAt_iff`). This is because, for such $`\alpha`, being
$`C^{k,\alpha}` near a point is being $`B^{k+\alpha}_{\infty,\infty}` near it, on $`E`
({name}`Distribution.isLocallyMemBesovAt_iff_isLocallyCkHolderAt`) and therefore also on $`M`
({forward}`TauCeti.BundleTest.isLocallyCkHolderAt_iff_isLocallyMemBesovAt`). This is the form in
which the local Schauder theorems on bundles conclude.

This is the case $`P = C^{k,\alpha}` of the construction of local regularity on bundles from a
notion $`P` of local regularity on $`E` ({name}`TauCeti.BundleTest.IsLocallyAt`), invariant for
$`0 < \alpha < 1` ({name}`Distribution.isInvariantLocalRegularity_isLocallyCkHolderAt`).

## Main declarations

* {forward}`TauCeti.BundleTest.IsLocallyCkHolderAt`: the functional $`T` is $`C^{k,\alpha}` near a
  point of $`M`, and {forward}`TauCeti.BundleTest.isLocallyCkHolderAt_iff`, its characterization in
  every chart and frame for $`0 < \alpha < 1`.
* {forward}`TauCeti.BundleTest.isLocallyCkHolderAt_iff_isLocallyMemBesovAt`: for $`0 < \alpha < 1`,
  being $`C^{k,\alpha}` near $`x` is being in the local Hölder–Zygmund space
  $`\mathcal{C}^{k+\alpha} = B^{k+\alpha}_{\infty,\infty}` near $`x`.
* {forward}`TauCeti.BundleTest.isOpen_setOf_isLocallyCkHolderAt`: the points near which $`T` is
  $`C^{k,\alpha}` form an open set, with the rules for sums, differences, negatives, real multiples
  and lowering the regularity.
* {forward}`TauCeti.BundleTest.isLocallyCkHolderAt_of_notMem_singularSupport`: on a manifold without
  boundary, a functional smooth near $`x` is $`C^{k,\alpha}` near $`x` for every $`k` and
  $`0 < \alpha < 1`.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund spaces and the Hölder spaces).
* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §3.2.2 (function spaces on
  manifolds, defined chart by chart).
-/

public section

noncomputable section

open Set TopologicalSpace Distribution
open scoped Manifold ContDiff Distributions CompactConvergenceCLM ENNReal NNReal

namespace TauCeti.BundleTest

open Bundle

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-- A real functional {lean}`T` on bundle tests is *$`C^{k,\alpha}` near {lean}`x`* if, in some
smooth chart $`c` at {lean}`x` with smooth inverse and some frame $`t` over its source, the
component $`\psi \mapsto T (\psi \cdot v)` of the local representative of {lean}`T` along every
$`v : F` is a $`C^{k,\alpha}` function near $`c(x)` ({name}`TauCeti.BundleTest.IsLocallyAt` for
{name}`Distribution.IsLocallyCkHolderAt`). For $`0 < \alpha < 1`, the chart and the frame do not
matter ({forward}`TauCeti.BundleTest.isLocallyCkHolderAt_iff`), and the notion is local membership
in the Hölder–Zygmund space $`\mathcal{C}^{k+\alpha}`
({forward}`TauCeti.BundleTest.isLocallyCkHolderAt_iff_isLocallyMemBesovAt`).

The notion is meant for a boundaryless model {lean}`I`, where such charts exist at every point. At a
boundary point of a manifold with boundary there is no chart into {lean}`E`, and {lean}`T` is never
$`C^{k,\alpha}` there. -/
def IsLocallyCkHolderAt (k : ℕ) (α : ℝ≥0) (T : BundleTest I F V →L_c[ℝ] ℝ) (x : M) : Prop :=
  IsLocallyAt (fun _ S y ↦ S.IsLocallyCkHolderAt k α y) T x

variable {k : ℕ} {α : ℝ≥0} {T T' : BundleTest I F V →L_c[ℝ] ℝ} {x : M}

/-- Being $`C^{k,\alpha}` near {lean}`x` is {name}`TauCeti.BundleTest.IsLocallyAt` for
{name}`Distribution.IsLocallyCkHolderAt`, for every {lean}`α`. -/
theorem isLocallyCkHolderAt_def :
    IsLocallyCkHolderAt k α T x ↔ IsLocallyAt (fun _ S y ↦ S.IsLocallyCkHolderAt k α y) T x :=
  Iff.rfl

/-- *Local Hölder regularity in any chart and frame.* For $`0 < \alpha < 1`, a smooth chart
{lean}`c` at {lean}`x` with smooth inverse and a frame {lean}`t` over its source, {lean}`T` is
$`C^{k,\alpha}` near {lean}`x` exactly when every component of its local representative in $`(t, c)`
is a $`C^{k,\alpha}` function near {lean}`c x`. -/
theorem isLocallyCkHolderAt_iff (hα0 : 0 < α) (hα1 : α < 1) (T : BundleTest I F V →L_c[ℝ] ℝ)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hct : c.source ⊆ t.baseSet) (hx : x ∈ c.source) :
    IsLocallyCkHolderAt k α T x ↔
      ∀ v, (t.chartComponent c hc hct T v).IsLocallyCkHolderAt k α (c x) :=
  isLocallyAt_iff (isInvariantLocalRegularity_isLocallyCkHolderAt k hα0 hα1) T hc hcs hct hx

/-- *Local Hölder regularity is local Hölder–Zygmund regularity.* For $`0 < \alpha < 1`, a
functional on bundle tests is $`C^{k,\alpha}` near {lean}`x` exactly when it is
$`B^{k+\alpha}_{\infty,\infty}` near {lean}`x`, that is locally in the Hölder–Zygmund space
$`\mathcal{C}^{k+\alpha}`, for the Littlewood–Paley partition of any bump function {lean}`φ`. -/
theorem isLocallyCkHolderAt_iff_isLocallyMemBesovAt (φ : ContDiffBump (0 : E)) (hα0 : 0 < α)
    (hα1 : α < 1) : IsLocallyCkHolderAt k α T x ↔ IsLocallyMemBesovAt φ (k + α) ∞ ∞ T x :=
  ⟨fun h ↦ isLocallyMemBesovAt_def.2 <| IsLocallyAt.mono h fun _ _ _ h ↦
      (isLocallyMemBesovAt_iff_isLocallyCkHolderAt φ hα0 hα1).2 h,
    fun h ↦ IsLocallyAt.mono (isLocallyMemBesovAt_def.1 h) fun _ _ _ h ↦
      (isLocallyMemBesovAt_iff_isLocallyCkHolderAt φ hα0 hα1).1 h⟩

/-- *Monotonicity.* Being $`C^{k,\alpha}` near {lean}`x` implies being $`C^{j,\beta}` near {lean}`x`
for $`j \le k`, $`\beta \le \alpha` and $`\beta \le 1`. -/
theorem IsLocallyCkHolderAt.mono (h : IsLocallyCkHolderAt k α T x) {j : ℕ} {β : ℝ≥0} (hj : j ≤ k)
    (hβ : β ≤ α) (hβ1 : β ≤ 1) : IsLocallyCkHolderAt j β T x :=
  IsLocallyAt.mono h fun _ _ _ h ↦ h.mono hj hβ hβ1

variable (k α T) in
/-- The points near which {lean}`T` is $`C^{k,\alpha}` form an open set. -/
theorem isOpen_setOf_isLocallyCkHolderAt : IsOpen {x : M | IsLocallyCkHolderAt k α T x} :=
  isOpen_setOf_isLocallyAt (isLocalRegularity_isLocallyCkHolderAt k α) T

/-- A real multiple of a functional $`C^{k,\alpha}` near {lean}`x` is $`C^{k,\alpha}` near
{lean}`x`. -/
theorem IsLocallyCkHolderAt.smul (h : IsLocallyCkHolderAt k α T x) (a : ℝ) :
    IsLocallyCkHolderAt k α (a • T) x :=
  IsLocallyAt.smul (isLocalRegularity_isLocallyCkHolderAt k α) h a

/-- The negative of a functional $`C^{k,\alpha}` near {lean}`x` is $`C^{k,\alpha}` near {lean}`x`.
-/
theorem IsLocallyCkHolderAt.neg (h : IsLocallyCkHolderAt k α T x) :
    IsLocallyCkHolderAt k α (-T) x :=
  IsLocallyAt.neg (isLocalRegularity_isLocallyCkHolderAt k α) h

/-- A nonzero real multiple of {lean}`T` is $`C^{k,\alpha}` near {lean}`x` exactly when {lean}`T`
is. -/
theorem isLocallyCkHolderAt_smul_iff {a : ℝ} (ha : a ≠ 0) :
    IsLocallyCkHolderAt k α (a • T) x ↔ IsLocallyCkHolderAt k α T x :=
  isLocallyAt_smul_iff (isLocalRegularity_isLocallyCkHolderAt k α) ha

/-- The negative of {lean}`T` is $`C^{k,\alpha}` near {lean}`x` exactly when {lean}`T` is. -/
@[simp]
theorem isLocallyCkHolderAt_neg_iff :
    IsLocallyCkHolderAt k α (-T) x ↔ IsLocallyCkHolderAt k α T x :=
  isLocallyAt_neg_iff (isLocalRegularity_isLocallyCkHolderAt k α)

/-- For $`0 < \alpha < 1`, a sum of functionals $`C^{k,\alpha}` near {lean}`x` is $`C^{k,\alpha}`
near {lean}`x`. -/
theorem IsLocallyCkHolderAt.add (hα0 : 0 < α) (hα1 : α < 1) (h : IsLocallyCkHolderAt k α T x)
    (h' : IsLocallyCkHolderAt k α T' x) : IsLocallyCkHolderAt k α (T + T') x :=
  IsLocallyAt.add (isInvariantLocalRegularity_isLocallyCkHolderAt k hα0 hα1) h h'

/-- For $`0 < \alpha < 1`, a difference of functionals $`C^{k,\alpha}` near {lean}`x` is
$`C^{k,\alpha}` near {lean}`x`. -/
theorem IsLocallyCkHolderAt.sub (hα0 : 0 < α) (hα1 : α < 1) (h : IsLocallyCkHolderAt k α T x)
    (h' : IsLocallyCkHolderAt k α T' x) : IsLocallyCkHolderAt k α (T - T') x :=
  IsLocallyAt.sub (isInvariantLocalRegularity_isLocallyCkHolderAt k hα0 hα1) h h'

/-! ### Manifolds without boundary -/

section Boundaryless

variable [I.Boundaryless]

variable (k α) in
/-- On a manifold without boundary, the zero functional is $`C^{k,\alpha}` near every point. -/
theorem isLocallyCkHolderAt_zero (x : M) :
    IsLocallyCkHolderAt k α (0 : BundleTest I F V →L_c[ℝ] ℝ) x :=
  isLocallyAt_zero _ (isLocalRegularity_isLocallyCkHolderAt k α) x

/-- *Smooth functionals are Hölder of every order.* On a manifold without boundary, a real
functional on bundle tests that is smooth near {lean}`x`, that is {lean}`x` lies outside its
singular support, is $`C^{k,\alpha}` near {lean}`x` for every {lean}`k` and $`0 < \alpha < 1`. -/
theorem isLocallyCkHolderAt_of_notMem_singularSupport (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∉ singularSupport I T) : IsLocallyCkHolderAt k α T x :=
  (isLocallyCkHolderAt_iff_isLocallyMemBesovAt default hα0 hα1).2
    (isLocallyMemBesovAt_of_notMem_singularSupport hx)

end Boundaryless

end TauCeti.BundleTest
