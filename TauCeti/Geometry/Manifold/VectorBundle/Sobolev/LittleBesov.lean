/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local.Little
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Besov
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Algebra.Module.Submodule.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Little Besov spaces of distributions on bundle tests

Let $`V \to M` be a smooth real vector bundle with model fibre $`F`, and let $`A` be a square chart
partition of $`V` ({name}`TauCeti.SquareChartPartition`). A real functional $`T` on the bundle tests
({name}`TauCeti.BundleTest`), for instance a distributional section of a bundle whose dual density
bundle is $`V`, has finitely many localizations $`\chi_i T_{ij}`
({name}`TauCeti.SquareChartPartition.localization`), compactly supported tempered distributions on
the model space $`E`. Its Besov regularity $`B^s_{p,q}` with respect to $`A`
({name}`TauCeti.SquareChartPartition.MemBesov`) is read off these localizations.

The *little Besov space* $`b^s_{p,\infty}(E)` is the closure of the Schwartz functions in
$`B^s_{p,\infty}(E)` ({name}`TemperedDistribution.MemLittleBesov`). For $`p < \infty` it consists of
the elements of $`B^s_{p,\infty}` whose weighted Littlewood–Paley blocks $`2^{ks} \|\Delta_k u\|_p`
tend to zero; at $`p = \infty` it is the little Hölder–Zygmund space $`c^s`. This file builds the
corresponding subspace of the bundle Besov space $`B^s_{p,\infty}`, for every real $`s` and
$`1 \le p \le \infty`.

* $`T` is *$`b^s_{p,\infty}` with respect to $`A`*
  ({forward}`TauCeti.SquareChartPartition.MemLittleBesov`) when all its localizations lie in
  $`b^s_{p,\infty}(E, \mathbb{C})`. For $`p < \infty` this is the decay
  $`2^{ks} \|\Delta_k (\chi_i T_{ij})\|_p \to 0` of the weighted blocks of every localization
  ({forward}`TauCeti.SquareChartPartition.memLittleBesov_iff_tendsto`). It implies
  $`B^s_{p,\infty}`, follows from $`B^s_{p,q}` with $`q < \infty` when $`p < \infty`, and from
  $`H^s` when $`p = 2`.
* The *little Besov space* {forward}`TauCeti.SquareChartPartition.littleBesovSpace` is the real
  subspace of the Besov space $`B^s_{p,\infty}` of $`A`
  ({name}`TauCeti.SquareChartPartition.besovSpace`) whose components lie in
  $`b^s_{p,\infty}(E, \mathbb{C})`, that is, which represent functionals that are $`b^s_{p,\infty}`
  with respect to $`A`
  ({forward}`TauCeti.SquareChartPartition.mem_littleBesovSpace_iff_memLittleBesov`). It is closed
  ({forward}`TauCeti.SquareChartPartition.isClosed_littleBesovSpace`), hence a Banach space with the
  norm inherited from $`B^s_{p,\infty}`, so its inclusion ({name}`Submodule.subtypeₗᵢ`) is
  isometric. It is linearly equivalent to the subspace of $`b^s_{p,\infty}` functionals
  ({forward}`TauCeti.SquareChartPartition.littleBesovSpaceEquiv`).

*Independence of the choices.* Being $`b^s_{p,\infty}` near a point of $`M`
({forward}`TauCeti.BundleTest.IsLocallyMemLittleBesovAt`) is defined in a chart and a frame, and
does not depend on them ({forward}`TauCeti.BundleTest.isLocallyMemLittleBesovAt_iff`), since local
$`b^s_{p,\infty}` regularity on $`E` is invariant under smooth multiples and smooth changes of
variables ({name}`Distribution.isInvariantLocalRegularity_isLocallyMemLittleBesovAt`). A functional
is $`b^s_{p,\infty}` with respect to $`A` exactly when it is $`b^s_{p,\infty}` near every point
({forward}`TauCeti.SquareChartPartition.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt`), so
two square chart partitions have the same $`b^s_{p,\infty}` functionals. The isomorphism between
their Besov spaces ({name}`TauCeti.SquareChartPartition.besovSpaceCongr`) therefore restricts to an
isomorphism of Banach spaces between their little Besov spaces
({forward}`TauCeti.SquareChartPartition.littleBesovSpaceCongr`), and the pinned norms on them are
equivalent. Likewise the change of bump function
({name}`TauCeti.SquareChartPartition.besovBumpEquiv`) restricts to the little Besov spaces
({forward}`TauCeti.SquareChartPartition.littleBesovBumpEquiv`).

## References

* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §2.3.2 (the closure of the Schwartz
  functions in $`B^s_{p,\infty}`) and §3.2.2 (Besov spaces on manifolds, defined chart by chart).
* J. Bergh and J. Löfström, _Interpolation Spaces: An Introduction_, Springer, 1976,
  Theorem 3.4.2 and §6.2.
-/

public section

noncomputable section

open Bundle Set Filter Topology TopologicalSpace MeasureTheory TemperedDistribution
open scoped Manifold ContDiff Distributions CompactConvergenceCLM ENNReal

/-! ### Local little Besov regularity on bundles -/

namespace TauCeti.BundleTest

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]

/-- A real functional {lean}`T` on bundle tests is *$`b^s_{p,\infty}` near {lean}`x`*, for the
little Besov space built from the Littlewood–Paley partition of {lean}`φ`, if, in some smooth chart
$`c` at {lean}`x` with smooth inverse and some frame $`t` over its source, the component
$`\psi \mapsto T (\psi \cdot v)` of the local representative of {lean}`T` along every $`v : F` is
$`b^s_{p,\infty}` near $`c(x)` ({name}`TauCeti.BundleTest.IsLocallyAt` for
{name}`Distribution.IsLocallyMemLittleBesovAt`). The chart and the frame do not matter
({forward}`TauCeti.BundleTest.isLocallyMemLittleBesovAt_iff`).

The notion is meant for a boundaryless model {lean}`I`, where such charts exist at every point. -/
def IsLocallyMemLittleBesovAt (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : BundleTest I F V →L_c[ℝ] ℝ) (x : M) : Prop :=
  IsLocallyAt (fun _ S y ↦ S.IsLocallyMemLittleBesovAt φ s p y) T x

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {T T' : BundleTest I F V →L_c[ℝ] ℝ} {x : M}

/-- Being $`b^s_{p,\infty}` near {lean}`x` is {name}`TauCeti.BundleTest.IsLocallyAt` for
{name}`Distribution.IsLocallyMemLittleBesovAt`. -/
theorem isLocallyMemLittleBesovAt_def :
    IsLocallyMemLittleBesovAt φ s p T x ↔
      IsLocallyAt (fun _ S y ↦ S.IsLocallyMemLittleBesovAt φ s p y) T x :=
  Iff.rfl

/-- *Local little Besov regularity in any chart and frame.* For a smooth chart {lean}`c` at
{lean}`x` with smooth inverse and a frame {lean}`t` over its source, {lean}`T` is $`b^s_{p,\infty}`
near {lean}`x` exactly when every component of its local representative in $`(t, c)` is
$`b^s_{p,\infty}` near {lean}`c x`. -/
theorem isLocallyMemLittleBesovAt_iff (T : BundleTest I F V →L_c[ℝ] ℝ)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hct : c.source ⊆ t.baseSet) (hx : x ∈ c.source) :
    IsLocallyMemLittleBesovAt φ s p T x ↔
      ∀ v, (t.chartComponent c hc hct T v).IsLocallyMemLittleBesovAt φ s p (c x) :=
  isLocallyAt_iff (Distribution.isInvariantLocalRegularity_isLocallyMemLittleBesovAt φ p s) T hc hcs
    hct hx

/-- *Monotonicity.* Being $`b^s_{p,\infty}` near {lean}`x` implies being $`b^{s'}_{p,\infty}` near
{lean}`x` for $`s' \le s`. -/
theorem IsLocallyMemLittleBesovAt.mono (h : IsLocallyMemLittleBesovAt φ s p T x) {s' : ℝ}
    (hs : s' ≤ s) : IsLocallyMemLittleBesovAt φ s' p T x :=
  IsLocallyAt.mono h fun _ _ _ h ↦ h.mono hs

/-- *Independence of the bump function.* A functional $`b^s_{p,\infty}` near {lean}`x` for the
Littlewood–Paley partition of {lean}`φ` is $`b^s_{p,\infty}` near {lean}`x` for that of any other
bump function. -/
theorem IsLocallyMemLittleBesovAt.of_bump (h : IsLocallyMemLittleBesovAt φ s p T x)
    (φ' : ContDiffBump (0 : E)) : IsLocallyMemLittleBesovAt φ' s p T x :=
  IsLocallyAt.mono h fun _ _ _ h ↦ h.of_bump φ'

/-- A functional $`b^s_{p,\infty}` near {lean}`x` is $`B^s_{p,\infty}` near {lean}`x`. -/
theorem IsLocallyMemLittleBesovAt.isLocallyMemBesovAt (h : IsLocallyMemLittleBesovAt φ s p T x) :
    IsLocallyMemBesovAt φ s p ∞ T x :=
  isLocallyMemBesovAt_def.2 <| IsLocallyAt.mono h fun _ _ _ h ↦ h.isLocallyMemBesovAt

/-- For $`p < \infty`, a functional $`B^s_{p,q}` near {lean}`x` with $`q < \infty` is
$`b^s_{p,\infty}` near {lean}`x`. -/
theorem IsLocallyMemBesovAt.isLocallyMemLittleBesovAt_of_ne_top {q : ℝ≥0∞}
    (h : IsLocallyMemBesovAt φ s p q T x) (hp : p ≠ (∞ : ℝ≥0∞)) (hq : q ≠ (∞ : ℝ≥0∞)) :
    IsLocallyMemLittleBesovAt φ s p T x :=
  IsLocallyAt.mono (isLocallyMemBesovAt_def.1 h) fun _ _ _ h ↦
    h.isLocallyMemLittleBesovAt_of_ne_top hp hq

variable (φ s p T) in
/-- The points near which {lean}`T` is $`b^s_{p,\infty}` form an open set. -/
theorem isOpen_setOf_isLocallyMemLittleBesovAt :
    IsOpen {x : M | IsLocallyMemLittleBesovAt φ s p T x} :=
  isOpen_setOf_isLocallyAt (Distribution.isLocalRegularity_isLocallyMemLittleBesovAt φ p s) T

/-- A real multiple of a functional $`b^s_{p,\infty}` near {lean}`x` is $`b^s_{p,\infty}` near
{lean}`x`. -/
theorem IsLocallyMemLittleBesovAt.smul (h : IsLocallyMemLittleBesovAt φ s p T x) (a : ℝ) :
    IsLocallyMemLittleBesovAt φ s p (a • T) x :=
  IsLocallyAt.smul (Distribution.isLocalRegularity_isLocallyMemLittleBesovAt φ p s) h a

/-- The negative of a functional $`b^s_{p,\infty}` near {lean}`x` is $`b^s_{p,\infty}` near
{lean}`x`. -/
theorem IsLocallyMemLittleBesovAt.neg (h : IsLocallyMemLittleBesovAt φ s p T x) :
    IsLocallyMemLittleBesovAt φ s p (-T) x :=
  IsLocallyAt.neg (Distribution.isLocalRegularity_isLocallyMemLittleBesovAt φ p s) h

/-- A nonzero real multiple of {lean}`T` is $`b^s_{p,\infty}` near {lean}`x` exactly when {lean}`T`
is. -/
theorem isLocallyMemLittleBesovAt_smul_iff {a : ℝ} (ha : a ≠ 0) :
    IsLocallyMemLittleBesovAt φ s p (a • T) x ↔ IsLocallyMemLittleBesovAt φ s p T x :=
  isLocallyAt_smul_iff (Distribution.isLocalRegularity_isLocallyMemLittleBesovAt φ p s) ha

/-- The negative of {lean}`T` is $`b^s_{p,\infty}` near {lean}`x` exactly when {lean}`T` is. -/
@[simp]
theorem isLocallyMemLittleBesovAt_neg_iff :
    IsLocallyMemLittleBesovAt φ s p (-T) x ↔ IsLocallyMemLittleBesovAt φ s p T x :=
  isLocallyAt_neg_iff (Distribution.isLocalRegularity_isLocallyMemLittleBesovAt φ p s)

/-- A sum of functionals $`b^s_{p,\infty}` near {lean}`x` is $`b^s_{p,\infty}` near {lean}`x`. -/
theorem IsLocallyMemLittleBesovAt.add (h : IsLocallyMemLittleBesovAt φ s p T x)
    (h' : IsLocallyMemLittleBesovAt φ s p T' x) : IsLocallyMemLittleBesovAt φ s p (T + T') x :=
  IsLocallyAt.add (Distribution.isInvariantLocalRegularity_isLocallyMemLittleBesovAt φ p s) h h'

/-- A difference of functionals $`b^s_{p,\infty}` near {lean}`x` is $`b^s_{p,\infty}` near
{lean}`x`. -/
theorem IsLocallyMemLittleBesovAt.sub (h : IsLocallyMemLittleBesovAt φ s p T x)
    (h' : IsLocallyMemLittleBesovAt φ s p T' x) : IsLocallyMemLittleBesovAt φ s p (T - T') x :=
  IsLocallyAt.sub (Distribution.isInvariantLocalRegularity_isLocallyMemLittleBesovAt φ p s) h h'

variable (φ s p) in
/-- On a manifold without boundary, the zero functional is $`b^s_{p,\infty}` near every point. -/
theorem isLocallyMemLittleBesovAt_zero [I.Boundaryless] (x : M) :
    IsLocallyMemLittleBesovAt φ s p (0 : BundleTest I F V →L_c[ℝ] ℝ) x :=
  isLocallyAt_zero _ (Distribution.isLocalRegularity_isLocallyMemLittleBesovAt φ p s) x

/-- *Smooth functionals are little Besov of every order.* On a manifold without boundary, a real
functional on bundle tests that is smooth near {lean}`x`, that is {lean}`x` lies outside its
singular support, is $`b^s_{p,\infty}` near {lean}`x` for every real {lean}`s` and
$`1 \le p \le \infty`. -/
theorem isLocallyMemLittleBesovAt_of_notMem_singularSupport [I.Boundaryless]
    (hx : x ∉ singularSupport I T) : IsLocallyMemLittleBesovAt φ s p T x := by
  obtain ⟨c, hc, hcs, hct, hxc⟩ := exists_chart_source_subset_baseSet F I V (n := ∞) x
  exact (isLocallyMemLittleBesovAt_iff T hc hcs hct hxc).2 fun v ↦
    Distribution.isLocallyMemLittleBesovAt_of_notMem_singularSupport (c.map_source hxc)
      ((notMem_singularSupport_iff T hc hcs hct hxc).1 hx v)

end TauCeti.BundleTest

namespace TauCeti

namespace SquareChartPartition

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (A : SquareChartPartition ι I F V) (φ : ContDiffBump (0 : E))

/-! ### Little Besov regularity -/

section MemLittleBesov

variable (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A real functional {lean}`T` on bundle tests of {lean}`V`, for instance a distributional section
of a bundle whose dual density bundle is {lean}`V`, is *$`b^s_{p,\infty}` with respect to the square
chart partition {lean}`A`* when each of its localizations $`\chi_i T_{ij}`
({name}`TauCeti.SquareChartPartition.localization`) lies in the little Besov space
$`b^s_{p,\infty}(E, \mathbb{C})` built from the Littlewood–Paley partition of {lean}`φ`, the closure
of the Schwartz functions in $`B^s_{p,\infty}(E, \mathbb{C})`. -/
def MemLittleBesov (T : BundleTest I F V →L_c[ℝ] ℝ) : Prop :=
  ∀ i j, (A.localization i j T).MemLittleBesov φ s p

variable {A φ s p} {T : BundleTest I F V →L_c[ℝ] ℝ}

theorem memLittleBesov_iff :
    A.MemLittleBesov φ s p T ↔ ∀ i j, (A.localization i j T).MemLittleBesov φ s p :=
  Iff.rfl

theorem MemLittleBesov.localization (hT : A.MemLittleBesov φ s p T) (i : ι)
    (j : Fin (Module.finrank ℝ F)) : (A.localization i j T).MemLittleBesov φ s p :=
  hT i j

/-- *Decay of the weighted blocks.* For $`1 \le p < \infty`, a functional is $`b^s_{p,\infty}` with
respect to {lean}`A` exactly when, for each of its localizations $`\chi_i T_{ij}`, the
Littlewood–Paley blocks $`\Delta_k (\chi_i T_{ij})` are $`L^p` functions with
$`2^{ks} \|\Delta_k (\chi_i T_{ij})\|_p \to 0`. -/
theorem memLittleBesov_iff_tendsto (hp : p ≠ (∞ : ℝ≥0∞)) :
    A.MemLittleBesov φ s p T ↔ ∀ i j, ∃ f : ℕ → Lp ℂ p (volume : Measure E),
      (∀ k, littlewoodPaleyBlock ℂ φ k (A.localization i j T) = f k) ∧
        Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (s * k) * ‖f k‖) atTop (𝓝 0) :=
  forall₂_congr fun _ _ ↦ TemperedDistribution.memLittleBesov_iff_tendsto hp

/-- *$`b^s_{p,\infty} \subseteq B^s_{p,\infty}`.* A functional which is $`b^s_{p,\infty}` with
respect to {lean}`A` is $`B^s_{p,\infty}` with respect to {lean}`A`. -/
theorem MemLittleBesov.memBesov (hT : A.MemLittleBesov φ s p T) : A.MemBesov φ s p ∞ T :=
  memBesov_iff.2 fun i j ↦ (hT i j).memBesov

/-- *$`B^s_{p,q} \subseteq b^s_{p,\infty}` for $`p, q < \infty`.* -/
theorem MemBesov.memLittleBesov_of_ne_top {q : ℝ≥0∞} (hT : A.MemBesov φ s p q T)
    (hp : p ≠ (∞ : ℝ≥0∞)) (hq : q ≠ (∞ : ℝ≥0∞)) : A.MemLittleBesov φ s p T :=
  fun i j ↦ (hT.localization i j).memLittleBesov_of_ne_top hp hq

/-- *$`H^s \subseteq b^s_{2,\infty}`.* A functional which is $`H^s` with respect to {lean}`A` is
$`b^s_{2,\infty}` with respect to {lean}`A`. -/
theorem MemSobolev.memLittleBesov (hT : A.MemSobolev s T) (φ : ContDiffBump (0 : E)) :
    A.MemLittleBesov φ s 2 T :=
  fun i j ↦ (hT.localization i j).memLittleBesov ENNReal.ofNat_ne_top φ

/-- *Monotonicity.* $`b^s_{p,\infty} \subseteq b^{s'}_{p,\infty}` for $`s' \le s`. -/
theorem MemLittleBesov.mono {s' : ℝ} (hT : A.MemLittleBesov φ s p T) (hs : s' ≤ s) :
    A.MemLittleBesov φ s' p T :=
  fun i j ↦ (hT i j).mono hs

/-- *Independence of the bump function.* Being $`b^s_{p,\infty}` with respect to {lean}`A` does not
depend on the bump function of the Littlewood–Paley partition. -/
theorem MemLittleBesov.of_bump (hT : A.MemLittleBesov φ s p T) (φ' : ContDiffBump (0 : E)) :
    A.MemLittleBesov φ' s p T :=
  fun i j ↦ (hT i j).of_bump φ'

theorem MemLittleBesov.zero : A.MemLittleBesov φ s p 0 := fun i j ↦ by
  rw [map_zero]
  exact TemperedDistribution.MemLittleBesov.zero

theorem MemLittleBesov.add {T' : BundleTest I F V →L_c[ℝ] ℝ} (hT : A.MemLittleBesov φ s p T)
    (hT' : A.MemLittleBesov φ s p T') : A.MemLittleBesov φ s p (T + T') := fun i j ↦ by
  rw [map_add]
  exact (hT i j).add (hT' i j)

theorem MemLittleBesov.smul (hT : A.MemLittleBesov φ s p T) (a : ℝ) :
    A.MemLittleBesov φ s p (a • T) := fun i j ↦ by
  rw [map_smul, ← smul_one_smul ℂ a]
  exact (hT i j).smul _

variable (A φ s p)

/-- The functionals on bundle tests that are $`b^s_{p,\infty}` with respect to {lean}`A`, as a real
subspace. -/
def memLittleBesovSubmodule : Submodule ℝ (BundleTest I F V →L_c[ℝ] ℝ) where
  carrier := {T | A.MemLittleBesov φ s p T}
  add_mem' := MemLittleBesov.add
  zero_mem' := MemLittleBesov.zero
  smul_mem' a _ hT := hT.smul a

@[simp]
theorem mem_memLittleBesovSubmodule :
    T ∈ A.memLittleBesovSubmodule φ s p ↔ A.MemLittleBesov φ s p T :=
  Iff.rfl

end MemLittleBesov

/-! ### The little Besov spaces -/

section LittleBesovSpace

variable (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The *little Besov space $`b^s_{p,\infty}` of functionals on bundle tests of {lean}`V`* with
respect to the square chart partition {lean}`A`: the elements of the Besov space $`B^s_{p,\infty}`
of {lean}`A` ({name}`TauCeti.SquareChartPartition.besovSpace`) all of whose components lie in the
little Besov space $`b^s_{p,\infty}(E, \mathbb{C})`. These are the elements representing functionals
that are $`b^s_{p,\infty}` with respect to {lean}`A`
({forward}`TauCeti.SquareChartPartition.mem_littleBesovSpace_iff_memLittleBesov`). It is a closed
subspace ({forward}`TauCeti.SquareChartPartition.isClosed_littleBesovSpace`), hence complete, with
the norm of $`B^s_{p,\infty}`. -/
def littleBesovSpace : Submodule ℝ (A.besovSpace φ s p ∞) where
  carrier := {u | ∀ k, u.val k ∈ BesovSpace.littleBesov ℂ φ s p}
  add_mem' hu hu' k := (BesovSpace.littleBesov ℂ φ s p).add_mem (hu k) (hu' k)
  zero_mem' _ := (BesovSpace.littleBesov ℂ φ s p).zero_mem
  smul_mem' a _ hu k := by
    rw [Submodule.coe_smul, Pi.smul_apply, ← smul_one_smul ℂ a]
    exact (BesovSpace.littleBesov ℂ φ s p).smul_mem _ (hu k)

variable {s p}

theorem mem_littleBesovSpace {u : A.besovSpace φ s p ∞} :
    u ∈ A.littleBesovSpace φ s p ↔ ∀ k, u.val k ∈ BesovSpace.littleBesov ℂ φ s p :=
  Iff.rfl

/-- An element of the Besov space $`B^s_{p,\infty}` of {lean}`A` lies in the little Besov space
exactly when the functional it represents is $`b^s_{p,\infty}` with respect to {lean}`A`. -/
theorem mem_littleBesovSpace_iff_memLittleBesov {u : A.besovSpace φ s p ∞} :
    u ∈ A.littleBesovSpace φ s p ↔ A.MemLittleBesov φ s p (A.besovToDistribution φ s p ∞ u) := by
  rw [mem_littleBesovSpace, memLittleBesov_iff, Prod.forall]
  refine forall₂_congr fun i j ↦ ?_
  rw [← BesovSpace.memLittleBesov_toDistr_iff, ← A.localization_besovToDistribution φ u (i, j)]

/-- The tuple of localizations of a functional which is $`B^s_{p,\infty}` with respect to {lean}`A`
lies in the little Besov space exactly when the functional is $`b^s_{p,\infty}` with respect to
{lean}`A`. -/
@[simp]
theorem ofMemBesov_mem_littleBesovSpace_iff {T : BundleTest I F V →L_c[ℝ] ℝ}
    (hT : A.MemBesov φ s p ∞ T) :
    A.ofMemBesov φ hT ∈ A.littleBesovSpace φ s p ↔ A.MemLittleBesov φ s p T := by
  rw [mem_littleBesovSpace_iff_memLittleBesov, besovToDistribution_ofMemBesov]

/-- The element of the little Besov space representing a functional which is $`b^s_{p,\infty}` with
respect to {lean}`A`: the tuple of its localizations. -/
def ofMemLittleBesov {T : BundleTest I F V →L_c[ℝ] ℝ} (hT : A.MemLittleBesov φ s p T) :
    A.littleBesovSpace φ s p :=
  ⟨A.ofMemBesov φ hT.memBesov, (A.ofMemBesov_mem_littleBesovSpace_iff φ hT.memBesov).2 hT⟩

@[simp]
theorem coe_ofMemLittleBesov {T : BundleTest I F V →L_c[ℝ] ℝ} (hT : A.MemLittleBesov φ s p T) :
    (A.ofMemLittleBesov φ hT : A.besovSpace φ s p ∞) = A.ofMemBesov φ hT.memBesov :=
  (rfl)

theorem besovToDistribution_ofMemLittleBesov {T : BundleTest I F V →L_c[ℝ] ℝ}
    (hT : A.MemLittleBesov φ s p T) :
    A.besovToDistribution φ s p ∞ (A.ofMemLittleBesov φ hT) = T :=
  A.besovToDistribution_ofMemBesov φ hT.memBesov

/-- The element of the little Besov space representing the functional of {lean}`u` is {lean}`u`. -/
@[simp]
theorem ofMemLittleBesov_besovToDistribution (u : A.littleBesovSpace φ s p) :
    A.ofMemLittleBesov φ ((A.mem_littleBesovSpace_iff_memLittleBesov φ).1 u.property) = u :=
  Subtype.ext (A.ofMemBesov_besovToDistribution φ _)

variable (s p) in
/-- The functionals represented by the little Besov space are exactly those which are
$`b^s_{p,\infty}` with respect to {lean}`A`. -/
theorem map_besovToDistribution_littleBesovSpace :
    (A.littleBesovSpace φ s p).map (A.besovToDistribution φ s p ∞) =
      A.memLittleBesovSubmodule φ s p :=
  Submodule.ext fun _ ↦
    ⟨by rintro ⟨u, hu, rfl⟩; exact (A.mem_littleBesovSpace_iff_memLittleBesov φ).1 hu,
      fun hT ↦ ⟨_, (A.ofMemLittleBesov φ hT).property, A.besovToDistribution_ofMemLittleBesov φ hT⟩⟩

variable (s p) in
/-- The little Besov space is linearly equivalent to the space of functionals on bundle tests that
are $`b^s_{p,\infty}` with respect to {lean}`A`, through the restriction of
{name}`TauCeti.SquareChartPartition.besovToDistribution`. -/
def littleBesovSpaceEquiv : A.littleBesovSpace φ s p ≃ₗ[ℝ] A.memLittleBesovSubmodule φ s p :=
  (Submodule.equivMapOfInjective _ (A.besovToDistribution_injective φ) _).trans
    (LinearEquiv.ofEq _ _ (A.map_besovToDistribution_littleBesovSpace φ s p))

@[simp]
theorem coe_littleBesovSpaceEquiv_apply (u : A.littleBesovSpace φ s p) :
    (A.littleBesovSpaceEquiv φ s p u : BundleTest I F V →L_c[ℝ] ℝ) =
      A.besovToDistribution φ s p ∞ u :=
  (rfl)

@[simp]
theorem littleBesovSpaceEquiv_symm_apply (T : A.memLittleBesovSubmodule φ s p) :
    (A.littleBesovSpaceEquiv φ s p).symm T =
      A.ofMemLittleBesov φ ((A.mem_memLittleBesovSubmodule φ s p).1 T.property) :=
  (A.littleBesovSpaceEquiv φ s p).symm_apply_eq.2 <|
    Subtype.ext (A.besovToDistribution_ofMemLittleBesov φ _).symm

variable (s p)

/-- The little Besov space is closed in the Besov space $`B^s_{p,\infty}` of {lean}`A`. -/
theorem isClosed_littleBesovSpace :
    IsClosed (A.littleBesovSpace φ s p : Set (A.besovSpace φ s p ∞)) := by
  have h : (A.littleBesovSpace φ s p : Set (A.besovSpace φ s p ∞)) =
      ⋂ k, (fun u : A.besovSpace φ s p ∞ ↦ u.val k) ⁻¹' BesovSpace.littleBesov ℂ φ s p := by
    ext u
    simp [mem_littleBesovSpace]
  rw [h]
  exact isClosed_iInter fun k ↦ BesovSpace.isClosed_littleBesov.preimage
    ((continuous_apply k).comp continuous_subtypeVal)

instance : CompleteSpace (A.littleBesovSpace φ s p) :=
  (A.isClosed_littleBesovSpace φ s p).completeSpace_coe

/-! ### Change of bump function -/

variable {s p}

/-- The change of bump function {name}`TauCeti.SquareChartPartition.besovBumpEquiv` maps the little
Besov space built from {lean}`φ` onto the one built from {lean}`φ'`. -/
theorem besovBumpEquiv_mem_littleBesovSpace_iff (φ' : ContDiffBump (0 : E))
    {u : A.besovSpace φ s p ∞} :
    A.besovBumpEquiv φ s p ∞ φ' u ∈ A.littleBesovSpace φ' s p ↔ u ∈ A.littleBesovSpace φ s p := by
  rw [mem_littleBesovSpace_iff_memLittleBesov, mem_littleBesovSpace_iff_memLittleBesov,
    besovToDistribution_besovBumpEquiv]
  exact ⟨fun h ↦ h.of_bump φ, fun h ↦ h.of_bump φ'⟩

variable (s p) in
/-- *Independence of the bump function.* The little Besov spaces of {lean}`A` built from two bump
functions {lean}`φ` and {lean}`φ'` are isomorphic Banach spaces, through the restriction of
{name}`TauCeti.SquareChartPartition.besovBumpEquiv`, which does not change the represented
functional. -/
def littleBesovBumpEquiv (φ' : ContDiffBump (0 : E)) :
    A.littleBesovSpace φ s p ≃L[ℝ] A.littleBesovSpace φ' s p :=
  ContinuousLinearEquiv.ofSubmodules (A.besovBumpEquiv φ s p ∞ φ') _ _ <|
    Submodule.map_equiv_eq_iff.2 fun _ ↦ A.besovBumpEquiv_mem_littleBesovSpace_iff φ φ'

@[simp]
theorem coe_littleBesovBumpEquiv_apply (φ' : ContDiffBump (0 : E)) (u : A.littleBesovSpace φ s p) :
    (A.littleBesovBumpEquiv φ s p φ' u : A.besovSpace φ' s p ∞) = A.besovBumpEquiv φ s p ∞ φ' u :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ u

/-- The change of bump function sends the element representing {lean}`T` for {lean}`φ` to the one
representing {lean}`T` for {lean}`φ'`. -/
@[simp]
theorem littleBesovBumpEquiv_ofMemLittleBesov (φ' : ContDiffBump (0 : E))
    {T : BundleTest I F V →L_c[ℝ] ℝ} (hT : A.MemLittleBesov φ s p T) :
    A.littleBesovBumpEquiv φ s p φ' (A.ofMemLittleBesov φ hT) =
      A.ofMemLittleBesov φ' (hT.of_bump φ') :=
  Subtype.ext <| by
    rw [coe_littleBesovBumpEquiv_apply, coe_ofMemLittleBesov, coe_ofMemLittleBesov,
      besovBumpEquiv_ofMemBesov]

@[simp]
theorem littleBesovBumpEquiv_symm (φ' : ContDiffBump (0 : E)) :
    (A.littleBesovBumpEquiv φ s p φ').symm = A.littleBesovBumpEquiv φ' s p φ :=
  ContinuousLinearEquiv.ext <| funext fun v ↦ by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [coe_littleBesovBumpEquiv_apply, coe_littleBesovBumpEquiv_apply,
      ← A.besovBumpEquiv_symm φ φ' (s := s) (p := p) (q := ∞),
      ContinuousLinearEquiv.apply_symm_apply]

end LittleBesovSpace

/-! ### Independence of the partition -/

section Independence

variable {κ : Type*} [Fintype κ] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *$`b^s_{p,\infty}` with respect to a partition is local $`b^s_{p,\infty}` regularity.* A real
functional {lean}`T` on bundle tests is $`b^s_{p,\infty}` with respect to the square chart partition
{lean}`A` exactly when it is $`b^s_{p,\infty}` near every point of {lean}`M`
({name}`TauCeti.BundleTest.IsLocallyMemLittleBesovAt`). In particular this does not depend on the
partition ({forward}`TauCeti.SquareChartPartition.memLittleBesov_iff_memLittleBesov`). -/
theorem memLittleBesov_iff_forall_isLocallyMemLittleBesovAt {T : BundleTest I F V →L_c[ℝ] ℝ} :
    A.MemLittleBesov φ s p T ↔ ∀ x, BundleTest.IsLocallyMemLittleBesovAt φ s p T x :=
  memLittleBesov_iff.trans <| (A.forall_localization_iff_forall_isLocallyAt
    (Distribution.isInvariantLocalRegularity_isLocallyMemLittleBesovAt φ p s)
    (fun _ _ χ _ hχ hS ↦
      Distribution.isLocallyMemLittleBesovAt_iff_exists_ne_zero_memLittleBesov_cutoffTempered.2
        ⟨χ, hχ, hS⟩)
    fun _ _ _ ↦
      Distribution.memLittleBesov_cutoffTempered_of_forall_isLocallyMemLittleBesovAt).trans <|
    forall_congr' fun _ ↦ BundleTest.isLocallyMemLittleBesovAt_def.symm

/-- *Smooth functionals are little Besov of every order.* On a manifold without boundary, a real
functional on bundle tests with empty singular support is $`b^s_{p,\infty}` with respect to
{lean}`A` for every real {lean}`s` and every $`1 \le p \le \infty`. -/
theorem memLittleBesov_of_singularSupport_eq_empty [I.Boundaryless]
    {T : BundleTest I F V →L_c[ℝ] ℝ} (hT : BundleTest.singularSupport I T = ∅) :
    A.MemLittleBesov φ s p T :=
  (A.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt φ).2 fun _ ↦
    BundleTest.isLocallyMemLittleBesovAt_of_notMem_singularSupport <| by simp [hT]

/-- *Independence of the partition.* A real functional on bundle tests is $`b^s_{p,\infty}` with
respect to one square chart partition of {lean}`V` exactly when it is $`b^s_{p,\infty}` with respect
to any other. -/
theorem memLittleBesov_iff_memLittleBesov (B : SquareChartPartition κ I F V)
    {T : BundleTest I F V →L_c[ℝ] ℝ} : A.MemLittleBesov φ s p T ↔ B.MemLittleBesov φ s p T := by
  rw [memLittleBesov_iff_forall_isLocallyMemLittleBesovAt,
    memLittleBesov_iff_forall_isLocallyMemLittleBesovAt]

variable (s p) in
/-- Two square chart partitions of {lean}`V` have the same $`b^s_{p,\infty}` functionals. -/
theorem memLittleBesovSubmodule_eq (B : SquareChartPartition κ I F V) :
    A.memLittleBesovSubmodule φ s p = B.memLittleBesovSubmodule φ s p :=
  Submodule.ext fun _ ↦ A.memLittleBesov_iff_memLittleBesov φ B

/-- The identification {name}`TauCeti.SquareChartPartition.besovSpaceCongr` of the Besov spaces
$`B^s_{p,\infty}` of two partitions maps the little Besov space of {lean}`A` onto that of {lean}`B`.
-/
theorem besovSpaceCongr_mem_littleBesovSpace_iff (B : SquareChartPartition κ I F V)
    {u : A.besovSpace φ s p ∞} :
    A.besovSpaceCongr φ s p ∞ B u ∈ B.littleBesovSpace φ s p ↔ u ∈ A.littleBesovSpace φ s p := by
  rw [mem_littleBesovSpace_iff_memLittleBesov, mem_littleBesovSpace_iff_memLittleBesov,
    besovToDistribution_besovSpaceCongr_apply, A.memLittleBesov_iff_memLittleBesov φ B]

variable (s p) in
/-- *Equivalence of the little Besov spaces of two partitions.* The little Besov spaces
$`b^s_{p,\infty}` of two square chart partitions {lean}`A` and {lean}`B` of {lean}`V` are isomorphic
Banach spaces, through the restriction of {name}`TauCeti.SquareChartPartition.besovSpaceCongr`,
which sends an element to the element representing the same functional on bundle tests. So the
pinned norms of the two partitions are equivalent on the $`b^s_{p,\infty}` functionals. -/
def littleBesovSpaceCongr (B : SquareChartPartition κ I F V) :
    A.littleBesovSpace φ s p ≃L[ℝ] B.littleBesovSpace φ s p :=
  ContinuousLinearEquiv.ofSubmodules (A.besovSpaceCongr φ s p ∞ B) _ _ <|
    Submodule.map_equiv_eq_iff.2 fun _ ↦ A.besovSpaceCongr_mem_littleBesovSpace_iff φ B

@[simp]
theorem coe_littleBesovSpaceCongr_apply (B : SquareChartPartition κ I F V)
    (u : A.littleBesovSpace φ s p) :
    (A.littleBesovSpaceCongr φ s p B u : B.besovSpace φ s p ∞) = A.besovSpaceCongr φ s p ∞ B u :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ u

/-- The identification sends the element representing {lean}`T` with respect to {lean}`A` to the one
representing {lean}`T` with respect to {lean}`B`. -/
@[simp]
theorem littleBesovSpaceCongr_ofMemLittleBesov (B : SquareChartPartition κ I F V)
    {T : BundleTest I F V →L_c[ℝ] ℝ} (hT : A.MemLittleBesov φ s p T) :
    A.littleBesovSpaceCongr φ s p B (A.ofMemLittleBesov φ hT) =
      B.ofMemLittleBesov φ ((A.memLittleBesov_iff_memLittleBesov φ B).1 hT) :=
  Subtype.ext <| by
    rw [coe_littleBesovSpaceCongr_apply, coe_ofMemLittleBesov, coe_ofMemLittleBesov,
      besovSpaceCongr_ofMemBesov]

variable (s p) in
/-- The identification of the little Besov spaces of a partition with itself is the identity. -/
@[simp]
theorem littleBesovSpaceCongr_refl :
    A.littleBesovSpaceCongr φ s p A = ContinuousLinearEquiv.refl ℝ (A.littleBesovSpace φ s p) :=
  ContinuousLinearEquiv.ext <| funext fun u ↦ Subtype.ext <| by
    rw [coe_littleBesovSpaceCongr_apply, besovSpaceCongr_refl]
    rfl

/-- The inverse of the identification from {lean}`A` to {lean}`B` is the identification from
{lean}`B` to {lean}`A`. -/
@[simp]
theorem littleBesovSpaceCongr_symm (B : SquareChartPartition κ I F V) :
    (A.littleBesovSpaceCongr φ s p B).symm = B.littleBesovSpaceCongr φ s p A :=
  ContinuousLinearEquiv.ext <| funext fun v ↦ by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [coe_littleBesovSpaceCongr_apply, coe_littleBesovSpaceCongr_apply,
      ← A.besovSpaceCongr_symm φ s p ∞ B, ContinuousLinearEquiv.apply_symm_apply]

/-- The identifications compose: going from {lean}`A` to {lean}`B` and then to {lean}`C` is going
from {lean}`A` to {lean}`C`. -/
@[simp]
theorem littleBesovSpaceCongr_trans {ν : Type*} [Fintype ν] (B : SquareChartPartition κ I F V)
    (C : SquareChartPartition ν I F V) :
    (A.littleBesovSpaceCongr φ s p B).trans (B.littleBesovSpaceCongr φ s p C) =
      A.littleBesovSpaceCongr φ s p C :=
  ContinuousLinearEquiv.ext <| funext fun u ↦ Subtype.ext <| by
    rw [ContinuousLinearEquiv.trans_apply, coe_littleBesovSpaceCongr_apply,
      coe_littleBesovSpaceCongr_apply, coe_littleBesovSpaceCongr_apply,
      ← A.besovSpaceCongr_trans φ s p ∞ B C, ContinuousLinearEquiv.trans_apply]

end Independence

end SquareChartPartition

end TauCeti
