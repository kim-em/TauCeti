/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local
public import TauCeti.Analysis.Holder.Distribution
public import TauCeti.Analysis.Pseudodifferential.BesovSpace
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.EllipticRegularity
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Microlocality
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Postcomp
import TauCeti.Analysis.Distribution.WaveFrontSet.VectorValued
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic regularity of properly supported pseudodifferential operators on Besov spaces

Let $`a` be a symbol of order $`m` on $`\mathbb{R}^n` with values in continuous $`\mathbb{C}`-linear
maps from $`V` to $`W`, for finite-dimensional complex inner product spaces $`V` and $`W`, whose
quantization has kernel supported within distance $`R` of the diagonal
({name}`TauCeti.Symbol.HasNearDiagonalKernel` of $`a` and $`R`), so that $`\operatorname{Op}(a)`
acts on all $`V`-valued distributions $`T \in \mathcal{D}'(\mathbb{R}^n; V)`
({name}`TauCeti.Symbol.quantizeDistribution`). This file proves *local elliptic regularity* of
$`\operatorname{Op}(a)` on the inhomogeneous Besov scale $`B^s_{p,q}`, for every real $`s` and all
$`1 \le p, q \le \infty`: if $`a` has a formal left parametrix $`b`,
$`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`, then

$`\operatorname{Op}(a) T \in B^s_{p,q}` near $`x` ⟹ $`T \in B^{s + m}_{p,q}` near $`x`,

with no a priori regularity of $`T`, where a $`V`-valued distribution is $`B^s_{p,q}` near $`x` when
each of its components $`\mathcal{l} \circ T` is
({forward}`Distribution.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution`). Every system elliptic
above some radius
({forward}`TauCeti.Symbol.IsEllipticAbove.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution`) and
every elliptic classical system
({forward}`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution`)
qualifies. In a local frame, an operator between vector bundles has such a symbol and acts on such
distributions. For a system, ellipticity is the invertibility of the matrix $`a(x, \xi)` at large
frequencies, and the scalar theorem does not apply entry by entry, since a component of
$`\operatorname{Op}(a) T` involves every component of $`T`. The scalar case $`V = W = \mathbb{C}` is
{forward}`Distribution.IsLocallyMemBesovAt.of_quantizeDistribution`, with its corollaries
{forward}`TauCeti.Symbol.IsEllipticAbove.isLocallyMemBesovAt_of_quantizeDistribution` and
{forward}`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemBesovAt_of_quantizeDistribution`.

Conversely, for all $`1 \le p, q \le \infty`, properly supported scalar operators of order $`m` map
$`B^{s + m}_{p,q}` locally to $`B^s_{p,q}`
({forward}`Distribution.memBesov_cutoffTempered_quantizeDistribution`), and even point by point: if
$`T` is $`B^s_{p,q}` near $`x`, then $`\operatorname{Op}(a) T` is $`B^{s - m}_{p,q}` near $`x`
({forward}`TauCeti.Symbol.isLocallyMemBesovAt_quantizeDistribution`), since $`\operatorname{Op}(a)`
is pseudolocal. For a system this holds entry by entry: if every component of $`T` is $`B^s_{p,q}`
near $`x`, then so is every component of $`\operatorname{Op}(a) T` at the order $`s - m`
({forward}`TauCeti.Symbol.isLocallyMemBesovAt_mapCLM_quantizeDistribution`). The same holds for the
transpose $`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))`
({forward}`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemBesovAt`),
which is how operators between bundles over a manifold act on distributional sections. For
$`p = q = \infty` these are the local mapping and regularity theorems on the Hölder–Zygmund scale
$`\mathcal{C}^s = B^s_{\infty,\infty}`, which at positive non-integer orders $`k + \alpha` is the
scale of the Hölder spaces $`C^{k,\alpha}` ({name}`TauCeti.BesovSpace.ckHolderSpaceEquiv`): an
elliptic operator of order $`m` gains back $`m` orders of Hölder–Zygmund regularity, as in the
Schauder estimates. In Hölder form, for $`0 < \alpha < 1` and natural numbers $`k`, $`l` with
$`k + m = l`,

$`\operatorname{Op}(a) T \in C^{k,\alpha}` near $`x` ⟹ $`T \in C^{l,\alpha}` near $`x`

({forward}`Distribution.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution`, and in the scalar case
{forward}`Distribution.IsLocallyCkHolderAt.of_quantizeDistribution`), which is the local Schauder
theorem for properly supported elliptic systems of integer order acting on distributions, through
the local identification {name}`Distribution.isLocallyMemBesovAt_iff_isLocallyCkHolderAt`.
Conversely, $`\operatorname{Op}(a)` maps $`C^{l,\alpha}` locally to $`C^{k,\alpha}`, point by point:
if $`T` is $`C^{l,\alpha}` near $`x`, then $`\operatorname{Op}(a) T` is $`C^{k,\alpha}` near $`x`
({forward}`Distribution.isLocallyCkHolderAt_quantizeDistribution`, and for systems
{forward}`Distribution.isLocallyCkHolderAt_mapCLM_quantizeDistribution`).

## The argument

The local regularity reduces to interior regularity, exactly as on the $`H^s` scale (the statement
{name (scope := "TauCeti.Analysis.Pseudodifferential.ProperSupport.EllipticRegularity")}`Distribution.vectorSobolevSingularSupport_subset_vectorSobolevSingularSupport_quantizeDistribution`
in the namespace {name}`Distribution`). For the nested cutoffs $`\varphi`, $`\psi` and $`\chi` of
{name}`TauCeti.Symbol.exists_cutoffs_of_mem_nhds`, some $`u \in H^r(\mathbb{R}^n; V)` has the
cut-off components $`\chi (c_j \circ T)` as coordinates
({name}`Distribution.exists_toDistr_postcomp_coord_eq_cutoffTempered`), and the components of
$`\operatorname{Op}(\psi a) u` are the cut-off components
$`\psi (\mathcal{l} \circ \operatorname{Op}(a) T)`
({name}`TauCeti.Symbol.toDistr_postcomp_quantizeSobolev_smulLeft`). Interior regularity of systems
on the Besov scale ({name}`TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeSobolev`) then
places $`\varphi u`, whose coordinates are $`\varphi (c_j \circ T)`, in $`B^{s + m}_{p,q}`. The
Sobolev order $`r` of $`u` plays no role there: the remainder of the local parametrix is smoothing,
and maps $`H^r` into every Besov space, so no restriction on $`p` is needed. The localization steps
are shared with the $`H^s` scale
({name}`Distribution.exists_eventually_eq_one_and_forall_cutoffTempered_of_quantizeDistribution`).

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces) and
  (4.6)–(4.11) (local elliptic regularity by the parametrix).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open Set TopologicalSpace TemperedDistribution
open scoped ContDiff Distributions ENNReal NNReal SchwartzMap Topology

namespace Distribution

open TauCeti TauCeti.Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
  {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- *Properly supported operators map $`B^{s + m}_{p,q}` locally to $`B^s_{p,q}`.* If
$`\operatorname{Op}(a)` has order {lean}`m` and kernel supported within distance {lean}`R` of the
diagonal, and {lean}`T` is $`B^{s + m}_{p,q}` near every point of the closed {lean}`R`-neighbourhood
of the support of a test function {lean}`ψ`, then $`\psi \operatorname{Op}(a) T \in B^s_{p,q}`. -/
theorem memBesov_cutoffTempered_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)} {s : ℝ}
    (h : ∀ y ∈ Metric.cthickening R (tsupport ψ), T.IsLocallyMemBesovAt φ (s + m) p q y) :
    ((quantizeDistribution ha T).cutoffTempered ψ).MemBesov φ s p q := by
  obtain ⟨χ, hχ1, hχU⟩ :=
    TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (Ω := ⊤)
      (ψ.hasCompactSupport.isCompact.cthickening (r := R))
      ((isOpen_setOf_isLocallyMemBesovAt φ _ p q T).mem_nhdsSet.2 h) (by simp)
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hca (x ξ : CoordinateSpace n) := coefficient_smulLeft ψ.contDiff a (x, ξ)
  rw [← quantizeTempered_cutoffTempered ha hc.isUniform hca
    (fun x hx ↦ hχ1.self_of_nhdsSet x hx) T]
  simpa using (memBesov_cutoffTempered_of_forall_isLocallyMemBesovAt
    fun y hy ↦ hχU hy).quantizeTempered hc.isUniform

/-! ### Systems -/

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- *Local elliptic regularity of properly supported systems on Besov spaces.* Let {lean}`a` be a
symbol of order {lean}`m` with values in {lean}`V →L[ℂ] W`, for finite-dimensional complex inner
product spaces {lean}`V` and {lean}`W`, whose quantization has kernel supported within distance
{lean}`R` of the diagonal, and let {lean}`a` have a formal left parametrix {lean}`b`,
$`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`. If every component
$`\mathcal{l} \circ \operatorname{Op}(a) T` of $`\operatorname{Op}(a) T` is $`B^s_{p,q}` near
{lean}`x`, for a {lean}`V`-valued distribution {lean}`T`, then every component
$`\mathcal{l} \circ T` of {lean}`T` is $`B^{s + m}_{p,q}` near {lean}`x`, for all
$`1 \le p, q \le \infty`. -/
theorem isLocallyMemBesovAt_mapCLM_of_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n W V (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)} {x : CoordinateSpace n} {s : ℝ}
    (h : ∀ ℓ : W →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemBesovAt φ s p q x)
    (ℓ : V →L[ℂ] ℂ) :
    (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemBesovAt φ (s + m) p q x := by
  set bV := Module.finBasis ℂ V
  set bW := Module.finBasis ℂ W
  -- Interior regularity on the Besov scale places `φ₀ (c_j ∘ T)` in `B^{s + m}_{p,q}`.
  obtain ⟨φ₀, hφ₀x, hφ₀⟩ :=
    exists_eventually_eq_one_and_forall_cutoffTempered_of_quantizeDistribution bV bW ha
      (P := (·.MemBesov φ s p q)) (Q := (·.MemBesov φ (s + m) p q)) Filter.univ_mem
      (fun k ↦ (isLocallyMemBesovAt_iff.1 (h (bW.coord k).toContinuousLinearMap)).imp
        fun _ ⟨hU', _, hU's⟩ ↦ ⟨hU', hU's⟩)
      fun ψ _ _ _ hφSc hpa _ u hv _ ↦ (memBesov_smulLeftCLM_of_memBesov_quantizeSobolev hab hφSc
        (hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a) hpa u
        ((memBesov_iff_forall_postcomp_coord bW).2 hv)).postcomp _
  have hj (j : Fin (Module.finrank ℂ V)) :
      (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).IsLocallyMemBesovAt φ
        (s + m) p q x :=
    isLocallyMemBesovAt_iff_exists_memBesov_cutoffTempered.2 ⟨φ₀, hφ₀x, hφ₀ j⟩
  rw [mapCLM_eq_sum_basis bV]
  exact IsLocallyMemBesovAt.sum (mem_univ x) fun j _ ↦ (hj j).smul _

/-- *Local Schauder regularity of properly supported systems.* Let {lean}`a` be a symbol of order
{lean}`m` with values in {lean}`V →L[ℂ] W`, for finite-dimensional complex inner product spaces
{lean}`V` and {lean}`W`, whose quantization has kernel supported within distance {lean}`R` of the
diagonal, let {lean}`a` have a formal left parametrix {lean}`b`,
$`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`, and let $`0 < \alpha < 1` and $`k + m = l` for
natural numbers {lean}`k` and {lean}`l`. If every component
$`\mathcal{l} \circ \operatorname{Op}(a) T` of $`\operatorname{Op}(a) T` is a $`C^{k,\alpha}`
function near {lean}`x`, for a {lean}`V`-valued distribution {lean}`T`, then every component
$`\mathcal{l} \circ T` of {lean}`T` is a $`C^{l,\alpha}` function near {lean}`x`. -/
theorem isLocallyCkHolderAt_mapCLM_of_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n W V (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    {k l : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)} {x : CoordinateSpace n}
    (h : ∀ ℓ : W →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyCkHolderAt k α x)
    (ℓ : V →L[ℂ] ℂ) :
    (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyCkHolderAt l α x := by
  have hreg := isLocallyMemBesovAt_mapCLM_of_quantizeDistribution ha hab
    (fun ℓ' ↦ (h ℓ').isLocallyMemBesovAt default) ℓ
  rw [add_right_comm, hkl] at hreg
  exact hreg.isLocallyCkHolderAt hα0 hα1

end Vector

/-- *Local elliptic regularity of properly supported operators on Besov spaces.* Let
$`\operatorname{Op}(a)` have order {lean}`m` and kernel supported within distance {lean}`R` of the
diagonal, and let {lean}`a` have a formal left parametrix {lean}`b`,
$`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`. If $`\operatorname{Op}(a) T` is $`B^s_{p,q}`
near {lean}`x` for a distribution {lean}`T`, then {lean}`T` is $`B^{s + m}_{p,q}` near {lean}`x`,
for all $`1 \le p, q \le \infty`. This is the scalar case of
{name}`Distribution.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution`. -/
theorem IsLocallyMemBesovAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    {x : CoordinateSpace n} {s : ℝ}
    (h : (quantizeDistribution ha T).IsLocallyMemBesovAt φ s p q x) :
    T.IsLocallyMemBesovAt φ (s + m) p q x := by
  -- The components `ℓ ∘ S` of a complex distribution `S` are the multiples `ℓ 1 • S`.
  have h' := isLocallyMemBesovAt_mapCLM_of_quantizeDistribution ha hab
    (fun ℓ ↦ by rw [mapCLM_restrictScalars_eq_smul]; exact h.smul _) (.id ℂ ℂ)
  rwa [mapCLM_restrictScalars_eq_smul, ContinuousLinearMap.id_apply, one_smul] at h'

/-- *Local Schauder regularity of properly supported operators.* Let $`\operatorname{Op}(a)` have
order {lean}`m` and kernel supported within distance {lean}`R` of the diagonal, let {lean}`a` have a
formal left parametrix {lean}`b`, $`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`, and let
$`0 < \alpha < 1` and $`k + m = l` for natural numbers {lean}`k` and {lean}`l`. If
$`\operatorname{Op}(a) T` is a $`C^{k,\alpha}` function near {lean}`x` for a distribution {lean}`T`,
then {lean}`T` is a $`C^{l,\alpha}` function near {lean}`x`. -/
theorem IsLocallyCkHolderAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    {k l : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    {x : CoordinateSpace n} (h : (quantizeDistribution ha T).IsLocallyCkHolderAt k α x) :
    T.IsLocallyCkHolderAt l α x := by
  have hreg := (h.isLocallyMemBesovAt default).of_quantizeDistribution ha hab
  rw [add_right_comm, hkl] at hreg
  exact hreg.isLocallyCkHolderAt hα0 hα1

end Distribution

namespace TauCeti

variable {n : ℕ} {m R : ℝ} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {x : CoordinateSpace n}
  {s : ℝ} {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- *Local Besov regularity for symbols elliptic above a radius.* If {lean}`a` is elliptic above
some radius and $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the
diagonal, then $`\operatorname{Op}(a) T \in B^s_{p,q}` near {lean}`x` implies
$`T \in B^{s + m}_{p,q}` near {lean}`x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemBesovAt_of_quantizeDistribution
    {a : Symbol n ℂ ℂ m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (h : (quantizeDistribution ha T).IsLocallyMemBesovAt φ s p q x) :
    T.IsLocallyMemBesovAt φ (s + m) p q x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  h.of_quantizeDistribution ha hab

/-- *Local Besov regularity for elliptic classical symbols.* If the classical symbol {lean}`a` is
elliptic and $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the diagonal,
then $`\operatorname{Op}(a) T \in B^s_{p,q}` near {lean}`x` implies $`T \in B^{s + m}_{p,q}` near
{lean}`x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemBesovAt_of_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (h : (Symbol.quantizeDistribution ha T).IsLocallyMemBesovAt φ s p q x) :
    T.IsLocallyMemBesovAt φ (s + m) p q x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  h.of_quantizeDistribution ha hab

/-- *Properly supported operators shift local Besov regularity at each point.* If
$`\operatorname{Op}(a)` has order {lean}`m` and kernel supported within distance {lean}`R` of the
diagonal, and the distribution {lean}`T` is $`B^s_{p,q}` near {lean}`x`, then
$`\operatorname{Op}(a) T` is $`B^{s - m}_{p,q}` near {lean}`x`. Unlike
{name}`Distribution.memBesov_cutoffTempered_quantizeDistribution`, no regularity of {lean}`T` away
from {lean}`x` is assumed: $`\operatorname{Op}(a)` is pseudolocal
({name}`TauCeti.Symbol.singularSupport_quantizeDistribution_subset`). -/
theorem Symbol.isLocallyMemBesovAt_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (ha : a.HasNearDiagonalKernel R) (h : T.IsLocallyMemBesovAt φ s p q x) :
    (quantizeDistribution ha T).IsLocallyMemBesovAt φ (s - m) p q x :=
  quantizeDistribution_of_forall_cutoffTempered ha (fun _ _ ↦ .add)
    (fun _ ↦ Distribution.isLocallyMemBesovAt_of_notMem_singularSupport trivial)
    (Distribution.isOpen_setOf_isLocallyMemBesovAt φ s p q T) h fun χ hχ ↦
      -- The cut-off `χ T` lies in `B^s_{p,q}`, so `Op(a) (χ T)` is `B^{s - m}_{p,q}` everywhere.
      Distribution.isLocallyMemBesovAt_iff.2 ⟨univ, Filter.univ_mem, fun _ _ ↦ trivial, fun _ _ ↦
        Distribution.memBesov_cutoffTempered_quantizeDistribution ha fun _ _ ↦ by
          rw [sub_add_cancel]
          exact (Distribution.memBesov_cutoffTempered_of_forall_isLocallyMemBesovAt
            fun _ hz ↦ hχ hz).isLocallyMemBesovAt_toDistribution trivial⟩

/-- *The transpose of a properly supported operator shifts local Besov regularity.* Let {lean}`T` be
a distribution on $`\mathbb{R}^n` and {lean}`a` a scalar symbol of order {lean}`m` whose
quantization has kernel supported within distance {lean}`R` of the diagonal. The transpose
$`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` of the real part of
$`\operatorname{Op}(a)` is a distribution $`D`, which is $`B^{s - m}_{p,q}` near every point near
which {lean}`T` is $`B^s_{p,q}`. Indeed $`D` is the average of the quantization on distributions of
the adjoint symbol, of order {lean}`m`, applied to {lean}`T` and of the conjugate of the same
quantization applied to the conjugate of {lean}`T`
({name}`TauCeti.Symbol.smul_add_apply_eq_re_quantizeTestFunctionCLM`). -/
theorem Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemBesovAt
    {a : Symbol n ℂ ℂ m} (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ', D φ' = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ')))) ∧
      ∀ (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
        [Fact (1 ≤ q)] (x : CoordinateSpace n), T.IsLocallyMemBesovAt φ s p q x →
          D.IsLocallyMemBesovAt φ (s - m) p q x :=
  let ⟨D, hD, h⟩ := exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_imp ha T
  ⟨D, hD, fun φ s p q _ _ x hT ↦ h (P := (·.IsLocallyMemBesovAt φ s p q x))
    (Q := (·.IsLocallyMemBesovAt φ (s - m) p q x)) (isLocallyMemBesovAt_quantizeDistribution ·)
    Distribution.isLocallyMemBesovAt_conj_iff.2 Distribution.isLocallyMemBesovAt_conj_iff.2 .add
    (fun c _ h ↦ h.smul c) hT⟩

variable {k l : ℕ} {α : ℝ≥0}

/-- *Local Schauder regularity for symbols elliptic above a radius.* If {lean}`a` is elliptic above
some radius, $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the diagonal,
$`0 < \alpha < 1` and $`k + m = l` for natural numbers {lean}`k` and {lean}`l`, then
$`\operatorname{Op}(a) T \in C^{k,\alpha}` near {lean}`x` implies $`T \in C^{l,\alpha}` near
{lean}`x`. -/
theorem Symbol.IsEllipticAbove.isLocallyCkHolderAt_of_quantizeDistribution
    {a : Symbol n ℂ ℂ m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    (h : (quantizeDistribution ha T).IsLocallyCkHolderAt k α x) : T.IsLocallyCkHolderAt l α x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  h.of_quantizeDistribution ha hab hα0 hα1 hkl

/-- *Local Schauder regularity for elliptic classical symbols.* If the classical symbol {lean}`a` is
elliptic, $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the diagonal,
$`0 < \alpha < 1` and $`k + m = l` for natural numbers {lean}`k` and {lean}`l`, then
$`\operatorname{Op}(a) T \in C^{k,\alpha}` near {lean}`x` implies $`T \in C^{l,\alpha}` near
{lean}`x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyCkHolderAt_of_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    (h : (Symbol.quantizeDistribution ha T).IsLocallyCkHolderAt k α x) :
    T.IsLocallyCkHolderAt l α x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  h.of_quantizeDistribution ha hab hα0 hα1 hkl

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)}

/-- *Properly supported systems shift local Besov regularity at each point.* Let {lean}`a` be a
symbol of order {lean}`m` with values in {lean}`V →L[ℂ] W`, for finite-dimensional complex inner
product spaces {lean}`V` and {lean}`W`, whose quantization has kernel supported within distance
{lean}`R` of the diagonal. If every component $`\mathcal{l} \circ T` of a {lean}`V`-valued
distribution {lean}`T` is $`B^s_{p,q}` near {lean}`x`, then every component
$`\mathcal{l} \circ \operatorname{Op}(a) T` of $`\operatorname{Op}(a) T` is $`B^{s - m}_{p,q}` near
{lean}`x`. For $`p = q = \infty` this is the order shift on the Hölder–Zygmund scale. -/
theorem Symbol.isLocallyMemBesovAt_mapCLM_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R)
    (h : ∀ ℓ : V →L[ℂ] ℂ,
      (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemBesovAt φ s p q x)
    (ℓ : W →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemBesovAt φ (s - m) p q x := by
  -- Each component of `Op(a) T` is a sum of scalar operators applied to components of `T`.
  rw [mapCLM_quantizeDistribution_eq_sum ha (Module.finBasis ℂ V) ℓ]
  exact Distribution.IsLocallyMemBesovAt.sum (mem_univ x) fun j _ ↦
    isLocallyMemBesovAt_quantizeDistribution _ (h _)

/-- *Local Besov regularity for systems elliptic above a radius.* If the matrix-valued symbol
{lean}`a` is elliptic above some radius and $`\operatorname{Op}(a)` has kernel supported within
distance {lean}`R` of the diagonal, then for a {lean}`V`-valued distribution {lean}`T` whose
components $`\mathcal{l} \circ \operatorname{Op}(a) T` are all $`B^s_{p,q}` near {lean}`x`, every
component $`\mathcal{l} \circ T` is $`B^{s + m}_{p,q}` near {lean}`x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution
    {a : Symbol n V W m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemBesovAt φ s p q x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemBesovAt φ (s + m) p q x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  Distribution.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution ha hab h ℓ

/-- *Local Besov regularity for elliptic classical systems.* If the matrix-valued classical symbol
{lean}`a` is elliptic and $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of
the diagonal, then for a {lean}`V`-valued distribution {lean}`T` whose components
$`\mathcal{l} \circ \operatorname{Op}(a) T` are all $`B^s_{p,q}` near {lean}`x`, every component
$`\mathcal{l} \circ T` is $`B^{s + m}_{p,q}` near {lean}`x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution
    {a : ClassicalSymbol n V W m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (Symbol.quantizeDistribution ha T)).IsLocallyMemBesovAt φ s p q x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemBesovAt φ (s + m) p q x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  Distribution.isLocallyMemBesovAt_mapCLM_of_quantizeDistribution ha hab h ℓ

/-- *Local Schauder regularity for systems elliptic above a radius.* If the matrix-valued symbol
{lean}`a` is elliptic above some radius, $`\operatorname{Op}(a)` has kernel supported within
distance {lean}`R` of the diagonal, $`0 < \alpha < 1` and $`k + m = l` for natural numbers {lean}`k`
and {lean}`l`, then for a {lean}`V`-valued distribution {lean}`T` whose components
$`\mathcal{l} \circ \operatorname{Op}(a) T` are all $`C^{k,\alpha}` near {lean}`x`, every component
$`\mathcal{l} \circ T` is $`C^{l,\alpha}` near {lean}`x`. -/
theorem Symbol.IsEllipticAbove.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution
    {a : Symbol n V W m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyCkHolderAt k α x)
    (ℓ : V →L[ℂ] ℂ) : (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyCkHolderAt l α x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  Distribution.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution ha hab hα0 hα1 hkl h ℓ

/-- *Local Schauder regularity for elliptic classical systems.* If the matrix-valued classical
symbol {lean}`a` is elliptic, $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R`
of the diagonal, $`0 < \alpha < 1` and $`k + m = l` for natural numbers {lean}`k` and {lean}`l`,
then for a {lean}`V`-valued distribution {lean}`T` whose components
$`\mathcal{l} \circ \operatorname{Op}(a) T` are all $`C^{k,\alpha}` near {lean}`x`, every component
$`\mathcal{l} \circ T` is $`C^{l,\alpha}` near {lean}`x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution
    {a : ClassicalSymbol n V W m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (Symbol.quantizeDistribution ha T)).IsLocallyCkHolderAt k α x)
    (ℓ : V →L[ℂ] ℂ) : (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyCkHolderAt l α x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  Distribution.isLocallyCkHolderAt_mapCLM_of_quantizeDistribution ha hab hα0 hα1 hkl h ℓ

end Vector

end TauCeti

namespace Distribution

open TauCeti TauCeti.Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}

/-- *Properly supported operators map $`C^{l,\alpha}` locally to $`C^{k,\alpha}`.* Let
$`\operatorname{Op}(a)` have order {lean}`m` and kernel supported within distance {lean}`R` of the
diagonal, and let $`0 < \alpha < 1` and $`k + m = l` for natural numbers {lean}`k` and {lean}`l`. If
{lean}`T` is a $`C^{l,\alpha}` function near {lean}`x`, then $`\operatorname{Op}(a) T` is a
$`C^{k,\alpha}` function near {lean}`x`. No regularity of {lean}`T` away from {lean}`x` is needed.
-/
theorem isLocallyCkHolderAt_quantizeDistribution (ha : a.HasNearDiagonalKernel R) {k l : ℕ}
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l) {x : CoordinateSpace n}
    (h : T.IsLocallyCkHolderAt l α x) :
    (quantizeDistribution ha T).IsLocallyCkHolderAt k α x := by
  have hB := Symbol.isLocallyMemBesovAt_quantizeDistribution ha (h.isLocallyMemBesovAt default)
  rw [← hkl, add_right_comm, add_sub_cancel_right] at hB
  exact hB.isLocallyCkHolderAt hα0 hα1

/-- *Properly supported systems map $`C^{l,\alpha}` locally to $`C^{k,\alpha}`.* Let {lean}`a` be a
symbol of order {lean}`m` with values in {lean}`V →L[ℂ] W`, for finite-dimensional complex inner
product spaces {lean}`V` and {lean}`W`, whose quantization has kernel supported within distance
{lean}`R` of the diagonal, and let $`0 < \alpha < 1` and $`k + m = l` for natural numbers {lean}`k`
and {lean}`l`. If every component $`\mathcal{l} \circ T` of a {lean}`V`-valued distribution
{lean}`T` is a $`C^{l,\alpha}` function near {lean}`x`, then every component
$`\mathcal{l} \circ \operatorname{Op}(a) T` of $`\operatorname{Op}(a) T` is a $`C^{k,\alpha}`
function near {lean}`x`. -/
theorem isLocallyCkHolderAt_mapCLM_quantizeDistribution {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {a : Symbol n V W m} (ha : a.HasNearDiagonalKernel R) {k l : ℕ}
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (hkl : (k : ℝ) + m = l)
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)} {x : CoordinateSpace n}
    (h : ∀ ℓ : V →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyCkHolderAt l α x)
    (ℓ : W →L[ℂ] ℂ) :
    (mapCLM (ℓ.restrictScalars ℝ) (quantizeDistribution ha T)).IsLocallyCkHolderAt k α x := by
  have hB := Symbol.isLocallyMemBesovAt_mapCLM_quantizeDistribution ha
    (fun ℓ' ↦ (h ℓ').isLocallyMemBesovAt default) ℓ (p := ∞) (q := ∞)
  rw [← hkl, add_right_comm, add_sub_cancel_right] at hB
  exact hB.isLocallyCkHolderAt hα0 hα1

end Distribution
