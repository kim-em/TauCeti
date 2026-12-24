/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local.Little
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Besov
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudodifferential operators on the little Besov and little Hölder–Zygmund spaces

The little Besov space $`b^s_{p,\infty}` is the closure of the Schwartz functions in the Besov space
$`B^s_{p,\infty}` ({name}`TemperedDistribution.MemLittleBesov`). For $`p < \infty` it consists of
the elements of $`B^s_{p,\infty}` whose weighted Littlewood–Paley blocks $`2^{js} \|\Delta_j u\|_p`
tend to zero. For $`p = \infty` it is the little Hölder–Zygmund space $`c^s`: at positive
non-integer orders $`k + \alpha` its elements are the $`C^{k,\alpha}` functions whose $`k`-th
derivative has vanishing small-scale $`\alpha`-Hölder modulus and which vanish at infinity
({name (scope := "TauCeti.Analysis.Holder.Zygmund.Little")}`TauCeti.BesovSpace.mem_littleBesov_iff_memLittleHolder_and_tendsto_cocompact`),
the second condition being automatic for the compactly supported cut-offs $`\psi T` of the local
statements below. This file restricts the local Besov mapping and elliptic regularity of properly
supported operators to these closed subspaces.

* *Local mapping on distributions.* If $`\operatorname{Op}(a)` has kernel supported within distance
  $`R` of the diagonal, so that it acts on all distributions
  ({name}`TauCeti.Symbol.quantizeDistribution`), and $`T` is $`b^s_{p,\infty}` near $`x`, then
  $`\operatorname{Op}(a) T` is $`b^{s - m}_{p,\infty}` near $`x`
  ({forward}`TauCeti.Symbol.isLocallyMemLittleBesovAt_quantizeDistribution`). No regularity of $`T`
  away from $`x` is needed, since $`\operatorname{Op}(a)` is pseudolocal. The same holds for the
  transpose $`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))`, which is how
  pseudodifferential operators between vector bundles act on distributional sections read in charts:
  {forward (full := TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemLittleBesovAt)}`Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemLittleBesovAt`,
  in the namespace TauCeti.
* *Local elliptic regularity on distributions.* If moreover $`a` has a formal left parametrix, then
  $`\operatorname{Op}(a) T \in b^s_{p,\infty}` near $`x` implies $`T \in b^{s + m}_{p,\infty}` near
  $`x`, for every $`1 \le p \le \infty`, with no a priori regularity of $`T`
  ({forward}`Distribution.IsLocallyMemLittleBesovAt.of_quantizeDistribution`). Every symbol elliptic
  above some radius
  ({forward}`TauCeti.Symbol.IsEllipticAbove.isLocallyMemLittleBesovAt_of_quantizeDistribution`) and
  every elliptic classical symbol
  ({forward}`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemLittleBesovAt_of_quantizeDistribution`)
  qualifies.
* *Systems.* Both statements hold for symbols with values in the continuous $`\mathbb{C}`-linear
  maps from $`V` to $`W`, for finite-dimensional complex inner product spaces $`V` and $`W`, acting
  on $`V`-valued distributions, which are $`b^s_{p,\infty}` near $`x` when each of their components
  $`\mathcal{l} \circ T` is: the local mapping
  ({forward}`TauCeti.Symbol.isLocallyMemLittleBesovAt_mapCLM_quantizeDistribution`) entry by entry,
  and the local elliptic regularity
  ({forward}`Distribution.isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution`, with the
  corollaries
  {forward}`TauCeti.Symbol.IsEllipticAbove.isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution`
  and
  {forward}`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution`),
  of which the scalar statement is the case $`V = W = \mathbb{C}`.

## The argument

The global inputs are the little Besov mapping of symbols with uniform estimates
({name}`TemperedDistribution.MemLittleBesov.quantizeTempered`, in
{module}`TauCeti.Analysis.Pseudodifferential.BesovSpace`) and interior regularity of systems on the
little Besov spaces: if $`\psi` is a compactly supported cutoff and $`c` is a symbol with compact
spatial support which agrees with $`a` near the support of $`\psi`, then
$`u \in H^r(\mathbb{R}^n; V)` and $`\operatorname{Op}(c) u \in b^s_{p,\infty}` give
$`\psi u \in b^{s + m}_{p,\infty}`
({name}`TauCeti.Symbol.memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeSobolev`, in
{module}`TauCeti.Analysis.Pseudodifferential.InteriorRegularity`). No little Besov regularity of
$`u` is needed there, since the remainder of the local parametrix maps $`u` to a compactly supported
smooth function; this is why every $`1 \le p \le \infty` is allowed. Local elliptic regularity then
follows from the localization step shared with the Besov scale
({name}`Distribution.exists_eventually_eq_one_and_forall_cutoffTempered_of_quantizeDistribution`),
which provides some $`u \in H^r(\mathbb{R}^n; V)` whose coordinates are the cut-off components of
$`T`.

For the local mapping theorem, write $`T = \chi T + (T - \chi T)` with $`\chi` equal to one near
$`x` and supported where $`T` is $`b^s_{p,\infty}`: $`\operatorname{Op}(a)` maps
$`\chi T \in b^s_{p,\infty}` locally into $`b^{s - m}_{p,\infty}`, and
$`\operatorname{Op}(a) (T - \chi T)` is smooth near $`x` since $`T - \chi T` vanishes there and
$`\operatorname{Op}(a)` is pseudolocal.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces) and
  (4.6)–(4.11) (local elliptic regularity by the parametrix).
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, §2.7 (the closure of the Schwartz functions in $`B^s_{p,\infty}`).
-/

public section

noncomputable section

open Set TopologicalSpace TemperedDistribution
open scoped ContDiff Distributions ENNReal NNReal SchwartzMap Topology

namespace Distribution

open TauCeti TauCeti.Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
  {φ : ContDiffBump (0 : CoordinateSpace n)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
  {x : CoordinateSpace n}

/-- *Properly supported operators map $`b^{s + m}_{p,\infty}` locally to $`b^s_{p,\infty}`.* If
$`\operatorname{Op}(a)` has order {lean}`m` and kernel supported within distance {lean}`R` of the
diagonal, and {lean}`T` is $`b^{s + m}_{p,\infty}` near every point of the closed
{lean}`R`-neighbourhood of the support of a test function {lean}`ψ`, then
$`\psi \operatorname{Op}(a) T \in b^s_{p,\infty}`. -/
theorem memLittleBesov_cutoffTempered_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (h : ∀ y ∈ Metric.cthickening R (tsupport ψ), T.IsLocallyMemLittleBesovAt φ (s + m) p y) :
    ((quantizeDistribution ha T).cutoffTempered ψ).MemLittleBesov φ s p := by
  obtain ⟨χ, hχ1, hχU⟩ :=
    TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (Ω := ⊤)
      (ψ.hasCompactSupport.isCompact.cthickening (r := R))
      ((isOpen_setOf_isLocallyMemLittleBesovAt φ _ p T).mem_nhdsSet.2 h) (by simp)
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hca (x ξ : CoordinateSpace n) := coefficient_smulLeft ψ.contDiff a (x, ξ)
  rw [← quantizeTempered_cutoffTempered ha hc.isUniform hca
    (fun x hx ↦ hχ1.self_of_nhdsSet x hx) T]
  simpa using (memLittleBesov_cutoffTempered_of_forall_isLocallyMemLittleBesovAt
    fun y hy ↦ hχU hy).quantizeTempered hc.isUniform

/-! ### Systems -/

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- *Local elliptic regularity of properly supported systems on little Besov spaces.* Let {lean}`a`
be a symbol of order {lean}`m` with values in {lean}`V →L[ℂ] W`, for finite-dimensional complex
inner product spaces {lean}`V` and {lean}`W`, whose quantization has kernel supported within
distance {lean}`R` of the diagonal, and let {lean}`a` have a formal left parametrix {lean}`b`,
$`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`. If every component
$`\mathcal{l} \circ \operatorname{Op}(a) T` of $`\operatorname{Op}(a) T` is $`b^s_{p,\infty}` near
{lean}`x`, for a {lean}`V`-valued distribution {lean}`T`, then every component
$`\mathcal{l} \circ T` of {lean}`T` is $`b^{s + m}_{p,\infty}` near {lean}`x`, for every
$`1 \le p \le \infty`. -/
theorem isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n W V (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)}
    (h : ∀ ℓ : W →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemLittleBesovAt φ s p x)
    (ℓ : V →L[ℂ] ℂ) :
    (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemLittleBesovAt φ (s + m) p x := by
  set bV := Module.finBasis ℂ V
  set bW := Module.finBasis ℂ W
  -- Interior regularity on `b^s_{p,∞}` places `φ₀ (c_j ∘ T)` in `b^{s + m}_{p,∞}`.
  obtain ⟨φ₀, hφ₀x, hφ₀⟩ :=
    exists_eventually_eq_one_and_forall_cutoffTempered_of_quantizeDistribution bV bW ha
      (P := (·.MemLittleBesov φ s p)) (Q := (·.MemLittleBesov φ (s + m) p)) Filter.univ_mem
      (fun k ↦ (isLocallyMemLittleBesovAt_iff.1 (h (bW.coord k).toContinuousLinearMap)).imp
        fun _ ⟨hU', _, hU's⟩ ↦ ⟨hU', hU's⟩)
      fun ψ _ _ _ hφSc hpa _ u hv _ ↦
        (memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeSobolev hab hφSc
          (hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a) hpa u
          ((memLittleBesov_iff_forall_postcomp_coord bW).2 hv)).postcomp _
  have hj (j : Fin (Module.finrank ℂ V)) :
      (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).IsLocallyMemLittleBesovAt
        φ (s + m) p x :=
    isLocallyMemLittleBesovAt_iff_exists_memLittleBesov_cutoffTempered.2 ⟨φ₀, hφ₀x, hφ₀ j⟩
  rw [mapCLM_eq_sum_basis bV]
  exact IsLocallyMemLittleBesovAt.sum (mem_univ x) fun j _ ↦ (hj j).smul _

end Vector

/-- *Local elliptic regularity of properly supported operators on little Besov spaces.* Let
$`\operatorname{Op}(a)` have order {lean}`m` and kernel supported within distance {lean}`R` of the
diagonal, and let {lean}`a` have a formal left parametrix {lean}`b`,
$`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`. If $`\operatorname{Op}(a) T` is
$`b^s_{p,\infty}` near {lean}`x` for a distribution {lean}`T`, then {lean}`T` is
$`b^{s + m}_{p,\infty}` near {lean}`x`, for every $`1 \le p \le \infty`. This is the scalar case of
{name}`Distribution.isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution`. -/
theorem IsLocallyMemLittleBesovAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (h : (quantizeDistribution ha T).IsLocallyMemLittleBesovAt φ s p x) :
    T.IsLocallyMemLittleBesovAt φ (s + m) p x := by
  -- The components `ℓ ∘ S` of a complex distribution `S` are the multiples `ℓ 1 • S`.
  have h' := isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution ha hab
    (fun ℓ ↦ by rw [mapCLM_restrictScalars_eq_smul]; exact h.smul _) (.id ℂ ℂ)
  rwa [mapCLM_restrictScalars_eq_smul, ContinuousLinearMap.id_apply, one_smul] at h'

end Distribution

namespace TauCeti

variable {n : ℕ} {m R : ℝ} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {x : CoordinateSpace n}
  {s : ℝ} {φ : ContDiffBump (0 : CoordinateSpace n)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Properly supported operators shift local little Besov regularity at each point.* If
$`\operatorname{Op}(a)` has order {lean}`m` and kernel supported within distance {lean}`R` of the
diagonal, and the distribution {lean}`T` is $`b^s_{p,\infty}` near {lean}`x`, then
$`\operatorname{Op}(a) T` is $`b^{s - m}_{p,\infty}` near {lean}`x`. No regularity of {lean}`T` away
from {lean}`x` is assumed: $`\operatorname{Op}(a)` is pseudolocal
({name}`TauCeti.Symbol.singularSupport_quantizeDistribution_subset`). -/
theorem Symbol.isLocallyMemLittleBesovAt_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (ha : a.HasNearDiagonalKernel R) (h : T.IsLocallyMemLittleBesovAt φ s p x) :
    (quantizeDistribution ha T).IsLocallyMemLittleBesovAt φ (s - m) p x :=
  quantizeDistribution_of_forall_cutoffTempered ha (fun _ _ ↦ .add)
    (fun _ ↦ Distribution.isLocallyMemLittleBesovAt_of_notMem_singularSupport trivial)
    (Distribution.isOpen_setOf_isLocallyMemLittleBesovAt φ s p T) h fun χ hχ ↦
      -- The cut-off `χ T` lies in `b^s_{p,∞}`, so `Op(a) (χ T)` is `b^{s - m}_{p,∞}` everywhere.
      Distribution.isLocallyMemLittleBesovAt_iff.2 ⟨univ, Filter.univ_mem, fun _ _ ↦ trivial,
        fun _ _ ↦ Distribution.memLittleBesov_cutoffTempered_quantizeDistribution ha fun _ _ ↦ by
          rw [sub_add_cancel]
          exact (Distribution.memLittleBesov_cutoffTempered_of_forall_isLocallyMemLittleBesovAt
            fun _ hz ↦ hχ hz).isLocallyMemLittleBesovAt_toDistribution trivial⟩

/-- *The transpose of a properly supported operator shifts local little Besov regularity.* Let
{lean}`T` be a distribution on $`\mathbb{R}^n` and {lean}`a` a scalar symbol of order {lean}`m`
whose quantization has kernel supported within distance {lean}`R` of the diagonal. The transpose
$`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` of the real part of
$`\operatorname{Op}(a)` is a distribution $`D`, which is $`b^{s - m}_{p,\infty}` near every point
near which {lean}`T` is $`b^s_{p,\infty}`. Indeed $`D` is the average of the quantization on
distributions of the adjoint symbol, of order {lean}`m`, applied to {lean}`T` and of the conjugate
of the same quantization applied to the conjugate of {lean}`T`
({name}`TauCeti.Symbol.smul_add_apply_eq_re_quantizeTestFunctionCLM`). -/
theorem Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemLittleBesovAt
    {a : Symbol n ℂ ℂ m} (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ', D φ' = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ')))) ∧
      ∀ (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
        (x : CoordinateSpace n), T.IsLocallyMemLittleBesovAt φ s p x →
          D.IsLocallyMemLittleBesovAt φ (s - m) p x :=
  let ⟨D, hD, h⟩ := exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_imp ha T
  ⟨D, hD, fun φ s p _ x hT ↦ h (P := (·.IsLocallyMemLittleBesovAt φ s p x))
    (Q := (·.IsLocallyMemLittleBesovAt φ (s - m) p x))
    (isLocallyMemLittleBesovAt_quantizeDistribution ·)
    Distribution.isLocallyMemLittleBesovAt_conj_iff.2
    Distribution.isLocallyMemLittleBesovAt_conj_iff.2 .add (fun c _ h ↦ h.smul c) hT⟩

/-- *Local little Besov regularity for symbols elliptic above a radius.* If {lean}`a` is elliptic
above some radius and $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the
diagonal, then $`\operatorname{Op}(a) T \in b^s_{p,\infty}` near {lean}`x` implies
$`T \in b^{s + m}_{p,\infty}` near {lean}`x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemLittleBesovAt_of_quantizeDistribution
    {a : Symbol n ℂ ℂ m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (h : (quantizeDistribution ha T).IsLocallyMemLittleBesovAt φ s p x) :
    T.IsLocallyMemLittleBesovAt φ (s + m) p x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  h.of_quantizeDistribution ha hab

/-- *Local little Besov regularity for elliptic classical symbols.* If the classical symbol
{lean}`a` is elliptic and $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of
the diagonal, then $`\operatorname{Op}(a) T \in b^s_{p,\infty}` near {lean}`x` implies
$`T \in b^{s + m}_{p,\infty}` near {lean}`x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemLittleBesovAt_of_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (h : (Symbol.quantizeDistribution ha T).IsLocallyMemLittleBesovAt φ s p x) :
    T.IsLocallyMemLittleBesovAt φ (s + m) p x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  h.of_quantizeDistribution ha hab

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)}

/-- *Properly supported systems shift local little Besov regularity at each point.* Let {lean}`a` be
a symbol of order {lean}`m` with values in {lean}`V →L[ℂ] W`, for finite-dimensional complex inner
product spaces {lean}`V` and {lean}`W`, whose quantization has kernel supported within distance
{lean}`R` of the diagonal. If every component $`\mathcal{l} \circ T` of a {lean}`V`-valued
distribution {lean}`T` is $`b^s_{p,\infty}` near {lean}`x`, then every component
$`\mathcal{l} \circ \operatorname{Op}(a) T` of $`\operatorname{Op}(a) T` is $`b^{s - m}_{p,\infty}`
near {lean}`x`.
-/
theorem Symbol.isLocallyMemLittleBesovAt_mapCLM_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R)
    (h : ∀ ℓ : V →L[ℂ] ℂ,
      (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemLittleBesovAt φ s p x)
    (ℓ : W →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemLittleBesovAt φ (s - m) p x := by
  -- Each component of `Op(a) T` is a sum of scalar operators applied to components of `T`.
  rw [mapCLM_quantizeDistribution_eq_sum ha (Module.finBasis ℂ V) ℓ]
  exact Distribution.IsLocallyMemLittleBesovAt.sum (mem_univ x) fun j _ ↦
    isLocallyMemLittleBesovAt_quantizeDistribution _ (h _)

/-- *Local little Besov regularity for systems elliptic above a radius.* If the matrix-valued symbol
{lean}`a` is elliptic above some radius and $`\operatorname{Op}(a)` has kernel supported within
distance {lean}`R` of the diagonal, then for a {lean}`V`-valued distribution {lean}`T` whose
components $`\mathcal{l} \circ \operatorname{Op}(a) T` are all $`b^s_{p,\infty}` near {lean}`x`,
every component $`\mathcal{l} \circ T` is $`b^{s + m}_{p,\infty}` near {lean}`x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution
    {a : Symbol n V W m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemLittleBesovAt φ s p x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemLittleBesovAt φ (s + m) p x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  Distribution.isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution ha hab h ℓ

/-- *Local little Besov regularity for elliptic classical systems.* If the matrix-valued classical
symbol {lean}`a` is elliptic and $`\operatorname{Op}(a)` has kernel supported within distance
{lean}`R` of the diagonal, then for a {lean}`V`-valued distribution {lean}`T` whose components
$`\mathcal{l} \circ \operatorname{Op}(a) T` are all $`b^s_{p,\infty}` near {lean}`x`, every
component $`\mathcal{l} \circ T` is $`b^{s + m}_{p,\infty}` near {lean}`x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution
    {a : ClassicalSymbol n V W m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (Symbol.quantizeDistribution ha T)).IsLocallyMemLittleBesovAt φ s p x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemLittleBesovAt φ (s + m) p x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  Distribution.isLocallyMemLittleBesovAt_mapCLM_of_quantizeDistribution ha hab h ℓ

end Vector

end TauCeti
