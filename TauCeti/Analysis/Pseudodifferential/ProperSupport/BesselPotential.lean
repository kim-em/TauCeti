/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.EllipticRegularity
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Microlocality
import scripts.DocRoles

set_option doc.verso true

/-!
# Properly supported pseudodifferential operators on $`H^{s,p}`

Let $`a` be a scalar symbol of order $`m` on $`\mathbb{R}^n` whose quantization has kernel supported
within distance $`R` of the diagonal ({name}`TauCeti.Symbol.HasNearDiagonalKernel` for $`a` and
$`R`), so that $`\operatorname{Op}(a)` acts on all distributions $`T \in \mathcal{D}'(\mathbb{R}^n)`
({name}`TauCeti.Symbol.quantizeDistribution`), and let $`1 < p < \infty`. This file proves the local
mapping and the local elliptic regularity of $`\operatorname{Op}(a)` on the $`L^p` Bessel-potential
scale $`H^{s,p}`, in the sense of {name}`Distribution.IsLocallyMemSobolevAt`.

* *Local mapping.* If $`T` is $`H^{s + m,p}` near every point of the closed $`R`-neighbourhood of
  the support of a test function $`\psi`, then $`\psi \operatorname{Op}(a) T \in H^{s,p}`
  ({forward}`Distribution.memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt`).
  Pointwise: if $`T` is $`H^{s,p}` near $`x`, then $`\operatorname{Op}(a) T` is $`H^{s - m,p}` near
  $`x` ({forward}`TauCeti.Symbol.isLocallyMemSobolevAt_quantizeDistribution`), since
  $`\operatorname{Op}(a)` is pseudolocal. The same holds for the transpose
  $`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` of the real part of
  $`\operatorname{Op}(a)`
  ({forward}`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemSobolevAt`),
  the Euclidean step of the order shift between vector bundles.
* *Local elliptic regularity.* If $`a` has a formal left parametrix $`b`,
  $`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`, then

  $`\operatorname{Op}(a) T \in H^{s,p}` near $`x` ⟹ $`T \in H^{s + m,p}` near $`x`,

  with no a priori regularity of $`T`
  ({forward}`Distribution.IsLocallyMemSobolevAt.of_quantizeDistribution`). Every symbol elliptic
  above some radius
  ({forward}`TauCeti.Symbol.IsEllipticAbove.isLocallyMemSobolevAt_of_quantizeDistribution`) and
  every elliptic classical symbol
  ({forward}`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemSobolevAt_of_quantizeDistribution`)
  qualifies.
* *Systems.* Both statements hold for symbols with values in continuous $`\mathbb{C}`-linear maps
  from $`V` to $`W`, for finite-dimensional complex inner product spaces $`V` and $`W`, acting on
  $`V`-valued distributions, which are $`H^{s,p}` near $`x` when each of their components
  $`\mathcal{l} \circ T` is. In a local frame, an operator between vector bundles has such a symbol.
  The local mapping ({forward}`TauCeti.Symbol.isLocallyMemSobolevAt_mapCLM_quantizeDistribution`)
  holds entry by entry. The local elliptic regularity
  ({forward}`Distribution.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution`, with the
  corollaries
  {forward}`TauCeti.Symbol.IsEllipticAbove.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution` and
  {forward}`TauCeti.ClassicalSymbol.IsElliptic.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution`)
  does not, since a component of $`\operatorname{Op}(a) T` involves every component of $`T`; the
  scalar statement is its case $`V = W = \mathbb{C}`.

For $`p = 2` these are the statements on the Sobolev scale $`H^s`
({name (scope := "TauCeti.Analysis.Pseudodifferential.ProperSupport.LocalSobolev")}`TauCeti.Symbol.isLocallySobolevAt_quantizeDistribution`,
{name}`Distribution.IsLocallySobolevAt.of_quantizeDistribution`), and on the Besov scale they are
{name (scope := "TauCeti.Analysis.Pseudodifferential.ProperSupport.Besov")}`Distribution.memBesov_cutoffTempered_quantizeDistribution`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.ProperSupport.Besov")}`Distribution.IsLocallyMemBesovAt.of_quantizeDistribution`.

## The argument

Both directions reduce to tempered distributions as on the other scales. For a test function $`\psi`
and a cutoff $`\chi` equal to one on the closed $`R`-neighbourhood of its support,
$`\operatorname{Op}(\psi a) (\chi T) = \psi \operatorname{Op}(a) T`
({name}`TauCeti.Symbol.quantizeTempered_cutoffTempered`), and $`\psi a` has compact spatial support.
The mapping then follows from the $`H^{s,p}` mapping of such symbols on tempered distributions
({name}`TemperedDistribution.MemSobolev.quantizeTempered`). The regularity follows as on the Besov
scale ({module -checked}`TauCeti.Analysis.Pseudodifferential.ProperSupport.Besov`): some
$`u \in H^r(\mathbb{R}^n; V)` has the cut-off components of $`T` as coordinates, and interior
regularity of systems on $`H^{s,p}`
({name}`TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev_of_one_lt`) applies to
it. The order $`r` plays no role, since the remainder of the local parametrix is smoothing.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (4.6)–(4.11) (local elliptic regularity by the parametrix), and Lecture II,
  (3.1)–(3.8) (the $`H^{s,p}` estimates).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open Metric Set TopologicalSpace TemperedDistribution
open scoped ContDiff Distributions ENNReal SchwartzMap Topology

namespace Distribution

open TauCeti TauCeti.Symbol

variable {n : ℕ} {m R : ℝ} {a : Symbol n ℂ ℂ m} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Properly supported operators map $`H^{s + m,p}` locally to $`H^{s,p}`.* Let $`1 < p < \infty`.
If $`\operatorname{Op}(a)` has order {lean}`m` and kernel supported within distance {lean}`R` of the
diagonal, and {lean}`T` is $`H^{s + m,p}` near every point of the closed {lean}`R`-neighbourhood of
the support of a test function {lean}`ψ`, then $`\psi \operatorname{Op}(a) T \in H^{s,p}`. -/
theorem memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt
    (ha : a.HasNearDiagonalKernel R) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)} {s : ℝ}
    (h : ∀ y ∈ cthickening R (tsupport ψ), T.IsLocallyMemSobolevAt (s + m) p y) :
    ((quantizeDistribution ha T).cutoffTempered ψ).MemSobolev s p := by
  obtain ⟨χ, hχ1, hχU⟩ :=
    TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (Ω := ⊤)
      (ψ.hasCompactSupport.isCompact.cthickening (r := R))
      ((isOpen_setOf_isLocallyMemSobolevAt _ p T).mem_nhdsSet.2 h) (by simp)
  have hc := hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a
  have hca (x ξ : CoordinateSpace n) := coefficient_smulLeft ψ.contDiff a (x, ξ)
  rw [← quantizeTempered_cutoffTempered ha hc.isUniform hca
    (fun x hx ↦ hχ1.self_of_nhdsSet x hx) T]
  simpa using (memSobolev_cutoffTempered_of_forall_isLocallyMemSobolevAt
    fun y hy ↦ hχU hy).quantizeTempered (hc.hasBesselPotentialSpaceExtension hp hp_top) hp_top

/-! ### Systems -/

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- *Local elliptic regularity of properly supported systems on $`H^{s,p}`.* Let $`1 < p < \infty`,
let {lean}`a` be a symbol of order {lean}`m` with values in {lean}`V →L[ℂ] W`, for
finite-dimensional complex inner product spaces {lean}`V` and {lean}`W`, whose quantization has
kernel supported within distance {lean}`R` of the diagonal, and let {lean}`a` have a formal left
parametrix {lean}`b`, $`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`. If every component
$`\mathcal{l} \circ \operatorname{Op}(a) T` of $`\operatorname{Op}(a) T` is $`H^{s,p}` near
{lean}`x`, for a {lean}`V`-valued distribution {lean}`T`, then every component
$`\mathcal{l} \circ T` of {lean}`T` is $`H^{s + m,p}` near {lean}`x`. -/
theorem isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) {b : Symbol n W V (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ V))) (b.sharpTerm a))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)}
    {x : CoordinateSpace n} {s : ℝ}
    (h : ∀ ℓ : W →L[ℂ] ℂ, (mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemSobolevAt s p x)
    (ℓ : V →L[ℂ] ℂ) :
    (mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemSobolevAt (s + m) p x := by
  set bV := Module.finBasis ℂ V
  set bW := Module.finBasis ℂ W
  -- Interior regularity on `H^{s,p}` places `φ₀ (c_j ∘ T)` in `H^{s + m,p}`.
  obtain ⟨φ₀, hφ₀x, hφ₀⟩ :=
    exists_eventually_eq_one_and_forall_cutoffTempered_of_quantizeDistribution bV bW ha
      (P := (·.MemSobolev s p)) (Q := (·.MemSobolev (s + m) p)) Filter.univ_mem
      (fun k ↦ (isLocallyMemSobolevAt_iff.1 (h (bW.coord k).toContinuousLinearMap)).imp
        fun _ ⟨hU', _, hU's⟩ ↦ ⟨hU', hU's⟩)
      fun ψ _ _ _ hφSc hpa _ u hv _ ↦
        (memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev_of_one_lt hab hφSc
          (hasCompactSpatialSupport_smulLeft ψ.contDiff ψ.hasCompactSupport a) hpa hp hp_top u
          ((memSobolev_iff_forall_postcomp_coord bW).2 hv)).postcomp _
  have hj (j : Fin (Module.finrank ℂ V)) :
      (mapCLM ((bV.coord j).toContinuousLinearMap.restrictScalars ℝ) T).IsLocallyMemSobolevAt
        (s + m) p x :=
    (isLocallyMemSobolevAt_iff_exists_memSobolev_cutoffTempered hp hp_top).2
      ⟨φ₀, by simp [hφ₀x.self_of_nhds], hφ₀ j⟩
  rw [mapCLM_eq_sum_basis bV]
  exact IsLocallyMemSobolevAt.sum (mem_univ x) fun j _ ↦ (hj j).smul _

end Vector

/-- *Local elliptic regularity of properly supported operators on $`H^{s,p}`.* Let
$`\operatorname{Op}(a)` have order {lean}`m` and kernel supported within distance {lean}`R` of the
diagonal, let {lean}`a` have a formal left parametrix {lean}`b`,
$`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`, and let $`1 < p < \infty`. If
$`\operatorname{Op}(a) T` is $`H^{s,p}` near {lean}`x` for a distribution {lean}`T`, then {lean}`T`
is $`H^{s + m,p}` near {lean}`x`. This is the scalar case of
{name}`Distribution.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution`. -/
theorem IsLocallyMemSobolevAt.of_quantizeDistribution (ha : a.HasNearDiagonalKernel R)
    {b : Symbol n ℂ ℂ (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k)
      (inclusion (by simp) (const (.id ℂ ℂ))) (b.sharpTerm a))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {x : CoordinateSpace n} {s : ℝ}
    (h : (quantizeDistribution ha T).IsLocallyMemSobolevAt s p x) :
    T.IsLocallyMemSobolevAt (s + m) p x := by
  -- The components `ℓ ∘ S` of a complex distribution `S` are the multiples `ℓ 1 • S`.
  have h' := isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution ha hab hp hp_top
    (fun ℓ ↦ by rw [mapCLM_restrictScalars_eq_smul]; exact h.smul _) (.id ℂ ℂ)
  rwa [mapCLM_restrictScalars_eq_smul, ContinuousLinearMap.id_apply, one_smul] at h'

end Distribution

namespace TauCeti

variable {n : ℕ} {m R : ℝ} {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)} {x : CoordinateSpace n}
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Properly supported operators shift local $`H^{s,p}` regularity at each point.* Let
$`1 < p < \infty`. If $`\operatorname{Op}(a)` has order {lean}`m` and kernel supported within
distance {lean}`R` of the diagonal, and the distribution {lean}`T` is $`H^{s,p}` near {lean}`x`,
then $`\operatorname{Op}(a) T` is $`H^{s - m,p}` near {lean}`x`. Unlike
{name}`Distribution.memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt`,
no regularity of {lean}`T` away from {lean}`x` is assumed: $`\operatorname{Op}(a)` is pseudolocal
({name}`TauCeti.Symbol.singularSupport_quantizeDistribution_subset`). -/
theorem Symbol.isLocallyMemSobolevAt_quantizeDistribution {a : Symbol n ℂ ℂ m}
    (ha : a.HasNearDiagonalKernel R) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : T.IsLocallyMemSobolevAt s p x) :
    (quantizeDistribution ha T).IsLocallyMemSobolevAt (s - m) p x :=
  quantizeDistribution_of_forall_cutoffTempered ha (fun _ _ ↦ .add)
    (fun _ ↦ Distribution.isLocallyMemSobolevAt_of_notMem_singularSupport trivial)
    (Distribution.isOpen_setOf_isLocallyMemSobolevAt s p T) h fun χ hχ ↦
      -- The cut-off `χ T` lies in `H^{s,p}`, so `Op(a) (χ T)` is `H^{s - m,p}` everywhere.
      Distribution.isLocallyMemSobolevAt_iff.2 ⟨univ, Filter.univ_mem, fun _ _ ↦ trivial, fun _ _ ↦
        Distribution.memSobolev_cutoffTempered_quantizeDistribution_of_forall_isLocallyMemSobolevAt
          ha hp hp_top fun _ _ ↦ by
            rw [sub_add_cancel]
            exact (Distribution.memSobolev_cutoffTempered_of_forall_isLocallyMemSobolevAt
              fun _ hz ↦ hχ hz).isLocallyMemSobolevAt_toDistribution hp hp_top trivial⟩

/-- *The transpose of a properly supported operator shifts local $`H^{s,p}` regularity.* Let
{lean}`T` be a distribution on $`\mathbb{R}^n` and {lean}`a` a scalar symbol of order {lean}`m`
whose quantization has kernel supported within distance {lean}`R` of the diagonal. The transpose
$`\varphi \mapsto T (\operatorname{Re} (\operatorname{Op}(a) \varphi))` of the real part of
$`\operatorname{Op}(a)` is a distribution $`D`, which for $`1 < p < \infty` is $`H^{s - m,p}` near
every point near which {lean}`T` is $`H^{s,p}`. -/
theorem Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isLocallyMemSobolevAt
    {a : Symbol n ℂ ℂ m} (ha : a.HasNearDiagonalKernel R)
    (T : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ, D φ = T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (quantizeTestFunctionCLM ha (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)))) ∧
      ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ (∞ : ℝ≥0∞) → ∀ x : CoordinateSpace n,
        T.IsLocallyMemSobolevAt s p x → D.IsLocallyMemSobolevAt (s - m) p x :=
  let ⟨D, hD, h⟩ := exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_imp ha T
  ⟨D, hD, fun s p _ hp hp_top x hT ↦ h (P := (·.IsLocallyMemSobolevAt s p x))
    (Q := (·.IsLocallyMemSobolevAt (s - m) p x))
    (isLocallyMemSobolevAt_quantizeDistribution · hp hp_top)
    Distribution.isLocallyMemSobolevAt_conj_iff.2 Distribution.isLocallyMemSobolevAt_conj_iff.2
    .add (fun c _ h ↦ h.smul c) hT⟩

/-- *Local $`H^{s,p}` regularity for symbols elliptic above a radius.* If {lean}`a` is elliptic
above some radius, $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the
diagonal and $`1 < p < \infty`, then $`\operatorname{Op}(a) T \in H^{s,p}` near {lean}`x` implies
$`T \in H^{s + m,p}` near {lean}`x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemSobolevAt_of_quantizeDistribution
    {a : Symbol n ℂ ℂ m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : (quantizeDistribution ha T).IsLocallyMemSobolevAt s p x) :
    T.IsLocallyMemSobolevAt (s + m) p x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  h.of_quantizeDistribution ha hab hp hp_top

/-- *Local $`H^{s,p}` regularity for elliptic classical symbols.* If the classical symbol {lean}`a`
is elliptic, $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R` of the diagonal
and $`1 < p < \infty`, then $`\operatorname{Op}(a) T \in H^{s,p}` near {lean}`x` implies
$`T \in H^{s + m,p}` near {lean}`x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemSobolevAt_of_quantizeDistribution
    {a : ClassicalSymbol n ℂ ℂ m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : (Symbol.quantizeDistribution ha T).IsLocallyMemSobolevAt s p x) :
    T.IsLocallyMemSobolevAt (s + m) p x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  h.of_quantizeDistribution ha hab hp hp_top

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {T : 𝓓'((⊤ : Opens (CoordinateSpace n)), V)}

/-- *Properly supported systems shift local $`H^{s,p}` regularity at each point.* Let
$`1 < p < \infty` and let {lean}`a` be a symbol of order {lean}`m` with values in {lean}`V →L[ℂ] W`,
for finite-dimensional complex inner product spaces {lean}`V` and {lean}`W`, whose quantization has
kernel supported within distance {lean}`R` of the diagonal. If every component
$`\mathcal{l} \circ T` of a {lean}`V`-valued distribution {lean}`T` is $`H^{s,p}` near {lean}`x`,
then every component $`\mathcal{l} \circ \operatorname{Op}(a) T` of $`\operatorname{Op}(a) T` is
$`H^{s - m,p}` near {lean}`x`. -/
theorem Symbol.isLocallyMemSobolevAt_mapCLM_quantizeDistribution {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel R) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : ∀ ℓ : V →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemSobolevAt s p x)
    (ℓ : W →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemSobolevAt (s - m) p x := by
  -- Each component of `Op(a) T` is a sum of scalar operators applied to components of `T`.
  rw [mapCLM_quantizeDistribution_eq_sum ha (Module.finBasis ℂ V) ℓ]
  exact Distribution.IsLocallyMemSobolevAt.sum (mem_univ x) fun j _ ↦
    isLocallyMemSobolevAt_quantizeDistribution _ hp hp_top (h _)

/-- *Local $`H^{s,p}` regularity for systems elliptic above a radius.* If the matrix-valued symbol
{lean}`a` is elliptic above some radius, $`\operatorname{Op}(a)` has kernel supported within
distance {lean}`R` of the diagonal and $`1 < p < \infty`, then for a {lean}`V`-valued distribution
{lean}`T` whose components $`\mathcal{l} \circ \operatorname{Op}(a) T` are all $`H^{s,p}` near
{lean}`x`, every component $`\mathcal{l} \circ T` is $`H^{s + m,p}` near {lean}`x`. -/
theorem Symbol.IsEllipticAbove.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution
    {a : Symbol n V W m} {R' : ℝ} (hell : a.IsEllipticAbove R') (ha : a.HasNearDiagonalKernel R)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (quantizeDistribution ha T)).IsLocallyMemSobolevAt s p x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemSobolevAt (s + m) p x :=
  let ⟨_, hab, _⟩ := hell.exists_isAsymptoticSum_sharpTerm
  Distribution.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution ha hab hp hp_top h ℓ

/-- *Local $`H^{s,p}` regularity for elliptic classical systems.* If the matrix-valued classical
symbol {lean}`a` is elliptic, $`\operatorname{Op}(a)` has kernel supported within distance {lean}`R`
of the diagonal and $`1 < p < \infty`, then for a {lean}`V`-valued distribution {lean}`T` whose
components $`\mathcal{l} \circ \operatorname{Op}(a) T` are all $`H^{s,p}` near {lean}`x`, every
component $`\mathcal{l} \circ T` is $`H^{s + m,p}` near {lean}`x`. -/
theorem ClassicalSymbol.IsElliptic.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution
    {a : ClassicalSymbol n V W m} (hell : a.IsElliptic) (ha : a.toSymbol.HasNearDiagonalKernel R)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (h : ∀ ℓ : W →L[ℂ] ℂ, (Distribution.mapCLM (ℓ.restrictScalars ℝ)
      (Symbol.quantizeDistribution ha T)).IsLocallyMemSobolevAt s p x)
    (ℓ : V →L[ℂ] ℂ) :
    (Distribution.mapCLM (ℓ.restrictScalars ℝ) T).IsLocallyMemSobolevAt (s + m) p x :=
  let ⟨_, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left
  Distribution.isLocallyMemSobolevAt_mapCLM_of_quantizeDistribution ha hab hp hp_top h ℓ

end Vector

end TauCeti
