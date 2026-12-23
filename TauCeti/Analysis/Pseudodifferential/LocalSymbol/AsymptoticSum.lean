/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.LocalSymbol.Classical
public import TauCeti.Analysis.Pseudodifferential.LocalSymbol.Topology
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# Asymptotic summation of symbols on an open set

Let $`U \subseteq \mathbb{R}^n` be open, let $`m_0 \ge m_1 \ge \cdots` be real orders tending to
$`-\infty` and let $`a_j` be symbols of order $`m_j` on $`U` ({name}`TauCeti.LocalSymbol`). This
file shows that they have an _asymptotic sum_ on $`U`: a symbol $`b` of order $`m_0` on $`U` such
that for every $`N` the remainder $`b - \sum_{j < N} a_j` is a symbol of order $`m_N` on $`U`
({forward}`TauCeti.LocalSymbol.IsAsymptoticSum`,
{forward}`TauCeti.LocalSymbol.exists_asymptoticSum`). It is unique modulo smoothing symbols on $`U`
({forward}`TauCeti.LocalSymbol.IsAsymptoticSum.isAsymptoticSum_iff_isSmoothing_sub`).

This is Borel's theorem for the symbols read in a chart of a manifold, whose estimates only hold on
the compact subsets of the chart domain $`U`. Such a symbol need not extend to a symbol on
$`\mathbb{R}^n`, so the asymptotic summation of symbols on $`\mathbb{R}^n`
({name}`TauCeti.Symbol.exists_asymptoticSum`) does not apply to it directly. It does apply after
localization. Choose smooth compactly supported functions $`\zeta_k` on $`U` which sum to $`1` on
$`U` and are locally finite there, and cutoffs $`\chi_k` on $`U` equal to $`1` on the support of
$`\zeta_k` ({name}`IsOpen.exists_contDiff_decomposition_cutoff`). The cut-off symbols $`\chi_k a_j`
extend to symbols on $`\mathbb{R}^n` ({name}`TauCeti.LocalSymbol.extend`), with an asymptotic sum
$`B_k` on $`\mathbb{R}^n`. Then $`b = \sum_k \zeta_k B_k` is an asymptotic sum on $`U`: near every
position of $`U` only finitely many $`\zeta_k` are nonzero, and there
$`b - \sum_{j < N} a_j = \sum_k \zeta_k (B_k - \sum_{j < N} \chi_k a_j)` is a finite sum of symbols
of order $`m_N` ({name}`TauCeti.LocalSymbol.ofEventuallyEq`).

The construction also works for continuous families $`a_j : T \to S^{m_j}(U)` over a compact space
$`T`, continuity being for the topology of the symbols on $`U`
({name}`TauCeti.LocalSymbol.instTopologicalSpace`): there is a continuous family $`b` whose
remainders $`b(\tau) - \sum_{j < N} a_j(\tau)` are continuous families of symbols of order $`m_N` on
$`U` ({forward}`TauCeti.LocalSymbol.exists_continuous_asymptoticSum`). The asymptotic sums
$`B_k(\tau)` on $`\mathbb{R}^n` are then chosen continuous in $`\tau`
({name}`TauCeti.Symbol.exists_continuous_asymptoticSum`). A cutoff $`\psi` with compact support in
$`U` meets only finitely many $`\zeta_k`, so $`\psi (b(\tau) - \sum_{j < N} a_j(\tau))` is a finite
sum of the continuous families $`\psi \zeta_k (B_k(\tau) - \sum_{j < N} \chi_k a_j(\tau))`, and this
is continuity on $`U` ({name}`TauCeti.LocalSymbol.continuous_iff_forall_continuous_extend`). Such
families arise from homotopies of symbols read in a chart.

Such a family $`b` is a _continuous asymptotic sum_ of the $`a_j`
({forward}`TauCeti.LocalSymbol.IsContinuousAsymptoticSum`), and these are unique modulo continuous
families of smoothing symbols on $`U` ({forward}`TauCeti.LocalSymbol.IsContinuousSmoothing`):
another family $`b'` is a continuous asymptotic sum of the $`a_j` exactly when $`b' - b` is
continuous into every class $`S^{m'}(U)`
({forward (full := TauCeti.LocalSymbol.IsContinuousAsymptoticSum.isContinuousAsymptoticSum_iff_isContinuousSmoothing_sub)}`LocalSymbol.IsContinuousAsymptoticSum.isContinuousAsymptoticSum_iff_isContinuousSmoothing_sub`).

Asymptotic sums commute with restriction to smaller open sets
({forward}`TauCeti.LocalSymbol.IsAsymptoticSum.restrict`), with restriction of symbols on
$`\mathbb{R}^n` ({forward}`TauCeti.Symbol.IsAsymptoticSum.restrict`), and with the cut-off extension
to $`\mathbb{R}^n` ({forward}`TauCeti.LocalSymbol.IsAsymptoticSum.extend`).

Applied to the cut-off terms $`\chi(\xi) a_{m-j}(x, \xi)` of homogeneous symbols on $`U`, asymptotic
summation constructs a classical symbol on $`U` with any prescribed homogeneous terms
({forward}`TauCeti.LocalClassicalSymbol.exists_term_eq`). So the homogeneous terms identify the
classical symbols of order $`m` on $`U` modulo the smoothing ones with all sequences of homogeneous
symbols of degrees $`m - j` on $`U` ({forward}`TauCeti.LocalClassicalSymbol.termsEquiv`), as on
$`\mathbb{R}^n` ({name}`TauCeti.ClassicalSymbol.termsEquiv`). Asymptotic summation on $`U` is what
turns formal expansions read in a chart, such as the inverse-symbol recursion of an elliptic
classical symbol on $`U`, into actual symbols on $`U`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Proposition 18.1.3.
* R. B. Melrose, _Introduction to Microlocal Analysis_, Chapter 2, Proposition 2.3 and
  (2.55)–(2.57).
* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (1.17).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace TauCeti

variable {n : ℕ} {U U' : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

namespace LocalSymbol

/-! ### Asymptotic sums -/

/-- A symbol {lean}`b` of order $`m_0` on {lean}`U` is an _asymptotic sum_ $`b \sim \sum_j a_j` of
symbols $`a_j` of orders $`m_j` on {lean}`U` if for every $`N` the remainder $`b - \sum_{j < N} a_j`
is a symbol of order $`m_N` on {lean}`U`. -/
def IsAsymptoticSum {m : ℕ → ℝ} (b : LocalSymbol U V W (m 0)) (a : ∀ j, LocalSymbol U V W (m j)) :
    Prop :=
  ∀ N, ∃ r : LocalSymbol U V W (m N),
    b.coefficient - ∑ j ∈ Finset.range N, (a j).coefficient = r.coefficient

theorem isAsymptoticSum_iff {m : ℕ → ℝ} {b : LocalSymbol U V W (m 0)}
    {a : ∀ j, LocalSymbol U V W (m j)} :
    b.IsAsymptoticSum a ↔ ∀ N, ∃ r : LocalSymbol U V W (m N),
      b.coefficient - ∑ j ∈ Finset.range N, (a j).coefficient = r.coefficient :=
  Iff.rfl

/-- Restricting an asymptotic sum on {lean}`U` and its terms to a smaller open set gives an
asymptotic sum there. -/
theorem IsAsymptoticSum.restrict {m : ℕ → ℝ} {b : LocalSymbol U V W (m 0)}
    {a : ∀ j, LocalSymbol U V W (m j)} (hb : b.IsAsymptoticSum a) (h : U' ≤ U) :
    (LocalSymbol.restrict h b).IsAsymptoticSum fun j => LocalSymbol.restrict h (a j) := fun N => by
  obtain ⟨r, hr⟩ := hb N
  refine ⟨LocalSymbol.restrict h r, funext fun ⟨x, ξ⟩ => ?_⟩
  by_cases hx : x ∈ U'
  · simpa [hx, Finset.sum_apply] using congrFun hr (x, ξ)
  · simp [hx, Finset.sum_apply]

/-- The cut-off extension to $`\mathbb{R}^n` of an asymptotic sum on {lean}`U` is an asymptotic sum
of the cut-off extensions of its terms. -/
theorem IsAsymptoticSum.extend {m : ℕ → ℝ} {b : LocalSymbol U V W (m 0)}
    {a : ∀ j, LocalSymbol U V W (m j)} (hb : b.IsAsymptoticSum a) {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) :
    (LocalSymbol.extend ψ hψ hψU b).IsAsymptoticSum fun j => LocalSymbol.extend ψ hψ hψU (a j) :=
  Symbol.isAsymptoticSum_iff.2 fun N => by
    obtain ⟨r, hr⟩ := hb N
    refine ⟨LocalSymbol.extend ψ hψ hψU r, funext fun p => ?_⟩
    simp [← hr, Finset.sum_apply, smul_sub, Finset.smul_sum]

/-! ### Continuous families of asymptotic sums -/

section Family

variable {T : Type*} [TopologicalSpace T]

/-- A family $`c : T \to S^m(U)` of symbols on {lean}`U` is a _continuous family of smoothing
symbols_ if for every real order $`m'` its coefficients are those of a continuous family
$`T \to S^{m'}(U)` of symbols of order $`m'` on {lean}`U`. Each $`c \tau` is then smoothing
({forward}`TauCeti.LocalSymbol.IsContinuousSmoothing.isSmoothing`), and {lean}`c` is continuous
({forward}`TauCeti.LocalSymbol.IsContinuousSmoothing.continuous`). -/
def IsContinuousSmoothing {m : ℝ} (c : T → LocalSymbol U V W m) : Prop :=
  ∀ m' : ℝ, ∃ s : T → LocalSymbol U V W m', Continuous s ∧
    ∀ τ, (s τ).coefficient = (c τ).coefficient

theorem isContinuousSmoothing_iff {m : ℝ} {c : T → LocalSymbol U V W m} :
    IsContinuousSmoothing c ↔ ∀ m' : ℝ, ∃ s : T → LocalSymbol U V W m', Continuous s ∧
      ∀ τ, (s τ).coefficient = (c τ).coefficient :=
  Iff.rfl

/-- The members of a continuous family of smoothing symbols on {lean}`U` are smoothing. -/
theorem IsContinuousSmoothing.isSmoothing {m : ℝ} {c : T → LocalSymbol U V W m}
    (hc : IsContinuousSmoothing c) (τ : T) : (c τ).IsSmoothing :=
  isSmoothing_iff.2 fun m' => (hc m').elim fun s hs => ⟨s τ, hs.2 τ⟩

/-- A continuous family of smoothing symbols on {lean}`U` is continuous. -/
theorem IsContinuousSmoothing.continuous {m : ℝ} {c : T → LocalSymbol U V W m}
    (hc : IsContinuousSmoothing c) : Continuous c := by
  obtain ⟨s, hs, hsc⟩ := hc m
  rwa [show s = c from funext fun τ => LocalSymbol.ext (hsc τ)] at hs

/-- A constant family is a continuous family of smoothing symbols on {lean}`U` exactly when its
value is smoothing. -/
@[simp]
theorem isContinuousSmoothing_const_iff [Nonempty T] {m : ℝ} {a : LocalSymbol U V W m} :
    IsContinuousSmoothing (fun _ : T => a) ↔ a.IsSmoothing := by
  refine ⟨fun h => h.isSmoothing (Classical.arbitrary T), fun h m' => ?_⟩
  obtain ⟨b, hb⟩ := isSmoothing_iff.1 h m'
  exact ⟨fun _ => b, continuous_const, fun _ => hb⟩

@[simp]
theorem isContinuousSmoothing_zero {m : ℝ} : IsContinuousSmoothing (0 : T → LocalSymbol U V W m) :=
  fun _ => ⟨0, continuous_const, fun _ => rfl⟩

theorem IsContinuousSmoothing.add {m : ℝ} {c d : T → LocalSymbol U V W m}
    (hc : IsContinuousSmoothing c) (hd : IsContinuousSmoothing d) :
    IsContinuousSmoothing (c + d) := fun m' => by
  obtain ⟨s, hs, hsc⟩ := hc m'
  obtain ⟨t, ht, htd⟩ := hd m'
  exact ⟨s + t, hs.add ht, fun τ => by simp [hsc, htd]⟩

theorem IsContinuousSmoothing.neg {m : ℝ} {c : T → LocalSymbol U V W m}
    (hc : IsContinuousSmoothing c) : IsContinuousSmoothing (-c) := fun m' => by
  obtain ⟨s, hs, hsc⟩ := hc m'
  exact ⟨-s, hs.neg, fun τ => by simp [hsc]⟩

theorem IsContinuousSmoothing.sub {m : ℝ} {c d : T → LocalSymbol U V W m}
    (hc : IsContinuousSmoothing c) (hd : IsContinuousSmoothing d) :
    IsContinuousSmoothing (c - d) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

theorem IsContinuousSmoothing.smul {m : ℝ} {c : T → LocalSymbol U V W m}
    (hc : IsContinuousSmoothing c) (z : ℂ) : IsContinuousSmoothing (z • c) := fun m' => by
  obtain ⟨s, hs, hsc⟩ := hc m'
  exact ⟨z • s, hs.const_smul z, fun τ => by simp [hsc]⟩

/-- A family of symbols on {lean}`U` is a continuous family of smoothing symbols exactly when its
negative is. -/
@[simp]
theorem isContinuousSmoothing_neg_iff {m : ℝ} {c : T → LocalSymbol U V W m} :
    IsContinuousSmoothing (-c) ↔ IsContinuousSmoothing c :=
  ⟨fun hc => neg_neg c ▸ hc.neg, IsContinuousSmoothing.neg⟩

/-- Including a continuous family of smoothing symbols on {lean}`U` into a higher order gives a
continuous family of smoothing symbols. -/
theorem IsContinuousSmoothing.inclusion {m m' : ℝ} {c : T → LocalSymbol U V W m}
    (hc : IsContinuousSmoothing c) (h : m ≤ m') :
    IsContinuousSmoothing fun τ => inclusion h (c τ) :=
  fun m'' => (hc m'').imp fun _ hs => ⟨hs.1, fun τ => by rw [hs.2, coefficient_inclusion]⟩

/-- Including a family of symbols on {lean}`U` into a higher order does not change whether it is a
continuous family of smoothing symbols. -/
@[simp]
theorem isContinuousSmoothing_inclusion_iff {m m' : ℝ} {c : T → LocalSymbol U V W m}
    {h : m ≤ m'} :
    (IsContinuousSmoothing fun τ => inclusion h (c τ)) ↔ IsContinuousSmoothing c :=
  ⟨fun hc m'' => (hc m'').imp fun _ hs => ⟨hs.1, fun τ => by rw [hs.2, coefficient_inclusion]⟩,
    (·.inclusion h)⟩

/-- A family $`b : T \to S^{m_0}(U)` of symbols on {lean}`U` is a _continuous asymptotic sum_
$`b \sim \sum_j a_j` of families $`a_j : T \to S^{m_j}(U)` if for every $`N` the remainders
$`b(\tau) - \sum_{j < N} a_j(\tau)` are the coefficients of a continuous family $`T \to S^{m_N}(U)`
of symbols of order $`m_N` on {lean}`U`. Then {lean}`b` is continuous
({forward}`TauCeti.LocalSymbol.IsContinuousAsymptoticSum.continuous`) and each $`b \tau` is an
asymptotic sum of the $`a_j \tau`
({forward}`TauCeti.LocalSymbol.IsContinuousAsymptoticSum.isAsymptoticSum`). -/
def IsContinuousAsymptoticSum {m : ℕ → ℝ} (b : T → LocalSymbol U V W (m 0))
    (a : ∀ j, T → LocalSymbol U V W (m j)) : Prop :=
  ∀ N, ∃ r : T → LocalSymbol U V W (m N), Continuous r ∧
    ∀ τ, (b τ).coefficient - ∑ j ∈ Finset.range N, (a j τ).coefficient = (r τ).coefficient

theorem isContinuousAsymptoticSum_iff {m : ℕ → ℝ} {b : T → LocalSymbol U V W (m 0)}
    {a : ∀ j, T → LocalSymbol U V W (m j)} :
    IsContinuousAsymptoticSum b a ↔ ∀ N, ∃ r : T → LocalSymbol U V W (m N), Continuous r ∧
      ∀ τ, (b τ).coefficient - ∑ j ∈ Finset.range N, (a j τ).coefficient = (r τ).coefficient :=
  Iff.rfl

/-- A continuous asymptotic sum on {lean}`U` is continuous, being its remainder after no terms. -/
theorem IsContinuousAsymptoticSum.continuous {m : ℕ → ℝ} {b : T → LocalSymbol U V W (m 0)}
    {a : ∀ j, T → LocalSymbol U V W (m j)} (hb : IsContinuousAsymptoticSum b a) :
    Continuous b := by
  obtain ⟨r, hr, hbr⟩ := hb 0
  rwa [show r = b from funext fun τ => LocalSymbol.ext (by simpa using (hbr τ).symm)] at hr

/-- Each member of a continuous asymptotic sum on {lean}`U` is an asymptotic sum. -/
theorem IsContinuousAsymptoticSum.isAsymptoticSum {m : ℕ → ℝ} {b : T → LocalSymbol U V W (m 0)}
    {a : ∀ j, T → LocalSymbol U V W (m j)} (hb : IsContinuousAsymptoticSum b a) (τ : T) :
    (b τ).IsAsymptoticSum fun j => a j τ :=
  fun N => (hb N).elim fun r hr => ⟨r τ, hr.2 τ⟩

/-- A constant family is a continuous asymptotic sum on {lean}`U` of constant families exactly when
its value is an asymptotic sum of their values. -/
@[simp]
theorem isContinuousAsymptoticSum_const_iff [Nonempty T] {m : ℕ → ℝ}
    {b : LocalSymbol U V W (m 0)} {a : ∀ j, LocalSymbol U V W (m j)} :
    IsContinuousAsymptoticSum (fun _ : T => b) (fun j _ => a j) ↔ b.IsAsymptoticSum a := by
  refine ⟨fun h => h.isAsymptoticSum (Classical.arbitrary T), fun h N => ?_⟩
  obtain ⟨r, hr⟩ := h N
  exact ⟨fun _ => r, continuous_const, fun _ => hr⟩

/-- *Uniqueness of continuous asymptotic sums on an open set.* Continuous asymptotic sums on
{lean}`U` are unique modulo continuous families of smoothing symbols on {lean}`U`: if {lean}`b` is a
continuous asymptotic sum of families $`a_j` whose orders tend to $`-\infty`, then {lean}`b'` is one
exactly when $`b' - b` is a continuous family of smoothing symbols. This holds over every parameter
space {lean}`T`, compact or not. -/
theorem IsContinuousAsymptoticSum.isContinuousAsymptoticSum_iff_isContinuousSmoothing_sub
    {m : ℕ → ℝ} (hm' : Tendsto m atTop atBot) {a : ∀ j, T → LocalSymbol U V W (m j)}
    {b b' : T → LocalSymbol U V W (m 0)} (hb : IsContinuousAsymptoticSum b a) :
    IsContinuousAsymptoticSum b' a ↔ IsContinuousSmoothing (b' - b) := by
  refine ⟨fun hb' m'' => ?_, fun h N => ?_⟩
  · obtain ⟨N, hN⟩ := (hm'.eventually (eventually_le_atBot m'')).exists
    obtain ⟨r, hrc, hr⟩ := hb N
    obtain ⟨r', hrc', hr'⟩ := hb' N
    refine ⟨fun τ => inclusion hN (r' τ - r τ), (continuous_inclusion hN).comp (hrc'.sub hrc),
      fun τ => ?_⟩
    rw [coefficient_inclusion, coefficient_sub, ← hr, ← hr', Pi.sub_apply, coefficient_sub]
    abel
  · obtain ⟨r, hrc, hr⟩ := hb N
    obtain ⟨s, hsc, hs⟩ := h (m N)
    refine ⟨s + r, hsc.add hrc, fun τ => ?_⟩
    rw [Pi.add_apply, coefficient_add, hs, ← hr, Pi.sub_apply, coefficient_sub]
    abel

end Family

/-! ### Uniqueness of asymptotic sums -/

/-- Asymptotic sums on {lean}`U` are unique modulo smoothing symbols: if {lean}`b` is an asymptotic
sum of symbols $`a_j` on {lean}`U` whose orders tend to $`-\infty`, then {lean}`b'` is one exactly
when $`b' - b` is smoothing. -/
theorem IsAsymptoticSum.isAsymptoticSum_iff_isSmoothing_sub {m : ℕ → ℝ}
    (hm' : Tendsto m atTop atBot) {a : ∀ j, LocalSymbol U V W (m j)}
    {b b' : LocalSymbol U V W (m 0)} (hb : b.IsAsymptoticSum a) :
    b'.IsAsymptoticSum a ↔ (b' - b).IsSmoothing := by
  have hb₁ : IsContinuousAsymptoticSum (fun _ : Unit => b) fun j _ => a j :=
    isContinuousAsymptoticSum_const_iff.2 hb
  have h := hb₁.isContinuousAsymptoticSum_iff_isContinuousSmoothing_sub hm' (b' := fun _ => b')
  rwa [isContinuousAsymptoticSum_const_iff,
    show ((fun _ : Unit => b') - fun _ => b) = fun _ => b' - b from rfl,
    isContinuousSmoothing_const_iff] at h

/-! ### Existence of asymptotic sums -/

/-- The glued sum $`\sum_k \zeta_k(x) B_k(x, \xi)` of symbols $`B_k` on $`\mathbb{R}^n` weighted by
functions $`\zeta_k` of the position. -/
private def gluedSum {m : ℝ} (ζ : ℕ → CoordinateSpace n → ℝ) (B : ℕ → Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ∑ᶠ k, ζ k p.1 • (B k).coefficient p

/-- At a position {lean}`y` where only the first {lean}`M` weights $`\zeta_k` are nonzero and they
sum to $`1`, each $`\zeta_k` being supported where the cutoff $`\chi_k` equals $`1`, the glued sum
of symbols $`B_k` differs from $`\sum_{j < N} a_j` by
$`\sum_{k < M} \zeta_k(y) (B_k - \sum_{j < N} \chi_k(y) a_j)`. -/
private theorem gluedSum_sub_eq_sum {μ : ℝ} {m : ℕ → ℝ} {a : ∀ j, LocalSymbol U V W (m j)}
    {ζ χ : ℕ → CoordinateSpace n → ℝ} (hζχ : ∀ k y, ζ k y * χ k y = ζ k y)
    (B : ℕ → Symbol n V W μ) {y : CoordinateSpace n} {M : ℕ} (hzero : ∀ k, M ≤ k → ζ k y = 0)
    (hone : ∑ k ∈ Finset.range M, ζ k y = 1) (N : ℕ) (η : CoordinateSpace n) :
    gluedSum ζ B (y, η) - ∑ j ∈ Finset.range N, (a j).coefficient (y, η) =
      ∑ k ∈ Finset.range M, ζ k y • ((B k).coefficient (y, η) -
        ∑ j ∈ Finset.range N, χ k y • (a j).coefficient (y, η)) := by
  have hglued : gluedSum ζ B (y, η) =
      ∑ k ∈ Finset.range M, ζ k y • (B k).coefficient (y, η) :=
    finsum_eq_sum_of_support_subset _ fun k hk => Finset.mem_coe.2 <| Finset.mem_range.2 <|
      not_le.1 fun hMk => hk (by simp [hzero k hMk])
  have ha : ∑ j ∈ Finset.range N, (a j).coefficient (y, η) =
      ∑ k ∈ Finset.range M, ζ k y • ∑ j ∈ Finset.range N, χ k y • (a j).coefficient (y, η) := by
    simp_rw [Finset.smul_sum, smul_smul, hζχ, ← Finset.smul_sum, ← Finset.sum_smul, hone,
      one_smul]
  simp only [hglued, ha, ← Finset.sum_sub_distrib, smul_sub]

/-- If the weights $`\zeta_k` sum to $`1` near a position {lean}`x` of {lean}`U` and only the first
{lean}`M` of them are nonzero there, and each $`\zeta_k` is supported where the cutoff $`\chi_k`
equals $`1`, then near {lean}`x` the glued sum of asymptotic sums $`B_k` of the cut-off symbols
$`\chi_k a_j` differs from $`\sum_{j < N} a_j` by a symbol of order $`m_N` on $`\mathbb{R}^n`. -/
private theorem exists_eventually_eq_gluedSum_sub {m : ℕ → ℝ} {a : ∀ j, LocalSymbol U V W (m j)}
    {ζ χ : ℕ → CoordinateSpace n → ℝ}
    (hζ : ∀ k, ContDiff ℝ ∞ (ζ k) ∧ HasCompactSupport (ζ k) ∧ tsupport (ζ k) ⊆ U)
    (hχ : ∀ k, ContDiff ℝ ∞ (χ k) ∧ HasCompactSupport (χ k) ∧ tsupport (χ k) ⊆ U)
    (hζχ : ∀ k y, ζ k y * χ k y = ζ k y) {B : ℕ → Symbol n V W (m 0)}
    (hB : ∀ k, (B k).IsAsymptoticSum fun j => extend (χ k) (hχ k).1 (hχ k).2.2 (a j))
    {x : CoordinateSpace n} {M : ℕ}
    (hM : ∀ᶠ y in 𝓝 x, (∀ k, M ≤ k → ζ k y = 0) ∧ ∑ k ∈ Finset.range M, ζ k y = 1) (N : ℕ) :
    ∃ s : Symbol n V W (m N), ∀ᶠ y in 𝓝 x, ∀ η, s.coefficient (y, η) =
      gluedSum ζ B (y, η) - ∑ j ∈ Finset.range N, (a j).coefficient (y, η) := by
  choose r hr using fun k => Symbol.isAsymptoticSum_iff.1 (hB k) N
  refine ⟨∑ k ∈ Finset.range M, extend (ζ k) (hζ k).1 (hζ k).2.2 ((r k).restrict U), ?_⟩
  filter_upwards [hM] with y ⟨hzero, hone⟩ η
  have hrk : ∀ k, (r k).coefficient (y, η) = (B k).coefficient (y, η) -
      ∑ j ∈ Finset.range N, χ k y • (a j).coefficient (y, η) := fun k => by
    simpa [Finset.sum_apply] using (congrFun (hr k) (y, η)).symm
  by_cases hy : y ∈ U
  · simp [hy, gluedSum_sub_eq_sum hζχ B hzero hone, hrk]
  · have hζy : ∀ k, ζ k y = 0 := fun k =>
      image_eq_zero_of_notMem_tsupport fun h => hy ((hζ k).2.2 h)
    simp [hζy, gluedSum, (a _).coefficient_of_notMem y hy η]

/-- If near every position of {lean}`U` only finitely many of the weights $`\zeta_k` are nonzero and
they sum to $`1`, then on every compact subset {lean}`K` of {lean}`U` the weights $`\zeta_k` with
$`k \ge M` vanish and the first $`M` of them sum to $`1`, for one $`M`. -/
private theorem exists_forall_mem_weights {ζ : ℕ → CoordinateSpace n → ℝ}
    (hloc : ∀ x ∈ U, ∃ M, ∀ᶠ y in 𝓝 x,
      (∀ k, M ≤ k → ζ k y = 0) ∧ ∀ M', M ≤ M' → ∑ k ∈ Finset.range M', ζ k y = 1)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M, ∀ y ∈ K, (∀ k, M ≤ k → ζ k y = 0) ∧ ∑ k ∈ Finset.range M, ζ k y = 1 := by
  let P : ℕ → Set (CoordinateSpace n) := fun M =>
    {y | (∀ k, M ≤ k → ζ k y = 0) ∧ ∀ M', M ≤ M' → ∑ k ∈ Finset.range M', ζ k y = 1}
  obtain ⟨M, hM⟩ := hK.elim_directed_cover (fun M => interior (P M)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.2 ((hloc x (hKU hx)).imp fun _ hM => mem_interior_iff_mem_nhds.2 hM))
    (Monotone.directed_le fun M M' hMM' => interior_mono fun y hy =>
      ⟨fun k hk => hy.1 k (hMM'.trans hk), fun N hN => hy.2 N (hMM'.trans hN)⟩)
  exact ⟨M, fun y hy => (interior_subset (hM hy)).imp_right fun h => h M le_rfl⟩

/-- Let {lean}`r` be the glued sum of symbols $`B_k` minus $`\sum_{j < N} a_j`, where
$`B_k - \sum_{j < N} \chi_k a_j` is the symbol $`R_k`. If the weights $`\zeta_k` with $`k \ge M`
vanish on the support of a cutoff {lean}`ψ` and the first {lean}`M` of them sum to $`1` there, then
the cut-off extension $`\psi r` is the finite sum of the products $`\psi \zeta_k R_k`. -/
private theorem extend_eq_sum_extend {μ : ℝ} {m : ℕ → ℝ} {a : ∀ j, LocalSymbol U V W (m j)}
    {ζ χ : ℕ → CoordinateSpace n → ℝ} (hζ : ∀ k, ContDiff ℝ ∞ (ζ k))
    (hχ : ∀ k, ContDiff ℝ ∞ (χ k) ∧ HasCompactSupport (χ k) ∧ tsupport (χ k) ⊆ U)
    (hζχ : ∀ k y, ζ k y * χ k y = ζ k y) {B : ℕ → Symbol n V W μ} {N : ℕ}
    {R : ℕ → Symbol n V W (m N)} (hR : ∀ k, (B k).coefficient -
      ∑ j ∈ Finset.range N, (extend (χ k) (hχ k).1 (hχ k).2.2 (a j)).coefficient =
        (R k).coefficient)
    {r : LocalSymbol U V W (m N)}
    (hr : r.coefficient = gluedSum ζ B - ∑ j ∈ Finset.range N, (a j).coefficient)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) {M : ℕ}
    (hM : ∀ y ∈ tsupport ψ, (∀ k, M ≤ k → ζ k y = 0) ∧ ∑ k ∈ Finset.range M, ζ k y = 1) :
    extend ψ hψ hψU r = ∑ k ∈ Finset.range M, extend (fun x => ψ x * ζ k x) (hψ.mul (hζ k))
      (tsupport_mul_subset_left.trans hψU) ((R k).restrict U) := by
  refine Symbol.ext <| funext fun ⟨x, ξ⟩ => ?_
  have hRk : ∀ k, (R k).coefficient (x, ξ) = (B k).coefficient (x, ξ) -
      ∑ j ∈ Finset.range N, χ k x • (a j).coefficient (x, ξ) := fun k => by
    simpa [Finset.sum_apply] using (congrFun (hR k) (x, ξ)).symm
  by_cases hx : x ∈ tsupport ψ
  · simp only [coefficient_extend, hr, Pi.sub_apply, Finset.sum_apply, Symbol.coefficient_sum,
      Symbol.coefficient_restrict_of_mem _ (hψU hx), gluedSum_sub_eq_sum hζχ _ (hM x hx).1
        (hM x hx).2, hRk, Finset.smul_sum, smul_smul]
  · simp [image_eq_zero_of_notMem_tsupport hx, Symbol.coefficient_sum]

/-- *Asymptotic summation with parameters on an open set* (Borel). Let $`m_0 \ge m_1 \ge \cdots` be
real orders tending to $`-\infty`, let {lean}`T` be a compact space, and let
$`a_j : T \to S^{m_j}(U)` be continuous families of symbols on the open set {lean}`U`. Then they
have a continuous asymptotic sum: a family $`b : T \to S^{m_0}(U)` such that for every $`N` the
remainders $`b(\tau) - \sum_{j < N} a_j(\tau)` form a continuous family of symbols of order $`m_N`
on {lean}`U`. In particular $`b` is continuous
({name}`TauCeti.LocalSymbol.IsContinuousAsymptoticSum.continuous`). -/
theorem exists_continuous_asymptoticSum {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {m : ℕ → ℝ} (hm : Antitone m) (hm' : Tendsto m atTop atBot)
    {a : ∀ j, T → LocalSymbol U V W (m j)} (ha : ∀ j, Continuous (a j)) :
    ∃ b : T → LocalSymbol U V W (m 0), IsContinuousAsymptoticSum b a := by
  obtain ⟨ζ, χ, hζ, -, -, hχ, hχζ, hloc⟩ := U.isOpen.exists_contDiff_decomposition_cutoff
  have hζχ : ∀ k y, ζ k y * χ k y = ζ k y := fun k y => by
    by_cases hy : y ∈ tsupport (ζ k)
    · rw [hχζ k hy, Pi.one_apply, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  -- On the `k`-th piece, a continuous asymptotic sum `Bₖ` on `ℝⁿ` of the cut-off families
  -- `χₖ aⱼ`, with continuous remainders `Rₖ,N`.
  choose B hB using fun k => Symbol.exists_continuous_asymptoticSum hm hm'
    (a := fun j τ => extend (χ k) (hχ k).1 (hχ k).2.2 (a j τ))
    fun j => (continuous_extend _ _).comp (ha j)
  choose R hRc hR using fun k => Symbol.isContinuousAsymptoticSum_iff.1 (hB k)
  -- Near every position of `U` only finitely many weights `ζₖ` are nonzero, and they sum to `1`.
  have hfin : ∀ x ∈ U, ∃ M, ∀ᶠ y in 𝓝 x,
      (∀ k, M ≤ k → ζ k y = 0) ∧ ∀ M', M ≤ M' → ∑ k ∈ Finset.range M', ζ k y = 1 :=
    fun x hx => (hloc x hx).imp fun _ hM => hM.mono fun y hy =>
      ⟨fun k hk => by rw [← hζχ k y, hy.1 k hk, mul_zero], hy.2⟩
  have hrem : ∀ τ N, ∀ x ∈ U, ∃ s : Symbol n V W (m N), ∀ᶠ y in 𝓝 x, ∀ η,
      s.coefficient (y, η) = gluedSum ζ (fun k => B k τ) (y, η) -
        ∑ j ∈ Finset.range N, (a j τ).coefficient (y, η) :=
    fun τ N x hx => (hfin x hx).elim fun M hM =>
      exists_eventually_eq_gluedSum_sub hζ hχ hζχ
        (fun k => Symbol.isAsymptoticSum_iff.2 fun N => ⟨R k N τ, hR k N τ⟩)
        (hM.mono fun _ hy => ⟨hy.1, hy.2 M le_rfl⟩) N
  -- Outside `U` all weights vanish, and so does the glued sum.
  have hout : ∀ τ N, ∀ x ∉ U, ∀ ξ, (gluedSum ζ (fun k => B k τ) -
      ∑ j ∈ Finset.range N, (a j τ).coefficient) (x, ξ) = 0 := fun τ N x hx ξ => by
    have hζx : ∀ k, ζ k x = 0 := fun k =>
      image_eq_zero_of_notMem_tsupport fun h => hx ((hζ k).2.2 h)
    simp [gluedSum, hζx, Finset.sum_apply, (a _ τ).coefficient_of_notMem x hx ξ]
  let r : ∀ N, T → LocalSymbol U V W (m N) := fun N τ =>
    ofEventuallyEq (gluedSum ζ (fun k => B k τ) - ∑ j ∈ Finset.range N, (a j τ).coefficient)
      (hout τ N) fun x hx => (hrem τ N x hx).imp fun _ hs => hs.mono fun y hy η => by
        rw [hy η, Pi.sub_apply, Finset.sum_apply]
  -- Cut off by `ψ`, the family `r N` is the finite sum of the continuous families `ψ ζₖ Rₖ,N`.
  have hrc : ∀ N, Continuous (r N) := fun N => continuous_iff_forall_continuous_extend.2
    fun ψ hψ hψU hψc => by
      obtain ⟨M, hM⟩ := exists_forall_mem_weights hfin hψc.isCompact hψU
      have heq : ∀ τ, extend ψ hψ hψU (r N τ) = ∑ k ∈ Finset.range M,
          extend (fun x => ψ x * ζ k x) (hψ.mul (hζ k).1) (tsupport_mul_subset_left.trans hψU)
            ((R k N τ).restrict U) := fun τ =>
        extend_eq_sum_extend (fun k => (hζ k).1) hχ hζχ (fun k => hR k N τ)
          (coefficient_ofEventuallyEq _ _ _) hψ hψU hM
      simp_rw [heq]
      exact continuous_finsetSum _ fun k _ =>
        (continuous_extend _ _).comp ((Symbol.continuous_restrict U).comp (hRc k N))
  refine ⟨r 0, fun N => ⟨r N, hrc N, fun τ => ?_⟩⟩
  simp [r]

/-- *Asymptotic summation on an open set* (Borel). Let $`m_0 \ge m_1 \ge \cdots` be real orders
tending to $`-\infty`, and let $`a_j` be symbols of order $`m_j` on the open set {lean}`U`. Then
there is a symbol $`b` of order $`m_0` on {lean}`U` such that for every $`N` the remainder
$`b - \sum_{j < N} a_j` is a symbol of order $`m_N` on {lean}`U`. -/
theorem exists_asymptoticSum {m : ℕ → ℝ} (hm : Antitone m) (hm' : Tendsto m atTop atBot)
    (a : ∀ j, LocalSymbol U V W (m j)) : ∃ b : LocalSymbol U V W (m 0), b.IsAsymptoticSum a := by
  obtain ⟨b, hb⟩ := exists_continuous_asymptoticSum (T := Unit) hm hm' (a := fun j _ => a j)
    fun _ => continuous_const
  exact ⟨b (), hb.isAsymptoticSum ()⟩

end LocalSymbol

/-- Restricting an asymptotic sum on $`\mathbb{R}^n` and its terms to an open set {lean}`U` gives an
asymptotic sum on {lean}`U`. -/
theorem Symbol.IsAsymptoticSum.restrict {m : ℕ → ℝ} {b : Symbol n V W (m 0)}
    {a : ∀ j, Symbol n V W (m j)} (hb : b.IsAsymptoticSum a) :
    (b.restrict U).IsAsymptoticSum fun j => (a j).restrict U := by
  simpa only [Symbol.restrict_restrictTopEquiv] using
    LocalSymbol.IsAsymptoticSum.restrict (b := Symbol.restrictTopEquiv b)
      (a := fun j => Symbol.restrictTopEquiv (a j))
      (fun N => (Symbol.isAsymptoticSum_iff.1 hb N).elim fun r hr =>
        ⟨Symbol.restrictTopEquiv r, by simpa using hr⟩) (le_top : U ≤ ⊤)

/-! ### Classical symbols with prescribed homogeneous terms -/

namespace LocalClassicalSymbol

variable {m : ℝ}

/-- *Borel summation of homogeneous terms on an open set.* Every sequence of homogeneous symbols
$`a_{m-j}` of degrees $`m - j` on {lean}`U` is the sequence of homogeneous terms of a classical
symbol of order {lean}`m` on {lean}`U`. -/
theorem exists_term_eq (a : ∀ j : ℕ, LocalHomogeneousSymbol U V W (m - j)) :
    ∃ b : LocalClassicalSymbol U V W m, b.term = a := by
  let χ : FrequencyCutoff (CoordinateSpace n) := default
  -- An asymptotic sum of the cut-off terms `χ(ξ) a_{m-j}(x, ξ)` is the required full symbol.
  have hm' : Tendsto (fun j : ℕ => m - j) atTop atBot :=
    tendsto_atBot_add_const_left atTop m <| tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  obtain ⟨b, hb⟩ :=
    LocalSymbol.exists_asymptoticSum (antitone_const_tsub.comp_monotone Nat.mono_cast) hm' fun j =>
      LocalHomogeneousSymbol.cutoffSymbol χ (a j)
  refine ⟨⟨LocalSymbol.inclusion (by simp) b, a, χ, fun N => ?_⟩, rfl⟩
  obtain ⟨r, hr⟩ := hb N
  exact ⟨r, fun p => by simp [← hr, Finset.sum_apply]⟩

/-- Every sequence of homogeneous terms of degrees $`m - j` on {lean}`U` is the expansion of a
classical symbol of order {lean}`m` on {lean}`U`. -/
theorem termsLinearMap_surjective : Function.Surjective (termsLinearMap U V W m) :=
  fun a => (exists_term_eq a).imp fun b hb => (termsLinearMap_apply b).trans hb

variable (U V W m) in
/-- Classical symbols of order {lean}`m` on {lean}`U` modulo smoothing symbols are the formal sums
of homogeneous terms of degrees $`m - j` on {lean}`U`: the homogeneous terms identify the quotient
by the kernel of {name}`TauCeti.LocalClassicalSymbol.termsLinearMap`, the smoothing classical
symbols on {lean}`U` ({name}`TauCeti.LocalClassicalSymbol.mem_ker_termsLinearMap`), with all
sequences of homogeneous terms. -/
def termsEquiv : (LocalClassicalSymbol U V W m ⧸ LinearMap.ker (termsLinearMap U V W m)) ≃ₗ[ℂ]
    ∀ j : ℕ, LocalHomogeneousSymbol U V W (m - j) :=
  (termsLinearMap U V W m).quotKerEquivOfSurjective termsLinearMap_surjective

@[simp]
theorem termsEquiv_mk (a : LocalClassicalSymbol U V W m) :
    termsEquiv U V W m (Submodule.Quotient.mk a) = a.term :=
  (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ a).trans (termsLinearMap_apply a)

end LocalClassicalSymbol

end TauCeti
