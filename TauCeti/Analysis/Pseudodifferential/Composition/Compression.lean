/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Basic
public import TauCeti.Analysis.Pseudodifferential.Composition.Classical
public import TauCeti.Analysis.Pseudodifferential.Composition.FrameChange
import TauCeti.Analysis.Calculus.FDeriv.SumSq
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compressions of a quantization by spatial cutoffs

For smooth real functions $`\varphi` and $`\psi` on $`\mathbb{R}^n`, with $`\psi` compactly
supported, the operator $`u \mapsto \varphi \cdot \operatorname{Op}(a) (\psi u)` is again a
quantization: it is $`\operatorname{Op}(\varphi (a \# \psi))`, where $`a \# \psi` is the composition
symbol of $`\operatorname{Op}(a) \circ \operatorname{Op}(\psi)` ({name}`TauCeti.Symbol.sharp`). This
file calls $`\varphi (a \# \psi)` the _compression_ {forward}`TauCeti.Symbol.compress` of $`a` by
the cutoffs $`\varphi` and $`\psi`; it is the frame change {name}`TauCeti.Symbol.frameChange` by the
scalar operators $`\varphi id` and $`\psi id`, from which it inherits its linearity, its
quantization, its expansion and its locality modulo smoothing symbols. Compressions are the building
blocks for patching local quantizations: with charts and cutoffs, a global operator is assembled as
a locally finite sum of compressions. There are two standard ways to do this. This file treats both
in a single chart, for finite sums of cutoffs $`\psi_i` (or $`\chi_i`) with compact support whose
partition identity holds on a set $`U` outside which $`a` vanishes.

* *Ordinary partitions.* For $`\sum_i \varphi_i = 1` on $`U` and cutoffs $`\psi_i` equal to $`1`
  near the points where $`\varphi_i \ne 0`, the symbol $`\sum_i \varphi_i (a \# \psi_i)` is $`a` up
  to a smoothing symbol ({forward}`TauCeti.Symbol.isSmoothing_sum_compress_sub`), so the operator
  $`\sum_i \varphi_i \operatorname{Op}(a) \psi_i` differs from $`\operatorname{Op}(a)` by the
  quantization of a smoothing symbol
  ({forward}`TauCeti.Symbol.exists_isSmoothing_sum_smul_quantizeSchwartzValue_eq`). The sum is not
  symmetric: its formal adjoint is $`\sum_i \psi_i \operatorname{Op}(a^*) \varphi_i`.
* *Square partitions.* For $`\sum_i \chi_i^2 = 1` on $`U`, the symmetric sum
  $`\sum_i \chi_i \operatorname{Op}(a) \chi_i` is formally self-adjoint whenever
  $`\operatorname{Op}(a)` is: for $`a` with compact spatial support between Hilbert spaces and
  compactly supported cutoffs, the formal adjoint of a single compression
  $`\varphi \operatorname{Op}(a) \psi` is $`\psi \operatorname{Op}(a^*) \varphi`
  ({forward}`TauCeti.Symbol.integral_inner_quantizeSchwartzValue_compress`). Its symbol is $`a` up
  to a symbol of order $`m - 2` ({forward}`TauCeti.Symbol.exists_coefficient_eq_sum_compress_sub`):
  the composition expansion gives
  $`\chi_i (a \# \chi_i) = \chi_i^2 a - i \sum_k \chi_i \partial_k\chi_i \partial_{\xi_k} a` modulo
  order $`m - 2` ({forward}`TauCeti.Symbol.exists_coefficient_compress_eq`), and the terms of order
  $`m - 1` cancel in the sum because
  $`\sum_i \chi_i \partial_k\chi_i = \frac{1}{2} \partial_k \left(\sum_i \chi_i^2\right) = 0`. In
  general the error of order $`m - 2` is not smoothing: on $`\mathbb{R}`, where
  $`\sum_i \chi_i^2 = 1` the identities $`\sum_i \chi_i \chi_i' = 0` and
  $`\sum_i \chi_i \chi_i'' = -\sum_i (\chi_i')^2` give
  $`\sum_i \chi_i D^2 \chi_i = D^2 + \sum_i (\chi_i')^2` for $`D = -i \partial`.

So the symbols $`\sum_i \chi_i (a \# \chi_i)` and $`\sum_j \varphi_j (a \# \psi_j)` of the symmetric
and the ordinary constructions differ by a symbol of order $`m - 2`
({forward}`TauCeti.Symbol.exists_coefficient_eq_sum_compress_sub_sum_compress`). Smooth square
partitions of unity on manifolds are
{name (scope := "TauCeti.Geometry.Manifold.PartitionOfUnity.Square")}`SmoothPartitionOfUnity.sqrtNormalized`.

## Main declarations

* {forward_lean}`TauCeti.Symbol.compress a φ ψ`: the symbol $`\varphi (a \# \psi)` of
  $`u \mapsto \varphi \cdot \operatorname{Op}(a) (\psi u)`, with
  {forward}`TauCeti.Symbol.quantizeSchwartzValue_compress`.
* {forward}`TauCeti.Symbol.exists_coefficient_compress_eq`: its expansion to second order.
* {forward}`TauCeti.Symbol.exists_isSmoothing_coefficient_compress_eq`,
  {forward}`TauCeti.Symbol.isSmoothing_compress_of_eventuallyEq_zero`: if $`\psi = 1` (resp.
  $`\psi = 0`) near the points where $`\varphi \ne 0`, the compression is $`\varphi a` (resp. $`0`)
  modulo smoothing symbols.
* {forward}`TauCeti.Symbol.isSmoothing_compress_sub_compress`: the compression only depends on the
  germs of $`\psi` at the points where $`\varphi \ne 0`, modulo smoothing symbols.
* {forward}`TauCeti.Symbol.isSmoothing_sum_compress_sub`: ordinary partitions reproduce $`a` modulo
  smoothing symbols, and
  {forward}`TauCeti.Symbol.exists_isSmoothing_sum_smul_quantizeSchwartzValue_eq` for the operators.
* {forward}`TauCeti.Symbol.exists_coefficient_eq_sum_compress_sub`: square partitions reproduce $`a`
  modulo symbols of order $`m - 2`, and
  {forward}`TauCeti.Symbol.exists_sum_smul_quantizeSchwartzValue_eq` for the operators.
* {forward}`TauCeti.Symbol.exists_coefficient_eq_sum_compress_sub_sum_compress`: the symbols of the
  symmetric and the ordinary constructions differ by a symbol of order $`m - 2`.
* {forward}`TauCeti.Symbol.integral_inner_quantizeSchwartzValue_compress`: for $`a` with compact
  spatial support and compactly supported cutoffs, the formal adjoint of the compression of $`a` by
  $`\varphi` and $`\psi` is the compression of the adjoint symbol by $`\psi` and $`\varphi`.
* {forward}`TauCeti.ClassicalSymbol.coefficient_principal_eq_of_coefficient_eq_compress_add`: a
  classical symbol with the coefficient $`\varphi (c \# \varphi) + d`, for $`\varphi = 1` near $`y`
  and $`d` of lower order, has the principal symbol of $`c` at $`y`.
* {forward}`TauCeti.ClassicalSymbol.coefficient_eq_compress_add_of_sharpCommutator`: the symbol of
  $`u \mapsto \varphi \operatorname{Op}(a \# b - b \# a) (\varphi u) + \operatorname{Op}(d) u` is
  the compression by $`\varphi` and $`\varphi` of the commutator symbol of $`a` and $`b`, plus $`d`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (2.5)–(2.7).
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped ContDiff SchwartzMap Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-! ### The compression of a symbol by two cutoffs -/

section Compress

variable {φ ψ : CoordinateSpace n → ℝ}

/-- The *compression* of a symbol {lean}`a` of order {lean}`m` by smooth real cutoffs {lean}`φ` and
{lean}`ψ`, with {lean}`ψ` compactly supported: the symbol $`\varphi(x) (a \# \psi)(x, \xi)` of order
{lean}`m`, whose quantization is $`u \mapsto \varphi \cdot \operatorname{Op}(a) (\psi u)`
({forward}`TauCeti.Symbol.quantizeSchwartzValue_compress`). It is the frame change
({name}`TauCeti.Symbol.frameChange`) by the scalar multiples $`\varphi id` and $`\psi id` of the
identity. -/
def compress (a : Symbol n V W m) (φ ψ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) : Symbol n V W m :=
  a.frameChange (fun x ↦ φ x • ContinuousLinearMap.id ℂ W)
    (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
    (hφ.smul contDiff_const) (hψ.smul contDiff_const) hψc.smul_right

variable {a : Symbol n V W m}

/-- The coefficient of the compression $`\varphi (a \# \psi)`. -/
@[simp]
theorem coefficient_compress (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (p : CoordinateSpace n × CoordinateSpace n) :
    (a.compress φ ψ hφ hψ hψc).coefficient p = φ p.1 •
      (a.sharp (cutoff V hψ) (hasCompactSpatialSupport_cutoff hψ hψc)).coefficient p := by
  rw [compress, coefficient_frameChange, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp, sharp_congr _ (hasCompactSpatialSupport_cutoff hψ hψc)
      (Symbol.ext <| funext fun _ ↦ by simp)]

section Linear

variable (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
include hφ hψ hψc

theorem add_compress (a b : Symbol n V W m) :
    (a + b).compress φ ψ hφ hψ hψc = a.compress φ ψ hφ hψ hψc + b.compress φ ψ hφ hψ hψc :=
  add_frameChange _ _ _ a b

@[simp]
theorem smul_compress (c : ℂ) (a : Symbol n V W m) :
    (c • a).compress φ ψ hφ hψ hψc = c • a.compress φ ψ hφ hψ hψc :=
  smul_frameChange _ _ _ c a

@[simp]
theorem zero_compress : (0 : Symbol n V W m).compress φ ψ hφ hψ hψc = 0 :=
  zero_frameChange _ _ _

@[simp]
theorem neg_compress (a : Symbol n V W m) :
    (-a).compress φ ψ hφ hψ hψc = -a.compress φ ψ hφ hψ hψc :=
  neg_frameChange _ _ _ a

theorem sub_compress (a b : Symbol n V W m) :
    (a - b).compress φ ψ hφ hψ hψc = a.compress φ ψ hφ hψ hψc - b.compress φ ψ hφ hψ hψc :=
  sub_frameChange _ _ _ a b

theorem inclusion_compress {m' : ℝ} (h : m ≤ m') (a : Symbol n V W m) :
    (inclusion h a).compress φ ψ hφ hψ hψc = inclusion h (a.compress φ ψ hφ hψ hψc) :=
  inclusion_frameChange _ _ _ h a

theorem compress_add_left {φ' : CoordinateSpace n → ℝ} (hφ' : ContDiff ℝ ∞ φ') :
    a.compress (φ + φ') ψ (hφ.add hφ') hψ hψc =
      a.compress φ ψ hφ hψ hψc + a.compress φ' ψ hφ' hψ hψc := by
  rw [compress, compress, compress, ← frameChange_add_left]
  congr 1
  funext x
  simp [add_smul]

theorem compress_add_right {ψ' : CoordinateSpace n → ℝ} (hψ' : ContDiff ℝ ∞ ψ')
    (hψ'c : HasCompactSupport ψ') :
    a.compress φ (ψ + ψ') hφ (hψ.add hψ') (hψc.add hψ'c) =
      a.compress φ ψ hφ hψ hψc + a.compress φ ψ' hφ hψ' hψ'c := by
  rw [compress, compress, compress, ← frameChange_add_right]
  congr 1
  funext x
  simp [add_smul]

theorem compress_sub_right {ψ' : CoordinateSpace n → ℝ} (hψ' : ContDiff ℝ ∞ ψ')
    (hψ'c : HasCompactSupport ψ') :
    a.compress φ (ψ - ψ') hφ (hψ.sub hψ') (hψc.sub hψ'c) =
      a.compress φ ψ hφ hψ hψc - a.compress φ ψ' hφ hψ' hψ'c := by
  rw [compress, compress, compress, ← frameChange_sub_right]
  congr 1
  funext x
  simp [sub_smul]

omit hφ in
@[simp]
theorem compress_zero_left (hφ : ContDiff ℝ ∞ (0 : CoordinateSpace n → ℝ)) :
    a.compress 0 ψ hφ hψ hψc = 0 := by
  ext1
  funext p
  simp

omit hψ hψc in
@[simp]
theorem compress_zero_right (hψ : ContDiff ℝ ∞ (0 : CoordinateSpace n → ℝ))
    (hψc : HasCompactSupport (0 : CoordinateSpace n → ℝ)) : a.compress φ 0 hφ hψ hψc = 0 := by
  rw [compress, ← frameChange_zero_right (a := a) (hφ.smul contDiff_const) contDiff_const
    HasCompactSupport.zero]
  congr 1
  funext x
  simp

end Linear

/-- A compression by a compactly supported left cutoff has compact spatial support. -/
theorem hasCompactSpatialSupport_compress (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (a.compress φ ψ hφ hψ hψc).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_frameChange _ _ _ hφc.smul_right

/-- A compression of a symbol with compact spatial support has compact spatial support. -/
theorem HasCompactSpatialSupport.compress (ha : a.HasCompactSpatialSupport)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    (a.compress φ ψ hφ hψ hψc).HasCompactSpatialSupport :=
  ha.frameChange _ _ _

/-- A compression of a smoothing symbol is smoothing. -/
theorem IsSmoothing.compress (ha : a.IsSmoothing) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) : (a.compress φ ψ hφ hψ hψc).IsSmoothing :=
  ha.frameChange _ _ _

/-- A germ condition on the cutoff {lean}`ψ` near the support of {lean}`φ` is the same condition on
the transition map $`\psi id` near the support of $`\varphi id`. -/
private theorem eventuallyEq_smul_id {g : CoordinateSpace n → ℝ}
    (h : ∀ x ∈ Function.support φ, ψ =ᶠ[𝓝 x] g) :
    ∀ x ∈ Function.support fun x ↦ φ x • ContinuousLinearMap.id ℂ W,
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) =ᶠ[𝓝 x]
        fun x ↦ g x • ContinuousLinearMap.id ℂ V :=
  fun x hx ↦ (h x fun h ↦ hx (by simp [h])).fun_comp (· • ContinuousLinearMap.id ℂ V)

variable [CompleteSpace V] [CompleteSpace W]

/-- *The compression to second order.* The compression of a symbol {lean}`a` of order {lean}`m` by
the cutoffs {lean}`φ` and {lean}`ψ` is

$`\varphi (a \# \psi) = \varphi \psi a - i \sum_k \varphi \partial_k\psi \partial_{\xi_k} a`

up to a symbol of order $`m - 2`. -/
theorem exists_coefficient_compress_eq (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ r : Symbol n V W (m - 2), ∀ x ξ, (a.compress φ ψ hφ hψ hψc).coefficient (x, ξ) =
      (φ x * ψ x) • a.coefficient (x, ξ) -
        Complex.I • ∑ k, (φ x * coordinateDeriv [k] ψ x) • (frequencyDeriv k a).coefficient (x, ξ) +
        r.coefficient (x, ξ) := by
  obtain ⟨r, hr⟩ := exists_coefficient_frameChange_eq (a := a)
    (Φ := fun x ↦ φ x • ContinuousLinearMap.id ℂ W) (Ψ := fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
    (hφ.smul contDiff_const) (hψ.smul contDiff_const) hψc.smul_right
  refine ⟨r, fun x ξ ↦ ?_⟩
  -- The position derivatives of `ψ id` are those of `ψ`.
  have hj (j : Fin n) : coordinateDeriv [j] (fun y ↦ ψ y • ContinuousLinearMap.id ℂ V) x =
      coordinateDeriv [j] ψ x • ContinuousLinearMap.id ℂ V :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (ContinuousLinearMap.id ℂ V)).coordinateDeriv_comp_left [j] (hψ.of_le (by simp)) x
  rw [compress, hr x ξ]
  simp only [hj, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, smul_smul, Finset.smul_sum,
    mul_comm _ (φ x)]

/-- *Compressions by a cutoff equal to $`1` near the support of the left one.* If $`\psi = 1` near
every point where $`\varphi \ne 0`, the compression $`\varphi (a \# \psi)` is the product
$`\varphi a` up to a smoothing symbol. -/
theorem exists_isSmoothing_coefficient_compress_eq (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψφ : ∀ x ∈ Function.support φ, ψ =ᶠ[𝓝 x] fun _ ↦ 1) :
    ∃ r : Symbol n V W m, r.IsSmoothing ∧ ∀ x ξ,
      (a.compress φ ψ hφ hψ hψc).coefficient (x, ξ) = φ x • a.coefficient (x, ξ) +
        r.coefficient (x, ξ) := by
  obtain ⟨r, hr, h⟩ := exists_isSmoothing_coefficient_frameChange_eq (a := a)
    (Φ := fun x ↦ φ x • ContinuousLinearMap.id ℂ W) (Ψ := fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
    (hφ.smul contDiff_const) (hψ.smul contDiff_const) hψc.smul_right
    (T := ContinuousLinearMap.id ℂ V) fun x hx ↦ by
      simpa using eventuallyEq_smul_id (V := V) (W := W) hψφ x hx
  exact ⟨r, hr, fun x ξ ↦ by simpa [compress] using h x ξ⟩

/-- *Compressions by a cutoff vanishing near the support of the left one.* If $`\psi = 0` near every
point where $`\varphi \ne 0`, the compression $`\varphi (a \# \psi)` is smoothing. -/
theorem isSmoothing_compress_of_eventuallyEq_zero (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψφ : ∀ x ∈ Function.support φ, ψ =ᶠ[𝓝 x] 0) :
    (a.compress φ ψ hφ hψ hψc).IsSmoothing :=
  isSmoothing_frameChange_of_eventuallyEq_zero _ _ _ fun x hx ↦ by
    simpa [Pi.zero_def] using eventuallyEq_smul_id (V := V) (W := W) hψφ x hx

/-- *The quantization of a compression* is the compressed quantization:
$`\operatorname{Op}(\varphi (a \# \psi)) u = \varphi \cdot \operatorname{Op}(a) (\psi u)`. -/
theorem quantizeSchwartzValue_compress (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.compress φ ψ hφ hψ hψc).coefficient u x =
      φ x • quantizeSchwartzValue a.coefficient (SchwartzMap.smulLeftCLM V ψ u) x := by
  rw [compress, quantizeSchwartzValue_frameChange _ _ _ u (SchwartzMap.smulLeftCLM V ψ u)
    fun y ↦ by simp [SchwartzMap.smulLeftCLM_apply_apply (hψc.hasTemperateGrowth hψ)]]
  simp

/-- *Independence of the input cutoff.* If {lean}`ψ` and {lean}`ψ'` agree near every point where
$`\varphi \ne 0`, the compressions of {lean}`a` by $`\varphi, \psi` and by $`\varphi, \psi'` differ
by a smoothing symbol. -/
theorem isSmoothing_compress_sub_compress {ψ' : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ' : ContDiff ℝ ∞ ψ')
    (hψ'c : HasCompactSupport ψ') (hψψ' : ∀ x ∈ Function.support φ, ψ =ᶠ[𝓝 x] ψ') :
    (a.compress φ ψ hφ hψ hψc - a.compress φ ψ' hφ hψ' hψ'c).IsSmoothing :=
  isSmoothing_frameChange_sub_frameChange _ _ _ _ _ (eventuallyEq_smul_id hψψ')

/-- *Ordinary partitions of unity reproduce a symbol modulo smoothing symbols.* Let $`\varphi_i` be
finitely many smooth functions with $`\sum_i \varphi_i = 1` on a set {lean}`U` outside which
{lean}`a` vanishes, and $`\psi_i` compactly supported smooth functions with $`\psi_i = 1` near every
point where $`\varphi_i \ne 0`. Then the symbol $`\sum_i \varphi_i (a \# \psi_i)` of
$`\sum_i \varphi_i \operatorname{Op}(a) \psi_i` is {lean}`a` up to a smoothing symbol. -/
theorem isSmoothing_sum_compress_sub {ι : Type*} {s : Finset ι} {φ ψ : ι → CoordinateSpace n → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hψc : ∀ i, HasCompactSupport (ψ i))
    (hψφ : ∀ i ∈ s, ∀ x ∈ Function.support (φ i), ψ i =ᶠ[𝓝 x] fun _ ↦ 1)
    {U : Set (CoordinateSpace n)} (hU : ∀ x ∈ U, ∑ i ∈ s, φ i x = 1)
    (ha : ∀ x ∉ U, ∀ ξ, a.coefficient (x, ξ) = 0) :
    (∑ i ∈ s, a.compress (φ i) (ψ i) (hφ i) (hψ i) (hψc i) - a).IsSmoothing := by
  choose r hr using fun i (hi : i ∈ s) ↦ exists_isSmoothing_coefficient_compress_eq (a := a)
    (hφ i) (hψ i) (hψc i) (hψφ i hi)
  have hsum (x ξ : CoordinateSpace n) :
      ∑ i ∈ s, φ i x • a.coefficient (x, ξ) = a.coefficient (x, ξ) := by
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ U
    · rw [hU x hx, one_smul]
    · rw [ha x hx, smul_zero]
  have h : ∑ i ∈ s, a.compress (φ i) (ψ i) (hφ i) (hψ i) (hψc i) - a =
      ∑ i ∈ s.attach, r i i.property := by
    ext1
    funext ⟨x, ξ⟩
    rw [coefficient_sub, coefficient_sum, coefficient_sum, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_apply, ← Finset.sum_attach s,
      Finset.sum_congr rfl fun (i : s) _ ↦ (hr i i.property).2 x ξ, Finset.sum_add_distrib,
      Finset.sum_attach s fun i ↦ φ i x • a.coefficient (x, ξ), hsum, add_sub_cancel_left]
  rw [h]
  exact Finset.sum_induction _ IsSmoothing (fun _ _ ↦ IsSmoothing.add) isSmoothing_zero
    fun i _ ↦ (hr i i.property).1

/-- *Ordinary partitions of unity, for the operators.* Under the hypotheses of
{name}`TauCeti.Symbol.isSmoothing_sum_compress_sub`,
$`\sum_i \varphi_i \operatorname{Op}(a) (\psi_i u) = \operatorname{Op}(a) u + \operatorname{Op}(r) u`
for a smoothing symbol $`r`. -/
theorem exists_isSmoothing_sum_smul_quantizeSchwartzValue_eq {ι : Type*} {s : Finset ι}
    {φ ψ : ι → CoordinateSpace n → ℝ} (hφ : ∀ i ∈ s, ContDiff ℝ ∞ (φ i))
    (hψ : ∀ i ∈ s, ContDiff ℝ ∞ (ψ i)) (hψc : ∀ i ∈ s, HasCompactSupport (ψ i))
    (hψφ : ∀ i ∈ s, ∀ x ∈ Function.support (φ i), ψ i =ᶠ[𝓝 x] fun _ ↦ 1)
    {U : Set (CoordinateSpace n)} (hU : ∀ x ∈ U, ∑ i ∈ s, φ i x = 1)
    (ha : ∀ x ∉ U, ∀ ξ, a.coefficient (x, ξ) = 0) :
    ∃ r : Symbol n V W m, r.IsSmoothing ∧ ∀ u x, ∑ i ∈ s, φ i x •
      quantizeSchwartzValue a.coefficient (SchwartzMap.smulLeftCLM V (ψ i) u) x =
        quantizeSchwartzValue a.coefficient u x + quantizeSchwartzValue r.coefficient u x := by
  refine ⟨_, isSmoothing_sum_compress_sub (s := s.attach) (φ := fun i ↦ φ i) (ψ := fun i ↦ ψ i)
    (fun i ↦ hφ i i.property) (fun i ↦ hψ i i.property) (fun i ↦ hψc i i.property)
        (fun i _ ↦ hψφ i i.property)
    (fun x hx ↦ (Finset.sum_attach s fun i ↦ φ i x).trans (hU x hx)) ha, fun u x ↦ ?_⟩
  rw [← Finset.sum_attach s, Finset.sum_congr rfl fun (i : s) _ ↦
      (quantizeSchwartzValue_compress (hφ i i.property) (hψ i i.property)
          (hψc i i.property) u x).symm,
    ← quantizeSchwartzValue_sum_left, ← quantizeSchwartzValue_coefficient_add, coefficient_sub,
    add_sub_cancel]

/-- *Square partitions of unity reproduce a symbol modulo order $`m - 2`.* Let $`\chi_i` be finitely
many compactly supported smooth real functions with $`\sum_i \chi_i^2 = 1` on a set {lean}`U`
outside which the symbol {lean}`a` of order {lean}`m` vanishes. Then the symbol
$`\sum_i \chi_i (a \# \chi_i)` of the symmetric sum $`\sum_i \chi_i \operatorname{Op}(a) \chi_i` is
{lean}`a` up to a symbol of order $`m - 2`. The terms of order $`m - 1` cancel: on the interior of
{lean}`U`,
$`\sum_i \chi_i \partial_k\chi_i = \frac{1}{2} \partial_k \left(\sum_i \chi_i^2\right) = 0`, and off
it {lean}`a` vanishes by continuity. -/
theorem exists_coefficient_eq_sum_compress_sub {ι : Type*} {s : Finset ι}
    {χ : ι → CoordinateSpace n → ℝ} (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) {U : Set (CoordinateSpace n)}
    (hU : ∀ x ∈ U, ∑ i ∈ s, χ i x ^ 2 = 1) (ha : ∀ x ∉ U, ∀ ξ, a.coefficient (x, ξ) = 0) :
    ∃ r : Symbol n V W (m - 2), r.coefficient =
      (∑ i ∈ s, a.compress (χ i) (χ i) (hχ i) (hχ i) (hχc i)).coefficient - a.coefficient := by
  choose r hr using fun i ↦ exists_coefficient_compress_eq (a := a) (hχ i) (hχ i) (hχc i)
  refine ⟨∑ i ∈ s, r i, funext fun ⟨x, ξ⟩ ↦ ?_⟩
  -- The terms of orders `m` and `m - 1` sum to `a` and to `0`.
  have h₀ : ∑ i ∈ s, (χ i x * χ i x) • a.coefficient (x, ξ) = a.coefficient (x, ξ) := by
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ U
    · simp_rw [← sq, hU x hx, one_smul]
    · rw [ha x hx, smul_zero]
  have h₁ : ∑ i ∈ s, Complex.I • ∑ k, (χ i x * coordinateDeriv [k] (χ i) x) •
      (frequencyDeriv k a).coefficient (x, ξ) = 0 := by
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    by_cases hx : x ∈ interior U
    · have h := sum_smul_fderiv_eq_zero_of_eventuallyEq (s := s) (χ := χ) (c := 1)
        (fun i _ ↦ (hχ i).differentiable (by simp) x)
        (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦
          hU y (interior_subset hy))
      have hk : ∀ k, ∑ i ∈ s, χ i x * coordinateDeriv [k] (χ i) x = 0 := fun k ↦ by
        simpa [coordinateDeriv_cons, coordinateDeriv_nil] using
          congr($h (EuclideanSpace.single k 1))
      simp [hk]
    · -- Off the interior of `U`, `a` vanishes at `x` by continuity.
      have h : (fun η ↦ a.coefficient (x, η)) = 0 := funext fun η ↦
        closure_minimal (fun y hy ↦ ha y hy η) (isClosed_eq (a.contDiff_coefficient.continuous.comp
          (.prodMk continuous_id continuous_const)) continuous_const)
          (by rwa [closure_compl] : x ∈ closure Uᶜ)
      simp [coefficient_frequencyDeriv, h]
  simp only [coefficient_sum, Pi.sub_apply, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hr i x ξ, Finset.sum_add_distrib, Finset.sum_sub_distrib, h₀,
    h₁, sub_zero, add_sub_cancel_left]

/-- *Square partitions of unity, for the operators.* Under the hypotheses of
{name}`TauCeti.Symbol.exists_coefficient_eq_sum_compress_sub`, there is a symbol $`r` of order
$`m - 2` with
$`\sum_i \chi_i \operatorname{Op}(a) (\chi_i u) = \operatorname{Op}(a) u + \operatorname{Op}(r) u`
for every Schwartz function $`u`. -/
theorem exists_sum_smul_quantizeSchwartzValue_eq {ι : Type*} {s : Finset ι}
    {χ : ι → CoordinateSpace n → ℝ} (hχ : ∀ i ∈ s, ContDiff ℝ ∞ (χ i))
    (hχc : ∀ i ∈ s, HasCompactSupport (χ i)) {U : Set (CoordinateSpace n)}
    (hU : ∀ x ∈ U, ∑ i ∈ s, χ i x ^ 2 = 1) (ha : ∀ x ∉ U, ∀ ξ, a.coefficient (x, ξ) = 0) :
    ∃ r : Symbol n V W (m - 2), ∀ u x, ∑ i ∈ s, χ i x •
      quantizeSchwartzValue a.coefficient (SchwartzMap.smulLeftCLM V (χ i) u) x =
        quantizeSchwartzValue a.coefficient u x + quantizeSchwartzValue r.coefficient u x := by
  obtain ⟨r, hr⟩ := exists_coefficient_eq_sum_compress_sub (s := s.attach) (χ := fun i ↦ χ i)
    (fun i ↦ hχ i i.property) (fun i ↦ hχc i i.property)
    (fun x hx ↦ (Finset.sum_attach s fun i ↦ χ i x ^ 2).trans (hU x hx)) ha
  refine ⟨r, fun u x ↦ ?_⟩
  rw [← Finset.sum_attach s, Finset.sum_congr rfl fun (i : s) _ ↦
      (quantizeSchwartzValue_compress (hχ i i.property) (hχ i i.property)
          (hχc i i.property) u x).symm,
    ← quantizeSchwartzValue_sum_left, ← quantizeSchwartzValue_coefficient_add, hr,
    add_sub_cancel]

/-- *Symmetric and ordinary partitions.* For a square partition of unity $`\chi_i` and an ordinary
partition of unity $`\varphi_j` with cutoffs $`\psi_j`, as in
{name}`TauCeti.Symbol.exists_coefficient_eq_sum_compress_sub` and
{name}`TauCeti.Symbol.isSmoothing_sum_compress_sub`, the symbols $`\sum_i \chi_i (a \# \chi_i)` and
$`\sum_j \varphi_j (a \# \psi_j)` of $`\sum_i \chi_i \operatorname{Op}(a) \chi_i` and
$`\sum_j \varphi_j \operatorname{Op}(a) \psi_j` differ by a symbol of order $`m - 2`. -/
theorem exists_coefficient_eq_sum_compress_sub_sum_compress {ι κ : Type*} {s : Finset ι}
    {t : Finset κ} {χ : ι → CoordinateSpace n → ℝ} (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) {φ ψ : κ → CoordinateSpace n → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hψ : ∀ j, ContDiff ℝ ∞ (ψ j))
    (hψc : ∀ j, HasCompactSupport (ψ j))
    (hψφ : ∀ j ∈ t, ∀ x ∈ Function.support (φ j), ψ j =ᶠ[𝓝 x] fun _ ↦ 1)
    {U : Set (CoordinateSpace n)} (hχU : ∀ x ∈ U, ∑ i ∈ s, χ i x ^ 2 = 1)
    (hφU : ∀ x ∈ U, ∑ j ∈ t, φ j x = 1) (ha : ∀ x ∉ U, ∀ ξ, a.coefficient (x, ξ) = 0) :
    ∃ r : Symbol n V W (m - 2), r.coefficient =
      (∑ i ∈ s, a.compress (χ i) (χ i) (hχ i) (hχ i) (hχc i)).coefficient -
        (∑ j ∈ t, a.compress (φ j) (ψ j) (hφ j) (hψ j) (hψc j)).coefficient := by
  obtain ⟨r, hr⟩ := exists_coefficient_eq_sum_compress_sub hχ hχc hχU ha
  obtain ⟨b, hb⟩ := isSmoothing_iff.1 (isSmoothing_sum_compress_sub hφ hψ hψc hψφ hφU ha) (m - 2)
  refine ⟨r - b, ?_⟩
  rw [coefficient_sub, hr, hb, coefficient_sub]
  abel

end Compress

/-! ### Formal adjoints of compressions -/

section Adjoint

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {a : Symbol n V W m}
  {φ ψ : CoordinateSpace n → ℝ}

/-- *The formal adjoint of a compression.* For a symbol {lean}`a` with compact spatial support
between complex Hilbert spaces, and compactly supported smooth real cutoffs {lean}`φ` and {lean}`ψ`,
the formal adjoint of $`u \mapsto \varphi \cdot \operatorname{Op}(a) (\psi u)` is
$`v \mapsto \psi \cdot \operatorname{Op}(a^*) (\varphi v)`, where $`a^*` is the adjoint symbol
({name}`TauCeti.Symbol.adjoint`). In particular the symmetric compression
$`\chi \operatorname{Op}(a) \chi` of a formally self-adjoint quantization is formally self-adjoint.
-/
theorem integral_inner_quantizeSchwartzValue_compress (ha : a.HasCompactSpatialSupport)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, inner ℂ (quantizeSchwartzValue (a.compress φ ψ hφ hψ hψc).coefficient u x) (v x) =
      ∫ x, inner ℂ (u x)
        (quantizeSchwartzValue ((a.adjoint ha).compress ψ φ hψ hφ hφc).coefficient v x) := by
  simp_rw [quantizeSchwartzValue_compress, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  have key := integral_inner_quantizeSchwartzValue_adjoint a ha (SchwartzMap.smulLeftCLM V ψ u)
    (SchwartzMap.smulLeftCLM W φ v)
  simp_rw [SchwartzMap.smulLeftCLM_apply_apply (hφc.hasTemperateGrowth hφ),
    SchwartzMap.smulLeftCLM_apply_apply (hψc.hasTemperateGrowth hψ), ← Complex.coe_smul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal] at key
  exact key

end Adjoint

end Symbol

/-! ### Compressions of classical symbols -/

namespace ClassicalSymbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- *Compressing by a cutoff equal to one keeps the principal symbol.* Let {lean}`c` and {lean}`s`
be classical symbols of order {lean}`m`, {lean}`φ` a compactly supported smooth real function with
$`\varphi = 1` near {lean}`y`, and {lean}`d` a symbol of order $`m - 1`. If {lean}`s` has the
coefficient $`\varphi (c \# \varphi) + d`, then {lean}`s` and {lean}`c` have the same principal
symbol at {lean}`y`. -/
theorem coefficient_principal_eq_of_coefficient_eq_compress_add
    (c s : ClassicalSymbol n V W m) (d : Symbol n V W (m - 1))
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hs : ∀ p, s.toSymbol.coefficient p =
      (c.toSymbol.compress φ φ hφ hφ hφc).coefficient p + d.coefficient p)
    {y : CoordinateSpace n} (hφy : φ =ᶠ[𝓝 y] fun _ ↦ 1) (η : CoordinateSpace n) :
    s.principal.coefficient (y, η) = c.principal.coefficient (y, η) := by
  obtain ⟨r, hr⟩ := c.toSymbol.exists_coefficient_compress_eq hφ hφ hφc
  have hφ1 : φ y = 1 := hφy.self_of_nhds
  have hdφ (k : Fin n) : coordinateDeriv [k] φ y = 0 := by
    rw [coordinateDeriv_singleton, hφy.fderiv_eq]
    simp
  -- At `y`, `s = c + (r + d)` with `r + d` of order `m - 1`.
  refine coefficient_principal_eq_of_forall_coefficient_eq_add (m' := m - 1)
    (by linarith) (t := Symbol.inclusion (by linarith) r + d) (fun ζ ↦ ?_) η
  rw [hs, hr]
  simp [hφ1, hdφ, add_assoc]

/-- *The coefficient of a compressed commutator.* Let {lean}`a` and {lean}`b` be classical symbols
of compact spatial support and {lean}`c₀` the classical symbol of order $`m' + m - 1` of their
commutator $`a \# b - b \# a`. If a classical symbol {lean}`s` quantizes to
$`u \mapsto \varphi \operatorname{Op}(a \# b - b \# a) (\varphi u) + \operatorname{Op}(d) u`, then
{lean}`s` has the coefficient $`\varphi (c_0 \# \varphi) + d`. -/
theorem coefficient_eq_compress_add_of_sharpCommutator {m m' : ℝ}
    {a : ClassicalSymbol n V V m'} {b : ClassicalSymbol n V V m}
    {ha : a.toSymbol.HasCompactSpatialSupport} {hb : b.toSymbol.HasCompactSpatialSupport}
    {c₀ : ClassicalSymbol n V V (m' + m - 1)}
    (hc₀ : inclusion 1 (by simp) c₀ = a.sharpCommutator b ha hb)
    {s : ClassicalSymbol n V V (m' + m - 1)} {d : Symbol n V V (m' + m - 1 - 1)}
    {φ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (h : ∀ (u : 𝓢(CoordinateSpace n, V)) (z : CoordinateSpace n),
      quantizeSchwartzValue s.toSymbol.coefficient u z =
        φ z • (quantizeSchwartzValue (a.sharp b hb).toSymbol.coefficient
            (SchwartzMap.smulLeftCLM V φ u) z -
          quantizeSchwartzValue (b.sharp a ha).toSymbol.coefficient
            (SchwartzMap.smulLeftCLM V φ u) z) +
        quantizeSchwartzValue d.coefficient u z)
    (p : CoordinateSpace n × CoordinateSpace n) :
    s.toSymbol.coefficient p =
      (c₀.toSymbol.compress φ φ hφ hφ hφc).coefficient p + d.coefficient p := by
  -- The coefficient of `c₀` is that of `a # b - b # a`.
  have hc₀coef : c₀.toSymbol.coefficient + (b.sharp a ha).toSymbol.coefficient =
      (a.sharp b hb).toSymbol.coefficient := by
    funext z
    have h := congrArg (fun t : ClassicalSymbol n V V (m' + m) ↦ t.toSymbol.coefficient z) hc₀
    simp only [toSymbol_inclusion, Symbol.coefficient_inclusion,
      coefficient_toSymbol_sharpCommutator] at h
    rw [Pi.add_apply, h, toSymbol_sharp, toSymbol_sharp, sub_add_cancel]
  have hs := Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq (a := s.toSymbol)
    (b := c₀.toSymbol.compress φ φ hφ hφ hφc + Symbol.inclusion (by linarith) d)
    fun u _ ↦ funext fun z ↦ by
      rw [Symbol.coefficient_add, Symbol.coefficient_inclusion,
        Symbol.quantizeSchwartzValue_coefficient_add, Symbol.quantizeSchwartzValue_compress, h,
        ← hc₀coef, Symbol.quantizeSchwartzValue_coefficient_add, add_sub_cancel_right]
  rw [hs, Symbol.coefficient_add, Symbol.coefficient_inclusion, Pi.add_apply]

end ClassicalSymbol

end TauCeti
