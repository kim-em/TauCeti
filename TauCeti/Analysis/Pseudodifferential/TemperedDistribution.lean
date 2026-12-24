/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Transpose
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.LineSpatialDeriv
public import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
import TauCeti.Analysis.Pseudodifferential.Recovery
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudodifferential operators on tempered distributions

Let $`a` be a scalar symbol of order $`m` on $`\mathbb{R}^n` whose estimates hold uniformly in the
position ({name}`TauCeti.Symbol.IsUniform`). Its quantization $`\operatorname{Op}(a)` is a
continuous operator on Schwartz space ({name}`TauCeti.Symbol.quantizeUniformCLM`), and so is its
transpose $`\operatorname{Op}(a)^t` for the bilinear pairing
$`\langle \varphi, u \rangle = \int \varphi u`:
$`\int \varphi \cdot \operatorname{Op}(a) u = \int \operatorname{Op}(a)^t \varphi \cdot u` for all
Schwartz functions $`u` and $`\varphi` ({name}`TauCeti.Symbol.transposeUniformCLM`,
{name}`TauCeti.Symbol.integral_mul_quantizeUniformCLM`). The transpose is obtained from the formal
adjoint $`\operatorname{Op}_R(\bar{a})` ({name}`TauCeti.Symbol.integral_inner_quantizeUniformCLM`)
by conjugating its input and output, and it is the only operator with this property
({name}`TauCeti.Symbol.eq_transposeUniformCLM`).

Duality then extends $`\operatorname{Op}(a)` to tempered distributions with values in any
topological vector space $`F`: $`\operatorname{Op}(a) T = T \circ \operatorname{Op}(a)^t`
({forward}`TauCeti.Symbol.quantizeTempered`), a continuous operator on
$`\mathcal{S}'(\mathbb{R}^n, F)` for the topology of pointwise convergence. On the tempered
distribution of a Schwartz function $`u` it gives the tempered distribution of
$`\operatorname{Op}(a) u` ({forward}`TauCeti.Symbol.quantizeTempered_toTemperedDistributionCLM`),
and every Sobolev realization $`H^s \to H^r` of $`\operatorname{Op}(a)`, such as
{name}`TauCeti.Symbol.quantizeSobolev` for a symbol with compact spatial support, is the restriction
of this one operator to $`H^s` ({forward}`TauCeti.Symbol.toDistr_eq_quantizeTempered`,
{forward}`TauCeti.Symbol.toDistr_quantizeSobolev`). Pseudodifferential operators thus act on
arbitrary tempered distributions, as needed for distributional regularity and for wave front sets,
compatibly with all their Sobolev mappings.

The rules of the calculus on Schwartz space carry over to distributions, since an identity between
transposes is detected by testing against Schwartz functions:

* a constant symbol $`T` acts as multiplication by $`T(1)`, so the symbol $`1` is the identity
  ({forward}`TauCeti.Symbol.quantizeTempered_const`);
* $`\partial_j (\operatorname{Op}(a) T) = \operatorname{Op}(a) (\partial_j T) + \operatorname{Op}(\partial_{x_j} a) T`
  ({forward}`TauCeti.Symbol.lineDerivOp_quantizeTempered`), with distributional derivatives;
* $`\operatorname{Op}(a) (\partial_v T) = i \operatorname{Op}(a \langle\!\langle \xi, v \rangle\!\rangle) T`
  ({forward}`TauCeti.Symbol.quantizeTempered_lineDerivOp`);
* $`x_j \operatorname{Op}(a) T = \operatorname{Op}(a) (x_j T) + i \operatorname{Op}(\partial_{\xi_j} a) T`
  ({forward}`TauCeti.Symbol.smulLeftCLM_quantizeTempered`);
* for $`b` with compact spatial support,
  $`\operatorname{Op}(a \# b) = \operatorname{Op}(a) \circ \operatorname{Op}(b)` on tempered
  distributions ({forward}`TauCeti.Symbol.quantizeTempered_sharp`), from the same identity on
  Schwartz space ({name}`TauCeti.Symbol.quantizeUniformCLM_sharp`);
* the symbol $`\varphi(x)` acts as multiplication by $`\varphi`
  ({forward}`TauCeti.Symbol.quantizeTempered_ofSpatial_smul_id`);
* for a Fourier multiplier $`g(D)` in the frequency $`\zeta = \xi / 2\pi`,
  $`\operatorname{Op}(a) \circ g(D) = \operatorname{Op}(g(\xi / 2\pi) a)`
  ({forward}`TauCeti.Symbol.IsUniform.quantizeTempered_fourierMultiplierCLM`); with the Bessel
  potential $`J^m` this reduces a symbol of order $`m` to one of order $`0`,
  $`\operatorname{Op}(a) = \operatorname{Op}(a \langle\xi / 2\pi\rangle^{-m}) \circ J^m`
  ({forward}`TauCeti.Symbol.IsUniform.quantizeTempered_eq_comp_besselPotential`);
* $`\partial_v (\operatorname{Op}(a) T) = \operatorname{Op}(a) (\partial_v T) + \operatorname{Op}(\partial_{x, v} a) T`
  in every direction $`v` ({forward}`TauCeti.Symbol.lineDerivOp_quantizeTempered_eq_add`), and
  $`\operatorname{Op}(a)` is additive in the symbol
  ({forward}`TauCeti.Symbol.quantizeTempered_zero`, {forward}`TauCeti.Symbol.quantizeTempered_add`,
  {forward}`TauCeti.Symbol.quantizeTempered_sum`).

In particular, for a symbol of order $`m` with compact spatial support, $`\operatorname{Op}(a)` maps
tempered distributions of Sobolev order $`s` to tempered distributions of Sobolev order $`s - m`
({forward}`TauCeti.Symbol.memSobolev_quantizeTempered`).

The full symbol is recovered exactly from the operator on tempered distributions by testing on
exponentials. The exponential $`e_{\xi}(y) = \exp(i \langle\!\langle y, \xi \rangle\!\rangle)` is
not a Schwartz function, but it has temperate growth, hence is a tempered distribution, and

$`\operatorname{Op}(a) e_{\xi} = (x \mapsto \exp(i \langle\!\langle x, \xi \rangle\!\rangle) a(x, \xi))`

as tempered distributions
({forward}`TauCeti.Symbol.quantizeTempered_toTemperedDistribution_exp_inner_mul_I`, with the tested
form {forward}`TauCeti.Symbol.quantizeTempered_toTemperedDistribution_exp_inner_mul_I_apply`), that
is,
$`a(x, \xi) = \exp(-i \langle\!\langle x, \xi \rangle\!\rangle) (\operatorname{Op}(a) e_{\xi})(x)`.
The function on the right has temperate growth since the position slices of a uniform symbol have
bounded derivatives ({name}`TauCeti.Symbol.IsUniform.hasTemperateGrowth_coefficient_slice`). The
proof tests the transpose identity on the cut-off exponentials
$`y \mapsto \exp(i \langle\!\langle y, \xi \rangle\!\rangle) \psi(\varepsilon y)`, with
$`\psi(0) = 1`, and lets $`\varepsilon \to 0`: on one side they tend to $`e_{\xi}` as tempered
distributions ({name}`SchwartzMap.tendsto_integral_mul_cutoffExponential`), on the other their
quantizations tend to $`\exp(i \langle\!\langle x, \xi \rangle\!\rangle) a(x, \xi)` boundedly in
$`x`
({name}`TauCeti.Symbol.IsUniform.tendsto_integral_smul_quantizeSchwartzValue_cutoffExponential`).

A spatial cutoff $`\psi` equal to $`1` wherever the symbol $`r` does not vanish identically leaves
$`\operatorname{Op}(r) T` unchanged: $`\psi \operatorname{Op}(r) T = \operatorname{Op}(r) T`
({forward}`TauCeti.Symbol.smulLeftCLM_quantizeTempered_of_eq_one`). For a symbol with compact
spatial support, $`\psi` can be chosen to be a compactly supported Schwartz function
({forward}`TauCeti.Symbol.HasCompactSpatialSupport.exists_smulLeftCLM_quantizeTempered_eq`).

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §1.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
* R. Melrose, _Pseudodifferential operators on Euclidean space_, Chapter 2, MIT 18.199 (2008),
  §2.8, (2.75)–(2.77), for the recovery of the full symbol from exponentials.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped SchwartzMap BesselPotentialSpace RealInnerProductSpace LineDeriv

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ}

/-! ### Quantization of tempered distributions -/

section Tempered

variable (F : Type*) [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

/-- *Pseudodifferential operators on tempered distributions.* For a scalar symbol {lean}`a` whose
estimates are uniform in the position, the quantization $`\operatorname{Op}(a)` acts on tempered
distributions with values in {lean}`F` by duality,
$`\operatorname{Op}(a) T = T \circ \operatorname{Op}(a)^t`
({name}`TauCeti.Symbol.transposeUniformCLM`), a continuous operator on
$`\mathcal{S}'(\mathbb{R}^n, F)`. It extends the quantization of Schwartz functions
({forward}`TauCeti.Symbol.quantizeTempered_toTemperedDistributionCLM`) and of Sobolev spaces
({forward}`TauCeti.Symbol.toDistr_eq_quantizeTempered`). -/
def quantizeTempered (a : Symbol n ℂ ℂ m) (ha : a.IsUniform) :
    𝓢'(CoordinateSpace n, F) →L[ℂ] 𝓢'(CoordinateSpace n, F) :=
  PointwiseConvergenceCLM.precomp F (transposeUniformCLM a ha)

variable {F}

/-- $`(\operatorname{Op}(a) T) \varphi = T (\operatorname{Op}(a)^t \varphi)`. -/
@[simp]
theorem quantizeTempered_apply_apply (a : Symbol n ℂ ℂ m) (ha : a.IsUniform)
    (T : 𝓢'(CoordinateSpace n, F)) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    quantizeTempered F a ha T φ = T (transposeUniformCLM a ha φ) :=
  (rfl)

/-- On the tempered distribution of a Schwartz function {lean}`u`, $`\operatorname{Op}(a)` gives the
tempered distribution of $`\operatorname{Op}(a) u`. -/
@[simp]
theorem quantizeTempered_toTemperedDistributionCLM (a : Symbol n ℂ ℂ m) (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    quantizeTempered ℂ a ha (SchwartzMap.toTemperedDistributionCLM _ ℂ volume u) =
      SchwartzMap.toTemperedDistributionCLM _ ℂ volume (quantizeUniformCLM a ha u) := by
  ext φ
  simp only [quantizeTempered_apply_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply,
    smul_eq_mul]
  exact (integral_mul_quantizeUniformCLM a ha u φ).symm

/-- $`\operatorname{Op}(a)` on tempered distributions is additive in the symbol. -/
theorem quantizeTempered_add {a b : Symbol n ℂ ℂ m} (ha : a.IsUniform) (hb : b.IsUniform) :
    quantizeTempered F (a + b) (ha.add hb) = quantizeTempered F a ha + quantizeTempered F b hb := by
  ext T φ
  simp [transposeUniformCLM_add ha hb]

/-- $`\operatorname{Op}(a)` on tempered distributions is homogeneous in the symbol. -/
theorem quantizeTempered_smul {a : Symbol n ℂ ℂ m} (ha : a.IsUniform) (c : ℂ) :
    quantizeTempered F (c • a) (ha.smul c) = c • quantizeTempered F a ha := by
  ext T φ
  simp [transposeUniformCLM_smul ha c]

/-- $`\operatorname{Op}(a)` on tempered distributions does not depend on the order at which
{lean}`a` is considered. -/
theorem quantizeTempered_inclusion {a : Symbol n ℂ ℂ m} (ha : a.IsUniform) (h : m ≤ m') :
    quantizeTempered F (inclusion h a) (ha.inclusion h) = quantizeTempered F a ha := by
  ext T φ
  simp [transposeUniformCLM_inclusion ha h]

/-- $`\operatorname{Op}(a)` on tempered distributions depends only on the coefficient of {lean}`a`.
-/
theorem quantizeTempered_congr {a : Symbol n ℂ ℂ m} {b : Symbol n ℂ ℂ m'} (ha : a.IsUniform)
    (hb : b.IsUniform) (h : a.coefficient = b.coefficient) :
    quantizeTempered F a ha = quantizeTempered F b hb := by
  ext T φ
  simp [transposeUniformCLM_congr ha hb h]

/-- $`\operatorname{Op}(0) = 0` on tempered distributions. -/
@[simp]
theorem quantizeTempered_zero : quantizeTempered F (0 : Symbol n ℂ ℂ m) isUniform_zero = 0 := by
  have h := quantizeTempered_smul (F := F) (isUniform_zero (n := n) (m := m) (V := ℂ) (W := ℂ)) 0
  exact (quantizeTempered_congr _ _ (by simp)).trans (h.trans (zero_smul _ _))

/-- $`\operatorname{Op}(a)` on tempered distributions is additive in the symbol, for finite sums. -/
theorem quantizeTempered_sum {ι : Type*} {a : ι → Symbol n ℂ ℂ m} (ha : ∀ i, (a i).IsUniform)
    (s : Finset ι) :
    quantizeTempered F (∑ i ∈ s, a i) (IsUniform.sum fun i _ ↦ ha i) =
      ∑ i ∈ s, quantizeTempered F (a i) (ha i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (quantizeTempered_congr _ (isUniform_zero (m := m)) (by simp)).trans
      (by rw [quantizeTempered_zero, Finset.sum_empty])
  | insert i s hi ih =>
    conv_rhs => rw [Finset.sum_insert hi, ← ih, ← quantizeTempered_add]
    exact quantizeTempered_congr _ _ (by rw [Finset.sum_insert hi])

/-- A constant symbol {lean}`T` acts on tempered distributions as multiplication by {lean}`T 1`; in
particular the symbol $`1` acts as the identity. -/
theorem quantizeTempered_const (T : ℂ →L[ℂ] ℂ) :
    quantizeTempered F (n := n) (const T) (isUniform_const T) =
      T 1 • ContinuousLinearMap.id ℂ _ := by
  ext S φ
  simp [transposeUniformCLM_const]

/-- *Commutator with a derivative.*
$`\partial_j (\operatorname{Op}(a) T) = \operatorname{Op}(a) (\partial_j T) + \operatorname{Op}(\partial_{x_j} a) T`
for every tempered distribution {lean}`T`. -/
theorem lineDerivOp_quantizeTempered (a : Symbol n ℂ ℂ m) (ha : a.IsUniform) (j : Fin n)
    (T : 𝓢'(CoordinateSpace n, F)) :
    ∂_{EuclideanSpace.single j (1 : ℝ)} (quantizeTempered F a ha T) =
      quantizeTempered F a ha (∂_{EuclideanSpace.single j (1 : ℝ)} T) +
        quantizeTempered F (spatialDeriv j a) (ha.spatialDeriv j) T := by
  ext φ
  simp only [TemperedDistribution.lineDerivOp_apply_apply, quantizeTempered_apply_apply, map_neg,
    transposeUniformCLM_lineDerivOp, neg_sub, map_sub, add_apply]
  abel

/-- *Commutator with a directional derivative.*
$`\partial_v (\operatorname{Op}(a) T) = \operatorname{Op}(a) (\partial_v T) + \operatorname{Op}(\partial_{x, v} a) T`
for every tempered distribution {lean}`T` and every direction {lean}`v`. -/
theorem lineDerivOp_quantizeTempered_eq_add {a : Symbol n ℂ ℂ m} (ha : a.IsUniform)
    (v : CoordinateSpace n) (T : 𝓢'(CoordinateSpace n, F)) :
    ∂_{v} (quantizeTempered F a ha T) =
      quantizeTempered F a ha (∂_{v} T) +
        quantizeTempered F (lineSpatialDeriv v a) (ha.lineSpatialDeriv v) T := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hd (S : 𝓢'(CoordinateSpace n, F)) :
      ∂_{v} S = ∑ j, ((v j : ℝ) : ℂ) • ∂_{EuclideanSpace.single j (1 : ℝ)} S := by
    ext φ
    conv_lhs => rw [hv]
    simp only [TemperedDistribution.lineDerivOp_apply_apply, LineDeriv.lineDerivOp_left_sum,
      LineDeriv.lineDerivOp_left_smul, ← smul_neg, sum_apply, smul_apply, ← Complex.coe_smul,
      map_smul]
  have hq : quantizeTempered F (lineSpatialDeriv v a) (ha.lineSpatialDeriv v) =
      ∑ j, ((v j : ℝ) : ℂ) • quantizeTempered F (spatialDeriv j a) (ha.spatialDeriv j) := by
    rw [← Finset.sum_congr rfl fun j _ ↦ quantizeTempered_smul (ha.spatialDeriv j) _,
      ← quantizeTempered_sum (fun j ↦ (ha.spatialDeriv j).smul _) Finset.univ]
    exact quantizeTempered_congr _ _ (by rw [lineSpatialDeriv_apply])
  rw [hd, hd, hq, map_sum]
  simp only [map_smul, lineDerivOp_quantizeTempered, smul_add, Finset.sum_add_distrib, sum_apply,
    smul_apply]

/-- *Composition with a derivative on the right.*
$`\operatorname{Op}(a) (\partial_v T) = i \operatorname{Op}(a \langle\!\langle \xi, v \rangle\!\rangle) T`
for every tempered distribution {lean}`T`. -/
theorem quantizeTempered_lineDerivOp (a : Symbol n ℂ ℂ m) (ha : a.IsUniform)
    (v : CoordinateSpace n) (T : 𝓢'(CoordinateSpace n, F)) :
    quantizeTempered F a ha (∂_{v} T) =
      I • quantizeTempered F (a.comp (ofInner v)) (ha.comp (isUniform_ofInner v)) T := by
  ext φ
  simp [transposeUniformCLM_comp_ofInner ha, smul_smul]

/-- *Commutator with a coordinate function.*
$`x_j \operatorname{Op}(a) T = \operatorname{Op}(a) (x_j T) + i \operatorname{Op}(\partial_{\xi_j} a) T`
for every tempered distribution {lean}`T`. -/
theorem smulLeftCLM_quantizeTempered (a : Symbol n ℂ ℂ m) (ha : a.IsUniform) (j : Fin n)
    (T : 𝓢'(CoordinateSpace n, F)) :
    TemperedDistribution.smulLeftCLM F (fun y : CoordinateSpace n ↦ ((y j : ℝ) : ℂ))
        (quantizeTempered F a ha T) =
      quantizeTempered F a ha
          (TemperedDistribution.smulLeftCLM F (fun y : CoordinateSpace n ↦ ((y j : ℝ) : ℂ)) T) +
        I • quantizeTempered F (frequencyDeriv j a) (ha.frequencyDeriv j) T := by
  ext φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, quantizeTempered_apply_apply,
    transposeUniformCLM_smulLeftCLM, map_add, map_smul, add_apply, smul_apply]

/-- *Composition of quantizations on tempered distributions.* For a symbol {lean}`b` with compact
spatial support, $`\operatorname{Op}(a \# b) = \operatorname{Op}(a) \circ \operatorname{Op}(b)` on
$`\mathcal{S}'(\mathbb{R}^n, F)`. -/
theorem quantizeTempered_sharp {a : Symbol n ℂ ℂ m'} {b : Symbol n ℂ ℂ m} (ha : a.IsUniform)
    (hb : b.HasCompactSpatialSupport) :
    quantizeTempered F (a.sharp b hb) (ha.sharp hb) =
      quantizeTempered F a ha ∘L quantizeTempered F b hb.isUniform := by
  ext T φ
  simp only [quantizeTempered_apply_apply, transposeUniformCLM_sharp ha hb,
    ContinuousLinearMap.comp_apply]

/-- *Multiplication operators.* For a Schwartz function {lean}`φ` such that the symbol
$`\varphi(x) id` of order $`0` is uniform, for instance a compactly supported {lean}`φ`
({name}`TauCeti.Symbol.hasCompactSpatialSupport_ofSpatial_smul_id`), this symbol quantizes to
multiplication by {lean}`φ` on tempered distributions. -/
theorem quantizeTempered_ofSpatial_smul_id (φ : 𝓢(CoordinateSpace n, ℂ))
    (h : (ofSpatial (fun x ↦ φ x • ContinuousLinearMap.id ℂ ℂ)
      ((φ.smooth ⊤).smul contDiff_const)).IsUniform) :
    quantizeTempered F (ofSpatial _ _) h = TemperedDistribution.smulLeftCLM F φ := by
  have key : transposeUniformCLM (ofSpatial (fun x ↦ φ x • ContinuousLinearMap.id ℂ ℂ)
      ((φ.smooth ⊤).smul contDiff_const)) h = SchwartzMap.smulLeftCLM ℂ φ := by
    refine (eq_transposeUniformCLM fun u ψ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)).symm
    dsimp only
    rw [quantizeUniformCLM_ofSpatial_apply _ h u x,
      SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  ext T ψ
  simp only [quantizeTempered_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply, key]

end Tempered

/-! ### Composition with Fourier multipliers -/

section Multiplier

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *Composition with a Fourier multiplier on the right.* For Mathlib's Fourier multiplier $`g(D)`
in the frequency $`\zeta`, $`\operatorname{Op}(a) \circ g(D) = \operatorname{Op}(b)` on tempered
distributions, where $`b(x, \xi) = g(\xi / 2\pi) a(x, \xi)` in the angular frequency $`\xi`. -/
theorem IsUniform.quantizeTempered_fourierMultiplierCLM {a : Symbol n ℂ ℂ m}
    (ha : a.IsUniform) {b : Symbol n ℂ ℂ m'} (hb : b.IsUniform) {g : CoordinateSpace n → ℂ}
    (hg : g.HasTemperateGrowth)
    (hab : ∀ x ξ, b.coefficient (x, ξ) = g ((2 * Real.pi)⁻¹ • ξ) • a.coefficient (x, ξ))
    (T : 𝓢'(CoordinateSpace n, F)) :
    quantizeTempered F a ha (TemperedDistribution.fourierMultiplierCLM F g T) =
      quantizeTempered F b hb T := by
  -- On Schwartz space, `g(-D) ∘ Op(a)ᵗ = Op(b)ᵗ`.
  have hS : SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ g (-ξ)) ∘L transposeUniformCLM a ha =
      transposeUniformCLM b hb := by
    refine eq_transposeUniformCLM fun u φ ↦ ?_
    have h := congrArg (fun T : 𝓢'(CoordinateSpace n, ℂ) ↦ T (transposeUniformCLM a ha φ))
      (TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hg u)
    simp only [TemperedDistribution.fourierMultiplierCLM_apply_apply_transpose,
      SchwartzMap.toTemperedDistributionCLM_apply_apply, smul_eq_mul] at h
    rw [ContinuousLinearMap.comp_apply, h, ← integral_mul_quantizeUniformCLM]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [quantizeUniformCLM_apply, quantizeUniformCLM_apply,
      quantizeSchwartzValue_fourierMultiplierCLM hg]
    congr 2
    ext p : 1
    exact hab p.1 p.2
  ext φ
  rw [quantizeTempered_apply_apply, quantizeTempered_apply_apply,
    TemperedDistribution.fourierMultiplierCLM_apply_apply_transpose, ← hS,
    ContinuousLinearMap.comp_apply]

/-- *Reduction to order zero.* For a uniform symbol {lean}`a` of order {lean}`m`,
$`\operatorname{Op}(a) = \operatorname{Op}(a \langle\xi / 2\pi\rangle^{-m}) \circ J^m` on tempered
distributions, where $`J^m` is the Bessel potential of order {lean}`m` and the first factor is a
uniform symbol of order $`0`. -/
theorem IsUniform.quantizeTempered_eq_comp_besselPotential {a : Symbol n ℂ ℂ m}
    (ha : a.IsUniform) (T : 𝓢'(CoordinateSpace n, F)) :
    quantizeTempered F a ha T = quantizeTempered F
      (Symbol.inclusion (add_neg_cancel m).le (a.comp (Symbol.besselPotential (-m))))
      ((ha.comp (isUniform_besselPotential _)).inclusion _)
      (TemperedDistribution.besselPotential (CoordinateSpace n) F m T) := by
  have hg : (fun ζ : CoordinateSpace n ↦
      (((1 + ‖ζ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _
  have hab (x ξ : CoordinateSpace n) :
      a.coefficient (x, ξ) = (((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ) •
        (Symbol.inclusion (add_neg_cancel m).le
          (a.comp (Symbol.besselPotential (-m)))).coefficient (x, ξ) := by
    have h := congrFun (coefficient_comp_besselPotential_comp_besselPotential a (-m) m) (x, ξ)
    rw [neg_add_cancel, coefficient_comp_besselPotential_zero] at h
    rw [← h, coefficient_comp, coefficient_besselPotential, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id, coefficient_inclusion]
  rw [TemperedDistribution.besselPotential]
  exact (IsUniform.quantizeTempered_fourierMultiplierCLM (F := F)
    ((ha.comp (isUniform_besselPotential _)).inclusion _) ha hg hab T).symm

end Multiplier

/-! ### Comparison with the Sobolev mappings -/

section Sobolev

/-- *Sobolev realizations are restrictions of the tempered one.* Any bounded operator
$`T : H^s(\mathbb{R}^n) \to H^r(\mathbb{R}^n)` that agrees with $`\operatorname{Op}(a)` on Schwartz
functions is the restriction of
$`\operatorname{Op}(a) : \mathcal{S}'(\mathbb{R}^n, \mathbb{C}) \to \mathcal{S}'(\mathbb{R}^n, \mathbb{C})`
to $`H^s`: $`T f = \operatorname{Op}(a) f` as tempered distributions. This applies to
{name}`TauCeti.Symbol.quantizeSobolev` ({forward}`TauCeti.Symbol.toDistr_quantizeSobolev`) and to
the Sobolev mappings of uniform symbols. -/
theorem toDistr_eq_quantizeTempered {a : Symbol n ℂ ℂ m} (ha : a.IsUniform) {s r : ℝ}
    {T : H^{s}(CoordinateSpace n) →L[ℂ] H^{r}(CoordinateSpace n)}
    (hT : ∀ u φ : 𝓢(CoordinateSpace n, ℂ),
      (T (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ =
        ∫ x, φ x • quantizeSchwartzValue a.coefficient u x)
    (f : H^{s}(CoordinateSpace n)) :
    (T f).toDistr = quantizeTempered ℂ a ha f.toDistr := by
  have key : BesselPotentialSpace.toDistrCLM _ ℂ r 2 ∘L T =
      quantizeTempered ℂ a ha ∘L BesselPotentialSpace.toDistrCLM _ ℂ s 2 := by
    refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦ ?_
    ext φ
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistrCLM_apply, hT,
      quantizeTempered_apply_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.coe_apply, smul_eq_mul, ← integral_mul_quantizeUniformCLM,
      quantizeUniformCLM_apply]
  simpa using congr($key f)

/-- For a symbol with compact spatial support, $`\operatorname{Op}(a) : H^s \to H^{s - m}`
({name}`TauCeti.Symbol.quantizeSobolev`) is the restriction of $`\operatorname{Op}(a)` on tempered
distributions. -/
theorem toDistr_quantizeSobolev {a : Symbol n ℂ ℂ m} (ha : a.HasCompactSpatialSupport) (s : ℝ)
    (f : H^{s}(CoordinateSpace n)) :
    (a.quantizeSobolev ha s f).toDistr = quantizeTempered ℂ a ha.isUniform f.toDistr :=
  toDistr_eq_quantizeTempered ha.isUniform
    (toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply ha s) f

/-- *Sobolev mapping on tempered distributions.* For a symbol {lean}`a` of order {lean}`m` with
compact spatial support, $`\operatorname{Op}(a)` maps every tempered distribution of Sobolev order
{lean}`s` to one of Sobolev order $`s - m`. -/
theorem memSobolev_quantizeTempered {a : Symbol n ℂ ℂ m} (ha : a.HasCompactSpatialSupport)
    {s : ℝ} {T : 𝓢'(CoordinateSpace n, ℂ)} (hT : T.MemSobolev s 2) :
    (quantizeTempered ℂ a ha.isUniform T).MemSobolev (s - m) 2 := by
  rw [← hT.toBesselPotentialSpace_toDistr, ← toDistr_quantizeSobolev ha s]
  exact BesselPotentialSpace.memSobolev_toDistr _

/-- *Components of a matrix-valued quantization on tempered distributions.* For a symbol {lean}`a`
with values in {lean}`V →L[ℂ] W` and compact spatial support, a basis $`(e_j)` of {lean}`V` with
dual basis $`(c_j)` and a functional {lean}`ℓ` on {lean}`W`, the component
$`\mathcal{l} \circ \operatorname{Op}(a) u` of $`u \in H^s(\mathbb{R}^n; V)` is the sum over $`j` of
the scalar operators $`\operatorname{Op}(\mathcal{l} \circ a \circ e_j)` on tempered distributions,
applied to the coordinates $`c_j \circ u`. -/
theorem postcomp_toDistr_quantizeSobolev {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V)
    (ℓ : W →L[ℂ] ℂ) {s : ℝ} (u : H^{s}(CoordinateSpace n, V)) :
    PointwiseConvergenceCLM.postcomp _ ℓ (a.quantizeSobolev ha s u).toDistr =
      ∑ j, quantizeTempered ℂ (a.map (entryMap ℓ (b j))) (ha.map _).isUniform
        (PointwiseConvergenceCLM.postcomp _ (b.coord j).toContinuousLinearMap u.toDistr) := by
  have h := congrArg (fun L ↦ (L u).toDistr) (postcomp_comp_quantizeSobolev ha b ℓ s)
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply] at h
  rw [← BesselPotentialSpace.toDistr_postcomp, h, ← BesselPotentialSpace.toDistrCLM_apply,
    map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [BesselPotentialSpace.toDistrCLM_apply, toDistr_quantizeSobolev,
    BesselPotentialSpace.toDistr_postcomp]

end Sobolev

/-! ### Recovery of the symbol from exponentials -/

section Exponential

open scoped Topology

/-- *Recovery of the symbol from exponentials, on tempered distributions.* For a scalar symbol
{lean}`a` with estimates uniform in the position, $`\operatorname{Op}(a)` sends the exponential
$`e_{\xi}(y) = \exp(i \langle\!\langle y, \xi \rangle\!\rangle)`, as a tempered distribution, to the
function $`x \mapsto \exp(i \langle\!\langle x, \xi \rangle\!\rangle) a(x, \xi)`: for every Schwartz
function {lean}`φ`,

$`(\operatorname{Op}(a) e_{\xi}) \varphi = \int \varphi(x) \exp(i \langle\!\langle x, \xi \rangle\!\rangle) a(x, \xi) \, dx`.

Thus
$`a(x, \xi) = \exp(-i \langle\!\langle x, \xi \rangle\!\rangle) (\operatorname{Op}(a) e_{\xi})(x)`
holds exactly, for the action of $`\operatorname{Op}(a)` on tempered distributions by duality; see
{forward}`TauCeti.Symbol.quantizeTempered_toTemperedDistribution_exp_inner_mul_I` for the identity
of tempered distributions. -/
theorem quantizeTempered_toTemperedDistribution_exp_inner_mul_I_apply (a : Symbol n ℂ ℂ m)
    (ha : a.IsUniform) (ξ : CoordinateSpace n) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    quantizeTempered ℂ a ha (Function.HasTemperateGrowth.toTemperedDistribution volume
        (Function.hasTemperateGrowth_exp_inner_mul_I ξ)) φ =
      ∫ x, φ x * (Complex.exp (⟪x, ξ⟫ * I) * a.coefficient (x, ξ) 1) := by
  -- A Schwartz function `ψ` with `ψ 0 = 1`, the cutoff of the exponentials.
  obtain ⟨ψ, -, -, hψ⟩ := (isCompact_singleton (x := (0 : CoordinateSpace n)))
    |>.exists_schwartzMap_cutoff isOpen_univ (Set.subset_univ _)
  replace hψ : ψ 0 = 1 := hψ.self_of_nhdsSet 0 rfl
  -- Pair the transpose identity `∫ φ Op(a) u = ∫ Op(a)ᵗ φ u` on the cut-off exponentials
  -- `u = (y ↦ exp(i ⟪y, ξ⟫) ψ(ε y))`, and let `ε → 0` on both sides.
  set t := transposeUniformCLM a ha φ
  have hleft := ha.tendsto_integral_smul_quantizeSchwartzValue_cutoffExponential ξ hψ 1
    φ.integrable
  have hright := ψ.tendsto_integral_mul_cutoffExponential t.integrable ξ
  have hlim := tendsto_nhds_unique hright (hleft.congr fun ε ↦ by
    simpa only [smul_eq_mul, quantizeUniformCLM_apply] using
      integral_mul_quantizeUniformCLM a ha (ψ.cutoffExponential ε ξ 1) φ)
  simpa only [quantizeTempered_apply_apply, hψ, one_mul, smul_eq_mul,
    Function.HasTemperateGrowth.toTemperedDistribution_apply] using hlim

/-- *Recovery of the symbol from exponentials, on tempered distributions.* For a scalar symbol
{lean}`a` with estimates uniform in the position, $`\operatorname{Op}(a)` sends the tempered
distribution of the exponential $`e_{\xi}(y) = \exp(i \langle\!\langle y, \xi \rangle\!\rangle)` to
that of the function $`x \mapsto \exp(i \langle\!\langle x, \xi \rangle\!\rangle) a(x, \xi)`. -/
theorem quantizeTempered_toTemperedDistribution_exp_inner_mul_I (a : Symbol n ℂ ℂ m)
    (ha : a.IsUniform) (ξ : CoordinateSpace n) :
    quantizeTempered ℂ a ha (Function.HasTemperateGrowth.toTemperedDistribution volume
        (Function.hasTemperateGrowth_exp_inner_mul_I ξ)) =
      Function.HasTemperateGrowth.toTemperedDistribution volume
        ((Function.hasTemperateGrowth_exp_inner_mul_I ξ).mul
          (((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ).hasTemperateGrowth.comp
            (ha.hasTemperateGrowth_coefficient_slice ξ))) := by
  ext φ
  rw [quantizeTempered_toTemperedDistribution_exp_inner_mul_I_apply]
  simp only [Function.HasTemperateGrowth.toTemperedDistribution_apply, smul_eq_mul,
    ContinuousLinearMap.coe_restrictScalars', Pi.mul_apply, Function.comp_apply,
    ContinuousLinearMap.apply_apply]

end Exponential

/-! ### Spatial cutoffs -/

section Cutoff

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F] {r : Symbol n ℂ ℂ m}

/-- *Spatial cutoffs.* If {lean}`ψ`, of temperate growth, is $`1` at every position at which the
symbol {lean}`r` does not vanish identically, then
$`\psi \operatorname{Op}(r) T = \operatorname{Op}(r) T` for every tempered distribution {lean}`T`.
-/
theorem smulLeftCLM_quantizeTempered_of_eq_one (hr : r.IsUniform)
    {ψ : CoordinateSpace n → ℂ} (hψg : ψ.HasTemperateGrowth)
    (hψ : ∀ x ξ, r.coefficient (x, ξ) ≠ 0 → ψ x = 1) (T : 𝓢'(CoordinateSpace n, F)) :
    TemperedDistribution.smulLeftCLM F ψ (quantizeTempered F r hr T) =
      quantizeTempered F r hr T := by
  -- `ψ Op(r) u = Op(r) u` pointwise, so `Op(r)ᵗ (ψ φ) = Op(r)ᵗ φ`.
  have hpt (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
      ψ x * quantizeUniformCLM r hr u x = quantizeUniformCLM r hr u x := by
    by_cases hx : ∀ ξ, r.coefficient (x, ξ) = 0
    · rw [quantizeUniformCLM_apply, quantizeSchwartzValue_congr_left (b := 0) hx u,
        quantizeSchwartzValue_zero_left, mul_zero]
    · obtain ⟨ξ, hξ⟩ := not_forall.1 hx
      rw [hψ x ξ hξ, one_mul]
  have key : transposeUniformCLM r hr ∘L SchwartzMap.smulLeftCLM ℂ ψ =
      transposeUniformCLM r hr := by
    refine eq_transposeUniformCLM fun u φ ↦ ?_
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ← integral_mul_quantizeUniformCLM]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [SchwartzMap.smulLeftCLM_apply_apply hψg, smul_eq_mul]
    rw [mul_comm (ψ x), mul_assoc, hpt]
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, quantizeTempered_apply_apply,
    quantizeTempered_apply_apply, ← ContinuousLinearMap.comp_apply, key]

/-- *Compactly supported spatial cutoffs.* For a symbol {lean}`r` with compact spatial support there
is a compactly supported Schwartz function $`\psi` with
$`\psi \operatorname{Op}(r) T = \operatorname{Op}(r) T` for every tempered distribution $`T`. -/
theorem HasCompactSpatialSupport.exists_smulLeftCLM_quantizeTempered_eq
    (hr : r.HasCompactSpatialSupport) :
    ∃ ψ : 𝓢(CoordinateSpace n, ℂ), HasCompactSupport ψ ∧ ∀ T : 𝓢'(CoordinateSpace n, F),
      TemperedDistribution.smulLeftCLM F ψ (quantizeTempered F r hr.isUniform T) =
        quantizeTempered F r hr.isUniform T := by
  obtain ⟨K, hK, hKr⟩ := hasCompactSpatialSupport_iff.1 hr
  obtain ⟨ψ, hψc, -, hψ⟩ := hK.exists_schwartzMap_cutoff isOpen_univ (Set.subset_univ K)
  refine ⟨ψ, hψc, smulLeftCLM_quantizeTempered_of_eq_one hr.isUniform ψ.hasTemperateGrowth
    fun x ξ hx ↦ ?_⟩
  by_contra hψx
  exact hx (hKr x (fun hxK ↦ hψx (hψ.self_of_nhdsSet x hxK)) ξ)

end Cutoff

end Symbol

end TauCeti
