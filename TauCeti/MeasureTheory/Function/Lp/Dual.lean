/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform.Space
public import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.ClusterPt
import TauCeti.Analysis.Normed.Module.WeakDual.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

set_option doc.verso true

/-!
# Representation of continuous functionals on $`L^p`

For Hölder conjugate exponents and a normed space $`H`, the Bochner integral pairing
{name}`TauCeti.bochnerDualMap` sends $`g \in L^p(\mu; H^\star)`, where $`H^\star` is the
{name}`StrongDual` of $`H` over $`\Bbbk`, to the functional $`f \mapsto \int g(x)(f(x)) \, d\mu` on
$`L^q(\mu; H)`. The pairing is bilinear, with no complex conjugation. It is an isometry for finite
$`p` on an arbitrary measure space, and for all exponents on a σ-finite one. This file shows that it
is onto for $`q < \infty`, so that $`L^p(\mu; H^\star)` represents the continuous dual of
$`L^q(\mu; H)`.

For $`1 < p, q < \infty` this holds on an arbitrary measure space for a uniformly convex Banach
space $`H`, such as a Hilbert space ({forward}`MeasureTheory.Lp.strongDualEquiv`): surjectivity
follows from reflexivity of $`L^q(\mu; H)`, which is uniformly convex, since the range of the
pairing norms $`L^q(\mu; H)`.

At the endpoint $`q = 1`, for a Hilbert space $`H` and a finite measure, the density of
$`\varphi \in L^1(\mu; H)^\star` is found in $`L^2(\mu; H)`. As $`L^2(\mu; H)` maps continuously
into $`L^1(\mu; H)` ({name}`MeasureTheory.Lp.ofExponentLEL`), $`\varphi` restricts to a continuous
linear functional on $`L^2(\mu; H)`. The Riesz representation theorem writes it as
$`f \mapsto \int \langle u, f \rangle` for some $`u \in L^2(\mu; H)`. Testing against bounded
functions of finite-measure support bounds $`\|u\|_\infty` by $`\|\varphi\|`
({name}`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le`), and
density of simple functions in $`L^1(\mu; H)` gives $`\varphi(f) = \int \langle u, f \rangle` for
every $`f \in L^1(\mu; H)`. A σ-finite measure $`\mu` has a positive weight $`w` with
$`\int w \, d\mu < \infty` ({name}`MeasureTheory.exists_pos_lintegral_lt_of_sigmaFinite`), and
$`\nu = w \mu` is a finite measure with the same null sets as $`\mu`. Multiplication by $`w` maps
$`L^1(\nu; H)` linearly and isometrically onto $`L^1(\mu; H)`
({name}`MeasureTheory.withDensitySMulLIE`), so $`\varphi` pulls back to a functional on
$`L^1(\nu; H)`, whose density $`g \in L^\infty(\nu; H^\star) = L^\infty(\mu; H^\star)` represents
$`\varphi`: $`\varphi(w u) = \int g(u) \, d\nu = \int g(w u) \, d\mu`. Some hypothesis on $`\mu` is
needed: for the measure on a point that gives it infinite mass, $`L^1(\mu) = 0` while
$`L^\infty(\mu) = \Bbbk`. Hence, on a σ-finite measure space and for a Hilbert space $`H`, the
pairing is onto for all $`1 \le q < \infty` ({forward}`TauCeti.bochnerDualMap_surjective`).

The scalar case is $`H = \Bbbk`: a density $`G` with values in $`\Bbbk^\star` gives the scalar
density $`x \mapsto G(x)(1)`. So on a σ-finite measure space the integral pairing
{name}`MeasureTheory.Lp.toDual` identifies the continuous dual of $`L^q` with $`L^p` for
$`1 \le q < \infty`, including the endpoint $`L^1(\mu)^\star = L^\infty(\mu)`. This representation
passes distributional test-function bounds to actual $`L^p` weak derivatives.

For a Hilbert space $`H`, the covectors of $`H` are inner products by the Riesz representation, so
for $`1 < p, q < \infty` a continuous functional on $`L^q(\mu; H)` is
$`f \mapsto \int \langle g, f \rangle \, d\mu` for some $`g \in L^p(\mu; H)`
({forward}`MeasureTheory.Lp.exists_innerLpCLM_eq`). Similarly, for a complex inner product space
$`F`, a continuous real functional on $`L^q(\mu; F)` is
$`f \mapsto \int \operatorname{Re} \langle f, g \rangle \, d\mu` for some $`g \in L^p(\mu; F)`
({forward}`MeasureTheory.Lp.exists_memLp_forall_integral_re_inner_eq`).

For a real inner product space $`E` with a finite orthonormal basis $`b`, the dual of the product
$`(L^q)^\iota` is represented by $`L^p(\alpha; E)`: a functional $`\Lambda` is
$`g \mapsto \sum_i \int \langle H, b_i \rangle g_i` for a field $`H \in L^p` with
$`\|H\|_{L^p} \le |\iota| \, \|\Lambda\|`
({forward}`MeasureTheory.Lp.exists_memLp_forall_dual_pi_apply_eq`).

Combined with the Banach–Alaoglu theorem, the representation $`(L^q)^\star = L^p` gives weak-\*
limits of bounded families in $`L^p`, $`1 < p \le \infty`, along ultrafilters
({forward}`MeasureTheory.Lp.exists_tendsto_integral_mul_of_eventually_eLpNorm_le`). On a separable
measure space $`L^q` is separable, so the sequential Banach–Alaoglu theorem gives every bounded
sequence in $`L^p` a weak-\* convergent subsequence
({forward}`MeasureTheory.Lp.exists_strictMono_tendsto_integral_mul_of_eLpNorm_le`). This is how a
sequence of coefficients that is only bounded, such as the zero-order coefficients of a family of
elliptic operators, is made to converge. The same holds for fields with values in a separable
Hilbert space $`E`, such as first-order coefficients: the Bochner pairing represents
$`(L^q(\mu; E))^\star` by $`L^p(\mu; E^\star)`, and the Riesz representation of $`E^\star` turns the
limit density into a field $`H \in L^p(\mu; E)` with
$`\int \langle u(\varphi(n)), \Psi \rangle \to \int \langle H, \Psi \rangle`
({forward}`MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le`). Testing
against indicators of sets of finite measure shows that weak-\* limits keep almost everywhere bounds
({forward}`MeasureTheory.Lp.ae_le_of_tendsto_integral_mul`,
{forward}`MeasureTheory.Lp.ae_ge_of_tendsto_integral_mul`,
{forward}`MeasureTheory.Lp.ae_abs_le_of_tendsto_integral_mul`), and Hölder's inequality shows that a
bounded weak-\* convergent sequence paired with a strongly convergent one converges
({forward}`MeasureTheory.Lp.tendsto_integral_mul_of_tendsto_eLpNorm_sub`, and for fields with values
in an inner product space {forward}`MeasureTheory.Lp.tendsto_integral_inner_of_tendsto`).

## Main declarations

* {forward}`MeasureTheory.Lp.strongDualEquiv`: the isometric isomorphism
  $`L^p(\mu; H^\star) \simeq (L^q(\mu; H))^\star` for a uniformly convex Banach space $`H` and
  $`1 < q < \infty`.
* {forward}`TauCeti.bochnerDualMap_surjective`: for a Hilbert space $`H` on a σ-finite measure space
  and $`1 \le q < \infty`, every continuous linear functional on $`L^q(\mu; H)` is integration
  against some $`g \in L^p(\mu; H^\star)`.
* {forward}`MeasureTheory.Lp.toDual_surjective`: for $`1 \le q < \infty`, every continuous linear
  functional on $`L^q(\mu)` is integration against some $`g \in L^p(\mu)`.
* {forward}`MeasureTheory.Lp.dualEquiv`: the isometric isomorphism
  $`L^p(\mu) \simeq (L^q(\mu))^\star` for $`1 \le q < \infty`.
* {forward}`MeasureTheory.Lp.exists_innerLpCLM_eq`: the representation of functionals on
  $`L^q(\mu; H)`, for a Hilbert space $`H` and $`1 < q < \infty`, by the inner product pairing with
  $`L^p(\mu; H)`.
* {forward}`MeasureTheory.Lp.exists_memLp_forall_dual_pi_apply_eq`: the representation of
  functionals on $`(L^q)^\iota` by $`L^p(\alpha; E)`.
* {forward}`MeasureTheory.Lp.exists_memLp_forall_integral_re_inner_eq`: the representation of real
  functionals on $`L^q(\mu; F)`, for a complex inner product space $`F`, by $`L^p(\mu; F)`.
* {forward}`MeasureTheory.Lp.exists_tendsto_integral_mul_of_eventually_eLpNorm_le`: weak-\* limits
  of bounded families in $`L^p` along ultrafilters, for $`1 < p \le \infty`.
* {forward}`MeasureTheory.Lp.exists_strictMono_tendsto_integral_mul_of_eLpNorm_le`: weak-\*
  convergent subsequences of bounded sequences in $`L^p`, for $`1 < p \le \infty` on a separable
  measure space.
* {forward}`MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le`: the same for
  bounded sequences in $`L^p(\mu; E)`, for a separable Hilbert space $`E`.
* {forward}`MeasureTheory.Lp.tendsto_integral_mul_of_tendsto_eLpNorm_sub`:
  $`\int c(n) \, v(n) \to \int c_0 v_0` when $`c(n) \to c_0` weak-\* boundedly and $`v(n) \to v_0`
  in norm.
* {forward}`MeasureTheory.Lp.tendsto_integral_inner_of_tendsto`:
  $`\int \langle c(n), \Psi(n) \rangle \to \int \langle c_0, \Psi_0 \rangle` for fields with values
  in an inner product space.
* {forward}`MeasureTheory.Lp.tendsto_setIntegral_mul_of_tendsto_eLpNorm_sub`: the same over a set
  $`S` of finite measure, when $`v(n) \to v_0` in $`L^r` for some $`r` at least the conjugate
  exponent.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_, Theorem 4.14
  (the dual of $`L^1`), Corollary 3.30 (the sequential Banach–Alaoglu theorem) and Proposition 3.13
  (weak-\* against strong convergence).
* G. B. Folland, _Real Analysis_, second edition, Theorems 6.15 and 6.16.
* J. Diestel, J. J. Uhl, _Vector Measures_, Mathematical Surveys 15, AMS, 1977, Chapter IV, §1 (the
  dual of the Lebesgue–Bochner space $`L^q(\mu; X)` is $`L^p(\mu; X^\star)` when $`X^\star` has the
  Radon–Nikodým property, for instance when $`X` is reflexive).
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-! ### Functionals on $`L^q` with values in a uniformly convex space -/

section StrongDual

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
  [UniformConvexSpace H]

variable (𝕜 μ p q) in
/-- The integral pairing $`g \mapsto (f \mapsto \int g(x)(f(x)) \, d\mu)` as a linear isometry from
$`L^p(\mu; H^\star)` to the continuous dual of $`L^q(\mu; H)`, for $`p < \infty`. -/
private noncomputable def toStrongDual (hp : p ≠ ∞) :
    Lp (StrongDual 𝕜 H) p μ →ₗᵢ[𝕜] StrongDual 𝕜 (Lp H q μ) where
  toLinearMap := TauCeti.bochnerDualMap 𝕜 H μ q p
  norm_map' := TauCeti.norm_bochnerDualMap_of_ne_top hp

omit [CompleteSpace H] [UniformConvexSpace H] in
private theorem toStrongDual_apply (hp : p ≠ ∞) (g : Lp (StrongDual 𝕜 H) p μ) (f : Lp H q μ) :
    toStrongDual 𝕜 μ p q hp g f = TauCeti.bochnerDualMap 𝕜 H μ q p g f :=
  rfl

private theorem toStrongDual_surjective (hp : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) :
    Function.Surjective (toStrongDual 𝕜 μ p q hp (H := H)) := by
  -- `Lᵠ(μ; H)` is reflexive, since `H` is uniformly convex.
  refine LinearIsometry.surjective_of_surjective_inclusionInDoubleDual _
    (surjective_inclusionInDoubleDual (𝕜 := 𝕜) (μ := μ) hq hq_top)
    fun f hf ↦ norm_le_zero_iff.1 <|
      TauCeti.norm_le_of_dual_pairing_bound_of_ne_top (𝕜 := 𝕜) (q := p) hq_top f le_rfl
        fun g ↦ ?_
  rw [← toStrongDual_apply hp, hf g]
  simp

variable (𝕜 μ p q) in
/-- *Duality of Lebesgue–Bochner spaces with uniformly convex values.* On an arbitrary measure
space, for Hölder conjugate exponents $`1 < p, q < \infty` and a uniformly convex Banach space
{lean}`H`, such as a Hilbert space, the integral pairing
$`g \mapsto (f \mapsto \int g(x)(f(x)) \, d\mu)` identifies $`L^p(\mu; H^\star)`, $`H^\star` =
{lean}`StrongDual 𝕜 H`, linearly and isometrically with the continuous dual of $`L^q(\mu; H)`. -/
noncomputable def strongDualEquiv (hq : 1 < q) (hq_top : q ≠ ∞) :
    Lp (StrongDual 𝕜 H) p μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp H q μ) :=
  LinearIsometryEquiv.ofSurjective _
    (toStrongDual_surjective ((ENNReal.HolderConjugate.lt_top_iff_one_lt p q).2 hq).ne hq hq_top)

/-- Evaluation of the integral representation of functionals on $`L^q(\mu; H)`. -/
@[simp]
theorem strongDualEquiv_apply (hq : 1 < q) (hq_top : q ≠ ∞) (g : Lp (StrongDual 𝕜 H) p μ)
    (f : Lp H q μ) :
    strongDualEquiv 𝕜 μ p q hq hq_top g f = ∫ x, g x (f x) ∂μ := by
  rw [strongDualEquiv, LinearIsometryEquiv.coe_ofSurjective, toStrongDual_apply,
    TauCeti.bochnerDualMap_apply]

/-- The representing density of a functional on $`L^q(\mu; H)` integrates to its value on every
$`f \in L^q(\mu; H)`. -/
@[simp]
theorem integral_strongDualEquiv_symm_apply (hq : 1 < q) (hq_top : q ≠ ∞)
    (Λ : StrongDual 𝕜 (Lp H q μ)) (f : Lp H q μ) :
    ∫ x, (strongDualEquiv 𝕜 μ p q hq hq_top).symm Λ x (f x) ∂μ = Λ f := by
  rw [← strongDualEquiv_apply hq hq_top, LinearIsometryEquiv.apply_symm_apply]

end StrongDual

/-- *Real functionals on $`L^q` with values in a complex inner product space.* On an arbitrary
measure space, for Hölder conjugate exponents $`1 < p, q < \infty` and a complete complex inner
product space {lean}`F`, every continuous real-linear functional {lean}`Λ` on $`L^q(\mu; F)` is
$`f \mapsto \int \operatorname{Re} \langle f, g \rangle \, d\mu` for some $`g \in L^p(\mu; F)`. -/
theorem exists_memLp_forall_integral_re_inner_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (hq : 1 < q) (hq_top : q ≠ ∞)
    (Λ : StrongDual ℝ (Lp F q μ)) :
    ∃ g : α → F, MemLp g p μ ∧ ∀ f : Lp F q μ, ∫ x, (inner ℂ (f x) (g x)).re ∂μ = Λ f := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  -- `Λ` is integration against a field `η ∈ Lᵖ` of covectors, the fields `Re ⟪·, g⟫` by Riesz.
  set η := (strongDualEquiv ℝ μ p q hq hq_top).symm Λ
  refine ⟨fun x ↦ (InnerProductSpace.toDual ℝ F).symm (η x),
    (Lp.memLp η).of_le ((InnerProductSpace.toDual ℝ F).symm.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable η)) (ae_of_all _ fun x ↦ by simp), fun f ↦ ?_⟩
  rw [← integral_strongDualEquiv_symm_apply (p := p) hq hq_top Λ f]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← RCLike.re_to_complex, ← real_inner_eq_re_inner, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]

/-- *Duality of Lebesgue spaces with values in a Hilbert space.* For Hölder conjugate exponents
$`1 < p, q < \infty`, every continuous functional on $`L^q(\mu; H)` is
$`f \mapsto \int \langle g, f \rangle` for some $`g \in L^p(\mu; H)`. -/
theorem exists_innerLpCLM_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (hq : 1 < q) (hq_top : q ≠ ∞) (Λ : StrongDual 𝕜 (Lp H q μ)) :
    ∃ g : Lp H p μ, (Lp.memLp g).innerLpCLM 𝕜 = Λ := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  let w := (strongDualEquiv 𝕜 μ p q hq hq_top).symm Λ
  have hw : MemLp (fun x ↦ (InnerProductSpace.toDual 𝕜 H).symm (w x)) p μ :=
    (Lp.memLp w).of_le ((InnerProductSpace.toDual 𝕜 H).symm.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable w)) (ae_of_all _ fun x ↦ (LinearIsometryEquiv.norm_map _ _).le)
  refine ⟨hw.toLp _, ContinuousLinearMap.ext fun f ↦ ?_⟩
  rw [MemLp.innerLpCLM_apply, ← integral_strongDualEquiv_symm_apply (p := p) hq hq_top Λ f]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx, InnerProductSpace.toDual_symm_apply]

/-! ### The dual of $`L^1(\mu; H)` for a Hilbert space $`H` -/

section HilbertEndpoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For a finite measure {lean}`ν`, every continuous linear functional {lean}`φ` on $`L^1(\nu; H)`
is integration against an essentially bounded $`H^\star`-valued function: the pointwise dual of the
Riesz representative of {lean}`φ` restricted to $`L^2(\nu; H)`. -/
private theorem exists_bochnerDualMap_eq_of_isFiniteMeasure {ν : Measure α} [IsFiniteMeasure ν]
    (φ : StrongDual 𝕜 (Lp H 1 ν)) :
    ∃ g : Lp (StrongDual 𝕜 H) ∞ ν, TauCeti.bochnerDualMap 𝕜 H ν 1 ∞ g = φ := by
  -- The Riesz representative `u` of `φ` restricted to `L²(ν; H)` represents `φ` on `L²(ν; H)`.
  set ι : Lp H 2 ν →L[𝕜] Lp H 1 ν := Lp.ofExponentLEL 𝕜 H one_le_two
  set u : Lp H 2 ν := (InnerProductSpace.toDual 𝕜 (Lp H 2 ν)).symm (φ.comp ι)
  have hφ : ∀ (f : Lp H 1 ν) (f' : Lp H 2 ν), (f : α → H) =ᵐ[ν] f' →
      φ f = ∫ x, ⟪u x, f x⟫_𝕜 ∂ν := fun f f' hf => by
    have hfι : f = ι f' := Lp.ext (by simpa only [ι, Lp.coeFn_ofExponentLEL] using hf)
    calc φ f = ⟪u, f'⟫_𝕜 := by
          rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, hfι]
      _ = ∫ x, ⟪u x, f x⟫_𝕜 ∂ν := by
          rw [L2.inner_def]
          exact integral_congr_ae (hf.mono fun x hx => by simp only [hx])
  -- Testing against bounded functions of finite-measure support bounds `‖u‖_∞` by `‖φ‖`.
  have hbound : eLpNorm u ∞ ν ≤ ‖φ‖ₑ :=
    (Lp.aestronglyMeasurable u).eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := 𝕜) (q' := 1)
      fun g s hs hgs hg => by
        have hg₁ : MemLp g 1 ν := hg.mono_exponent_of_measure_support_ne_top hgs hs le_top
        have hg₂ : MemLp g 2 ν := hg.mono_exponent_of_measure_support_ne_top hgs hs le_top
        have hpair : ∫ x, ⟪u x, g x⟫_𝕜 ∂ν = φ (hg₁.toLp g) := by
          rw [hφ _ (hg₂.toLp g) (hg₁.coeFn_toLp.trans hg₂.coeFn_toLp.symm)]
          exact integral_congr_ae (hg₁.coeFn_toLp.mono fun x hx => by simp only [hx])
        rw [hpair, ← eNorm_toLp hg₁]
        exact φ.le_opENorm _
  have hu_top : MemLp u ∞ ν :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 (hbound.trans_lt eNorm_lt_top)
  set G : α → StrongDual 𝕜 H := fun x ↦ InnerProductSpace.toDual 𝕜 H (u x)
  have hG : MemLp G ∞ ν :=
    (InnerProductSpace.toDualMap 𝕜 H).toContinuousLinearMap.comp_memLp' hu_top
  refine ⟨hG.toLp G, ContinuousLinearMap.ext fun f => ?_⟩
  -- Both functionals are continuous, and they agree on indicator functions.
  induction f using Lp.induction ENNReal.one_ne_top with
  | indicatorConst c hs hμs =>
    rw [Lp.simpleFunc.coe_indicatorConst, TauCeti.bochnerDualMap_apply,
      hφ _ (indicatorConstLp 2 hs hμs.ne c)
        (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm)]
    exact integral_congr_ae (by filter_upwards [hG.coeFn_toLp] with x hx; simp [hx, G])
  | add _ _ _ hf hg => rw [map_add, map_add, hf, hg]
  | isClosed => exact isClosed_eq (ContinuousLinearMap.continuous _) φ.continuous

/-- *The dual of $`L^1(\mu; H)`.* On a σ-finite measure space, every continuous linear functional on
$`L^1(\mu; H)` is integration against an essentially bounded $`H^\star`-valued function. -/
private theorem exists_bochnerDualMap_eq [SigmaFinite μ] (φ : StrongDual 𝕜 (Lp H 1 μ)) :
    ∃ g : Lp (StrongDual 𝕜 H) ∞ μ, TauCeti.bochnerDualMap 𝕜 H μ 1 ∞ g = φ := by
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
  -- A positive weight `w` with finite integral makes `ν = w μ` a finite measure with the null sets
  -- of `μ`.
  obtain ⟨w, hw0, hwm, hwi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hw0' : ∀ᵐ x ∂μ, w x ≠ 0 := .of_forall fun x ↦ (hw0 x).ne'
  set ν := μ.withDensity fun x ↦ (w x : ℝ≥0∞)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (hwi.trans ENNReal.one_lt_top).ne
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous' hwm.coe_nnreal_ennreal.aemeasurable
    (hw0'.mono fun x hx ↦ ENNReal.coe_ne_zero.2 hx)
  -- Multiplication by `w` is a linear isometric equivalence `T` from `L¹(ν; H)` onto `L¹(μ; H)`,
  -- and the functional `φ ∘ T` on `L¹(ν; H)` has a density `g ∈ L^∞(ν; H⋆)`.
  set T : Lp H 1 ν ≃ₗᵢ[𝕜] Lp H 1 μ := withDensitySMulLIE 𝕜 hwm hw0'
  obtain ⟨g, hg⟩ := exists_bochnerDualMap_eq_of_isFiniteMeasure (φ.comp (T : Lp H 1 ν →L[𝕜] _))
  have hgμ : MemLp g ∞ μ := (Lp.memLp g).mono_ac_top hμν
  refine ⟨hgμ.toLp g, ContinuousLinearMap.ext fun f ↦ ?_⟩
  -- Write `f = T u`; then `φ f = ∫ g u dν = ∫ g (w u) dμ`.
  obtain ⟨u, rfl⟩ := T.surjective f
  calc TauCeti.bochnerDualMap 𝕜 H μ 1 ∞ (hgμ.toLp g) (T u)
      = ∫ x, (w x : ℝ) • g x (u x) ∂μ := by
        rw [TauCeti.bochnerDualMap_apply]
        refine integral_congr_ae ?_
        have hTu := coeFn_withDensitySMulLI hwm u
        rw [← coe_withDensitySMulLIE 𝕜 hwm hw0'] at hTu
        filter_upwards [hgμ.coeFn_toLp, hTu] with x h₁ h₂
        rw [h₁, h₂, NNReal.smul_def, map_real_smul (g x) (g x).continuous]
    _ = ∫ x, g x (u x) ∂ν := (integral_withDensity_eq_integral_smul hwm _).symm
    _ = TauCeti.bochnerDualMap 𝕜 H ν 1 ∞ g u := (TauCeti.bochnerDualMap_apply g u).symm
    _ = φ (T u) := by
        rw [hg, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv]

end HilbertEndpoint

end MeasureTheory.Lp

namespace TauCeti

open MeasureTheory

variable {α 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α} [SigmaFinite μ]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- *Duality of Lebesgue–Bochner spaces with values in a Hilbert space.* On a σ-finite measure
space, for Hölder conjugate exponents with $`1 \le q < \infty` and a Hilbert space {lean}`H`, every
continuous linear functional on $`L^q(\mu; H)` is $`f \mapsto \int g(x)(f(x)) \, d\mu` for some
$`g \in L^p(\mu; H^\star)`. For $`1 < q` this is {name}`MeasureTheory.Lp.strongDualEquiv`; the
endpoint $`q = 1` is the dual of $`L^1(\mu; H)`. -/
theorem bochnerDualMap_surjective (hq_top : q ≠ ∞) :
    Function.Surjective (bochnerDualMap 𝕜 H μ q p) := by
  rcases (Fact.out : 1 ≤ q).eq_or_lt with rfl | hq
  · obtain rfl : p = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one p 1).2 rfl
    exact Lp.exists_bochnerDualMap_eq
  · have := InnerProductSpace.uniformConvexSpace 𝕜 (F := H)
    intro φ
    refine ⟨(Lp.strongDualEquiv 𝕜 μ p q hq hq_top).symm φ, ContinuousLinearMap.ext fun f ↦ ?_⟩
    rw [bochnerDualMap_apply, Lp.integral_strongDualEquiv_symm_apply]

end TauCeti

/-! ### Scalar functionals on $`L^q` -/

namespace MeasureTheory.Lp

variable {α 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α} [SigmaFinite μ]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- *Riesz representation of $`(L^q)^\star`.* On a σ-finite measure space, every continuous scalar
functional on $`L^q` is integration against an $`L^p` function, for Hölder conjugate exponents with
$`1 \le q < \infty`. -/
theorem toDual_surjective (hq_top : q ≠ ∞) : Function.Surjective (toDual 𝕜 μ p q) := by
  -- This is the case `H = 𝕜`: a density `G` with values in `𝕜⋆` gives the scalar density
  -- `x ↦ G x 1`.
  intro φ
  obtain ⟨G, rfl⟩ := TauCeti.bochnerDualMap_surjective (H := 𝕜) (p := p) hq_top φ
  refine ⟨(ContinuousLinearMap.apply 𝕜 𝕜 (1 : 𝕜)).compLp G, ContinuousLinearMap.ext fun f ↦ ?_⟩
  rw [toDual_apply, TauCeti.bochnerDualMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.apply 𝕜 𝕜 (1 : 𝕜)).coeFn_compLp' G] with x hx
  -- A scalar functional is multiplication by its value at `1`.
  conv_rhs => rw [← (G x).toSpanSingleton_apply_map_one, ContinuousLinearMap.toSpanSingleton_apply]
  rw [hx, ContinuousLinearMap.apply_apply, smul_eq_mul, mul_comm]

variable (𝕜 μ p q) in
/-- The norm-preserving integral representation of the continuous dual of $`L^q` by $`L^p`, for
Hölder conjugate exponents with $`1 \le q < \infty`. -/
noncomputable def dualEquiv (hq_top : q ≠ ∞) : Lp 𝕜 p μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 q μ) :=
  LinearIsometryEquiv.ofSurjective (toDual 𝕜 μ p q) (toDual_surjective hq_top)

/-- The integral representation equivalence is the integral pairing {name}`MeasureTheory.Lp.toDual`.
-/
@[simp]
theorem coe_dualEquiv (hq_top : q ≠ ∞) : ⇑(dualEquiv 𝕜 μ p q hq_top) = toDual 𝕜 μ p q :=
  LinearIsometryEquiv.coe_ofSurjective _ _

/-- Evaluation of the integral representation equivalence. -/
theorem dualEquiv_apply (hq_top : q ≠ ∞) (g : Lp 𝕜 p μ) (f : Lp 𝕜 q μ) :
    dualEquiv 𝕜 μ p q hq_top g f = ∫ x, g x * f x ∂μ := by
  rw [coe_dualEquiv, toDual_apply]

/-- The representing density of a functional integrates to its value on every $`L^q` function. -/
@[simp]
theorem integral_dualEquiv_symm_mul (hq_top : q ≠ ∞) (Λ : StrongDual 𝕜 (Lp 𝕜 q μ))
    (f : Lp 𝕜 q μ) : ∫ x, (dualEquiv 𝕜 μ p q hq_top).symm Λ x * f x ∂μ = Λ f := by
  rw [← dualEquiv_apply hq_top, LinearIsometryEquiv.apply_symm_apply]

open NNReal in
/-- An $`L^p` function of $`L^p` norm at most {lean}`C` represents a functional of norm at most
{lean}`C`. -/
private theorem norm_dualEquiv_toLp_le (hq_top : q ≠ ∞) {u : α → ℝ} (hu : MemLp u p μ)
    {C : ℝ≥0} (huC : eLpNorm u p μ ≤ C) : ‖dualEquiv ℝ μ p q hq_top (hu.toLp u)‖ ≤ C := by
  rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by rwa [ENNReal.ofReal_coe_nnreal])

/-- The functional represented by an $`L^p` function {lean}`u` is integration against {lean}`u`. -/
private theorem dualEquiv_toLp_apply (hq_top : q ≠ ∞) {u : α → ℝ} (hu : MemLp u p μ)
    (ψ : Lp ℝ q μ) : dualEquiv ℝ μ p q hq_top (hu.toLp u) ψ = ∫ x, u x * ψ x ∂μ := by
  rw [dualEquiv_apply]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx => by simp only [hx])

open NNReal in
/-- The density of a functional of norm at most {lean}`C` has $`L^p` norm at most {lean}`C`. -/
private theorem eLpNorm_dualEquiv_symm_le (hq_top : q ≠ ∞) {Λ : StrongDual ℝ (Lp ℝ q μ)}
    {C : ℝ≥0} (hΛ : ‖Λ‖ ≤ C) : eLpNorm ((dualEquiv ℝ μ p q hq_top).symm Λ) p μ ≤ C := by
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by simpa using hΛ)

open Filter Topology NNReal in
/-- Bounded families in $`L^p`, $`1 < p \le \infty`, have weak-\* limits along ultrafilters: if
$`\|u(i)\|_p \le C` eventually along an ultrafilter {lean}`U`, there is $`H \in L^p` with
$`\|H\|_p \le C` and $`\int u(i) \psi \to \int H \psi` along {lean}`U` for every $`\psi` in the
conjugate space $`L^q`, $`q < \infty`. This is the Banach–Alaoglu theorem for
$`(L^q)^\star = L^p`. -/
theorem exists_tendsto_integral_mul_of_eventually_eLpNorm_le {ι : Type*} (hq_top : q ≠ ∞)
    (U : Ultrafilter ι) {u : ι → α → ℝ} (C : ℝ≥0)
    (hu : ∀ᶠ i in (U : Filter ι), eLpNorm (u i) p μ ≤ C) :
    ∃ H : Lp ℝ p μ, eLpNorm H p μ ≤ C ∧ ∀ ψ : Lp ℝ q μ,
      Tendsto (fun i => ∫ x, u i x * ψ x ∂μ) U (𝓝 (∫ x, H x * ψ x ∂μ)) := by
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  -- The functionals `ψ ↦ ∫ u i ψ` lie in the ball of radius `C` of `(Lᵠ)⋆`.
  let Λ : ι → StrongDual ℝ (Lp ℝ q μ) := fun i =>
    if hi : eLpNorm (u i) p μ ≤ C then
      dualEquiv ℝ μ p q hq_top
        (MemLp.toLp (u i) ((memLp_iff_eLpNorm_of_ne_zero hp0).2 (hi.trans_lt ENNReal.coe_lt_top)))
    else 0
  have hΛnorm (i : ι) : ‖Λ i‖ ≤ C := by
    by_cases hi : eLpNorm (u i) p μ ≤ C
    · simp only [Λ, hi, ↓reduceDIte]
      exact norm_dualEquiv_toLp_le hq_top _ hi
    · simp [Λ, hi]
  have hΛ : ∀ᶠ i in (U : Filter ι), ∀ ψ : Lp ℝ q μ, Λ i ψ = ∫ x, u i x * ψ x ∂μ := by
    filter_upwards [hu] with i hi ψ
    simp only [Λ, hi, ↓reduceDIte]
    exact dualEquiv_toLp_apply hq_top _ ψ
  -- A weak-* limit, by Banach–Alaoglu, is integration against some `H ∈ Lᵖ`.
  obtain ⟨Λ₀, hΛ₀, hUΛ₀⟩ := U.exists_tendsto_toWeakDual Λ (Eventually.of_forall hΛnorm)
  refine ⟨(dualEquiv ℝ μ p q hq_top).symm Λ₀, eLpNorm_dualEquiv_symm_le hq_top hΛ₀, fun ψ => ?_⟩
  rw [integral_dualEquiv_symm_mul hq_top]
  exact (((WeakDual.continuous_eval continuous_id ψ).tendsto _).comp hUΛ₀).congr'
    (hΛ.mono fun i hi => hi ψ)

omit [SigmaFinite μ] in
open NNReal in
/-- A field {lean}`u` with $`\|u\|_{L^p(\mu; E)} \le C` defines the functional
$`\Psi \mapsto \int \langle u, \Psi \rangle` on $`L^q(\mu; E)`, of norm at most {lean}`C`. -/
private theorem exists_norm_le_forall_apply_eq_integral_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : α → E} {C : ℝ≥0} (hu : eLpNorm u p μ ≤ C) :
    ∃ Λ : StrongDual ℝ (Lp E q μ), ‖Λ‖ ≤ C ∧ ∀ Ψ : Lp E q μ, Λ Ψ = ∫ x, ⟪u x, Ψ x⟫_ℝ ∂μ := by
  have hu' : MemLp u p μ := (memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero p q)).2
    (hu.trans_lt ENNReal.coe_lt_top)
  refine ⟨TauCeti.bochnerDualMap ℝ E μ q p ((innerSL ℝ (E := E)).compLp (hu'.toLp u)), ?_,
    fun Ψ => ?_⟩
  · refine (TauCeti.norm_bochnerDualMap_apply_le _).trans <|
      ((innerSL ℝ (E := E)).norm_compLp_le _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ)).trans ?_
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by rwa [ENNReal.ofReal_coe_nnreal])
  · rw [TauCeti.bochnerDualMap_apply_of_ae_eq (p := q) (q := p) (g' := fun x => innerSL ℝ (u x))
      (((innerSL ℝ (E := E)).coeFn_compLp' _).trans (hu'.coeFn_toLp.mono fun x hx => by
        simp only [hx])) (ae_of_all _ fun _ => rfl)]
    simp only [innerSL_apply_apply]

open Filter Topology NNReal in
/-- *Sequential Banach–Alaoglu theorem in $`L^p(\mu; E)`.* Let {lean}`E` be a separable real Hilbert
space and {lean}`μ` a separable σ-finite measure. Every sequence bounded by {lean}`C` in
$`L^p(\mu; E)`, $`1 < p \le \infty`, has a weak-\* convergent subsequence: there are
$`H \in L^p(\mu; E)` with $`\|H\|_p \le C` and a strictly increasing $`\varphi` such that
$`\int \langle u(\varphi(n)), \Psi \rangle \to \int \langle H, \Psi \rangle` for every $`\Psi` in
the conjugate space $`L^q(\mu; E)`, $`q < \infty`. The scalar case is
{forward}`MeasureTheory.Lp.exists_strictMono_tendsto_integral_mul_of_eLpNorm_le`. -/
theorem exists_strictMono_tendsto_integral_inner_of_eLpNorm_le [IsSeparable μ] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (hq_top : q ≠ ∞) {u : ℕ → α → E} (C : ℝ≥0)
    (hu : ∀ n, eLpNorm (u n) p μ ≤ C) :
    ∃ H : α → E, MemLp H p μ ∧ eLpNorm H p μ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ Ψ : Lp E q μ, Tendsto (fun n => ∫ x, ⟪u (φ n) x, Ψ x⟫_ℝ ∂μ) atTop
        (𝓝 (∫ x, ⟪H x, Ψ x⟫_ℝ ∂μ)) := by
  have : Fact (q ≠ ∞) := ⟨hq_top⟩
  -- `u n` is the functional `Ψ ↦ ∫ ⟪u n, Ψ⟫` on `Lᵠ(μ; E)`, of norm at most `C`.
  choose Λ hΛnorm hΛ using fun n => exists_norm_le_forall_apply_eq_integral_inner (q := q) (hu n)
  -- Since `Lᵠ(μ; E)` is separable, a subsequence converges weak-*. Its limit is integration
  -- against some `G ∈ Lᵖ(μ; E⋆)`, and `G` is the inner product with a field `H ∈ Lᵖ(μ; E)`.
  obtain ⟨φ, hφ, W, hW, hlim⟩ := TauCeti.exists_strictMono_tendsto_apply_of_isSeparable hΛnorm
    (TopologicalSpace.isSeparable_univ_iff.2 inferInstance)
  obtain ⟨G, rfl⟩ := TauCeti.bochnerDualMap_surjective (𝕜 := ℝ) (H := E) (p := p) hq_top W
  let H : α → E := fun x => (InnerProductSpace.toDual ℝ E).symm (G x)
  have hHm : AEStronglyMeasurable H μ :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable G)
  have hHG : eLpNorm H p μ = eLpNorm G p μ :=
    eLpNorm_congr_norm_ae hHm (Lp.aestronglyMeasurable G) (ae_of_all _ fun x =>
      (InnerProductSpace.toDual ℝ E).symm.norm_map (G x))
  have hGC : eLpNorm G p μ ≤ C := by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by rwa [TauCeti.norm_bochnerDualMap] at hW)
  refine ⟨H, (memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero p q)).2
    (by rw [hHG]; exact hGC.trans_lt ENNReal.coe_lt_top), hHG ▸ hGC, φ, hφ, fun Ψ => ?_⟩
  have hW : TauCeti.bochnerDualMap ℝ E μ q p G Ψ = ∫ x, ⟪H x, Ψ x⟫_ℝ ∂μ := by
    rw [TauCeti.bochnerDualMap_apply]
    exact integral_congr_ae (ae_of_all _ fun x => (InnerProductSpace.toDual_symm_apply).symm)
  simpa only [hΛ, hW] using
    hlim Ψ (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_univ Ψ)))

open Filter Topology NNReal in
/-- *Sequential Banach–Alaoglu theorem in $`L^p`.* On a separable σ-finite measure space, every
sequence bounded by {lean}`C` in $`L^p`, $`1 < p \le \infty`, has a weak-\* convergent subsequence:
there are $`H \in L^p` with $`\|H\|_p \le C` and a strictly increasing $`\varphi` such that
$`\int u(\varphi(n)) \psi \to \int H \psi` for every $`\psi` in the conjugate space $`L^q`,
$`q < \infty`. This is the sequential Banach–Alaoglu theorem for $`(L^q)^\star = L^p`, which applies
because $`L^q` is separable. -/
theorem exists_strictMono_tendsto_integral_mul_of_eLpNorm_le [IsSeparable μ] (hq_top : q ≠ ∞)
    {u : ℕ → α → ℝ} (C : ℝ≥0) (hu : ∀ n, eLpNorm (u n) p μ ≤ C) :
    ∃ H : Lp ℝ p μ, eLpNorm H p μ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ : Lp ℝ q μ,
      Tendsto (fun n => ∫ x, u (φ n) x * ψ x ∂μ) atTop (𝓝 (∫ x, H x * ψ x ∂μ)) := by
  -- This is the case `E = ℝ` of the theorem for Hilbert space valued fields.
  obtain ⟨H, hH, hHC, φ, hφ, hlim⟩ :=
    exists_strictMono_tendsto_integral_inner_of_eLpNorm_le (E := ℝ) hq_top C hu
  refine ⟨hH.toLp H, by rwa [eLpNorm_congr_ae hH.coeFn_toLp], φ, hφ, fun ψ => ?_⟩
  have e : ∫ x, hH.toLp H x * ψ x ∂μ = ∫ x, ⟪H x, ψ x⟫_ℝ ∂μ :=
    integral_congr_ae (hH.coeFn_toLp.mono fun x hx => by simp [hx, mul_comm])
  simpa only [e, RCLike.inner_apply', conj_trivial] using hlim ψ

omit [Fact (1 ≤ q)] [p.HolderConjugate q] in
open Filter in
/-- *Weak-\* limits keep upper bounds.* On a σ-finite measure space, if $`u(n) \le b` almost
everywhere for every $`n` and $`\int u(n) \psi \to \int H \psi` for every $`\psi \in L^q`, then
$`H \le b` almost everywhere. -/
theorem ae_le_of_tendsto_integral_mul {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → α → ℝ}
    (hu : ∀ n, MemLp (u n) p μ) {H : α → ℝ} (hH : MemLp H p μ)
    (hlim : ∀ ψ : Lp ℝ q μ, Tendsto (fun n => ∫ x, u n x * ψ x ∂μ) l
      (nhds (∫ x, H x * ψ x ∂μ)))
    {b : ℝ} (hb : ∀ n, ∀ᵐ x ∂μ, u n x ≤ b) : ∀ᵐ x ∂μ, H x ≤ b := by
  have hint {f : α → ℝ} (hf : MemLp f p μ) {s : Set α} (hμs : μ s < ∞) : IntegrableOn f s μ :=
    have : Fact (μ s < ∞) := ⟨hμs⟩
    (hf.restrict s).integrable Fact.out
  -- Test against the indicator of a set `s` of finite measure.
  have hset {f : α → ℝ} {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞) :
      ∫ x, f x * indicatorConstLp q hs hμs.ne (1 : ℝ) x ∂μ = ∫ x in s, f x ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae ((indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hμs.ne)
      (c := (1 : ℝ))).mono fun x hx => ?_)
    simp only [hx]
    by_cases hxs : x ∈ s <;> simp [hxs]
  have hle : ∀ s, MeasurableSet s → μ s < ∞ → ∫ x in s, H x ∂μ ≤ μ.real s * b := by
    intro s hs hμs
    refine le_of_tendsto' (by simpa only [hset hs hμs] using hlim (indicatorConstLp q hs hμs.ne 1))
      fun n => ?_
    calc ∫ x in s, u n x ∂μ ≤ ∫ _ in s, b ∂μ :=
          integral_mono_ae (hint (hu n) hμs) (integrableOn_const hμs.ne)
            (ae_restrict_of_ae (hb n))
      _ = μ.real s * b := by rw [setIntegral_const, smul_eq_mul]
  -- The function `b - H` has nonnegative integral over every set of finite measure.
  have hnonneg := ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite (μ := μ)
    (f := fun x => b - H x) (fun s _ hμs => (integrableOn_const hμs.ne).sub (hint hH hμs))
    fun s hs hμs => by
      rw [integral_sub (integrableOn_const hμs.ne) (hint hH hμs), setIntegral_const, smul_eq_mul,
        sub_nonneg]
      exact hle s hs hμs
  filter_upwards [hnonneg] with x hx
  simpa using hx

omit [Fact (1 ≤ q)] [p.HolderConjugate q] in
open Filter in
/-- *Weak-\* limits keep lower bounds.* On a σ-finite measure space, if $`a \le u(n)` almost
everywhere for every $`n` and $`\int u(n) \psi \to \int H \psi` for every $`\psi \in L^q`, then
$`a \le H` almost everywhere. -/
theorem ae_ge_of_tendsto_integral_mul {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → α → ℝ}
    (hu : ∀ n, MemLp (u n) p μ) {H : α → ℝ} (hH : MemLp H p μ)
    (hlim : ∀ ψ : Lp ℝ q μ, Tendsto (fun n => ∫ x, u n x * ψ x ∂μ) l
      (nhds (∫ x, H x * ψ x ∂μ)))
    {a : ℝ} (ha : ∀ n, ∀ᵐ x ∂μ, a ≤ u n x) : ∀ᵐ x ∂μ, a ≤ H x := by
  -- Apply the upper bound to `-u n`, which converges to `-H`.
  have := ae_le_of_tendsto_integral_mul (fun n => (hu n).neg) hH.neg
    (fun ψ => by simpa only [Pi.neg_apply, neg_mul, integral_neg] using (hlim ψ).neg)
    (b := -a) fun n => (ha n).mono fun x hx => neg_le_neg hx
  filter_upwards [this] with x hx
  simpa using hx

omit [SigmaFinite μ] in
open Filter NNReal in
/-- *Weak-\* convergence against strong convergence, for vector fields.* Let {lean}`E` be a real
inner product space. If $`\|c(n)\|_p \le C`,
$`\int \langle c(n), \Psi \rangle \to \int \langle c_0, \Psi \rangle` for every
$`\Psi \in L^q(\mu; E)`, and $`\Psi(n) \to \Psi_0` in $`L^q(\mu; E)`, then
$`\int \langle c(n), \Psi(n) \rangle \to \int \langle c_0, \Psi_0 \rangle`. -/
theorem tendsto_integral_inner_of_tendsto {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l : Filter ι} {c : ι → α → E} {C : ℝ≥0}
    (hc : ∀ n, eLpNorm (c n) p μ ≤ C) {c₀ : α → E}
    (hlim : ∀ Ψ : Lp E q μ, Tendsto (fun n => ∫ x, ⟪c n x, Ψ x⟫_ℝ ∂μ) l
      (nhds (∫ x, ⟪c₀ x, Ψ x⟫_ℝ ∂μ)))
    {Ψ : ι → Lp E q μ} {Ψ₀ : Lp E q μ} (hΨ : Tendsto Ψ l (nhds Ψ₀)) :
    Tendsto (fun n => ∫ x, ⟪c n x, Ψ n x⟫_ℝ ∂μ) l (nhds (∫ x, ⟪c₀ x, Ψ₀ x⟫_ℝ ∂μ)) := by
  -- The functionals `Λ n = ∫ ⟪c n, ·⟫` have norm at most `C`, so
  -- `|Λ n (Ψ n) - Λ n Ψ₀| ≤ C ‖Ψ n - Ψ₀‖ → 0`.
  choose Λ hΛnorm hΛ using fun n => exists_norm_le_forall_apply_eq_integral_inner (q := q) (hc n)
  have hC : Tendsto (fun n => (C : ℝ) * ‖Ψ n - Ψ₀‖) l (nhds 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hΨ).const_mul (C : ℝ)
  have hzero : Tendsto (fun n => Λ n (Ψ n) - Λ n Ψ₀) l (nhds 0) := by
    refine squeeze_zero_norm (fun n => ?_) hC
    rw [← map_sub]
    exact ((Λ n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hΛnorm n) (norm_nonneg _))
  simpa only [hΛ, sub_add_cancel, zero_add] using hzero.add (hlim Ψ₀)

omit [SigmaFinite μ] [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
open Filter NNReal in
/-- *Weak-\* convergence against strong convergence.* If $`\|c(n)\|_p \le C`,
$`\int c(n) \psi \to \int c_0 \psi` for every $`\psi \in L^q`, and $`v(n) \to v_0` in $`L^q`, then
$`\int c(n) \, v(n) \to \int c_0 v_0`. -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm_sub {ι : Type*} {l : Filter ι} {c : ι → α → ℝ}
    {C : ℝ≥0} (hc : ∀ n, eLpNorm (c n) p μ ≤ C) {c₀ : α → ℝ}
    (hlim : ∀ ψ : Lp ℝ q μ, Tendsto (fun n => ∫ x, c n x * ψ x ∂μ) l
      (nhds (∫ x, c₀ x * ψ x ∂μ)))
    {v : ι → α → ℝ} (hv : ∀ n, MemLp (v n) q μ) {v₀ : α → ℝ} (hv₀ : MemLp v₀ q μ)
    (hvlim : Tendsto (fun n => eLpNorm (v n - v₀) q μ) l (nhds 0)) :
    Tendsto (fun n => ∫ x, c n x * v n x ∂μ) l (nhds (∫ x, c₀ x * v₀ x ∂μ)) := by
  -- This is the case `E = ℝ` of the theorem for vector fields, applied to `v n → v₀` in `Lᵠ`.
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hcongr {f : α → ℝ} {w : α → ℝ} (hw : MemLp w q μ) :
      ∫ x, ⟪f x, hw.toLp w x⟫_ℝ ∂μ = ∫ x, f x * w x ∂μ :=
    integral_congr_ae (hw.coeFn_toLp.mono fun x hx => by simp [hx, mul_comm])
  have hinner (f : α → ℝ) (ψ : Lp ℝ q μ) : ∫ x, ⟪f x, ψ x⟫_ℝ ∂μ = ∫ x, f x * ψ x ∂μ := by
    simp only [RCLike.inner_apply', conj_trivial]
  simpa only [hcongr] using tendsto_integral_inner_of_tendsto (E := ℝ) hc
    (fun ψ => by simpa only [hinner] using hlim ψ)
    ((tendsto_Lp_iff_tendsto_eLpNorm'' v hv v₀ hv₀).2 hvlim)

omit [SigmaFinite μ] [Fact (1 ≤ p)] in
open Filter NNReal in
/-- *Weak-\* convergence against strong convergence, on a set of finite measure.* If
$`\|c(n)\|_p \le C`, $`\int c(n) \psi \to \int c_0 \psi` for every $`\psi \in L^q`, and
$`v(n) \to v_0` in $`L^r` for some {lean}`r ≥ q`, then $`\int_S c(n) \, v(n) \to \int_S c_0 v_0` for
every measurable set {lean}`S` of finite measure. -/
theorem tendsto_setIntegral_mul_of_tendsto_eLpNorm_sub {ι : Type*} {l : Filter ι}
    {c : ι → α → ℝ} {C : ℝ≥0} (hc : ∀ n, eLpNorm (c n) p μ ≤ C) {c₀ : α → ℝ}
    (hlim : ∀ ψ : Lp ℝ q μ, Tendsto (fun n => ∫ x, c n x * ψ x ∂μ) l
      (nhds (∫ x, c₀ x * ψ x ∂μ)))
    {r : ℝ≥0∞} (hqr : q ≤ r) {v : ι → α → ℝ} (hv : ∀ n, MemLp (v n) r μ) {v₀ : α → ℝ}
    (hv₀ : MemLp v₀ r μ) (hvlim : Tendsto (fun n => eLpNorm (v n - v₀) r μ) l (nhds 0))
    {S : Set α} (hS : MeasurableSet S) (hμS : μ S ≠ ∞) :
    Tendsto (fun n => ∫ x in S, c n x * v n x ∂μ) l (nhds (∫ x in S, c₀ x * v₀ x ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hμS
  -- On `S`, which has finite measure, convergence in `Lʳ` gives convergence in `Lᵠ`.
  have hind {w : α → ℝ} (hw : MemLp w r μ) : MemLp (S.indicator w) q μ :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 ((hw.restrict S).mono_exponent hqr)
  have hexp : 0 ≤ 1 / q.toReal - 1 / r.toReal := by
    rcases eq_or_ne r ∞ with rfl | hr
    · simp
    have hq : 0 < q.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' (ne_top_of_le_ne_top hr hqr)
    exact sub_nonneg.2 (one_div_le_one_div_of_le hq (ENNReal.toReal_mono hr hqr))
  have hK := ENNReal.Tendsto.mul_const hvlim (Or.inr (ENNReal.rpow_ne_top_of_nonneg hexp hμS))
  rw [zero_mul] at hK
  have hlimS := tendsto_integral_mul_of_tendsto_eLpNorm_sub hc hlim (fun n => hind (hv n))
    (hind hv₀) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK (fun _ => bot_le)
      fun n => ?_)
  · -- Multiplying by the indicator of `S` restricts the integral to `S`.
    have hset (d w : α → ℝ) : ∫ x, d x * S.indicator w x ∂μ = ∫ x in S, d x * w x ∂μ := by
      simp_rw [← Set.indicator_mul_right]
      exact integral_indicator hS
    simpa only [hset] using hlimS
  · rw [← Set.indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
    calc eLpNorm (v n - v₀) q (μ.restrict S)
        ≤ eLpNorm (v n - v₀) r (μ.restrict S) *
            μ.restrict S Set.univ ^ (1 / q.toReal - 1 / r.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqr
            ((hv n).sub hv₀).aestronglyMeasurable.restrict
      _ ≤ eLpNorm (v n - v₀) r μ * μ S ^ (1 / q.toReal - 1 / r.toReal) := by
          rw [Measure.restrict_apply_univ]
          gcongr
          exact Measure.restrict_le_self

omit [Fact (1 ≤ q)] [p.HolderConjugate q] in
open Filter in
/-- *Weak-\* limits keep bounds on the absolute value.* On a σ-finite measure space, if
$`|u(n)| \le \kappa` almost everywhere for every $`n` and $`\int u(n) \psi \to \int H \psi` for
every $`\psi \in L^q`, then $`|H| \le \kappa` almost everywhere. -/
theorem ae_abs_le_of_tendsto_integral_mul {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → α → ℝ}
    (hu : ∀ n, MemLp (u n) p μ) {H : α → ℝ} (hH : MemLp H p μ)
    (hlim : ∀ ψ : Lp ℝ q μ, Tendsto (fun n => ∫ x, u n x * ψ x ∂μ) l
      (nhds (∫ x, H x * ψ x ∂μ)))
    {κ : ℝ} (hκ : ∀ n, ∀ᵐ x ∂μ, |u n x| ≤ κ) : ∀ᵐ x ∂μ, |H x| ≤ κ := by
  filter_upwards [ae_le_of_tendsto_integral_mul hu hH hlim fun n => (hκ n).mono fun _ hx =>
      le_of_abs_le hx,
    ae_ge_of_tendsto_integral_mul hu hH hlim fun n => (hκ n).mono fun _ hx =>
      neg_le_of_abs_le hx] with x h₁ h₂
  exact abs_le.2 ⟨h₂, h₁⟩

/-- *Representation of functionals on $`(L^q)^\iota`.* Let {lean}`b` be a finite orthonormal basis
of a real inner product space {lean}`E`. A continuous functional {lean}`Λ` on $`(L^q)^\iota` is
$`g \mapsto \sum_i \int \langle H, b_i \rangle g_i` for a field $`H \in L^p(\alpha; E)` with
$`\|H\|_{L^p} \le |\iota| \|\Lambda\|`. -/
theorem exists_memLp_forall_dual_pi_apply_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hq_top : q ≠ ∞) (b : OrthonormalBasis ι ℝ E)
    (Λ : StrongDual ℝ (ι → Lp ℝ q μ)) :
    ∃ H : α → E, MemLp H p μ ∧ eLpNorm H p μ ≤ Fintype.card ι * ENNReal.ofReal ‖Λ‖ ∧
      ∀ g, Λ g = ∑ i, ∫ x, ⟪H x, b i⟫_ℝ * g i x ∂μ := by
  classical
  let Λc : ι → StrongDual ℝ (Lp ℝ q μ) := fun i =>
    Λ.comp (ContinuousLinearMap.single ℝ (fun _ : ι => Lp ℝ q μ) i)
  let Hc : ι → Lp ℝ p μ := fun i => (dualEquiv ℝ μ p q hq_top).symm (Λc i)
  have hHc (i : ι) : ‖Hc i‖ ≤ ‖Λ‖ := by
    simp only [Hc, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
    calc ‖Λc i g‖ ≤ ‖Λ‖ * ‖Pi.single (M := fun _ : ι => Lp ℝ q μ) i g‖ := Λ.le_opNorm _
      _ = ‖Λ‖ * ‖g‖ := by rw [Pi.norm_single]
  have hHi (i : ι) : MemLp (fun x => (Hc i : α → ℝ) x • b i) p μ :=
    (Lp.memLp (Hc i)).smul (memLp_top_const (b i))
  have hsum : (fun x => ∑ i, (Hc i : α → ℝ) x • b i) = ∑ i, fun x => (Hc i : α → ℝ) x • b i :=
    (Finset.sum_fn _ _).symm
  have hinner (x : α) (i : ι) : ⟪∑ j, (Hc j : α → ℝ) x • b j, b i⟫_ℝ = Hc i x := by
    simp [sum_inner, real_inner_smul_left, b.inner_eq_ite]
  refine ⟨fun x => ∑ i, (Hc i : α → ℝ) x • b i, ?_, ?_, fun g => ?_⟩
  · rw [hsum]
    exact memLp_finsetSum' Finset.univ fun i _ => hHi i
  · calc eLpNorm (fun x => ∑ i, (Hc i : α → ℝ) x • b i) p μ
        ≤ ∑ i, eLpNorm (fun x => (Hc i : α → ℝ) x • b i) p μ := by
          rw [hsum]
          exact eLpNorm_sum_le Fact.out
      _ ≤ ∑ _i : ι, ENNReal.ofReal ‖Λ‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [eLpNorm_congr_norm_ae (hHi i).aestronglyMeasurable (Lp.aestronglyMeasurable (Hc i))
            (ae_of_all _ fun x => by rw [norm_smul, b.orthonormal.1 i, mul_one]), ← Lp.eNorm_def,
            ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hHc i)
      _ = Fintype.card ι * ENNReal.ofReal ‖Λ‖ := by simp
  · conv_lhs => rw [← Finset.univ_sum_single g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hinner]
    exact (integral_dualEquiv_symm_mul (p := p) hq_top (Λc i) (g i)).symm

end MeasureTheory.Lp
