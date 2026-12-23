/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.BundleTest
import TauCeti.Analysis.Pseudodifferential.Manifold.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Transposes of classical pseudodifferential operators on a manifold

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`\mu` a measure on $`M` with a smooth
positive density ({name}`TauCeti.HasSmoothPositiveDensity`). An operator $`Q` on the complex-valued
smooth functions on $`M` is a *transpose* of $`P` for $`\mu` when

$`\int P(u)\, v \, d\mu = \int u \, Q(v) \, d\mu`

for all compactly supported smooth $`u` and $`v`. This is the bilinear counterpart of the formal
adjoint ({module}`TauCeti.Analysis.Pseudodifferential.Manifold.Adjoint`), and it is the operator
through which $`P` acts on distributions:
$`\langle P(T), \varphi \rangle = \langle T, {}^{t}P(\varphi) \rangle`.

The two notions differ by complex conjugation: $`Q` is a transpose of $`P` exactly when its
conjugate $`Q^{c} : v \mapsto \operatorname{conj}(Q(\operatorname{conj}(v)))`
({name}`ContMDiffMap.intrinsicConj`) is a formal adjoint of $`P`
({forward}`TauCeti.forall_integral_mul_eq_iff_forall_integral_inner_eq`). Conjugation preserves the
class of classical pseudodifferential operators of order $`m` and sends the principal symbol
$`\sigma_m(P)(x, \xi)` to $`\operatorname{conj} \sigma_m(P)(x, -\xi)`
({name}`TauCeti.classicalPrincipalSymbol_intrinsicConj`). This conjugation of the value cancels the
one in the principal symbol $`\operatorname{conj} \sigma_m(P)(x, \xi)` of the formal adjoint,
leaving only the sign change of the frequency, and the results on formal adjoints transfer:

* a properly supported transpose $`Q` of a classical pseudodifferential operator $`P` of order $`m`
  is a classical pseudodifferential operator of order $`m`
  ({forward}`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_integral_mul_eq`), with
  principal symbol

  $`\sigma_m(Q)(x, \xi) = \sigma_m(P)(x, -\xi)`

  ({forward}`TauCeti.classicalPrincipalSymbol_eq_neg_of_forall_integral_mul_eq`), so $`Q` is
  elliptic exactly where $`P` is;
* on a σ-compact manifold of positive dimension, with $`\mu` finite on compact sets, every classical
  pseudodifferential operator has such a transpose
  ({forward (full := TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_mul_eq)}`exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_mul_eq`,
  in the namespace TauCeti);
* on a compact manifold, with $`\mu` finite, the transpose satisfies the identity for all smooth
  $`u` and $`v`
  ({forward}`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq`) and is
  unique ({forward}`TauCeti.eq_of_forall_integral_mul_eq_of_forall_integral_mul_eq`).

For example, on the circle with $`\mu = dx` the transpose of $`\partial_x` is $`-\partial_x`, and
indeed the principal symbol $`i \xi` of $`\partial_x` becomes $`i (-\xi) = -i \xi`. Unlike the
formal adjoint, which conjugates the principal symbol, the transpose of multiplication by $`i` is
multiplication by $`i`.

*Pseudodifferential operators on distributions.* On a compact manifold, a classical
pseudodifferential operator $`Q` acts on the continuous linear functionals on test functions by
$`T \mapsto T \circ Q` ({name}`TauCeti.BundleTest.pseudodifferentialDualCLM`). Taking for $`Q` the
transpose of $`P` gives an extension of $`P` itself: if $`T` is integration against a smooth
function $`f`, $`T(\varphi) = \int f \varphi \, d\mu`, then $`T \circ Q` is integration against
$`P(f)` ({forward}`TauCeti.BundleTest.pseudodifferentialDualCLM_apply_eq_integral_mul`). Since the
transpose of a classical pseudodifferential operator of order $`m` on a compact manifold of positive
dimension is again one
({forward}`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq`), every
such operator extends in this way from smooth functions, read as distributions through $`\mu`, to
all continuous linear functionals on test functions.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 (transposes of pseudodifferential operators and their action on distributions).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §§1 and 8.
-/

public section

noncomputable section

open Filter Set MeasureTheory ComplexConjugate
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [MeasurableSpace M] {μ : Measure M} {m : ℝ}
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-! ### Transposes and formal adjoints -/

/-- *Transposes are conjugated formal adjoints.* {lean}`Q` is a transpose of {lean}`P` for
{lean}`μ`, $`\int P(u)\, v \, d\mu = \int u \, Q(v) \, d\mu` for compactly supported smooth $`u` and
$`v`, if and only if its conjugate
$`Q^{c} : v \mapsto \operatorname{conj}(Q(\operatorname{conj}(v)))` is a formal adjoint of
{lean}`P`, $`\int \langle P(u), v \rangle \, d\mu = \int \langle u, Q^{c}(v) \rangle \, d\mu` for
compactly supported smooth $`u` and $`v`. -/
theorem forall_integral_mul_eq_iff_forall_integral_inner_eq :
    (∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
        HasCompactSupport v → ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ) ↔
      ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
        HasCompactSupport v → ∫ x, inner ℂ (P u x) (v x) ∂μ =
          ∫ x, inner ℂ (u x) (ContMDiffMap.intrinsicConj Q v x) ∂μ := by
  have hconj {v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hv : HasCompactSupport v) :
      HasCompactSupport (ContMDiffMap.conj v) := by
    rwa [HasCompactSupport, ContMDiffMap.tsupport_conj]
  -- Both inner products are conjugates of bilinear pairings with `conj v`.
  have hinner (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ∫ x, inner ℂ (f x) (g x) ∂μ = conj (∫ x, f x * ContMDiffMap.conj g x ∂μ) := by
    rw [← integral_conj]
    simp [ContMDiffMap.conj_apply, mul_comm]
  have key (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (ContMDiffMap.intrinsicConj Q v x) ∂μ ↔
        ∫ x, P u x * ContMDiffMap.conj v x ∂μ = ∫ x, u x * Q (ContMDiffMap.conj v) x ∂μ := by
    rw [hinner, hinner,
      ContMDiffMap.intrinsicConj_apply, ContMDiffMap.conj_conj, (starRingEnd ℂ).injective.eq_iff]
  refine ⟨fun h u v hu hv ↦ (key u v).2 (h u _ hu (hconj hv)), fun h u v hu hv ↦ ?_⟩
  simpa only [ContMDiffMap.conj_conj] using (key u (ContMDiffMap.conj v)).1 (h u _ hu (hconj hv))

/-- *Transposition is symmetric.* {lean}`Q` is a transpose of {lean}`P` for {lean}`μ` if and only if
{lean}`P` is a transpose of {lean}`Q`. -/
theorem forall_integral_mul_eq_comm :
    (∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
        HasCompactSupport v → ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ) ↔
      ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
        HasCompactSupport v → ∫ x, Q u x * v x ∂μ = ∫ x, u x * P v x ∂μ := by
  refine ⟨fun h u v hu hv ↦ ?_, fun h u v hu hv ↦ ?_⟩ <;>
  · simp_rw [mul_comm _ (v _), mul_comm (u _)]
    exact (h v u hv hu).symm

/-! ### Transposes of classical pseudodifferential operators -/

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- *Transposes of classical pseudodifferential operators.* Let {lean}`μ` be a measure on {lean}`M`
with a smooth positive density, and {lean}`P` a classical pseudodifferential operator of order
{lean}`m`. A properly supported operator {lean}`Q` with
$`\int P(u)\, v \, d\mu = \int u \, Q(v) \, d\mu` for all compactly supported smooth functions $`u`
and $`v` is a classical pseudodifferential operator of order {lean}`m`. -/
theorem mem_classicalPseudodifferentialOperators_of_forall_integral_mul_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) (hQ : IsProperlySupported Q)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ) :
    Q ∈ classicalPseudodifferentialOperators m :=
  intrinsicConj_mem_classicalPseudodifferentialOperators_iff.1 <|
    mem_classicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hP
      hQ.intrinsicConj (forall_integral_mul_eq_iff_forall_integral_inner_eq.1 hPQ)

/-- *The principal symbol of a transpose* is the principal symbol at the opposite covector: under
the hypotheses of
{name}`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_integral_mul_eq`,
$`\sigma_m(Q)(x, \xi) = \sigma_m(P)(x, -\xi)` for every covector $`\xi \in T^*_x M`. -/
theorem classicalPrincipalSymbol_eq_neg_of_forall_integral_mul_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) (hQ : IsProperlySupported Q)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m Q x ξ = classicalPrincipalSymbol m P x (-ξ) := by
  -- `Qᶜ` is a formal adjoint of `P`, so `σ_m(Qᶜ) = conj σ_m(P)`, and `Q = (Qᶜ)ᶜ`.
  have h := classicalPrincipalSymbol_eq_conj_of_forall_integral_inner_eq hμ hP hQ.intrinsicConj
    (forall_integral_mul_eq_iff_forall_integral_inner_eq.1 hPQ) x (-ξ)
  rw [← ContMDiffMap.intrinsicConj_intrinsicConj Q, classicalPrincipalSymbol_intrinsicConj, h,
    Complex.conj_conj]

/-- *The transpose of an elliptic operator is elliptic.* Under the hypotheses of
{name}`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_integral_mul_eq`, the transpose
{lean}`Q` of {lean}`P` is elliptic at {lean}`x` exactly when {lean}`P` is, since its principal
symbol is that of {lean}`P` at the opposite covector. -/
theorem isClassicalEllipticAt_iff_of_forall_integral_mul_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) (hQ : IsProperlySupported Q)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ)
    (x : M) : IsClassicalEllipticAt m Q x ↔ IsClassicalEllipticAt m P x := by
  simp only [isClassicalEllipticAt_iff,
    classicalPrincipalSymbol_eq_neg_of_forall_integral_mul_eq hμ hP hQ hPQ x]
  exact (Equiv.neg _).forall_congr fun {ξ} ↦ by simp

/-- *The transpose of an elliptic operator is elliptic.* Under the hypotheses of
{name}`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_integral_mul_eq`, the transpose
{lean}`Q` of {lean}`P` is elliptic exactly when {lean}`P` is. -/
theorem isClassicalElliptic_iff_of_forall_integral_mul_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) (hQ : IsProperlySupported Q)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ) :
    IsClassicalElliptic m Q ↔ IsClassicalElliptic m P := by
  simp only [isClassicalElliptic_iff,
    isClassicalEllipticAt_iff_of_forall_integral_mul_eq hμ hP hQ hPQ]

/-! ### Existence on a σ-compact manifold -/

section SigmaCompact

variable [BorelSpace M] [IsFiniteMeasureOnCompacts μ]

/-- *Classical pseudodifferential operators have transposes.* Let {lean}`M` be a σ-compact manifold
modelled on $`\mathbb{R}^n` with $`n \ne 0`, and {lean}`μ` a measure on {lean}`M` with a smooth
positive density, finite on compact sets. A classical pseudodifferential operator {lean}`P` of order
{lean}`m` has a transpose $`Q` for {lean}`μ`,

$`\int P(u)\, v \, d\mu = \int u \, Q(v) \, d\mu`

for all compactly supported smooth $`u` and $`v`, which is a classical pseudodifferential operator
of order {lean}`m`, in particular properly supported, with principal symbol
$`\sigma_m(Q)(x, \xi) = \sigma_m(P)(x, -\xi)`. The proof takes for $`Q` the conjugate of a formal
adjoint of {lean}`P`
({name}`exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_inner_eq`,
in the namespace TauCeti). -/
theorem exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_mul_eq
    [SigmaCompactSpace M] [NeZero n] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    ∃ Q ∈ classicalPseudodifferentialOperators m,
      (∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
        HasCompactSupport v → ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ) ∧
      ∀ x ξ, classicalPrincipalSymbol m Q x ξ = classicalPrincipalSymbol m P x (-ξ) := by
  obtain ⟨Q, hQ, hadj, -⟩ :=
    exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_inner_eq hμ hP
  have hQc := intrinsicConj_mem_classicalPseudodifferentialOperators hQ
  have hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, P u x * v x ∂μ = ∫ x, u x * ContMDiffMap.intrinsicConj Q v x ∂μ := by
    rwa [forall_integral_mul_eq_iff_forall_integral_inner_eq,
      ContMDiffMap.intrinsicConj_intrinsicConj]
  exact ⟨_, hQc, hPQ, classicalPrincipalSymbol_eq_neg_of_forall_integral_mul_eq hμ hP
    (mem_classicalPseudodifferentialOperators_iff.1 hQc).1 hPQ⟩

end SigmaCompact

/-! ### Existence and uniqueness on a compact manifold -/

section Compact

variable [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *Transposes are unique.* On a compact manifold with a finite measure {lean}`μ` that is positive
on nonempty open sets, for instance a finite measure with a smooth positive density
({name}`TauCeti.HasSmoothPositiveDensity.isPositiveDensityMeasure`), an operator {lean}`P` on the
complex-valued smooth functions has at most one transpose: if
$`\int P(u)\, v \, d\mu = \int u \, Q_1(v) \, d\mu = \int u \, Q_2(v) \, d\mu` for all smooth $`u`
and $`v`, then $`Q_1 = Q_2`. -/
theorem eq_of_forall_integral_mul_eq_of_forall_integral_mul_eq [μ.IsOpenPosMeasure]
    {Q₁ Q₂ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (h₁ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, P u x * v x ∂μ = ∫ x, u x * Q₁ v x ∂μ)
    (h₂ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, P u x * v x ∂μ = ∫ x, u x * Q₂ v x ∂μ) :
    Q₁ = Q₂ := by
  -- The conjugates of `Q₁` and `Q₂` are formal adjoints of `P`, which are unique.
  have hadj (Q' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
      (h : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ∫ x, P u x * v x ∂μ = ∫ x, u x * Q' v x ∂μ)
      (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (ContMDiffMap.intrinsicConj Q' v x) ∂μ :=
    forall_integral_mul_eq_iff_forall_integral_inner_eq.1 (fun u v _ _ ↦ h u v) u v
      (.of_compactSpace _) (.of_compactSpace _)
  exact ContMDiffMap.intrinsicConj_injective
    (eq_of_forall_integral_inner_eq_of_forall_integral_inner_eq (hadj _ h₁) (hadj _ h₂))

/-- *Classical pseudodifferential operators on a compact manifold have transposes.* Let {lean}`M` be
a compact manifold modelled on $`\mathbb{R}^n` with $`n \ne 0`, and {lean}`μ` a finite measure on
{lean}`M` with a smooth positive density. A classical pseudodifferential operator {lean}`P` of order
{lean}`m` has a transpose $`Q` for {lean}`μ`,

$`\int P(u)\, v \, d\mu = \int u \, Q(v) \, d\mu`

for all smooth $`u` and $`v`, which is a classical pseudodifferential operator of order {lean}`m`
with principal symbol $`\sigma_m(Q)(x, \xi) = \sigma_m(P)(x, -\xi)`. It is unique
({name}`TauCeti.eq_of_forall_integral_mul_eq_of_forall_integral_mul_eq`), since {lean}`μ` is
positive on nonempty open sets. -/
theorem exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq [NeZero n]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    ∃ Q ∈ classicalPseudodifferentialOperators m,
      (∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ) ∧
      ∀ x ξ, classicalPrincipalSymbol m Q x ξ = classicalPrincipalSymbol m P x (-ξ) := by
  -- On a compact manifold every smooth function has compact support.
  obtain ⟨Q, hQ, hPQ, hσ⟩ :=
    exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_mul_eq hμ hP
  exact ⟨Q, hQ, fun u v ↦ hPQ u v (.of_compactSpace _) (.of_compactSpace _), hσ⟩

/-- *The transpose of an elliptic operator is elliptic.* On a compact manifold modelled on
$`\mathbb{R}^n` with $`n \ne 0`, with a finite measure {lean}`μ` that has a smooth positive density,
the transpose of an elliptic classical pseudodifferential operator {lean}`P` of order {lean}`m`
({name}`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq`) is an
elliptic classical pseudodifferential operator of order {lean}`m`. -/
theorem IsClassicalElliptic.exists_isClassicalElliptic_forall_integral_mul_eq [NeZero n]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ classicalPseudodifferentialOperators m) (hPe : IsClassicalElliptic m P) :
    ∃ Q ∈ classicalPseudodifferentialOperators m, IsClassicalElliptic m Q ∧
      ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ := by
  obtain ⟨Q, hQ, hPQ, -⟩ :=
    exists_mem_classicalPseudodifferentialOperators_forall_integral_mul_eq hμ hP
  exact ⟨Q, hQ, (isClassicalElliptic_iff_of_forall_integral_mul_eq hμ hP
    (mem_classicalPseudodifferentialOperators_iff.1 hQ).1
    fun u v _ _ ↦ hPQ u v).2 hPe, hPQ⟩

/-! ### Pseudodifferential operators on distributions -/

omit [BorelSpace M] [IsFiniteMeasure μ] in
/-- *The transpose of the transpose extends the operator.* On a compact manifold, let {lean}`Q` be a
classical pseudodifferential operator which is a transpose of {lean}`P` for {lean}`μ`. If the
continuous linear functional {lean}`T` on test functions is integration against a smooth function
{lean}`f`, $`T(\varphi) = \int f \varphi \, d\mu`, then its image $`T \circ Q` under the transpose
of {lean}`Q` ({name}`TauCeti.BundleTest.pseudodifferentialDualCLM`) is integration against
{lean}`P f`. So $`T \mapsto T \circ Q` extends {lean}`P` from smooth functions to distributions. -/
theorem BundleTest.pseudodifferentialDualCLM_apply_eq_integral_mul
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, P u x * v x ∂μ = ∫ x, u x * Q v x ∂μ)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Bundle.Trivial M ℂ) →L_c[ℝ] ℂ}
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ φ, T φ = ∫ x, f x * BundleTest.contMDiffMapEquiv _ M ℂ φ x ∂μ)
    (φ : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Bundle.Trivial M ℂ)) :
    BundleTest.pseudodifferentialDualCLM hQ T φ =
      ∫ x, P f x * BundleTest.contMDiffMapEquiv _ M ℂ φ x ∂μ := by
  rw [BundleTest.pseudodifferentialDualCLM_apply, hT, hPQ,
    BundleTest.contMDiffMapEquiv_pseudodifferentialCLM]

end Compact

end TauCeti
