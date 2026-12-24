/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.LaplaceType
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.LocalParametrix
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.OperatorParametrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Seeley's resolvent parametrix as an operator

Let $`P = \sum_{i \in s} b_i(x) \partial^{v_i}` be a differential operator of order $`2` on
$`\mathbb{R}^n` of Laplace type: its principal symbol is $`q(x, \xi) \cdot id` with $`q` real and
$`q(x, \xi) \ge \mu \|\xi\|^2`, $`\mu > 0`. Seeley's construction of the complex powers
$`P^{-\sigma}` integrates a parametrix of the resolvent $`(P - z)^{-1}` along the closed negative
real axis, $`z = 0` included. The symbol $`q(x, \xi) - z` is not elliptic with parameter at
$`(\xi, z) = (0, 0)`, so the parametrix is built from the corrected leading symbol
$`q(x, \xi) - z + \psi(\xi, z)`, with a smoothing cutoff $`\psi` at the origin
({name}`TauCeti.ParameterSymbol.originCutoff`). Its terms are those of the formal right inverse of
the cut-off expansion of $`P - z` ({name}`TauCeti.ParameterSymbol.cutoffExpansion`), and their sums
$`B_n = \sum_{j < N} q_j` ({name}`TauCeti.ParameterSymbol.expansionRightParametrix`) invert the
symbol of $`P - z` from the right up to a symbol $`r` of order $`-N`, at every spectral parameter of
a set $`\Lambda` on which the corrected leading symbol is elliptic with parameter
({name (full := TauCeti.ParameterSymbol.exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add)}`exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add`
in the namespace {name}`TauCeti.ParameterSymbol`). For an operator of Laplace type such sets include
neighbourhoods of the closed negative real axis
({name}`TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero`).

This file turns that symbol identity into identities of operators on Schwartz functions, with
remainders controlled uniformly in $`z \in \Lambda`, including near $`z = 0`. They are the operator
form of the parametrix needed to compare the quantization of Seeley's symbol of $`P^{-\sigma}`
({name}`TauCeti.ParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_cutoffExpansion`) with
the power of a realization of $`P`.

* *A cutoff on the output.* Let $`\psi`, $`\psi_1` be smooth functions of the position, $`\psi_1`
  compactly supported and equal to $`1` near the support of $`\psi`. For every spectral parameter
  $`z \in \Lambda` and every Schwartz function $`u`, with
  $`w = \psi_1 \cdot \operatorname{Op}(B_n(z)) u`,

  $`\psi \cdot (P - z) w = \psi \cdot u + \operatorname{Op}(\psi r(z)) u`

  ({forward (full := TauCeti.ParameterSymbol.exists_smul_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add)}`exists_smul_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add`
  in the namespace {name}`TauCeti.ParameterSymbol`). For compactly supported $`\psi` the remainder
  operators $`\operatorname{Op}(\psi r(z)) : H^s \to H^s` have norms at most
  $`C (1 + \|z\|^{1 / 2})^{-N}` uniformly in $`z \in \Lambda`
  ({name}`TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_ofSpatial_comp_le`): they are bounded
  near $`z = 0` and decay at infinity.
* *A cutoff on the input.* Let $`\varphi`, $`\psi` be compactly supported smooth functions of the
  position, $`\psi = 1` near the support of $`\varphi`. There are symbols $`T(z)` of order $`-N`,
  vanishing outside the support of $`\psi`, with seminorms bounded uniformly in $`z \in \Lambda`,
  such that for every Schwartz function $`u`, with $`f = \varphi \cdot u` and
  $`w = \psi \cdot \operatorname{Op}(B_n(z)) f`,

  $`(P - z) w = f + \operatorname{Op}(T(z)) u`

  ({forward (full := TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add)}`exists_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add`
  in the namespace {name}`TauCeti.ParameterSymbol`), and the operators
  $`\operatorname{Op}(T(z)) : H^r \to H^{r + N}` are bounded uniformly in $`z \in \Lambda`, for
  every $`r`
  ({forward (full := TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_le_and_expansionRightParametrix_cutoffExpansion_eq_add)}`exists_norm_quantizeSobolev_le_and_expansionRightParametrix_cutoffExpansion_eq_add`
  in the namespace {name}`TauCeti.ParameterSymbol`). This form can be summed over a partition of
  unity $`\varphi_i`.
* *Laplace type on an open set only.* If $`P` is of Laplace type only on an open set $`U`, as is the
  reading of an operator of Laplace type on a manifold in a chart, the cutoff $`\psi` is supported
  in $`U` and Seeley's parametrix is that of an operator $`P'` of Laplace type at every position
  with the symbol of $`P` near the support of $`\psi`, the blend of $`P` with the flat Laplacian.
  The identity $`(P - z) w = f + \operatorname{Op}(T(z)) u` with a cutoff on the input then holds on
  every open set $`\Lambda` in a half plane $`\operatorname{Re} z \le r_0`, $`8 r_0 \le 1` and
  $`4 r_0 \le \min \mu 1`, with the same uniform bounds
  ({forward (full := TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_le_and_expansionRightParametrix_eq_add_of_laplaceType)}`exists_norm_quantizeSobolev_le_and_expansionRightParametrix_eq_add_of_laplaceType`
  in the namespace {name}`TauCeti.ParameterSymbol`). It is the second identity for $`P'`, since
  $`P'` acts as $`P` on functions supported in the support of $`\psi`. Without the bounds on Sobolev
  spaces it holds for every complete normed space of values, such as $`\mathbb{C}^{\iota}` with its
  sup norm
  ({forward (full := TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType)}`exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType`
  in the namespace {name}`TauCeti.ParameterSymbol`).

The first two are instances of the operator identities of a right parametrix with parameter
({name}`TauCeti.ParameterSymbol.smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq` and
{name}`TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`), whose only
input is the symbol identity: the symbol of $`P - z` is a polynomial of degree $`2` in the
frequency, so its composition with $`B_n` has exactly three terms, and it quantizes to $`P - z`
({name (full := TauCeti.ParameterSymbol.quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter)}`quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter`
in the namespace {name}`TauCeti.ParameterSymbol`).

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, Chapter II, §§9–11.
-/

public section

open Filter TopologicalSpace
open scoped ContDiff Topology SchwartzMap LineDeriv

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {Λ : Opens ℂ} {ι : Type*} {k : ι → ℕ}

section Schwartz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (s : Finset ι)
  (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
  (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2)

/-- *Seeley's resolvent parametrix of $`P - z` as an operator, with a cutoff on the output.* Let
$`P = \sum_{i \in s} b_i(x) \partial^{v_i}` be a differential operator of order at most $`2` whose
cut-off expansion has a leading term elliptic with parameter on {lean}`Λ`, as for an operator of
Laplace type on a neighbourhood of the closed negative real axis
({name}`TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero`), and let $`N : \mathbb{N}`. Then
there is a parameter-dependent symbol $`r` of order $`-N` such that, for all smooth $`\psi`,
$`\psi_1` with $`\psi_1` compactly supported and equal to $`1` near the support of $`\psi`, every
spectral parameter $`z \in \Lambda` and every Schwartz function $`u`, with
$`w = \psi_1 \cdot \operatorname{Op}(B_n(z)) u` for the sum $`B_n` of the first {lean}`N` terms of
Seeley's parametrix,

$`\psi \cdot (P - z) w = \psi \cdot u + \operatorname{Op}(\psi r(z)) u`.

This holds at $`z = 0` too when $`0 \in \Lambda`. For compactly supported $`\psi` the remainder
operators $`\operatorname{Op}(\psi r(z))` are bounded on every $`H^s` by
$`C (1 + \|z\|^{1 / 2})^{-N}`, uniformly in $`z \in \Lambda`
({name}`TauCeti.ParameterSymbol.exists_norm_quantizeSobolev_ofSpatial_comp_le`). -/
theorem exists_smul_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic) (N : ℕ) :
    ∃ r : ParameterSymbol n Λ V V (-(N : ℝ)), ∀ {ψ ψ₁ : CoordinateSpace n → ℝ}
      (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁), HasCompactSupport ψ₁ →
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) → ∀ z ∈ Λ, ∀ u w : 𝓢(CoordinateSpace n, V),
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V)
          (hψ₁.smul contDiff_const)).comp
            (expansionRightParametrix (cutoffExpansion s v b hb hk) he N)).toSymbol z).coefficient
              u →
        ∀ x, (ψ x : ℂ) • (∑ i ∈ s, b i x (∂^{v i} w x) - z • w x) =
          (ψ x : ℂ) • u x + quantizeSchwartzValue
            (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
              r).toSymbol z).coefficient u x := by
  obtain ⟨r, hr⟩ := exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add
    s v b hb hk he N
  refine ⟨r, fun hψ hψ₁ hψ₁c hψψ₁ z hz u w hw x => ?_⟩
  rw [← quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter s v b hb hk hz]
  exact smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq
    (fun y z hz w hw => coordinateDeriv_ofDifferentialSymbol_sub_spectralParameter_eq_zero s v b hb
      hk y hz (by omega)) hr hψ hψ₁ hψ₁c hψψ₁ hz u w hw x

/-- *Seeley's resolvent parametrix of $`P - z` as an operator, with a cutoff on the input.* Let
$`P = \sum_{i \in s} b_i(x) \partial^{v_i}` be a differential operator of order at most $`2` whose
cut-off expansion has a leading term elliptic with parameter on {lean}`Λ`, as for an operator of
Laplace type on a neighbourhood of the closed negative real axis
({name}`TauCeti.ParameterSymbol.isElliptic_cutoffExpansion_zero`), and $`N \ge 1`. Let {lean}`φ`,
{lean}`ψ` be compactly supported smooth functions of the position, $`\psi = 1` near the support of
{lean}`φ`. Then there are symbols $`T(z)` of order $`-N`, vanishing at the positions outside the
support of {lean}`ψ`, with every seminorm bounded uniformly in $`z \in \Lambda`, such that for every
spectral parameter $`z \in \Lambda` and every Schwartz function $`u`, with $`f = \varphi \cdot u`
and $`w = \psi \cdot \operatorname{Op}(B_n(z)) f` for the sum $`B_n` of the first {lean}`N` terms of
Seeley's parametrix,

$`(P - z) w = f + \operatorname{Op}(T(z)) u`.

This holds at $`z = 0` too when $`0 \in \Lambda`. -/
theorem exists_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic) {N : ℕ} (hN : N ≠ 0)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ T : ℂ → Symbol n V V (-N),
      (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
      (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
      ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
          (hψ.smul contDiff_const)).comp
            (expansionRightParametrix (cutoffExpansion s v b hb hk) he N)).toSymbol z).coefficient
              f →
        ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
          f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨r, hr⟩ := exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add
    s v b hb hk he N
  obtain ⟨T, hTψ, hTb, hT⟩ := exists_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hN
    (fun y z hz w hw => coordinateDeriv_ofDifferentialSymbol_sub_spectralParameter_eq_zero s v b hb
      hk y hz (by omega)) hr hφ hφc hψ hψc hφψ
  refine ⟨T, hTψ, hTb, fun z hz u f w hf hw x => ?_⟩
  rw [← quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter s v b hb hk hz]
  exact hT z hz u f w hf hw x

include hb hk in
/-- *Seeley's local resolvent parametrix of an operator of Laplace type on an open set, on Schwartz
functions.* Let $`P = \sum_{i \in s} b_i(x) \partial^{v_i}` be a differential operator of order at
most $`2` with smooth coefficients which is of Laplace type on an open set {lean}`U` only: at every
$`x \in U` its principal symbol is $`q(x, \xi) \cdot id` with $`q(x, \xi) \ge \mu \|\xi\|^2`,
$`\mu > 0`. Let {lean}`φ`, {lean}`ψ` be compactly supported smooth functions with {lean}`ψ`
supported in {lean}`U` and equal to $`1` near the support of {lean}`φ`. Then there is an operator
$`P' = \sum_{i \in s'} b'_i(x) \partial^{v'_i}` of Laplace type at every position, with principal
symbol $`q'(x, \xi) \cdot id`, $`q'(x, \xi) \ge \min(\mu, 1) \|\xi\|^2`, and with the symbol of $`P`
near the support of {lean}`ψ`, such that on every open set $`\Lambda` of spectral parameters in a
half plane $`\operatorname{Re} z \le r_0` with $`8 r_0 \le 1` and $`4 r_0 \le \min \mu 1` the
leading term of the cut-off expansion of $`P' - z` is elliptic with parameter, and for every
$`N \ge 1` there are symbols $`T(z)` of order $`-N`, vanishing outside the support of {lean}`ψ`,
with seminorms bounded uniformly in $`z \in \Lambda`, such that for every Schwartz function $`u`,
with $`f = \varphi \cdot u` and $`w = \psi \cdot \operatorname{Op}(B_n(z)) f` for the sum $`B_n` of
the first $`N` terms of Seeley's parametrix of $`P' - z`,

$`(P - z) w = f + \operatorname{Op}(T(z)) u`.

This is {forward}`exists_norm_quantizeSobolev_le_and_expansionRightParametrix_eq_add_of_laplaceType`
(in the namespace {name}`TauCeti.ParameterSymbol`) without its bounds on Sobolev spaces, for every
complete normed space {lean}`V`, such as $`\mathbb{C}^{\iota}`, the frame coefficients of the
sections in the reading of an operator between bundles in a frame. -/
theorem exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) {μ : ℝ} (hμ : 0 < μ)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ (k' : ι ⊕ Fin n → ℕ) (s' : Finset (ι ⊕ Fin n)) (v' : ∀ i, Fin (k' i) → CoordinateSpace n)
      (b' : ι ⊕ Fin n → CoordinateSpace n → V →L[ℂ] V) (hb' : ∀ i ∈ s', ContDiff ℝ ∞ (b' i))
      (hk' : ∀ i ∈ s', k' i ≤ 2) (q : CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ x ξ, min μ 1 * ‖ξ‖ ^ 2 ≤ q (x, ξ)) ∧
      (∀ x ξ, differentialSymbol {i ∈ s' | k' i = 2} v' b' (x, ξ) =
        (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ,
        differentialSymbol s' v' b' (x, ξ) = differentialSymbol s v b (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ min μ 1 → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he : (cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic, ∀ {N : ℕ}, N ≠ 0 →
          ∃ T : ℂ → Symbol n V V (-N),
          (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
          (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
          ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
            ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
              (hψ.smul contDiff_const)).comp (expansionRightParametrix
                (cutoffExpansion s' v' b' hb' hk') he N)).toSymbol
                  z).coefficient f →
            ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
              f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨k', s', v', b', q, -, hb', hk', hq, hpq, -, heq, hop⟩ :=
    exists_differentialSymbol_eq_smul_of_laplaceType s v b hb hk hU hψc.isCompact hψU hprin
  refine ⟨k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ => ?_⟩
  have he := isElliptic_cutoffExpansion_zero (Λ := Λ) _ v' b' hb' hk' (lt_min hμ one_pos) hq hpq
    h₁ h₂ hΛ
  refine ⟨he, fun {N} hN => ?_⟩
  obtain ⟨T, hTψ, hTb, hT⟩ :=
    exists_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add _ v' b' hb' hk'
      he hN hφ hφc hψ hψc hφψ
  refine ⟨T, hTψ, hTb, fun z hz u f w hf hw x => ?_⟩
  -- `w` is supported in the support of `ψ`, where `P'` acts as `P`.
  rw [← hop w (tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp hψ _ z hw) x]
  exact hT z hz u f w hf hw x

end Schwartz

section Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (s : Finset ι) (v : ∀ i, Fin (k i) → CoordinateSpace n) (b : ι → CoordinateSpace n → V →L[ℂ] V)
  (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hk : ∀ i ∈ s, k i ≤ 2)

/-- *Seeley's resolvent parametrix of $`P - z` as an operator, on Sobolev spaces.* In the identity
$`(P - z) (\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot u)) = \varphi \cdot u + \operatorname{Op}(T(z)) u`
of {name}`exists_quantizeSchwartzValue_expansionRightParametrix_cutoffExpansion_eq_add` (namespace
{name}`TauCeti.ParameterSymbol`), the remainder symbols $`T(z)`, which vanish outside the support of
{lean}`ψ` and have seminorms bounded uniformly in $`z \in \Lambda`, also give operators
$`\operatorname{Op}(T(z)) : H^r \to H^{r + N}` bounded uniformly in $`z \in \Lambda`, for every
$`r`. When {lean}`Λ` is a neighbourhood of the closed negative real axis, the bound is uniform down
to $`z = 0`. -/
theorem exists_norm_quantizeSobolev_le_and_expansionRightParametrix_cutoffExpansion_eq_add
    (he : (cutoffExpansion (Λ := Λ) s v b hb hk 0).IsElliptic) {N : ℕ} (hN : N ≠ 0)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ T : ℂ → Symbol n V V (-N),
      (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
      (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
      (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
        ‖(T z).quantizeSobolev hT r‖ ≤ C) ∧
      ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
        ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
          (hψ.smul contDiff_const)).comp
            (expansionRightParametrix (cutoffExpansion s v b hb hk) he N)).toSymbol z).coefficient
              f →
        ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
          f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨r, hr⟩ := exists_sum_coefficient_sharpTerm_expansionRightParametrix_cutoffExpansion_eq_add
    s v b hb hk he N
  obtain ⟨T, hTψ, hTb, hTs, hT⟩ := exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq hN
    (fun y z hz w hw => coordinateDeriv_ofDifferentialSymbol_sub_spectralParameter_eq_zero s v b hb
      hk y hz (by omega)) hr hφ hφc hψ hψc hφψ
  refine ⟨T, hTψ, hTb, hTs, fun z hz u f w hf hw x => ?_⟩
  rw [← quantizeSchwartzValue_toSymbol_ofDifferentialSymbol_sub_spectralParameter s v b hb hk hz]
  exact hT z hz u f w hf hw x

include hb hk in
/-- *Seeley's local resolvent parametrix of an operator of Laplace type on an open set.* Let
$`P = \sum_{i \in s} b_i(x) \partial^{v_i}` be a differential operator of order at most $`2` with
smooth coefficients which is of Laplace type on an open set {lean}`U` only: at every $`x \in U` its
principal symbol is $`q(x, \xi) \cdot id` with $`q(x, \xi) \ge \mu \|\xi\|^2`, $`\mu > 0`, as for
the reading of an operator of Laplace type on a manifold in a chart. Let {lean}`φ`, {lean}`ψ` be
compactly supported smooth functions with {lean}`ψ` supported in {lean}`U` and equal to $`1` near
the support of {lean}`φ`. Then there is an operator $`P' = \sum_{i \in s'} b'_i(x) \partial^{v'_i}`
of Laplace type at every position, with principal symbol $`q'(x, \xi) \cdot id`,
$`q'(x, \xi) \ge \min(\mu, 1) \|\xi\|^2`, and with the symbol of $`P` near the support of {lean}`ψ`
({name}`TauCeti.ParameterSymbol.exists_differentialSymbol_eq_smul_of_laplaceType`), such that
Seeley's parametrix of $`P' - z` inverts $`P - z` near the support of {lean}`ψ`. On every open set
$`\Lambda` of spectral parameters in a half plane $`\operatorname{Re} z \le r_0` with $`8 r_0 \le 1`
and $`4 r_0 \le \min \mu 1`, which for $`r_0 > 0` contains a neighbourhood of the closed negative
real axis, $`0` included, the leading term of the cut-off expansion of $`P' - z` is elliptic with
parameter, and for every $`N \ge 1` there are symbols $`T(z)` of order $`-N`, vanishing outside the
support of {lean}`ψ`, with seminorms and operator norms $`H^r \to H^{r + N}` bounded uniformly in
$`z \in \Lambda`, such that for every Schwartz function $`u`, with $`f = \varphi \cdot u` and
$`w = \psi \cdot \operatorname{Op}(B_n(z)) f` for the sum $`B_n` of the first $`N` terms of Seeley's
parametrix of $`P' - z`,

$`(P - z) w = f + \operatorname{Op}(T(z)) u`.

The operator $`P'` does not depend on $`N`, so the same local Seeley parametrix serves every number
of terms.

Unlike the local right parametrix of the symbol of $`P - z` itself
({name}`exists_norm_quantizeSobolev_le_and_rightParametrix_eq_add_of_laplaceType` in the namespace
{name}`TauCeti.ParameterSymbol`), which exists for large $`\|z\|` in a sector, this holds uniformly
down to $`z = 0`. -/
theorem exists_norm_quantizeSobolev_le_and_expansionRightParametrix_eq_add_of_laplaceType
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) {μ : ℝ} (hμ : 0 < μ)
    (hprin : ∀ x ∈ U, ∀ ξ, ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
      differentialSymbol {i ∈ s | k i = 2} v b (x, ξ) = (q : ℂ) • ContinuousLinearMap.id ℂ V)
    {φ ψ : CoordinateSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    ∃ (k' : ι ⊕ Fin n → ℕ) (s' : Finset (ι ⊕ Fin n)) (v' : ∀ i, Fin (k' i) → CoordinateSpace n)
      (b' : ι ⊕ Fin n → CoordinateSpace n → V →L[ℂ] V) (hb' : ∀ i ∈ s', ContDiff ℝ ∞ (b' i))
      (hk' : ∀ i ∈ s', k' i ≤ 2) (q : CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ x ξ, min μ 1 * ‖ξ‖ ^ 2 ≤ q (x, ξ)) ∧
      (∀ x ξ, differentialSymbol {i ∈ s' | k' i = 2} v' b' (x, ξ) =
        (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ V) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ,
        differentialSymbol s' v' b' (x, ξ) = differentialSymbol s v b (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ min μ 1 → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he : (cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic, ∀ {N : ℕ}, N ≠ 0 →
          ∃ T : ℂ → Symbol n V V (-N),
          (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
          (∀ K α β, BddAbove (Set.range fun z : Λ => Symbol.seminorm K α β (T z))) ∧
          (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ∀ hT : (T z).HasCompactSpatialSupport,
            ‖(T z).quantizeSobolev hT r‖ ≤ C) ∧
          ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, V), (∀ x, f x = φ x • u x) →
            ⇑w = quantizeSchwartzValue (((ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V)
              (hψ.smul contDiff_const)).comp (expansionRightParametrix
                (cutoffExpansion s' v' b' hb' hk') he N)).toSymbol
                  z).coefficient f →
            ∀ x, ∑ i ∈ s, b i x (∂^{v i} w x) - z • w x =
              f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨k', s', v', b', q, -, hb', hk', hq, hpq, -, heq, hop⟩ :=
    exists_differentialSymbol_eq_smul_of_laplaceType s v b hb hk hU hψc.isCompact hψU hprin
  refine ⟨k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ => ?_⟩
  have he := isElliptic_cutoffExpansion_zero (Λ := Λ) _ v' b' hb' hk' (lt_min hμ one_pos) hq hpq
    h₁ h₂ hΛ
  refine ⟨he, fun {N} hN => ?_⟩
  obtain ⟨T, hTψ, hTb, hTs, hT⟩ :=
    exists_norm_quantizeSobolev_le_and_expansionRightParametrix_cutoffExpansion_eq_add _ v' b'
      hb' hk' he hN hφ hφc hψ hψc hφψ
  refine ⟨T, hTψ, hTb, hTs, fun z hz u f w hf hw x => ?_⟩
  -- `w` is supported in the support of `ψ`, where `P'` acts as `P`.
  rw [← hop w (tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp hψ _ z hw) x]
  exact hT z hz u f w hf hw x

end Sobolev

end ParameterSymbol

end TauCeti
