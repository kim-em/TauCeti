/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.MeasureTheory.Group.Convolution.RightRegularIntegral
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bessel functions of a type on the split unitary group

Let $`G = G_N` be the unitary group of the split form of $`\operatorname{diag}(1_{\kappa}, -N)` over
$`\mathbb{C}` ($`\operatorname{splitGram}(\varrho, \operatorname{middleGram}(N))`, on the basis
$`e_a`, $`x_i`, $`z`, $`e^*_a`), with its unipotent Bessel group $`U` ({name}`TauCeti.besselU`), the
embedding $`\iota` ({forward_lean}`TauCeti.splitInclusion ϱ N`) of the unitary group $`U(\kappa)` of
$`X_0 = \mathbb{C}^{\kappa}`, and the Bessel subgroup $`S` ({name}`TauCeti.besselS`). For $`N = 1`
this is the real group $`G_1`, of signature $`(\varrho + \#\kappa, \varrho + 1)`.

Let $`\psi(c) = \exp(c - \operatorname{star}(c))` ({forward}`TauCeti.besselAddChar`), an additive
character of $`\mathbb{C}` with values of norm one, and let $`\sigma(n)` be the sum of the entries
of $`n` just above the diagonal of its block on the frame $`(e_0, \ldots, e_{\varrho-1}, z)`
({name}`TauCeti.besselSimpleRootSum`). For a unitary representation $`\pi`, a monoid homomorphism
from $`U(\kappa)` to the group of linear isometric equivalences of $`E` over $`\mathbb{C}`, on a
complex normed space $`E` (for instance $`E = \mathbb{C}^I` with the standard hermitian norm), a
*Bessel function of type $`\pi`* ({forward}`TauCeti.IsBesselFunction`) is a bounded strongly
measurable $`W : G \to E` with

* $`W(n y) = \psi(\sigma(n)) \cdot W(y)` for $`n \in U`;
* $`W(\iota(h) y) = \pi(h) (W(y))` for $`h \in U(\kappa)`.

The phase $`\psi(\sigma(n))` has norm one; as a point of the unit circle it is
{forward}`TauCeti.besselPhase` $`n`, and the first condition reads
$`W(n \cdot y) = \operatorname{besselPhase}(n) \cdot W(y)` for the action of $`U` on $`G` by left
multiplication ({forward}`TauCeti.IsBesselFunction.apply_smul`).

No representation of $`G` enters the definition. A Bessel functional $`\mathcal{l}` of a unitary
representation of $`G` gives the Bessel functions $`y \mapsto \mathcal{l}(\pi(y) x)` when these are
bounded, but a Bessel function in the sense here need not arise in this way.

When $`N` is a nonzero real number, $`S = U \iota(U(\kappa))`, so an element $`s \in S` acts on a
Bessel function by a scalar of norm one and a linear isometry that do not depend on the point
({forward}`TauCeti.IsBesselFunction.exists_apply_mul_eq`). Hence norms of Bessel functions and of
their weighted integrals are invariant under $`S`: $`\|W(s y)\| = \|W(y)\|`
({forward}`TauCeti.IsBesselFunction.norm_apply_mul`) and
$`\left\|\int \beta(y) W(s g y)\, d\mu(y)\right\| = \left\|\int \beta(y) W(g y)\, d\mu(y)\right\|`
({forward}`TauCeti.IsBesselFunction.norm_integral_mul`). These invariances are what Schur's bound
for Bessel functions needs to pass from $`G` to $`S \backslash G`.

## Main definitions

* {forward}`TauCeti.besselAddChar`: the additive character
  $`c \mapsto \exp(c - \operatorname{star}(c))` of $`\mathbb{C}`.
* {forward}`TauCeti.besselPhase` $`n`: the phase $`\psi(\sigma(n))` of $`n \in U`, as a point of the
  unit circle.
* {forward}`TauCeti.IsBesselFunction` applied to π and W: $`W` is a Bessel function of type $`\pi`.

## Main results

* {forward}`TauCeti.norm_besselAddChar`: $`\|\psi(c)\| = 1`.
* {forward}`TauCeti.besselAddChar_besselSimpleRootSum`: $`\psi(\sigma(s)) = \exp(tr(C s))` on $`S`,
  for the fixed matrix $`C = \operatorname{besselTraceMatrix}(\varrho, T)`
  ({name}`TauCeti.besselTraceMatrix`) with
  $`\operatorname{tr}(C u) = \sigma(u) + \operatorname{star}(\sigma(u^{-1}))`.
* {forward}`TauCeti.IsBesselFunction.smul_of_apply_mul_left`,
  {forward}`TauCeti.IsBesselFunction.const_smul`: products with bounded real functions invariant
  under $`S`, and complex multiples, are again Bessel functions of type $`\pi`.
* {forward}`TauCeti.IsBesselFunction.exists_apply_mul_eq`: $`W(s y) = c \cdot A(W(y))` for
  $`s \in S`, with $`\|c\| = 1` and $`A` a linear isometry, independent of $`y`.
* {forward}`TauCeti.IsBesselFunction.norm_apply_mul`,
  {forward}`TauCeti.IsBesselFunction.norm_integral_mul`: the invariance of norms under $`S`.
* {forward}`TauCeti.IsBesselFunction.integral_smul_apply_mul`: right convolution with an integrable
  kernel preserves Bessel functions of type $`\pi`.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), §12, for Bessel subgroups, their characters and Bessel models.
* The definition and the invariance under $`S` follow the Lean project grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  [src/Lib/DiscreteSeries/Bessel/Basic.lean][Basic] (declaration its definition of Bessel functions)
  and [src/Lib/DiscreteSeries/Bessel/SchurBound.lean][SchurBound] (declarations its norm invariance
  of weighted integrals under the Bessel subgroup and its norm invariance of Bessel functions under
  the Bessel subgroup), [src/New/Spanning/Bessel/SchurBound.lean][SchurBound-2] (declaration its
  lemma on convolution with an integrable kernel, revision [72fead1][grhlean-72fead1]) and
  [src/New/Spanning/Bessel/CutTailBound.lean][CutTailBound] (declaration its lemma on products with
  invariant functions, revision [72fead1][grhlean-72fead1]). There $`N = 1`, the values lie in
  $`\mathbb{C}^I` and $`\pi` is a homomorphism to unitary matrices; here $`N` is any nonzero real
  number and $`\pi` takes values in the linear isometries of any complex normed space.

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bessel/Basic.lean
[SchurBound]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bessel/SchurBound.lean
[SchurBound-2]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/SchurBound.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[CutTailBound]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/CutTailBound.lean
-/

public section

open Matrix MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

/-! ### The character $`\psi` -/

/-- The additive character $`\psi(c) = \exp(c - \operatorname{star}(c))` of $`\mathbb{C}`, by which
Bessel functions transform under the unipotent Bessel group. -/
noncomputable def besselAddChar : AddChar ℂ ℂ where
  toFun c := Complex.exp (c - conj c)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [map_add, ← Complex.exp_add, add_sub_add_comm]

@[simp] theorem besselAddChar_apply (c : ℂ) : besselAddChar c = Complex.exp (c - conj c) :=
  (rfl)

/-- The character $`\psi` takes values of norm one, since {lean}`c - star c` is purely imaginary. -/
theorem norm_besselAddChar (c : ℂ) : ‖besselAddChar c‖ = 1 := by
  rw [besselAddChar_apply, Complex.norm_exp, Complex.sub_re, Complex.conj_re, sub_self,
    Real.exp_zero]

/-- The character $`\psi` is continuous. -/
@[fun_prop]
theorem continuous_besselAddChar : Continuous besselAddChar := by
  simp_rw [funext besselAddChar_apply]
  fun_prop

/-- On the Bessel subgroup the character $`\psi \circ \sigma` is $`s \mapsto \exp(tr(C s))`, for the
fixed matrix $`C = \operatorname{besselTraceMatrix}(\varrho, T)`
({name}`TauCeti.besselTraceMatrix`): it is the restriction to $`S` of a function given by a formula
on the whole unitary group of the split form. -/
theorem besselAddChar_besselSimpleRootSum {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) :
    besselAddChar (besselSimpleRootSum s) = Complex.exp (trace (besselTraceMatrix ϱ T *
      ((s : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))) := by
  rw [besselAddChar_apply, trace_besselTraceMatrix_mul_of_mem_besselS hs, Complex.star_def]

/-! ### Bessel functions -/

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}

/-- The phase $`\psi(\sigma(n))` of an element {lean}`n` of the unipotent Bessel group, as a point
of the unit circle. A Bessel function transforms by it under {lean}`n`. -/
noncomputable def besselPhase (n : besselU ϱ (middleGram (κ := κ) N)) : Circle :=
  ⟨besselAddChar (besselSimpleRootSum n.val), mem_sphere_zero_iff_norm.2 (norm_besselAddChar _)⟩

@[simp]
theorem coe_besselPhase (n : besselU ϱ (middleGram (κ := κ) N)) :
    (besselPhase n : ℂ) = besselAddChar (besselSimpleRootSum n.val) :=
  (rfl)

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (ϱ N) in
/-- A *Bessel function of type {lean}`π`* on the unitary group $`G` of the split form of
$`\operatorname{diag}(1_{\kappa}, -N)`, for a unitary representation {lean}`π` of $`U(\kappa)` on
{lean}`E`: a bounded strongly measurable $`W : G \to E` with $`W(n y) = \psi(\sigma(n)) \cdot W(y)`
for $`n` in the unipotent Bessel group $`U` and $`W(\iota(h) y) = \pi(h) (W(y))` for
$`h \in U(\kappa)`. -/
structure IsBesselFunction (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E) : Prop where
  /-- A Bessel function is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable W
  /-- A Bessel function is bounded. -/
  exists_norm_le : ∃ C, ∀ y, ‖W y‖ ≤ C
  /-- A Bessel function transforms by the character $`\psi \circ \sigma` under $`U`. -/
  apply_mul_of_mem_besselU : ∀ n ∈ besselU ϱ (middleGram N), ∀ y,
    W (n * y) = besselAddChar (besselSimpleRootSum n) • W y
  /-- A Bessel function of type {lean}`π` transforms by {lean}`π` under $`\iota(U(\kappa))`. -/
  apply_splitInclusion_mul : ∀ h y, W (splitInclusion ϱ N h * y) = π h (W y)

namespace IsBesselFunction

variable {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
  {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E}

/-- The zero function is a Bessel function of every type. -/
@[simp]
theorem zero : IsBesselFunction ϱ N π (0 : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E)
    where
  stronglyMeasurable := stronglyMeasurable_zero
  exists_norm_le := ⟨0, fun _ ↦ by simp⟩
  apply_mul_of_mem_besselU _ _ _ := by simp
  apply_splitInclusion_mul _ _ := by simp

/-- A Bessel function multiplied by a bounded measurable real function that is invariant under left
translation by the Bessel subgroup is a Bessel function of the same type. -/
theorem smul_of_apply_mul_left (hW : IsBesselFunction ϱ N π W)
    {a : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℝ}
    (ha : StronglyMeasurable a) {K : ℝ} (haK : ∀ y, ‖a y‖ ≤ K)
    (haS : ∀ (s : besselS ϱ (middleGram (κ := κ) N)) y, a (s.val * y) = a y) :
    IsBesselFunction ϱ N π fun y ↦ a y • W y := by
  obtain ⟨C, hC⟩ := hW.exists_norm_le
  refine ⟨ha.smul hW.stronglyMeasurable, ⟨K * C, fun y ↦ ?_⟩, fun u hu y ↦ ?_, fun h y ↦ ?_⟩
  · rw [norm_smul]
    exact mul_le_mul (haK y) (hC y) (norm_nonneg _) ((norm_nonneg _).trans (haK y))
  · rw [haS ⟨u, besselU_le_partialUnitriangularSubgroup _ hu⟩, hW.apply_mul_of_mem_besselU u hu,
      smul_comm]
  · rw [haS ⟨_, besselH_le_besselS (splitInclusion_mem_floorFixingSubgroup N h)⟩,
      hW.apply_splitInclusion_mul, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

/-- A complex multiple of a Bessel function is a Bessel function of the same type. -/
theorem const_smul (hW : IsBesselFunction ϱ N π W) (c : ℂ) : IsBesselFunction ϱ N π (c • W) := by
  obtain ⟨C, hC⟩ := hW.exists_norm_le
  refine ⟨hW.stronglyMeasurable.const_smul c, ⟨‖c‖ * C, fun y ↦ ?_⟩, fun u hu y ↦ ?_,
    fun h y ↦ ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    gcongr
    exact hC y
  · rw [Pi.smul_apply, Pi.smul_apply, hW.apply_mul_of_mem_besselU u hu, smul_comm]
  · rw [Pi.smul_apply, Pi.smul_apply, hW.apply_splitInclusion_mul, map_smul]

/-- A Bessel function transforms by the phase {lean}`TauCeti.besselPhase n` under left
multiplication by an element {lean}`n` of the unipotent Bessel group. -/
theorem apply_smul (hW : IsBesselFunction ϱ N π W) (n : besselU ϱ (middleGram (κ := κ) N))
    (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    W (n • y) = (besselPhase n : ℂ) • W y := by
  rw [Subgroup.smul_def, coe_besselPhase]
  exact hW.apply_mul_of_mem_besselU n n.property y

/-- *The Bessel subgroup acts on a Bessel function through unitary factors.* When {lean}`N` is a
nonzero real number, every $`s \in S` has a scalar $`c` of norm one and a linear isometry $`A` with
$`W(s y) = c \cdot A(W(y))` for every $`y`: writing $`s = n \iota(h)` with $`n \in U`, they are
$`c = \psi(\sigma(n))` and $`A = \pi(h)`. -/
theorem exists_apply_mul_eq (hW : IsBesselFunction ϱ N π W) (hN : N ≠ 0) (hNs : star N = N)
    {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ A : E ≃ₗᵢ[ℂ] E, ∀ y, W (s * y) = c • A (W y) := by
  obtain ⟨n, hn, _, hh, rfl⟩ := (mem_besselS_iff_exists_mul (isHermitian_middleGram hNs)).1 hs
  obtain ⟨h, rfl⟩ := (range_splitInclusion (mul_right_injective₀ hN)).ge hh
  refine ⟨_, norm_besselAddChar (besselSimpleRootSum n), π h, fun y ↦ ?_⟩
  rw [mul_assoc, hW.apply_mul_of_mem_besselU n hn, hW.apply_splitInclusion_mul]

/-- *Norms of Bessel functions are invariant under the Bessel subgroup*: $`\|W(s y)\| = \|W(y)\|`
for $`s \in S`, when {lean}`N` is a nonzero real number. -/
theorem norm_apply_mul (hW : IsBesselFunction ϱ N π W) (hN : N ≠ 0) (hNs : star N = N)
    {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N)) (y : unitaryGroupOf (splitGram ϱ (middleGram N))) :
    ‖W (s * y)‖ = ‖W y‖ := by
  obtain ⟨c, hc, A, hA⟩ := hW.exists_apply_mul_eq hN hNs hs
  rw [hA, norm_smul, hc, one_mul, A.norm_map]

/-- *Weighted integrals of Bessel functions have norms invariant under the Bessel subgroup*: for
$`s \in S`, a measure {lean}`μ` and a weight {lean}`β` on $`G`, and $`g \in G`,
$`\left\|\int \beta(y) W(s g y)\, d\mu(y)\right\| = \left\|\int \beta(y) W(g y)\, d\mu(y)\right\|`,
when {lean}`N` is a nonzero real number. -/
theorem norm_integral_mul (hW : IsBesselFunction ϱ N π W) (hN : N ≠ 0) (hNs : star N = N)
    {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N))
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (β : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ)
    (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    ‖∫ y, β y • W (s * g * y) ∂μ‖ = ‖∫ y, β y • W (g * y) ∂μ‖ := by
  obtain ⟨c, hc, A, hA⟩ := hW.exists_apply_mul_eq hN hNs hs
  -- The scalar `c` and the isometry `A` come out of the integral.
  have h_int : ∫ y, β y • W (s * g * y) ∂μ = c • A (∫ y, β y • W (g * y) ∂μ) := by
    calc ∫ y, β y • W (s * g * y) ∂μ = ∫ y, c • A (β y • W (g * y)) ∂μ := by
          simp_rw [mul_assoc s, hA, map_smul, smul_comm (β _) c]
      _ = c • A (∫ y, β y • W (g * y) ∂μ) := by
          rw [integral_smul, ← A.coe_toContinuousLinearEquiv,
            A.toContinuousLinearEquiv.integral_comp_comm]
  rw [h_int, norm_smul, hc, one_mul, A.norm_map]

/-- *Right convolution with an integrable kernel preserves Bessel functions.* For a Bessel function
{lean}`W` of type {lean}`π` into a complex normed space {lean}`E`, a measure {lean}`μ` on
$`G = U(\operatorname{splitGram}(\varrho, \operatorname{middleGram}(N)))`, and a
{lean}`μ`-integrable kernel $`k : G \to \mathbb{C}`, the function
{lean}`fun y ↦ ∫ a, k a • W (y * a) ∂μ` is again a Bessel function of type {lean}`π`. -/
theorem integral_smul_apply_mul
    [MeasurableMul₂ (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
    (hW : IsBesselFunction ϱ N π W)
    {k : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ} (hk : Integrable k μ) :
    IsBesselFunction ϱ N π (fun y ↦ ∫ a, k a • W (y * a) ∂μ) := by
  obtain ⟨C, hC⟩ := hW.exists_norm_le
  refine ⟨stronglyMeasurable_integral_smul_apply_mul hk hW.stronglyMeasurable,
    ⟨(∫ a, ‖k a‖ ∂μ) * C, fun y ↦ norm_integral_smul_le hk (.of_forall fun a ↦ hC (y * a))⟩,
    fun n hn y ↦ ?_, fun h y ↦ ?_⟩
  · simp only [mul_assoc, hW.apply_mul_of_mem_besselU n hn, smul_comm (k _), integral_smul]
  · simp only [mul_assoc, hW.apply_splitInclusion_mul]
    rw [← (π h).coe_toContinuousLinearEquiv, ← (π h).toContinuousLinearEquiv.integral_comp_comm]
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul]

end IsBesselFunction

end TauCeti
