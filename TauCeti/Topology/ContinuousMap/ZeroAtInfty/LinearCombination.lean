/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.Analysis.Normed.Operator.RingOpNorm.Banach
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of the model space $`C_0(I, R)`

Let $`R` be a seminormed ring, $`I` a discrete index type and $`M` a complete ultrametric normed
$`R`-module with contractive scalar action. A bounded family $`e : I \to M`, that is an element of
$`\ell^\infty(I, M)`, defines a continuous linear map

the map {forward}`ZeroAtInftyContinuousMap.linearCombination` built from $`R` and $`e`, a continuous
$`R`-linear map from $`C_0(I, R)` to $`M`, $`a \mapsto \sum_i a(i) \cdot e(i)`.

The series converges because its terms tend to zero along the cofinite filter, which suffices in a
complete ultrametric group, and the ultrametric inequality bounds its sum by $`\|e\| \cdot \|a\|`.
The map sends the coordinate vector $`\operatorname{single}(i, 1)` to $`e(i)`, and over a norm-one
ring its operator norm is the supremum $`\|e\|` of the norms of the $`e(i)`. None of this needs a
pseudo-uniformiser.

Conversely, over a ring admitting a multiplicative pseudo-uniformiser
({name}`TauCeti.NormedRing.IsTate` $`R`) every continuous $`R`-linear map $`u : C_0(I, R) \to M` has
a uniform bound, so the family $`i \mapsto u(\operatorname{single}(i, 1))` is bounded and $`u` is
its linear combination map. Over a commutative such ring this gives the linear isometric equivalence

the linear isometric $`R`-equivalence {forward}`ZeroAtInftyContinuousMap.linearCombinationEquiv`
(applied to $`R` and $`M`) between $`\ell^\infty(I, M)` and the continuous $`R`-linear maps from
$`C_0(I, R)` to $`M`

for the operator norm of the scope TauCeti.RingOpNorm. Over a nontrivially normed field the norm
identity is stated for Mathlib's operator norm
({forward (full := ZeroAtInftyContinuousMap.opNorm_linearCombination)}`opNorm_linearCombination`).

This is the basic way to construct continuous linear maps out of the model spaces $`C_0(I, R)` of
nonarchimedean functional analysis, for instance from bounded lifts of the coordinate vectors.

Both the ultrametric map and its real or complex counterpart below are instances of
{forward}`ZeroAtInftyContinuousMap.linearCombinationOfSummable`, the map
$`a \mapsto \sum_i a(i) \cdot e(i)` for any family $`e` whose series converge with sums bounded by a
constant times $`\|a\|`; its application, expansion and coordinate lemmas, including uniqueness on a
discrete index ({forward}`ZeroAtInftyContinuousMap.eq_linearCombinationOfSummable_iff`), serve both
regimes.

Over $`\mathbb{R}` or $`\mathbb{C}` the terms tending to zero no longer suffice for convergence.
Instead, a family $`v` in a Banach space whose finite subsums $`\sum_{i \in s} v(i)` are uniformly
bounded, by $`C` say, gives the bounded operator $`T`, namely
{forward}`ZeroAtInftyContinuousMap.linearCombinationOfBoundedSubsums` applied to $`\mathbb{k}`, $`v`
and $`hv`, a continuous $`\mathbb{k}`-linear map from $`C_0(I, \mathbb{k})` to $`X`,
$`a \mapsto \sum_i a(i) \cdot v(i)`, of operator norm at most $`4 \cdot C`
({forward}`ZeroAtInftyContinuousMap.opNorm_linearCombinationOfBoundedSubsums_le`). The
bounded-coefficient estimates behind it are {name}`TauCeti.summable_smul_of_forall_norm_sum_le` and
{name}`TauCeti.norm_tsum_smul_le_of_forall_norm_sum_le`. Conversely, over any nontrivially normed
field $`\mathbb{k}` and in any seminormed space $`X`, the images of the unit coordinate vectors
under a continuous linear map $`u` from $`C_0(I, \mathbb{k})` to $`X` ($`\mathbb{k}`-linear) have
finite subsums of norm at most $`\|u\|`
({forward}`ZeroAtInftyContinuousMap.norm_sum_apply_single_one_le`). When $`v` is moreover a basic
sequence with basis constant at most $`B` and terms of norm at least $`\varepsilon > 0`, its linear
combination map is antilipschitz with constant $`2 \cdot B / \varepsilon`
({forward}`ZeroAtInftyContinuousMap.antilipschitzWith_linearCombinationOfBoundedSubsums`), so the
closed linear span of $`v` is isomorphic to $`c_0`.

## Main definitions

* {forward}`ZeroAtInftyContinuousMap.linearCombinationOfSummable`: the continuous linear map
  $`a \mapsto \sum_i a(i) \cdot e(i)` for a family $`e` whose series converge with linearly bounded
  sums.
* {forward}`ZeroAtInftyContinuousMap.linearCombination`: the continuous linear map
  over $`R` from $`C_0(I, R)` to $`M` attached to a bounded family in $`M`.
* {forward}`ZeroAtInftyContinuousMap.linearCombinationOfBoundedSubsums`: the bounded operator over
  $`\mathbb{k}` from $`C_0(I, \mathbb{k})` to $`X` attached to a family with bounded finite subsums
  in a real or complex Banach space.
* {forward}`ZeroAtInftyContinuousMap.linearCombinationEquiv`: over a commutative ring with a
  multiplicative pseudo-uniformiser, bounded families correspond isometrically to continuous linear
  maps.

## Main results

* {forward}`ZeroAtInftyContinuousMap.hasSum_linearCombination`: the unconditional expansion
  $`\sum_i a(i) \cdot e(i) = \operatorname{linearCombination}(R, e, a)`.
* {forward}`ZeroAtInftyContinuousMap.linearCombination_single`: the value on a coordinate vector.
* {forward}`ZeroAtInftyContinuousMap.eq_linearCombination_iff`: a continuous linear map is the
  linear combination map of a bounded family exactly when it sends each unit coordinate vector to
  the corresponding family member.
* {forward}`ZeroAtInftyContinuousMap.linearCombination_eq_tsum_mul`: for scalar-valued families, the
  pairing $`\sum_i b(i) \cdot a(i)`.
* {forward}`ZeroAtInftyContinuousMap.ringOpNorm_linearCombination`: over a norm-one ring the
  operator norm is the family supremum.
* {forward}`ZeroAtInftyContinuousMap.linearCombination_injective` and
  {forward}`ZeroAtInftyContinuousMap.linearCombination_self`: bounded families are determined by
  their linear combination maps, and over Tate scalars every continuous linear map is one.
* {forward}`ZeroAtInftyContinuousMap.eq_linearCombinationOfSummable_iff`: on a discrete index, the
  shared linear combination map is the unique continuous linear map sending each unit coordinate
  vector to the corresponding family member.
* {forward}`ZeroAtInftyContinuousMap.norm_sum_apply_single_one_le`: the images of the unit
  coordinate vectors under any continuous linear map $`u` out of $`C_0(I, \mathbb{k})` have finite
  subsums of norm at most $`\|u\|`.
* {forward}`ZeroAtInftyContinuousMap.opNorm_linearCombinationOfBoundedSubsums_le`: over
  $`\mathbb{R}` or $`\mathbb{C}`, the linear combination map of a family with finite subsums bounded
  by $`C` has operator norm at most $`4 \cdot C`.
* {forward}`ZeroAtInftyContinuousMap.antilipschitzWith_linearCombinationOfBoundedSubsums`: along a
  basic sequence with basis constant at most $`B` and terms of norm at least $`\varepsilon > 0`,
  that map is antilipschitz with constant $`2 \cdot B / \varepsilon`.

## References

* P. Schneider, _Nonarchimedean Functional Analysis_, Springer, 2002, §10.
* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS 12 (1962), 69–85.
* F. Albiac and N. J. Kalton, _Topics in Banach Space Theory_, Theorem 2.4.11 (the real
  and complex material).
* C. Bessaga and A. Pełczyński, *On bases and unconditional convergence of series in Banach
  spaces*, Studia Math. 17 (1958), 151–164.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {I R M : Type*} [TopologicalSpace I]

section Construction

open scoped TauCeti.RingOpNorm

variable [SeminormedRing R] [NormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]

/-- The ultrametric inequality bounds {lean}`∑' i, a i • e i` by $`\|e\| \cdot \|a\|` for a family
{lean}`a` vanishing at infinity and a bounded family {lean}`e`. -/
theorem norm_tsum_smul_le [IsUltrametricDist M] (a : C₀(I, R)) (e : lp (fun _ : I ↦ M) ∞) :
    ‖∑' i, a i • e i‖ ≤ ‖e‖ * ‖a‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg e) (norm_nonneg a)) fun i ↦ (norm_smul_le (a i) (e i)).trans <| by
      rw [mul_comm]
      gcongr
      exacts [lp.norm_apply_le_norm ENNReal.top_ne_zero e i, norm_coe_le_norm a i]

variable (R) in
/-- The continuous linear map {lean}`C₀(I, R) →L[R] M` sending $`a` to $`\sum_i a(i) \cdot e(i)`,
for a family {lean}`e` such that each of these series converges and their sums are bounded by a
constant times $`\|a\|`. The ultrametric {forward}`linearCombination` and the real or complex
{forward}`linearCombinationOfBoundedSubsums` are both built from it. -/
noncomputable def linearCombinationOfSummable (e : I → M)
    (he : ∀ a : C₀(I, R), Summable fun i ↦ a i • e i)
    (hC : ∃ C, ∀ a : C₀(I, R), ‖∑' i, a i • e i‖ ≤ C * ‖a‖) : C₀(I, R) →L[R] M :=
  LinearMap.mkContinuousOfExistsBound
    { toFun a := ∑' i, a i • e i
      map_add' a b := by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (he a).tsum_add (he b)
      map_smul' c a := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (he a).tsum_const_smul c }
    hC

section OfSummable

variable {e : I → M} (he : ∀ a : C₀(I, R), Summable fun i ↦ a i • e i)
  (hC : ∃ C, ∀ a : C₀(I, R), ‖∑' i, a i • e i‖ ≤ C * ‖a‖)

/-- The value of {name}`linearCombinationOfSummable` is the sum {lean}`∑' i, a i • e i`. -/
theorem linearCombinationOfSummable_apply (a : C₀(I, R)) :
    linearCombinationOfSummable R e he hC a = ∑' i, a i • e i :=
  (rfl)

/-- The series $`\sum_i a(i) \cdot e(i)` converges unconditionally to
{name}`linearCombinationOfSummable` at {lean}`a`. -/
theorem hasSum_linearCombinationOfSummable (a : C₀(I, R)) :
    HasSum (fun i ↦ a i • e i) (linearCombinationOfSummable R e he hC a) :=
  (he a).hasSum

/-- {name}`linearCombinationOfSummable` sends the coordinate vector {lean}`single i r` to
{lean}`r • e i`. -/
@[simp]
theorem linearCombinationOfSummable_single [DiscreteTopology I] [DecidableEq I] (i : I) (r : R) :
    linearCombinationOfSummable R e he hC (single i r) = r • e i := by
  rw [linearCombinationOfSummable_apply, tsum_eq_single i fun j hj ↦ by simp [single_eq_of_ne hj],
    single_eq_same]

/-- On a discrete index, {name}`linearCombinationOfSummable` is the unique continuous linear map
sending each unit coordinate vector $`\operatorname{single}(i, 1)` to $`e(i)`. -/
theorem eq_linearCombinationOfSummable_iff [DiscreteTopology I] [DecidableEq I]
    {u : C₀(I, R) →L[R] M} :
    u = linearCombinationOfSummable R e he hC ↔ ∀ i, u (single i 1) = e i :=
  ⟨by rintro rfl i; simp, fun h ↦ continuousLinearMap_ext_single_one fun i ↦ by simp [h]⟩

end OfSummable

variable [DiscreteTopology I]

/-- On a discrete index, the terms $`a i \cdot e i` of a family {lean}`a` vanishing at infinity
against a bounded family {lean}`e` tend to zero along the cofinite filter. -/
theorem tendsto_smul_cofinite (a : C₀(I, R)) (e : lp (fun _ : I ↦ M) ∞) :
    Tendsto (fun i ↦ a i • e i) cofinite (𝓝 0) := by
  refine squeeze_zero_norm (fun i ↦ (norm_smul_le (a i) (e i)).trans
    (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero e i)
      (norm_nonneg _))) ?_
  simpa using a.tendsto_cofinite.norm.mul_const ‖e‖

variable [IsUltrametricDist M] [CompleteSpace M]

/-- In a complete ultrametric module, the series {lean}`∑' i, a i • e i` is summable for every
$`a \in C_0(I, R)` and every bounded family {lean}`e`. -/
theorem summable_smul (a : C₀(I, R)) (e : lp (fun _ : I ↦ M) ∞) :
    Summable fun i ↦ a i • e i :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (a.tendsto_smul_cofinite e)

variable (R) in
/-- The *linear combination map* of a bounded family {lean}`e` in a complete ultrametric module: the
continuous linear map {lean}`C₀(I, R) →L[R] M` sending $`a` to the unconditional sum
$`\sum_i a(i) \cdot e(i)`. It sends the coordinate vector $`\operatorname{single}(i, 1)` to $`e(i)`.
-/
noncomputable def linearCombination (e : lp (fun _ : I ↦ M) ∞) : C₀(I, R) →L[R] M :=
  linearCombinationOfSummable R (fun i ↦ e i) (summable_smul · e)
    ⟨‖e‖, fun a ↦ a.norm_tsum_smul_le e⟩

/-- The value of the linear combination map is the sum {lean}`∑' i, a i • e i`. -/
theorem linearCombination_apply (e : lp (fun _ : I ↦ M) ∞) (a : C₀(I, R)) :
    linearCombination R e a = ∑' i, a i • e i :=
  linearCombinationOfSummable_apply _ _ a

/-- *Unconditional expansion*: {lean}`linearCombination R e a` is the unconditional sum of the
$`a i \cdot e i`. -/
theorem hasSum_linearCombination (e : lp (fun _ : I ↦ M) ∞) (a : C₀(I, R)) :
    HasSum (fun i ↦ a i • e i) (linearCombination R e a) :=
  hasSum_linearCombinationOfSummable _ _ a

/-- The linear combination map sends the coordinate vector {lean}`single i r` to {lean}`r • e i`. -/
@[simp]
theorem linearCombination_single [DecidableEq I] (e : lp (fun _ : I ↦ M) ∞) (i : I) (r : R) :
    linearCombination R e (single i r) = r • e i :=
  linearCombinationOfSummable_single _ _ i r

/-- The linear combination map of a bounded family is the unique continuous linear map
sending each unit coordinate vector $`\operatorname{single}(i, 1)` to $`e(i)`. -/
theorem eq_linearCombination_iff [DecidableEq I] {e : lp (fun _ : I ↦ M) ∞}
    {u : C₀(I, R) →L[R] M} : u = linearCombination R e ↔ ∀ i, u (single i 1) = e i :=
  eq_linearCombinationOfSummable_iff _ _

/-- Pairing the coordinate family {lean}`(lp.single ∞ i m : lp (fun _ : I ↦ M) ∞)` with {lean}`a`
gives {lean}`a i • m`. -/
@[simp]
theorem linearCombination_lpSingle [DecidableEq I] (i : I) (m : M) (a : C₀(I, R)) :
    linearCombination R (lp.single ∞ i m) a = a i • m := by
  rw [linearCombination_apply, tsum_eq_single i fun j hj ↦ by simp [hj], lp.single_apply_self]

/-- The linear combination map is bounded by the supremum of the family. -/
theorem norm_linearCombination_apply_le (e : lp (fun _ : I ↦ M) ∞) (a : C₀(I, R)) :
    ‖linearCombination R e a‖ ≤ ‖e‖ * ‖a‖ :=
  a.norm_tsum_smul_le e

/-- The operator norm of the linear combination map is at most the supremum of the family. -/
theorem ringOpNorm_linearCombination_le (e : lp (fun _ : I ↦ M) ∞) :
    ‖linearCombination R e‖ ≤ ‖e‖ :=
  ContinuousLinearMap.ringOpNorm_le_bound _ (norm_nonneg e) (norm_linearCombination_apply_le e)

/-- *The norm of a linear combination map*: over a norm-one ring, the operator norm of
{lean}`linearCombination R e` is the supremum {lean}`‖e‖ = ⨆ i, ‖e i‖` of the family. -/
@[simp]
theorem ringOpNorm_linearCombination [NormOneClass R] (e : lp (fun _ : I ↦ M) ∞) :
    ‖linearCombination R e‖ = ‖e‖ := by
  classical
  refine le_antisymm (ringOpNorm_linearCombination_le e)
    (lp.norm_le_of_forall_le (ContinuousLinearMap.ringOpNorm_nonneg _) fun i ↦ ?_)
  simpa using ContinuousLinearMap.le_ringOpNorm_of_exists_bound (linearCombination R e)
    ⟨‖e‖, norm_linearCombination_apply_le e⟩ (single i 1)

/-- The zero family has the zero linear combination map. -/
@[simp]
theorem linearCombination_zero : linearCombination R (0 : lp (fun _ : I ↦ M) ∞) = 0 := by
  classical
  exact continuousLinearMap_ext fun i b ↦ by simp

/-- The linear combination map is additive in the family. -/
theorem linearCombination_add (e f : lp (fun _ : I ↦ M) ∞) :
    linearCombination R (e + f) = linearCombination R e + linearCombination R f := by
  classical
  exact continuousLinearMap_ext fun i b ↦ by simp [smul_add]

/-- A bounded family is determined by its linear combination map. -/
theorem linearCombination_injective :
    Function.Injective (linearCombination R : lp (fun _ : I ↦ M) ∞ → C₀(I, R) →L[R] M) := by
  classical
  intro e f h
  ext i
  simpa using congr($h (single i (1 : R)))

end Construction

/-- Over a nontrivially normed field, the operator norm of {lean}`linearCombination K e` for
Mathlib's operator norm is the supremum of the family. -/
@[simp]
theorem opNorm_linearCombination [DiscreteTopology I] {K : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup M] [NormedSpace K M] [IsUltrametricDist M] [CompleteSpace M]
    (e : lp (fun _ : I ↦ M) ∞) :
    ‖linearCombination K e‖ = ‖e‖ :=
  (ContinuousLinearMap.ringOpNorm_eq_opNorm _).symm.trans (ringOpNorm_linearCombination e)

section Tate

open scoped TauCeti.RingOpNorm

variable [DiscreteTopology I] [SeminormedRing R] [TauCeti.NormedRing.IsTate R]
  [NormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]

/-- Over Tate scalars, the values of a continuous linear map {lean}`u` out of $`C_0(I, R)` at the
unit coordinate vectors form a bounded family, bounded by the operator norm of {lean}`u`. -/
theorem memℓp_infty_apply_single [DecidableEq I] (u : C₀(I, R) →L[R] M) :
    Memℓp (fun i ↦ u (single i 1)) ∞ :=
  memℓp_infty ⟨‖u‖, by
    rintro _ ⟨i, rfl⟩
    simpa using ContinuousLinearMap.le_ringOpNorm u (single i 1)⟩

variable [IsUltrametricDist M] [CompleteSpace M]

/-- *Every continuous linear map out of $`C_0(I, R)` is a linear combination map* over Tate
scalars: {lean}`u` is the linear combination map of its values at the unit coordinate vectors. -/
theorem linearCombination_self [DecidableEq I] (u : C₀(I, R) →L[R] M) :
    linearCombination R ⟨fun i ↦ u (single i 1), memℓp_infty_apply_single u⟩ = u :=
  continuousLinearMap_ext fun i b ↦ by
    rw [linearCombination_single]
    change b • u (single i 1) = _
    rw [← map_smul, smul_single_one]

/-- Over Tate scalars, every continuous linear map out of $`C_0(I, R)` is the linear combination map
of a bounded family. -/
theorem linearCombination_surjective :
    Function.Surjective (linearCombination R : lp (fun _ : I ↦ M) ∞ → C₀(I, R) →L[R] M) := by
  classical
  exact fun u ↦ ⟨_, linearCombination_self u⟩

end Tate

section SMul

variable [DiscreteTopology I] [NormedCommRing R] [NormedAddCommGroup M] [Module R M]
  [IsBoundedSMul R M] [IsUltrametricDist M] [CompleteSpace M]

/-- Over a commutative ring, the linear combination map is linear in the family. -/
theorem linearCombination_smul (c : R) (e : lp (fun _ : I ↦ M) ∞) :
    linearCombination R (c • e) = c • linearCombination R e := by
  classical
  exact continuousLinearMap_ext fun i b ↦ by simp [smul_comm b c]

end SMul

section Pairing

variable [DiscreteTopology I] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- *The pairing* of a bounded family {lean}`b` with $`a \in C_0(I, R)` is the convergent sum
{lean}`∑' i, b i * a i`. -/
theorem linearCombination_eq_tsum_mul (b : lp (fun _ : I ↦ R) ∞) (a : C₀(I, R)) :
    linearCombination R b a = ∑' i, b i * a i := by
  simp_rw [linearCombination_apply, smul_eq_mul, mul_comm]

end Pairing

section CommRing

open scoped TauCeti.RingOpNorm

variable [DiscreteTopology I] [NormedCommRing R] [TauCeti.NormedRing.IsTate R]
  [NormedAddCommGroup M] [Module R M] [IsBoundedSMul R M] [IsUltrametricDist M] [CompleteSpace M]
  [DecidableEq I]

variable (R M) in
/-- *The universal property of $`C_0(I, R)`.* Over a commutative ring admitting a multiplicative
pseudo-uniformiser, bounded families $`I \to M` in a complete ultrametric module correspond to
continuous linear maps {lean}`C₀(I, R) →L[R] M`, isometrically for the sup norm and the operator
norm. A family $`e` is sent to its linear combination map $`a \mapsto \sum_i a(i) \cdot e(i)`, and a
map $`u` to its values $`u(\operatorname{single}(i, 1))` at the unit coordinate vectors. -/
noncomputable def linearCombinationEquiv : lp (fun _ : I ↦ M) ∞ ≃ₗᵢ[R] (C₀(I, R) →L[R] M) where
  toFun := linearCombination R
  invFun u := ⟨fun i ↦ u (single i 1), memℓp_infty_apply_single u⟩
  left_inv e := lp.ext <| funext fun i ↦ by simp
  right_inv := linearCombination_self
  map_add' := linearCombination_add
  map_smul' := linearCombination_smul
  norm_map' := ringOpNorm_linearCombination

/-- The universal property sends a bounded family to its linear combination map. -/
@[simp]
theorem linearCombinationEquiv_apply (e : lp (fun _ : I ↦ M) ∞) :
    linearCombinationEquiv R M e = linearCombination R e :=
  (rfl)

/-- The inverse of the universal property evaluates a map at the unit coordinate vectors. -/
@[simp]
theorem linearCombinationEquiv_symm_apply (u : C₀(I, R) →L[R] M) (i : I) :
    (linearCombinationEquiv R M).symm u i = u (single i 1) :=
  (rfl)

end CommRing

section SingleSubsums

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [DiscreteTopology I]

/-- The images $`u(\operatorname{single}(i, 1))` of the unit coordinate vectors under a continuous
linear map {lean}`u : C₀(I, 𝕜) →L[𝕜] X` have finite subsums of norm at most $`\|u\|`. -/
theorem norm_sum_apply_single_one_le [DecidableEq I] (u : C₀(I, 𝕜) →L[𝕜] X) (s : Finset I) :
    ‖∑ i ∈ s, u (single i 1)‖ ≤ ‖u‖ := by
  rw [← map_sum]
  refine (u.le_of_opNorm_le_of_le le_rfl ?_).trans_eq (mul_one _)
  rw [← coe_nnNorm, ← NNReal.coe_one, NNReal.coe_le_coe, nnnorm_sum_single]
  exact Finset.sup_le fun _ _ ↦ nnNorm_one.le

end SingleSubsums

section BoundedSubsums

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [DiscreteTopology I]
variable [CompleteSpace X]

variable (𝕜) in
/-- The *linear combination map* of a family {lean}`v` with bounded finite subsums in a real or
complex Banach space: the bounded operator {lean}`C₀(I, 𝕜) →L[𝕜] X` sending $`a` to
$`\sum_i a(i) \cdot v(i)`. It is the real or complex counterpart of the ultrametric
{name}`linearCombination`, on whose construction and API it is modelled; both are instances of
{name}`linearCombinationOfSummable`. -/
noncomputable def linearCombinationOfBoundedSubsums (v : I → X)
    (hv : ∃ C, ∀ s : Finset I, ‖∑ i ∈ s, v i‖ ≤ C) : C₀(I, 𝕜) →L[𝕜] X :=
  linearCombinationOfSummable 𝕜 v
    (fun a ↦ TauCeti.summable_smul_of_forall_norm_sum_le hv.choose_spec a.tendsto_cofinite)
    ⟨4 * hv.choose, fun a ↦ TauCeti.norm_tsum_smul_le_of_forall_norm_sum_le hv.choose_spec
      (norm_nonneg a) (norm_coe_le_norm a)⟩

variable {v : I → X} (hv : ∃ C, ∀ s : Finset I, ‖∑ i ∈ s, v i‖ ≤ C)

/-- The linear combination map at {lean}`a` is the sum {lean}`∑' i, a i • v i`. -/
theorem linearCombinationOfBoundedSubsums_apply (a : C₀(I, 𝕜)) :
    linearCombinationOfBoundedSubsums 𝕜 v hv a = ∑' i, a i • v i :=
  linearCombinationOfSummable_apply _ _ a

/-- The series $`\sum_i a(i) \cdot v(i)` converges unconditionally to the linear combination map at
{lean}`a`. -/
theorem hasSum_linearCombinationOfBoundedSubsums (a : C₀(I, 𝕜)) :
    HasSum (fun i ↦ a i • v i) (linearCombinationOfBoundedSubsums 𝕜 v hv a) :=
  hasSum_linearCombinationOfSummable _ _ a

/-- The linear combination map sends the coordinate vector {lean}`single i r` to {lean}`r • v i`. -/
@[simp]
theorem linearCombinationOfBoundedSubsums_single [DecidableEq I] (i : I) (r : 𝕜) :
    linearCombinationOfBoundedSubsums 𝕜 v hv (single i r) = r • v i :=
  linearCombinationOfSummable_single _ _ i r

/-- The linear combination map of a family with bounded finite subsums is the unique continuous
linear map sending each unit coordinate vector $`\operatorname{single}(i, 1)` to $`v(i)`. -/
theorem eq_linearCombinationOfBoundedSubsums_iff [DecidableEq I] {u : C₀(I, 𝕜) →L[𝕜] X} :
    u = linearCombinationOfBoundedSubsums 𝕜 v hv ↔ ∀ i, u (single i 1) = v i :=
  eq_linearCombinationOfSummable_iff _ _

/-- The linear combination map has operator norm at most $`4 \cdot C` when the finite subsums of
{lean}`v` have norm at most {lean}`C`. -/
theorem opNorm_linearCombinationOfBoundedSubsums_le {C : ℝ}
    (hC : ∀ s : Finset I, ‖∑ i ∈ s, v i‖ ≤ C) :
    ‖linearCombinationOfBoundedSubsums 𝕜 v hv‖ ≤ 4 * C := by
  have hC0 : 0 ≤ C := by simpa using hC ∅
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
    TauCeti.norm_tsum_smul_le_of_forall_norm_sum_le hC (norm_nonneg a) (norm_coe_le_norm a)

/-- Let {lean}`v` be a sequence with bounded finite subsums in a real or complex Banach space. If
{lean}`v` is moreover a basic sequence with basis constant at most {lean}`B` whose terms have norm
at least $`\varepsilon > 0`, then its linear combination map {lean}`C₀(ℕ, 𝕜) →L[𝕜] X` is bounded
below: it is antilipschitz with constant $`2 \cdot B / \varepsilon`, so the closed linear span of
{lean}`v` is isomorphic to $`c_0`. -/
theorem antilipschitzWith_linearCombinationOfBoundedSubsums {v : ℕ → X}
    (hv : ∃ C, ∀ s : Finset ℕ, ‖∑ i ∈ s, v i‖ ≤ C) {ε B : ℝ} (hε : 0 < ε)
    (hvε : ∀ j, ε ≤ ‖v j‖) (hbasic : ∀ (a : ℕ → 𝕜) {m n : ℕ}, m ≤ n →
      ‖∑ i ∈ Finset.range m, a i • v i‖ ≤ B * ‖∑ i ∈ Finset.range n, a i • v i‖) :
    AntilipschitzWith (2 * B / ε).toNNReal (linearCombinationOfBoundedSubsums 𝕜 v hv) := by
  set T := linearCombinationOfBoundedSubsums 𝕜 v hv
  -- Each coefficient is controlled by the later partial sums, and these converge to `T a`.
  have hcoef (a : C₀(ℕ, 𝕜)) (m : ℕ) : ‖a m‖ * ε ≤ 2 * B * ‖T a‖ := by
    have hlim := (hasSum_linearCombinationOfBoundedSubsums hv a).tendsto_sum_nat.norm
    refine ge_of_tendsto (hlim.const_mul (2 * B)) (eventually_atTop.2 ⟨m + 1, fun n hn ↦ ?_⟩)
    calc ‖a m‖ * ε ≤ ‖a m • v m‖ := by rw [norm_smul]; gcongr; exact hvε m
      _ ≤ 2 * B * ‖∑ i ∈ Finset.range n, a i • v i‖ :=
          TauCeti.norm_smul_le_two_mul_mul_norm_sum_range (hbasic a) (by omega)
  refine T.antilipschitz_of_bound fun a ↦ (norm_le (by positivity)).2 fun m ↦ ?_
  calc ‖a m‖ ≤ 2 * B / ε * ‖T a‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        exact hcoef a m
    _ ≤ (2 * B / ε).toNNReal * ‖T a‖ := by gcongr; exact Real.le_coe_toNNReal _

end BoundedSubsums

end ZeroAtInftyContinuousMap
