/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Normed.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about bounded operators

A bounded semilinear map with a value of nonzero seminorm has an isometric scalar homomorphism
({forward}`LinearMap.ringHomIsometric_of_bound`). A semilinear map into a normed space with bounded
values vanishes ({forward}`LinearMap.eq_zero_of_forall_norm_apply_le`). For continuous semilinear
maps from a seminormed space to a normed space, zero operator norm forces the map to vanish. The
corresponding normed group structure is available as an explicit construction, including for strong
duals of seminormed spaces. Every right scalar-multiplication map
$`\operatorname{toSpanSingleton}(R, e)` under a bounded scalar action of a seminormed ring
({forward}`ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le`) admits a uniform linear norm
bound.

The squared norm lost under a continuous semilinear map is bounded below by
$`(1 - \|L\|^2) \cdot \|x\|^2` ({forward}`ContinuousLinearMap.one_sub_opNorm_sq_mul_norm_sq_le`).

This file also records a shared uniform-bound lemma for continuous semilinear maps between
seminormed spaces, with respect to an isometric scalar homomorphism. It lets an evaluation
$`T(i)(g(i))` pass to the limit when the operators $`T(i)` are eventually uniformly bounded, their
values at the limiting argument converge, and the arguments $`g(i)` converge. In particular, it
supplies the common continuity step for
{name (scope := "TauCeti.Analysis.Semigroups.GrowthBound")}`StronglyContinuousSemigroup.tendsto_realOperator_apply`
and
{name (scope := "TauCeti.Analysis.Semigroups.Group.Basic")}`StronglyContinuousGroup.tendsto_apply`.
It holds more generally for additive maps with a uniform pointwise bound
$`\|T(i)(x)\| \le C \cdot \|x\|` ({forward}`AddMonoidHomClass.tendsto_apply_of_eventually_bound`).
Consequently a strongly continuous family of such maps $`T(a)` sends a continuous function $`f` to
the continuous function $`a \mapsto T(a)(f(a))`
({forward}`AddMonoidHomClass.continuousOn_apply_of_bound`,
{forward}`AddMonoidHomClass.continuous_apply_of_bound`). The error of a Newton-type step through an
additive map $`D` obeys $`\|D (x + s - z)\| \le \|v + D s\| + \|v - D (x - z)\|` for every $`v`
({forward}`AddMonoidHomClass.norm_apply_add_sub_le`). Continuous semilinear maps over an isometric
scalar homomorphism whose operator norms tend to zero eventually map any bounded set into any
neighbourhood of $`0` ({forward}`Filter.Tendsto.eventually_clm_mapsTo_of_opNorm_tendsto_zero`), and
they tend to $`T_0` in operator norm when $`\|T i - T_0\|` is eventually bounded by a function
tending to zero ({forward}`ContinuousLinearMap.tendsto_of_norm_sub_le`).

A left inverse $`S` of $`T` modulo an error term gives the estimate
$`\|x\| \le \|S\| \|T x\| + \|(S \circ T - 1) x\|`
({forward}`ContinuousLinearMap.norm_le_opNorm_mul_norm_add_norm_comp_sub_one`). For a real
endomorphism $`T` with $`\|T\| \le M`, $`\|a v + b T(v)\|^2 \le (1 + M^2) (a^2 + b^2) \|v\|^2`
({forward}`ContinuousLinearMap.norm_smul_add_smul_apply_sq_le`), and over $`\mathbb{R}` or
$`\mathbb{C}` an endomorphism $`B` with $`\|B\| \le 1` satisfies
$`\|v \cdot B(f) + \operatorname{conj}(v) \cdot f\| \le 2 \|v\| \|f\|`
({forward}`ContinuousLinearMap.norm_smul_apply_add_conj_smul_le`). A real operator $`L` satisfies
$`\|L(\|x\|^{-1} \cdot x)\| \le \|L\|` ({forward}`ContinuousLinearMap.norm_apply_inv_norm_smul_le`).
The difference of two compositions obeys the three-term estimate
$`\|A' \circ B' - A \circ B\| \le \|A' - A\| \|B' - B\| + \|A' - A\| \|B\| + \|A\| \|B' - B\|`
({forward}`ContinuousLinearMap.enorm_comp_sub_comp_le` in extended norms,
{forward}`ContinuousLinearMap.norm_comp_sub_comp_le` in operator norms). The conjugates
$`G \circ K \circ M` and $`G' \circ K' \circ M'`, with $`G` a left inverse of $`M` and $`G'` a right
inverse of $`M'`, differ by at most a combination of $`\|K - K'\|` and $`\|M - M'\|`
({forward}`ContinuousLinearMap.norm_comp_comp_sub_comp_comp_le`), using the triple-composition bound
{forward}`ContinuousLinearMap.opNorm_comp_comp_le`, which also bounds the difference of two inverses
through the resolvent identity, $`\|f^{-1} - g^{-1}\| \le \|f^{-1}\| \|g - f\| \|g^{-1}\|`
({forward}`ContinuousLinearMap.IsInvertible.norm_inverse_sub_inverse_le`). Precomposition by an
operator $`T`, as a map between spaces of operators, has norm at most $`\|T\|`
({forward}`ContinuousLinearMap.norm_precomp_le`). A finite combination
$`\sum_{i \in s} c(i) \cdot L(i)` of operators with $`\|c i\| \le M i` has norm at most
$`\sum_{i \in s} M(i) \cdot \|L(i)\|` ({forward}`ContinuousLinearMap.norm_sum_smul_le`).

Finally, an operator bounded below is injective
({forward}`ContinuousLinearMap.injective_of_forall_norm_le`), so a lower bound
$`\alpha \|x\| \le \|f x\|` with $`0 < \alpha` gives a trivial kernel
({forward}`ContinuousLinearMap.ker_eq_bot_of_forall_mul_norm_le`), its lower and upper bounds
satisfy $`1 \le \|f\| M` on a nontrivial space
({forward}`ContinuousLinearMap.one_le_opNorm_mul_of_forall_norm_le`), it stays nonzero under a
sufficiently small perturbation
({forward}`ContinuousLinearMap.apply_add_ne_zero_of_forall_norm_le`), and it is invertible if it is
also surjective ({forward}`ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le`), with
inverse bounded by the same constant
({forward}`ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le`). Conversely, an invertible
operator $`A : E \to L F` satisfies $`\|x\| \le \|A^{-1}\| \|A(x)\|`, where $`A^{-1}` is
{name}`ContinuousLinearMap.inverse` of $`A`
({forward}`ContinuousLinearMap.IsInvertible.norm_le_norm_inverse_mul_norm`); an invertible operator
$`A` on a normed space cancels against its inverse
({forward}`ContinuousLinearMap.ringInverse_apply_apply`,
{forward}`ContinuousLinearMap.apply_ringInverse_apply`), and conversely a lower bound
$`\|x\| \le M \|A x\|` bounds the norm of the inverse by $`M`
({forward}`ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le`). An operator bounded below is
invertible if a sufficiently nearby operator is invertible
({forward}`ContinuousLinearMap.isUnit_of_forall_mul_norm_le_of_norm_sub_lt`). On a Banach space, an
operator bounded below with dense range is bijective
({forward}`ContinuousLinearMap.bijective_of_denseRange_of_norm_le`), and for $`\|A\| < 1` the
Neumann series solves $`v + A(x) = x` with $`\|x\| \le \|v\| / (1 - \|A\|)`
({forward}`ContinuousLinearMap.exists_add_apply_eq_of_norm_lt_one`). A family of operators
continuous at a point and invertible there changes the size of a function near that point only up to
constant factors ({forward}`TauCeti.isTheta_clm_apply_of_isUnit`), and a family continuous and
invertible on a compact set does so uniformly there
({forward}`TauCeti.exists_norm_clm_apply_le_and_norm_le_of_isUnit`).

For a sequence $`A` of continuous semilinear maps over a common isometric scalar homomorphism and a
sequence $`v` of vectors, the weighted norm of the finite Cauchy product
$`\sum_{k=0}^{n} A(n - k)(v(k))` is bounded termwise by the Cauchy product of the
weighted norms $`\|A(m)\| \cdot r^m` and $`\|v(k)\| \cdot r^k` for $`0 \le r`
({forward}`TauCeti.norm_sum_range_clm_apply_mul_pow_le`).

The sum $`a \cdot L v + b \cdot M w` is bounded using separate bounds on both coefficients,
both operators and both vectors ({forward}`ContinuousLinearMap.norm_smul_apply_add_smul_apply_le`).

Over $`\mathbb{R}` or $`\mathbb{C}`, two-sided norm bounds $`1 - \delta < \|T v\| < 1 + \delta` on a
$`\delta`-net of the unit sphere extend to bounds
$`(1 - 3 \delta) \|v\| \le \|T v\| \le (1 + 3 \delta) \|v\|` on the whole space
({forward}`ContinuousLinearMap.norm_apply_bounds_of_net`). Over a normed $`\mathbb{R}`-algebra the
operator norm is homogeneous for integer multiples
({forward}`ContinuousLinearMap.normSMulClass_int`), and an operator sending the ball
$`\operatorname{ball}(0, r)`, $`r > 0`, into $`\operatorname{ball}(0, s)` has operator norm at most
$`s / r` ({forward}`ContinuousLinearMap.opNorm_le_of_mapsTo_ball`), so at most one when it maps
$`\operatorname{ball}(0, r)` into itself
({forward}`ContinuousLinearMap.opNorm_le_one_of_mapsTo_ball`). Conversely, a continuous semilinear
map of operator norm at most $`\kappa` maps $`\operatorname{ball}(y, r / \kappa)` into
$`\operatorname{ball}(L(y), r)` ({forward}`ContinuousLinearMap.mapsTo_ball_div_of_opNorm_le`).

If $`J \cdot J = -1` for a continuous linear operator $`J` on a normed space over any nontrivially
normed field, then the block-diagonal operator $`\operatorname{diag}(J, J)` on $`V \times V` also
squares to $`-1` ({forward}`TauCeti.prodMap_mul_self_eq_neg_one`), and $`a + J(b) = y` holds exactly
when $`b - J(a) = -J(y)` ({forward}`ContinuousLinearMap.add_apply_eq_iff_sub_apply_eq_neg_apply`).

A first-order estimate for continuous semilinear maps $`B, B' : F \to_{SL[\sigma]} E` over the
same isometric scalar homomorphism $`\sigma`: if $`B` sends $`y` to $`v`, with $`\|B\| \le K`,
and $`u` is within $`\varepsilon' \|v\|` of $`y`, where $`0 \le \varepsilon'` and
$`K \varepsilon' \le 1 / 2`, then any $`B'` close to $`B` sends $`u` close to $`v`
({forward}`ContinuousLinearMap.norm_sub_apply_le_of_apply_eq`). If a perturbation
$`(\Delta A, \Delta b)` makes $`y` an exact solution, $`(A + \Delta A)(y) = b + \Delta b`, then the
residual satisfies $`\|b - A(y)\| \le \|\Delta A\| \|y\| + \|\Delta b\|`
({forward}`ContinuousLinearMap.norm_sub_apply_le_of_add_apply_eq`).

If $`a_0 \|w\|^2 \le g(w)` and $`\|S\| \le m`, then $`\|p\|^2 + \|q\|^2 + \|v\|^2` is bounded by
$`(2 + 2 m^2) / a_0 \cdot (g(p) + g(q - S(v)) + g(v))`, comparing an energy density with a perturbed
middle term to the squared norms ({forward}`TauCeti.norm_sq_add_norm_sq_add_norm_sq_le`).

For a continuous linear map $`c` valued in a normed algebra $`\mathbb{k}'` over the scalars and a
vector $`f` of a normed $`\mathbb{k}'`-space, the rank-one map {name}`ContinuousLinearMap.smulRight`
applied to $`c` and $`f`, $`x \mapsto c(x) \cdot f` has norm at most $`\|c\| \|f\|`
({forward}`ContinuousLinearMap.norm_smulRight_le`). Mathlib's
{name}`ContinuousLinearMap.norm_smulRight_apply` is the equality for scalar-valued $`c`; the
inequality applies for instance to the real-linear maps $`z \mapsto z \cdot f` from $`\mathbb{C}`
into a complex normed space ({name}`ContinuousLinearMap.smulRight` of the real-linear identity
{name}`ContinuousLinearMap.id` of $`\mathbb{C}` and $`f`), which have norm at most $`\|f\|`
({forward}`ContinuousLinearMap.norm_id_smulRight_le`).

A *metric quotient map*, an operator $`q` with $`\|q\| \le 1` lifting every vector of norm less than
$`r` to a vector of norm less than $`r`, maps each open ball about $`0` onto the open ball of the
same radius ({forward}`ContinuousLinearMap.image_ball_eq_ball`). On a function supported in
$`\operatorname{closedBall}(0, t)`, scalar multiplication by the values of a continuous semilinear
map $`L` costs at most $`t \cdot \|L\|`
({forward}`ContinuousLinearMap.norm_apply_smul_le_of_support_subset_closedBall`).

The identity operator $`1` has operator norm at most one on every seminormed space
({forward}`ContinuousLinearMap.norm_one_le`), and the affine map $`z \mapsto A z + v` given by a
continuous semilinear map $`A` is $`\|A\|_+`-Lipschitz
({forward}`ContinuousLinearMap.lipschitzWith_add_const`). Bounded linear endomorphisms of a
seminormed space act continuously on it ({forward}`ContinuousLinearMap.instContinuousSMul`).
-/

public section

open scoped Topology
open Filter

/-- A bounded semilinear map with a value of nonzero seminorm forces its scalar homomorphism
to be isometric. No continuity or density of scalar norms is required. -/
theorem LinearMap.ringHomIsometric_of_bound
    {𝕜 𝕜₂ E F : Type*} [NormedField 𝕜] [NormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] {σ₁₂ : 𝕜 →+* 𝕜₂}
    (f : E →ₛₗ[σ₁₂] F) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C * ‖x‖) {y : E}
    (hy : ‖f y‖ ≠ 0) : RingHomIsometric σ₁₂ := by
  have hfy : 0 < ‖f y‖ := (norm_nonneg _).lt_of_ne' hy
  have hle (c : 𝕜) : ‖σ₁₂ c‖ ≤ ‖c‖ := by
    by_contra! hlt
    have hc : 0 < ‖c‖ := norm_pos_iff.2 (by rintro rfl; simp at hlt)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C * ‖y‖ / ‖f y‖) ((one_lt_div hc).2 hlt)
    rw [div_pow, div_lt_div_iff₀ hfy (pow_pos hc n)] at hn
    have := hC (c ^ n • y)
    rw [map_smulₛₗ, norm_smul, norm_smul, map_pow, norm_pow, norm_pow] at this
    linarith
  exact ⟨fun {c} ↦ by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have := hle c⁻¹
    rw [map_inv₀, norm_inv, norm_inv] at this
    exact (hle c).antisymm ((inv_le_inv₀ (norm_pos_iff.2 ((map_ne_zero σ₁₂).2 hc))
      (norm_pos_iff.2 hc)).1 this)⟩

namespace LinearMap

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜₂] [AddCommGroup E]
  [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- A semilinear map with bounded values is zero: scaling a vector with nonzero image by a scalar
of large norm makes its image arbitrarily large. -/
theorem eq_zero_of_forall_norm_apply_le {f : E →ₛₗ[σ] F} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    f = 0 := by
  ext x
  by_contra hx
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 hx
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (C / ‖f x‖)
  have := h (c • x)
  rw [map_smulₛₗ, norm_smul, RingHomIsometric.norm_map] at this
  exact ((le_div_iff₀ hpos).2 this).not_gt hc

end LinearMap

namespace AddMonoidHomClass

variable {G X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [FunLike G X Y]
  [AddMonoidHomClass G X Y]

/-- If the additive maps $`T(i)` are eventually bounded by $`\|T(i)(x)\| \le C \cdot \|x\|`,
$`T(i)(z)` tends to {lean}`w`, and $`g(i)` tends to {lean}`z`, then the moving evaluations
$`T(i)(g(i))` tend to {lean}`w`.
-/
theorem tendsto_apply_of_eventually_bound {ι : Type*} {l : Filter ι} {T : ι → G} {C : ℝ}
    {g : ι → X} {z : X} {w : Y} (hT : ∀ᶠ i in l, ∀ x, ‖T i x‖ ≤ C * ‖x‖)
    (hz : Tendsto (fun i => T i z) l (𝓝 w)) (hg : Tendsto g l (𝓝 z)) :
    Tendsto (fun i => T i (g i)) l (𝓝 w) := by
  have hmove : Tendsto (fun i => T i (g i - z)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => C * ‖g i - z‖) ?_ ?_
    · filter_upwards [hT] with i hi
      exact hi _
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul C
  simpa only [map_sub, sub_add_cancel, zero_add] using hmove.add hz

/-- A family of additive maps $`T(a)` that is strongly continuous on {lean}`s` and bounded there by
$`\|T(a)(x)\| \le C \cdot \|x\|` sends a function continuous on {lean}`s` to a function continuous
on {lean}`s`: $`a \mapsto T(a)(f(a))`. -/
theorem continuousOn_apply_of_bound {α : Type*} [TopologicalSpace α] {T : α → G} {f : α → X}
    {s : Set α} {C : ℝ} (hT : ∀ x, ContinuousOn (fun a => T a x) s)
    (hC : ∀ a ∈ s, ∀ x, ‖T a x‖ ≤ C * ‖x‖) (hf : ContinuousOn f s) :
    ContinuousOn (fun a => T a (f a)) s :=
  fun a ha => tendsto_apply_of_eventually_bound (eventually_mem_nhdsWithin.mono hC)
    (hT (f a) a ha) (hf a ha)

/-- A strongly continuous family of additive maps $`T(a)` with a uniform bound
$`\|T(a)(x)\| \le C \cdot \|x\|` sends a continuous function {lean}`f` to the continuous function
$`a \mapsto T(a)(f(a))`. -/
theorem continuous_apply_of_bound {α : Type*} [TopologicalSpace α] {T : α → G} {f : α → X}
    {C : ℝ} (hT : ∀ x, Continuous fun a => T a x) (hC : ∀ a x, ‖T a x‖ ≤ C * ‖x‖)
    (hf : Continuous f) : Continuous fun a => T a (f a) :=
  continuousOn_univ.1 <| continuousOn_apply_of_bound (fun x => (hT x).continuousOn)
    (fun a _ => hC a) hf.continuousOn

/-- The error of a Newton-type step through an additive map {lean}`D`: for every {lean}`v`,
{lean}`‖D (x + s - z)‖ ≤ ‖v + D s‖ + ‖v - D (x - z)‖`. -/
theorem norm_apply_add_sub_le (D : G) (v : Y) (x s z : X) :
    ‖D (x + s - z)‖ ≤ ‖v + D s‖ + ‖v - D (x - z)‖ := by
  have h : D (x + s - z) = (v + D s) - (v - D (x - z)) := by
    simp only [map_sub, map_add]
    abel
  rw [h]
  exact norm_sub_le _ _

end AddMonoidHomClass

namespace ContinuousLinearMap

/-- The extended operator norm is continuous for the operator topology. This instance also
fixes the standard extended norm when forming integrability statements for iterated operators. -/
noncomputable instance instContinuousENorm {𝕜 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] : ContinuousENorm (E →SL[σ] F) :=
  (@SeminormedAddGroup.toESeminormedAddMonoid (E →SL[σ] F) inferInstance).toContinuousENorm

/-- The squared norm decrease under an operator is bounded below in terms of its operator norm. -/
theorem one_sub_opNorm_sq_mul_norm_sq_le {𝕜 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] (L : E →SL[σ] F) (x : E) :
    (1 - ‖L‖ ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖L x‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
  nlinarith [mul_pow ‖L‖ ‖x‖ 2]

section Semilinear

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- An operator from a seminormed space to a normed space has zero norm exactly when it is zero.
This generalizes {name}`opNorm_zero_iff` to seminormed sources. -/
@[simp]
theorem opNorm_zero_iff' (f : E →SL[σ] F) : ‖f‖ = 0 ↔ f = 0 := by
  constructor
  · intro hf
    ext x
    exact norm_le_zero_iff.mp (by simpa only [hf, zero_mul] using f.le_opNorm x)
  · rintro rfl
    exact norm_zero

/-- The nonnegative operator norm vanishes exactly at zero, even for a seminormed source. -/
@[simp]
theorem opNNNorm_eq_zero_iff (f : E →SL[σ] F) : ‖f‖₊ = 0 ↔ f = 0 := by
  simpa only [← NNReal.coe_eq_zero, coe_nnNorm] using f.opNorm_zero_iff'

/-- The extended operator norm vanishes exactly at zero, even for a seminormed source. -/
@[simp]
theorem opENorm_eq_zero_iff (f : E →SL[σ] F) : ‖f‖ₑ = 0 ↔ f = 0 := by
  simpa only [eNorm_eq_nnNorm, ENNReal.coe_eq_zero] using f.opNNNorm_eq_zero_iff

/-- Continuous semilinear maps from a seminormed space to a normed space form a normed group
for the operator norm. Use this construction locally when the source is only seminormed. -/
noncomputable abbrev normedAddCommGroup : NormedAddCommGroup (E →SL[σ] F) :=
  .ofSeparation fun f ↦ f.opNorm_zero_iff'.mp

end Semilinear

/-- The affine map $`z \mapsto A z + v` given by a continuous semilinear map {lean}`A` between
seminormed spaces is Lipschitz with constant {lean}`‖A‖₊`. -/
theorem lipschitzWith_add_const {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]
    (A : E →SL[σ] F) (v : F) : LipschitzWith ‖A‖₊ fun z ↦ A z + v := by
  simpa using A.lipschitzWith.add (LipschitzWith.const v)

/-- Right scalar multiplication $`r \mapsto r \cdot e` by $`e : E` under a bounded scalar action of
a seminormed ring {lean}`R` is uniformly bounded. -/
theorem exists_norm_toSpanSingleton_apply_le (R : Type*) {E : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] (e : E) :
    ∃ C, ∀ r : R, ‖toSpanSingleton R e r‖ ≤ C * ‖r‖ :=
  ⟨‖e‖, fun r ↦ by simpa only [toSpanSingleton_apply, mul_comm ‖e‖] using norm_smul_le r e⟩

/-- Applying $`a + b T`, for a real endomorphism {lean}`T` with $`\|T\| \le M`, scales the norm
squared by at most $`(1 + M^2) (a^2 + b^2)`. -/
theorem norm_smul_add_smul_apply_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {M : ℝ} (hM : ‖T‖ ≤ M) (a b : ℝ) (v : E) :
    ‖a • v + b • T v‖ ^ 2 ≤ (1 + M ^ 2) * (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by
  have hTv : ‖T v‖ ≤ M * ‖v‖ := T.le_of_opNorm_le hM v
  calc ‖a • v + b • T v‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖v‖ ^ 2 + ‖T v‖ ^ 2) :=
        TauCeti.norm_smul_add_smul_sq_le a b v (T v)
    _ ≤ (a ^ 2 + b ^ 2) * (‖v‖ ^ 2 + (M * ‖v‖) ^ 2) := by gcongr
    _ = (1 + M ^ 2) * (a ^ 2 + b ^ 2) * ‖v‖ ^ 2 := by ring

/-- For an endomorphism {lean}`B` of norm at most one over $`\mathbb{R}` or $`\mathbb{C}`,
$`\|v \cdot B(f) + \operatorname{conj}(v) \cdot f\|` is at most $`2 \|v\| \|f\|`. -/
theorem norm_smul_apply_add_conj_smul_le {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {B : E →L[𝕜] E} (hB : ‖B‖ ≤ 1) (v : 𝕜) (f : E) :
    ‖v • B f + (starRingEnd 𝕜) v • f‖ ≤ 2 * ‖v‖ * ‖f‖ := by
  have hB' : ‖B f‖ ≤ ‖f‖ := (B.le_of_opNorm_le hB f).trans (one_mul _).le
  calc ‖v • B f + (starRingEnd 𝕜) v • f‖ ≤ ‖v‖ * ‖B f‖ + ‖v‖ * ‖f‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, RCLike.norm_conj]
    _ ≤ 2 * ‖v‖ * ‖f‖ := by nlinarith [norm_nonneg v]

/-- A real operator applied to the normalized vector {lean}`‖x‖⁻¹ • x` has norm at most its operator
norm. -/
theorem norm_apply_inv_norm_smul_le {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    ‖L (‖x‖⁻¹ • x)‖ ≤ ‖L‖ :=
  (L.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (TauCeti.norm_inv_norm_smul_le_one x))

section SemilinearFamily

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] {ι : Type*} {l : Filter ι} {T : ι → E →SL[σ] F}

/-- For a family of continuous semilinear maps $`T(i)`, with {lean}`(T : ι → E →SL[σ] F)` over an
isometric scalar homomorphism {lean}`σ`, if $`T(i)` is eventually uniformly bounded, $`T(i)(z)`
tends to {lean}`w`, and $`g(i)` tends to {lean}`z`, then the moving evaluations $`T(i)(g(i))` tend
to {lean}`w`. -/
theorem tendsto_apply_of_eventually_norm_le {C : ℝ} {g : ι → E} {z : E} {w : F}
    (hT : ∀ᶠ i in l, ‖T i‖ ≤ C) (hz : Tendsto (fun i => T i z) l (𝓝 w))
    (hg : Tendsto g l (𝓝 z)) : Tendsto (fun i => T i (g i)) l (𝓝 w) :=
  AddMonoidHomClass.tendsto_apply_of_eventually_bound
    (hT.mono fun i hi => (T i).le_of_opNorm_le hi) hz hg

/-- For a family of continuous semilinear maps $`T(i)`, with {lean}`(T : ι → E →SL[σ] F)` over an
isometric scalar homomorphism {lean}`σ`, if the operator norms $`\|T i\|` tend to zero, then
eventually $`T(i)` maps the bounded set {lean}`s` into any prescribed neighbourhood of $`0`. -/
theorem _root_.Filter.Tendsto.eventually_clm_mapsTo_of_opNorm_tendsto_zero
    (hT : Tendsto (fun i ↦ ‖T i‖) l (𝓝 0)) {s : Set E} (hs : Bornology.IsBounded s) {V : Set F}
    (hV : V ∈ 𝓝 0) : ∀ᶠ i in l, Set.MapsTo (T i) s V :=
  (tendsto_zero_iff_norm_tendsto_zero.mpr hT).eventually
    (eventually_nhds_zero_mapsTo ((NormedSpace.isVonNBounded_iff 𝕜).2 hs) hV)

/-- *Convergence of operators from bounds on differences.* If $`\|T i - T_0\| \le g i` eventually
along {lean}`l` and $`g i \to 0`, then $`T i \to T_0` in operator norm.

This is {name}`squeeze_zero'` and {name}`tendsto_iff_norm_sub_tendsto_zero` for the space of
operators, and gives continuity of a family of operators from a bound on the differences. It is
stated with the domain and codomain as variables: applied directly to operators between concrete
function spaces, the generic lemmas must unify the operator-norm topology with the topology of the
continuity goal, which is slow for spaces such as $`L^p` spaces or Sobolev spaces of sections. -/
theorem tendsto_of_norm_sub_le {T₀ : E →SL[σ] F} {g : ι → ℝ} (hT : ∀ᶠ i in l, ‖T i - T₀‖ ≤ g i)
    (hg : Tendsto g l (𝓝 0)) : Tendsto T l (𝓝 T₀) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hT hg)

end SemilinearFamily

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Bound a sum of two scaled operator evaluations using separate bounds for both coefficients,
both operators and their arguments. -/
theorem norm_smul_apply_add_smul_apply_le {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (L : X →L[𝕜] Z) (M : Y →L[𝕜] Z) {a b : 𝕜} {v : X} {w : Y}
    {A B C D R S : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hL : ‖L‖ ≤ C) (hM : ‖M‖ ≤ D)
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ S) : ‖a • L v + b • M w‖ ≤ A * C * R + B * D * S := by
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_smul, mul_assoc]
    exact mul_le_mul ha (L.le_of_opNorm_le_of_le hL hv) (norm_nonneg _)
      ((norm_nonneg _).trans ha)
  · rw [norm_smul, mul_assoc]
    exact mul_le_mul hb (M.le_of_opNorm_le_of_le hM hw) (norm_nonneg _)
      ((norm_nonneg _).trans hb)

/-- The identity operator {lean}`1 : X →L[𝕜] X` has norm at most one, also on the trivial space,
where Mathlib's {name}`norm_one` does not apply. -/
theorem norm_one_le : ‖(1 : X →L[𝕜] X)‖ ≤ 1 := by
  rw [one_def]
  exact norm_id_le

/-- The a priori estimate attached to a left inverse modulo an error term: since
$`x = S(T(x)) - (S \circ T - 1)(x)`, the norm of {lean}`x` is controlled by {lean}`‖T x‖` and the
error $`(S \circ T - 1) x`. When $`S \circ T - 1` is compact this is the compact-error estimate
behind the semi-Fredholm property. -/
theorem norm_le_opNorm_mul_norm_add_norm_comp_sub_one (T : X →L[𝕜] Y) (S : Y →L[𝕜] X) (x : X) :
    ‖x‖ ≤ ‖S‖ * ‖T x‖ + ‖(S.comp T - 1 : X →L[𝕜] X) x‖ := by
  have hx : x = S (T x) - (S.comp T - 1 : X →L[𝕜] X) x := by simp
  calc ‖x‖ = ‖S (T x) - (S.comp T - 1 : X →L[𝕜] X) x‖ := congrArg _ hx
    _ ≤ ‖S (T x)‖ + ‖(S.comp T - 1 : X →L[𝕜] X) x‖ := norm_sub_le _ _
    _ ≤ ‖S‖ * ‖T x‖ + ‖(S.comp T - 1 : X →L[𝕜] X) x‖ := by gcongr; exact S.le_opNorm _

/-- The three-term estimate for the difference of two compositions:
$`\|A' \circ B' - A \circ B\| \le \|A' - A\| \|B' - B\| + \|A' - A\| \|B\| + \|A\| \|B' - B\|`, in
extended norms. -/
theorem enorm_comp_sub_comp_le {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (A' A : Y →L[𝕜] Z) (B' B : X →L[𝕜] Y) :
    ‖A'.comp B' - A.comp B‖ₑ ≤
      ‖A' - A‖ₑ * ‖B' - B‖ₑ + ‖A' - A‖ₑ * ‖B‖ₑ + ‖A‖ₑ * ‖B' - B‖ₑ := by
  have hsplit : A'.comp B' - A.comp B =
      (A' - A).comp (B' - B) + (A' - A).comp B + A.comp (B' - B) := by
    ext v
    simp only [add_apply, sub_apply, coe_comp, Function.comp_apply, map_sub]
    abel
  rw [hsplit]
  calc _ ≤ ‖(A' - A).comp (B' - B)‖ₑ + ‖(A' - A).comp B‖ₑ + ‖A.comp (B' - B)‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
    _ ≤ _ := by gcongr <;> exact opENorm_comp_le _ _

/-- The three-term estimate for the difference of two compositions:
$`\|A' \circ B' - A \circ B\| \le \|A' - A\| \|B' - B\| + \|A' - A\| \|B\| + \|A\| \|B' - B\|`. This
is the version of {name}`ContinuousLinearMap.enorm_comp_sub_comp_le` for operator norms. -/
theorem norm_comp_sub_comp_le {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (A' A : Y →L[𝕜] Z) (B' B : X →L[𝕜] Y) :
    ‖A'.comp B' - A.comp B‖ ≤ ‖A' - A‖ * ‖B' - B‖ + ‖A' - A‖ * ‖B‖ + ‖A‖ * ‖B' - B‖ := by
  have h := enorm_comp_sub_comp_le A' A B' B
  simp only [eNorm_eq_nnNorm] at h
  exact_mod_cast h

/-- The operator norm of a triple composition is at most the product of the operator norms. -/
theorem opNorm_comp_comp_le {Z U : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [SeminormedAddCommGroup U] [NormedSpace 𝕜 U] (f : Z →L[𝕜] U) (g : Y →L[𝕜] Z)
    (h : X →L[𝕜] Y) : ‖f.comp (g.comp h)‖ ≤ ‖f‖ * ‖g‖ * ‖h‖ :=
  (opNorm_comp_le _ _).trans <| by
    rw [mul_assoc]
    gcongr
    exact opNorm_comp_le _ _

/-- The inverses of two invertible operators differ in operator norm by at most
$`\|f^{-1}\| \|g - f\| \|g^{-1}\|`, by the resolvent identity
{name}`ContinuousLinearMap.IsInvertible.inverse_sub_inverse`. With uniform bounds on the inverses,
inversion is thus Lipschitz on a family of invertible operators. -/
theorem IsInvertible.norm_inverse_sub_inverse_le {f g : X →L[𝕜] Y} (hf : f.IsInvertible)
    (hg : g.IsInvertible) : ‖f.inverse - g.inverse‖ ≤ ‖f.inverse‖ * ‖g - f‖ * ‖g.inverse‖ := by
  rw [hf.inverse_sub_inverse hg]
  exact opNorm_comp_comp_le _ _ _

/-- Precomposition by {lean}`T` has operator norm at most $`\|T\|`. -/
theorem norm_precomp_le {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (T : X →L[𝕜] Y) : ‖(precomp Z T : (Y →L[𝕜] Z) →L[𝕜] X →L[𝕜] Z)‖ ≤ ‖T‖ :=
  opNorm_le_bound _ (norm_nonneg T) fun f ↦ by
    simpa only [precomp_apply, mul_comm] using opNorm_comp_le f T

/-- A combination {lean}`∑ i ∈ s, c i • L i` of operators with coefficients $`\|c i\| \le M i` has
operator norm at most {lean}`∑ i ∈ s, M i * ‖L i‖`. -/
theorem norm_sum_smul_le {ι : Type*} (s : Finset ι) (L : ι → X →L[𝕜] Y) {c : ι → 𝕜}
    {M : ι → ℝ} (hc : ∀ i, ‖c i‖ ≤ M i) : ‖∑ i ∈ s, c i • L i‖ ≤ ∑ i ∈ s, M i * ‖L i‖ :=
  -- bounding the operators pointwise, rather than through `norm_sum_le` in the space of operators,
  -- also covers operators between quotient spaces such as the sum spaces of compatible couples,
  -- where unifying the instances of the generic lemma times out
  opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦ mul_nonneg ((norm_nonneg _).trans (hc i))
    (norm_nonneg _)) fun x ↦ by
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [norm_smul, mul_assoc]
    exact mul_le_mul (hc i) ((L i).le_opNorm x) (by positivity) ((norm_nonneg _).trans (hc i))

/-- The conjugates $`G \circ K \circ M` and $`G' \circ K' \circ M'`, with {lean}`G` a left inverse
of {lean}`M` and {lean}`G'` a right inverse of {lean}`M'`, differ by at most the differences of
$`K, K'` and of $`M, M'`. -/
theorem norm_comp_comp_sub_comp_comp_le {G G' : Y →L[𝕜] X} {K K' : Y →L[𝕜] Y}
    {M M' : X →L[𝕜] Y} (hGM : G.comp M = ContinuousLinearMap.id 𝕜 X)
    (hMG : M'.comp G' = ContinuousLinearMap.id 𝕜 Y) :
    ‖G.comp (K.comp M) - G'.comp (K'.comp M')‖ ≤
      ‖G‖ * ‖M - M'‖ * ‖G'‖ * ‖K‖ * ‖M‖ + ‖G'‖ * ‖K - K'‖ * ‖M‖ +
        ‖G'‖ * ‖K'‖ * ‖M - M'‖ := by
  -- `G - G' = G ∘ (M' - M) ∘ G'`, since `G ∘ M = id` and `M' ∘ G' = id`.
  have hG : G - G' = G.comp ((M' - M).comp G') := by
    simp [sub_comp, comp_sub, ← comp_assoc, hGM, hMG]
  have hsplit : G.comp (K.comp M) - G'.comp (K'.comp M') =
      (G - G').comp (K.comp M) + G'.comp ((K - K').comp M) + G'.comp (K'.comp (M - M')) := by
    ext v
    simp only [sub_apply, add_apply, coe_comp, Function.comp_apply, map_sub]
    abel
  have h₁ : ‖(G - G').comp (K.comp M)‖ ≤ ‖G‖ * ‖M - M'‖ * ‖G'‖ * ‖K‖ * ‖M‖ :=
    calc ‖(G - G').comp (K.comp M)‖ ≤ ‖G - G'‖ * ‖K‖ * ‖M‖ := opNorm_comp_comp_le _ _ _
      _ ≤ ‖G‖ * ‖M' - M‖ * ‖G'‖ * ‖K‖ * ‖M‖ := by
          rw [hG]
          gcongr
          exact opNorm_comp_comp_le _ _ _
      _ = ‖G‖ * ‖M - M'‖ * ‖G'‖ * ‖K‖ * ‖M‖ := by rw [norm_sub_rev]
  rw [hsplit]
  exact norm_add₃_le.trans (add_le_add (add_le_add h₁ (opNorm_comp_comp_le _ _ _))
    (opNorm_comp_comp_le _ _ _))

section Inverse

/-- An injective continuous linear map into a normed space separates points in its
seminormed domain, so the existing seminorm is a norm. -/
abbrev normedAddCommGroupOfInjective {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →L[𝕜] F) (hf : Function.Injective f) :
    NormedAddCommGroup E :=
  NormedAddCommGroup.ofSeparation fun x hx ↦ hf <|
    (norm_eq_zero.mp (norm_image_of_norm_eq_zero f f.continuous (x := x) hx)).trans f.map_zero.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An operator bounded below, $`\|x\| \le M \|f x\|`, is injective. -/
theorem injective_of_forall_norm_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E →L[𝕜] F} {M : ℝ} (h : ∀ x, ‖x‖ ≤ M * ‖f x‖) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ norm_le_zero_iff.mp ?_
  simpa [hx] using h x

/-- An operator bounded below, $`\alpha \|x\| \le \|f x\|` with $`0 < \alpha`, has trivial kernel.
-/
theorem ker_eq_bot_of_forall_mul_norm_le {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E →L[𝕜] F} {α : ℝ} (hα : 0 < α) (h : ∀ x, α * ‖x‖ ≤ ‖f x‖) :
    LinearMap.ker (f : E →ₗ[𝕜] F) = ⊥ :=
  LinearMap.ker_eq_bot.2 (injective_of_forall_norm_le fun x ↦ (le_inv_mul_iff₀ hα).2 (h x))

/-- An operator bounded below, $`\|x\| \le M \|f x\|`, stays nonzero at $`x \ne 0` under a
perturbation {lean}`w` with $`\|w\| \le \varepsilon \|x\|`, provided $`M \varepsilon < 1`. -/
theorem apply_add_ne_zero_of_forall_norm_le {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E →L[𝕜] F} {M ε : ℝ} (h : ∀ x, ‖x‖ ≤ M * ‖f x‖) (hMε : M * ε < 1)
    {x : E} (hx : x ≠ 0) {w : F} (hw : ‖w‖ ≤ ε * ‖x‖) : f x + w ≠ 0 := by
  intro hsum
  have hfx : ‖f x‖ ≤ ε * ‖x‖ := by rwa [eq_neg_of_add_eq_zero_left hsum, norm_neg]
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hM : 0 < M := pos_of_mul_pos_left (hpos.trans_le (h x)) (norm_nonneg _)
  nlinarith [h x, mul_le_mul_of_nonneg_left hfx hM.le]

/-- On a nontrivial space, an operator bounded below, $`\|x\| \le M \|f x\|`, satisfies
$`1 \le \|f\| M`. -/
theorem one_le_opNorm_mul_of_forall_norm_le [Nontrivial E] {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E →L[𝕜] F} {M : ℝ}
    (h : ∀ x, ‖x‖ ≤ M * ‖f x‖) : 1 ≤ ‖f‖ * M := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hM : 0 < M := pos_of_mul_pos_left (hpos.trans_le (h x)) (norm_nonneg _)
  refine le_of_mul_le_mul_right ?_ hpos
  calc 1 * ‖x‖ ≤ M * ‖f x‖ := by rw [one_mul]; exact h x
    _ ≤ M * (‖f‖ * ‖x‖) := by gcongr; exact f.le_opNorm x
    _ = ‖f‖ * M * ‖x‖ := by ring

/-- A surjective continuous linear map that is bounded below, {lean}`∀ x, ‖x‖ ≤ C * ‖L x‖`, is
invertible. Neither space needs to be complete. -/
theorem isInvertible_of_surjective_of_forall_norm_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {L : E →L[𝕜] F} {C : ℝ}
    (hL : Function.Surjective L) (hC : ∀ x, ‖x‖ ≤ C * ‖L x‖) : L.IsInvertible := by
  let e := LinearEquiv.ofBijective (L : E →ₗ[𝕜] F) ⟨injective_of_forall_norm_le hC, hL⟩
  have he : ∀ x, e x = L x := fun x ↦ LinearEquiv.ofBijective_apply _ x
  -- `toContinuousLinearEquivOfBounds` has no coercion lemma; it applies as `e` by definition.
  refine ⟨e.toContinuousLinearEquivOfBounds ‖L‖ C L.le_opNorm fun y ↦ ?_, ext he⟩
  calc ‖e.symm y‖ ≤ C * ‖e (e.symm y)‖ := hC (e.symm y)
    _ = C * ‖y‖ := by rw [e.apply_symm_apply]

/-- The inverse of a surjective continuous linear map with {lean}`∀ x, ‖x‖ ≤ C * ‖L x‖` satisfies
$`\|L^{-1}(y)\| \le C \cdot \|y\|`. -/
theorem norm_inverse_apply_le_of_forall_norm_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {L : E →L[𝕜] F} {C : ℝ}
    (hL : Function.Surjective L) (hC : ∀ x, ‖x‖ ≤ C * ‖L x‖) (y : F) :
    ‖L.inverse y‖ ≤ C * ‖y‖ := by
  simpa [(isInvertible_of_surjective_of_forall_norm_le hL hC).self_apply_inverse]
    using hC (L.inverse y)

/-- An invertible operator is bounded below by the reciprocal of the norm of its inverse,
$`\|x\| \le \|A^{-1}\| \|A x\|`. -/
theorem IsInvertible.norm_le_norm_inverse_mul_norm {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {A : E →L[𝕜] F} (hA : A.IsInvertible) (x : E) :
    ‖x‖ ≤ ‖A.inverse‖ * ‖A x‖ := by
  simpa [hA.inverse_apply_self] using A.inverse.le_opNorm (A x)

/-- The inverse of an invertible operator undoes the operator. -/
@[simp]
theorem ringInverse_apply_apply {A : E →L[𝕜] E} (hA : IsUnit A) (x : E) :
    Ring.inverse A (A x) = x := by
  rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel A hA, one_apply_eq_self]

/-- An invertible operator undoes its inverse. -/
@[simp]
theorem apply_ringInverse_apply {A : E →L[𝕜] E} (hA : IsUnit A) (y : E) :
    A (Ring.inverse A y) = y := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A hA, one_apply_eq_self]

/-- An operator bounded below by $`M^{-1}` has an inverse of norm at most {lean}`M`. If {lean}`A` is
not a unit, {lean}`Ring.inverse A = 0` and the bound is trivial. -/
theorem norm_ringInverse_le_of_forall_norm_le {A : E →L[𝕜] E} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x, ‖x‖ ≤ M * ‖A x‖) : ‖Ring.inverse A‖ ≤ M := by
  by_cases hA : IsUnit A
  · refine opNorm_le_bound _ hM fun y ↦ ?_
    simpa only [apply_ringInverse_apply hA] using h (Ring.inverse A y)
  · rw [Ring.inverse_non_unit _ hA, norm_zero]
    exact hM

/-- An operator bounded below by {lean}`c` is invertible if its distance from an invertible operator
is less than $`c / 2`; in particular $`c > 0`. -/
theorem isUnit_of_forall_mul_norm_le_of_norm_sub_lt [CompleteSpace E]
    {A B : E →L[𝕜] E} {c : ℝ}
    (hbound : ∀ x : E, c * ‖x‖ ≤ ‖A x‖) (hB : IsUnit B) (hAB : ‖A - B‖ < c / 2) :
    IsUnit A := by
  have hc : 0 < c := by linarith [norm_nonneg (A - B)]
  nontriviality E →L[𝕜] E
  obtain ⟨u, rfl⟩ := hB
  -- The nearby invertible operator is bounded below by `c / 2`, so its inverse has norm at most
  -- `2 / c`.
  have hinv : ‖(↑u⁻¹ : E →L[𝕜] E)‖ ≤ 2 / c := by
    rw [← Ring.inverse_unit]
    refine norm_ringInverse_le_of_forall_norm_le (by positivity) fun x ↦ ?_
    have hAx : ‖A x‖ ≤ ‖A - u‖ * ‖x‖ + ‖(u : E →L[𝕜] E) x‖ := by
      simpa only [sub_apply, sub_add_cancel] using
        norm_add_le_of_le ((A - u).le_opNorm x) (le_refl ‖(u : E →L[𝕜] E) x‖)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [hbound x, mul_le_mul_of_nonneg_right hAB.le (norm_nonneg x)]
  -- The inverse bound places `A` within Mathlib's nearby-unit radius.
  have hnear : ‖A - u‖ < ‖(↑u⁻¹ : E →L[𝕜] E)‖⁻¹ :=
    hAB.trans_le ((inv_div 2 c).symm.trans_le (inv_anti₀ (Units.norm_pos u⁻¹) hinv))
  exact (u.ofNearby A hnear).isUnit

/-- *The Neumann series solves $`v + A(x) = x`.* On a Banach space, if $`\|A\| < 1` then the
equation $`v + A(x) = x` has the solution $`x = (1 - A)^{-1} v`, and
$`\|x\| \le \|v\| / (1 - \|A\|)`. -/
theorem exists_add_apply_eq_of_norm_lt_one [CompleteSpace E] (v : E) {A : E →L[𝕜] E}
    (hA : ‖A‖ < 1) : ∃ x, v + A x = x ∧ ‖x‖ ≤ ‖v‖ / (1 - ‖A‖) := by
  set u := Units.oneSub A hA
  set x := (↑u⁻¹ : E →L[𝕜] E) v
  have hx : x - A x = v := by
    have h := congr($(u.mul_inv) v)
    rwa [Units.val_oneSub, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
      one_apply_eq_self] at h
  refine ⟨x, by rw [← hx, sub_add_cancel], ?_⟩
  rw [le_div_iff₀ (sub_pos.2 hA), ← hx]
  calc ‖x‖ * (1 - ‖A‖) = ‖x‖ - ‖A‖ * ‖x‖ := by ring
    _ ≤ ‖x‖ - ‖A x‖ := by gcongr; exact le_opNorm A x
    _ ≤ ‖x - A x‖ := norm_sub_norm_le _ _

/-- *An operator bounded below with dense range is bijective.* On a Banach space, a continuous
linear map with {lean}`∀ x, ‖x‖ ≤ C * ‖L x‖` and dense range is bijective: its range is complete,
hence closed. -/
theorem bijective_of_denseRange_of_norm_le [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {C : ℝ} (hC : ∀ x, ‖x‖ ≤ C * ‖L x‖) (hL : DenseRange L) :
    Function.Bijective L := by
  have hanti := L.antilipschitz_of_bound fun x ↦
    (hC x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  exact ⟨hanti.injective, Set.range_eq_univ.mp
    ((hanti.isClosed_range L.uniformContinuous).closure_eq.symm.trans hL.closure_range)⟩

end Inverse

section SmulRight

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]

/-- The rank-one map $`x \mapsto c x \cdot f` has norm at most $`\|c\| \|f\|`. -/
theorem norm_smulRight_le (c : E →L[𝕜] 𝕜') (f : F) : ‖c.smulRight f‖ ≤ ‖c‖ * ‖f‖ :=
  opNorm_le_bound _ (by positivity) fun x ↦ by
    rw [smulRight_apply, norm_smul, mul_right_comm]
    gcongr
    exact c.le_opNorm x

/-- The rank-one map $`x \mapsto x \cdot f` on {lean}`𝕜'` has norm at most $`\|f\|`. -/
theorem norm_id_smulRight_le (f : F) : ‖(ContinuousLinearMap.id 𝕜 𝕜').smulRight f‖ ≤ ‖f‖ :=
  (norm_smulRight_le _ f).trans (mul_le_of_le_one_left (norm_nonneg f) norm_id_le)

end SmulRight

section Net

variable {𝕜 V F : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Two-sided bounds $`1 - \delta < \|T v\| < 1 + \delta` on a {lean}`δ`-net of the unit sphere, for
$`\delta \le 1 / 6`, give $`(1 - 3 \delta) \|v\| \le \|T v\| \le (1 + 3 \delta) \|v\|` everywhere.
-/
theorem norm_apply_bounds_of_net (T : V →L[𝕜] F) {t : Set V} {δ : ℝ}
    (hnear : ∀ w : V, ‖w‖ = 1 → ∃ v ∈ t, ‖w - v‖ < δ)
    (hlow : ∀ v ∈ t, 1 - δ < ‖T v‖) (hup : ∀ v ∈ t, ‖T v‖ < 1 + δ)
    (hδ1 : δ ≤ 1 / 6) :
    (∀ v, (1 - 3 * δ) * ‖v‖ ≤ ‖T v‖) ∧ ∀ v, ‖T v‖ ≤ (1 + 3 * δ) * ‖v‖ := by
  -- on a trivial space both bounds hold for any `δ`; otherwise the net forces `0 ≤ δ`
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨fun v ↦ by rw [Subsingleton.elim v 0]; simp, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hδ : 0 ≤ δ := by
    obtain ⟨v, -, hwv⟩ := hnear ((‖x‖⁻¹ : 𝕜) • x) (norm_smul_inv_norm hx)
    exact (norm_nonneg _).trans hwv.le
  -- Propagate the upper bound to the unit sphere, and then bound `‖T‖`.
  have hTnorm : ‖T‖ ≤ 1 + 3 * δ := by
    have hbound : ‖T‖ ≤ 1 + δ + ‖T‖ * δ := by
      refine T.opNorm_le_of_unit_norm (by positivity) fun w hw ↦ ?_
      obtain ⟨v, hv, hwv⟩ := hnear w hw
      calc ‖T w‖ = ‖T v + T (w - v)‖ := by rw [map_sub, add_sub_cancel]
        _ ≤ ‖T v‖ + ‖T (w - v)‖ := norm_add_le _ _
        _ ≤ (1 + δ) + ‖T‖ * δ := by
          gcongr
          · exact (hup v hv).le
          · exact (T.le_opNorm _).trans (by gcongr)
    nlinarith [norm_nonneg T]
  -- The lower bound on the unit sphere.
  have hsphere : ∀ w : V, ‖w‖ = 1 → 1 - 3 * δ ≤ ‖T w‖ := by
    intro w hw
    obtain ⟨v, hv, hwv⟩ := hnear w hw
    have hTwv : ‖T (w - v)‖ ≤ (1 + 3 * δ) * δ :=
      (T.le_opNorm _).trans (mul_le_mul hTnorm hwv.le (norm_nonneg _) (by positivity))
    have : ‖T v‖ ≤ ‖T w‖ + ‖T (w - v)‖ := by
      calc ‖T v‖ = ‖T w - T (w - v)‖ := by rw [map_sub, sub_sub_cancel]
        _ ≤ ‖T w‖ + ‖T (w - v)‖ := norm_sub_le _ _
    nlinarith [hlow v hv]
  refine ⟨fun v ↦ ?_, fun v ↦ (T.le_opNorm v).trans (by gcongr)⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hTv : ‖T v‖ = ‖v‖ * ‖T ((‖v‖⁻¹ : 𝕜) • v)‖ := by
    simp [norm_smul, hv]
  rw [hTv, mul_comm]
  exact mul_le_mul_of_nonneg_left (hsphere _ (norm_smul_inv_norm hv)) (norm_nonneg v)

end Net

section IntSMul

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator norm is homogeneous for integer multiples, $`\|n \cdot L\| = \|n\| \cdot \|L\|`,
when the scalar field is a normed $`\mathbb{R}`-algebra: the operators then form a real normed
space. -/
instance normSMulClass_int : NormSMulClass ℤ (E →L[𝕜] F) :=
  let _ : NormedSpace ℝ (E →L[𝕜] F) := NormedSpace.restrictScalars ℝ 𝕜 (E →L[𝕜] F)
  ⟨fun n L ↦ by simpa only [Int.norm_cast_real] using norm_zsmul ℝ n L⟩

end IntSMul

section MapsToBall

section

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- A continuous semilinear map {lean}`L` with $`\|L\| \le \kappa` maps the ball
$`\operatorname{ball}(y, r / \kappa)` into $`\operatorname{ball}(L(y), r)`. -/
theorem mapsTo_ball_div_of_opNorm_le (L : E →SL[σ₁₂] F) {κ : NNReal} (hL : ‖L‖ ≤ κ) (y : E)
    (r : ℝ) : Set.MapsTo L (Metric.ball y (r / κ)) (Metric.ball (L y) r) := fun x hx => by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp at hx
  have h := (L.lipschitzWith.weaken (by exact_mod_cast hL)).mapsTo_ball hκ y (r / κ) hx
  rwa [mul_div_cancel₀ r (NNReal.coe_ne_zero.2 hκ)] at h

end

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map sending $`\operatorname{ball}(0, r)`, $`r > 0`, into
$`\operatorname{ball}(0, s)` has operator norm at most $`s / r`. -/
theorem opNorm_le_of_mapsTo_ball {L : E →L[𝕜] F} {r s : ℝ} (hr : 0 < r)
    (hL : Set.MapsTo L (Metric.ball 0 r) (Metric.ball 0 s)) : ‖L‖ ≤ s / r := by
  have hs : 0 < s := by simpa using hL (Metric.mem_ball_self hr)
  -- Rescale `x` to a point of norm just below `r`.
  refine L.opNorm_le_bound (by positivity) fun x => le_of_forall_pos_lt_add fun ε hε => ?_
  set c : ℝ := r / (‖x‖ + ε * r / s)
  have hc : 0 < c := by positivity
  have hcr : c * (‖x‖ + ε * r / s) = r := div_mul_cancel₀ r (by positivity)
  have hx : algebraMap ℝ 𝕜 c • x ∈ Metric.ball (0 : E) r := by
    rw [mem_ball_zero_iff, norm_smul, norm_algebraMap', Real.norm_of_nonneg hc.le, ← hcr]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right ‖x‖ (by positivity)) hc
  have hLx : c * ‖L x‖ < s := by
    simpa only [map_smul, mem_ball_zero_iff, norm_smul, norm_algebraMap',
      Real.norm_of_nonneg hc.le] using hL hx
  calc ‖L x‖ < s / c := (lt_div_iff₀ hc).2 (by linarith)
    _ = s / r * ‖x‖ + ε := by
      simp only [c]
      field_simp

/-- A continuous linear map sending $`\operatorname{ball}(0, r)`, $`r > 0`, into
$`\operatorname{ball}(0, r)` has operator norm at most one. -/
theorem opNorm_le_one_of_mapsTo_ball {L : E →L[𝕜] F} {r : ℝ} (hr : 0 < r)
    (hL : Set.MapsTo L (Metric.ball 0 r) (Metric.ball 0 r)) : ‖L‖ ≤ 1 :=
  (L.opNorm_le_of_mapsTo_ball hr hL).trans_eq (div_self hr.ne')

end MapsToBall

section MetricQuotient

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- A *metric quotient map* maps each open ball onto the open ball of the same radius: if
$`\|q\| \le 1` and {lean}`q` lifts every vector of norm less than {lean}`r` to a vector of norm less
than {lean}`r`, then {lean}`q` maps each open ball about $`0` onto the open ball of the same radius.
-/
theorem image_ball_eq_ball {q : E →SL[σ₁₂] F} (h₁ : ‖q‖ ≤ 1)
    (h : ∀ r, Metric.ball (0 : F) r ⊆ q '' Metric.ball 0 r) (r : ℝ) :
    q '' Metric.ball 0 r = Metric.ball 0 r := by
  refine subset_antisymm ?_ (h r)
  have h' : ‖q‖₊ ≤ 1 := by rwa [← NNReal.coe_le_one, coe_nnNorm]
  simpa using ((q.lipschitzWith.weaken h').mapsTo_ball one_ne_zero 0 r).image_subset

end MetricQuotient

section Support

variable {𝕜 𝕜₂ E F G : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F] [SeminormedAddGroup G] [SMulZeroClass F G]
  [IsBoundedSMul F G]

/-- On a function supported in {lean}`Metric.closedBall 0 t`, scalar multiplication by the values of
a continuous semilinear map {lean}`L` costs at most the factor $`t \cdot \|L\|`. -/
theorem norm_apply_smul_le_of_support_subset_closedBall (L : E →SL[σ] F) {g : E → G} {t : ℝ}
    (hg : Function.support g ⊆ Metric.closedBall 0 t) (x : E) :
    ‖L x • g x‖ ≤ t * ‖L‖ * ‖g x‖ := by
  by_cases hx : x ∈ Function.support g
  · refine (norm_smul_le _ _).trans ?_
    gcongr
    refine (L.le_opNorm x).trans ?_
    rw [mul_comm]
    gcongr
    simpa using hg hx
  · simp [Function.notMem_support.mp hx]

end Support

/-- A pointwise squared-norm bound gives the square-root bound on the operator norm. -/
theorem opNorm_le_sqrt_of_forall_sq_norm_le {𝕜₂ Z : Type*} [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜₂ Z] {σ : 𝕜 →+* 𝕜₂} (T : X →SL[σ] Z) {c : ℝ}
    (h : ∀ x, ‖T x‖ ^ 2 ≤ c * ‖x‖ ^ 2) : ‖T‖ ≤ Real.sqrt c :=
  T.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ by
    simpa only [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] using
      Real.le_sqrt_of_sq_le (h x)

end ContinuousLinearMap

namespace TauCeti

section

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- If $`J^2 = -1`, then $`J_2 = \operatorname{diag}(J, J)` satisfies $`J_2^2 = -1`. -/
theorem prodMap_mul_self_eq_neg_one {A : V →L[𝕜] V} (hA : A * A = -1) :
    A.prodMap A * A.prodMap A = -1 := by
  have h (v : V) : A (A v) = -v := by simpa using congr($hA v)
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [h]

end

section

open Filter Topology

variable {𝕜 α E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace α] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {Φ : α → E →L[𝕜] E} {σ : α → E} {a : α}

/-- A family of linear maps continuous at {lean}`a` and invertible there changes the size of a
function near {lean}`a` only up to constant factors. -/
theorem isTheta_clm_apply_of_isUnit (hΦ : ContinuousAt Φ a) (hΦa : IsUnit (Φ a)) :
    (fun x ↦ Φ x (σ x)) =Θ[𝓝 a] σ := by
  -- a family of operators bounded near `a` changes a function only up to a constant factor
  have hbound : ∀ {M : α → E →L[𝕜] E} {τ : α → E}, ContinuousAt M a →
      (fun x ↦ M x (τ x)) =O[𝓝 a] τ := fun {M τ} hM ↦ by
    refine .of_bound (‖M a‖ + 1) ?_
    filter_upwards [hM.norm.eventually (gt_mem_nhds (lt_add_one ‖M a‖))] with x hx
    exact (M x).le_of_opNorm_le hx.le (τ x)
  refine ⟨hbound hΦ, ?_⟩
  -- near `a` the operators stay invertible, and `σ` is recovered by applying their inverses
  have hinv : ContinuousAt (fun x ↦ Ring.inverse (Φ x)) a :=
    (NormedRing.inverse_continuousAt hΦa.unit).comp_of_eq hΦ hΦa.unit_spec.symm
  refine (hbound (τ := fun x ↦ Φ x (σ x)) hinv).congr' ?_ EventuallyEq.rfl
  filter_upwards [hΦ.eventually (Units.isOpen.mem_nhds hΦa)] with x hx
  exact ContinuousLinearMap.ringInverse_apply_apply hx (σ x)

/-- A family of linear maps continuous on a compact set {lean}`S` and invertible there changes norms
only up to a constant factor, uniformly on {lean}`S`: $`\|\Phi x v\| \le c \|v\|` and
$`\|v\| \le c \|\Phi x v\|`. -/
theorem exists_norm_clm_apply_le_and_norm_le_of_isUnit {S : Set α} (hS : IsCompact S)
    (hΦ : ContinuousOn Φ S) (hΦS : ∀ x ∈ S, IsUnit (Φ x)) :
    ∃ c, 1 ≤ c ∧ ∀ x ∈ S, ∀ v, ‖Φ x v‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖Φ x v‖ := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn hΦ
  have hinv : ContinuousOn (fun x ↦ Ring.inverse (Φ x)) S := fun x hx ↦
    (NormedRing.inverse_continuousAt (hΦS x hx).unit).comp_continuousWithinAt_of_eq (hΦ x hx)
      (hΦS x hx).unit_spec.symm
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hinv
  refine ⟨max 1 (max A B), le_max_left _ _, fun x hx v ↦ ⟨?_, ?_⟩⟩
  · calc ‖Φ x v‖ ≤ ‖Φ x‖ * ‖v‖ := (Φ x).le_opNorm v
      _ ≤ max 1 (max A B) * ‖v‖ := by
        gcongr
        exact (hA x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hΦx := ContinuousLinearMap.isInvertible_iff_isUnit.mpr (hΦS x hx)
    calc ‖v‖ ≤ ‖Ring.inverse (Φ x)‖ * ‖Φ x v‖ := by
          simpa only [ContinuousLinearMap.ringInverse_eq_inverse] using
            hΦx.norm_le_norm_inverse_mul_norm v
      _ ≤ max 1 (max A B) * ‖Φ x v‖ := by
        gcongr
        exact (hB x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

end

/-- Weighted norm bound for the Cauchy product $`\sum_{k=0}^n A_{n-k}(v_k)` of a sequence of
continuous semilinear maps over a common isometric scalar homomorphism and a sequence of vectors. -/
theorem norm_sum_range_clm_apply_mul_pow_le
    {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]
    (A : ℕ → E →SL[σ] F) (v : ℕ → E) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), A (n - k) (v k)‖ * r ^ n ≤
      ∑ k ∈ Finset.range (n + 1), (‖A (n - k)‖ * r ^ (n - k)) * (‖v k‖ * r ^ k) := by
  calc
    ‖∑ k ∈ Finset.range (n + 1), A (n - k) (v k)‖ * r ^ n
        ≤ (∑ k ∈ Finset.range (n + 1), ‖A (n - k) (v k)‖) * r ^ n := by
          gcongr
          exact norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n + 1), ‖A (n - k) (v k)‖ * r ^ n := Finset.sum_mul ..
    _ ≤ ∑ k ∈ Finset.range (n + 1), (‖A (n - k)‖ * r ^ (n - k)) * (‖v k‖ * r ^ k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : n - k + k = n :=
            Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          calc
            ‖A (n - k) (v k)‖ * r ^ n
                ≤ (‖A (n - k)‖ * ‖v k‖) * r ^ (n - k + k) := by
                  rw [hkn]
                  gcongr
                  exact (A (n - k)).le_opNorm (v k)
            _ = (‖A (n - k)‖ * r ^ (n - k)) * (‖v k‖ * r ^ k) := by
                  rw [pow_add]
                  ring

section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- *Comparison of energy densities.* If $`a_0 \|w\|^2 \le g(w)` for all $`w`, with $`a_0 > 0`, and
$`\|S\| \le m`, then
$`\|p\|^2 + \|q\|^2 + \|v\|^2 \le (2 + 2 m^2) / a_0 \cdot (g(p) + g(q - S(v)) + g(v))`, since
$`\|q\|^2 \le 2 \|q - S(v)\|^2 + 2 m^2 \|v\|^2`. -/
theorem norm_sq_add_norm_sq_add_norm_sq_le {g : E → ℝ} {a₀ m : ℝ} (ha₀ : 0 < a₀)
    (hg : ∀ w, a₀ * ‖w‖ ^ 2 ≤ g w) {S : E →L[𝕜] E} (hS : ‖S‖ ≤ m) (p q v : E) :
    ‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖v‖ ^ 2 ≤ (2 + 2 * m ^ 2) / a₀ * (g p + g (q - S v) + g v) := by
  have hm₀ : 0 ≤ m := (norm_nonneg _).trans hS
  have hq : ‖q‖ ≤ ‖q - S v‖ + m * ‖v‖ :=
    calc ‖q‖ = ‖(q - S v) + S v‖ := by rw [sub_add_cancel]
      _ ≤ ‖q - S v‖ + ‖S v‖ := norm_add_le _ _
      _ ≤ ‖q - S v‖ + m * ‖v‖ := by gcongr; exact S.le_of_opNorm_le hS v
  have hq₂ : ‖q‖ ^ 2 ≤ 2 * ‖q - S v‖ ^ 2 + 2 * m ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg q, sq_nonneg (‖q - S v‖ - m * ‖v‖), mul_nonneg hm₀ (norm_nonneg v)]
  calc _ ≤ (2 + 2 * m ^ 2) * (‖p‖ ^ 2 + ‖q - S v‖ ^ 2 + ‖v‖ ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg ‖p‖),
          mul_nonneg (sq_nonneg m) (sq_nonneg ‖q - S v‖), sq_nonneg ‖p‖, sq_nonneg ‖v‖]
    _ = (2 + 2 * m ^ 2) / a₀ * (a₀ * ‖p‖ ^ 2 + a₀ * ‖q - S v‖ ^ 2 + a₀ * ‖v‖ ^ 2) := by
        field_simp
    _ ≤ _ := by gcongr <;> exact hg _

end

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- If $`A^2 = -1`, then {lean}`a + A b = y` holds exactly when {lean}`b - A a = -A y`: apply
{lean}`A`. For a complex structure $`J` on the target of a map $`u : \mathbb{C} \to V` with
derivative $`D`, this rewrites the Cauchy–Riemann equation tested on $`\partial_s`,
$`D 1 + J D i = \eta`, as the one tested on $`\partial_t`, $`D i - J D 1 = -J \eta`. -/
theorem add_apply_eq_iff_sub_apply_eq_neg_apply {A : V →L[𝕜] V} (hA : A * A = -1) {a b y : V} :
    a + A b = y ↔ b - A a = -A y := by
  have hAA (x : V) : A (A x) = -x := by simpa using congr($hA x)
  constructor
  · rintro rfl
    simp [hAA, sub_eq_add_neg]
  · intro h
    have h' := congrArg A h
    simp only [map_sub, map_neg, hAA, neg_neg] at h'
    rw [← h']
    abel

/-- Bounded linear endomorphisms of a seminormed space act continuously on it. -/
instance instContinuousSMul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : ContinuousSMul (E →L[𝕜] E) E where
  continuous_smul := continuous_fst.clm_apply continuous_snd

section FirstOrder

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ F]
  {σ : 𝕜₂ →+* 𝕜₁} [RingHomIsometric σ]

/-- Let $`B, B'` from $`F` to $`E`, semilinear over $`\sigma`, be continuous semilinear maps over
the same isometric scalar homomorphism {lean}`σ`. Let {lean}`B` send {lean}`y` to {lean}`v`, with
$`\|B\| \le K`, let {lean}`u` be within $`\varepsilon' \|v\|` of {lean}`y`, where
$`0 \le \varepsilon'` and $`K \varepsilon' \le 1 / 2`, and let {lean}`B'` be within {lean}`η` of
{lean}`B`. Then {lean}`v` is within $`(2 K^2 \varepsilon' + \eta) \|u\|` of {lean}`B' u`. Typically
{lean}`B` inverts an operator $`T` on {lean}`v` and $`y = T(v)`. -/
theorem norm_sub_apply_le_of_apply_eq (B : F →SL[σ] E) {B' : F →SL[σ] E} {y u : F} {v : E}
    {K ε' η : ℝ} (hBy : B y = v) (hB : ‖B‖ ≤ K) (hKε : K * ε' ≤ 1 / 2) (hε' : 0 ≤ ε')
    (hu : ‖u - y‖ ≤ ε' * ‖v‖) (hη : ‖B' - B‖ ≤ η) :
    ‖v - B' u‖ ≤ (2 * K ^ 2 * ε' + η) * ‖u‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hB
  have hy : ‖y‖ ≤ ‖u‖ + ε' * ‖v‖ :=
    (norm_le_insert' y u).trans (by rw [norm_sub_rev]; gcongr)
  -- First, `‖v‖ ≤ 2 K ‖u‖`.
  have hv : ‖v‖ ≤ 2 * K * ‖u‖ := by
    have : ‖v‖ ≤ K * (‖u‖ + ε' * ‖v‖) :=
      calc ‖v‖ = ‖B y‖ := by rw [hBy]
        _ ≤ ‖B‖ * ‖y‖ := B.le_opNorm _
        _ ≤ K * (‖u‖ + ε' * ‖v‖) := mul_le_mul hB hy (norm_nonneg _) hK
    nlinarith [norm_nonneg v, norm_nonneg u]
  have key : v - B' u = B (y - u) + (B - B') u := by
    rw [map_sub, hBy, sub_apply]
    abel
  calc ‖v - B' u‖ ≤ ‖B‖ * ‖y - u‖ + ‖B - B'‖ * ‖u‖ := by
        rw [key]
        exact norm_add_le_of_le (B.le_opNorm _) ((B - B').le_opNorm _)
    _ ≤ K * (ε' * (2 * K * ‖u‖)) + η * ‖u‖ := by
        rw [norm_sub_rev, norm_sub_rev B]
        gcongr
        exact hu.trans (by gcongr)
    _ = (2 * K ^ 2 * ε' + η) * ‖u‖ := by ring

/-- If a perturbation {lean}`(ΔA, Δb)` makes {lean}`y` an exact solution,
{lean}`(A + ΔA) y = b + Δb`, then the residual {lean}`b - A y` has norm at most
{lean}`‖ΔA‖ * ‖y‖ + ‖Δb‖`.
-/
theorem norm_sub_apply_le_of_add_apply_eq {A ΔA : F →SL[σ] E} {y : F} {b Δb : E}
    (h : (A + ΔA) y = b + Δb) : ‖b - A y‖ ≤ ‖ΔA‖ * ‖y‖ + ‖Δb‖ := by
  rw [add_apply] at h
  have hr : b - A y = ΔA y - Δb :=
    sub_eq_sub_iff_add_eq_add.2 (h.symm.trans (add_comm _ _))
  calc ‖b - A y‖ = ‖ΔA y - Δb‖ := by rw [hr]
    _ ≤ ‖ΔA y‖ + ‖Δb‖ := norm_sub_le _ _
    _ ≤ ‖ΔA‖ * ‖y‖ + ‖Δb‖ := by gcongr; exact ΔA.le_opNorm y

end FirstOrder

end ContinuousLinearMap

end
