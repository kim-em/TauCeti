/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Algebra.Algebra.Spectrum.Quasispectrum
import TauCeti.Algebra.Star.Submodule
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Topology.Algebra.Star.SelfAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Approximate identities in algebraic left ideals of C⋆-algebras

Every complex left ideal $`L` of a possibly nonunital C⋆-algebra $`A`, closed or not, contains a
right approximate identity of positive contractions: a net $`e` of elements of $`L` itself with
$`x \cdot e \to x` for every $`x \in L`. No closure of $`L` is taken, so this applies to dense
ideals such as the finite-rank operators or the compactly supported functions.

For $`\delta > 0` and positive $`b`, the element $`\operatorname{resolventCutoff}(\delta, b)` is
$`b (\delta + b)^{-1} = \operatorname{cfc}_n(t \mapsto t / (\delta + t), b)`. It is a positive
contraction, and it satisfies $`e = \delta^{-1} \cdot (b - e \cdot b)`, so it lies in every complex
left ideal containing $`b`: no unit and no inverse is needed in the algebra. If
$`\operatorname{star}(x) \cdot x \le b`, then $`\|x - x \cdot e\|^2 \le \delta / 4`, because
$`\sup_{t \ge 0} \delta^2 t / (\delta + t)^2 = \delta / 4`.

Indexing by finite sets $`F \subseteq L` and $`\delta > 0`, and taking
$`b_F = \sum_{x \in F} \operatorname{star}(x) \cdot x \in L`, the net
$`e_{F,\delta} = \operatorname{resolventCutoff}(\delta, b_F)` is the required approximate identity.
Taking stars gives the corresponding left approximate identity in a right ideal, and when the ideal
is norm separable, finite initial segments of a dense sequence give such approximate identities
indexed by $`\mathbb{N}`.

## Main declarations

* {forward}`TauCeti.CStarAlgebra.resolventCutoff`: the element $`b (\delta + b)^{-1}`, with
  {forward (full := TauCeti.CStarAlgebra.resolventCutoff_eq_mul_inverse)}`resolventCutoff_eq_mul_inverse`
  (the inverse taken in {forward_lean}`Unitization ℂ A`),
  {forward (full := TauCeti.CStarAlgebra.resolventCutoff_nonneg)}`resolventCutoff_nonneg`,
  {forward (full := TauCeti.CStarAlgebra.norm_resolventCutoff_le_one)}`norm_resolventCutoff_le_one`,
  {forward (full := TauCeti.CStarAlgebra.resolventCutoff_mem)}`resolventCutoff_mem` (membership in a
  left ideal containing $`b`) and the estimate
  {forward (full := TauCeti.CStarAlgebra.norm_sub_mul_resolventCutoff_sq_le)}`norm_sub_mul_resolventCutoff_sq_le`.
* {forward}`TauCeti.CStarAlgebra.tendsto_mul_resolventCutoff`:
  $`x \cdot \operatorname{resolventCutoff}(\delta_i, b_i) \to x` along any filter with
  $`\delta_i \to 0^+` and eventually $`\operatorname{star}(x) \cdot x \le b_i`;
  {forward (full := TauCeti.CStarAlgebra.tendsto_mul_resolventCutoff_sum)}`tendsto_mul_resolventCutoff_sum`
  is the case of the net $`e_{F,\delta}`.
* {forward}`Submodule.exists_rightApproximateUnit`: a left ideal has a positive contractive right
  approximate identity in itself, which is a two-sided one on the elements $`x \in L` with
  $`\operatorname{star}(x) \in L`.
* {forward}`Submodule.exists_leftApproximateUnit`: the same for right ideals, on the other side.
* {forward}`Submodule.exists_seq_rightApproximateUnit`,
  {forward}`Submodule.exists_seq_leftApproximateUnit`: the same two statements for norm-separable
  ideals, with approximate identities indexed by $`\mathbb{N}`.

## References

* B. Blackadar, _Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras_,
  II.5.3.3 and II.5.3.13.
* G. J. Murphy, _C⋆-Algebras and Operator Theory_, Theorem 3.1.1, whose net couples the two
  indices by $`\delta = 1 / \operatorname{card} F`.
-/

public section

open Filter Topology

namespace TauCeti.CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "σₙ" => quasispectrum

/-- The element $`b (\delta + b)^{-1}` of a C⋆-algebra, defined by the continuous functional
calculus as {lean}`cfcₙ (fun t : ℝ ↦ t / (δ + t)) b`. For $`\delta > 0` and positive {lean}`b` it is
a positive contraction lying in every complex left ideal that contains {lean}`b`. -/
noncomputable def resolventCutoff (δ : ℝ) (b : A) : A :=
  cfcₙ (fun t : ℝ ↦ t / (δ + t)) b

omit [PartialOrder A] [StarOrderedRing A] in
theorem resolventCutoff_def (δ : ℝ) (b : A) :
    resolventCutoff δ b = cfcₙ (fun t : ℝ ↦ t / (δ + t)) b :=
  (rfl)

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem resolventCutoff_zero_right (δ : ℝ) : resolventCutoff δ (0 : A) = 0 :=
  cfcₙ_apply_zero

/-- $`b (\delta + b)^{-1}` is positive for $`\delta \ge 0` and positive {lean}`b`. -/
theorem resolventCutoff_nonneg {δ : ℝ} (hδ : 0 ≤ δ) {b : A} (hb : 0 ≤ b) :
    0 ≤ resolventCutoff δ b :=
  cfcₙ_nonneg fun t ht ↦ by
    have := quasispectrum_nonneg_of_nonneg b hb t ht
    positivity

/-- $`b (\delta + b)^{-1}` is a contraction for $`\delta \ge 0` and positive {lean}`b`. -/
theorem norm_resolventCutoff_le_one {δ : ℝ} (hδ : 0 ≤ δ) {b : A} (hb : 0 ≤ b) :
    ‖resolventCutoff δ b‖ ≤ 1 :=
  norm_cfcₙ_le fun t ht ↦ by
    have := quasispectrum_nonneg_of_nonneg b hb t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- $`\delta + t` does not vanish on the quasispectrum of a positive element for $`\delta > 0`. -/
private theorem add_ne_zero_of_mem_quasispectrum {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b)
    {t : ℝ} (ht : t ∈ σₙ ℝ b) : δ + t ≠ 0 :=
  (add_pos_of_pos_of_nonneg hδ (quasispectrum_nonneg_of_nonneg b hb t ht)).ne'

/-- The function $`t \mapsto t / (\delta + t)` is continuous on the quasispectrum of a positive
element. -/
private theorem continuousOn_div_add {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    ContinuousOn (fun t : ℝ ↦ t / (δ + t)) (σₙ ℝ b) :=
  continuousOn_id.div (continuousOn_const.add continuousOn_id) fun _ ↦
    add_ne_zero_of_mem_quasispectrum hδ hb

/-- The identity $`e = \delta^{-1} \cdot (b - e \cdot b)` for $`e = b (\delta + b)^{-1}`, which
writes $`e` without the inverse of $`\delta + b`. -/
theorem resolventCutoff_eq_inv_smul {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    resolventCutoff δ b = δ⁻¹ • (b - resolventCutoff δ b * b) := by
  have hf := continuousOn_div_add hδ hb
  rw [resolventCutoff_def]
  calc cfcₙ (fun t : ℝ ↦ t / (δ + t)) b
      = cfcₙ (fun t : ℝ ↦ δ⁻¹ * (t - t / (δ + t) * t)) b :=
        cfcₙ_congr fun t ht ↦ by
          have := add_ne_zero_of_mem_quasispectrum hδ hb ht
          field_simp
          ring
    _ = δ⁻¹ • (b - cfcₙ (fun t : ℝ ↦ t / (δ + t)) b * b) := by
        have hfm : ContinuousOn (fun t : ℝ ↦ t / (δ + t) * t) (σₙ ℝ b) := hf.mul continuousOn_id
        rw [cfcₙ_const_mul δ⁻¹ (fun t : ℝ ↦ t - t / (δ + t) * t) b
            (continuousOn_id.sub hfm),
          cfcₙ_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ t / (δ + t) * t) b (hg := hfm),
          cfcₙ_mul (fun t : ℝ ↦ t / (δ + t)) (fun t : ℝ ↦ t) b (hf := hf), cfcₙ_id' ℝ b]

/-- $`e = b (\delta + b)^{-1}` satisfies $`e (\delta + b) = b` in the unitization
{lean}`Unitization ℂ A`. -/
theorem resolventCutoff_mul_algebraMap_add {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    ((resolventCutoff δ b : A) : Unitization ℂ A) * (algebraMap ℝ (Unitization ℂ A) δ + b) = b := by
  have h : δ • resolventCutoff δ b + resolventCutoff δ b * b = b :=
    eq_sub_iff_add_eq.mp <| (eq_inv_smul_iff₀ hδ.ne').mp (resolventCutoff_eq_inv_smul hδ hb)
  rw [mul_add, ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_one_mul]
  exact_mod_cast congrArg ((↑) : A → Unitization ℂ A) h

/-- {lean}`resolventCutoff δ b` is $`b (\delta + b)^{-1}`, with the inverse taken in the unitization
{lean}`Unitization ℂ A`, for $`\delta > 0` and positive {lean}`b`. -/
theorem resolventCutoff_eq_mul_inverse {δ : ℝ} (hδ : 0 < δ) {b : A} (hb : 0 ≤ b) :
    ((resolventCutoff δ b : A) : Unitization ℂ A) =
      b * Ring.inverse (algebraMap ℝ (Unitization ℂ A) δ + b) := by
  rw [← mul_one ((resolventCutoff δ b : A) : Unitization ℂ A),
    ← Ring.mul_inverse_cancel _ (Unitization.isUnit_algebraMap_add_of_nonneg hδ hb), ← mul_assoc,
    resolventCutoff_mul_algebraMap_add hδ hb]

/-- $`b (\delta + b)^{-1}` lies in every complex left ideal that contains the positive element
{lean}`b`; the ideal need not be closed. -/
theorem resolventCutoff_mem {L : Submodule ℂ A} (hL : ∀ a : A, ∀ x ∈ L, a * x ∈ L) {δ : ℝ}
    (hδ : 0 < δ) {b : A} (hb₀ : 0 ≤ b) (hb : b ∈ L) : resolventCutoff δ b ∈ L := by
  rw [resolventCutoff_eq_inv_smul hδ hb₀]
  exact L.smul_of_tower_mem _ (L.sub_mem hb (hL _ _ hb))

/-- The elementary bound $`\sqrt{t} \cdot \delta / (\delta + t) \le \sqrt{\delta} / 2` for
$`t \ge 0`, the maximum being attained at $`t = \delta`. -/
private theorem sqrt_mul_div_add_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    |√t - √t * (t / (δ + t))| ≤ √δ / 2 := by
  have hδt : 0 < δ + t := by positivity
  have hs := Real.sq_sqrt ht
  have hr := Real.sq_sqrt hδ.le
  have hs₀ := Real.sqrt_nonneg t
  have hr₀ := Real.sqrt_nonneg δ
  have heq : √t - √t * (t / (δ + t)) = √t * δ / (δ + t) := by
    field_simp
    ring
  rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ hδt two_pos]
  nlinarith [mul_nonneg hr₀ (sq_nonneg (√δ - √t))]

/-- If {lean}`star x * x ≤ b`, then $`e = b (\delta + b)^{-1}` is a right unit for {lean}`x` up to
$`\|x - x \cdot e\|^2 \le \delta / 4`. -/
theorem norm_sub_mul_resolventCutoff_sq_le {δ : ℝ} (hδ : 0 < δ) {x b : A}
    (hxb : star x * x ≤ b) : ‖x - x * resolventCutoff δ b‖ ^ 2 ≤ δ / 4 := by
  have hb : 0 ≤ b := (star_mul_self_nonneg x).trans hxb
  have hy : star (CFC.sqrt b) * CFC.sqrt b = b := by
    rw [(CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self b]
  have hf := continuousOn_div_add hδ hb
  -- Compare `x` with `√b`, whose defect is computed by the functional calculus.
  have hcmp := norm_sub_mul_le_of_star_mul_self_le (hy.symm ▸ hxb) (resolventCutoff δ b)
  have hroot : ‖CFC.sqrt b - CFC.sqrt b * resolventCutoff δ b‖ ≤ √δ / 2 := by
    rw [resolventCutoff_def, CFC.sqrt_eq_real_sqrt b,
      ← cfcₙ_mul (fun t : ℝ ↦ √t) (fun t : ℝ ↦ t / (δ + t)) b (hg := hf),
      ← cfcₙ_sub (fun t : ℝ ↦ √t) (fun t : ℝ ↦ √t * (t / (δ + t))) b
        (hg := Real.continuous_sqrt.continuousOn.mul hf)]
    exact norm_cfcₙ_le fun t ht ↦
      sqrt_mul_div_add_le hδ (quasispectrum_nonneg_of_nonneg b hb t ht)
  calc ‖x - x * resolventCutoff δ b‖ ^ 2 ≤ (√δ / 2) ^ 2 := by
        gcongr
        exact hcmp.trans hroot
    _ = δ / 4 := by
        rw [div_pow, Real.sq_sqrt hδ.le]
        norm_num

/-- Along any filter on which $`\delta_i \to 0^+` and eventually
$`\operatorname{star}(x) \cdot x \le b_i`, the elements $`b_i (\delta_i + b_i)^{-1}` are right units
for {lean}`x` in the limit: $`x \cdot \operatorname{resolventCutoff}(\delta_i, b_i) \to x`. -/
theorem tendsto_mul_resolventCutoff {ι : Type*} {l : Filter ι} {δ : ι → ℝ} {b : ι → A} {x : A}
    (hδ : Tendsto δ l (𝓝[>] 0)) (hxb : ∀ᶠ i in l, star x * x ≤ b i) :
    Tendsto (fun i ↦ x * resolventCutoff (δ i) (b i)) l (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun i ↦ √(δ i / 4)) l (𝓝 0) := by
    have : Tendsto (fun δ : ℝ ↦ √(δ / 4)) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous fun δ : ℝ ↦ √(δ / 4) by fun_prop).tendsto 0
    exact (this.mono_left nhdsWithin_le_nhds).comp hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hs
  filter_upwards [hδ self_mem_nhdsWithin, hxb] with i hi hxi
  rw [norm_sub_rev]
  exact Real.le_sqrt_of_sq_le (norm_sub_mul_resolventCutoff_sq_le hi hxi)

/-- For a set {lean}`S`, the net $`e_{F,\delta} = b_F (\delta + b_F)^{-1}`, with
$`b_F = \sum_{y \in F} \operatorname{star}(y) \cdot y`, indexed by finite subsets $`F` of {lean}`S`
(ordered by inclusion) and $`\delta \to 0^+`, is a right approximate identity for {lean}`S`:
$`x \cdot e_{F,\delta} \to x` for every $`x \in S`. -/
theorem tendsto_mul_resolventCutoff_sum {S : Set A} {x : A} (hx : x ∈ S) :
    Tendsto (fun p : Finset S × ℝ ↦ x * resolventCutoff p.2 (∑ y ∈ p.1, star (y : A) * y))
      (atTop ×ˢ 𝓝[>] 0) (𝓝 x) :=
  tendsto_mul_resolventCutoff tendsto_snd <| tendsto_fst.eventually
    (eventually_ge_atTop {⟨x, hx⟩}) |>.mono fun _ hF ↦
      Finset.single_le_sum (f := fun y : S ↦ star (y : A) * y)
        (fun _ _ ↦ star_mul_self_nonneg _) (hF (Finset.mem_singleton_self _))

end TauCeti.CStarAlgebra

namespace Submodule

open TauCeti.CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A complex left ideal {lean}`L` of a C⋆-algebra, not necessarily closed, has a right approximate
identity of positive contractions lying in {lean}`L` itself: a proper filter along which
$`x \cdot e \to x` for every $`x \in L`. It is a two-sided approximate identity for the elements
$`x \in L` with $`\operatorname{star}(x) \in L`. -/
theorem exists_rightApproximateUnit (L : Submodule ℂ A) (hL : ∀ a : A, ∀ x ∈ L, a * x ∈ L) :
    ∃ l : Filter A, l.NeBot ∧ (∀ᶠ e in l, e ∈ L) ∧ (∀ᶠ e in l, 0 ≤ e) ∧ (∀ᶠ e in l, ‖e‖ ≤ 1) ∧
      (∀ x ∈ L, Tendsto (x * ·) l (𝓝 x)) ∧
      ∀ x ∈ L, star x ∈ L → Tendsto (· * x) l (𝓝 x) := by
  set e : Finset (L : Set A) × ℝ → A := fun p ↦ resolventCutoff p.2 (∑ y ∈ p.1, star (y : A) * y)
  set l₀ : Filter (Finset (L : Set A) × ℝ) := atTop ×ˢ 𝓝[>] 0
  have hb (F : Finset (L : Set A)) : 0 ≤ ∑ y ∈ F, star (y : A) * y :=
    Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _
  have hδ : ∀ᶠ p in l₀, 0 < p.2 := tendsto_snd.eventually self_mem_nhdsWithin
  have hpos : ∀ᶠ p in l₀, 0 ≤ e p := hδ.mono fun p hp ↦ resolventCutoff_nonneg hp.le (hb p.1)
  have hright (x : A) (hx : x ∈ L) : Tendsto (fun p ↦ x * e p) l₀ (𝓝 x) :=
    tendsto_mul_resolventCutoff_sum (S := (L : Set A)) hx
  refine ⟨Filter.map e l₀, inferInstance, eventually_map.mpr <| hδ.mono fun p hp ↦
    resolventCutoff_mem hL hp (hb p.1) (L.sum_mem fun y _ ↦ hL _ _ y.property),
    eventually_map.mpr hpos,
    eventually_map.mpr <| hδ.mono fun p hp ↦ norm_resolventCutoff_le_one hp.le (hb p.1),
    fun x hx ↦ tendsto_map'_iff.mpr (hright x hx), fun x _ hx' ↦ tendsto_map'_iff.mpr ?_⟩
  simpa [Function.comp_def] using (TauCeti.tendsto_mul_star_iff_tendsto_mul (z := star x)
    (hpos.mono fun _ ↦ IsSelfAdjoint.of_nonneg)).2 (hright _ hx')

/-- A complex right ideal {lean}`R` of a C⋆-algebra, not necessarily closed, has a left approximate
identity of positive contractions lying in {lean}`R` itself: a proper filter along which
$`e \cdot x \to x` for every $`x \in R`. It is a two-sided approximate identity for the elements
$`x \in R` with $`\operatorname{star}(x) \in R`. -/
theorem exists_leftApproximateUnit (R : Submodule ℂ A) (hR : ∀ a : A, ∀ x ∈ R, x * a ∈ R) :
    ∃ l : Filter A, l.NeBot ∧ (∀ᶠ e in l, e ∈ R) ∧ (∀ᶠ e in l, 0 ≤ e) ∧ (∀ᶠ e in l, ‖e‖ ≤ 1) ∧
      (∀ x ∈ R, Tendsto (· * x) l (𝓝 x)) ∧
      ∀ x ∈ R, star x ∈ R → Tendsto (x * ·) l (𝓝 x) := by
  -- Positive elements of the left ideal `star R` lie in `R`.
  have hmem := R.mem_star_iff
  obtain ⟨l, hl, hmemL, hpos, hnorm, hright, -⟩ :=
    (star R).exists_rightApproximateUnit fun a _ ↦ R.mul_mem_star hR a
  have hsa : ∀ᶠ e in l, IsSelfAdjoint e := hpos.mono fun _ ↦ IsSelfAdjoint.of_nonneg
  refine ⟨l, hl, ?_, hpos, hnorm, fun x hx ↦ ?_, fun x _ hx' ↦ ?_⟩
  · filter_upwards [hmemL, hsa] with e he hsa
    simpa [hsa.star_eq] using (hmem e).mp he
  · simpa using (TauCeti.tendsto_mul_star_iff_tendsto_mul (z := star x) hsa).2
      (hright _ ((hmem _).mpr (by simpa)))
  · exact hright x ((hmem x).mpr hx')

/-- A norm-separable complex left ideal {lean}`L` of a C⋆-algebra, not necessarily closed, has a
sequential right approximate identity of positive contractions lying in {lean}`L`:
$`x \cdot e(n) \to x` for every $`x \in L`. It is a two-sided approximate identity for the elements
$`x \in L` with $`\operatorname{star}(x) \in L`. -/
theorem exists_seq_rightApproximateUnit (L : Submodule ℂ A) (hL : ∀ a : A, ∀ x ∈ L, a * x ∈ L)
    [TopologicalSpace.SeparableSpace L] :
    ∃ e : ℕ → A, (∀ n, e n ∈ L) ∧ (∀ n, 0 ≤ e n) ∧ (∀ n, ‖e n‖ ≤ 1) ∧
      (∀ x ∈ L, Tendsto (fun n ↦ x * e n) atTop (𝓝 x)) ∧
      ∀ x ∈ L, star x ∈ L → Tendsto (fun n ↦ e n * x) atTop (𝓝 x) := by
  -- The `n`-th term is `b_n (1 / (n + 1) + b_n)⁻¹`, where `b_n = ∑ k ≤ n, star (u k) * u k` for
  -- a dense sequence `u` in `L`.
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq L
  set b : ℕ → A := fun n ↦ ∑ k ∈ Finset.range (n + 1), star (u k : A) * u k
  set e : ℕ → A := fun n ↦ resolventCutoff (1 / (n + 1)) (b n)
  have hb (n : ℕ) : 0 ≤ b n := Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _
  have hδ (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hnorm (n : ℕ) : ‖e n‖ ≤ 1 := norm_resolventCutoff_le_one (hδ n).le (hb n)
  have hpos (n : ℕ) : 0 ≤ e n := resolventCutoff_nonneg (hδ n).le (hb n)
  -- Convergence holds on the dense sequence.
  have hdense (k : ℕ) : Tendsto (fun n ↦ (u k : A) * e n) atTop (𝓝 (u k)) :=
    tendsto_mul_resolventCutoff (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hδ⟩) <|
      (eventually_ge_atTop k).mono fun n hn ↦
        Finset.single_le_sum (f := fun k ↦ star (u k : A) * u k)
          (fun _ _ ↦ star_mul_self_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  -- The maps `x ↦ x * e n` are `1`-Lipschitz, so the convergence set is closed.
  have hequi : Equicontinuous fun n (x : L) ↦ (x : A) * e n :=
    (LipschitzWith.uniformEquicontinuous _ 1 fun n ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm, ← sub_mul] using
        (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hnorm n))).equicontinuous
  have hright (x : A) (hx : x ∈ L) : Tendsto (fun n ↦ x * e n) atTop (𝓝 x) :=
    hu.induction_on (p := fun y : L ↦ Tendsto (fun n ↦ (y : A) * e n) atTop (𝓝 (y : A)))
      ⟨x, hx⟩ (hequi.isClosed_setOfPred_tendsto continuous_subtypeVal) hdense
  refine ⟨e, fun n ↦
    resolventCutoff_mem hL (hδ n) (hb n) (L.sum_mem fun k _ ↦ hL _ _ (u k).property),
    hpos, hnorm, hright, fun x _ hx' ↦ ?_⟩
  simpa using (TauCeti.tendsto_mul_star_iff_tendsto_mul (z := star x)
    (.of_forall fun n ↦ (hpos n).isSelfAdjoint)).2 (hright _ hx')

/-- A norm-separable complex right ideal {lean}`R` of a C⋆-algebra, not necessarily closed, has a
sequential left approximate identity of positive contractions lying in {lean}`R`:
$`e(n) \cdot x \to x` for every $`x \in R`. It is a two-sided approximate identity for the elements
$`x \in R` with $`\operatorname{star}(x) \in R`. -/
theorem exists_seq_leftApproximateUnit (R : Submodule ℂ A) (hR : ∀ a : A, ∀ x ∈ R, x * a ∈ R)
    [TopologicalSpace.SeparableSpace R] :
    ∃ e : ℕ → A, (∀ n, e n ∈ R) ∧ (∀ n, 0 ≤ e n) ∧ (∀ n, ‖e n‖ ≤ 1) ∧
      (∀ x ∈ R, Tendsto (fun n ↦ e n * x) atTop (𝓝 x)) ∧
      ∀ x ∈ R, star x ∈ R → Tendsto (fun n ↦ x * e n) atTop (𝓝 x) := by
  have hmem := R.mem_star_iff
  -- The left ideal `star R` is separable, as the image of `R` under `star`.
  have hsurj : Function.Surjective fun x : R ↦
      (⟨star (x : A), (hmem _).mpr (by simp)⟩ : ↥(star R)) :=
    fun y ↦ ⟨⟨star (y : A), (hmem _).mp y.property⟩, by ext; simp⟩
  have : TopologicalSpace.SeparableSpace ↥(star R) :=
    hsurj.denseRange.separableSpace (continuous_subtypeVal.star.subtype_mk _)
  obtain ⟨e, hmemL, hpos, hnorm, hright, -⟩ :=
    (star R).exists_seq_rightApproximateUnit fun a _ ↦ R.mul_mem_star hR a
  refine ⟨e, fun n ↦ by simpa [(hpos n).isSelfAdjoint.star_eq] using (hmem _).mp (hmemL n), hpos,
    hnorm, fun x hx ↦ ?_, fun x _ hx' ↦ hright x ((hmem x).mpr hx')⟩
  simpa using (TauCeti.tendsto_mul_star_iff_tendsto_mul (z := star x)
    (.of_forall fun n ↦ (hpos n).isSelfAdjoint)).2 (hright _ ((hmem _).mpr (by simpa)))

end Submodule
