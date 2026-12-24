/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Capping
public import TauCeti.Geometry.Symplectic.Floer.ComparisonFamily
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Shift
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost complex structures on the capped pair of pants

The comparison between the pair-of-pants product and the quantum product attaches a
Piunikhin–Salamon–Schwarz (PSS) plane to each of the three ends of a pair of pants. The result is a
sphere with three poles, which in the coordinate $`w` of $`\mathbb{C}` are $`0`, $`1` and $`\infty`,
the punctures of the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`. A one-parameter family of
Floer problems on this sphere starts at the unperturbed problem for a domain-independent compatible
structure $`J_0` and ends at broken configurations with three long necks. This file constructs the
almost complex structures of that family as instances of the end-weighted structure
{name}`TauCeti.Floer.endWeightedAlmostComplex`, like the pair-of-pants structure
{name}`TauCeti.Floer.pairOfPantsAlmostComplex`.

Fix an $`\omega`-compatible base structure $`J_0` and period-one families $`J_q(t, x)` of
$`\omega`-tame structures on the three ends. On the end $`q`, with cylinder coordinates
$`(s_q, t_q)` and signed longitudinal coordinate $`\sigma_q = \pm s_q`, the end structure is
switched on along $`1 \le \sigma_q \le 2`, kept along a neck $`2 \le \sigma_q \le L + 2`, and
switched off again along $`L + 2 \le \sigma_q \le L + 3` towards the pole. The whole datum is
moreover moved along the segment from $`J_0` by a cutoff $`\beta(r)`. Thus
{forward}`TauCeti.Floer.cappedAlmostComplex` applied to h₀, J, hJ, r and L is the inverse Cayley
transform, relative to $`J_0`, of

$`\beta(r) \cdot \sum_q \beta(\sigma_q - 1) \beta(L + 3 - \sigma_q) \cdot \operatorname{cayley}(J_q(t_q, x))`,

where $`\beta` is the smooth transition from $`0` on $`(-\infty, 0]` to $`1` on $`[1, \infty)`. At
most one term of the sum is nonzero at each point, and the Cayley balls of tame and of compatible
structures are convex and contain $`0 = \operatorname{cayley}(J_0)`, so the structure is tame, and
compatible when the end structures are ({forward}`TauCeti.Floer.tames_cappedAlmostComplex`,
{forward}`TauCeti.Floer.compatible_cappedAlmostComplex`).

* It is $`J_0` for $`r \le 0` ({forward}`TauCeti.Floer.cappedAlmostComplex_of_nonpos`), and it does
  not depend on $`r \ge 1` ({forward}`TauCeti.Floer.cappedAlmostComplex_of_one_le`).
* It is $`J_0` outside the compact truncation $`S_{L + 3}` of the pair of pants
  ({forward}`TauCeti.Floer.cappedAlmostComplex_eq_base_of_notMem_truncation`), hence near the three
  poles ({forward}`TauCeti.Floer.eventually_cappedAlmostComplex_eq_base_of_eq_zero_or_eq_one`,
  {forward}`TauCeti.Floer.eventually_cocompact_cappedAlmostComplex_eq_base`): it extends by $`J_0`
  to the closed sphere.
* For $`r \ge 1` it is the pair-of-pants structure wherever every $`\sigma_q \le L + 2`, in
  particular on the truncation $`S_{L + 2}`
  ({forward}`TauCeti.Floer.cappedAlmostComplex_eq_pairOfPantsAlmostComplex`), and it is the end
  structure $`J_q(t)` along the neck $`2 \le \sigma_q \le L + 2`
  ({forward}`TauCeti.Floer.cappedAlmostComplex_cylindricalEndLift_of_mem_Icc`).
* Beyond the neck it is the structure for $`L = 0` translated by $`L` along the end
  ({forward}`TauCeti.Floer.cappedAlmostComplex_cylindricalEndLift_add_endSign_mul`), so the PSS
  plane pieces do not depend on the neck length. In the coordinate of $`\mathbb{C}`, it is the
  structure for $`L = 0` read through the translation
  {forward_lean}`TauCeti.ThricePuncturedSphere.Puncture.endShift q L`, at the center of the end and
  beyond the neck ({forward}`TauCeti.Floer.cappedAlmostComplex_endShift`). For $`r \ge 1`, from the
  neck onwards, at the point with end coordinates $`\pm(z + L + 4)` where
  $`\operatorname{Re} z + L \ge -2`, it is the negative plane structure
  {name}`TauCeti.Floer.negativePlaneAlmostComplex` of the end family $`t \mapsto J_q(\pm t)` at the
  point with coordinates $`z` of the end at $`\infty`
  ({forward}`TauCeti.Floer.cappedAlmostComplex_cylindricalEndLift_endSign_mul_add`).
* It is smooth jointly in $`r`, $`L`, the point $`w \in \mathbb{C}`, including the poles $`0` and
  $`1`, and the parameter $`x` ({forward}`TauCeti.Floer.contMDiff_cappedAlmostComplex`); on a vector
  space, with fixed $`r` and $`L`, it is $`C^n` in the real coordinates of $`\mathbb{C}` and the
  target point ({forward}`TauCeti.Floer.contDiff_cappedAlmostComplex_equivRealProdCLM`).

The comparison family is {forward}`TauCeti.Floer.cappedComparisonAlmostComplex` applied to h₀, J, hJ
and R, the structure with $`r = 3R - 1` and the neck length
{forward_lean}`L = TauCeti.Floer.comparisonNeckLength R` of the family of Hamiltonian data
{name}`TauCeti.Floer.cutoffNeckFamily`. It is the domain-independent $`J_0` for $`R \le 1/3`, in
particular at $`R = 0`; it is compatible when the end structures are
({forward}`TauCeti.Floer.compatible_cappedComparisonAlmostComplex`); it is constant, without necks,
on the collar $`2/3 \le R \le 3/2`; it has necks of length $`R - 1` for $`R \ge 2`, so on the
truncation $`S_T` it is the structure with neck length $`T` once $`T \le R + 1`
({forward}`TauCeti.Floer.cappedComparisonAlmostComplex_eq_cappedAlmostComplex_of_mem_truncation`);
and it is smooth in $`R`. The structure is switched on during $`1/3 \le R \le 2/3`, where the cutoff
{name}`TauCeti.Floer.comparisonCutoff` of the Hamiltonian data also uses $`\beta(3R - 1)`.

The structures act on a fixed symplectic vector space $`(V, \omega)` and may depend on a point $`x`
of a manifold $`M`, for instance a target point when $`V` is a model fiber.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on
  domain-dependent almost complex structures, and Section 12.1, on the PSS isomorphism.
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Section 2.5, on the
  Cayley transform and the contractibility of the spaces of tame and compatible structures.
-/

public noncomputable section

open Set Real Filter Manifold Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {M : Type*}

/-! ### The weights on the ends -/

section Weight

variable {q : Puncture} {L : ℝ} {w : ℂ}

/-- Where the weight of the end {lean}`q` is nonzero, the point lies on the part
$`1 < \sigma_q < L + 3` of that end. -/
private theorem one_lt_and_lt_of_weight_ne_zero
    (h : smoothTransition (q.endSign * (q.endCoord w).re - 1) *
      smoothTransition (L + 3 - q.endSign * (q.endCoord w).re) ≠ 0) :
    1 < q.endSign * (q.endCoord w).re ∧ q.endSign * (q.endCoord w).re < L + 3 := by
  refine ⟨lt_of_not_ge fun h' => h ?_, lt_of_not_ge fun h' => h ?_⟩
  · rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h₂ : L + 3 - q.endSign * (q.endCoord w).re ≤ 0 := by linarith
    rw [smoothTransition.zero_of_nonpos h₂, mul_zero]

/-- Where the weight of some end is nonzero, the point lies in the truncation $`S_{L + 3}`. -/
private theorem mem_truncation_of_weight_ne_zero
    (h : smoothTransition (q.endSign * (q.endCoord w).re - 1) *
      smoothTransition (L + 3 - q.endSign * (q.endCoord w).re) ≠ 0) :
    w ∈ truncation (L + 3) := by
  obtain ⟨h₁, h₂⟩ := one_lt_and_lt_of_weight_ne_zero h
  obtain ⟨hw₀, hw₁⟩ := q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (by linarith)
  refine mem_truncation.2 ⟨hw₀, hw₁, fun r => ?_⟩
  by_cases hr : q = r
  · exact hr ▸ h₂.le
  · linarith [endSign_mul_re_endCoord_nonpos hr (w := w) (by linarith)]

private theorem weight_mem_Icc :
    smoothTransition (q.endSign * (q.endCoord w).re - 1) *
      smoothTransition (L + 3 - q.endSign * (q.endCoord w).re) ∈ Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

private theorem weight_eq_zero_of_notMem_truncation (hw : w ∉ truncation (L + 3)) :
    smoothTransition (q.endSign * (q.endCoord w).re - 1) *
      smoothTransition (L + 3 - q.endSign * (q.endCoord w).re) = 0 :=
  by_contra fun h => hw (mem_truncation_of_weight_ne_zero h)

/-- The weight $`\beta(r) \beta(\sigma_q - 1) \beta(L + 3 - \sigma_q)` of the end {lean}`q` in the
Cayley transform of the capped structure at $`w \in \mathbb{C}`, where $`\sigma_q = \pm s_q(w)` is
the signed longitudinal coordinate of the end {lean}`q` and $`\beta` is the smooth transition
function. -/
def cappedWeight (r L : ℝ) (q : Puncture) (w : ℂ) : ℝ :=
  smoothTransition r * (smoothTransition (q.endSign * (q.endCoord w).re - 1) *
    smoothTransition (L + 3 - q.endSign * (q.endCoord w).re))

theorem cappedWeight_def (r L : ℝ) (q : Puncture) (w : ℂ) :
    cappedWeight r L q w = smoothTransition r *
      (smoothTransition (q.endSign * (q.endCoord w).re - 1) *
        smoothTransition (L + 3 - q.endSign * (q.endCoord w).re)) :=
  (rfl)

/-- The weights lie in $`[0, 1]`. -/
theorem cappedWeight_mem_Icc (r L : ℝ) (q : Puncture) (w : ℂ) : cappedWeight r L q w ∈ Icc 0 1 :=
  unitInterval.mul_mem ⟨smoothTransition.nonneg r, smoothTransition.le_one r⟩ weight_mem_Icc

/-- The weight of the end {lean}`q` vanishes off the part $`\sigma_q > 0` of that end. -/
theorem endSign_mul_re_endCoord_pos_of_cappedWeight_ne_zero {r : ℝ}
    (h : cappedWeight r L q w ≠ 0) : 0 < q.endSign * (q.endCoord w).re :=
  zero_lt_one.trans (one_lt_and_lt_of_weight_ne_zero (right_ne_zero_of_mul h)).1

/-- *The weights vanish near the poles $`0` and $`1`*, locally uniformly in the neck length. -/
theorem eventually_cappedWeight_eq_zero {c : ℂ} (hc : c = 0 ∨ c = 1) (L₀ : ℝ) :
    ∀ᶠ p : ℂ × ℝ in 𝓝 (c, L₀), ∀ r q, cappedWeight r p.2 q p.1 = 0 := by
  have hT : Tendsto (fun p : ℂ × ℝ => (p.1, p.2 + 3)) (𝓝 (c, L₀)) (𝓝 (c, L₀ + 3)) :=
    (continuous_fst.prodMk (continuous_snd.add continuous_const)).tendsto _
  filter_upwards [hT.eventually (eventually_notMem_truncation hc _)] with p hp r q
  rw [cappedWeight_def, weight_eq_zero_of_notMem_truncation hp, mul_zero]

/-- The weight of the end {lean}`q` is $`C^n` along a $`C^n` family that stays away from the center
of the end. -/
theorem contMDiffAt_cappedWeight {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {I' : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    {n : WithTop ℕ∞} [ENat.LEInfty n] {r L : N → ℝ} {f : N → ℂ} {y₀ : N}
    (hr : ContMDiffAt I' 𝓘(ℝ) n r y₀) (hL : ContMDiffAt I' 𝓘(ℝ) n L y₀)
    (hf : ContMDiffAt I' 𝓘(ℝ, ℂ) n f y₀) (q : Puncture) (hq : f y₀ ≠ q.endCenter) :
    ContMDiffAt I' 𝓘(ℝ) n (fun y => cappedWeight (r y) (L y) q (f y)) y₀ := by
  have hβ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n smoothTransition :=
    ((smoothTransition.contDiff (n := ⊤)).of_le ENat.LEInfty.out).contMDiff
  have hσ : ContMDiffAt I' 𝓘(ℝ) n (fun y => q.endSign * (q.endCoord (f y)).re) y₀ :=
    (contDiffAt_const.mul (q.contDiffAt_re_endCoord hq)).contMDiffAt.comp y₀ hf
  -- Products of real functions are scalar products.
  simp only [cappedWeight_def]
  exact (hβ.contMDiffAt.comp y₀ hr).smul ((contMDiffAt_smoothTransition_endCoord_comp q hf
    contMDiffAt_const hq).smul (hβ.contMDiffAt.comp y₀ ((hL.add contMDiffAt_const).sub hσ)))

end Weight

/-! ### The capped structure -/

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}

/-- The domain-dependent almost complex structure on the pair of pants capped by three PSS planes
along necks of length {lean}`L`, moved along the segment from {lean}`J₀` by the cutoff $`\beta(r)`.
It is given by families $`J(q, t, x)` of {lean}`ω`-tame structures on the three ends, relative to an
{lean}`ω`-compatible base structure {lean}`J₀`. It is the end-weighted structure
{name}`TauCeti.Floer.endWeightedAlmostComplex` with the weights
$`\beta(r) \beta(\sigma_q - 1) \beta(L + 3 - \sigma_q)`, so at $`w \in \mathbb{C}` and $`x \in M` it
is the inverse Cayley transform, relative to {lean}`J₀`, of
$`\beta(r) \cdot \sum_q \beta(\sigma_q - 1) \beta(L + 3 - \sigma_q) \cdot \operatorname{cayley}(J(q, t_q(w), x))`,
where $`(s_q, t_q)` are the coordinates of the end $`q`, $`\sigma_q = \pm s_q(w)` and $`\beta` is
the smooth transition function. -/
def cappedAlmostComplex (h₀ : ω.Compatible J₀)
    (J : Puncture → ℝ → M → AlmostComplexStructure V) (hJ : ∀ q t x, ω.Tames (J q t x))
    (r L : ℝ) (w : ℂ) (x : M) : AlmostComplexStructure V :=
  endWeightedAlmostComplex h₀ J hJ (cappedWeight r L) (cappedWeight_mem_Icc r L)
    (fun _ _ => endSign_mul_re_endCoord_pos_of_cappedWeight_ne_zero) w x

variable {J : Puncture → ℝ → M → AlmostComplexStructure V} {hJ : ∀ q t x, ω.Tames (J q t x)}
  {r L : ℝ}

/-- The capped structure is tamed by {lean}`ω`. -/
theorem tames_cappedAlmostComplex (h₀ : ω.Compatible J₀) (r L : ℝ) (w : ℂ) (x : M) :
    ω.Tames (cappedAlmostComplex h₀ J hJ r L w x) :=
  tames_endWeightedAlmostComplex h₀ w x

/-- The Cayley transform of the capped structure, relative to {lean}`J₀`, is
$`\beta(r) \cdot \sum_q \beta(\sigma_q - 1) \beta(L + 3 - \sigma_q) \cdot \operatorname{cayley}(J(q, t_q(w), x))`.
This characterizes the structure, since the Cayley transform is injective on tame structures. -/
@[simp]
theorem cayley_cappedAlmostComplex (h₀ : ω.Compatible J₀) (r L : ℝ) (w : ℂ) (x : M) :
    J₀.cayley (cappedAlmostComplex h₀ J hJ r L w x) =
      smoothTransition r • ∑ q, (smoothTransition (q.endSign * (q.endCoord w).re - 1) *
        smoothTransition (L + 3 - q.endSign * (q.endCoord w).re)) •
        J₀.cayley (J q (q.endCoord w).im x) := by
  simp only [cappedAlmostComplex, cayley_endWeightedAlmostComplex, cappedWeight_def,
    Finset.smul_sum, smul_smul]

/-- The capped structure is {lean}`ω`-compatible when the structures on the ends are. -/
theorem compatible_cappedAlmostComplex (h₀ : ω.Compatible J₀)
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (r L : ℝ) (w : ℂ) (x : M) :
    ω.Compatible (cappedAlmostComplex h₀ J hJ r L w x) :=
  compatible_endWeightedAlmostComplex h₀ hJc w x

/-- For $`r \le 0` the capped structure is the domain-independent base structure {lean}`J₀`. -/
theorem cappedAlmostComplex_of_nonpos (h₀ : ω.Compatible J₀) (hr : r ≤ 0) (L : ℝ) (w : ℂ)
    (x : M) : cappedAlmostComplex h₀ J hJ r L w x = J₀ := by
  refine h₀.eq_of_cayley_eq (tames_cappedAlmostComplex h₀ r L w x) h₀.tames ?_
  rw [cayley_cappedAlmostComplex, smoothTransition.zero_of_nonpos hr, zero_smul,
    AlmostComplexStructure.cayley_self]

/-- The capped structure does not depend on $`r \ge 1`. -/
theorem cappedAlmostComplex_of_one_le (h₀ : ω.Compatible J₀) (hr : 1 ≤ r) (L : ℝ) :
    cappedAlmostComplex h₀ J hJ r L = cappedAlmostComplex h₀ J hJ 1 L := by
  funext w x
  refine h₀.eq_of_cayley_eq (tames_cappedAlmostComplex h₀ r L w x)
    (tames_cappedAlmostComplex h₀ 1 L w x) ?_
  rw [cayley_cappedAlmostComplex, cayley_cappedAlmostComplex, smoothTransition.one_of_one_le hr,
    smoothTransition.one_of_one_le le_rfl]

/-- *The structure is {lean}`J₀` near the poles.* Outside the compact truncation $`S_{L + 3}` of the
pair of pants, the capped structure is the base structure {lean}`J₀`. -/
theorem cappedAlmostComplex_eq_base_of_notMem_truncation (h₀ : ω.Compatible J₀) (r : ℝ)
    {w : ℂ} (hw : w ∉ truncation (L + 3)) (x : M) :
    cappedAlmostComplex h₀ J hJ r L w x = J₀ := by
  refine h₀.eq_of_cayley_eq (tames_cappedAlmostComplex h₀ r L w x) h₀.tames ?_
  rw [cayley_cappedAlmostComplex, AlmostComplexStructure.cayley_self]
  simp [weight_eq_zero_of_notMem_truncation hw]

/-- *The structure is {lean}`J₀` near the poles $`0` and $`1`.* -/
theorem eventually_cappedAlmostComplex_eq_base_of_eq_zero_or_eq_one (h₀ : ω.Compatible J₀)
    (r : ℝ) {c : ℂ} (hc : c = 0 ∨ c = 1) :
    ∀ᶠ w in 𝓝 c, ∀ x : M, cappedAlmostComplex h₀ J hJ r L w x = J₀ := by
  filter_upwards [(isCompact_truncation (L + 3)).isClosed.isOpen_compl.mem_nhds
    (notMem_truncation_of_eq_zero_or_eq_one hc _)] with w hw x
  exact cappedAlmostComplex_eq_base_of_notMem_truncation h₀ r hw x

/-- *The structure is {lean}`J₀` near the pole $`\infty`.* -/
theorem eventually_cocompact_cappedAlmostComplex_eq_base (h₀ : ω.Compatible J₀) (r : ℝ) :
    ∀ᶠ w in cocompact ℂ, ∀ x : M, cappedAlmostComplex h₀ J hJ r L w x = J₀ := by
  filter_upwards [(isCompact_truncation (L + 3)).compl_mem_cocompact] with w hw x
  exact cappedAlmostComplex_eq_base_of_notMem_truncation h₀ r hw x

/-- *The structure is {lean}`J₀` beyond a radius depending only on a bound for the neck length.* For
$`L \le L_0` the capped structure is {lean}`J₀` outside the disc of radius
$`2 \exp (2\pi (L_0 + 3))`, which contains the truncation $`S_{L + 3}`. -/
theorem cappedAlmostComplex_eq_base_of_lt_norm (h₀ : ω.Compatible J₀) (r : ℝ) {L₀ : ℝ}
    (hL : L ≤ L₀) {w : ℂ} (hw : 2 * Real.exp (2 * π * (L₀ + 3)) < ‖w‖) (x : M) :
    cappedAlmostComplex h₀ J hJ r L w x = J₀ :=
  cappedAlmostComplex_eq_base_of_notMem_truncation h₀ r
    (notMem_truncation_of_lt_norm (by linarith : L + 3 ≤ L₀ + 3) hw) x

variable {q : Puncture}

/-- *The structure on an end.* If {lean}`J q` has period one in $`t`, then on the part $`\pm s > 0`
of the end {lean}`q`, the Cayley transform of the capped structure at the point with end coordinates
$`z = s + i t` is
$`\beta(r) \beta(\pm s - 1) \beta(L + 3 \mp s) \cdot \operatorname{cayley}(J(q, t, x))`. -/
theorem cayley_cappedAlmostComplex_cylindricalEndLift_of_pos (h₀ : ω.Compatible J₀)
    (hJp : Function.Periodic (J q) 1) (r L : ℝ) {z : ℂ} (hz : 0 < q.endSign * z.re) (x : M) :
    J₀.cayley (cappedAlmostComplex h₀ J hJ r L (q.cylindricalEndLift z) x) =
      (smoothTransition r * (smoothTransition (q.endSign * z.re - 1) *
        smoothTransition (L + 3 - q.endSign * z.re))) • J₀.cayley (J q z.im x) := by
  rw [cappedAlmostComplex,
    cayley_endWeightedAlmostComplex_cylindricalEndLift_of_pos h₀ hJp hz, cappedWeight_def,
    re_endCoord_cylindricalEndLift]

/-- *The neck.* If {lean}`J q` has period one in $`t` and $`r \ge 1`, then on the part
$`2 \le \pm s \le L + 2` of the end {lean}`q`, the capped structure at the point with end
coordinates $`z = s + i t` is $`J(q, t, x)`. -/
theorem cappedAlmostComplex_cylindricalEndLift_of_mem_Icc (h₀ : ω.Compatible J₀)
    (hJp : Function.Periodic (J q) 1) (hr : 1 ≤ r) {z : ℂ}
    (hz : q.endSign * z.re ∈ Icc 2 (L + 2)) (x : M) :
    cappedAlmostComplex h₀ J hJ r L (q.cylindricalEndLift z) x = J q z.im x := by
  refine h₀.eq_of_cayley_eq (tames_cappedAlmostComplex h₀ r L _ x) (hJ q z.im x) ?_
  rw [cayley_cappedAlmostComplex_cylindricalEndLift_of_pos h₀ hJp r L (by linarith [hz.1]),
    smoothTransition.one_of_one_le hr, smoothTransition.one_of_one_le (by linarith [hz.1]),
    smoothTransition.one_of_one_le (by linarith [hz.2])]
  simp

/-- *The PSS plane pieces do not depend on the neck length.* If {lean}`J q` has period one in $`t`,
then beyond the neck of length $`L \ge 0` the capped structure on the end {lean}`q` is the structure
with $`L = 0` translated by {lean}`L` along the end. -/
theorem cappedAlmostComplex_cylindricalEndLift_add_endSign_mul (h₀ : ω.Compatible J₀)
    (hJp : Function.Periodic (J q) 1) (r : ℝ) (hL : 0 ≤ L) {z : ℂ}
    (hz : 2 ≤ q.endSign * z.re) (x : M) :
    cappedAlmostComplex h₀ J hJ r L (q.cylindricalEndLift (z + ↑(q.endSign * L))) x =
      cappedAlmostComplex h₀ J hJ r 0 (q.cylindricalEndLift z) x := by
  have hs : q.endSign * q.endSign = 1 := by
    rcases q.endSign_eq_one_or_eq_neg_one with h | h <;> rw [h] <;> norm_num
  have hre : q.endSign * (z + ↑(q.endSign * L)).re = q.endSign * z.re + L := by
    rw [Complex.add_re, Complex.ofReal_re, mul_add, ← mul_assoc, hs, one_mul]
  have h₁ : 1 ≤ q.endSign * z.re - 1 := by linarith
  have h₁L : 1 ≤ q.endSign * z.re + L - 1 := by linarith
  refine h₀.eq_of_cayley_eq (tames_cappedAlmostComplex h₀ r L _ x)
    (tames_cappedAlmostComplex h₀ r 0 _ x) ?_
  rw [cayley_cappedAlmostComplex_cylindricalEndLift_of_pos h₀ hJp r L (by rw [hre]; linarith),
    cayley_cappedAlmostComplex_cylindricalEndLift_of_pos h₀ hJp r 0 (by linarith), hre,
    smoothTransition.one_of_one_le h₁L, smoothTransition.one_of_one_le h₁,
    Complex.add_im, Complex.ofReal_im, add_zero]
  ring_nf

/-- *The PSS plane pieces in coordinates independent of the neck length.* If {lean}`J q` has period
one in $`t`, then at the center $`c_q` of the end {lean}`q`, its pole for an input end, and at every
point beyond the neck, where the signed longitudinal coordinate is at least $`2`, the capped
structure with neck length $`L \ge 0` at the translate
{lean}`TauCeti.ThricePuncturedSphere.Puncture.endShift q L w` is the structure with $`L = 0` at
{lean}`w`. -/
theorem cappedAlmostComplex_endShift (h₀ : ω.Compatible J₀) (hJp : Function.Periodic (J q) 1)
    (r : ℝ) (hL : 0 ≤ L) {w : ℂ} (hw : w = q.endCenter ∨ 2 ≤ q.endSign * (q.endCoord w).re)
    (x : M) :
    cappedAlmostComplex h₀ J hJ r L (q.endShift L w) x = cappedAlmostComplex h₀ J hJ r 0 w x := by
  rcases hw with rfl | hw
  · -- Both structures are `J₀` at the center `0` or `1`, which lies outside every truncation.
    have h (L' : ℝ) := cappedAlmostComplex_eq_base_of_notMem_truncation (J := J) (hJ := hJ) h₀ r
      (notMem_truncation_of_eq_zero_or_eq_one q.endCenter_eq_zero_or_eq_one (L' + 3)) x
    rw [endShift_endCenter, h, h]
  · have hc : w ≠ q.endCenter :=
      q.ne_endCenter_of_endSign_mul_re_endCoord_pos (two_pos.trans_le hw)
    have key := cappedAlmostComplex_cylindricalEndLift_add_endSign_mul (hJ := hJ) h₀ hJp r hL hw x
    rwa [cylindricalEndLift_add_endSign_mul, q.cylindricalEndLift_endCoord hc] at key

/-- *The PSS plane pieces are negative planes.* If {lean}`J q` has period one in $`t` and
$`r \ge 1`, then at the point of the end {lean}`q` with end coordinates $`\pm(z + L + 4)`, where
$`\operatorname{Re} z + L \ge -2`, the capped structure is the negative plane structure of the end
family $`t \mapsto J q (\pm t)` at the point with end coordinates {lean}`z` of the end at $`\infty`.
Both are the inverse Cayley transform of
$`\beta(-\operatorname{Re} z - 1) \cdot \operatorname{cayley}(J(q, \pm\operatorname{Im} z, x))`,
which does not depend on {lean}`L`. -/
theorem cappedAlmostComplex_cylindricalEndLift_endSign_mul_add (h₀ : ω.Compatible J₀)
    (hJp : Function.Periodic (J q) 1) (hr : 1 ≤ r) {z : ℂ} (hz : -2 ≤ z.re + L) (x : M) :
    cappedAlmostComplex h₀ J hJ r L (q.cylindricalEndLift (q.endSign * (z + ↑(L + 4)))) x =
      negativePlaneAlmostComplex h₀ (fun t ↦ J q (q.endSign * t)) (fun t ↦ hJ q _)
        (inf.cylindricalEndLift z) x := by
  have hre : q.endSign * (↑q.endSign * (z + ↑(L + 4))).re = z.re + L + 4 := by
    simp [← mul_assoc, add_assoc]
  have him : (↑q.endSign * (z + ↑(L + 4))).im = q.endSign * z.im := by simp
  refine h₀.eq_of_cayley_eq (tames_cappedAlmostComplex h₀ r L _ x)
    (tames_negativePlaneAlmostComplex h₀ _ x) ?_
  -- The translation by `L + 4` turns the neck profile into the transition `β(-Re z - 1)`.
  have hs : L + 3 - (z.re + L + 4) = -z.re - 1 := by ring
  rw [cayley_cappedAlmostComplex_cylindricalEndLift_of_pos h₀ hJp r L (by rw [hre]; linarith),
    hre, him, smoothTransition.one_of_one_le hr, smoothTransition.one_of_one_le (by linarith),
    one_mul, one_mul, hs]
  rcases lt_or_ge z.re 0 with hz₀ | hz₀
  · -- On the end of the plane the negative plane structure is given by the same formula.
    have hJp' : Function.Periodic (fun t ↦ J q (q.endSign * t)) 1 := by
      rcases q.endSign_eq_one_or_eq_neg_one with h | h <;> intro t <;> simp only [h]
      · simpa using hJp t
      · simpa [mul_add, ← sub_eq_add_neg] using hJp.sub_eq (-t)
    rw [cayley_negativePlaneAlmostComplex_cylindricalEndLift_of_neg h₀ hJp' hz₀]
  · -- Near the pole both structures are the base structure.
    have hn : ‖inf.cylindricalEndLift z‖ ≤ 2 * Real.exp (2 * π) := by
      rw [cylindricalEndLift_inf, norm_mul, Complex.norm_exp, Complex.norm_ofNat]
      gcongr
      simp only [Complex.mul_re, Complex.neg_re, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith [Real.pi_pos]
    rw [negativePlaneAlmostComplex_eq_of_norm_le h₀ hn, AlmostComplexStructure.cayley_self,
      smoothTransition.zero_of_nonpos (by linarith), zero_smul]

/-- *The structure is the pair-of-pants structure up to the necks.* For $`r \ge 1`, at points where
the signed longitudinal coordinate of every end is at most $`L + 2`, such as the points of the
truncation $`S_{L + 2}`, the capped structure is the pair-of-pants structure. -/
theorem cappedAlmostComplex_eq_pairOfPantsAlmostComplex (h₀ : ω.Compatible J₀) (hr : 1 ≤ r)
    {w : ℂ} (hw : ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ L + 2) (x : M) :
    cappedAlmostComplex h₀ J hJ r L w x = pairOfPantsAlmostComplex h₀ J hJ w x := by
  refine h₀.eq_of_cayley_eq (tames_cappedAlmostComplex h₀ r L w x)
    (tames_pairOfPantsAlmostComplex h₀ w x) ?_
  rw [cayley_cappedAlmostComplex, cayley_pairOfPantsAlmostComplex,
    smoothTransition.one_of_one_le hr, one_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq : 1 ≤ L + 3 - q.endSign * (q.endCoord w).re := by linarith [hw q]
  rw [smoothTransition.one_of_one_le hq, mul_one]

end Algebraic

/-! ### Smoothness -/

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {J : Puncture → ℝ → M → AlmostComplexStructure V} {hJ : ∀ q t x, ω.Tames (J q t x)}
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- The term of the end {lean}`q` in the Cayley coordinate of the capped structure is smooth jointly
in the cutoff parameter {lean}`r`, the neck length {lean}`L`, the point $`w \in \mathbb{C}` and the
parameter {lean}`x`, also at the center of the end, where it vanishes nearby. -/
private theorem contMDiffAt_cappedWeight_smul_cayley (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t x, ω.Tames (J q t x)) {n : ℕ∞} (hJp : ∀ q, Function.Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V →L[ℝ] V) n
      (fun p : ℝ × M => (J q p.1 p.2).toLinearMap.toContinuousLinearMap))
    (q : Puncture) (w : ℂ) (r L : ℝ) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ, V →L[ℝ] V) n
      (fun p : ℂ × ((ℝ × ℝ) × M) => cappedWeight p.2.1.1 p.2.1.2 q p.1 •
        LinearMap.toContinuousLinearMap (J₀.cayley (J q (q.endCoord p.1).im p.2.2)))
      (w, (r, L), x) := by
  by_cases hw : w = q.endCenter
  · -- Near the center of the end, its weight vanishes identically.
    subst hw
    refine contMDiffAt_const (c := (0 : V →L[ℝ] V)).congr_of_eventuallyEq ?_
    have hproj : Tendsto (fun p : ℂ × ((ℝ × ℝ) × M) => (p.1, p.2.1.2))
        (𝓝 (q.endCenter, (r, L), x)) (𝓝 (q.endCenter, L)) :=
      (continuous_fst.prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_snd))).tendsto _
    filter_upwards [hproj.eventually
      (eventually_cappedWeight_eq_zero q.endCenter_eq_zero_or_eq_one L)] with p hp
    simp [hp]
  -- Away from the center, the weight and the Cayley transform of the end structure, read at
  -- the angular coordinate, are smooth.
  have hpar : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ, ℝ × ℝ) n
      (fun p : ℂ × ((ℝ × ℝ) × M) => p.2.1) (w, (r, L), x) :=
    contMDiffAt_fst.comp _ contMDiffAt_snd
  have hFp : Function.Periodic
      (fun t (p : (ℝ × ℝ) × M) => LinearMap.toContinuousLinearMap (J₀.cayley (J q t p.2))) 1 :=
    fun t => by simp only [hJp q t]
  have hK : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ, V →L[ℝ] V) n
      (fun p : ℂ × ((ℝ × ℝ) × M) =>
        LinearMap.toContinuousLinearMap (J₀.cayley (J q (q.endCoord p.1).im p.2.2)))
      (w, (r, L), x) :=
    q.contMDiffAt_comp_im_endCoord hFp
      ((h₀.tames.contMDiff_cayley (J := fun p : ℝ × M => J q p.1 p.2)
        (fun p => hJ q p.1 p.2) (hJs q)).comp
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))) hw ((r, L), x)
  exact (contMDiffAt_cappedWeight (contDiff_fst.contMDiff.contMDiffAt.comp _ hpar)
    (contDiff_snd.contMDiff.contMDiffAt.comp _ hpar) contMDiffAt_fst q hw).smul hK

/-- *The structure is smooth.* For families $`J(q, t, x)` of {lean}`ω`-tame structures which have
period one in $`t` and are $`C^n` on $`\mathbb{R} \times M`, the capped structure is $`C^n` jointly
in the cutoff parameter $`r`, the neck length $`L`, the point $`w \in \mathbb{C}`, including the
poles $`0` and $`1`, and the parameter {lean}`x`. -/
theorem contMDiff_cappedAlmostComplex (h₀ : ω.Compatible J₀) {n : ℕ∞}
    (hJp : ∀ q, Function.Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V →L[ℝ] V) n
      (fun p : ℝ × M => (J q p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    ContMDiff (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ, V →L[ℝ] V) n
      (fun p : ℂ × ((ℝ × ℝ) × M) => LinearMap.toContinuousLinearMap
        (cappedAlmostComplex h₀ J hJ p.2.1.1 p.2.1.2 p.1 p.2.2).toLinearMap) := by
  rintro ⟨w, ⟨r, L⟩, x⟩
  exact contMDiffAt_endWeightedAlmostComplex h₀ (w := Prod.fst)
    (x := fun p : ℂ × ((ℝ × ℝ) × M) => p.2.2) (contMDiffAt_finsetSum fun q _ =>
      contMDiffAt_cappedWeight_smul_cayley h₀ hJ hJp hJs q w r L x)

end Smooth

section SmoothNormed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {J : Puncture → ℝ → V → AlmostComplexStructure V} {hJ : ∀ q t x, ω.Tames (J q t x)}

/-- On a vector space, the capped structure with fixed parameters {lean}`r` and {lean}`L`, read in
the real coordinates of $`\mathbb{C}`, is $`C^n` jointly in the domain and target points. -/
theorem contDiff_cappedAlmostComplex_equivRealProdCLM (h₀ : ω.Compatible J₀) {n : ℕ∞}
    (hJp : ∀ q, Function.Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ n fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (r L : ℝ) :
    ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ (cappedAlmostComplex h₀ J hJ r L
      (Complex.equivRealProdCLM.symm p.1) p.2).toLinearMap.toContinuousLinearMap := by
  have hg : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × V) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, V))) n
      fun p : (ℝ × ℝ) × V ↦ (Complex.equivRealProdCLM.symm p.1, ((r, L), p.2)) :=
    (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).contMDiff.prodMk
      (contMDiff_const.prodMk contDiff_snd.contMDiff)
  exact ((contMDiff_cappedAlmostComplex h₀ hJp
    fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hJs q).contMDiff).comp hg).contDiff

end SmoothNormed

/-! ### The comparison family -/

section Family

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}

/-- The comparison family of almost complex structures on the three-pole sphere: the capped
structure with cutoff parameter $`3R - 1` and the neck length
{forward_lean}`L = TauCeti.Floer.comparisonNeckLength R`. It is the domain-independent {lean}`J₀`
for $`R \le 1/3`, is switched on for $`1/3 \le R \le 2/3`, and its necks grow without bound as
$`R \to \infty`. -/
def cappedComparisonAlmostComplex (h₀ : ω.Compatible J₀)
    (J : Puncture → ℝ → M → AlmostComplexStructure V) (hJ : ∀ q t x, ω.Tames (J q t x))
    (R : ℝ) : ℂ → M → AlmostComplexStructure V :=
  cappedAlmostComplex h₀ J hJ (3 * R - 1) (comparisonNeckLength R)

variable {J : Puncture → ℝ → M → AlmostComplexStructure V} {hJ : ∀ q t x, ω.Tames (J q t x)}
  {R : ℝ}

theorem cappedComparisonAlmostComplex_def (h₀ : ω.Compatible J₀) (R : ℝ) :
    cappedComparisonAlmostComplex h₀ J hJ R =
      cappedAlmostComplex h₀ J hJ (3 * R - 1) (comparisonNeckLength R) :=
  (rfl)

/-- The structures of the comparison family are {lean}`ω`-compatible when the structures on the ends
are. -/
theorem compatible_cappedComparisonAlmostComplex (h₀ : ω.Compatible J₀)
    (hJc : ∀ q t x, ω.Compatible (J q t x)) (R : ℝ) (w : ℂ) (x : M) :
    ω.Compatible (cappedComparisonAlmostComplex h₀ J hJ R w x) :=
  compatible_cappedAlmostComplex h₀ hJc _ _ w x

/-- For $`R \le 1/3`, in particular at the start $`R = 0` of the family, the structure is the
domain-independent base structure {lean}`J₀`. -/
theorem cappedComparisonAlmostComplex_of_le (h₀ : ω.Compatible J₀) (hR : R ≤ 1 / 3) (w : ℂ)
    (x : M) : cappedComparisonAlmostComplex h₀ J hJ R w x = J₀ :=
  cappedAlmostComplex_of_nonpos h₀ (by linarith) _ w x

/-- The family is constant on the collar $`2/3 \le R \le 3/2`, where the structure is fully switched
on and has no necks. -/
theorem cappedComparisonAlmostComplex_of_mem_Icc (h₀ : ω.Compatible J₀)
    (hR : R ∈ Icc (2 / 3 : ℝ) (3 / 2)) :
    cappedComparisonAlmostComplex h₀ J hJ R = cappedAlmostComplex h₀ J hJ 1 0 := by
  rw [cappedComparisonAlmostComplex_def, comparisonNeckLength_of_le hR.2,
    cappedAlmostComplex_of_one_le h₀ (by linarith [hR.1])]

/-- For $`R \ge 2` the structure is fully switched on and has necks of length $`R - 1`. -/
theorem cappedComparisonAlmostComplex_of_two_le (h₀ : ω.Compatible J₀) (hR : 2 ≤ R) :
    cappedComparisonAlmostComplex h₀ J hJ R = cappedAlmostComplex h₀ J hJ 1 (R - 1) := by
  rw [cappedComparisonAlmostComplex_def, comparisonNeckLength_of_ge hR,
    cappedAlmostComplex_of_one_le h₀ (by linarith)]

/-- On the truncation $`S_T`, for $`R \ge 2` with $`T \le R + 1`, the structure is the capped
structure with neck length {lean}`T`: both are the pair-of-pants structure there. -/
theorem cappedComparisonAlmostComplex_eq_cappedAlmostComplex_of_mem_truncation
    (h₀ : ω.Compatible J₀) {T : ℝ} (hR : 2 ≤ R) (hRT : T ≤ R + 1) {w : ℂ}
    (hw : w ∈ truncation T) (x : M) :
    cappedComparisonAlmostComplex h₀ J hJ R w x = cappedAlmostComplex h₀ J hJ 1 T w x := by
  have hσ {L : ℝ} (hL : T ≤ L + 2) (q : Puncture) : q.endSign * (q.endCoord w).re ≤ L + 2 :=
    ((mem_truncation.1 hw).2.2 q).trans hL
  rw [cappedComparisonAlmostComplex_of_two_le h₀ hR,
    cappedAlmostComplex_eq_pairOfPantsAlmostComplex h₀ le_rfl (hσ (by linarith)),
    cappedAlmostComplex_eq_pairOfPantsAlmostComplex h₀ le_rfl (hσ (by linarith))]

end Family

section FamilySmooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {J : Puncture → ℝ → M → AlmostComplexStructure V} {hJ : ∀ q t x, ω.Tames (J q t x)}
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- *The comparison family is smooth* jointly in the family parameter $`R`, the point
$`w \in \mathbb{C}` and the parameter {lean}`x`. -/
theorem contMDiff_cappedComparisonAlmostComplex (h₀ : ω.Compatible J₀) {n : ℕ∞}
    (hJp : ∀ q, Function.Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V →L[ℝ] V) n
      (fun p : ℝ × M => (J q p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    ContMDiff (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, V →L[ℝ] V) n
      (fun p : ℂ × (ℝ × M) => LinearMap.toContinuousLinearMap
        (cappedComparisonAlmostComplex h₀ J hJ p.2.1 p.1 p.2.2).toLinearMap) := by
  have hr : ContDiff ℝ n fun R : ℝ => 3 * R - 1 := by fun_prop
  have hrL : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) n fun R => (3 * R - 1, comparisonNeckLength R) :=
    (hr.prodMk contDiff_comparisonNeckLength).contMDiff
  have hg : ContMDiff (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ × ℝ).prod I)) n
      fun p : ℂ × (ℝ × M) => (p.1, ((3 * p.2.1 - 1, comparisonNeckLength p.2.1), p.2.2)) :=
    contMDiff_fst.prodMk ((hrL.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  -- Unfold the family before comparing the two functions: unifying them up to definitional
  -- equality, with the family folded, does not terminate in reasonable time.
  convert (contMDiff_cappedAlmostComplex (hJ := hJ) h₀ hJp hJs).comp hg using 1
  funext p
  simp only [Function.comp_apply, cappedComparisonAlmostComplex_def]

end FamilySmooth

section FamilySmoothNormed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {J : Puncture → ℝ → V → AlmostComplexStructure V}

/-- The comparison family, read in the plane chart, is $`C^n` jointly in the family parameter $`R`,
the real coordinates of $`\mathbb{C}` and the target point, for $`C^n` families of structures on the
ends. -/
theorem contDiff_cappedComparisonAlmostComplex (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t x, ω.Tames (J q t x)) {n : ℕ∞} (hJp : ∀ q, Function.Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ n fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap) :
    ContDiff ℝ n fun p : ℝ × ((ℝ × ℝ) × V) ↦ (cappedComparisonAlmostComplex h₀ J hJ p.1
      (Complex.equivRealProdCLM.symm p.2.1) p.2.2).toLinearMap.toContinuousLinearMap := by
  have hg : ContMDiff 𝓘(ℝ, ℝ × ((ℝ × ℝ) × V)) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))) n
      fun p : ℝ × ((ℝ × ℝ) × V) ↦ (Complex.equivRealProdCLM.symm p.2.1, (p.1, p.2.2)) :=
    (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_fst.comp contDiff_snd)).contMDiff.prodMk
      (contDiff_fst.contMDiff.prodMk (contDiff_snd.comp contDiff_snd).contMDiff)
  exact ((contMDiff_cappedComparisonAlmostComplex h₀ hJp
    fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hJs q).contMDiff).comp hg).contDiff

/-- A member {lean}`R` of the comparison family, read in the plane chart, is $`C^n` jointly in the
real coordinates of $`\mathbb{C}` and the target point, for $`C^n` families of structures on the
ends. -/
theorem contDiff_cappedComparisonAlmostComplex_equivRealProdCLM (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t x, ω.Tames (J q t x)) {n : ℕ∞} (hJp : ∀ q, Function.Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ n fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (R : ℝ) :
    ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ (cappedComparisonAlmostComplex h₀ J hJ R
      (Complex.equivRealProdCLM.symm p.1) p.2).toLinearMap.toContinuousLinearMap :=
  (contDiff_cappedComparisonAlmostComplex h₀ hJ hJp hJs).comp (contDiff_const.prodMk contDiff_id)

end FamilySmoothNormed

end TauCeti.Floer
