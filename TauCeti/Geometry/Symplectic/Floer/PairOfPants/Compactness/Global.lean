/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Geometry.Symplectic.Floer.Compactness.EndWindow
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Recentered
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of Floer pairs of pants on the whole domain

Let $`K_H` be the pair-of-pants perturbation {name}`TauCeti.Floer.pairOfPantsPerturbation` of
period-one $`C^3` Hamiltonians $`H_q` with $`|H_q| \le B_q` on the three ends of
$`S = \mathbb{C} \setminus \{0, 1\}`, with values in a symplectic vector space $`(V, \omega)`, and
let $`J(z, x)` be a $`C^2` family of $`\omega`-tame almost complex structures on $`S \times V` which
is cylindrical on the ends: beyond some height $`T_0` on the end $`q` it is $`J_q(t, x)` in the end
coordinates, for a $`C^2` family $`J_q` of $`\omega`-tame structures.

Gromov–Floer compactness off finitely many bubbling points is known on one compact window of $`S` at
a time, and on the translates of one window of an end in its positive end chart, with a threshold
that does not depend on the translation; in the namespace {name}`TauCeti.SymplecticForm`, these are
{name (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPantsPerturbation)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPantsPerturbation`
and
{name (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_positiveEndChart`.
This file assembles them into the statement on all of $`S`, in the same namespace,
{forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_thricePuncturedSphereReal)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_thricePuncturedSphereReal`:
there is a threshold $`\delta > 0` such that every sequence of Floer solutions $`u_k : S \to K`, for
a compact $`K \subseteq V`, with action differences $`a_k(0) + a_k(1) - a_k(\infty) \le A` has a
subsequence converging locally uniformly on $`S \setminus Z` for a finite set $`Z \subseteq S` with
$`\#Z \cdot \delta \le A + B_0 + B_1 + B_\infty`, and every disc about a point of $`Z` eventually
carries energy at least $`\delta`.

The domain $`S` is covered by countably many windows: the core
$`\{z \in S \mid \pm s_q(z) < T + 2 \text{ for every end } q\}`, inside the compact truncation
$`S_{T + 2}`, where $`T = \max T_0 2`, and on each end $`q` the images under
$`z \mapsto \varphi'_q(z + (m, 0))`, for $`m \in \mathbb{N}`, of the two windows
$`(T + 1, T + 3) \times (-2/5, 2/5)` and $`(T + 1, T + 3) \times (1/10, 9/10)` of the positive end
chart $`\varphi'_q` ({name}`TauCeti.Floer.positiveEndChart`). Since $`\varphi'_q` is an open map,
injective on bands of angular width one, locally uniform convergence of $`u_k \circ \varphi'_q` on a
window is locally uniform convergence of $`u_k` on its image
({name}`TendstoLocallyUniformlyOn.image_of_isOpenMap`), and the energy of $`u_k \circ \varphi'_q`
over a part of a window is the energy of $`u_k` over its image
({name}`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq`). The
thresholds of the windows are bounded below, since on each end the windows are translates of two
fixed windows, so the diagonal argument of
{name}`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion` applies with the energy
measures of the $`u_k` on $`S`.

*A closed manifold target.* The same holds for solutions $`u_k : S \to M` in a closed manifold $`M`
with a nondegenerate two-form $`\omega`, such as a closed symplectic manifold, with no condition on
where they take their values, and for families. In the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical`
treats perturbations $`K_p` and structures $`J_p` depending on a parameter $`p` in a compact window
$`C` of a finite-dimensional space, $`C^2` in the charts of $`M` jointly in $`(p, z)`, which are
cylindrical on the ends with data independent of $`p`: beyond $`T_0` on the end $`q`,
$`K_p = H_q(t) dt` and $`J_p = J_q(t)`. Solutions for parameters $`p_k \in C` of energy at most $`E`
have a subsequence whose parameters converge in $`C` and which converges on $`S` off a finite set
$`Z` with $`\#Z \cdot \delta \le E`. This is the form of compactness that the families of the
pair-of-pants product take on $`S` over a compact window of parameters, for instance the
continuation family with bounded neck positions. The pair of pants itself is the case of a one-point
parameter space,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_thricePuncturedSphereReal)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_thricePuncturedSphereReal`,
for solutions of topological energy
$`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_k(q)(t))\,dt \le A`, whose energy is then finite
and need not be assumed so.

Some families move their output end: the input-exchange family behind graded commutativity is
cylindrical beyond $`T_0` in the end chart of the output end recentred at the parameter $`c`, not in
the end chart at $`\infty`. The family theorem above is the case $`a = 0` of
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_recentered)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_recentered`,
in which the output end is recentred at a point $`a(p)` of the real axis depending continuously on
the parameter: beyond $`T_0` on the output end, $`w \mapsto K_p(w + a(p))` is $`H_{\infty}(t) dt`
and $`J_p` is $`J_{\infty}(t)` in the end chart moved by $`a(p)`. The centres are bounded on $`C`,
so beyond a height $`T` that only depends on that bound the moved end charts stay in $`S`. Once the
parameters converge to $`p_0`, the windows of the output end are taken in the end chart moved by
$`a(p_0)`, and the core is the rest of $`S` near the input ends and within a fixed distance of
$`a(p_0)`, inside a compact truncation of $`S` that does not depend on $`p_0`. On an end window the
solutions are read through the translates $`w \mapsto u_k(w + a(p_k))`, which are defined on
$`S - a(p_k)` and solve the cylindrical equation of the end (the end theorems apply to solutions on
any open set containing the end), and then moved back: locally uniform convergence to a continuous
limit survives the converging translations ({name}`TendstoLocallyUniformlyOn.comp_sub_of_tendsto`),
and so does the concentration of energy at the bubbling points. This single-end estimate is proved
in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Recentered`.

The steps shared by the broken limits of such families are stated here once. At most $`A / \delta`
points of $`Z` carry mass at least $`\delta` when the energy of the limit off $`Z` plus these masses
is at most $`A`, since the energy density of a solution for tame structures is nonnegative
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le`).
And far out on an output end recentred at converging centres $`c_n \to c_0`, maps converging locally
uniformly on an open set containing the points recentred at $`c_0` converge at the points recentred
at $`c_n` ({forward}`TauCeti.Floer.eventually_tendsto_endChart_inf_add`); their loops along that end
are read through the end lift by {forward}`TauCeti.Floer.tendsto_ofReal_add_cylindricalEndLift_inf`.

As in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Closed`, whose theorems on
the core window and on the translated end windows replace those of a vector space, sizes in $`M` are
measured through an injective $`C^1` map $`e : M \to F` into a normed space, such as the Whitney
embedding. On the core the family theorem takes uniform tameness with respect to $`e` and bounds on
the pushforwards through $`e` of the Hamiltonian vector fields as hypotheses over compact parts of
$`S`; for the pair of pants they hold by compactness
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le)}`exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le`).
On the ends the constants are derived: the end Hamiltonians are periodic on a compact manifold, and
beyond $`T_0` the structures are those of the circle $`t \mapsto \varphi_q(\pm T, t)` of $`S`, moved
by $`a(p)` on the output end, for any parameter $`p`, so they are $`C^2` in the charts of $`M` and
one constant $`c > 0` with $`c \|de(v)\|^2 \le \omega(v, J v)` serves the core and these circles,
which form a compact part of $`S`. The threshold of the end windows depends only on the end data
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_comp_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_comp_positiveEndChart`),
so it does not change along the family. The diagonal argument runs with the readings $`e \circ u_k`,
whose energy on a window of an end is the energy of $`u_k` on its image
({name}`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq`), and
the limit is read back in $`M` through $`e`
({name}`TendstoLocallyUniformlyOn.exists_tendsto_of_comp`): the solutions converge locally uniformly
after applying $`e`, and pointwise in $`M`. The windows also give bounds on the energy densities
near every point off their bubbling points; read on $`S` through the Jacobian of the end chart
({name}`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_positiveEndChart`), they pass through the
diagonal argument ({name}`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le`),
so the energy densities are eventually bounded near every point of $`S \setminus Z`. For smooth
solutions of the pair-of-pants theorem, these bounds make the limit a $`C^1` Floer solution on
$`S \setminus Z`, in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity`.

Energy that escapes along the ends is not seen by the limit: this is the breaking of Floer
cylinders off the ends, which is not treated here, nor are the bubbles at the points of $`Z`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SymplecticForm

open Floer

/-- The offset of the end {lean}`q` in a family whose output end is recentred at
$`a \in \mathbb{R}`: the translation $`(a, 0)` on the output end, and $`0` on the two input ends. -/
private def endOffset (a : ℝ) (q : Puncture) : ℝ × ℝ := if q = .inf then (a, 0) else 0

private theorem endOffset_inf (a : ℝ) : endOffset a .inf = (a, 0) := by simp [endOffset]

private theorem endOffset_of_ne {a : ℝ} {q : Puncture} (hq : q ≠ .inf) : endOffset a q = 0 := by
  simp [endOffset, hq]

private theorem endOffset_zero (q : Puncture) : endOffset 0 q = 0 := by
  unfold endOffset
  split_ifs <;> rfl

/-- The points of $`S` whose signed longitudinal coordinate on each input end is below {lean}`c` and
which lie in the open disc of radius $`2 \exp(2\pi c)` about {lean}`a` form an open set. -/
private theorem isOpen_setOf_forall_fst_positiveEndCoord_lt_and_norm_sub_lt (c a : ℝ) :
    IsOpen {z | z ∈ thricePuncturedSphereReal ∧
      (∀ q, q ≠ .inf → (positiveEndCoord q z).1 < c) ∧
        ‖equivRealProdCLM.symm z - a‖ < 2 * Real.exp (2 * Real.pi * c)} := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨hzS, hz, hza⟩ ↦ ?_
  refine (isOpen_thricePuncturedSphereReal.eventually_mem hzS).and
    ((eventually_all.2 fun q ↦ ?_).and ?_)
  · by_cases hq : q = .inf
    · exact .of_forall fun _ h ↦ absurd hq h
    · exact ((continuousAt_fst_positiveEndCoord q (Puncture.ne_endCenter
        (mem_thricePuncturedSphereReal_iff.1 hzS) q)).eventually_lt continuousAt_const
          (hz q hq)).mono fun _ h _ ↦ h
  · exact ((equivRealProdCLM.symm.continuous.sub continuous_const).norm.continuousAt).eventually_lt
      continuousAt_const hza

/-- Beyond $`T \ge |a|` on the end {lean}`q`, the positive end chart moved by the offset of
{lean}`q` for the output end recentred at {lean}`a` maps into $`S`. -/
private theorem positiveEndChart_add_endOffset_mem {T a : ℝ} (hT : 0 ≤ T) (ha : |a| ≤ T)
    (q : Puncture) {ζ : ℝ × ℝ} (hζ : T < ζ.1) :
    positiveEndChart q ζ + endOffset a q ∈ thricePuncturedSphereReal := by
  by_cases hq : q = .inf
  · subst hq
    refine mem_thricePuncturedSphereReal_of_two_le_norm ?_
    rw [endOffset_inf, TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero,
      positiveEndChart_mk, equivRealProdCLM_symm_endChart]
    have hφ := Puncture.two_mul_exp_le_norm_cylindricalEndLift_inf (R := ζ.1)
      (z := equivRealProdCLM.symm (Puncture.endSign .inf * ζ.1, Puncture.endSign .inf * ζ.2))
      (by simp)
    have hexp := Real.add_one_le_exp (2 * Real.pi * ζ.1)
    have hn := norm_sub_norm_le (Puncture.inf.cylindricalEndLift
      (equivRealProdCLM.symm (Puncture.endSign .inf * ζ.1, Puncture.endSign .inf * ζ.2)))
      (-(a : ℂ))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hn
    nlinarith [Real.two_le_pi]
  · rw [endOffset_of_ne hq, add_zero]
    exact positiveEndChart_mem_thricePuncturedSphereReal (hT.trans_lt hζ)

/-- The windows covering $`S` for an output end recentred at $`a \in \mathbb{R}`: the core, the
points of $`S` whose signed longitudinal coordinate on each input end is below $`T + 2` and which
lie in the open disc of radius $`2 \exp (2\pi (T + 2))` about {lean}`a`, and on each end $`q` the
images of the end windows under $`y \mapsto \varphi'_q(y + (m, 0))`, for $`m \in \mathbb{N}`, moved
by the offset of $`q`. For $`a = 0` the core is the set of points of $`S` whose signed longitudinal
coordinate on every end is below $`T + 2`. -/
private noncomputable def window (T a : ℝ) : Option (Puncture × ℕ × Bool) → Set (ℝ × ℝ)
  | none => {z | z ∈ thricePuncturedSphereReal ∧
      (∀ q, q ≠ .inf → (positiveEndCoord q z).1 < T + 2) ∧
        ‖equivRealProdCLM.symm z - a‖ < 2 * Real.exp (2 * Real.pi * (T + 2))}
  | some (q, m, b) =>
    (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0)) + endOffset a q) '' endWindow T b

/-- An end window is the image of an end window of the cylinder under the positive end chart
moved by the offset of the end. -/
private theorem window_some (T a : ℝ) (q : Puncture) (m : ℕ) (b : Bool) :
    window T a (some (q, m, b)) =
      (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0)) + endOffset a q) '' endWindow T b :=
  (rfl)

/-- The end windows are mapped into $`S`. -/
private theorem positiveEndChart_add_mem {T : ℝ} (hT : 0 ≤ T) (q : Puncture) (m : ℕ) {b : Bool}
    {y : ℝ × ℝ} (hy : y ∈ endWindow T b) :
    positiveEndChart q (y + ((m : ℝ), 0)) ∈ thricePuncturedSphereReal :=
  positiveEndChart_mem_thricePuncturedSphereReal <| hT.trans_lt
    (endWindow_add_mem_Ioi_prod_Ioo le_rfl (Nat.cast_nonneg m) hy).1

/-- For an output end that is not recentred, the end windows are the images of the end windows
under $`y \mapsto \varphi'_q(y + (m, 0))`. -/
private theorem window_zero_some (T : ℝ) (q : Puncture) (m : ℕ) (b : Bool) :
    window T 0 (some (q, m, b)) =
      (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' endWindow T b := by
  simp only [window_some, endOffset_zero, add_zero]

/-- The windows are open, since the positive end charts are open maps. -/
private theorem isOpen_window (T a : ℝ) (i : Option (Puncture × ℕ × Bool)) :
    IsOpen (window T a i) := by
  rcases i with _ | ⟨q, m, b⟩
  · exact isOpen_setOf_forall_fst_positiveEndCoord_lt_and_norm_sub_lt _ _
  · exact ((Homeomorph.addRight (endOffset a q)).isOpenMap.comp ((isOpenMap_positiveEndChart q).comp
      (Homeomorph.addRight ((m : ℝ), (0 : ℝ))).isOpenMap)) _ (isOpen_endWindow T b)

/-- The core window lies in the compact truncation $`S_{T + 2 + A}` for every bound $`A \ge |a|`. -/
private theorem window_none_subset {T a A : ℝ} (hT : 0 ≤ T) (hA : |a| ≤ A) :
    window T a none ⊆ equivRealProdCLM.symm ⁻¹' truncation (T + 2 + A) := by
  refine subset_preimage_truncation_of_isOpen (isOpen_window T a none) fun z hz q ↦ ?_
  by_cases hq : q = .inf
  · subst hq
    by_contra h
    -- Off the disc about `0` of radius `2 exp (2π (T + 2 + A))`, the point is too far from `a`.
    have h0 : equivRealProdCLM.symm z ≠ 0 := (mem_thricePuncturedSphereReal_iff.1 hz.1).1
    have hlt := (lt_fst_positiveEndCoord_inf_iff h0).1 (not_le.1 h)
    have hn := norm_sub_norm_le (equivRealProdCLM.symm z) (a : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at hn
    have he1 : 1 ≤ Real.exp (2 * Real.pi * (T + 2)) := Real.one_le_exp (by positivity)
    have he2 := Real.add_one_le_exp (2 * Real.pi * A)
    rw [show 2 * Real.pi * (T + 2 + A) = 2 * Real.pi * (T + 2) + 2 * Real.pi * A by ring,
      Real.exp_add] at hlt
    have hpA : 0 ≤ 2 * Real.pi * A := mul_nonneg (by positivity) ((abs_nonneg a).trans hA)
    have k1 := mul_le_mul_of_nonneg_left he2 (Real.exp_pos (2 * Real.pi * (T + 2))).le
    have k2 : 2 * Real.pi * A ≤ Real.exp (2 * Real.pi * (T + 2)) * (2 * Real.pi * A) :=
      le_mul_of_one_le_left hpA he1
    have k3 : A ≤ 2 * Real.pi * A := by nlinarith [Real.two_le_pi, (abs_nonneg a).trans hA]
    linarith [hz.2.2]
  · exact (hz.2.1 q hq).le.trans (by linarith [abs_nonneg a])

/-- The windows cover $`S` when $`|a| \le T`. -/
private theorem iUnion_window {T a : ℝ} (hT : 0 ≤ T) (ha : |a| ≤ T) :
    ⋃ i, window T a i = thricePuncturedSphereReal := by
  refine subset_antisymm (iUnion_subset fun i ↦ ?_) fun z hz ↦ ?_
  · rcases i with _ | ⟨q, m, b⟩
    · exact fun z hz ↦ hz.1
    · rintro _ ⟨y, hy, rfl⟩
      exact positiveEndChart_add_endOffset_mem hT ha q
        (endWindow_add_mem_Ioi_prod_Ioo le_rfl (Nat.cast_nonneg m) hy).1
  · by_cases hc : (∀ q, q ≠ .inf → (positiveEndCoord q z).1 < T + 2) ∧
        ‖equivRealProdCLM.symm z - a‖ < 2 * Real.exp (2 * Real.pi * (T + 2))
    · exact mem_iUnion.2 ⟨none, hz, hc⟩
    by_cases hin : ∃ q, q ≠ .inf ∧ T + 2 ≤ (positiveEndCoord q z).1
    · -- Far out on an input end.
      obtain ⟨q, hq, hqz⟩ := hin
      obtain ⟨m, b, y, hy, hyz⟩ := exists_mem_image_positiveEndChart_add
        (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) hqz
      exact mem_iUnion.2 ⟨some (q, m, b), y, hy, by
        simp only at hyz ⊢
        rw [endOffset_of_ne hq, add_zero, hyz]⟩
    · -- Far from `a`, so far out on the output end recentred at `a`.
      simp only [not_exists, not_and, not_le] at hin
      have hfar : 2 * Real.exp (2 * Real.pi * (T + 2)) ≤ ‖equivRealProdCLM.symm z - a‖ :=
        not_lt.1 fun h ↦ hc ⟨fun q hq ↦ hin q hq, h⟩
      set z' : ℝ × ℝ := z - (a, 0)
      have hz' : equivRealProdCLM.symm z' = equivRealProdCLM.symm z - a := by
        simp [z', map_sub, Complex.equivRealProdCLM_symm_apply]
      have h0 : equivRealProdCLM.symm z' ≠ 0 := by
        rw [hz']
        intro h
        rw [h, norm_zero] at hfar
        linarith [Real.exp_pos (2 * Real.pi * (T + 2))]
      have hs : T + 2 ≤ (positiveEndCoord .inf z').1 := le_of_forall_lt fun r hr ↦
        (lt_fst_positiveEndCoord_inf_iff h0).2 (by
          rw [hz']
          exact (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos]))
            two_pos).trans_le hfar)
      obtain ⟨m, b, y, hy, hyz⟩ :=
        exists_mem_image_positiveEndChart_add (by rwa [Puncture.endCenter_inf]) hs
      exact mem_iUnion.2 ⟨some (.inf, m, b), y, hy, by
        simp only at hyz ⊢
        rw [endOffset_inf, hyz, sub_add_cancel]⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ}

/-- *Bubbling points on a window of an end, read on $`S`.* Let $`g(y) = \varphi'_q(y + (m, 0))` be
the translated positive end chart of the end {lean}`q`, and let {lean}`Ω` be an open window whose
translate by $`(m, 0)` lies beyond {lean}`max T 0`, for $`T \ge 2`, in a band of angular width one.
If the end readings $`u_k \circ g` converge locally uniformly on {lean}`Ω \ Z` along {lean}`φ`, and
the energy {lean}`δ` concentrates in every disc about a point of $`Z \subseteq \Omega`, then $`u_k`
converges locally uniformly on $`g(\Omega) \setminus g(Z)` along {lean}`φ`, and every neighbourhood
of a point of $`g(Z)` eventually carries energy at least {lean}`δ` for the energy measure of $`u_k`
on $`S`. -/
private theorem concentration_and_tendstoLocallyUniformlyOn_image_positiveEndChart_add
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1) (hHd : ∀ q t, Differentiable ℝ (H q t))
    {u : ℕ → ℝ × ℝ → V} (hu : ∀ k, DifferentiableOn ℝ (u k) thricePuncturedSphereReal)
    {q : Puncture} {m : ℕ} {T t₀ : ℝ} (hT : 2 ≤ T) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hΩT : ∀ z ∈ Ω, z + ((m : ℝ), 0) ∈ Ioi (max T 0) ×ˢ Ioo t₀ (t₀ + 1)) {δ : ℝ} {φ : ℕ → ℕ}
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ Ω) {v : ℝ × ℝ → V}
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
      (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ u (φ n) (positiveEndChart q (z + ((m : ℝ), 0)))) y)
    (hv : TendstoLocallyUniformlyOn (fun n z ↦ u (φ n) (positiveEndChart q (z + ((m : ℝ), 0)))) v
      atTop (Ω \ ↑Z)) :
    (∀ z ∈ (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' ↑Z, ∀ N ∈ 𝓝 z,
      ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ (volume.restrict thricePuncturedSphereReal).withDensity
        (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) (u (φ n)) y)) N) ∧
      ∃ v' : ℝ × ℝ → V, TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v' atTop
        ((fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' Ω \
          (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' ↑Z) := by
  refine ⟨?_, exists_tendstoLocallyUniformlyOn_image_positiveEndChart_add hΩ hΩT hZ hv⟩
  -- The concentration is the manifold statement for the constant form.
  simpa only [floerEnergyDensity_constSmooth] using
    SmoothTwoForm.eventually_ofReal_le_withDensity_image_positiveEndChart_add
      (ω := ω.constSmooth) (K := fun _ ↦ pairOfPantsPerturbation H) (q := q)
      (fun _ w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH q)
      (fun t ↦ (hHd q t).mdifferentiable) (U := fun _ ↦ thricePuncturedSphereReal)
      (fun _ ↦ isOpen_thricePuncturedSphereReal) hT
      (fun _ _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ))
      (fun k ↦ (hu k).mdifferentiableOn) hΩ hΩT
      (by simpa only [floerEnergyDensity_constSmooth] using hconc)

/-- The energy of a Floer pair of pants whose action difference is at most {lean}`A` is at most
$`A + B_0 + B_1 + B_{\infty}`, which is nonnegative. -/
private theorem nonneg_and_lintegral_floerEnergyDensity_le (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Tames (J z x)) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
          u z : ℝ × ℝ →ₗ[ℝ] V)) {a : Puncture → ℝ}
    (ha : ∀ q, Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * I))))) atTop (𝓝 (a q)))
    {A : ℝ} (hA : a .zero + a .one - a .inf ≤ A) :
    0 ≤ A + ∑ q, B q ∧ ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) u z) ≤
        ENNReal.ofReal (A + ∑ q, B q) := by
  have hHs' (q : Puncture) : ContDiff ℝ 1 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have h := le_add_add_sum_of_tendsto_hamiltonianAction ω hH hHs' hB (hu.of_le (by norm_num))
    (fun z hz ↦ hJt z hz _) hfl ha
  refine ⟨by linarith, (lintegral_floerEnergyDensity_pairOfPantsPerturbation_le ω hH hHs' hB
    (hu.of_le (by norm_num)) (fun z hz ↦ hJt z hz _) hfl ha).trans <|
      ENNReal.ofReal_le_ofReal ?_⟩
  simp only [Puncture.sum_univ, Puncture.endSign_zero, Puncture.endSign_one,
    Puncture.endSign_inf]
  linarith

/-- *The windows of the pair of pants, with one threshold.* Under the hypotheses of the main
theorem below, there is a threshold $`\delta > 0` such that on every window, every subsequence of a
sequence of solutions has a further subsequence converging off a set at each point of which the
energy measure of every neighbourhood is eventually at least $`\delta`. -/
private theorem exists_pos_forall_window (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Tames (J z x)) {T₀ : ℝ}
    {Jq : Puncture → ℝ → V → AlmostComplexStructure V} (hJqt : ∀ q t x, ω.Tames (Jq q t x))
    (hJq : ∀ q, ContDiff ℝ 2 fun p : ℝ × V ↦ (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJe : ∀ q s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq q t x)
    {K : Set V} (hK : IsCompact K) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃a : ℕ → Puncture → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContDiffOn ℝ 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
            (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k q, Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * I))))) atTop (𝓝 (a k q))) →
      (∀ k, a k .zero + a k .one - a k .inf ≤ A) →
      (∀ k, MapsTo (u k) thricePuncturedSphereReal K) →
      ∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
          (volume.restrict thricePuncturedSphereReal).withDensity (fun y ↦ ENNReal.ofReal
            (ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
              (u (ψ (φ n))) y)) N) ∧
        ∃ v : ℝ × ℝ → V, TendstoLocallyUniformlyOn (fun n ↦ u (ψ (φ n))) v atTop
          (window (max T₀ 2) 0 i \ Z) := by
  have hT : 2 ≤ max T₀ 2 := le_max_right _ _
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).differentiable (by norm_num)).comp ((differentiable_const t).prodMk differentiable_id)
  -- The thresholds of the two windows of each end, uniform in the translation, and of the core.
  choose δe hδe hconve using fun q b ↦
    ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_positiveEndChart (H := H)
      (fun r w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm (hT.trans hw) x) hH hHd
      (hHs q) (hJqt q) (hJq q) (fun s t x hs ↦ hJe q s t x ((le_max_left _ _).trans hs))
      (D := Icc (max T₀ 2 + 1) (max T₀ 2 + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
        ((bif b then 1 / 2 else 0) + 2 / 5)) (isCompact_Icc.prod isCompact_Icc)
      (t₀ := (bif b then 1 / 2 else 0) - 1 / 2)
      (endWindow_closed_subset_Ioi_prod_Ioo (max_le le_rfl (by linarith)) b)
      hK
  obtain ⟨δc, hδc, hconvc⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPantsPerturbation ω hH
      hHs hB hJ hJt (isCompact_preimage_truncation (max T₀ 2 + 2))
      (preimage_truncation_subset_thricePuncturedSphereReal _) hK
  refine ⟨min δc (Finset.univ.inf' ⟨(.zero, false), Finset.mem_univ _⟩
    fun p : Puncture × Bool ↦ δe p.1 p.2), lt_min hδc ((Finset.lt_inf'_iff _).2 fun p _ ↦
      hδe p.1 p.2), fun u a A hu hfl ha hA huK i ψ _ ↦ ?_⟩
  have hcore : window (max T₀ 2) 0 none ⊆ equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2 + 2) := by
    simpa using window_none_subset (T := max T₀ 2) (a := 0) (A := 0) (by positivity) (by simp)
  rcases i with _ | ⟨q, m, b⟩
  · obtain ⟨φ, Z, v, hφ, -, -, hc, -, -, -, hv⟩ := hconvc (u := u ∘ ψ) (a := a ∘ ψ)
      (isOpen_window _ 0 none) hcore (fun k ↦ hu _) (fun k ↦ hfl _)
      (fun k ↦ ha _) (fun k ↦ hA _) (fun k ↦ (huK _).mono_left fun z hz ↦ hz.1)
    exact ⟨φ, hφ, ↑Z, fun z hz ↦
      eventually_ofReal_le_withDensity_of_forall_eventually_le_setIntegral_ball
        (isOpen_window _ 0 none).measurableSet (fun y hy ↦ hy.1)
        fun ε hε ↦ (hc z hz ε hε).mono fun n hn ↦ (min_le_left _ _).trans hn, v, hv⟩
  · obtain ⟨φ, Z, v, hφ, hZΩ, -, hc, -, -, -, hv⟩ := hconve q b (Ω := endWindow (max T₀ 2) b)
      (u := u ∘ ψ) (R := fun _ ↦ (m : ℝ)) (isOpen_endWindow _ b)
      (endWindow_subset_Icc_prod_Icc _ b) (fun _ ↦ Nat.cast_nonneg m)
      (fun k ↦ hu _) (fun k ↦ hfl _)
      (nonneg_and_lintegral_floerEnergyDensity_le ω hH hHs hB hJt (hu 0) (hfl 0) (ha 0) (hA 0)).1
      (fun k ↦ (nonneg_and_lintegral_floerEnergyDensity_le ω hH hHs hB hJt (hu _) (hfl _) (ha _)
        (hA _)).2) (fun k y hy ↦ huK _ (positiveEndChart_add_mem (by linarith) q m hy))
    obtain ⟨hc', v', hv'⟩ :=
      concentration_and_tendstoLocallyUniformlyOn_image_positiveEndChart_add ω hH hHd
        (fun k ↦ (hu (ψ k)).differentiableOn (by norm_num)) hT (isOpen_endWindow _ b)
        (fun y hy ↦
          endWindow_add_mem_Ioi_prod_Ioo (max_le le_rfl (by linarith)) (Nat.cast_nonneg m) hy)
        hZΩ
        (fun z hz ε hε ↦ (hc z hz ε hε).mono fun n hn ↦ ((min_le_right _ _).trans
          (Finset.inf'_le (fun p : Puncture × Bool ↦ δe p.1 p.2) (Finset.mem_univ (q, b)))).trans
            hn) hv
    exact ⟨φ, hφ, _, hc', v', by rwa [window_zero_some]⟩

/-- *Floer pairs of pants with bounded end actions converge off finitely many bubbling points on the
whole domain.* Let $`K_H` be the pair-of-pants perturbation of period-one $`C^3` Hamiltonians $`H_q`
with $`|H_q| \le B_q`, and let $`J(z, x)` be a $`C^2` family of {lean}`ω`-tame structures on
$`S \times V`, where $`S = \mathbb{C} \setminus \{0, 1\}` is read in real coordinates, which beyond
{lean}`T₀` on each end $`q` is a $`C^2` family $`J_q(t, x)` of {lean}`ω`-tame structures in the end
coordinates. Fix a compact $`K \subseteq V`. There is a threshold $`\delta > 0` with the following
property. Let $`u_k : S \to K` be $`C^3` solutions of $`(du - X_{K_H})^{0,1} = 0` on $`S` for
$`J(z, u)`, with limiting end actions $`a_k(q)` satisfying $`a_k(0) + a_k(1) - a_k(\infty) \le A`.
Then there are a subsequence $`\varphi`, a finite set $`Z \subseteq S` with
$`\#Z \cdot \delta \le A + B_0 + B_1 + B_\infty`, and a continuous $`v : S \setminus Z \to K` such
that along $`\varphi` every disc about a point of $`Z` eventually carries energy at least $`\delta`,
and $`u_{\varphi n} \to v` locally uniformly on $`S \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_thricePuncturedSphereReal
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Tames (J z x)) {T₀ : ℝ}
    {Jq : Puncture → ℝ → V → AlmostComplexStructure V} (hJqt : ∀ q t x, ω.Tames (Jq q t x))
    (hJq : ∀ q, ContDiff ℝ 2 fun p : ℝ × V ↦ (Jq q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJe : ∀ q s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq q t x)
    {K : Set V} (hK : IsCompact K) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃a : ℕ → Puncture → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContDiffOn ℝ 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
            (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k q, Tendsto (fun R ↦ ω.hamiltonianAction (H q) (fun t ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * I))))) atTop (𝓝 (a k q))) →
      (∀ k, a k .zero + a k .one - a k .inf ≤ A) →
      (∀ k, MapsTo (u k) thricePuncturedSphereReal K) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I) (u (φ n)) y) ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        MapsTo v (thricePuncturedSphereReal \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop
          (thricePuncturedSphereReal \ ↑Z) := by
  obtain ⟨δ, hδ, hwin⟩ := exists_pos_forall_window ω hH hHs hB hJ hJt hJqt hJq hJe hK
  refine ⟨δ, hδ, fun u a A hu hfl ha hA huK ↦ ?_⟩
  have hE (k : ℕ) :=
    nonneg_and_lintegral_floerEnergyDensity_le ω hH hHs hB hJt (hu k) (hfl k) (ha k) (hA k)
  -- Assemble the windows by the diagonal argument, for the energy measures of the `uₖ` on `S`.
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hconv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion (isOpen_window (max T₀ 2) 0)
      (F := u) (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
      (fun k ↦ (measure_mono (subset_univ _)).trans (by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact (hE k).2))
      (hwin hu hfl ha hA huK)
  rw [iUnion_window (by positivity) (by rw [abs_zero]; positivity)] at hZ hconv
  refine ⟨φ, Z, v, hφ, hZ, ?_, fun z hz ε hε ↦ ?_, ?_, ?_, hconv⟩
  · exact (ENNReal.natCast_mul_ofReal_le_ofReal_iff (hE 0).1).1 hcard
  · -- The energy measure of a disc is the energy over its part in `S`.
    filter_upwards [hconc z hz _ (ball_mem_nhds z hε)] with n hn
    have h0 (y : ℝ × ℝ) (hy : y ∈ ball z ε ∩ thricePuncturedSphereReal) :=
      ω.floerEnergyDensity_nonneg (hJt y hy.2 _) (hfl (φ n) y hy.2)
    exact TauCeti.MeasureTheory.le_setIntegral_of_ofReal_le_withDensity measurableSet_ball
      isOpen_thricePuncturedSphereReal.measurableSet
      (ω.integrableOn_and_setIntegral_floerEnergyDensity_le isOpen_thricePuncturedSphereReal
        inter_subset_right ((hu _).of_le (by norm_num))
        (contDiffOn_uncurry_pairOfPantsPerturbation hH (fun q ↦ (hHs q).of_le (by norm_num)) 1)
        (contDiffOn_uncurry_pairOfPantsPerturbation hH (fun q ↦ (hHs q).of_le (by norm_num)) I)
        h0 (hE 0).1
        (hE _).2).1 h0 hn
  · exact hconv.continuousOn (Eventually.of_forall fun n ↦
      ((hu (φ n)).continuousOn).mono sdiff_subset).frequently
  · exact fun z hz ↦ hK.isClosed.mem_of_tendsto (hconv.tendsto_at hz)
      (Eventually.of_forall fun n ↦ huK _ hz.1)

end TauCeti.SymplecticForm

namespace TauCeti.ThricePuncturedSphere.Puncture

open Floer

/-- A perturbation equal to $`h(t)\,dt` beyond {lean}`T₀` on the end $`\infty` satisfies the
hypothesis on the output end of the families recentred at $`a(p)` for the centre $`a = 0`. -/
theorem eq_smul_endAngularForm_inf_add_zero {X : Type*} {K : ℂ → X → ℂ →L[ℝ] ℝ}
    {h : ℝ → X → ℝ} {T₀ : ℝ}
    (hK : ∀ w x, T₀ ≤ Puncture.inf.endSign * (Puncture.inf.endCoord w).re →
      K w x = h (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (w : ℂ) (x : X) (hw : T₀ ≤ -(Puncture.inf.endCoord w).re) :
    K (w + ((0 : ℝ) : ℂ)) x = h (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w := by
  simpa using hK w x (by simpa using hw)

/-- Structures equal to $`J_{\infty}(t)` beyond {lean}`T₀` on the end $`\infty` satisfy the
hypothesis on the output end of the families recentred at $`a(p)` for the centre $`a = 0`. -/
theorem eq_of_endChart_inf_add_zero {X : Type*} {Y : X → Type*} {J : ℝ × ℝ → (x : X) → Y x}
    {Jq : ℝ → (x : X) → Y x} {T₀ : ℝ}
    (hJ : ∀ s t x, T₀ ≤ s → J (endChart .inf (Puncture.inf.endSign * s, t)) x = Jq t x)
    (s t : ℝ) (x : X) (hs : T₀ ≤ s) :
    J (endChart .inf (-s, t) + ((0 : ℝ), (0 : ℝ))) x = Jq t x := by
  rw [Prod.mk_zero_zero, add_zero]
  simpa using hJ s t x hs

end TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

/-- *Limits at points of the output end recentred at moving centres.* Let maps $`f_n` converge to
{lean}`g` locally uniformly on an open set {lean}`U`, with {lean}`g` continuous on {lean}`U`, let
centres $`c_n` converge to {lean}`c₀`, and let the points $`\varphi_{\infty}(-s, 0) + (c_0, 0)` of
the output end recentred at {lean}`c₀` lie in {lean}`U` for large $`s`. Then, for large $`s`, the
values $`f_n(\varphi_{\infty}(-s, 0) + (c_n, 0))` at the points recentred at the moving centres
converge to $`g(\varphi_{\infty}(-s, 0) + (c_0, 0))`. -/
theorem eventually_tendsto_endChart_inf_add {β : Type*} [UniformSpace β]
    {f : ℕ → ℝ × ℝ → β} {g : ℝ × ℝ → β} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hconv : TendstoLocallyUniformlyOn f g atTop U) (hg : ContinuousOn g U) {c : ℕ → ℝ}
    {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (hmem : ∀ᶠ s in atTop, endChart .inf (-(s, 0)) + (c₀, 0) ∈ U) :
    ∀ᶠ s in atTop, Tendsto (fun n ↦ f n (endChart .inf (-(s, 0)) + (c n, 0))) atTop
      (𝓝 (g (endChart .inf (-(s, 0)) + (c₀, 0)))) := by
  filter_upwards [hmem] with s hs
  refine hconv.tendsto_comp (hg _ hs) hs ?_
  rw [hU.nhdsWithin_eq hs]
  exact tendsto_const_nhds.add (hc.prodMk_nhds tendsto_const_nhds)

/-- *Loops of the output end recentred at {lean}`a`, in complex coordinates.* If the loops
$`t \mapsto u(\varphi_{\infty}(-s, t) + (a, 0))` of the output end recentred at {lean}`a` converge
pointwise to {lean}`x` as $`s \to \infty`, then so do the loops
$`t \mapsto u(a + \varphi_{\infty}(-s + i t))` read through the end lift, the form used by the
energy theorems of the families recentred at {lean}`a`. -/
theorem tendsto_ofReal_add_cylindricalEndLift_inf {X : Type*} [TopologicalSpace X]
    {u : ℝ × ℝ → X} {a : ℝ} {x : ℝ → X}
    (h : ∀ t, Tendsto (fun s ↦ u (endChart .inf (-s, t) + (a, 0))) atTop (𝓝 (x t))) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (↑a + Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * I)))) atTop (𝓝 (x t)) := by
  refine (h t).congr fun R ↦ ?_
  rw [endChart_mk, map_add, add_comm, equivRealProdCLM_apply (a : ℂ), ofReal_re, ofReal_im]

end TauCeti.Floer

/-! ### A closed manifold target -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer SymplecticForm

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

omit [TopologicalSpace M] [CompactSpace M] in
/-- In a family whose output end is recentred at $`a(p)`, the perturbations are $`H_q(t) dt` beyond
{lean}`T₀` in the end chart of every end {lean}`q` moved by the offset of {lean}`q`. -/
private theorem eq_smul_endAngularForm_of_add_endOffset {Q : Type*} {K : Q → ℂ → M → ℂ →L[ℝ] ℝ}
    {C : Set Q} {a : Q → ℝ} {T₀ : ℝ}
    (hKH : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ p ∈ C, ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K p (w + a p) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    {p : Q} (hp : p ∈ C) (q : Puncture) (w : ℂ) (x : M)
    (hw : T₀ ≤ q.endSign * (q.endCoord w).re) :
    K p (w + equivRealProdCLM.symm (endOffset (a p) q)) x =
      H q (q.endCoord w).im x • q.endAngularForm w := by
  by_cases hq : q = .inf
  · subst hq
    have hsymm : equivRealProdCLM.symm ((a p, 0) : ℝ × ℝ) = (a p : ℂ) := by
      apply Complex.ext <;> simp
    rw [endOffset_inf, hsymm]
    exact hKH' p hp w x (by simpa using hw)
  · rw [endOffset_of_ne hq, map_zero, add_zero]
    exact hKH p hp q hq w x hw

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] in
/-- In a family whose output end is recentred at $`a(p)`, the structures are $`J_q(t)` beyond
{lean}`T₀` in the end chart of every end {lean}`q` moved by the offset of {lean}`q`. -/
private theorem eq_of_endChart_add_endOffset {Q : Type*}
    {J : Q → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {C : Set Q}
    {a : Q → ℝ} {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ p ∈ C, ∀ s t x, T₀ ≤ s → J p (endChart .inf (-s, t) + (a p, 0)) x = Jq .inf t x)
    {p : Q} (hp : p ∈ C) (q : Puncture) (s t : ℝ) (x : M) (hs : T₀ ≤ s) :
    J p (endChart q (q.endSign * s, t) + endOffset (a p) q) x = Jq q t x := by
  by_cases hq : q = .inf
  · subst hq
    rw [endOffset_inf, Puncture.endSign_inf, neg_one_mul]
    exact hJe' p hp s t x hs
  · rw [endOffset_of_ne hq, add_zero]
    exact hJe p hp q hq s t x hs

/-- The offsets of an end converge along converging centres. -/
private theorem tendsto_endOffset {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (q : Puncture) : Tendsto (fun k ↦ endOffset (c k) q) atTop (𝓝 (endOffset c₀ q)) := by
  by_cases hq : q = .inf
  · subst hq
    simpa only [endOffset_inf] using hc.prodMk_nhds tendsto_const_nhds
  · simpa only [endOffset_of_ne hq] using tendsto_const_nhds

omit [I.Boundaryless] [FiniteDimensional ℝ P] in
/-- *The data of the windows of a family.* Under the hypotheses of the main theorem below, with
$`T = \max T_0 2 + A_0` for a bound {lean}`A₀` of the centres $`|a(p)|`, $`p \in C`, of the output
end, and a parameter $`p_0 \in C`, there is a constant $`c > 0` such that on the core truncation
$`S_{T + 2 + A_0}` the structures $`J_p`, $`p \in C`, are uniformly tame with respect to {lean}`e`,
$`c \|de(v)\|^2 \le \omega(v, J_p v)`, and such that on each end $`q` the structures $`J_q` are
$`C^2` in the charts of {lean}`M`, tame, and uniformly tame with the same constant $`c`, and the
pushforwards of the Hamiltonian vector fields of the end Hamiltonian $`H'_q` are bounded. Beyond
{lean}`T₀` every $`J_p` is $`J_q` on the end $`q`, read in the end chart moved by the offset of
$`q`, so these are properties of $`J_{p_0}` on the circles $`\varphi_q(\pm T, t)` moved by the
offsets of the ends at {lean}`p₀`. -/
private theorem exists_pos_family_window_data (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {a : P → ℝ} {A₀ : ℝ} (hA₀ : ∀ p ∈ C, |a p| ≤ A₀)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s →
      J p (endChart q (q.endSign * s, t) + endOffset (a p) q) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {p₀ : P} (hp₀ : p₀ ∈ C) :
    ∃ c > 0,
      (∀ p ∈ C, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2 + A₀ + 2 + A₀), ∀ x v,
        c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v)) ∧
      ∀ q, (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (Jq q))
          (univ ×ˢ (extChartAt I α).target)) ∧
        (∀ t x, (hω.symplecticFormAt x).Tames (Jq q t x)) ∧
        (∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq q t x v)) ∧
        ∃ L', ∀ t x,
          ‖mvfderiv I e x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) x)‖ ≤ L' := by
  set T := max T₀ 2 + A₀ with hTdef
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans (hA₀ p₀ hp₀)
  -- On the end `q` the structures are those of `J_{p₀}` on the circle `φ_q(±T, t)` of `S`, moved
  -- by the offset of `q` at `p₀`.
  set γ : Puncture → ℝ → ℝ × ℝ := fun q t ↦ endChart q (q.endSign * T, t) + endOffset (a p₀) q
  have hmem (q : Puncture) (t : ℝ) : γ q t ∈ thricePuncturedSphereReal := by
    simp only [γ, endChart_eq_positiveEndChart]
    exact positiveEndChart_add_endOffset_mem hA0 (hA₀ p₀ hp₀) q
      (by rw [hTdef]; linarith [le_max_right T₀ 2])
  have hJq (q : Puncture) : Jq q = fun t ↦ J p₀ (γ q t) :=
    funext fun t ↦ funext fun x ↦
      (hJe p₀ hp₀ q T t x (by rw [hTdef]; linarith [le_max_left T₀ 2])).symm
  have hγ (q : Puncture) : ContDiff ℝ 2 (γ q) :=
    ((contDiff_endChart q 2).comp (contDiff_const.prodMk contDiff_id)).add contDiff_const
  have hJqs (q : Puncture) (α : M) : ContDiffOn ℝ 2 (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target) := by
    have h := (hJ α).comp (s := univ ×ˢ (extChartAt I α).target)
      (f := fun p : ℝ × E ↦ ((p₀, γ q p.1), p.2))
      ((contDiff_const.prodMk ((hγ q).comp contDiff_fst)).prodMk contDiff_snd).contDiffOn
      fun p hp ↦ ⟨hCW ⟨hp₀, hmem q p.1⟩, hp.2⟩
    rw [hJq]
    exact h.congr fun p _ ↦ almostComplexInChartAt_comp (J := uncurry J)
      (fun t ↦ (p₀, γ q t)) p
  have hJqt (q : Puncture) (t : ℝ) (x : M) : (hω.symplecticFormAt x).Tames (Jq q t x) := by
    rw [hJq]
    exact hJt p₀ hp₀ _ (hmem q t) x
  -- One tameness constant serves the core truncation and the circles `γ q` over `0 ≤ t ≤ 1`.
  set Dt : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' truncation (T + 2 + A₀) ∪
    ⋃ q, γ q '' Icc 0 1
  have hDtS : Dt ⊆ thricePuncturedSphereReal :=
    union_subset (preimage_truncation_subset_thricePuncturedSphereReal _)
      (iUnion_subset fun q ↦ by rintro _ ⟨t, -, rfl⟩; exact hmem q t)
  obtain ⟨c, hc, hJcD⟩ := hJc Dt ((isCompact_preimage_truncation _).union
    (isCompact_iUnion fun q ↦ isCompact_Icc.image (hγ q).continuous)) hDtS
  have hJqc (q : Puncture) (t : ℝ) (x : M) (v : TangentSpace I x) :
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq q t x v) := by
    -- The end chart is `1`-periodic in `t`, so `γ q t` lies on the arc of `γ q` over `[0, 1)`.
    obtain ⟨t', ht', heq⟩ := (periodic_comp_endChart q (· + endOffset (a p₀) q)
      (q.endSign * T)).exists_mem_Ico₀ one_pos t
    -- `heq` reads `(f ∘ endChart q) (±T, t) = (f ∘ endChart q) (±T, t')` for `f = (· + o)`,
    -- which is `γ q t = γ q t'` after unfolding the composition.
    have hγt : γ q t = γ q t' := heq
    have h : c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p₀ (γ q t') x v) :=
      hJcD p₀ hp₀ _ (Or.inr (mem_iUnion.2 ⟨q, t', Ico_subset_Icc_self ht', rfl⟩)) x v
    simpa only [hJq, hγt] using h
  exact ⟨c, hc, fun p hp z hz x v ↦ hJcD p hp z (Or.inl hz) x v,
    fun q ↦ ⟨hJqs q, hJqt q, hJqc q, hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (periodic_positiveEndHamiltonian (hH q))
      he⟩⟩

/-- *The windows of a family, with one threshold.* Under the hypotheses of the main theorem below,
for a parameter $`p_0 \in C` and a bound {lean}`A₀` of the centres $`|a(p)|`, $`p \in C`, of the
output end, there is a threshold $`\delta > 0` such that on every window for an output end recentred
at a limit $`a_0` of the centres $`a(p_k)`, every subsequence of a sequence of solutions for
parameters $`p_k \in C`, with energy at most {lean}`E` over $`S`, has a further subsequence along
which the solutions read through {lean}`e` converge off a set at each point of which the energy
measure of every neighbourhood is eventually at least $`\delta`, and near every other point of the
window the energy densities are eventually bounded. -/
private theorem exists_pos_forall_family_window (hω : ω.IsNondegenerate)
    {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {a : P → ℝ} {A₀ : ℝ} (hA₀ : ∀ p ∈ C, |a p| ≤ A₀)
    {T₀ : ℝ} (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p (w + equivRealProdCLM.symm (endOffset (a p) q)) x =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s →
      J p (endChart q (q.endSign * s, t) + endOffset (a p) q) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {p₀ : P} (hp₀ : p₀ ∈ C) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E a₀ : ℝ⦄, (∀ k, p k ∈ C) →
      Tendsto (fun k ↦ a (p k)) atTop (𝓝 a₀) → |a₀| ≤ A₀ →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E) →
      (∀ k, ∫ z in window (max T₀ 2 + A₀) a₀ none, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
          (volume.restrict thricePuncturedSphereReal).withDensity (fun y ↦ ENNReal.ofReal
            (ω.floerEnergyDensity (fun z x ↦ K (p (ψ (φ n))) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (p (ψ (φ n))) (equivRealProdCLM.symm z) x Complex.I)
              (u (ψ (φ n))) y)) N) ∧
        (∀ y ∈ window (max T₀ 2 + A₀) a₀ i \ Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N,
          ω.floerEnergyDensity (fun z x ↦ K (p (ψ (φ n))) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (ψ (φ n))) (equivRealProdCLM.symm z) x Complex.I) (u (ψ (φ n))) x ≤
              A) ∧
        ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (ψ (φ n))) v atTop
          (window (max T₀ 2 + A₀) a₀ i \ Z) := by
  set T := max T₀ 2 + A₀ with hTdef
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans (hA₀ p₀ hp₀)
  have hTT₀ : T₀ ≤ T := by rw [hTdef]; linarith [le_max_left T₀ 2]
  have hTA : A₀ + 2 ≤ T := by rw [hTdef]; linarith [le_max_right T₀ 2]
  have hDS := preimage_truncation_subset_thricePuncturedSphereReal (T + 2 + A₀)
  obtain ⟨c, hc, hJcc, hq⟩ := exists_pos_family_window_data hω hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hCW hJ hJt hJc hA₀ hJe he hp₀
  obtain ⟨B, hBD⟩ := hB _ (isCompact_preimage_truncation (T + 2 + A₀)) hDS
  -- The thresholds of the two windows of each end, uniform in the translation, and of the core.
  choose δe hδe hconve using fun q b ↦
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_image_positiveEndChart_add (hH q)
      (hHs q) (hq q).1 (hq q).2.1 (he.mdifferentiable one_ne_zero) he_inj hc (hq q).2.2.1
      (hq q).2.2.2.choose_spec (T := T) (by linarith) b
  obtain ⟨δc, hδc, hconvc⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
      (he.mdifferentiable one_ne_zero) he_inj hW hC (isCompact_preimage_truncation (T + 2 + A₀))
      ((prod_mono subset_rfl hDS).trans hCW) hJ hXs hXt (fun p hp z hz x ↦ hJt p hp z (hDS hz) x)
      hc hJcc (fun p hp z hz x ↦ (hBD p hp z hz x).1) fun p hp z hz x ↦ (hBD p hp z hz x).2
  refine ⟨min δc (Finset.univ.inf' ⟨(.zero, false), Finset.mem_univ _⟩
    fun p : Puncture × Bool ↦ δe p.1 p.2), lt_min hδc ((Finset.lt_inf'_iff _).2 fun p _ ↦
      hδe p.1 p.2), fun p u E a₀ hpC ha hA hu hfl hint hEl hEc i ψ hψ ↦ ?_⟩
  rcases i with _ | ⟨q, m, b⟩
  · have hΩS : window T a₀ none ⊆ thricePuncturedSphereReal := fun y hy ↦ hy.1
    obtain ⟨φ, hφ, -, -, -, Z, -, -, hc, hbd, v, -, hv, -⟩ := hconvc (p := p ∘ ψ) (u := u ∘ ψ)
      (isOpen_window _ _ none) (window_none_subset (by linarith) hA) (fun k ↦ hpC _)
      (fun k ↦ (hu _).mono hΩS) (fun k z hz ↦ hfl _ z (hΩS hz)) (fun k ↦ (hint _).mono_set hΩS)
      fun k ↦ hEc _
    exact ⟨φ, hφ, ↑Z, fun z hz ↦
      eventually_ofReal_le_withDensity_of_forall_eventually_le_setIntegral_ball
        (isOpen_window _ _ none).measurableSet hΩS
        fun ε hε ↦ (hc z hz ε hε).mono fun n hn ↦ (min_le_left _ _).trans hn,
      -- A compact neighbourhood of a point off the bubbling points carries a bound.
      forall_exists_mem_nhds_eventually_forall_le_of_isCompact
        ((isOpen_window _ _ none).sdiff Z.finite_toSet.isClosed) fun L hLc hLΩ ↦
          (hbd L hLc hLΩ).imp fun _ hA ↦ .of_forall hA, e ∘ v, hv⟩
  · -- Read the end `q` in its end chart moved by the offsets of `q` at the parameters.
    obtain ⟨φ, hφ, Z, hconc, hbd, v, hv⟩ := hconve q b (K := fun k ↦ K (p (ψ k)))
      (J := fun k ↦ J (p (ψ k))) (u := u ∘ ψ) (tendsto_endOffset (ha.comp hψ.tendsto_atTop) q)
      (fun k w x hw ↦ hKH _ (hpC _) q w x (hTT₀.trans hw))
      (fun k s t x hs ↦ hJe _ (hpC _) q s t x (hTT₀.trans hs))
      (fun k ζ hζ ↦ positiveEndChart_add_endOffset_mem hA0 (hA₀ _ (hpC _)) q
        (by linarith [(le_max_left T 0).trans_lt hζ]))
      (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hEl _) m
    rw [window_some]
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hconc z hz N hN).mono fun n hn ↦
      (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (Finset.inf'_le
        (fun p : Puncture × Bool ↦ δe p.1 p.2) (Finset.mem_univ (q, b))))).trans hn, hbd, v, hv⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- *At most $`A / \delta` bubbling points.* Let {lean}`v` solve the Floer equation of
$`Ks\,ds + Kt\,dt` on {lean}`D \ Z`, for a measurable set {lean}`D` and a finite set {lean}`Z`, for
structures tamed by {lean}`ω`, and let the points of {lean}`Z` carry masses $`m z \ge \delta` whose
sum with the energy of {lean}`v` on {lean}`D \ Z` is at most {lean}`A`. Then
{lean}`(Z.card : ℝ) * δ ≤ A`, since the energy density of {lean}`v` is nonnegative. -/
theorem card_mul_le_of_setIntegral_floerEnergyDensity_add_sum_le (hω : ω.IsNondegenerate)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {Ks Kt : ℝ × ℝ → M → ℝ} {Z : Finset (ℝ × ℝ)}
    {v : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (v z))}
    (hJt : ∀ z ∈ D \ ↑Z, (hω.symplecticFormAt (v z)).Tames (J z))
    (hvfl : ∀ z ∈ D \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv Ks Kt v z).toLinearMap)
    {m : ℝ × ℝ → ℝ} {δ A : ℝ} (hδm : ∀ z ∈ Z, δ ≤ m z)
    (hmE : (∫ z in D \ ↑Z, ω.floerEnergyDensity Ks Kt v z) + ∑ z ∈ Z, m z ≤ A) :
    Z.card * δ ≤ A := by
  have h0 := setIntegral_nonneg (μ := volume) (hD.diff Z.finite_toSet.measurableSet)
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJt z hz) (hvfl z hz)
  have hsum := Finset.card_nsmul_le_sum Z m δ hδm
  rw [nsmul_eq_mul] at hsum
  linarith

/-- *Families of Floer pairs of pants in a closed manifold with a recentred output end converge off
finitely many bubbling points on the whole domain.* Let {lean}`ω` be a nondegenerate two-form on a
closed manifold {lean}`M`, such as a closed symplectic manifold, and let $`K_p` and $`J_p(z, x)` be
perturbations on $`S = \mathbb{C} \setminus \{0, 1\}` and structures on the tangent spaces of
{lean}`M`, depending on a parameter $`p` in a finite-dimensional real normed space {lean}`P`, with
$`J_p` tamed by {lean}`ω` over $`S` (read in real coordinates) for $`p` in a compact window
$`C \subseteq P`. Suppose that, read in the chart at every point of {lean}`M`, the structures and
the Hamiltonian vector fields of the two components of $`K_p` are $`C^2` jointly in $`(p, z, y)` on
$`W \times (\text{chart target})` for an open $`W \supseteq C \times S`, and that they are
cylindrical on the ends with data independent of $`p`, the output end being recentred at a point
$`a(p)` of the real axis depending continuously on $`p \in C`: beyond {lean}`T₀` on the input end
$`q`, $`K_p` is $`H_q(t) dt` and $`J_p` is $`J_q(t, x)` in the end coordinates, and beyond
{lean}`T₀` on the output end, $`w \mapsto K_p(w + a(p))` is $`H_{\infty}(t) dt` and $`J_p` is
$`J_{\infty}(t, x)` in the end coordinates of the output end moved by $`a(p)`. Here the $`H_q` are
period-one $`C^3` Hamiltonians. Let $`e : M \to F` be an injective $`C^1` map into a normed space,
such as the Whitney embedding, and over every compact $`D \subseteq S` let the structures $`J_p`,
$`p \in C`, be uniformly tame with respect to {lean}`e` and the pushforwards through {lean}`e` of
the Hamiltonian vector fields of $`K_p` be bounded. There is a threshold $`\delta > 0` with the
following property. Let $`u_k` be $`C^3` solutions of $`(du - X_{K_{p_k}})^{0,1} = 0` on $`S` for
$`J_{p_k}(z, u)`, with $`p_k \in C`, with integrable energy density and Floer energy at most
{lean}`E` over $`S`. Then there are a subsequence $`\varphi`, a limit $`p_0 \in C` of the parameters
$`p_{\varphi n}`, a finite set $`Z \subseteq S` with $`\#Z \cdot \delta \le E` and a map
$`v : S \setminus Z \to M`, continuous, such that along $`\varphi` every disc about a point of $`Z`
eventually carries energy at least $`\delta`, the energy densities are eventually bounded near every
point of $`S \setminus Z`, and the solutions converge to $`v` on $`S \setminus Z`, locally uniformly
after applying {lean}`e` and pointwise in {lean}`M`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_recentered
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {a : P → ℝ} (ha : ContinuousOn a C)
    {T₀ : ℝ} (hKH : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ p ∈ C, ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K p (w + a p) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ p ∈ C, ∀ s t x, T₀ ≤ s → J p (endChart .inf (-s, t) + (a p, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) w ≤ A) ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- Without parameters there are no sequences of solutions.
  rcases C.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · exact ⟨1, one_pos, fun p _ _ hpC ↦ absurd (hpC 0) (notMem_empty _)⟩
  -- The centres of the output end are bounded on `C`.
  obtain ⟨A₀, hA₀⟩ := hC.exists_bound_of_continuousOn ha
  have hA₀' (p : P) (hp : p ∈ C) : |a p| ≤ A₀ := (Real.norm_eq_abs _).symm.trans_le (hA₀ p hp)
  -- Uniformly in the ends, the data are cylindrical in the end charts moved by the offsets.
  obtain ⟨δ, hδ, hwin⟩ := exists_pos_forall_family_window hω hW hC hCW hJ hXs hXt hJt hJc hB
    hA₀' (fun p hp ↦ eq_smul_endAngularForm_of_add_endOffset hKH hKH' hp) hH hHs
    (fun p hp ↦ eq_of_endChart_add_endOffset hJe hJe' hp) he he_inj hp₁
  refine ⟨δ, hδ, fun p u E hpC hu hfl hint hE ↦ ?_⟩
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  -- The energy is nonnegative, so it bounds the energy measure of `S` and the energy over parts.
  obtain ⟨h0, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω hS
    (fun k ↦ hJt _ (hpC k)) hfl hint hE
  -- First make the parameters, and so the centres of the output end, converge.
  obtain ⟨p₀, hp₀, ψ, hψ, hpψ⟩ := hC.tendsto_subseq hpC
  have ha₀ : Tendsto (fun k ↦ a (p (ψ k))) atTop (𝓝 (a p₀)) :=
    (ha p₀ hp₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpψ, .of_forall fun k ↦ hpC _⟩)
  -- Assemble the windows by the diagonal argument, for the energy measures of the `uₖ` on `S`.
  obtain ⟨φ, Z, g, hφ, hZ, hcard, hconc, hbd, hconv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le
      (isOpen_window (max T₀ 2 + A₀) (a p₀))
      (F := fun k ↦ e ∘ u (ψ k)) (G := fun k ↦ ω.floerEnergyDensity
        (fun z x ↦ K (p (ψ k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p (ψ k)) (equivRealProdCLM.symm z) x Complex.I) (u (ψ k)))
      (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
      (fun k ↦ (measure_mono (subset_univ _)).trans (by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact hEl (ψ k)))
      (hwin (p := p ∘ ψ) (u := u ∘ ψ) (fun k ↦ hpC _) ha₀ (hA₀' p₀ hp₀) (fun k ↦ hu _)
        (fun k ↦ hfl _) (fun k ↦ hint _) (fun k ↦ hEl _) fun k ↦ (setIntegral_mono_set
          (s := window (max T₀ 2 + A₀) (a p₀) none) (hint _)
          (ae_restrict_of_forall_mem hS (h0 _))
          (ae_of_all _ fun _ hy ↦ hy.1)).trans
            (hE _))
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans (hA₀' p₀ hp₀)
  rw [iUnion_window (by positivity) (by linarith [hA₀' p₀ hp₀, le_max_right T₀ 2])] at hZ hbd hconv
  -- The limit is continuous, and it is read back in `M` through the embedding `e`.
  obtain ⟨v, hv, hev, hpt⟩ := hconv.exists_tendsto_of_comp he.continuous he_inj
    (.of_forall fun n ↦
      (he.continuous.comp_continuousOn (hu (ψ (φ n))).continuousOn).mono sdiff_subset)
  refine ⟨ψ ∘ φ, hψ.comp hφ, p₀, hp₀, hpψ.comp hφ.tendsto_atTop, Z, v, hZ,
    (ENNReal.natCast_mul_ofReal_le_ofReal_iff hE0).1 hcard, fun z hz ε hε ↦ ?_, hbd, hv, hev, hpt⟩
  -- The energy measure of a disc is the energy over its part in `S`.
  filter_upwards [hconc z hz _ (ball_mem_nhds z hε)] with n hn
  exact TauCeti.MeasureTheory.le_setIntegral_of_ofReal_le_withDensity measurableSet_ball
    isOpen_thricePuncturedSphereReal.measurableSet ((hint _).mono_set inter_subset_right)
    (fun y hy ↦ h0 _ y hy.2) hn

/-- *Families of Floer pairs of pants in a closed manifold converge off finitely many bubbling
points on the whole domain.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold
{lean}`M`, such as a closed symplectic manifold, and let $`K_p` and $`J_p(z, x)` be perturbations on
$`S = \mathbb{C} \setminus \{0, 1\}` and structures on the tangent spaces of {lean}`M`, depending on
a parameter $`p` in a finite-dimensional real normed space {lean}`P`, with $`J_p` tamed by {lean}`ω`
over $`S` (read in real coordinates) for $`p` in a compact window $`C \subseteq P`. Suppose that,
read in the chart at every point of {lean}`M`, the structures and the Hamiltonian vector fields of
the two components of $`K_p` are $`C^2` jointly in $`(p, z, y)` on $`W \times (\text{chart target})`
for an open $`W \supseteq C \times S`, and that they are cylindrical on the ends with data
independent of $`p`: beyond {lean}`T₀` on the end $`q`, $`K_p` is $`H_q(t) dt` for a period-one
$`C^3` Hamiltonian $`H_q` and $`J_p` is $`J_q(t, x)` in the end coordinates, for every $`p \in C`.
Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney embedding,
and over every compact $`D \subseteq S` let the structures $`J_p`, $`p \in C`, be uniformly tame
with respect to {lean}`e` and the pushforwards through {lean}`e` of the Hamiltonian vector fields of
$`K_p` be bounded. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be
$`C^3` solutions of $`(du - X_{K_{p_k}})^{0,1} = 0` on $`S` for $`J_{p_k}(z, u)`, with $`p_k \in C`,
with integrable energy density and Floer energy at most {lean}`E` over $`S`. Then there are a
subsequence $`\varphi`, a limit $`p_0 \in C` of the parameters $`p_{\varphi n}`, a finite set
$`Z \subseteq S` with $`\#Z \cdot \delta \le E` and a map $`v : S \setminus Z \to M`, continuous,
such that along $`\varphi` every disc about a point of $`Z` eventually carries energy at least
$`\delta`, the energy densities are eventually bounded near every point of $`S \setminus Z`, and the
solutions converge to $`v` on $`S \setminus Z`, locally uniformly after applying {lean}`e` and
pointwise in {lean}`M`. This is the case of an output end that is not recentred in
{name}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_recentered`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {T₀ : ℝ} (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) w ≤ A) ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
  hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_recentered hW hC
    hCW hJ hXs hXt hJt hJc hB (a := fun _ ↦ 0) continuousOn_const (fun p hp q _ ↦ hKH p hp q)
    (fun p hp ↦ Puncture.eq_smul_endAngularForm_inf_add_zero (hKH p hp .inf)) hH hHs
    (fun p hp q _ ↦ hJe p hp q) (fun p hp ↦ Puncture.eq_of_endChart_inf_add_zero (hJe p hp .inf)) he
    he_inj

/-- *Floer pairs of pants in a closed manifold converge off finitely many bubbling points on the
whole domain.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, such as a
closed symplectic manifold, let $`K` be the pair-of-pants perturbation of period-one $`C^3`
Hamiltonians $`H_q` with $`|H_q| \le B_q`, and let $`J(z, x)` be structures on the tangent spaces of
{lean}`M`, tamed by {lean}`ω` for $`z \in S = \mathbb{C} \setminus \{0, 1\}` (read in real
coordinates) and $`C^2` read in the chart at every point of {lean}`M`, which beyond {lean}`T₀` on
each end $`q` are structures $`J_q(t, x)` in the end coordinates. Let $`e : M \to F` be an injective
$`C^1` map into a normed space, such as the Whitney embedding. There is a threshold $`\delta > 0`
with the following property. Let $`u_k` be $`C^3` solutions of $`(du - X_K)^{0,1} = 0` on $`S` for
$`J(z, u)`, whose end loops $`t \mapsto u_k(\varphi_q(\pm R + i t))` converge pointwise to loops
$`x_k(q)` as $`R \to \infty`, with integrable area density and topological energy
$`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_k(q)(t))\,dt \le A`; finiteness of their energy
is not assumed. Then there are a subsequence $`\varphi`, a finite set $`Z \subseteq S` with
$`\#Z \cdot \delta \le A + B_0 + B_1 + B_\infty` and a map $`v : S \setminus Z \to M`, continuous,
such that along $`\varphi` every disc about a point of $`Z` eventually carries energy at least
$`\delta`, the energy densities are eventually bounded near every point of $`S \setminus Z`, and the
solutions converge to $`v` on $`S \setminus Z`, locally uniformly after applying {lean}`e` and
pointwise in {lean}`M`. This is the case of a one-point parameter space in
{name}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical`.
-/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_thricePuncturedSphereReal
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ q s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hS := isOpen_thricePuncturedSphereReal
  -- The constant family over the one-point parameter space `Unit`, on `W = univ × S`.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  have hX (v : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := Unit)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs v α) (hπ α)
  -- Over a compact part of `S` the structure is uniformly tame and the Hamiltonian vector fields
  -- of the perturbation are bounded.
  have hJc (D : Set (ℝ × ℝ)) (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) :=
    have ⟨c, hc, h⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le hD isCompact_univ
      (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hDS subset_rfl))
      (fun z hz x _ ↦ hJt z (hDS hz) x) he
    (⟨c, hc, fun _ _ z hz x v ↦ h z hz x (mem_univ x) v⟩ : ∃ c > 0, ∀ p ∈ (univ : Set Unit),
      ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
  have hBD (D : Set (ℝ × ℝ)) (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) :=
    have ⟨Ls, hLs⟩ := exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le
      hω hH (fun q ↦ (hHs q).of_le (by norm_num)) he hD hDS 1
    have ⟨Lt, hLt⟩ := exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le
      hω hH (fun q ↦ (hHs q).of_le (by norm_num)) he hD hDS Complex.I
    (⟨max Ls Lt, fun _ _ z hz x ↦ ⟨(hLs z hz x).trans (le_max_left _ _),
      (hLt z hz x).trans (le_max_right _ _)⟩⟩ : ∃ B, ∀ p ∈ (univ : Set Unit), ∀ z ∈ D, ∀ x,
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical
      (K := fun (_ : Unit) ↦ pairOfPantsPerturbation H) (J := fun (_ : Unit) ↦ J)
      (isOpen_univ.prod hS) isCompact_univ subset_rfl
      (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α)) (hX 1) (hX Complex.I)
      (fun _ _ ↦ hJt) hJc hBD (T₀ := max T₀ 2)
      (fun _ _ q w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm
        ((le_max_right _ _).trans hw) x) hH hHs
      (fun _ _ q s t x hs ↦ hJe q s t x ((le_max_left _ _).trans hs)) he he_inj
  refine ⟨δ, hδ, fun u x A hu hfl hx hA htop ↦ ?_⟩
  -- The energy densities are integrable, since the solutions have converging end loops and
  -- integrable area densities.
  have hE (k : ℕ) := hω.integrableOn_floerEnergyDensity_pairOfPantsPerturbation hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB ((hu k).of_le (by norm_num)) (hx k) (hA k)
    (J := fun z ↦ J z (u k z)) (fun z hz ↦ hJt z hz _) (hfl k)
  -- The energy over `S` is at most the topological energy plus `B₀ + B₁ + B_∞`.
  have hEb (k : ℕ) := hω.setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB ((hu k).of_le (by norm_num)) (hx k) (hA k)
    (J := fun z ↦ J z (u k z)) (fun z hz ↦ hJt z hz _) (hfl k) subset_rfl
  obtain ⟨φ, hφ, -, -, -, Z, v, hZ, hcard, hconc, hbd, hv, hlim, hpt⟩ :=
    hconv (p := fun _ ↦ ()) (E := A + ∑ q, B q) (fun _ ↦ mem_univ _) hu hfl hE
      fun k ↦ by linarith [htop k, hEb k]
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hlim, hpt⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
