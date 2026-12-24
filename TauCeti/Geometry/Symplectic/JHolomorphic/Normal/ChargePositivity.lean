/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Root.Branch
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Model
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.RingTheory.Polynomial.Vieta
import scripts.DocRoles

set_option doc.verso true

/-!
# Positive intersections of $`J_N`-holomorphic discs with the root multigraph

Let $`b_1, \ldots, b_m` be functions on an open set $`U` of the base $`\mathbb{C}`, with
$`b_j(y) = e_j(R(y))` for the multiset $`R(y)` of the $`m` roots of

$`P_y(W) = \prod_{a \in R(y)} (W - a) = W^m - b_1(y) W^{m-1} + \cdots + (-1)^m b_m(y)`,

and suppose that they solve the equation of the elementary symmetric functions of $`m` solutions of
the real Cauchy–Riemann operator $`D_C = \bar\partial + \nu W + \mu \bar W`,

$`\bar\partial b_j + j \nu b_j + \left(\sum_{w \in R} \bar w\, e_{j-1}(R \setminus w)\right) \mu = 0`,
$`1 \le j \le m`.

In Taubes's analysis of Seiberg–Witten solutions concentrating along a pseudoholomorphic curve $`C`,
these are the limits of the Newton coefficients of the normal moments of the curvature current, and
the root multigraph $`Z = \{(y, w) : w \in R(y)\}` in the normal model
$`\mathbb{C} \times \mathbb{C}` with the almost complex structure $`J_N` =
{name}`TauCeti.normalModelStructure` of $`D_C` is the candidate limiting curve. Over $`U`, its
integers are the zero charges {name}`ContinuousMap.zeroCharge` of the function
$`(y, w) \mapsto P_y(w)` on $`U \times \mathbb{C}`, whose zero set is
$`Z \cap (U \times \mathbb{C})`: the number of zeros of $`P_y(w)` along a disc, counted with their
topological multiplicities. This file proves that these integers are positive on $`C^1`
$`J_N`-holomorphic discs meeting $`Z` with compact preimage of $`Z`, collisions of the roots
included.

*The $`\bar\partial`-equation along a disc.* Let $`u = (f, g)` be a $`J_N`-holomorphic disc, so that
$`f` is holomorphic and $`\bar\partial g + \bar f' (\nu(f) g + \mu(f) \bar g) = 0`. Then
$`\Phi(z) = P_{f(z)}(g(z))` satisfies

$`\bar\partial \Phi = -\bar f' \left(m \nu(f) \Phi + \mu(f) \sum_{a \in R(f)} \overline{(g - a)} \prod_{c \in R(f) \setminus a} (g - c)\right)`

at every point where $`f` lies over $`U`
({forward}`TauCeti.conjWirtingerDeriv_prod_map_sub_apply_one_eq_of_isJHolomorphicAt`). This is the
general $`\bar\partial`-equation of $`y \mapsto P_y(v(y))`
({name}`TauCeti.conjWirtingerDeriv_pow_add_sum_eq`), read along $`f` and combined with the normal
equation of $`g`. Where the roots are simple, each factor $`g - a(f)` of $`\Phi` solves the same
real-linear equation as $`g`, because the roots solve $`D_C`; but the identity is polynomial in the
$`b_j` and needs no simplicity, so it also holds over the collisions of the roots, where the root
branches are not differentiable functions of the base. Each term of the sum has modulus $`|\Phi|`,
so

$`|\bar\partial \Phi| \le m |f'| (\|\nu(f)\| + \|\mu(f)\|) |\Phi|`

({forward}`TauCeti.norm_conjWirtingerDeriv_prod_map_sub_apply_one_le_of_isJHolomorphicAt`).

*Positivity.* For a $`C^1` disc this Cauchy–Riemann inequality, with a locally bounded coefficient,
makes $`\Phi` a nonvanishing continuous function times a holomorphic one near each of its zeros, by
the similarity principle, so every zero has positive local index
({name}`ContinuousMap.zeroCharge_pos_of_norm_le`). Hence the zero charge of a $`C^1`
$`J_N`-holomorphic disc meeting $`Z`, with compact preimage of $`Z`, is positive
({forward}`TauCeti.zeroCharge_pos_of_isJHolomorphicOn_normalModelStructure`): positivity of
intersections of $`J_N`-holomorphic discs with the root multigraph, with the multiplicities of its
branches. The other laws of a positive cohomology assignment
({name}`TauCeti.PositiveCohomologyAssignment`) hold for the zero charges of every continuous
function ({name}`ContinuousMap.zeroCharge_eq_of_homotopy`, {name}`ContinuousMap.zeroCharge_comp`,
{name}`ContinuousMap.zeroCharge_eq_sum`). Its positivity law asks for positive integers on every
pseudoholomorphic disc, while the disc is assumed $`C^1` here, as for the positivity of
intersections with an immersed disc
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity")}`TauCeti.zeroCharge_pos_of_cauchyRiemann`).

## Main results

* {forward}`TauCeti.conjWirtingerDeriv_prod_map_sub_apply_one_eq_of_isJHolomorphicAt`: the
  $`\bar\partial`-equation of the root polynomial along a $`J_N`-holomorphic disc.
* {forward}`TauCeti.norm_conjWirtingerDeriv_prod_map_sub_apply_one_le_of_isJHolomorphicAt`: the
  Cauchy–Riemann inequality it implies.
* {forward}`TauCeti.zeroCharge_pos_of_isJHolomorphicOn_normalModelStructure`: positivity of the zero
  charges of $`C^1` $`J_N`-holomorphic discs meeting the root multigraph.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.3 (the similarity principle) and Appendix E.2
  (positivity of intersections).
-/

public section

open Complex Filter Finset Metric Topology
open scoped ComplexConjugate Complex.UnitDisc

namespace TauCeti

variable {U : Set ℂ} {m : ℕ} {b : ℕ → ℂ → ℂ} {R : ℂ → Multiset ℂ} {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ}

/-- *The $`\bar\partial`-equation of the root polynomial along a $`J_N`-holomorphic disc.* Let
$`b_1, \ldots, b_m` and the multisets $`R(y)` of {lean}`m` points satisfy $`b_j(y) = e_j(R(y))` on
an open set {lean}`U`, and let the $`b_j` be real differentiable at $`y_0` = {lean}`(u z).1` in
{lean}`U` and solve there the equation of the elementary symmetric functions of {lean}`m` solutions
of $`D_C = \bar\partial + \nu W + \mu \bar W`. If the disc $`u = (f, g)` is $`J_N`-holomorphic at
{lean}`z` for the structure $`J_N` of $`D_C`, then $`\Phi(t) = \prod_{a \in R(f(t))} (g(t) - a)`
satisfies, at {lean}`z`,

$`\bar\partial \Phi(z)(1) = -\bar f'(z) \left(m\, \nu(f(z))(1)\, \Phi(z) + \mu(f(z))(1) \sum_{a \in R(f(z))} \overline{(g(z) - a)} \prod_{c \in R(f(z)) \setminus a} (g(z) - c)\right)`.
-/
theorem conjWirtingerDeriv_prod_map_sub_apply_one_eq_of_isJHolomorphicAt (hU : IsOpen U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    {u : ℂ → ℂ × ℂ} {z : ℂ} (hz : (u z).1 ∈ U)
    (hb : ∀ j ∈ Icc 1 m, DifferentiableAt ℝ (b j) (u z).1)
    (heq : ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) (u z).1 + (j * b j (u z).1) • ν (u z).1 +
      ((R (u z).1).map fun w ↦ conj w * ((R (u z).1).erase w).esymm (j - 1)).sum • μ (u z).1 = 0)
    (hu : IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (normalModelStructure (ν · 1) (μ · 1)) u z) :
    conjWirtingerDeriv (fun t ↦ ((R (u t).1).map fun a ↦ (u t).2 - a).prod) z 1 =
      -conj (deriv (fun t ↦ (u t).1) z) *
        (m * ν (u z).1 1 * ((R (u z).1).map fun a ↦ (u z).2 - a).prod +
          μ (u z).1 1 * ((R (u z).1).map fun a ↦
            conj ((u z).2 - a) * (((R (u z).1).erase a).map fun c ↦ (u z).2 - c).prod).sum) := by
  set f : ℂ → ℂ := fun t ↦ (u t).1
  set g : ℂ → ℂ := fun t ↦ (u t).2
  obtain ⟨hf, hg, hJ⟩ :=
    (isJHolomorphicAt_prodMk_normalModelStructure_iff (f := f) (v := g)).1 hu
  -- Near `z` the base stays over `U`, where `Φ` is a polynomial in `g` with coefficients `b_j ∘ f`.
  have hΦ : (fun t ↦ ((R (f t)).map fun a ↦ g t - a).prod) =ᶠ[𝓝 z]
      fun t ↦ g t ^ m + ∑ j ∈ Icc 1 m, (-1) ^ j * b j (f t) * g t ^ (m - j) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)] with t ht
    exact (Multiset.pow_add_sum_eq_prod_map_sub (hR _ ht).1 (hR _ ht).2 (g t)).symm
  -- The pulled-back forms `ν(f z) ∘ f'(z)`, `μ(f z) ∘ f'(z)` and the remainders, which vanish.
  set L : ℂ →L[ℂ] ℂ := fderiv ℂ f z
  have hbf (j : ℕ) (hj : j ∈ Icc 1 m) : DifferentiableAt ℝ (fun t ↦ b j (f t)) z :=
    (hb j hj).comp z (hf.restrictScalars ℝ)
  have hrem (j : ℕ) (hj : j ∈ Icc 1 m) : conjWirtingerDeriv (fun t ↦ b j (f t)) z +
      (j * b j (f z)) • (ν (f z)).comp L +
      ((R (f z)).map fun w ↦ conj w * ((R (f z)).erase w).esymm (j - 1)).sum • (μ (f z)).comp L =
        0 := by
    have hcomp : conjWirtingerDeriv (fun t ↦ b j (f t)) z =
        (conjWirtingerDeriv (b j) (f z)).comp L :=
      conjWirtingerDeriv_comp_eq_comp_fderiv (φ := b j) (g := f) (hb j hj) hf
    rw [hcomp, ← ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.smul_comp,
      ← ContinuousLinearMap.add_comp, ← ContinuousLinearMap.add_comp, heq j hj,
      ContinuousLinearMap.zero_comp]
  have h := conjWirtingerDeriv_pow_add_sum_eq (b := fun j t ↦ b j (f t)) hbf hg (hR _ hz).1
    (hR _ hz).2 ((ν (f z)).comp L) ((μ (f z)).comp L)
  rw [sum_congr rfl fun j hj ↦ by rw [hrem j hj, smul_zero], sum_const_zero, sub_zero] at h
  rw [hΦ.conjWirtingerDeriv_eq, h]
  -- Evaluated at `1`, the normal equation of `g` kills the first term.
  have hL1 : L 1 = deriv f z := fderiv_apply_one_eq_deriv
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, hL1, smul_eq_mul]
  -- The forms are antilinear: their values at `f'(z)` are `\bar f'(z)` times those at `1`.
  have hν1 : ν (f z) (deriv f z) = conj (deriv f z) * ν (f z) 1 := by
    simpa using (ν (f z)).map_smulₛₗ (deriv f z) 1
  have hμ1 : μ (f z) (deriv f z) = conj (deriv f z) * μ (f z) 1 := by
    simpa using (μ (f z)).map_smulₛₗ (deriv f z) 1
  rw [hν1, hμ1]
  linear_combination
    ((R (f z)).map fun w ↦ ((R (f z)).erase w).map (fun c ↦ g z - c) |>.prod).sum * hJ

/-- *The Cauchy–Riemann inequality of the root polynomial along a $`J_N`-holomorphic disc.*
Under the hypotheses of
{name}`TauCeti.conjWirtingerDeriv_prod_map_sub_apply_one_eq_of_isJHolomorphicAt`,
$`\Phi(t) = \prod_{a \in R(f(t))} (g(t) - a)` satisfies
$`\|\bar\partial \Phi(z)(1)\| \le m \|f'(z)\| (\|\nu(f(z))\| + \|\mu(f(z))\|) \|\Phi(z)\|`. -/
theorem norm_conjWirtingerDeriv_prod_map_sub_apply_one_le_of_isJHolomorphicAt (hU : IsOpen U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    {u : ℂ → ℂ × ℂ} {z : ℂ} (hz : (u z).1 ∈ U)
    (hb : ∀ j ∈ Icc 1 m, DifferentiableAt ℝ (b j) (u z).1)
    (heq : ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) (u z).1 + (j * b j (u z).1) • ν (u z).1 +
      ((R (u z).1).map fun w ↦ conj w * ((R (u z).1).erase w).esymm (j - 1)).sum • μ (u z).1 = 0)
    (hu : IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (normalModelStructure (ν · 1) (μ · 1)) u z) :
    ‖conjWirtingerDeriv (fun t ↦ ((R (u t).1).map fun a ↦ (u t).2 - a).prod) z 1‖ ≤
      m * ‖deriv (fun t ↦ (u t).1) z‖ * (‖ν (u z).1‖ + ‖μ (u z).1‖) *
        ‖((R (u z).1).map fun a ↦ (u z).2 - a).prod‖ := by
  rw [conjWirtingerDeriv_prod_map_sub_apply_one_eq_of_isJHolomorphicAt hU hR hz hb heq hu]
  set S := R (u z).1
  set w := (u z).2
  set P := (S.map fun a ↦ w - a).prod
  -- Each term of the `μ`-sum has modulus `‖P‖`, so the sum is at most `m ‖P‖`.
  have hsum : ‖(S.map fun a ↦ conj (w - a) * ((S.erase a).map fun c ↦ w - c).prod).sum‖ ≤
      m * ‖P‖ := by
    refine (norm_multiset_sum_le _).trans_eq ?_
    rw [Multiset.map_map, Multiset.map_congr rfl fun a ha ↦ ?_, Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul, (hR _ hz).1]
    have hP := Multiset.prod_map_erase (f := fun c ↦ w - c) ha
    rw [Function.comp_apply, norm_mul, RCLike.norm_conj, ← norm_mul, hP]
  have hν : ‖ν (u z).1 1‖ ≤ ‖ν (u z).1‖ := by
    simpa using (ν (u z).1).le_opNorm 1
  have hμ : ‖μ (u z).1 1‖ ≤ ‖μ (u z).1‖ := by
    simpa using (μ (u z).1).le_opNorm 1
  rw [norm_mul, norm_neg, RCLike.norm_conj]
  calc _ ≤ ‖deriv (fun t ↦ (u t).1) z‖ * (m * ‖ν (u z).1‖ * ‖P‖ + ‖μ (u z).1‖ * (m * ‖P‖)) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, Complex.norm_natCast]
          gcongr
        · rw [norm_mul]
          gcongr
    _ = _ := by ring

/-- *Positivity of intersections with the root multigraph.* Let $`b_1, \ldots, b_m` be $`C^1` on an
open set $`U \subseteq \mathbb{C}`, with $`b_j(y) = e_j(R(y))` for multisets $`R(y)` of {lean}`m`
points, solving the equation of the elementary symmetric functions of {lean}`m` solutions of
$`D_C = \bar\partial + \nu W + \mu \bar W` with continuous forms {lean}`ν`, {lean}`μ`. Let
$`u : \mathbb{C} \to \mathbb{C} \times \mathbb{C}` be $`C^1` and $`J_N`-holomorphic on the unit disc
for the structure $`J_N` of $`D_C`, lying over {lean}`U`, and let $`\sigma : \mathbb{D} \to Y` be a
disc and $`F : Y \to \mathbb{C}` a continuous function with
$`F(\sigma z) = \prod_{a \in R(f z)} (g z - a)`, where $`u = (f, g)`; for instance
$`Y = U \times \mathbb{C}`, {lean}`σ` the restriction of {lean}`u` to $`\mathbb{D}` and
$`F(y, w) = P_y(w)`, whose zero set is the root multigraph over {lean}`U`,
$`\{(y, w) : y \in U, w \in R(y)\}`. If $`\sigma^{-1}(F^{-1}(0))` is compact and nonempty, the zero
charge of {lean}`σ` is positive. -/
theorem zeroCharge_pos_of_isJHolomorphicOn_normalModelStructure {Y : Type*} [TopologicalSpace Y]
    {F : C(Y, ℂ)} {σ : C(𝔻, Y)} (hU : IsOpen U) (hb : ∀ j ∈ Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Icc 1 m, b j y = (R y).esymm j)
    (hν : ContinuousOn ν U) (hμ : ContinuousOn μ U)
    (heq : ∀ y ∈ U, ∀ j ∈ Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {u : ℂ → ℂ × ℂ} (huU : Set.MapsTo (fun t ↦ (u t).1) (ball 0 1) U)
    (huC : ContDiffOn ℝ 1 u (ball 0 1))
    (hhol : IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (normalModelStructure (ν · 1) (μ · 1)) u (ball 0 1))
    (hF : ∀ z : 𝔻, F (σ z) = ((R (u z).1).map fun a ↦ (u z).2 - a).prod)
    (h : IsCompact (σ ⁻¹' (F ⁻¹' {0}))) (hZ : ∃ z, F (σ z) = 0) :
    0 < F.zeroCharge σ := by
  set f : ℂ → ℂ := fun t ↦ (u t).1
  have hJ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :=
    (hhol.isJHolomorphicWithinAt hz).isJHolomorphicAt_of_mem_nhds (isOpen_ball.mem_nhds hz)
  have hfd : DifferentiableOn ℂ f (ball 0 1) := fun z hz ↦
    (hJ z hz).differentiableAt_fst_of_normalModelStructure.differentiableWithinAt
  -- On the disc, `Φ` is the polynomial in `g` with coefficients `b_j ∘ f`, so it is `C¹`.
  have hΦC : ContDiffOn ℝ 1 (fun t ↦ ((R (u t).1).map fun a ↦ (u t).2 - a).prod) (ball 0 1) := by
    have hg : ContDiffOn ℝ 1 (fun t ↦ (u t).2) (ball 0 1) := contDiff_snd.comp_contDiffOn huC
    have hfC : ContDiffOn ℝ 1 f (ball 0 1) := contDiff_fst.comp_contDiffOn huC
    have hΨ : ContDiffOn ℝ 1
        (fun t ↦ (u t).2 ^ m + ∑ j ∈ Icc 1 m, (-1) ^ j * b j (f t) * (u t).2 ^ (m - j))
        (ball 0 1) :=
      (hg.pow m).add (ContDiffOn.sum fun j hj ↦
        (contDiffOn_const.mul ((hb j hj).comp hfC huU)).mul (hg.pow _))
    exact hΨ.congr fun t ht ↦
      (Multiset.pow_add_sum_eq_prod_map_sub (hR _ (huU ht)).1 (hR _ (huU ht)).2 _).symm
  refine ContinuousMap.zeroCharge_pos_of_norm_le h (fun z ↦ (hF z).symm) hΦC
    (M := fun z ↦ 2 * (m * ‖deriv f z‖ * (‖ν (f z)‖ + ‖μ (f z)‖))) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) hZ
  · -- The coefficient is continuous on the disc, hence bounded near each point.
    have hc : ContinuousAt (fun z ↦ 2 * (m * ‖deriv f z‖ * (‖ν (f z)‖ + ‖μ (f z)‖))) z := by
      have hfz : ContinuousAt f z := (hfd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
      have hd : ContinuousAt (deriv f) z :=
        ((hfd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
      have hνz : ContinuousAt (fun z ↦ ν (f z)) z :=
        (hν.continuousAt (hU.mem_nhds (huU hz))).comp hfz
      have hμz : ContinuousAt (fun z ↦ μ (f z)) z :=
        (hμ.continuousAt (hU.mem_nhds (huU hz))).comp hfz
      exact continuousAt_const.mul ((continuousAt_const.mul hd.norm).mul (hνz.norm.add hμz.norm))
    exact ⟨_, hc.eventually (eventually_le_nhds (lt_add_one _))⟩
  · rw [fderiv_apply_one_add_I_smul_fderiv_apply_I, norm_smul, Complex.norm_ofNat, mul_assoc]
    gcongr
    exact norm_conjWirtingerDeriv_prod_map_sub_apply_one_le_of_isJHolomorphicAt hU hR (huU hz)
      (fun j hj ↦ ((hb j hj).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (huU hz))) (heq _ (huU hz)) (hJ z hz)

end TauCeti
