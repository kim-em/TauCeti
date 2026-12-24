/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Shift
import Mathlib.Data.Set.UnionLift
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal branch of the regularized Gauss hypergeometric function

Euler's integral {forward_lean}`Complex.eulerIntegral a b c z` (DLMF 15.6.1) represents Olver's
regularized hypergeometric function $`\mathbf{F}(a, b; c; z)` where
$`0 < \operatorname{re} b < \operatorname{re} c` and
{forward_lean (ns := Complex)}`1 - z ∈ slitPlane`. A _continuation of Euler's integral_
({forward}`Complex.IsEulerContinuation`) is a function $`G` of
$`(a, b, c, z)` that, at every $`z` of the cut plane
{forward_lean (ns := Complex)}`1 - z ∈ slitPlane`, is entire in $`b` and in $`c` and agrees with
Euler's integral where $`0 < \operatorname{re} b < \operatorname{re} c`. Continuations exist: the
functions {forward_lean}`Complex.eulerIntegralShift p q` (Euler's integral continued by fixed
numbers of contiguous shifts) glue to one ({forward}`Complex.exists_isEulerContinuation`). They are
unique on the cut plane, by the identity theorem first in $`c` (from real $`c > b` for positive real
$`b`) and then in $`b` ({forward}`Complex.IsEulerContinuation.eq`). The principal branch
{forward}`Complex.regularizedGaussHypergeometric` is their common value on the cut plane, and $`0`
off it; {forward}`Complex.gaussHypergeometric` is $`\Gamma(c) \mathbf{F}(a, b; c; z)` (DLMF 15.2.1).

## Main definitions

* {forward_lean}`Complex.IsEulerContinuation G`: $`G` continues Euler's integral on the cut plane.
* {forward_lean}`Complex.regularizedGaussHypergeometric a b c z`: the principal branch of
  $`\mathbf{F}(a, b; c; z)`.
* {forward_lean}`Complex.gaussHypergeometric a b c z`: the principal branch of
  $`F(a, b; c; z) = \Gamma(c) \mathbf{F}`.

## Main results

* {forward}`Complex.IsEulerContinuation.eq`, {forward}`Complex.exists_isEulerContinuation`:
  uniqueness and existence.
* {forward}`Complex.regularizedGaussHypergeometric_shift_c`,
  {forward}`Complex.regularizedGaussHypergeometric_shift_b`: the shift relations in $`c` and in
  $`b` (the regularized DLMF 15.5.15 and 15.5.16\_5).
* {forward}`Complex.regularizedGaussHypergeometric_eq_eulerIntegral`: DLMF 15.6.1.
* {forward}`Complex.regularizedGaussHypergeometric_eq_regularizedGaussHGFun`: DLMF 15.2.2, the
  series on the unit disk; {forward}`Complex.gaussHypergeometric_eq_ordinaryHypergeometric`:
  DLMF 15.2.1.
* {forward}`Complex.differentiableOn_regularizedGaussHypergeometric`: joint holomorphy on
  $`\mathbb{C}^3` times the cut plane; {forward}`Complex.analyticOnNhd_gaussHypergeometric`:
  holomorphy of $`F` in $`z` on the cut plane.
* {forward}`Complex.regularizedGaussHypergeometric_comm`,
  {forward}`Complex.regularizedGaussHypergeometric_conj`: symmetry in $`a`, $`b` and conjugation.

## References

* N. N. Lebedev, _Special Functions and Their Applications_, (9.1.7)–(9.1.8), pp. 240–241,
  and §9.4, pp. 245–246.
* NIST _Digital Library of Mathematical Functions_, §15.2 and 15.6.1,
  {url}`https://dlmf.nist.gov/15.2`, {url}`https://dlmf.nist.gov/15.6.E1`.

Adapted from B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), files
DLMF/Hypergeometric/Basic/PrincipalBranch.lean and DLMF/Hypergeometric/Basic/CutPlane.lean,
here built on Tau Ceti's fixed-count continuations {name}`Complex.eulerIntegralShift`.
-/

public section

open Set Filter Topology
open scoped ComplexConjugate

namespace Complex

/-- {lean}`G` continues Euler's integral: at every $`z` of the cut plane it is entire in $`b` and in
$`c` (the other arguments fixed), and it equals Euler's integral where
$`0 < \operatorname{re} b < \operatorname{re} c`. -/
def IsEulerContinuation (G : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  (∀ a c z, 1 - z ∈ slitPlane → Differentiable ℂ fun b => G a b c z) ∧
  (∀ a b z, 1 - z ∈ slitPlane → Differentiable ℂ fun c => G a b c z) ∧
  (∀ a b c z, 1 - z ∈ slitPlane → 0 < b.re → b.re < c.re → G a b c z = eulerIntegral a b c z)

/-- The two differentiability conditions and integral identity characterizing a continuation. -/
theorem isEulerContinuation_iff (G : ℂ → ℂ → ℂ → ℂ → ℂ) :
    IsEulerContinuation G ↔
      (∀ a c z, 1 - z ∈ slitPlane → Differentiable ℂ fun b => G a b c z) ∧
      (∀ a b z, 1 - z ∈ slitPlane → Differentiable ℂ fun c => G a b c z) ∧
      (∀ a b c z, 1 - z ∈ slitPlane → 0 < b.re → b.re < c.re →
        G a b c z = eulerIntegral a b c z) := (Iff.rfl)

open scoped Classical in
/-- The principal branch of Olver's regularized hypergeometric function $`\mathbf{F}(a, b; c; z)`
(DLMF 15.2.2), for all complex parameters and {lean}`1 - z ∈ slitPlane`: the value of a continuation
of Euler's integral, which exists and is unique on the cut plane
({forward}`Complex.exists_isEulerContinuation`, {forward}`Complex.IsEulerContinuation.eq`). The
value $`0` off the cut plane is junk. -/
noncomputable def regularizedGaussHypergeometric (a b c z : ℂ) : ℂ :=
  if h : ∃ G, IsEulerContinuation G then
    if 1 - z ∈ slitPlane then h.choose a b c z else 0
  else 0

/-- The principal branch of the Gauss hypergeometric function
$`F(a, b; c; z) = \Gamma(c) \mathbf{F}(a, b; c; z)` (DLMF 15.2.1); the value $`0` at
$`c \in \{0, -1, -2, \ldots\}` is Mathlib's junk value of $`\Gamma`. -/
noncomputable def gaussHypergeometric (a b c z : ℂ) : ℂ :=
  Gamma c * regularizedGaussHypergeometric a b c z

/-- The defining formula of {name}`Complex.gaussHypergeometric`. -/
theorem gaussHypergeometric_def (a b c z : ℂ) :
    gaussHypergeometric a b c z = Gamma c * regularizedGaussHypergeometric a b c z := (rfl)

/-! ### Uniqueness -/

/-- *Uniqueness of the continuation*: two continuations of Euler's integral agree on the cut
plane. -/
theorem IsEulerContinuation.eq {G₁ G₂ : ℂ → ℂ → ℂ → ℂ → ℂ} (h₁ : IsEulerContinuation G₁)
    (h₂ : IsEulerContinuation G₂) {a b c z : ℂ} (hz : 1 - z ∈ slitPlane) :
    G₁ a b c z = G₂ a b c z := by
  refine congrFun ((h₁.1 a c z hz).eq_of_ofReal_gt_eq (h₂.1 a c z hz) (a := 0) ?_) b
  intro t ht
  refine congrFun ((h₁.2.1 a t z hz).eq_of_ofReal_gt_eq (h₂.2.1 a t z hz) (a := t) ?_) c
  intro u hu
  exact (h₁.2.2 a t u z hz ht hu).trans (h₂.2.2 a t u z hz ht hu).symm

/-! ### Existence -/

open scoped Classical in
/-- The glued continuation: {forward_lean}`Complex.eulerIntegralShift p q` with counts $`p`, $`q`
chosen so that the point lies in {forward_lean}`Complex.eulerIntegralShiftRegion p q`, and $`0` off
the cut plane. -/
private noncomputable def eulerContinuation (a b c z : ℂ) : ℂ :=
  if hz : 1 - z ∈ slitPlane then
    iUnionLift (fun i : ℕ × ℕ => eulerIntegralShiftRegion i.1 i.2)
      (fun i x => eulerIntegralShift i.1 i.2 x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)
      (fun _ _ _ hx hy => eulerIntegralShift_eq_eulerIntegralShift hx hy)
      {x : ℂ × ℂ × ℂ × ℂ | 1 - x.2.2.2 ∈ slitPlane} (by
        intro x hx
        obtain ⟨p, q, hpq⟩ := exists_mem_eulerIntegralShiftRegion x.1 x.2.1 x.2.2.1 hx
        exact mem_iUnion.mpr ⟨(p, q), hpq⟩)
      ⟨(a, b, c, z), hz⟩
  else 0

/-- The glued continuation agrees with every {lean}`eulerIntegralShift p q` on its region. -/
private theorem eulerContinuation_eq {p q : ℕ} {a b c z : ℂ}
    (hx : (a, b, c, z) ∈ eulerIntegralShiftRegion p q) :
    eulerContinuation a b c z = eulerIntegralShift p q a b c z := by
  rw [eulerContinuation, dite_eq_left (mem_eulerIntegralShiftRegion.mp hx).2.2]
  exact iUnionLift_of_mem _ (i := (p, q)) hx

/-- The glued continuation is jointly holomorphic on $`\mathbb{C}^3` times the cut plane. -/
private theorem analyticAt_eulerContinuation {x : ℂ × ℂ × ℂ × ℂ} (hx : 1 - x.2.2.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun y : ℂ × ℂ × ℂ × ℂ => eulerContinuation y.1 y.2.1 y.2.2.1 y.2.2.2) x := by
  obtain ⟨p, q, hpq⟩ := exists_mem_eulerIntegralShiftRegion x.1 x.2.1 x.2.2.1 hx
  refine (analyticOnNhd_eulerIntegralShift p q x hpq).congr ?_
  filter_upwards [(isOpen_eulerIntegralShiftRegion p q).mem_nhds hpq] with y hy
  exact (eulerContinuation_eq hy).symm

/-- The glued continuation continues Euler's integral. -/
private theorem isEulerContinuation_eulerContinuation : IsEulerContinuation eulerContinuation := by
  refine ⟨fun a c z hz b => ?_, fun a b z hz c => ?_, fun a b c z hz hb hbc => ?_⟩
  · exact ((analyticAt_eulerContinuation (x := (a, b, c, z)) hz).comp
      (f := fun b : ℂ => (a, b, c, z)) (by fun_prop)).differentiableAt
  · exact ((analyticAt_eulerContinuation (x := (a, b, c, z)) hz).comp
      (f := fun c : ℂ => (a, b, c, z)) (by fun_prop)).differentiableAt
  · have hx : (a, b, c, z) ∈ eulerIntegralShiftRegion 0 0 := by simpa using ⟨hb, hbc, hz⟩
    rw [eulerContinuation_eq hx, eulerIntegralShift_zero_zero]

/-- *Existence of the continuation*: the functions {forward_lean}`Complex.eulerIntegralShift p q`
glue to a continuation of Euler's integral. -/
theorem exists_isEulerContinuation : ∃ G, IsEulerContinuation G :=
  ⟨eulerContinuation, isEulerContinuation_eulerContinuation⟩

/-! ### The principal branch -/

/-- On the cut plane, $`\mathbf{F}` is the value of any continuation of Euler's integral. -/
theorem IsEulerContinuation.regularizedGaussHypergeometric_eq {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hG : IsEulerContinuation G) {a b c z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z = G a b c z := by
  have h : ∃ G, IsEulerContinuation G := ⟨G, hG⟩
  rw [regularizedGaussHypergeometric, dite_eq_left h, ite_eq_left hz]
  exact h.choose_spec.eq hG hz

/-- Off the cut plane, $`\mathbf{F}` has the junk value $`0`. -/
@[simp] theorem regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane {a b c z : ℂ}
    (hz : 1 - z ∉ slitPlane) : regularizedGaussHypergeometric a b c z = 0 := by
  simp [regularizedGaussHypergeometric, hz]

/-- Off the cut plane, $`F` has the junk value $`0`. -/
@[simp] theorem gaussHypergeometric_of_one_sub_notMem_slitPlane {a b c z : ℂ}
    (hz : 1 - z ∉ slitPlane) : gaussHypergeometric a b c z = 0 := by
  simp [gaussHypergeometric_def, hz]

/-- At a pole $`c = -n` of $`\Gamma(c)`, $`F` has the junk value $`0`. -/
@[simp] theorem gaussHypergeometric_neg_natCast_lower (a b : ℂ) (n : ℕ) (z : ℂ) :
    gaussHypergeometric a b (-n) z = 0 := by
  simp [gaussHypergeometric_def, Gamma_neg_nat_eq_zero]

/-- At $`c = 0`, $`F` has the junk value $`0`. -/
@[simp] theorem gaussHypergeometric_zero_lower (a b z : ℂ) : gaussHypergeometric a b 0 z = 0 := by
  simp [gaussHypergeometric_def]

/-- On its region, $`\mathbf{F}` is {lean}`Complex.eulerIntegralShift p q`. -/
theorem regularizedGaussHypergeometric_eq_eulerIntegralShift {p q : ℕ} {a b c z : ℂ}
    (hx : (a, b, c, z) ∈ eulerIntegralShiftRegion p q) :
    regularizedGaussHypergeometric a b c z = eulerIntegralShift p q a b c z := by
  rw [isEulerContinuation_eulerContinuation.regularizedGaussHypergeometric_eq
      (mem_eulerIntegralShiftRegion.mp hx).2.2,
    eulerContinuation_eq hx]

/-- $`\mathbf{F}` continues Euler's integral. -/
theorem isEulerContinuation_regularizedGaussHypergeometric :
    IsEulerContinuation regularizedGaussHypergeometric := by
  obtain ⟨G, hG⟩ := exists_isEulerContinuation
  have h (a b c z : ℂ) (hz : 1 - z ∈ slitPlane) :
      regularizedGaussHypergeometric a b c z = G a b c z :=
    hG.regularizedGaussHypergeometric_eq hz
  refine ⟨fun a c z hz => ?_, fun a b z hz => ?_, fun a b c z hz hb hbc => ?_⟩
  · simpa only [h _ _ _ _ hz] using hG.1 a c z hz
  · simpa only [h _ _ _ _ hz] using hG.2.1 a b z hz
  · rw [h a b c z hz, hG.2.2 a b c z hz hb hbc]

/-- *DLMF 15.6.1*: $`\mathbf{F}` is Euler's integral where
$`0 < \operatorname{re} b < \operatorname{re} c`, on the cut plane. -/
theorem regularizedGaussHypergeometric_eq_eulerIntegral {a b c z : ℂ} (hz : 1 - z ∈ slitPlane)
    (hb : 0 < b.re) (hbc : b.re < c.re) :
    regularizedGaussHypergeometric a b c z = eulerIntegral a b c z :=
  isEulerContinuation_regularizedGaussHypergeometric.2.2 a b c z hz hb hbc

/-- *The shift relation in {lean}`c`* (the regularized DLMF 15.5.15):
$`\mathbf{F}(a, b; c; z) = (c - a) \mathbf{F}(a, b; c + 1; z) + a \mathbf{F}(a + 1, b; c + 1; z)`.
Off the cut plane all terms are $`0`. -/
theorem regularizedGaussHypergeometric_shift_c (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      (c - a) * regularizedGaussHypergeometric a b (c + 1) z +
        a * regularizedGaussHypergeometric (a + 1) b (c + 1) z := by
  by_cases hz : 1 - z ∉ slitPlane
  · simp only [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz, mul_zero, add_zero]
  rw [not_not] at hz
  obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c hz
  have hx' : (a, b, c, z) ∈ eulerIntegralShiftRegion p (q + 1) :=
    eulerIntegralShiftRegion_subset le_rfl (by omega) hx
  rw [regularizedGaussHypergeometric_eq_eulerIntegralShift hx', eulerIntegralShift_succ_right,
    regularizedGaussHypergeometric_eq_eulerIntegralShift
      (mem_eulerIntegralShiftRegion_shift_c a hx'),
    regularizedGaussHypergeometric_eq_eulerIntegralShift
      (mem_eulerIntegralShiftRegion_shift_c (a + 1) hx')]

/-- *The shift relation in {lean}`b`* (the regularized DLMF 15.5.16\_5):
$`\mathbf{F}(a, b; c; z) = \mathbf{F}(a, b + 1; c; z) - a z \mathbf{F}(a + 1, b + 1; c + 1; z)`.
Off the cut plane all terms are $`0`. -/
theorem regularizedGaussHypergeometric_shift_b (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      regularizedGaussHypergeometric a (b + 1) c z -
        a * z * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z := by
  by_cases hz : 1 - z ∉ slitPlane
  · simp only [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz, mul_zero, sub_zero]
  rw [not_not] at hz
  obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c hz
  have hx' : (a, b, c, z) ∈ eulerIntegralShiftRegion (p + 1) (q + 1) :=
    eulerIntegralShiftRegion_subset (Nat.le_succ p) (by omega) hx
  rw [regularizedGaussHypergeometric_eq_eulerIntegralShift hx', eulerIntegralShift_succ_left,
    regularizedGaussHypergeometric_eq_eulerIntegralShift
      (mem_eulerIntegralShiftRegion_shift_b a hx'),
    regularizedGaussHypergeometric_eq_eulerIntegralShift
      (mem_eulerIntegralShiftRegion_shift_bc (a + 1) hx')]

/-- *DLMF 15.2.2*: on the unit disk, $`\mathbf{F}` is the series
{name}`Complex.regularizedGaussHGFun`, for all parameters. -/
theorem regularizedGaussHypergeometric_eq_regularizedGaussHGFun (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) : regularizedGaussHypergeometric a b c z = regularizedGaussHGFun a b c z := by
  obtain ⟨p, q, hx⟩ := exists_mem_eulerIntegralShiftRegion a b c
    (one_sub_mem_slitPlane_of_norm_lt_one hz)
  rw [regularizedGaussHypergeometric_eq_eulerIntegralShift hx,
    eulerIntegralShift_eq_regularizedGaussHGFun (mem_eulerIntegralShiftRegion.mp hx).1
      (mem_eulerIntegralShiftRegion.mp hx).2.1 hz]

/-- The regularized principal branch at zero is the reciprocal gamma function. -/
@[simp] theorem regularizedGaussHypergeometric_zero (a b c : ℂ) :
    regularizedGaussHypergeometric a b c 0 = (Gamma c)⁻¹ := by
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (by simp),
    regularizedGaussHGFun_zero]

/-- *DLMF 15.2.1*: on the unit disk, $`F(a, b; c; z)` is Mathlib's $`{}_2F_1` when
$`c \notin \{0, -1, -2, \ldots\}`. -/
theorem gaussHypergeometric_eq_ordinaryHypergeometric (a b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) : gaussHypergeometric a b c z = ₂F₁ a b c z := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c hz,
    Gamma_mul_regularizedGaussHGFun hc]

/-- $`F(a, b; c; 0) = 1` when $`c \notin \{0, -1, -2, \ldots\}`. -/
@[simp] theorem gaussHypergeometric_zero (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    gaussHypergeometric a b c 0 = 1 := by
  rw [gaussHypergeometric_eq_ordinaryHypergeometric a b hc (by simp), ordinaryHypergeometric_zero]

/-- *Joint holomorphy*: $`(a, b, c, z) \mapsto \mathbf{F}(a, b; c; z)` is analytic at every point of
$`\mathbb{C}^3` times the cut plane. -/
theorem analyticAt_regularizedGaussHypergeometric {x : ℂ × ℂ × ℂ × ℂ}
    (hx : 1 - x.2.2.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun y : ℂ × ℂ × ℂ × ℂ =>
      regularizedGaussHypergeometric y.1 y.2.1 y.2.2.1 y.2.2.2) x := by
  refine (analyticAt_eulerContinuation hx).congr ?_
  have hU : IsOpen {y : ℂ × ℂ × ℂ × ℂ | 1 - y.2.2.2 ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (isEulerContinuation_eulerContinuation.regularizedGaussHypergeometric_eq hy).symm

/-- *Joint holomorphy* on $`\mathbb{C}^3` times the cut plane. -/
theorem differentiableOn_regularizedGaussHypergeometric :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ × ℂ =>
      regularizedGaussHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) :=
  fun _ hx => (analyticAt_regularizedGaussHypergeometric hx.2.2.2).differentiableAt
    |>.differentiableWithinAt

/-- $`\mathbf{F}(a, b; c; \cdot)` is holomorphic on the cut plane. -/
theorem analyticOnNhd_regularizedGaussHypergeometric (a b c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHypergeometric a b c) {z | 1 - z ∈ slitPlane} :=
  fun z hz => (analyticAt_regularizedGaussHypergeometric (x := (a, b, c, z)) hz).comp
    (f := fun w : ℂ => (a, b, c, w)) (by fun_prop)

/-- $`F(a, b; c; \cdot) = \Gamma(c) \mathbf{F}(a, b; c; \cdot)` is holomorphic on the cut plane. -/
theorem analyticOnNhd_gaussHypergeometric (a b c : ℂ) :
    AnalyticOnNhd ℂ (gaussHypergeometric a b c) {z | 1 - z ∈ slitPlane} := by
  rw [show gaussHypergeometric a b c = fun z => Gamma c * regularizedGaussHypergeometric a b c z
    from funext (gaussHypergeometric_def a b c)]
  exact fun z hz => analyticAt_const.mul (analyticOnNhd_regularizedGaussHypergeometric a b c z hz)

/-- *Symmetry in {lean}`a` and {lean}`b`*: $`\mathbf{F}(a, b; c; z) = \mathbf{F}(b, a; c; z)`. -/
theorem regularizedGaussHypergeometric_comm (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z = regularizedGaussHypergeometric b a c z := by
  by_cases hz : 1 - z ∈ slitPlane
  · refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
      (analyticOnNhd_regularizedGaussHypergeometric a b c)
      (analyticOnNhd_regularizedGaussHypergeometric b a c) (fun w hw => ?_) hz
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (mem_ball_zero_iff.mp hw),
      regularizedGaussHypergeometric_eq_regularizedGaussHGFun b a c (mem_ball_zero_iff.mp hw)]
    exact congrFun (regularizedGaussHGFun_symm a b c) w
  · rw [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz,
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz]

/-- *Conjugation*:
$`\mathbf{F}(\overline{a}, \overline{b}; \overline{c}; \overline{z}) = \overline{\mathbf{F}(a, b; c; z)}`.
-/
theorem regularizedGaussHypergeometric_conj (a b c z : ℂ) :
    regularizedGaussHypergeometric (conj a) (conj b) (conj c) (conj z) =
      conj (regularizedGaussHypergeometric a b c z) := by
  have hiff (w : ℂ) : 1 - conj w ∈ slitPlane ↔ 1 - w ∈ slitPlane := by
    simpa using conj_mem_slitPlane (z := 1 - w)
  by_cases hz : 1 - z ∈ slitPlane
  · -- `z ↦ conj 𝐅(conj a, conj b; conj c; conj z)` is holomorphic on the cut plane and is
    -- `𝐅(a, b; c; z)` on the unit disk, where both are series
    have hg : AnalyticOnNhd ℂ
        (conj ∘ regularizedGaussHypergeometric (conj a) (conj b) (conj c) ∘ conj)
        {w | 1 - w ∈ slitPlane} := fun w hw =>
      TauCeti.analyticAt_conj_conj_iff.mpr
        (analyticOnNhd_regularizedGaussHypergeometric _ _ _ (conj w) ((hiff w).mpr hw))
    have h := eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
      (analyticOnNhd_regularizedGaussHypergeometric a b c) hg (fun w hw => ?_) hz
    · simp only [Function.comp_apply] at h
      rw [h, conj_conj]
    · have hw' : ‖conj w‖ < 1 := by rwa [norm_conj, ← mem_ball_zero_iff]
      simp only [Function.comp_apply]
      rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ (mem_ball_zero_iff.mp hw),
        regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw',
        regularizedGaussHGFun_conj, conj_conj]
  · rw [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz,
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane (mt (hiff z).mp hz), map_zero]

end Complex
