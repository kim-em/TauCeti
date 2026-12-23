/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import scripts.DocRoles

set_option doc.verso true

/-!
# Rademacher type and cotype

A seminormed group $`E` has _(Rademacher) type $`p` with constant $`C`_ if every finite family $`y`
in $`E` satisfies $`R_2(y) \le C \|y\|_p`, and _cotype $`q` with constant $`C`_ if
$`\|y\|_q \le C R_2(y)`, where
$`R_2(y) = \left(\mathbb{E}_\varepsilon \left\|\sum_i \varepsilon_i y_i\right\|^2\right)^{1/2}` is
the Rademacher second moment. The $`\mathcal{l}^p` norms of the family are written as norms of
{forward_lean}`WithLp.toLp p y`: for $`0 < p < \infty` this is
$`\left(\sum_i \|y_i\|^p\right)^{1/p}`, for $`p = \infty` it is the maximum of the norms, and for
$`p = 0` it is the number of members of nonzero norm. Type and cotype measure how far the average of
the signed sums of a family may stray from that of an orthogonal family: since distinct signs are
orthogonal on average, inner product spaces have type $`2` and cotype $`2` with constant $`1`. The
interesting range is $`1 \le p \le 2` and $`2 \le q \le \infty`: every seminormed group has type
$`1` and every real normed space has cotype $`\infty`, with constant $`1`, while no nonzero real
normed space has type $`p > 2` or cotype $`q < 2`, whatever the constant.

Both notions pass to the domain of an additive map $`f : E \to F` with $`\|x\| \le K \|f x\|` and
$`\|f x\| \le M \|x\|`, the constant being multiplied by $`K M`. In particular they pass with the
same constant along linear isometries, hence to subspaces, and along a bounded linear equivalence
$`U` with the constant multiplied by $`\|U\| \|U^{-1}\|`.

## Main declarations

* {forward}`TauCeti.HasType`, {forward}`TauCeti.HasCotype`: Rademacher type $`p` and cotype $`q`
  with constant $`C`.
* {forward}`TauCeti.HasType.rademacherSecondMoment_le`, {forward}`TauCeti.HasCotype.norm_toLp_le`:
  the defining inequalities for families indexed by any finite type.
* {forward}`TauCeti.HasType.of_map`, {forward}`TauCeti.HasCotype.of_map`: transport along bounded
  additive maps with a lower bound; {forward}`TauCeti.HasType.of_linearIsometry`,
  {forward}`TauCeti.HasCotype.of_linearIsometry` and
  {forward}`TauCeti.HasType.of_continuousLinearEquiv`,
  {forward}`TauCeti.HasCotype.of_continuousLinearEquiv` specialise them, and
  {forward}`TauCeti.HasType.separationQuotient`, {forward}`TauCeti.HasCotype.separationQuotient`
  transport type and cotype to {name}`SeparationQuotient`.
* {forward}`TauCeti.hasType_one`, {forward}`TauCeti.hasCotype_top`: the trivial type and cotype.
* {forward}`TauCeti.hasType_two_of_innerProductSpace`,
  {forward}`TauCeti.hasCotype_two_of_innerProductSpace`: inner product spaces have type and cotype
  $`2` with constant $`1`.
* {forward}`TauCeti.HasType.le_two`, {forward}`TauCeti.HasCotype.two_le`: a nonzero real normed
  space has no type $`p > 2` and no cotype $`q < 2`.

## References

* G. Pisier, _Grothendieck's theorem, past and present_, Bull. Amer. Math. Soc. 49 (2012), §9.
* F. Albiac and N. J. Kalton, _Topics in Banach Space Theory_, §6.2.
-/

public section

noncomputable section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

variable (E) in
/-- {lean}`E` has _Rademacher type {lean}`p` with constant {lean}`C`_ if every finite family $`y` in
{lean}`E` satisfies $`R_2(y) \le C \|y\|_p`, where $`\|y\|_p`, the norm of {name}`WithLp.toLp`
applied to $`p` and $`y`, is the $`\mathcal{l}^p` norm of the family:
$`\left(\sum_i \|y_i\|^p\right)^{1/p}` for $`0 < p < \infty`, the largest $`\|y_i\|` for
$`p = \infty`, and the number of $`y_i` of nonzero norm for $`p = 0`. -/
def HasType (p : ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (y : Fin n → E), rademacherSecondMoment y ≤ C * ‖WithLp.toLp p y‖

variable (E) in
/-- {lean}`E` has _Rademacher cotype {lean}`q` with constant {lean}`C`_ if every finite family $`y`
in {lean}`E` satisfies $`\|y\|_q \le C R_2(y)`, where $`\|y\|_q`, the norm of {name}`WithLp.toLp`
applied to $`q` and $`y`, is the $`\mathcal{l}^q` norm of the family:
$`\left(\sum_i \|y_i\|^q\right)^{1/q}` for $`0 < q < \infty`, the largest $`\|y_i\|` for
$`q = \infty`, and the number of $`y_i` of nonzero norm for $`q = 0`. -/
def HasCotype (q : ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp q y‖ ≤ C * rademacherSecondMoment y

variable {p q : ℝ≥0∞} {C C' : ℝ≥0}

/-- The defining inequality of type {lean}`p` with constant {lean}`C`, for families indexed by
{forward_lean}`Fin n`. -/
theorem hasType_iff :
    HasType E p C ↔ ∀ (n : ℕ) (y : Fin n → E), rademacherSecondMoment y ≤ C * ‖WithLp.toLp p y‖ :=
  Iff.rfl

/-- The defining inequality of cotype {lean}`q` with constant {lean}`C`, for families indexed by
{forward_lean}`Fin n`. -/
theorem hasCotype_iff :
    HasCotype E q C ↔
      ∀ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp q y‖ ≤ C * rademacherSecondMoment y :=
  Iff.rfl

/-- A type constant may be enlarged. -/
theorem HasType.mono_const (h : HasType E p C) (hC : C ≤ C') : HasType E p C' := fun n y ↦
  (h n y).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hC) (PiLp.norm_nonneg' _))

/-- A cotype constant may be enlarged. -/
theorem HasCotype.mono_const (h : HasCotype E q C) (hC : C ≤ C') : HasCotype E q C' :=
  fun n y ↦ (h n y).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hC) (rademacherSecondMoment_nonneg _))

section Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The type inequality holds for families indexed by any finite type. -/
theorem HasType.rademacherSecondMoment_le (h : HasType E p C) (y : ι → E) :
    rademacherSecondMoment y ≤ C * ‖WithLp.toLp p y‖ := by
  let e := Fintype.equivFin ι
  have hy := h _ (y ∘ e.symm)
  rwa [rademacherSecondMoment_comp_equiv, PiLp.norm_toLp_comp_equiv] at hy

/-- The cotype inequality holds for families indexed by any finite type. -/
theorem HasCotype.norm_toLp_le (h : HasCotype E q C) (y : ι → E) :
    ‖WithLp.toLp q y‖ ≤ C * rademacherSecondMoment y := by
  let e := Fintype.equivFin ι
  have hy := h _ (y ∘ e.symm)
  rwa [rademacherSecondMoment_comp_equiv, PiLp.norm_toLp_comp_equiv] at hy

end Fintype

/-! ### Transport -/

section Transport

variable {𝓕 : Type*} [FunLike 𝓕 E F] [AddMonoidHomClass 𝓕 E F] {K M : ℝ≥0}

/-- Type passes to the domain of an additive map {lean}`f` with $`\|x\| \le K \|f x\|` and
$`\|f x\| \le M \|x\|`, the constant being multiplied by $`K M`. -/
theorem HasType.of_map [Fact (1 ≤ p)] (h : HasType F p C) (f : 𝓕) (hK : ∀ x, ‖x‖ ≤ K * ‖f x‖)
    (hM : ∀ x, ‖f x‖ ≤ M * ‖x‖) : HasType E p (K * C * M) := fun n y ↦ calc
  rademacherSecondMoment y ≤ K * rademacherSecondMoment (fun i ↦ f (y i)) :=
    rademacherSecondMoment_le_mul_map f hK y
  _ ≤ K * (C * (M * ‖WithLp.toLp p y‖)) := by
    gcongr
    exact (h n _).trans (by gcongr; exact PiLp.norm_toLp_comp_le hM y)
  _ = (K * C * M : ℝ≥0) * ‖WithLp.toLp p y‖ := by push_cast; ring

/-- Cotype passes to the domain of an additive map {lean}`f` with $`\|x\| \le K \|f x\|` and
$`\|f x\| \le M \|x\|`, the constant being multiplied by $`K M`. -/
theorem HasCotype.of_map [Fact (1 ≤ q)] (h : HasCotype F q C) (f : 𝓕)
    (hK : ∀ x, ‖x‖ ≤ K * ‖f x‖) (hM : ∀ x, ‖f x‖ ≤ M * ‖x‖) : HasCotype E q (K * C * M) :=
  fun n y ↦ calc
  ‖WithLp.toLp q y‖ ≤ K * ‖WithLp.toLp q (fun i ↦ f (y i))‖ :=
    PiLp.norm_le_mul_of_forall_norm_le_mul fun i ↦ hK (y i)
  _ ≤ K * (C * (M * rademacherSecondMoment y)) := by
    gcongr
    exact (h n _).trans (by gcongr; exact rademacherSecondMoment_map_le f hM y)
  _ = (K * C * M : ℝ≥0) * rademacherSecondMoment y := by push_cast; ring

/-- Type passes along linear isometries with the same constant; in particular it passes to
subspaces, through {name}`Submodule.subtypeₗᵢ`. -/
theorem HasType.of_linearIsometry {R : Type*} [Semiring R] [Module R E] [Module R F]
    (h : HasType F p C) (f : E →ₗᵢ[R] F) : HasType E p C := fun n y ↦ by
  have hR := rademacherSecondMoment_le_mul_map f (K := 1) (fun x ↦ by simp) y
  have hy : ‖WithLp.toLp p fun i ↦ f (y i)‖ = ‖WithLp.toLp p y‖ :=
    le_antisymm (PiLp.norm_mono fun i ↦ by simp) (PiLp.norm_mono fun i ↦ by simp)
  rw [one_mul] at hR
  rw [← hy]
  exact hR.trans (h n _)

/-- Cotype passes along linear isometries with the same constant; in particular it passes to
subspaces, through {name}`Submodule.subtypeₗᵢ`. -/
theorem HasCotype.of_linearIsometry {R : Type*} [Semiring R] [Module R E] [Module R F]
    (h : HasCotype F q C) (f : E →ₗᵢ[R] F) : HasCotype E q C := fun n y ↦ by
  have hR := rademacherSecondMoment_map_le f (M := 1) (fun x ↦ by simp) y
  have hy : ‖WithLp.toLp q fun i ↦ f (y i)‖ = ‖WithLp.toLp q y‖ :=
    le_antisymm (PiLp.norm_mono fun i ↦ by simp) (PiLp.norm_mono fun i ↦ by simp)
  rw [one_mul] at hR
  rw [← hy]
  exact (h n _).trans (by gcongr)

section ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- Type passes along a bounded linear equivalence {lean}`U`, the constant being multiplied by
$`\|U^{-1}\| \|U\|`. -/
theorem HasType.of_continuousLinearEquiv [Fact (1 ≤ p)] (h : HasType F p C) (U : E ≃L[𝕜] F) :
    HasType E p (‖(U.symm : F →L[𝕜] E)‖₊ * C * ‖(U : E →L[𝕜] F)‖₊) :=
  h.of_map U (fun x ↦ by simpa using (U.symm : F →L[𝕜] E).le_opNorm (U x))
    fun x ↦ (U : E →L[𝕜] F).le_opNorm x

/-- Cotype passes along a bounded linear equivalence {lean}`U`, the constant being multiplied by
$`\|U^{-1}\| \|U\|`. -/
theorem HasCotype.of_continuousLinearEquiv [Fact (1 ≤ q)] (h : HasCotype F q C)
    (U : E ≃L[𝕜] F) : HasCotype E q (‖(U.symm : F →L[𝕜] E)‖₊ * C * ‖(U : E →L[𝕜] F)‖₊) :=
  h.of_map U (fun x ↦ by simpa using (U.symm : F →L[𝕜] E).le_opNorm (U x))
    fun x ↦ (U : E →L[𝕜] F).le_opNorm x

end ContinuousLinearEquiv

end Transport

/-- Rademacher type passes from a seminormed group to its separation quotient with the same
constant. -/
theorem HasType.separationQuotient (h : HasType E p C) :
    HasType (SeparationQuotient E) p C := by
  rw [hasType_iff]
  intro n z
  choose y hy using fun i ↦ SeparationQuotient.surjective_mk (z i)
  have hz : z = fun i ↦ SeparationQuotient.mk (y i) := funext fun i ↦ (hy i).symm
  rw [hz, PiLp.norm_toLp_comp_separationQuotient, rademacherSecondMoment_comp_separationQuotient]
  exact h.rademacherSecondMoment_le y

/-- Rademacher cotype passes from a seminormed group to its separation quotient with the same
constant. -/
theorem HasCotype.separationQuotient (h : HasCotype E q C) :
    HasCotype (SeparationQuotient E) q C := by
  rw [hasCotype_iff]
  intro n z
  choose y hy using fun i ↦ SeparationQuotient.surjective_mk (z i)
  have hz : z = fun i ↦ SeparationQuotient.mk (y i) := funext fun i ↦ (hy i).symm
  rw [hz, PiLp.norm_toLp_comp_separationQuotient, rademacherSecondMoment_comp_separationQuotient]
  exact h.norm_toLp_le y

/-! ### Examples -/

variable (E) in
/-- Every seminormed group has type $`1` with constant $`1`. -/
theorem hasType_one : HasType E 1 1 := fun n y ↦ by
  simpa [PiLp.norm_eq_of_L1] using rademacherSecondMoment_le_sum_norm y

variable (E) in
/-- Every real normed space has cotype $`\infty` with constant $`1`. -/
theorem hasCotype_top [NormedSpace ℝ E] : HasCotype E ∞ 1 := fun n y ↦ by
  rw [PiLp.norm_eq_ciSup, NNReal.coe_one, one_mul]
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp
  exact ciSup_le fun i ↦ norm_le_rademacherSecondMoment y i

section InnerProductSpace

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

include 𝕜 in
/-- An inner product space has type $`2` with constant $`1`. -/
theorem hasType_two_of_innerProductSpace : HasType H 2 1 := fun n y ↦ by
  rw [rademacherSecondMoment_eq_norm_toLp_two 𝕜, NNReal.coe_one, one_mul]

include 𝕜 in
/-- An inner product space has cotype $`2` with constant $`1`. -/
theorem hasCotype_two_of_innerProductSpace : HasCotype H 2 1 := fun n y ↦ by
  rw [rademacherSecondMoment_eq_norm_toLp_two 𝕜, NNReal.coe_one, one_mul]

end InnerProductSpace

/-! ### Bounds on the exponents -/

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- A nonzero real normed space has no Rademacher type $`p > 2`: the family of $`n` copies of a
nonzero vector has $`R_2 = \sqrt{n} \|y\|` but $`\mathcal{l}^p` norm $`n^{1 / p} \|y\|`. -/
theorem HasType.le_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Nontrivial G]
    (h : HasType G p C) : p ≤ 2 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : G)
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have key : (1 / 2 : ℝ) ≤ (p⁻¹).toReal := le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
    have := h (n + 1) (Function.const _ y)
    rw [PiLp.norm_toLp_const', ← Function.const_def, rademacherSecondMoment_const,
      ← mul_assoc] at this
    simpa [Real.sqrt_eq_rpow] using le_of_mul_le_mul_right this hy'
  have hp : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hp]
  calc (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (p⁻¹).toReal := ENNReal.ofReal_le_ofReal key

/-- A nonzero real normed space has no Rademacher cotype $`q < 2`: the family of $`n` copies of a
nonzero vector has $`\mathcal{l}^q` norm $`n^{1 / q} \|y\|` but $`R_2 = \sqrt{n} \|y\|`. -/
theorem HasCotype.two_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Nontrivial G]
    (h : HasCotype G q C) : 2 ≤ q := by
  obtain ⟨y, hy⟩ := exists_ne (0 : G)
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have key : (q⁻¹).toReal ≤ 1 / 2 := le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
    have := h (n + 1) (Function.const _ y)
    rw [PiLp.norm_toLp_const', ← Function.const_def, rademacherSecondMoment_const,
      ← mul_assoc] at this
    simpa [Real.sqrt_eq_rpow] using le_of_mul_le_mul_right this hy'
  have hq : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hq]
  calc ENNReal.ofReal (q⁻¹).toReal ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal key
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end TauCeti
