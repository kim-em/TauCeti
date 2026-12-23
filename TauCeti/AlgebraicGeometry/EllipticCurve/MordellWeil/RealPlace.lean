/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.LocalCondition
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.RingTheory.AdjoinRoot.Factors
import TauCeti.RingTheory.Polynomial.RealEtale
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# The local condition of explicit $`2`-descent at a real place

Let $`W : y^2 = f(x) = x^3 + a_2x^2 + a_4x + a_6` be an elliptic curve in characteristic $`\ne 2`
normal form, with étale algebra $`A = K[X]/(f)`, square classes
{name (full := WeierstrassCurve.Affine.M)}`M` and descent map $`\mu : W(K) \to M`, as in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT`.

At a root $`e \in K` of $`f`, evaluation $`T \mapsto e` induces a homomorphism
{forward (full := WeierstrassCurve.Affine.evalM)}`evalM` $`: M \to K^\times/(K^\times)^2`.
On the image of $`\mu` it is computed by
{forward (full := WeierstrassCurve.Affine.evalM_μX_of_ne)}`evalM_μX_of_ne`,
{name (full := WeierstrassCurve.Affine.μX)}`μX` $`(x) \mapsto x - e` for $`x \ne e`, and
{forward (full := WeierstrassCurve.Affine.evalM_μX_self)}`evalM_μX_self`,
{name (full := WeierstrassCurve.Affine.μX)}`μX` $`(e) \mapsto f'(e)`.

Over $`\mathbb{R}` these values determine everything. A square class is trivial exactly when its
value at every real root of $`f` is
({forward (full := WeierstrassCurve.Affine.eq_one_iff_forall_evalM_eq_one_real)}`eq_one_iff_forall_evalM_eq_one_real`):
by the Chinese remainder theorem ({name}`AdjoinRoot.modPow_mk_eq_one_iff_forall_factors`)
$`\mathbb{R}[X]/(f)` is $`\mathbb{R}^3` when $`f` has three real roots, and
$`\mathbb{R} \times \mathbb{C}` when it has one, and every complex number is a square. The image of
$`\mu` is then cut out by the norm condition and the sign at the *smallest* real root $`e` of $`f`
({forward (full := WeierstrassCurve.Affine.mem_range_μ_iff_real)}`mem_range_μ_iff_real`). Indeed
$`f < 0` to the left of $`e`, so every real point has $`x \ge e`, and $`\mu` takes the value
$`x - e > 0` there, or $`f'(e) > 0` at $`x = e`. Conversely, if $`f` has three real roots
$`e < e_2 < e_3`, a class with square norm and positive at $`e` has the same sign at $`e_2` and
$`e_3`. If both signs are positive the class is trivial. If both are negative it is $`\mu(e, 0)`,
the class of the point on the bounded component of $`W(\mathbb{R})`.

This is the archimedean local condition of explicit $`2`-descent
({forward (full := WeierstrassCurve.Affine.mem_localCondition_real_iff)}`mem_localCondition_real_iff`):
a global class satisfies it at a real embedding exactly when its image there has square norm and is
positive at the smallest real root of the cubic.

## Main definitions

* {forward}`WeierstrassCurve.Affine.evalA`: evaluation $`A \to R` at a root of $`f`, over any
  commutative ring $`R`.
* {forward}`WeierstrassCurve.Affine.evalM`: the value of a square class of
  {name (full := WeierstrassCurve.Affine.A)}`A` at a root of $`f`.

## Main results

* {forward}`WeierstrassCurve.Affine.evalM_μX_of_ne`,
  {forward}`WeierstrassCurve.Affine.evalM_μX_self`: the values of the descent map at a root of $`f`,
  over any field.
* {forward}`WeierstrassCurve.Affine.eq_one_iff_forall_evalM_eq_one_real`: over $`\mathbb{R}`, a
  square class is trivial exactly when it is trivial at every real root of $`f`.
* {forward}`WeierstrassCurve.Affine.evalM_μ₀_eq_one_real`: over $`\mathbb{R}`, every value of $`\mu`
  is positive at the smallest real root of $`f`.
* {forward}`WeierstrassCurve.Affine.mem_range_μ_iff_real`: over $`\mathbb{R}`, the image of $`\mu`
  is the set of classes with square norm that are positive at the smallest real root of $`f`.
* {forward}`WeierstrassCurve.Affine.mem_localCondition_real_iff`: the local condition of
  $`2`-descent at a real embedding.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.1.
-/

public section

open Polynomial

namespace WeierstrassCurve

namespace Affine

section CommRing

variable {R : Type*} [CommRing R] (W : Affine R)

/-- *Evaluation at a root of {name}`f`*: the ring homomorphism {lean}`W.A → R` sending $`T` to a
root {lean}`e` of {name}`f`. It is {name}`AdjoinRoot.lift` at {lean}`e`, with the root hypothesis in
the {name}`Polynomial.eval` spelling that the descent constructions use. -/
noncomputable def evalA {e : R} (he : W.f.eval e = 0) : W.A →+* R :=
  AdjoinRoot.lift (RingHom.id R) e he

/-- The value at {lean}`e` of the class of {lean}`p` is {lean}`p.eval e`. This is the characteristic
lemma for {name}`evalA`, and the {tactic}`simp` normal form. -/
@[simp]
lemma evalA_mk {e : R} (he : W.f.eval e = 0) (p : R[X]) :
    W.evalA he (AdjoinRoot.mk W.f p) = p.eval e :=
  AdjoinRoot.lift_mk he p

/-- Evaluation at a root of {name}`f` fixes the constants. -/
@[simp]
lemma evalA_of {e : R} (he : W.f.eval e = 0) (x : R) : W.evalA he (AdjoinRoot.of W.f x) = x :=
  AdjoinRoot.lift_of he

/-- Evaluation at a root {lean}`e` of {name}`f` sends the generator $`T` to {lean}`e`. -/
@[simp]
lemma evalA_root {e : R} (he : W.f.eval e = 0) : W.evalA he (AdjoinRoot.root W.f) = e :=
  AdjoinRoot.lift_root he

/-- *The value of a square class at a root of {name}`f`.* For a root $`e \in R` of {name}`f`,
evaluation {lean}`W.A → R`, $`T \mapsto e`, carries squares to squares, so it induces a homomorphism
from the square classes of {lean}`W.A` to those of {lean}`R`. -/
noncomputable def evalM {e : R} (he : W.f.eval e = 0) :
    W.M →* Rˣ ⧸ (powMonoidHom 2 : Rˣ →* Rˣ).range :=
  QuotientGroup.map _ _ (Units.map (W.evalA he : W.A →* R)) <| by
    rintro _ ⟨v, rfl⟩
    refine ⟨Units.map (W.evalA he : W.A →* R) v, ?_⟩
    simp only [powMonoidHom_apply]
    exact (map_pow _ _ _).symm

/-- The value at a root {lean}`e` of {name}`f` of the class of a unit {lean}`u` of {lean}`W.A` is
the class of the value of {lean}`u` at {lean}`e`. This is the characteristic lemma for
{name}`evalM`, and the {tactic}`simp` normal form. -/
@[simp]
lemma evalM_mk {e : R} (he : W.f.eval e = 0) (u : W.Aˣ) :
    W.evalM he u = (Units.map (W.evalA he : W.A →* R) u :
      Rˣ ⧸ (powMonoidHom 2 : Rˣ →* Rˣ).range) :=
  (rfl)

end CommRing

section Field

variable {K : Type*} [Field K] (W : Affine K)

variable [W.IsElliptic] [W.IsCharNeTwoNF]

/-- *The descent map at a root {lean}`e` of {name}`f`, away from {lean}`e`*: for $`x \ne e`, the
class {lean}`W.μX x` takes the value $`x - e` at {lean}`e`. When {lean}`x` is itself a root of
{name}`f`, the correction $`\operatorname{fCofactor}(x)` of the representative vanishes at
{lean}`e`, because $`f = \operatorname{fCofactor}(x) \cdot (X - x)` vanishes there. -/
lemma evalM_μX_of_ne {e x : K} (he : W.f.eval e = 0) (hxe : x ≠ e) :
    W.evalM he (W.μX x) =
      (Units.mk0 (x - e) (sub_ne_zero.mpr hxe) : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) := by
  by_cases hx : W.f.eval x = 0
  · rw [μX_of_eval_f_eq_zero hx, evalM_mk]
    congr 2
    ext
    simpa using (W.isRoot_fCofactor_of_ne hx he hxe.symm).eq_zero
  · rw [μX_of_eval_f_ne_zero hx, evalM_mk]
    congr 2
    ext
    simp

/-- *The descent map at a root {lean}`e` of {name}`f`, at {lean}`e` itself*: the class
{lean}`W.μX e` takes the value $`f'(e) = 3e^2 + 2a_2e + a_4` at {lean}`e`, the value there of the
correction $`\operatorname{fCofactor}(e)`. -/
lemma evalM_μX_self {e : K} (he : W.f.eval e = 0) :
    W.evalM he (W.μX e) =
      (Units.mk0 (3 * e ^ 2 + 2 * W.a₂ * e + W.a₄) (W.deriv_f_ne_zero he) :
        Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) := by
  rw [μX_of_eval_f_eq_zero he, evalM_mk]
  congr 2
  ext
  simp
  ring

end Field

section Real

variable (W : Affine ℝ)

/-- Over $`\mathbb{R}`, the value at a root {lean}`e` of {name}`f` of the class of a unit {lean}`u`
of {lean}`W.A` is trivial exactly when {lean}`u` is positive at {lean}`e`. -/
lemma evalM_mk_eq_one_iff_real {e : ℝ} (he : W.f.eval e = 0) (u : W.Aˣ) :
    W.evalM he u = 1 ↔ 0 < W.evalA he (u : W.A) := by
  rw [evalM_mk, TauCeti.powMonoidHom_two_range_mk_eq_one_iff_pos_real]
  simp only [Units.coe_map, MonoidHom.coe_ofClass]

/-- An element of positive norm that is positive at a root {lean}`e` of {name}`f` and negative at
another root is negative at every root other than {lean}`e`: the norm is the product of the values
at the three roots. -/
private lemma eval_neg_of_ne {e t₀ : ℝ} (he : W.f.eval e = 0) {p : ℝ[X]}
    (hp : 0 < Algebra.norm ℝ (AdjoinRoot.mk W.f p)) (hpe : 0 < p.eval e)
    (ht₀ : W.f.eval t₀ = 0) (hpt₀ : p.eval t₀ < 0) {t : ℝ} (ht : W.f.eval t = 0) (hte : t ≠ e) :
    p.eval t < 0 := by
  have ht₀e : t₀ ≠ e := by rintro rfl; exact hpt₀.not_gt hpe
  have hfac := W.fCofactor_eq_mul_of_isRoot (W.isRoot_fCofactor_of_ne he ht₀ ht₀e)
  set t₁ := -(e + W.a₂) - t₀
  have hnorm : Algebra.norm ℝ (AdjoinRoot.mk W.f p) = p.eval e * (p.eval t₀ * p.eval t₁) := by
    rw [AdjoinRoot.norm_mk_eq_prod_eval (r := ![e, t₀, t₁]), Fin.prod_univ_three]
    · simp [mul_assoc]
    · rw [W.f_eq_mul_of_eval_eq_zero he, hfac, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
  have hpt₁ : p.eval t₁ < 0 := by
    rw [hnorm] at hp
    nlinarith [mul_pos_iff.mp hp, pos_of_mul_pos_right hp hpe.le]
  have := W.isRoot_fCofactor_of_ne he ht hte
  rw [hfac, IsRoot, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero,
    sub_eq_zero, sub_eq_zero] at this
  rcases this with rfl | rfl
  exacts [hpt₀, hpt₁]

variable [W.IsElliptic] [W.IsCharNeTwoNF]

/-- If {lean}`e` is the smallest real root of {name}`f`, the cofactor
$`\operatorname{fCofactor}(e) = f / (X - e)` is positive on $`(-\infty, e]`. Either it has no real
root, or both of its roots are roots of {name}`f` larger than {lean}`e`. -/
private lemma eval_fCofactor_pos {e : ℝ} (he : W.f.eval e = 0)
    (hmin : ∀ x, W.f.eval x = 0 → e ≤ x) {t : ℝ} (ht : t ≤ e) : 0 < (W.fCofactor e).eval t := by
  have hge : (W.fCofactor e).eval e ≠ 0 := by
    rw [eval_fCofactor_self]
    exact W.deriv_f_ne_zero he
  by_contra hle
  push Not at hle
  -- a monic quadratic that is not positive at `t` has a root `r ≥ t`
  obtain ⟨r, hr, htr⟩ : ∃ r, (W.fCofactor e).IsRoot r ∧ t ≤ r := by
    set B := e + W.a₂
    set c := e ^ 2 + W.a₂ * e + W.a₄
    have hg : (W.fCofactor e).eval t = t ^ 2 + B * t + c := by simp [fCofactor, B, c]
    have hD : 0 ≤ B ^ 2 - 4 * c := by nlinarith [sq_nonneg (2 * t + B)]
    refine ⟨(-B + √(B ^ 2 - 4 * c)) / 2, ?_, ?_⟩
    · simp only [IsRoot, fCofactor, eval_add, eval_pow, eval_X, eval_mul, eval_C]
      linear_combination (Real.sq_sqrt hD) / 4
    · nlinarith [Real.sq_sqrt hD, Real.sqrt_nonneg (B ^ 2 - 4 * c)]
  have hfac := W.fCofactor_eq_mul_of_isRoot hr
  have hroot (s : ℝ) (hs : (W.fCofactor e).IsRoot s) : e < s := by
    refine lt_of_le_of_ne (hmin s ?_) fun hes ↦ hge (hes ▸ hs)
    rw [W.f_eq_mul_of_eval_eq_zero he, eval_mul, hs.eq_zero, zero_mul]
  have h₁ := hroot r hr
  have h₂ := hroot (-(e + W.a₂) - r) (by rw [hfac]; simp)
  rw [hfac, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C] at hle
  nlinarith

/-- *Every value of the descent map is positive at the smallest real root of {name}`f`.* Every real
point has $`x \ge e`, since $`f < 0` on $`(-\infty, e)`; the value is $`x - e > 0` for $`x \ne e`,
and $`f'(e) > 0` at $`x = e`. -/
theorem evalM_μ₀_eq_one_real {e : ℝ} (he : W.f.eval e = 0) (hmin : ∀ x, W.f.eval x = 0 → e ≤ x)
    (P : W.Point) : W.evalM he (W.μ₀ P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h =>
    rw [μ₀_some]
    rcases eq_or_ne x e with rfl | hxe
    · rw [evalM_μX_self, TauCeti.powMonoidHom_two_range_mk_eq_one_iff_pos_real, Units.val_mk0,
        ← eval_fCofactor_self]
      exact W.eval_fCofactor_pos he hmin le_rfl
    · rw [evalM_μX_of_ne W he hxe, TauCeti.powMonoidHom_two_range_mk_eq_one_iff_pos_real,
        Units.val_mk0]
      refine sub_pos.mpr (lt_of_not_ge fun hxe' ↦ ?_)
      have hf := (W.equation_iff_eval_f_eq_sq x y).mp h.1
      rw [W.f_eq_mul_of_eval_eq_zero he, eval_mul, eval_sub, eval_X, eval_C] at hf
      nlinarith [W.eval_fCofactor_pos he hmin hxe', sq_nonneg y,
        sub_neg.mpr (lt_of_le_of_ne hxe' hxe)]

/-- *Square classes over $`\mathbb{R}` are detected at the real roots of {name}`f`.* A class in
{lean}`W.M` is trivial exactly when its value at every real root of {name}`f` is trivial. By the
Chinese remainder theorem {lean}`W.A` is $`\mathbb{R}^3` when {name}`f` has three real roots and
$`\mathbb{R} \times \mathbb{C}` when it has one, and every complex number is a square. -/
theorem eq_one_iff_forall_evalM_eq_one_real (m : W.M) :
    m = 1 ↔ ∀ (t : ℝ) (ht : W.f.eval t = 0), W.evalM ht m = 1 := by
  refine ⟨fun hm _ _ ↦ hm ▸ map_one _, fun h ↦ ?_⟩
  induction m using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (u : W.A)
  rw [AdjoinRoot.modPow_mk_eq_one_iff_forall_factors W.f_ne_zero W.squarefree_f]
  intro p
  rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  have hproj : ((Units.map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p).toRingHom.toMonoidHom u :
      (AdjoinRoot (p : ℝ[X]))ˣ) : AdjoinRoot (p : ℝ[X])) = AdjoinRoot.mk _ q := by
    rw [Units.coe_map, ← hq]
    exact AdjoinRoot.projFactor_mk _ _ _ _
  rw [hproj]
  by_cases hp1 : (p : ℝ[X]).natDegree = 1
  · -- a linear factor `X - t`: the component is the value at the root `t`, which is positive
    set t := Factors.linearEquivRoots ⟨p, hp1⟩
    have hpt : (p : ℝ[X]) = X - C (t : ℝ) := by
      rw [← Factors.linearEquivRoots_symm_apply, Equiv.symm_apply_apply]
    have hqt : 0 < q.eval (t : ℝ) := by
      simpa [← hq] using (W.evalM_mk_eq_one_iff_real t.property u).mp (h t t.property)
    refine ⟨AdjoinRoot.mk _ (C √(q.eval (t : ℝ))), ?_⟩
    rw [← map_pow, AdjoinRoot.mk_eq_mk, ← C_pow, Real.sq_sqrt hqt.le, hpt]
    exact dvd_sub_comm.mp (X_sub_C_dvd_sub_C_eval)
  · -- otherwise the factor is an irreducible quadratic, and its quotient is `ℂ`
    have h2 : (p : ℝ[X]).natDegree = 2 := by
      have := p.irreducible.natDegree_le_two
      have := p.irreducible.natDegree_pos
      omega
    let φ := evalUpperEquiv p.irreducible h2
    obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (φ (AdjoinRoot.mk _ q))
    exact ⟨φ.symm w, by rw [← map_pow, sq, ← hw, AlgEquiv.symm_apply_apply]⟩

variable [DecidableEq ℝ]

/-- *The image of the descent map over $`\mathbb{R}`.* Let {lean}`e` be the smallest real root of
{name}`f`. A square class lies in the image of {lean}`(μ : Multiplicative W.Point →* W.M)`
exactly when it has square norm and its value at {lean}`e` is trivial, that is, positive.

When {name}`f` has a single real root the image is trivial. When {name}`f` has three real roots
$`e < e_2 < e_3` it consists of the classes with signs $`(+, +, +)` and $`(+, -, -)` at
$`(e, e_2, e_3)`; the second is the value of {name}`μ` at $`(e, 0)`, on the bounded component of
$`W(\mathbb{R})`. -/
theorem mem_range_μ_iff_real {e : ℝ} (he : W.f.eval e = 0) (hmin : ∀ x, W.f.eval x = 0 → e ≤ x)
    (m : W.M) : m ∈ (μ (W := W)).range ↔ W.normM m = 1 ∧ W.evalM he m = 1 := by
  refine ⟨?_, fun ⟨hN, hm⟩ ↦ ?_⟩
  · rintro ⟨P, rfl⟩
    rw [← ofAdd_toAdd P, μ_apply]
    exact ⟨normM_μ₀_eq_one _, W.evalM_μ₀_eq_one_real he hmin _⟩
  by_cases hall : ∀ (t : ℝ) (ht : W.f.eval t = 0), W.evalM ht m = 1
  · rw [(W.eq_one_iff_forall_evalM_eq_one_real m).mpr hall]
    exact one_mem _
  -- otherwise `m` is the value of `μ` at the `2`-torsion point `(e, 0)`
  push Not at hall
  obtain ⟨t₀, ht₀, hmt₀⟩ := hall
  induction m using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (u : W.A)
  have hev (t : ℝ) (ht : W.f.eval t = 0) :
      W.evalA ht (u : W.A) = p.eval t := by simp [← hp]
  have hpe : 0 < p.eval e := hev e he ▸ (W.evalM_mk_eq_one_iff_real he u).mp hm
  have hpt₀ : p.eval t₀ < 0 := by
    refine lt_of_le_of_ne (not_lt.mp fun h ↦ hmt₀ ?_) fun h ↦ ?_
    · exact (W.evalM_mk_eq_one_iff_real ht₀ u).mpr (hev t₀ ht₀ ▸ h)
    · exact (u.isUnit.map (W.evalA ht₀)).ne_zero (hev t₀ ht₀ ▸ h)
  have hnorm : 0 < Algebra.norm ℝ (AdjoinRoot.mk W.f p) := by
    rw [normM_mk, TauCeti.powMonoidHom_two_range_mk_eq_one_iff_pos_real] at hN
    simpa [hp] using hN
  set ρ := (W.isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero he).unit
  have key : (u : W.M) * ρ = 1 := by
    rw [← QuotientGroup.mk_mul, W.eq_one_iff_forall_evalM_eq_one_real]
    intro t ht
    rw [evalM_mk_eq_one_iff_real, Units.val_mul, map_mul, hev t ht, IsUnit.unit_spec, evalA_mk]
    rw [eval_add, eval_sub, eval_C, eval_X]
    rcases eq_or_ne t e with rfl | hte
    · rw [sub_self, zero_add]
      exact mul_pos hpe (W.eval_fCofactor_pos he hmin le_rfl)
    · rw [(W.isRoot_fCofactor_of_ne he ht hte).eq_zero, add_zero]
      exact mul_pos_of_neg_of_neg (W.eval_neg_of_ne he hnorm hpe ht₀ hpt₀ ht hte)
        (sub_neg.mpr (lt_of_le_of_ne (hmin t ht) hte.symm))
  refine ⟨.ofAdd (.some e 0 (W.nonsingular_of_eval_f_eq_zero he)), ?_⟩
  rw [μ_apply, μ₀_some, μX_of_eval_f_eq_zero he]
  exact ((mul_eq_one_iff_eq_inv.mp key).trans (M.inv_eq_self _)).symm

end Real

/-- *The local condition of explicit $`2`-descent at a real place.* Let {lean}`W` be a curve over a
field {lean}`K` with an embedding $`K \to \mathbb{R}`, and {lean}`e` the smallest real root of the
cubic of the base change {lean}`W⁄ℝ`. A square class over {lean}`K` satisfies the local condition at
$`\mathbb{R}` exactly when its restriction has square norm and is positive at {lean}`e`. -/
theorem mem_localCondition_real_iff {K : Type*} [Field K] [Algebra K ℝ] (W : Affine K)
    [W.IsElliptic] [W.IsCharNeTwoNF] {e : ℝ} (he : (W⁄ℝ).toAffine.f.eval e = 0)
    (hmin : ∀ x, (W⁄ℝ).toAffine.f.eval x = 0 → e ≤ x) (m : W.M) :
    m ∈ W.localCondition ℝ ↔
      (W⁄ℝ).toAffine.normM (W.localRes ℝ m) = 1 ∧
        (W⁄ℝ).toAffine.evalM he (W.localRes ℝ m) = 1 := by
  classical
  rw [mem_localCondition_iff, mem_range_μ_iff_real _ he hmin]

end Affine

end WeierstrassCurve
