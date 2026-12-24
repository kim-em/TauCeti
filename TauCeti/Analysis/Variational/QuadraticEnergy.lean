/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
public import TauCeti.Analysis.RCLike.SesquilinearForm
public import TauCeti.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.Group.Subsemigroup.Pointwise
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic energies, weak Euler--Lagrange equations, and coercive minimization

Let $`a`, a continuous conjugate-linear map from $`V` to the continuous $`\mathbb{k}`-linear maps
from $`V` to $`\mathbb{k}`, be a bounded sesquilinear form on a seminormed space $`V` over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` ({forward_lean}`[RCLike 𝕜]`), conjugate linear in its
first argument, and let $`\ell`, an element of {name}`StrongDual` of $`V` over $`\mathbb{k}`, be a
forcing functional. The *quadratic energy*

$`E(u) = \operatorname{re}(a(u, u)) - 2 \operatorname{re}(\ell(u))`

({forward}`ContinuousLinearMap.quadraticEnergy`) is a real-valued functional whose minimizers solve
the weak equation $`a u v = \mathcal{l} v` when $`a` is Hermitian (and conversely when
$`\operatorname{re}(a(w, w)) \ge 0`). This file develops the algebraic, differential, variational,
and direct-method properties of $`E = \operatorname{quadraticEnergy}(a, \ell)`:

* *Expansions, affine datum shift, and smoothness.* For a Hermitian form, expanding $`E(u + h)`
  separates the linear variation $`2 \operatorname{re}(a(u, h) - \ell(h))` from the quadratic
  remainder $`\operatorname{re}(a(h, h))` ({forward}`ContinuousLinearMap.quadraticEnergy_add`),
  along scalar and real lines ({forward}`ContinuousLinearMap.quadraticEnergy_add_smul_norm_sq`,
  {forward}`ContinuousLinearMap.quadraticEnergy_add_smul`,
  {forward}`ContinuousLinearMap.quadraticEnergy_add_real_smul`), and under translation by a datum
  $`g`, which shifts the forcing from $`\mathcal{l}` to $`\mathcal{l} - a g`
  ({forward}`ContinuousLinearMap.quadraticEnergy_add_eq_add_quadraticEnergy_sub`). On a normed space
  over $`\mathbb{k}` with its compatible real scalar action,
  $`E = \operatorname{quadraticEnergy}(a, \ell)` is $`C^n` over $`\mathbb{R}` for every $`n`, with
  strict Fréchet derivative $`v \mapsto 2 \operatorname{re}(a(u, v) - \ell(v))` when $`a` is
  Hermitian ({forward}`ContinuousLinearMap.hasStrictFDerivAt_quadraticEnergy`,
  {forward}`ContinuousLinearMap.hasFDerivAt_quadraticEnergy`).
* *Convexity and weak lower semicontinuity.* Even without symmetry of $`a`, the Jensen deficit of
  $`E` along $`t_1 \cdot u + t_2 \cdot v` ($`t_1 + t_2 = 1`) is $`t_1 t_2 re (a (u - v) (u - v))`
  ({forward}`ContinuousLinearMap.quadraticEnergy_combo_add_mul_sub`), so $`E` is convex and
  relatively weakly lower semicontinuous on any convex set $`C` on whose differences
  $`\operatorname{re}(a(w, w)) \ge 0`
  ({forward}`ContinuousLinearMap.lowerSemicontinuousOn_quadraticEnergy_comp_toWeakSpace_symm`).
* *Variational inequalities, weak Euler--Lagrange equations, and exact energy gap.* For Hermitian
  $`a`, local minimizers on convex sets satisfy the variational inequality
  $`re (\mathcal{l} (v - u)) \le re (a u (v - u))`
  ({forward}`ContinuousLinearMap.le_re_apply_sub_of_isLocalMinOn_quadraticEnergy_convex`), and local
  or global minimizers on affine cosets $`g +_{v} W` or $`u + W` solve the full $`\mathbb{k}`-valued
  weak equation $`a u v = \mathcal{l} v` on $`W`
  ({forward}`ContinuousLinearMap.apply_eq_of_forall_le_quadraticEnergy_add`,
  {forward}`ContinuousLinearMap.apply_eq_of_isLocalMinOn_quadraticEnergy_vadd`) via the $`I`-test.
  Conversely, at a weak solution $`E(u + h) = E(u) + \operatorname{re}(a(h, h))`
  ({forward}`ContinuousLinearMap.quadraticEnergy_add_of_forall_apply_eq`), making minimality and the
  weak equation equivalent when $`\operatorname{re}(a(w, w)) \ge 0` on $`W`
  ({forward}`ContinuousLinearMap.forall_le_quadraticEnergy_add_iff`,
  {forward}`ContinuousLinearMap.isMinOn_quadraticEnergy_vadd_iff`,
  {forward}`ContinuousLinearMap.isMinOn_quadraticEnergy_iff`).
* *Coercive stability and direct-method existence.* Coercive forms yield quadratic energy-gap
  bounds, norm convergence of near-minimizers, bounded sublevels
  ({forward}`ContinuousLinearMap.hasBoundedSublevelsOn_quadraticEnergy_of_sub_coercive`), forcing
  stability ({forward}`ContinuousLinearMap.mul_norm_sub_le_norm_comp_subtypeL_of_coercive`,
  {forward}`ContinuousLinearMap.mul_norm_sub_le_norm_sub_of_coercive`), uniqueness, and—on reflexive
  normed spaces—direct-method existence and uniqueness of constrained minimizers and weak solutions
  ({forward}`ContinuousLinearMap.existsUnique_isMinOn_quadraticEnergy_of_isClosed_convex`,
  {forward}`ContinuousLinearMap.existsUnique_vadd_forall_apply_eq_of_isClosed_of_coercive`). On a
  complete space, a bounded coercive (not necessarily symmetric) form makes the quadratic energy
  attain its global minimum without reflexivity
  ({forward}`ContinuousLinearMap.exists_isMinOn_quadraticEnergy_univ_of_coercive`), uniquely when
  the space is normed
  ({forward}`ContinuousLinearMap.existsUnique_isMinOn_quadraticEnergy_univ_of_coercive`).
* *Dirichlet's principle with a lifting.* For a symmetric real form $`B` on $`H`, nonnegative on the
  image of $`S`, a continuous $`\mathbb{R}`-linear map from $`V` to $`H`, $`w_0` minimizes
  $`B(g + S w, g + S w) / 2 - \mathcal{l} w` exactly when $`B(g + S w_0, S v) = \mathcal{l} v` for
  every $`v` ({forward}`ContinuousLinearMap.isMinOn_iff_forall_apply_eq`).
* *Hilbert-space Lax--Milgram identifications.* On a Hilbert space, global minimizers coincide with
  {name}`InnerProductSpace.solutionOfFunctional`, {name}`InnerProductSpace.formSolutionMap`, and
  over $`\mathbb{R}` with {name}`IsCoercive.solutionOfFunctional`, the
  {name}`ContinuousLinearEquiv.symm` of {name}`IsCoercive.continuousLinearEquivOfBilin`, and
  {name}`IsCoercive.solutionOfInner` (and with
  {name (scope := "TauCeti.Analysis.InnerProductSpace.Variational.Spectrum")}`IsCoercive.formSolutionMap`
  in {module -checked}`TauCeti.Analysis.InnerProductSpace.Variational.Spectrum`).

The Dirichlet principle on a complete space
({forward}`ContinuousLinearMap.exists_isMinOn_quadraticEnergy_univ_of_coercive`) is adapted from
[NASC/Galerkin/VariationalAndMixed.lean](https://github.com/bjbraams/lean-NASC/blob/main/NASC/Galerkin/VariationalAndMixed.lean)
of https://github.com/bjbraams/lean-NASC.

## References

* J. K. Hunter, _Notes on Partial Differential Equations_, Chapter 4: Definition 4.3,
  Proposition 4.5, Corollary 4.6, and Theorem 4.20.
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §2.2.5, Theorem 17 (Dirichlet's
  principle).
-/

public section

noncomputable section

open RCLike Filter Topology Set Bornology NormedSpace
open scoped Pointwise InnerProductSpace

namespace ContinuousLinearMap

section Seminormed

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The *quadratic energy* $`E(u) = \operatorname{re}(a(u, u)) - 2 \operatorname{re}(\ell(u))` of a
bounded sesquilinear form {lean}`a` with forcing functional {lean}`ℓ`. When {lean}`a` is Hermitian,
its minimizers on $`u + W` solve the weak equation $`a u v = \mathcal{l} v` on $`W`; the converse
holds when $`\operatorname{re}(a(w, w)) \ge 0` on $`W`. -/
def quadraticEnergy (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) (ℓ : StrongDual 𝕜 V) (u : V) : ℝ :=
  re (a u u) - 2 * re (ℓ u)

variable (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) (ℓ : StrongDual 𝕜 V)

theorem quadraticEnergy_apply (u : V) :
    a.quadraticEnergy ℓ u = re (a u u) - 2 * re (ℓ u) :=
  (rfl)

@[simp]
theorem quadraticEnergy_apply_zero : a.quadraticEnergy ℓ 0 = 0 := by
  simp [quadraticEnergy_apply]

/-- With zero forcing, {lean}`a.quadraticEnergy 0` is the pure quadratic form
{lean}`fun u => re (a u u)`. -/
@[simp]
theorem quadraticEnergy_zero (u : V) : a.quadraticEnergy 0 u = re (a u u) := by
  simp [quadraticEnergy_apply]

/-- With zero form, {lean}`(0 : V →L⋆[𝕜] V →L[𝕜] 𝕜).quadraticEnergy ℓ u` is {lean}`-2 * re (ℓ u)`.
-/
@[simp]
theorem zero_quadraticEnergy (u : V) :
    (0 : V →L⋆[𝕜] V →L[𝕜] 𝕜).quadraticEnergy ℓ u = -2 * re (ℓ u) := by
  simp [quadraticEnergy_apply]

/-- Negating both the forcing and the vector leaves {lean}`a.quadraticEnergy` unchanged. -/
@[simp]
theorem quadraticEnergy_neg_apply_neg (u : V) :
    a.quadraticEnergy (-ℓ) (-u) = a.quadraticEnergy ℓ u := by
  simp [quadraticEnergy_apply]

/-- Evaluating {lean}`a.quadraticEnergy ℓ` at $`-u` flips the sign of the forcing. -/
theorem quadraticEnergy_neg_apply (u : V) :
    a.quadraticEnergy ℓ (-u) = a.quadraticEnergy (-ℓ) u := by
  simp [quadraticEnergy_apply]

/-- Negating both the form {lean}`a` and the forcing {lean}`ℓ` negates {name}`quadraticEnergy`. -/
@[simp]
theorem neg_quadraticEnergy_neg (u : V) :
    (-a).quadraticEnergy (-ℓ) u = -a.quadraticEnergy ℓ u := by
  simp only [quadraticEnergy_apply, neg_apply, map_neg]
  ring

/-- Scaling both the form {lean}`a` and the forcing {lean}`ℓ` by $`r : \mathbb{R}` scales
{name}`quadraticEnergy` by {lean}`r`. -/
@[simp]
theorem smul_quadraticEnergy_smul (r : ℝ) (u : V) :
    (r • a).quadraticEnergy (r • ℓ) u = r * a.quadraticEnergy ℓ u := by
  simp only [quadraticEnergy_apply, smul_apply, Algebra.smul_def,
    algebraMap_eq_ofReal, re_ofReal_mul]
  ring

/-- Pullback of {name}`quadraticEnergy` along a continuous {lean}`𝕜`-linear map
{lean}`L : W →L[𝕜] V`. -/
@[simp]
theorem bilinearComp_quadraticEnergy_comp {W : Type*} [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
    (L : W →L[𝕜] V) (w : W) :
    (a.bilinearComp L L).quadraticEnergy (ℓ.comp L) w = a.quadraticEnergy ℓ (L w) := by
  simp [quadraticEnergy_apply]

/-- Viewing {lean}`V` over $`\mathbb{R}`, the real quadratic energy of {lean}`a.reBilin` and
$`re \circ \mathcal{l}` coincides with {lean}`a.quadraticEnergy ℓ`. -/
@[simp]
theorem reBilin_quadraticEnergy [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] (u : V) :
    a.reBilin.quadraticEnergy (reCLM.comp (ℓ.restrictScalars ℝ)) u = a.quadraticEnergy ℓ u := by
  rw [quadraticEnergy_apply, ContinuousLinearMap.quadraticEnergy_apply, reBilin_apply_apply]
  simp

/-- Increment of {lean}`a.quadraticEnergy ℓ` from {lean}`u` to $`u + v` without assuming symmetry of
{lean}`a`. -/
theorem quadraticEnergy_add_sub (u v : V) :
    a.quadraticEnergy ℓ (u + v) - a.quadraticEnergy ℓ u =
      re (a u v) + re (a v u) - 2 * re (ℓ v) + re (a v v) := by
  simp only [quadraticEnergy_apply, map_add, add_apply]
  ring

/-- {lean}`a.quadraticEnergy ℓ` is norm-continuous for every continuous sesquilinear form {lean}`a`
and continuous linear functional {lean}`ℓ`. -/
@[fun_prop]
theorem continuous_quadraticEnergy : Continuous (a.quadraticEnergy ℓ) :=
  a.continuous_re_apply_self.sub (continuous_const.mul (reCLM.continuous.comp ℓ.continuous))

variable {a ℓ} in
/-- {name}`quadraticEnergy` is additive jointly in the form $`a` and the forcing $`\mathcal{l}`. -/
theorem add_quadraticEnergy_add (a₁ a₂ : V →L⋆[𝕜] V →L[𝕜] 𝕜) (ℓ₁ ℓ₂ : StrongDual 𝕜 V) (u : V) :
    (a₁ + a₂).quadraticEnergy (ℓ₁ + ℓ₂) u =
      a₁.quadraticEnergy ℓ₁ u + a₂.quadraticEnergy ℓ₂ u := by
  simp only [quadraticEnergy_apply, add_apply, map_add]
  ring

variable {a ℓ} in
/-- {name}`quadraticEnergy` preserves subtraction jointly in the form $`a` and the forcing
$`\mathcal{l}`. -/
theorem sub_quadraticEnergy_sub (a₁ a₂ : V →L⋆[𝕜] V →L[𝕜] 𝕜) (ℓ₁ ℓ₂ : StrongDual 𝕜 V) (u : V) :
    (a₁ - a₂).quadraticEnergy (ℓ₁ - ℓ₂) u =
      a₁.quadraticEnergy ℓ₁ u - a₂.quadraticEnergy ℓ₂ u := by
  simp only [quadraticEnergy_apply, sub_apply, map_sub]
  ring

/-- Over $`\mathbb{R}`, {lean}`B.quadraticEnergy ℓ u` is {lean}`B u u - 2 * ℓ u`. -/
theorem quadraticEnergy_real_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : StrongDual ℝ E) (u : E) :
    B.quadraticEnergy ℓ u = B u u - 2 * ℓ u := by
  simp [quadraticEnergy_apply]

variable {a}

/-- *The exact expansion of a quadratic energy.* -/
theorem quadraticEnergy_add (ha : ∀ u v, a u v = star (a v u)) (u h : V) :
    a.quadraticEnergy ℓ (u + h) =
      a.quadraticEnergy ℓ u + 2 * re (a u h - ℓ h) + re (a h h) := by
  have hre : re (a h u) = re (a u h) := by rw [ha h u, star_def, conj_re]
  simp only [quadraticEnergy_apply, map_add, add_apply, map_sub]
  linarith

/-- *Affine datum shift* for a Hermitian quadratic energy: translating the argument by {lean}`g`
shifts the forcing functional from {lean}`ℓ` to {lean}`ℓ - a g` up to the additive constant $`E(g)`.
This reduces minimization on an inhomogeneous coset $`g +_{v} W` to minimization on the subspace
$`W`.
-/
theorem quadraticEnergy_add_eq_add_quadraticEnergy_sub (ha : ∀ u v, a u v = star (a v u))
    (g w : V) :
    a.quadraticEnergy ℓ (g + w) = a.quadraticEnergy ℓ g + a.quadraticEnergy (ℓ - a g) w := by
  rw [quadraticEnergy_add ℓ ha g w]
  simp only [quadraticEnergy_apply, sub_apply, map_sub]
  ring

/-- *Scalar-line expansion* of a quadratic energy for a Hermitian form {lean}`a` and
$`c : \mathbb{k}`. -/
theorem quadraticEnergy_add_smul_norm_sq (ha : ∀ u v, a u v = star (a v u)) (u v : V) (c : 𝕜) :
    a.quadraticEnergy ℓ (u + c • v) =
      a.quadraticEnergy ℓ u + 2 * re (c * (a u v - ℓ v)) + ‖c‖ ^ 2 * re (a v v) := by
  rw [quadraticEnergy_add ℓ ha u (c • v), map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub]
  congr 1
  exact a.toLinearMap₁₂.re_apply_smul_self c v

/-- *The expansion of a quadratic energy along a real line.* -/
theorem quadraticEnergy_add_smul (ha : ∀ u v, a u v = star (a v u)) (u v : V) (t : ℝ) :
    a.quadraticEnergy ℓ (u + (t : 𝕜) • v) =
      a.quadraticEnergy ℓ u + 2 * t * re (a u v - ℓ v) + t ^ 2 * re (a v v) := by
  rw [quadraticEnergy_add_smul_norm_sq ℓ ha u v (t : 𝕜), re_ofReal_mul, norm_ofReal, sq_abs]
  ring

/-- *The weak equation at a minimizer on an affine subspace.* If {lean}`u` minimizes the quadratic
energy of a Hermitian form on $`u + W`, then {lean}`a u v = ℓ v` for every $`v \in W`. -/
theorem apply_eq_of_forall_le_quadraticEnergy_add (ha : ∀ u v, a u v = star (a v u))
    {W : Submodule 𝕜 V} {u : V}
    (hmin : ∀ w ∈ W, a.quadraticEnergy ℓ u ≤ a.quadraticEnergy ℓ (u + w)) {v : V} (hv : v ∈ W) :
    a u v = ℓ v := by
  -- The real part of `a u v - ℓ v` vanishes in every direction of `W`, by the expansion.
  have hre : ∀ v ∈ W, re (a u v - ℓ v) = 0 := fun v hv => by
    have hd := discrim_le_zero (K := ℝ) (a := re (a v v)) (b := 2 * re (a u v - ℓ v)) (c := 0)
      fun t => by
        have := hmin _ (W.smul_mem (t : 𝕜) hv)
        rw [quadraticEnergy_add_smul ℓ ha] at this
        nlinarith
    rw [discrim] at hd
    nlinarith [sq_nonneg (re (a u v - ℓ v))]
  -- Its imaginary part is minus the real part in the direction `I • v`.
  have him := hre _ (W.smul_mem I hv)
  simp only [map_smul, smul_eq_mul, ← mul_sub, I_mul_re, neg_eq_zero] at him
  rw [← sub_eq_zero]
  exact RCLike.ext (by simpa using hre v hv) (by simpa using him)

/-- *The energy gap at a weak solution.* If $`a u v = \mathcal{l} v` for every $`v \in W`, then the
energy increases from {lean}`u` to $`u + h` by exactly {lean}`re (a h h)` for every $`h \in W`. -/
theorem quadraticEnergy_add_of_forall_apply_eq (ha : ∀ u v, a u v = star (a v u))
    {W : Submodule 𝕜 V} {u h : V} (hu : ∀ v ∈ W, a u v = ℓ v) (hh : h ∈ W) :
    a.quadraticEnergy ℓ (u + h) = a.quadraticEnergy ℓ u + re (a h h) := by
  rw [quadraticEnergy_add ℓ ha, hu h hh, sub_self, map_zero, mul_zero, add_zero]

/-- For a Hermitian form whose energy is nonnegative on {lean}`W`, {lean}`u` minimizes the quadratic
energy on $`u + W` if and only if it solves the weak equation $`a u v = \mathcal{l} v` for every
$`v \in W`. -/
theorem forall_le_quadraticEnergy_add_iff (ha : ∀ u v, a u v = star (a v u))
    {W : Submodule 𝕜 V} (hq : ∀ w ∈ W, 0 ≤ re (a w w)) {u : V} :
    (∀ w ∈ W, a.quadraticEnergy ℓ u ≤ a.quadraticEnergy ℓ (u + w)) ↔ ∀ v ∈ W, a u v = ℓ v :=
  ⟨fun hmin _ hv => apply_eq_of_forall_le_quadraticEnergy_add ℓ ha hmin hv, fun hu w hw => by
    rw [quadraticEnergy_add_of_forall_apply_eq ℓ ha hu hw]
    linarith [hq w hw]⟩

/-- For a Hermitian form with nonnegative energy, {lean}`u` is a global minimizer of the quadratic
energy if and only if it solves the weak equation {lean}`a u = ℓ`. -/
theorem isMinOn_quadraticEnergy_iff (ha : ∀ u v, a u v = star (a v u))
    (hq : ∀ w, 0 ≤ re (a w w)) {u : V} :
    IsMinOn (a.quadraticEnergy ℓ) univ u ↔ a u = ℓ := by
  have h := forall_le_quadraticEnergy_add_iff ℓ ha (W := ⊤) (fun w _ => hq w) (u := u)
  simp only [Submodule.mem_top, forall_const] at h
  rw [ContinuousLinearMap.ext_iff, ← h, isMinOn_univ_iff]
  exact ⟨fun hmin w => hmin (u + w), fun hmin w => by simpa using hmin (w - u)⟩

/-- *Coercive energy gap.* If the energy of a Hermitian form dominates $`c \|w\|^2` on {lean}`W` and
{lean}`u` solves the weak equation on {lean}`W`, then $`c \|w - u\|^2 \le E(w) - E(u)` for every
$`w \in u + W`. -/
theorem mul_norm_sub_sq_le_quadraticEnergy_sub (ha : ∀ u v, a u v = star (a v u))
    {W : Submodule 𝕜 V} {c : ℝ} (hc : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w)) {u w : V}
    (hu : ∀ v ∈ W, a u v = ℓ v) (hw : w - u ∈ W) :
    c * ‖w - u‖ ^ 2 ≤ a.quadraticEnergy ℓ w - a.quadraticEnergy ℓ u := by
  have h := quadraticEnergy_add_of_forall_apply_eq ℓ ha hu hw
  rw [add_sub_cancel] at h
  linarith [hc _ hw]

/-- *Near-minimizers converge in norm.* For a Hermitian form whose energy dominates $`c \|w\|^2` on
{lean}`W` with $`0 < c`, points of $`u + W` whose energies tend to the energy of the weak solution
{lean}`u` converge to {lean}`u` in norm. -/
theorem tendsto_of_tendsto_quadraticEnergy (ha : ∀ u v, a u v = star (a v u))
    {W : Submodule 𝕜 V} {c : ℝ} (hc0 : 0 < c) (hc : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w)) {u : V}
    (hu : ∀ v ∈ W, a u v = ℓ v) {ι : Type*} {l : Filter ι} {x : ι → V} (hx : ∀ i, x i - u ∈ W)
    (hE : Tendsto (fun i => a.quadraticEnergy ℓ (x i)) l (𝓝 (a.quadraticEnergy ℓ u))) :
    Tendsto x l (𝓝 u) :=
  TauCeti.tendsto_of_dist_pow_le_of_tendsto_zero (n := 2)
    (g := fun i => (a.quadraticEnergy ℓ (x i) - a.quadraticEnergy ℓ u) / c)
    (Eventually.of_forall fun i => by
      rw [dist_eq_norm, le_div_iff₀ hc0, mul_comm]
      exact mul_norm_sub_sq_le_quadraticEnergy_sub ℓ ha hc hu (hx i))
    (by simpa only [sub_self, zero_div] using (hE.sub_const (a.quadraticEnergy ℓ u)).div_const c)

/-- *Lipschitz dependence of constrained weak solutions on the restricted forcing.* If the real
quadratic part of {lean}`a` dominates $`c \cdot \|w\|^2` on a submodule {lean}`W`, then solutions of
$`a u v = \mathcal{l} v` and $`a u' v = \mathcal{l}' v` on {lean}`W` that differ by an element of
{lean}`W` satisfy {lean}`c * ‖u - u'‖ ≤ ‖(ℓ - ℓ').comp W.subtypeL‖`. No symmetry of {lean}`a` or
positivity of {lean}`c` is required. -/
theorem mul_norm_sub_le_norm_comp_subtypeL_of_coercive {W : Submodule 𝕜 V} {c : ℝ}
    (hc : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w)) {u u' : V} {ℓ' : StrongDual 𝕜 V}
    (hu : ∀ v ∈ W, a u v = ℓ v) (hu' : ∀ v ∈ W, a u' v = ℓ' v) (h : u - u' ∈ W) :
    c * ‖u - u'‖ ≤ ‖(ℓ - ℓ').comp W.subtypeL‖ := by
  rcases (norm_nonneg (u - u')).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · have hpair : a (u - u') (u - u') = ((ℓ - ℓ').comp W.subtypeL) ⟨u - u', h⟩ := by
      rw [a.map_sub, sub_apply, hu (u - u') h, hu' (u - u') h]
      simp
    have hle : c * ‖u - u'‖ ^ 2 ≤ ‖(ℓ - ℓ').comp W.subtypeL‖ * ‖u - u'‖ := by
      calc c * ‖u - u'‖ ^ 2 ≤ re (a (u - u') (u - u')) := hc (u - u') h
        _ ≤ ‖a (u - u') (u - u')‖ := re_le_norm _
        _ = ‖((ℓ - ℓ').comp W.subtypeL) ⟨u - u', h⟩‖ := by rw [hpair]
        _ ≤ ‖(ℓ - ℓ').comp W.subtypeL‖ * ‖(⟨u - u', h⟩ : W)‖ :=
            le_opNorm ((ℓ - ℓ').comp W.subtypeL) ⟨u - u', h⟩
        _ = ‖(ℓ - ℓ').comp W.subtypeL‖ * ‖u - u'‖ := by simp
    rw [sq, ← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle hpos

/-- *Lipschitz dependence on the forcing.* If the energy of {lean}`a` dominates $`c \|w\|^2` on
{lean}`W`, then solutions of the weak equations $`a u v = \mathcal{l} v` and
$`a u' v = \mathcal{l}' v` on {lean}`W` that differ by an element of {lean}`W` satisfy
$`c \|u - u'\| \le \|\mathcal{l} - \mathcal{l}'\|`. -/
theorem mul_norm_sub_le_norm_sub_of_coercive {W : Submodule 𝕜 V} {c : ℝ}
    (hc : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w)) {u u' : V} {ℓ' : StrongDual 𝕜 V}
    (hu : ∀ v ∈ W, a u v = ℓ v) (hu' : ∀ v ∈ W, a u' v = ℓ' v) (h : u - u' ∈ W) :
    c * ‖u - u'‖ ≤ ‖ℓ - ℓ'‖ := by
  refine (a.mul_norm_sub_le_norm_comp_subtypeL_of_coercive ℓ hc hu hu' h).trans ?_
  refine opNorm_le_bound _ (norm_nonneg (ℓ - ℓ')) fun w => ?_
  simpa only [comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
    ← Submodule.norm_coe] using le_opNorm (ℓ - ℓ') (w : V)

section RealScalar

variable [Module ℝ V] [IsScalarTower ℝ 𝕜 V]

/-- *Real-line expansion* of {lean}`a.quadraticEnergy ℓ` under a compatible {lean}`Module ℝ V`
action. -/
theorem quadraticEnergy_add_real_smul (ha : ∀ u v, a u v = star (a v u)) (u v : V) (t : ℝ) :
    a.quadraticEnergy ℓ (u + t • v) =
      a.quadraticEnergy ℓ u + 2 * t * re (a u v - ℓ v) + t ^ 2 * re (a v v) := by
  rw [← algebraMap_smul 𝕜 t v, algebraMap_eq_ofReal]
  exact quadraticEnergy_add_smul ℓ ha u v t

/-- Along a two-point affine combination $`t_1 \cdot u + t_2 \cdot v` with $`t_1 + t_2 = 1`, the
Jensen deficit of {lean}`a.quadraticEnergy ℓ` equals {lean}`t₁ * t₂ * re (a (u - v) (u - v))`,
independent of {lean}`ℓ` and without assuming symmetry of {lean}`a`. -/
theorem quadraticEnergy_combo_add_mul_sub (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) (ℓ : StrongDual 𝕜 V)
    {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) (u v : V) :
    a.quadraticEnergy ℓ (t₁ • u + t₂ • v) +
        t₁ * t₂ * re (a (u - v) (u - v)) =
      t₁ * a.quadraticEnergy ℓ u + t₂ * a.quadraticEnergy ℓ v := by
  have hq := a.toLinearMap₁₂.re_apply_combo_self_add_mul_sub ht u v
  simp only [toLinearMap₁₂_apply_apply_apply] at hq
  have hℓ : re (ℓ (t₁ • u + t₂ • v)) = t₁ * re (ℓ u) + t₂ * re (ℓ v) := by
    rw [map_add, ← algebraMap_smul 𝕜 t₁ u, ← algebraMap_smul 𝕜 t₂ v, map_smul, map_smul,
      algebraMap_eq_ofReal]
    simp
  simp only [quadraticEnergy_apply, hℓ]
  linarith

/-- One-dimensional derivative of {lean}`fun s : ℝ ↦ a.quadraticEnergy ℓ (u + s • v)` at
$`t : \mathbb{R}` for a Hermitian form {lean}`a`. -/
theorem hasDerivAt_quadraticEnergy_add_smul (ha : ∀ u v, a u v = star (a v u)) (u v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a.quadraticEnergy ℓ (u + s • v))
      (2 * re (a u v - ℓ v) + 2 * t * re (a v v)) t := by
  have hpoly : (fun s : ℝ ↦ a.quadraticEnergy ℓ (u + s • v)) =
      fun s : ℝ ↦ a.quadraticEnergy ℓ u +
        2 * re (a u v - ℓ v) * s + re (a v v) * s ^ 2 := by
    ext s
    rw [quadraticEnergy_add_real_smul ℓ ha u v s]
    ring
  rw [hpoly]
  have hd := ((hasDerivAt_const t (a.quadraticEnergy ℓ u)).add
    ((hasDerivAt_id' t).const_mul (2 * re (a u v - ℓ v)))).add
    ((hasDerivAt_pow 2 t).const_mul (re (a v v)))
  exact (by ring : 0 + 2 * re (a u v - ℓ v) * 1 +
    re (a v v) * ((2 : ℕ) * t ^ (2 - 1)) =
    2 * re (a u v - ℓ v) + 2 * t * re (a v v)) ▸ hd

/-- If {lean}`a` is nonnegative on differences of points of a convex set {lean}`C`, then
{lean}`a.quadraticEnergy ℓ` is convex on {lean}`C`. No symmetry of {lean}`a` is required. -/
theorem convexOn_quadraticEnergy_of_sub_nonneg {C : Set V} (hC : Convex ℝ C)
    (hpos : ∀ u ∈ C, ∀ v ∈ C, 0 ≤ re (a (u - v) (u - v))) (ℓ : StrongDual 𝕜 V) :
    ConvexOn ℝ C (a.quadraticEnergy ℓ) := by
  refine ⟨hC, fun u hu v hv t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : 0 ≤ t₁ * t₂ * re (a (u - v) (u - v)) :=
    mul_nonneg (mul_nonneg ht₁ ht₂) (hpos u hu v hv)
  linarith [a.quadraticEnergy_combo_add_mul_sub ℓ ht u v]

/-- If {lean}`∀ u, 0 ≤ re (a u u)`, then {lean}`a.quadraticEnergy ℓ` is convex on {lean}`V`. No
symmetry of {lean}`a` is required. -/
theorem convexOn_quadraticEnergy (hpos : ∀ u, 0 ≤ re (a u u)) (ℓ : StrongDual 𝕜 V) :
    ConvexOn ℝ univ (a.quadraticEnergy ℓ) :=
  a.convexOn_quadraticEnergy_of_sub_nonneg convex_univ (fun u _ v _ ↦ hpos (u - v)) ℓ

/-- If {lean}`a` is nonnegative on differences of points in a convex set {lean}`C`, then
{lean}`a.quadraticEnergy ℓ` is lower semicontinuous on {lean}`toWeakSpace 𝕜 V '' C` in the
{lean}`𝕜`-weak topology; neither symmetry of {lean}`a`, nonnegativity outside {lean}`C`, nor
closedness of {lean}`C` is required. -/
theorem lowerSemicontinuousOn_quadraticEnergy_comp_toWeakSpace_symm {C : Set V} (hC : Convex ℝ C)
    (hpos : ∀ u ∈ C, ∀ v ∈ C, 0 ≤ re (a (u - v) (u - v))) (ℓ : StrongDual 𝕜 V) :
    LowerSemicontinuousOn
      (fun u : WeakSpace 𝕜 V ↦ a.quadraticEnergy ℓ ((toWeakSpace 𝕜 V).symm u))
      (toWeakSpace 𝕜 V '' C) := by
  have : LocallyConvexSpace ℝ V := NormedSpace.toLocallyConvexSpace' 𝕜
  exact (a.convexOn_quadraticEnergy_of_sub_nonneg hC hpos ℓ).quasiconvexOn
    |>.lowerSemicontinuousOn_comp_toWeakSpace_symm
      (a.continuous_quadraticEnergy ℓ).continuousOn.lowerSemicontinuousOn

end RealScalar

/-- For a continuous sesquilinear form {lean}`a` with nonnegative real diagonal,
{lean}`a.quadraticEnergy ℓ` is lower semicontinuous with respect to {lean}`WeakSpace 𝕜 V`. No
symmetry of {lean}`a` is required. -/
theorem lowerSemicontinuous_quadraticEnergy_comp_toWeakSpace_symm
    (hpos : ∀ u, 0 ≤ re (a u u)) (ℓ : StrongDual 𝕜 V) :
    LowerSemicontinuous
      (fun u : WeakSpace 𝕜 V ↦ a.quadraticEnergy ℓ ((toWeakSpace 𝕜 V).symm u)) := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  exact (a.convexOn_quadraticEnergy hpos ℓ).quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
    (a.continuous_quadraticEnergy ℓ).lowerSemicontinuous

end Seminormed

/-! ### First variation on rays, convex sets, and affine cosets $`g +_{v} W` -/

section FirstVariation

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  {a : V →L⋆[𝕜] V →L[𝕜] 𝕜} {ℓ : StrongDual 𝕜 V}

/-- *One-sided ray variation.* For a Hermitian form {lean}`a`, if {lean}`u` is a local minimizer of
{lean}`a.quadraticEnergy ℓ` on {lean}`S` and $`u + (t : \mathbb{k}) \cdot w \in S` for all
sufficiently small $`t > 0`, then {lean}`re (ℓ w) ≤ re (a u w)`. -/
theorem le_re_apply_of_isLocalMinOn_quadraticEnergy_ray
    (ha : ∀ x y, a x y = star (a y x)) {S : Set V} {u w : V}
    (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) S u)
    (hray : ∀ᶠ t : ℝ in 𝓝[>] 0, u + (t : 𝕜) • w ∈ S) :
    re (ℓ w) ≤ re (a u w) := by
  have hcont : Continuous (fun t : ℝ ↦ u + (t : 𝕜) • w) :=
    continuous_const.add ((continuous_ofReal.comp continuous_id).smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ u + (t : 𝕜) • w) (𝓝[>] 0) (𝓝[S] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hray⟩
    simpa only [ofReal_zero, zero_smul, add_zero] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, -(t / 2 * re (a w w)) ≤ re (a u w - ℓ w) := by
    filter_upwards [htend.eventually hmin, self_mem_nhdsWithin] with t ht htpos
    have hexp := a.quadraticEnergy_add_smul ℓ ha u w t
    have hmul : 0 ≤ 2 * t * (re (a u w - ℓ w) + t / 2 * re (a w w)) := by linarith
    have hpos2 : (0 : ℝ) < 2 * t := mul_pos zero_lt_two htpos
    linarith [nonneg_of_mul_nonneg_right hmul hpos2]
  have hlim : Tendsto (fun t : ℝ ↦ -(t / 2 * re (a w w))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ -(t / 2 * re (a w w))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : 0 ≤ re (a u w - ℓ w) := le_of_tendsto hlim hle
  rwa [map_sub, sub_nonneg] at h0

/-- *Two-sided line variation.* For a Hermitian form {lean}`a`, if {lean}`u` is a local minimizer of
{lean}`a.quadraticEnergy ℓ` on {lean}`S` and $`u + (t : \mathbb{k}) \cdot w \in S` for all
$`t : \mathbb{R}` near $`0`, then {lean}`re (a u w) = re (ℓ w)`. -/
theorem re_apply_eq_re_of_isLocalMinOn_quadraticEnergy_line
    (ha : ∀ x y, a x y = star (a y x)) {S : Set V} {u w : V}
    (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) S u)
    (hline : ∀ᶠ t : ℝ in 𝓝 0, u + (t : 𝕜) • w ∈ S) :
    re (a u w) = re (ℓ w) := by
  have h₁ := a.le_re_apply_of_isLocalMinOn_quadraticEnergy_ray ha hmin (nhdsWithin_le_nhds hline)
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, u + (t : 𝕜) • (-w) ∈ S := by
    have hnt : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [hnt.eventually hline] with t ht
    have ht' : u + ((-t : ℝ) : 𝕜) • w ∈ S := ht
    simpa only [ofReal_neg, neg_smul, smul_neg] using ht'
  have h₂ := a.le_re_apply_of_isLocalMinOn_quadraticEnergy_ray ha hmin hneg
  simp only [map_neg] at h₂
  linarith

/-- *Variational inequality on a convex constraint* for a Hermitian form {lean}`a`: if $`u \in C` is
a local minimizer of {lean}`a.quadraticEnergy ℓ` on a convex set {lean}`C`, then
{lean}`re (ℓ (v - u)) ≤ re (a u (v - u))` for every $`v \in C`. -/
theorem le_re_apply_sub_of_isLocalMinOn_quadraticEnergy_convex [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (ha : ∀ x y, a x y = star (a y x)) {C : Set V} (hC : Convex ℝ C) {u : V} (hu : u ∈ C)
    (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) C u) {v : V} (hv : v ∈ C) :
    re (ℓ (v - u)) ≤ re (a u (v - u)) := by
  refine a.le_re_apply_of_isLocalMinOn_quadraticEnergy_ray ha hmin ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [← algebraMap_eq_ofReal, algebraMap_smul]
  exact hC.add_smul_sub_mem hu hv (Ioo_subset_Icc_self ht)

/-- *Two-sided real-part variation* along a real affine subspace for a Hermitian form {lean}`a`: at
a local minimizer {lean}`u ∈ g +ᵥ (W : Set V)` of {lean}`a.quadraticEnergy ℓ` on $`g +_{v} W`
({lean}`W : Submodule ℝ V`), {lean}`re (a u w) = re (ℓ w)` for all $`w \in W`. -/
theorem re_apply_eq_re_of_isLocalMinOn_quadraticEnergy_vadd_real
    [Module ℝ V] [IsScalarTower ℝ 𝕜 V] (ha : ∀ x y, a x y = star (a y x))
    {W : Submodule ℝ V} {g u : V} (hu : u ∈ g +ᵥ (W : Set V))
    (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) (g +ᵥ (W : Set V)) u) {w : V} (hw : w ∈ W) :
    re (a u w) = re (ℓ w) := by
  refine a.re_apply_eq_re_of_isLocalMinOn_quadraticEnergy_line ha hmin
    (Eventually.of_forall fun t ↦ ?_)
  rw [← algebraMap_eq_ofReal, algebraMap_smul]
  exact TauCeti.add_mem_vadd_set hu (W.smul_mem t hw)

/-- *Weak Euler--Lagrange equation* on an affine coset $`g +_{v} W` for a Hermitian form {lean}`a`:
if {lean}`u ∈ g +ᵥ (W : Set V)` is a local minimizer of {lean}`a.quadraticEnergy ℓ` on $`g +_{v} W`
({lean}`W : Submodule 𝕜 V`), then {lean}`a u w = ℓ w` for every $`w \in W` (Hunter, Definition 4.3
and Proposition 4.5). -/
theorem apply_eq_of_isLocalMinOn_quadraticEnergy_vadd
    (ha : ∀ x y, a x y = star (a y x)) {W : Submodule 𝕜 V} {g u : V}
    (hu : u ∈ g +ᵥ (W : Set V))
    (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) (g +ᵥ (W : Set V)) u) {w : V} (hw : w ∈ W) :
    a u w = ℓ w := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  exact apply_eq_of_re_eq_of_re_I_smul_eq
    (a.re_apply_eq_re_of_isLocalMinOn_quadraticEnergy_vadd_real (W := W.restrictScalars ℝ) ha hu
      hmin hw)
    (a.re_apply_eq_re_of_isLocalMinOn_quadraticEnergy_vadd_real (W := W.restrictScalars ℝ) ha hu
      hmin (W.smul_mem I hw))

/-- *Unconstrained weak Euler--Lagrange equation* at a local minimizer of
{lean}`a.quadraticEnergy ℓ` for a Hermitian form {lean}`a`: {lean}`a u v = ℓ v` for every $`v : V`
(without requiring $`\operatorname{re}(a(w, w)) \ge 0`). -/
theorem apply_eq_of_isLocalMin_quadraticEnergy
    (ha : ∀ x y, a x y = star (a y x)) {u : V}
    (hmin : IsLocalMin (a.quadraticEnergy ℓ) u) (v : V) :
    a u v = ℓ v := by
  have hvadd : (0 : V) +ᵥ ((⊤ : Submodule 𝕜 V) : Set V) = univ := by
    ext x
    simp
  refine a.apply_eq_of_isLocalMinOn_quadraticEnergy_vadd (W := ⊤) (g := 0) ha (by simp) ?_ trivial
  rw [hvadd]
  exact hmin.isLocalMinOn univ

/-- At a vector {lean}`u` satisfying {lean}`a u u = ℓ u` (in particular, a homogeneous weak solution
on $`W` with $`u \in W`), the energy value is $`E(u) = -\operatorname{re}(a(u, u))`. -/
theorem quadraticEnergy_eq_neg_re_of_apply_self_eq {u : V} (h : a u u = ℓ u) :
    a.quadraticEnergy ℓ u = -re (a u u) := by
  rw [quadraticEnergy_apply, ← h]
  ring

/-- *Equivalence of the variational inequality and minimality* on a convex set {lean}`C` when
{lean}`a` is Hermitian and nonnegative on differences of points in {lean}`C`. -/
theorem isMinOn_quadraticEnergy_iff_of_convex [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (ha : ∀ x y, a x y = star (a y x)) {C : Set V} (hC : Convex ℝ C)
    (hpos : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ re (a (y - x) (y - x))) {u : V} (hu : u ∈ C) :
    IsMinOn (a.quadraticEnergy ℓ) C u ↔
      ∀ v ∈ C, re (ℓ (v - u)) ≤ re (a u (v - u)) := by
  refine ⟨fun hmin v hv ↦ a.le_re_apply_sub_of_isLocalMinOn_quadraticEnergy_convex ha hC hu
    hmin.isLocalMinOn hv, fun hvi ↦ isMinOn_iff.mpr fun v hv ↦ ?_⟩
  have hexp := a.quadraticEnergy_add ℓ ha u (v - u)
  rw [add_sub_cancel, map_sub] at hexp
  linarith [hvi v hv, hpos u hu v hv]

/-- *Equivalence of the weak Euler--Lagrange equation and minimality* on an affine coset
$`g +_{v} W` for a Hermitian form {lean}`a` when $`\operatorname{re}(a(w, w)) \ge 0` for all
$`w \in W` (Hunter, Corollary 4.6). -/
theorem isMinOn_quadraticEnergy_vadd_iff
    (ha : ∀ x y, a x y = star (a y x)) {W : Submodule 𝕜 V}
    (hpos : ∀ w ∈ W, 0 ≤ re (a w w)) {g u : V} (hu : u ∈ g +ᵥ (W : Set V)) :
    IsMinOn (a.quadraticEnergy ℓ) (g +ᵥ (W : Set V)) u ↔ ∀ w ∈ W, a u w = ℓ w := by
  refine ⟨fun hmin w hw ↦ a.apply_eq_of_isLocalMinOn_quadraticEnergy_vadd ha hu
    hmin.isLocalMinOn hw, fun hsol ↦ isMinOn_iff.mpr fun v hv ↦ ?_⟩
  have hvu : v - u ∈ W := TauCeti.sub_mem_of_mem_vadd_set hv hu
  have hgap := a.quadraticEnergy_add_of_forall_apply_eq ℓ ha hsol hvu
  rw [add_sub_cancel] at hgap
  linarith [hpos (v - u) hvu]

end FirstVariation

/-! ### Non-Hermitian coercive growth, near-minimizer rates, and bounded sublevels -/

section Coercive

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  {a : V →L⋆[𝕜] V →L[𝕜] 𝕜} {ℓ : StrongDual 𝕜 V}

/-- *Quadratic energy-gap lower bound on a convex set* around a local minimizer $`u \in C`: for
every $`v \in C`, $`re (a (v - u) (v - u)) \le E(v) - E(u)`. No symmetry of {lean}`a` is required.
-/
theorem re_apply_sub_self_le_quadraticEnergy_sub_of_isLocalMinOn_convex
    [Module ℝ V] [IsScalarTower ℝ 𝕜 V] {C : Set V} (hC : Convex ℝ C) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) C u) :
    re (a (v - u) (v - u)) ≤ a.quadraticEnergy ℓ v - a.quadraticEnergy ℓ u := by
  have hpath_eq (t : ℝ) : u + (t : 𝕜) • (v - u) = t • v + (1 - t) • u := by
    rw [← algebraMap_eq_ofReal, algebraMap_smul]
    module
  have hcont : Continuous (fun t : ℝ ↦ u + (t : 𝕜) • (v - u)) :=
    continuous_const.add ((continuous_ofReal.comp continuous_id).smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ u + (t : 𝕜) • (v - u)) (𝓝[>] 0) (𝓝[C] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_zero, zero_smul, add_zero] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [← algebraMap_eq_ofReal, algebraMap_smul]
      exact hC.add_smul_sub_mem hu hv (Ioo_subset_Icc_self ht)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - t) * re (a (v - u) (v - u)) ≤ a.quadraticEnergy ℓ v - a.quadraticEnergy ℓ u := by
    filter_upwards [htend.eventually hmin, self_mem_nhdsWithin] with t ht htpos
    have ht' : a.quadraticEnergy ℓ u ≤ a.quadraticEnergy ℓ (u + (t : 𝕜) • (v - u)) := ht
    rw [hpath_eq t] at ht'
    have hcombo := a.quadraticEnergy_combo_add_mul_sub ℓ (by ring : t + (1 - t) = 1) v u
    have hmul : t * ((1 - t) * re (a (v - u) (v - u))) ≤
        t * (a.quadraticEnergy ℓ v - a.quadraticEnergy ℓ u) := by
      linarith
    exact le_of_mul_le_mul_left hmul htpos
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * re (a (v - u) (v - u))) (𝓝[>] 0)
      (𝓝 (re (a (v - u) (v - u)))) := by
    have hc : Continuous (fun t : ℝ ↦ (1 - t) * re (a (v - u) (v - u))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim hle

/-- *Quantitative quadratic growth on a convex set* around a local minimizer $`u \in C`: if
$`c \|y - x\|^2 \le \operatorname{re}(a(y - x, y - x))` on {lean}`C`, then
$`c \|v - u\|^2 \le E(v) - E(u)` for all $`v \in C`. No symmetry of {lean}`a` is required. -/
theorem mul_norm_sub_sq_le_quadraticEnergy_sub_of_isLocalMinOn_convex
    [Module ℝ V] [IsScalarTower ℝ 𝕜 V] {C : Set V} (hC : Convex ℝ C)
    {c : ℝ} (hcoer : ∀ x ∈ C, ∀ y ∈ C, c * ‖y - x‖ ^ 2 ≤ re (a (y - x) (y - x)))
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) C u) :
    c * ‖v - u‖ ^ 2 ≤ a.quadraticEnergy ℓ v - a.quadraticEnergy ℓ u :=
  (hcoer u hu v hv).trans
    (a.re_apply_sub_self_le_quadraticEnergy_sub_of_isLocalMinOn_convex hC hu hv hmin)

/-- *Near-minimizer distance rate on a convex set* {lean}`C`: for $`c > 0`, every $`v \in C`
satisfies $`\|v - u\|^2 \le (E(v) - E(u)) / c` around a local minimizer $`u \in C`. No symmetry of
{lean}`a` is required. -/
theorem norm_sub_sq_le_quadraticEnergy_sub_div_of_isLocalMinOn_convex
    [Module ℝ V] [IsScalarTower ℝ 𝕜 V] {C : Set V} (hC : Convex ℝ C) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x ∈ C, ∀ y ∈ C, c * ‖y - x‖ ^ 2 ≤ re (a (y - x) (y - x)))
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) C u) :
    ‖v - u‖ ^ 2 ≤ (a.quadraticEnergy ℓ v - a.quadraticEnergy ℓ u) / c := by
  rw [le_div_iff₀ hc, mul_comm]
  exact a.mul_norm_sub_sq_le_quadraticEnergy_sub_of_isLocalMinOn_convex hC hcoer hu hv hmin

/-- *Near-minimizer distance rate* on $`g +_{v} W`: for $`c > 0`, every admissible
{lean}`v ∈ g +ᵥ (W : Set V)` satisfies $`\|v - u\|^2 \le (E(v) - E(u)) / c` around a local minimizer
{lean}`u ∈ g +ᵥ (W : Set V)`. No symmetry of {lean}`a` is required. -/
theorem norm_sub_sq_le_quadraticEnergy_sub_div_of_isLocalMinOn_vadd
    {W : Submodule 𝕜 V} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w)) {g u v : V}
    (hu : u ∈ g +ᵥ (W : Set V)) (hv : v ∈ g +ᵥ (W : Set V))
    (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) (g +ᵥ (W : Set V)) u) :
    ‖v - u‖ ^ 2 ≤ (a.quadraticEnergy ℓ v - a.quadraticEnergy ℓ u) / c := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  exact a.norm_sub_sq_le_quadraticEnergy_sub_div_of_isLocalMinOn_convex
    ((W.restrictScalars ℝ).convex.vadd g) hc
    (fun _ hx _ hy ↦ hcoer _ (TauCeti.sub_mem_of_mem_vadd_set hy hx)) hu hv hmin

/-- *Norm convergence of near-minimizers on a convex set* {lean}`C`: if {lean}`a` is
{lean}`c`-coercive on differences in {lean}`C` ($`c > 0`), $`u \in C` locally minimizes
{lean}`a.quadraticEnergy ℓ` on {lean}`C`, and $`x i \in C` satisfies $`E(x i) \to E(u)`, then
$`x i \to u` in norm. No symmetry of {lean}`a` is required. -/
theorem tendsto_of_tendsto_quadraticEnergy_convex [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    {ι : Type*} {l : Filter ι} {C : Set V} (hC : Convex ℝ C) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x ∈ C, ∀ y ∈ C, c * ‖y - x‖ ^ 2 ≤ re (a (y - x) (y - x)))
    {u : V} (hu : u ∈ C) (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) C u)
    {x : ι → V} (hx : ∀ᶠ i in l, x i ∈ C)
    (hE : Tendsto (fun i ↦ a.quadraticEnergy ℓ (x i)) l (𝓝 (a.quadraticEnergy ℓ u))) :
    Tendsto x l (𝓝 u) :=
  TauCeti.tendsto_of_dist_pow_le_of_tendsto_zero
    (hx.mono fun _ hi ↦ by
      simpa only [← dist_eq_norm] using
        a.norm_sub_sq_le_quadraticEnergy_sub_div_of_isLocalMinOn_convex hC hc hcoer hu hi hmin)
    (by simpa only [sub_self, zero_div] using (hE.sub_const (a.quadraticEnergy ℓ u)).div_const c)

/-- *Norm convergence of near-minimizers on $`g +_{v} W`* around a local minimizer
{lean}`u ∈ g +ᵥ (W : Set V)`, without assuming symmetry of {lean}`a`. -/
theorem tendsto_of_tendsto_quadraticEnergy_vadd {ι : Type*} {l : Filter ι}
    {W : Submodule 𝕜 V} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w)) {g u : V}
    (hu : u ∈ g +ᵥ (W : Set V)) (hmin : IsLocalMinOn (a.quadraticEnergy ℓ) (g +ᵥ (W : Set V)) u)
    {x : ι → V} (hx : ∀ᶠ i in l, x i ∈ g +ᵥ (W : Set V))
    (hE : Tendsto (fun i ↦ a.quadraticEnergy ℓ (x i)) l (𝓝 (a.quadraticEnergy ℓ u))) :
    Tendsto x l (𝓝 u) :=
  TauCeti.tendsto_of_dist_pow_le_of_tendsto_zero
    (hx.mono fun _ hi ↦ by
      simpa only [← dist_eq_norm] using
        a.norm_sub_sq_le_quadraticEnergy_sub_div_of_isLocalMinOn_vadd hc hcoer hu hi hmin)
    (by simpa only [sub_self, zero_div] using (hE.sub_const (a.quadraticEnergy ℓ u)).div_const c)

/-- *Bounded sublevels* of a coercive quadratic energy on {lean}`S`: if
$`c \|u\|^2 \le \operatorname{re}(a(u, u))` on {lean}`S` with $`c > 0`, then
{lean}`TauCeti.HasBoundedSublevelsOn (a.quadraticEnergy ℓ) S`. No symmetry of {lean}`a` is required.
-/
theorem hasBoundedSublevelsOn_quadraticEnergy (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) (ℓ : StrongDual 𝕜 V)
    {S : Set V} {c : ℝ} (hc : 0 < c) (hcoer : ∀ u ∈ S, c * ‖u‖ ^ 2 ≤ re (a u u)) :
    TauCeti.HasBoundedSublevelsOn (a.quadraticEnergy ℓ) S := by
  rw [TauCeti.hasBoundedSublevelsOn_iff_forall_exists_le_of_le_norm]
  intro b
  refine ⟨max 1 ((2 * ‖ℓ‖ + max b 0) / c), fun u hu hR ↦ ?_⟩
  have h1 : 1 ≤ ‖u‖ := (le_max_left _ _).trans hR
  have h2 : 2 * ‖ℓ‖ + max b 0 ≤ ‖u‖ * c :=
    (div_le_iff₀ hc).mp ((le_max_right _ _).trans hR)
  have hℓ : re (ℓ u) ≤ ‖ℓ‖ * ‖u‖ :=
    (re_le_norm (ℓ u)).trans (ℓ.le_opNorm u)
  have hb0 : 0 ≤ max b 0 := le_max_right b 0
  have hb1 : b ≤ max b 0 := le_max_left b 0
  have hquad := hcoer u hu
  rw [quadraticEnergy_apply]
  nlinarith

/-- *Bounded sublevels from coercivity on differences.* If
$`c \|y - x\|^2 \le \operatorname{re}(a(y - x, y - x))` for all $`x, y \in C` ($`c > 0`), then
{lean}`a.quadraticEnergy ℓ` has bounded sublevels on {lean}`C`. Neither symmetry of {lean}`a` nor
nonemptiness of {lean}`C` is required. -/
theorem hasBoundedSublevelsOn_quadraticEnergy_of_sub_coercive (a : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (ℓ : StrongDual 𝕜 V) {C : Set V} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x ∈ C, ∀ y ∈ C, c * ‖y - x‖ ^ 2 ≤ re (a (y - x) (y - x))) :
    TauCeti.HasBoundedSublevelsOn (a.quadraticEnergy ℓ) C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact TauCeti.hasBoundedSublevelsOn_empty
  · rw [TauCeti.hasBoundedSublevelsOn_iff_forall_exists_le_of_le_norm]
    intro b
    let M : ℝ := 2 * ‖a‖ * ‖u₀‖ + 2 * ‖ℓ‖
    refine ⟨‖u₀‖ + max 1 ((M + max (b - a.quadraticEnergy ℓ u₀) 0) / c), fun u hu hR ↦ ?_⟩
    set w : V := u - u₀
    have htri : ‖u‖ ≤ ‖u₀‖ + ‖w‖ := by
      simpa only [w, add_sub_cancel] using norm_add_le u₀ (u - u₀)
    have hw_ge : max 1 ((M + max (b - a.quadraticEnergy ℓ u₀) 0) / c) ≤ ‖w‖ := by linarith
    have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hw_ge
    have hw2 : M + max (b - a.quadraticEnergy ℓ u₀) 0 ≤ ‖w‖ * c :=
      (div_le_iff₀ hc).mp ((le_max_right _ _).trans hw_ge)
    dsimp only [M] at hw2
    have ha₁ : -(‖a‖ * ‖u₀‖ * ‖w‖) ≤ re (a u₀ w) :=
      neg_le_of_abs_le ((abs_re_le_norm _).trans (a.le_opNorm₂ u₀ w))
    have ha₂ : -(‖a‖ * ‖w‖ * ‖u₀‖) ≤ re (a w u₀) :=
      neg_le_of_abs_le ((abs_re_le_norm _).trans (a.le_opNorm₂ w u₀))
    have hℓw : re (ℓ w) ≤ ‖ℓ‖ * ‖w‖ :=
      (re_le_norm _).trans (ℓ.le_opNorm w)
    have hquad : c * ‖w‖ ^ 2 ≤ re (a w w) := hcoer u₀ hu₀ u hu
    have hinc := a.quadraticEnergy_add_sub ℓ u₀ w
    have huw : u₀ + w = u := add_sub_cancel u₀ u
    rw [huw] at hinc
    have hb0 : 0 ≤ max (b - a.quadraticEnergy ℓ u₀) 0 := le_max_right _ _
    have hb1 : b - a.quadraticEnergy ℓ u₀ ≤ max (b - a.quadraticEnergy ℓ u₀) 0 := le_max_left _ _
    nlinarith

/-- *Bounded sublevels on an inhomogeneous affine coset* $`g +_{v} W`: it suffices that {lean}`a` be
{lean}`c`-coercive ($`c > 0`) on the direction submodule {lean}`W` alone; {lean}`a` need not be
symmetric and may vanish or be indefinite on the datum {lean}`g`. -/
theorem hasBoundedSublevelsOn_quadraticEnergy_vadd (a : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (ℓ : StrongDual 𝕜 V) {W : Submodule 𝕜 V} (g : V)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w)) :
    TauCeti.HasBoundedSublevelsOn (a.quadraticEnergy ℓ) (g +ᵥ (W : Set V)) :=
  a.hasBoundedSublevelsOn_quadraticEnergy_of_sub_coercive ℓ hc fun _ hx _ hy ↦
    hcoer _ (TauCeti.sub_mem_of_mem_vadd_set hy hx)

/-- *The Dirichlet principle on a complete space.* In a complete seminormed space over {lean}`𝕜`, if
$`\forall w, c \|w\|^2 \le \operatorname{re}(a(w, w))` ($`c > 0`), then {lean}`a.quadraticEnergy ℓ`
attains its global minimum on {lean}`V`. Neither reflexivity of {lean}`V` nor symmetry of {lean}`a`
is required. -/
theorem exists_isMinOn_quadraticEnergy_univ_of_coercive [CompleteSpace V]
    (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w, c * ‖w‖ ^ 2 ≤ re (a w w)) (ℓ : StrongDual 𝕜 V) :
    ∃ u, IsMinOn (a.quadraticEnergy ℓ) univ u := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  let φ := a.quadraticEnergy ℓ
  have hbdd : BddBelow (Set.range φ) := by
    refine ⟨-(‖ℓ‖ ^ 2 / c), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hℓ : re (ℓ x) ≤ ‖ℓ‖ * ‖x‖ := (re_le_norm _).trans (ℓ.le_opNorm x)
    simp only [φ, quadraticEnergy_apply]
    rw [← neg_div, div_le_iff₀ hc]
    nlinarith only [mul_le_mul_of_nonneg_left (hcoer x) hc.le,
      mul_le_mul_of_nonneg_left hℓ hc.le, sq_nonneg (c * ‖x‖ - ‖ℓ‖)]
  let m := sInf (Set.range φ)
  have hle (x : V) : m ≤ φ x := csInf_le hbdd (Set.mem_range_self x)
  -- The midpoint identity bounds the distance between two near-minimizers.
  have hgap (x y : V) : c / 2 * ‖x - y‖ ^ 2 ≤ φ x + φ y - 2 * m := by
    linarith only [a.quadraticEnergy_combo_add_mul_sub ℓ (t₁ := 1 / 2) (t₂ := 1 / 2)
      (by norm_num) x y, hle ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y), hcoer (x - y)]
  obtain ⟨s, -, hs, hsR⟩ := exists_seq_tendsto_sInf (Set.range_nonempty φ) hbdd
  choose x hx using hsR
  have hxlim : Tendsto (φ ∘ x) atTop (𝓝 m) := hs.congr fun i ↦ (hx i).symm
  have hcau : CauchySeq x := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hxlim.eventually_lt_const (lt_add_of_pos_right m (by positivity : 0 < c * ε ^ 2 / 4)))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    by_contra! hij
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hij 2)
      (by positivity : 0 ≤ c / 2)
    have hi' : φ (x i) < m + c * ε ^ 2 / 4 := hN i hi
    have hj' : φ (x j) < m + c * ε ^ 2 / 4 := hN j hj
    linarith only [hgap (x i) (x j), hpow, hi', hj']
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  have he := tendsto_nhds_unique (((a.continuous_quadraticEnergy ℓ).tendsto y).comp hy) hxlim
  exact ⟨y, fun x _ ↦ he.trans_le (hle x)⟩

end Coercive

section Lifting

variable {H V : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- *Dirichlet's principle with a lifting.* Let {lean}`B` be a symmetric bounded bilinear form on
{lean}`H`, nonnegative on the image of {lean}`S : V →L[ℝ] H`. For a lifting $`g : H` and a forcing
{lean}`ℓ`, the energy $`J(w) = B(g + S w, g + S w) / 2 - \mathcal{l} w` has a minimum on {lean}`V`
at {lean}`w₀` exactly when $`u = g + S w_0` solves the variational equation
$`B(u, S v) = \mathcal{l} v` for every $`v : V`. -/
theorem isMinOn_iff_forall_apply_eq (B : H →L[ℝ] H →L[ℝ] ℝ) (S : V →L[ℝ] H)
    (hsymm : ∀ x y, B x y = B y x) (hnonneg : ∀ w, 0 ≤ B (S w) (S w)) (g : H)
    (ℓ : StrongDual ℝ V) (w₀ : V) :
    IsMinOn (fun w => B (g + S w) (g + S w) / 2 - ℓ w) univ w₀ ↔
      ∀ v, B (g + S w₀) (S v) = ℓ v := by
  -- `J` is `B(g, g) / 2` plus half the quadratic energy of `B(S ·, S ·)` with forcing
  -- `ℓ - B(g, S ·)`.
  have hJ (w : V) : B (g + S w) (g + S w) / 2 - ℓ w =
      B g g / 2 + (B.bilinearComp S S).quadraticEnergy (ℓ - (B g).comp S) w / 2 := by
    simp only [quadraticEnergy_apply, re_to_real, bilinearComp_apply, sub_apply, comp_apply,
      map_add, add_apply, hsymm (S w) g]
    ring
  have hmin := isMinOn_quadraticEnergy_iff (a := B.bilinearComp S S) (ℓ - (B g).comp S)
    (fun u v => by rw [bilinearComp_apply, bilinearComp_apply, hsymm, star_trivial])
    (fun w => by rw [re_to_real]; exact hnonneg w) (u := w₀)
  simp only [isMinOn_univ_iff, hJ, add_le_add_iff_left,
    div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2)] at hmin ⊢
  rw [hmin, ContinuousLinearMap.ext_iff]
  simp only [bilinearComp_apply, sub_apply, comp_apply, map_add, add_apply, eq_sub_iff_add_eq,
    add_comm (B g _)]

end Lifting

/-! ### Normed spaces: uniqueness, smoothness, Fréchet derivatives, and direct-method existence -/

section Normed

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {a : V →L⋆[𝕜] V →L[𝕜] 𝕜} {ℓ : StrongDual 𝕜 V}

/-- *Uniqueness of weak solutions.* If the energy of {lean}`a` dominates $`c \|w\|^2` on {lean}`W`
with $`0 < c`, two solutions of the weak equation on {lean}`W` that differ by an element of
{lean}`W` agree. -/
theorem eq_of_forall_apply_eq_of_coercive {W : Submodule 𝕜 V} {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w)) {u u' : V} (hu : ∀ v ∈ W, a u v = ℓ v)
    (hu' : ∀ v ∈ W, a u' v = ℓ v) (h : u' - u ∈ W) : u' = u := by
  have hbound := a.mul_norm_sub_le_norm_sub_of_coercive ℓ hc hu' hu h
  simp only [sub_self, norm_zero] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hbound hc0))

section Calculus

variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] {n : WithTop ℕ∞}

/-- {lean}`a.quadraticEnergy ℓ` is $`C^n` over $`\mathbb{R}` for every {lean}`n`, without assuming
symmetry of {lean}`a`. -/
@[fun_prop]
theorem contDiff_quadraticEnergy (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) (ℓ : StrongDual 𝕜 V) :
    ContDiff ℝ n (a.quadraticEnergy ℓ) :=
  a.contDiff_re_apply_self.sub
    (contDiff_const.mul (reCLM.contDiff.comp (ℓ.restrictScalars ℝ).contDiff))

/-- {lean}`a.quadraticEnergy ℓ` is Fréchet differentiable over $`\mathbb{R}`, without assuming
symmetry of {lean}`a`. -/
@[fun_prop]
theorem differentiable_quadraticEnergy (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) (ℓ : StrongDual 𝕜 V) :
    Differentiable ℝ (a.quadraticEnergy ℓ) :=
  (a.contDiff_quadraticEnergy (n := 1) ℓ).differentiable one_ne_zero

/-- *Strict real Fréchet derivative* of {lean}`a.quadraticEnergy ℓ` for a Hermitian form {lean}`a`:
at {lean}`u`, the derivative is {lean}`fun v => 2 * re (a u v - ℓ v)`. -/
theorem hasStrictFDerivAt_quadraticEnergy (ℓ : StrongDual 𝕜 V)
    (ha : ∀ u v, a u v = star (a v u)) (u : V) :
    HasStrictFDerivAt (a.quadraticEnergy ℓ)
      ((2 : ℝ) • reCLM.comp ((a u - ℓ).restrictScalars ℝ)) u := by
  have hq := a.hasStrictFDerivAt_re_apply_self_of_eq_star ha u
  have hℓ : HasStrictFDerivAt (fun w ↦ 2 * re (ℓ w))
      ((2 : ℝ) • reCLM.comp (ℓ.restrictScalars ℝ)) u :=
    ((2 : ℝ) • reCLM.comp (ℓ.restrictScalars ℝ)).hasStrictFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
  have hderiv : (2 : ℝ) • reCLM.comp ((a u).restrictScalars ℝ) -
      (2 : ℝ) • reCLM.comp (ℓ.restrictScalars ℝ) =
      (2 : ℝ) • reCLM.comp ((a u - ℓ).restrictScalars ℝ) := by
    ext v
    simp
    ring
  exact hderiv ▸ hq.sub hℓ

/-- *The first variation of a quadratic energy.* On the real restriction of scalars, the quadratic
energy of a Hermitian form has Fréchet derivative
$`v \mapsto 2 \operatorname{re}(a(u, v) - \ell(v))` at {lean}`u`. -/
theorem hasFDerivAt_quadraticEnergy (ℓ : StrongDual 𝕜 V)
    (ha : ∀ u v, a u v = star (a v u)) (u : V) :
    HasFDerivAt (a.quadraticEnergy ℓ) ((2 : ℝ) • reCLM.comp ((a u - ℓ).restrictScalars ℝ)) u :=
  (a.hasStrictFDerivAt_quadraticEnergy ℓ ha u).hasFDerivAt

/-- Differential {lean}`fderiv ℝ (a.quadraticEnergy ℓ) u` for a Hermitian form {lean}`a`. -/
theorem fderiv_quadraticEnergy (ℓ : StrongDual 𝕜 V)
    (ha : ∀ u v, a u v = star (a v u)) (u : V) :
    fderiv ℝ (a.quadraticEnergy ℓ) u = (2 : ℝ) • reCLM.comp ((a u - ℓ).restrictScalars ℝ) :=
  (a.hasFDerivAt_quadraticEnergy ℓ ha u).fderiv

/-- Directional formula for {lean}`fderiv ℝ (a.quadraticEnergy ℓ) u v` for a Hermitian form
{lean}`a`. -/
theorem fderiv_quadraticEnergy_apply (ℓ : StrongDual 𝕜 V)
    (ha : ∀ u v, a u v = star (a v u)) (u v : V) :
    fderiv ℝ (a.quadraticEnergy ℓ) u v = 2 * re (a u v - ℓ v) := by
  rw [a.fderiv_quadraticEnergy ℓ ha]
  simp

end Calculus

/-- *Uniqueness of local minimizers on a convex set* {lean}`C` when {lean}`a` is {lean}`c`-coercive
on differences in {lean}`C` ($`c > 0`). No symmetry of {lean}`a` is required. -/
theorem eq_of_isLocalMinOn_quadraticEnergy_convex [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    {C : Set V} (hC : Convex ℝ C) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x ∈ C, ∀ y ∈ C, c * ‖y - x‖ ^ 2 ≤ re (a (y - x) (y - x)))
    {u₁ u₂ : V} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (hmin₁ : IsLocalMinOn (a.quadraticEnergy ℓ) C u₁)
    (hmin₂ : IsLocalMinOn (a.quadraticEnergy ℓ) C u₂) : u₁ = u₂ := by
  have h₁ := a.mul_norm_sub_sq_le_quadraticEnergy_sub_of_isLocalMinOn_convex hC hcoer hu₁ hu₂ hmin₁
  have h₂ := a.mul_norm_sub_sq_le_quadraticEnergy_sub_of_isLocalMinOn_convex hC hcoer hu₂ hu₁ hmin₂
  rw [norm_sub_rev u₂ u₁] at h₁
  have hsq : ‖u₁ - u₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))).le)

/-- *Uniqueness of local minimizers on an affine coset* $`g +_{v} W` when {lean}`a` is
{lean}`c`-coercive on {lean}`W` ($`c > 0`). No symmetry of {lean}`a` is required. -/
theorem eq_of_isLocalMinOn_quadraticEnergy_vadd
    {W : Submodule 𝕜 V} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w)) {g u₁ u₂ : V}
    (hu₁ : u₁ ∈ g +ᵥ (W : Set V)) (hu₂ : u₂ ∈ g +ᵥ (W : Set V))
    (hmin₁ : IsLocalMinOn (a.quadraticEnergy ℓ) (g +ᵥ (W : Set V)) u₁)
    (hmin₂ : IsLocalMinOn (a.quadraticEnergy ℓ) (g +ᵥ (W : Set V)) u₂) : u₁ = u₂ := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  exact a.eq_of_isLocalMinOn_quadraticEnergy_convex ((W.restrictScalars ℝ).convex.vadd g) hc
    (fun _ hx _ hy ↦ hcoer _ (TauCeti.sub_mem_of_mem_vadd_set hy hx)) hu₁ hu₂ hmin₁ hmin₂

/-- *Direct-method existence and uniqueness on a closed convex set.* In a reflexive normed space
over {lean}`𝕜`, if {lean}`a` is {lean}`c`-coercive on differences of points in a nonempty closed
convex set {lean}`C` ($`c > 0`), then {lean}`a.quadraticEnergy ℓ` attains a unique global minimum on
{lean}`C`. No symmetry of {lean}`a` is required. -/
theorem existsUnique_isMinOn_quadraticEnergy_of_isClosed_convex
    [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (hV : Function.Surjective (inclusionInDoubleDual 𝕜 V))
    (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) {C : Set V} (hne : C.Nonempty) (hC : Convex ℝ C) (hclosed : IsClosed C)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x ∈ C, ∀ y ∈ C, c * ‖y - x‖ ^ 2 ≤ re (a (y - x) (y - x)))
    (ℓ : StrongDual 𝕜 V) :
    ∃! u, u ∈ C ∧ IsMinOn (a.quadraticEnergy ℓ) C u := by
  have hpos : ∀ u ∈ C, ∀ v ∈ C, 0 ≤ re (a (u - v) (u - v)) := fun u hu v hv ↦
    (mul_nonneg hc.le (sq_nonneg _)).trans (hcoer v hv u hu)
  obtain ⟨u, hu, hmin⟩ := (a.convexOn_quadraticEnergy_of_sub_nonneg hC hpos ℓ).quasiconvexOn
    |>.exists_isMinOn_of_isClosed hV
      (a.continuous_quadraticEnergy ℓ).continuousOn.lowerSemicontinuousOn hne hC hclosed
      (a.hasBoundedSublevelsOn_quadraticEnergy_of_sub_coercive ℓ hc hcoer)
  exact ⟨u, ⟨hu, hmin⟩, fun y ⟨hy, hminy⟩ ↦
    a.eq_of_isLocalMinOn_quadraticEnergy_convex hC hc hcoer hy hu
      hminy.isLocalMinOn hmin.isLocalMinOn⟩

/-- *The Dirichlet principle on a Banach space.* In a complete normed space over {lean}`𝕜`, if
$`\forall w, c \|w\|^2 \le \operatorname{re}(a(w, w))` ($`c > 0`), then {lean}`a.quadraticEnergy ℓ`
attains a unique global minimum on {lean}`V`. Neither reflexivity of {lean}`V` nor symmetry of
{lean}`a` is required. -/
theorem existsUnique_isMinOn_quadraticEnergy_univ_of_coercive [CompleteSpace V]
    (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ w, c * ‖w‖ ^ 2 ≤ re (a w w)) (ℓ : StrongDual 𝕜 V) :
    ∃! u, IsMinOn (a.quadraticEnergy ℓ) univ u := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  obtain ⟨u, hu⟩ := a.exists_isMinOn_quadraticEnergy_univ_of_coercive hc hcoer ℓ
  exact ⟨u, hu, fun y hy ↦ a.eq_of_isLocalMinOn_quadraticEnergy_convex convex_univ hc
    (fun x _ y _ ↦ hcoer (y - x)) (mem_univ y) (mem_univ u)
    hy.isLocalMinOn hu.isLocalMinOn⟩

/-- *Direct-method existence and uniqueness of constrained weak solutions* on an affine coset
$`g +_{v} W` of a closed {lean}`𝕜`-submodule {lean}`W` in a reflexive normed space over {lean}`𝕜`,
when {lean}`a` is Hermitian and {lean}`c`-coercive on {lean}`W` ($`c > 0`); {lean}`a` need not be
nonnegative outside {lean}`W`. -/
theorem existsUnique_vadd_forall_apply_eq_of_isClosed_of_coercive
    (hV : Function.Surjective (inclusionInDoubleDual 𝕜 V))
    (ha : ∀ x y, a x y = star (a y x))
    {W : Submodule 𝕜 V} (hW : IsClosed (W : Set V))
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ w ∈ W, c * ‖w‖ ^ 2 ≤ re (a w w))
    (g : V) (ℓ : StrongDual 𝕜 V) :
    ∃! u, u ∈ g +ᵥ (W : Set V) ∧ ∀ w ∈ W, a u w = ℓ w := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  have hpos : ∀ w ∈ W, 0 ≤ re (a w w) := fun w hw ↦
    (mul_nonneg hc.le (sq_nonneg _)).trans (hcoer w hw)
  refine (existsUnique_congr fun u ↦ and_congr_right fun hu ↦
    a.isMinOn_quadraticEnergy_vadd_iff ha hpos hu).mp ?_
  exact a.existsUnique_isMinOn_quadraticEnergy_of_isClosed_convex hV
    ⟨g + 0, vadd_mem_vadd_set W.zero_mem⟩ ((W.restrictScalars ℝ).convex.vadd g) (hW.vadd g) hc
    (fun _ hx _ hy ↦ hcoer _ (TauCeti.sub_mem_of_mem_vadd_set hy hx)) ℓ

/-- *Global direct-method existence and uniqueness of weak solutions* in a reflexive normed space
over {lean}`𝕜` for a Hermitian form satisfying
$`\forall w, c \|w\|^2 \le \operatorname{re}(a(w, w))` ($`c > 0`). -/
theorem existsUnique_forall_apply_eq_of_coercive
    (hV : Function.Surjective (inclusionInDoubleDual 𝕜 V))
    (ha : ∀ x y, a x y = star (a y x))
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ w, c * ‖w‖ ^ 2 ≤ re (a w w))
    (ℓ : StrongDual 𝕜 V) :
    ∃! u, ∀ v, a u v = ℓ v := by
  simpa using a.existsUnique_vadd_forall_apply_eq_of_isClosed_of_coercive (W := ⊤) hV ha
    (by simp) hc (fun w _ ↦ hcoer w) 0 ℓ

end Normed

/-! ### Hilbert-space Lax--Milgram identifications -/

section Complete

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  {a : V →L⋆[𝕜] V →L[𝕜] 𝕜}

open InnerProductSpace

/-- On a Hilbert space, the global minimizer of the quadratic energy of a nonnegative Hermitian form
with invertible Fréchet--Riesz operator is the Lax--Milgram solution {name}`solutionOfFunctional`.
-/
theorem isMinOn_quadraticEnergy_iff_eq_solutionOfFunctional (ha : ∀ u v, a u v = star (a v u))
    (hq : ∀ w, 0 ≤ re (a w w)) (hB : IsUnit (continuousLinearMapOfBilin a))
    (ℓ : StrongDual 𝕜 V) {u : V} :
    IsMinOn (a.quadraticEnergy ℓ) univ u ↔ u = solutionOfFunctional a hB ℓ := by
  rw [isMinOn_quadraticEnergy_iff ℓ ha hq]
  exact ⟨fun hu => eq_solutionOfFunctional a hB fun v => by rw [hu], fun hu => by
    rw [hu, apply_solutionOfFunctional]⟩

/-- For the forcing {lean}`fun v => ⟪h, j v⟫_𝕜`, the global minimizer of the quadratic energy of a
nonnegative Hermitian form is the {lean}`H`-forcing solution {lean}`formSolutionMap a hB j h`. -/
theorem isMinOn_quadraticEnergy_iff_eq_formSolutionMap (ha : ∀ u v, a u v = star (a v u))
    (hq : ∀ w, 0 ≤ re (a w w)) (hB : IsUnit (continuousLinearMapOfBilin a))
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] (j : V →L[𝕜] H) (h : H)
    {u : V} :
    IsMinOn (a.quadraticEnergy (toSesqForm j h)) univ u ↔ u = formSolutionMap a hB j h := by
  rw [formSolutionMap_apply]
  exact isMinOn_quadraticEnergy_iff_eq_solutionOfFunctional ha hq hB _

/-- Value of {lean}`a.quadraticEnergy ℓ` at the Lax--Milgram solution
{lean}`solutionOfFunctional a hB ℓ` (its global minimum value when {lean}`a` is Hermitian and
nonnegative). -/
@[simp]
theorem quadraticEnergy_solutionOfFunctional (a : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin a)) (ℓ : StrongDual 𝕜 V) :
    a.quadraticEnergy ℓ (solutionOfFunctional a hB ℓ) = -re (ℓ (solutionOfFunctional a hB ℓ)) := by
  rw [quadraticEnergy_apply, apply_solutionOfFunctional]
  ring

/-- Value of {lean}`a.quadraticEnergy ((innerSL 𝕜 h).comp j)` at {lean}`formSolutionMap a hB j h`,
stated in {tactic}`simp`-normal form for {lean}`toSesqForm j h` ({name}`toSesqForm_apply_coe`). -/
@[simp]
theorem quadraticEnergy_innerSL_comp_formSolutionMap (a : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin a))
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] (j : V →L[𝕜] H) (h : H) :
    a.quadraticEnergy ((innerSL 𝕜 h).comp j) (formSolutionMap a hB j h) =
      -re ⟪h, j (formSolutionMap a hB j h)⟫_𝕜 := by
  rw [quadraticEnergy_apply, apply_formSolutionMap]
  simp only [comp_apply, innerSL_apply_apply]
  ring

end Complete

end ContinuousLinearMap

namespace IsCoercive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- Over $`\mathbb{R}`, the global minimizer of the quadratic energy $`B u u - 2 \mathcal{l} u` of a
symmetric coercive bilinear form is the Lax--Milgram solution
{name}`IsCoercive.solutionOfFunctional`. -/
theorem isMinOn_quadraticEnergy_iff_eq_solutionOfFunctional (hB : IsCoercive B)
    (hsymm : ∀ u v, B u v = B v u) (ℓ : StrongDual ℝ V) {u : V} :
    IsMinOn (B.quadraticEnergy ℓ) univ u ↔ u = hB.solutionOfFunctional ℓ := by
  rw [hB.solutionOfFunctional_eq]
  exact ContinuousLinearMap.isMinOn_quadraticEnergy_iff_eq_solutionOfFunctional
    (fun u v => by rw [hsymm, star_trivial])
    (fun w => by rw [re_to_real]; exact hB.apply_self_nonneg w) _ ℓ

/-- Over $`\mathbb{R}`, {lean}`u` minimizes {lean}`B.quadraticEnergy ℓ` on {name}`univ` for
symmetric coercive {lean}`B` if and only if {lean}`u` equals the inverse Lax--Milgram operator
{lean}`hB.continuousLinearEquivOfBilin.symm` applied to the Fréchet--Riesz representative of
{lean}`ℓ`. -/
theorem isMinOn_quadraticEnergy_iff_eq_continuousLinearEquivOfBilin_symm (hB : IsCoercive B)
    (hsymm : ∀ u v, B u v = B v u) (ℓ : StrongDual ℝ V) {u : V} :
    IsMinOn (B.quadraticEnergy ℓ) univ u ↔
      u = hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm ℓ) := by
  rw [hB.isMinOn_quadraticEnergy_iff_eq_solutionOfFunctional hsymm ℓ,
    solutionOfFunctional_apply, solutionOfInner_def]

/-- Over $`\mathbb{R}`, for represented forcing {lean}`InnerProductSpace.toDual ℝ V F`, {lean}`u`
minimizes {lean}`B.quadraticEnergy (InnerProductSpace.toDual ℝ V F)` on {name}`univ` for symmetric
coercive {lean}`B` if and only if {lean}`u = hB.solutionOfInner F`. -/
theorem isMinOn_quadraticEnergy_toDual_iff_eq_solutionOfInner (hB : IsCoercive B)
    (hsymm : ∀ u v, B u v = B v u) (F : V) {u : V} :
    IsMinOn (B.quadraticEnergy (InnerProductSpace.toDual ℝ V F)) univ u ↔
      u = hB.solutionOfInner F := by
  rw [hB.isMinOn_quadraticEnergy_iff_eq_solutionOfFunctional hsymm, solutionOfFunctional_toDual]

/-- Value of {lean}`B.quadraticEnergy ℓ` at {lean}`hB.solutionOfFunctional ℓ` (its global minimum
value when {lean}`B` is symmetric). -/
@[simp]
theorem quadraticEnergy_solutionOfFunctional (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    B.quadraticEnergy ℓ (hB.solutionOfFunctional ℓ) = -ℓ (hB.solutionOfFunctional ℓ) := by
  rw [ContinuousLinearMap.quadraticEnergy_real_apply, hB.apply_solutionOfFunctional_eq]
  ring

/-- Value of {lean}`B.quadraticEnergy (InnerProductSpace.toDual ℝ V F)` at
{lean}`hB.solutionOfInner F` (its global minimum value when {lean}`B` is symmetric). -/
@[simp]
theorem quadraticEnergy_toDual_solutionOfInner (hB : IsCoercive B) (F : V) :
    B.quadraticEnergy (InnerProductSpace.toDual ℝ V F) (hB.solutionOfInner F) =
      -⟪F, hB.solutionOfInner F⟫_ℝ := by
  rw [← solutionOfFunctional_toDual, quadraticEnergy_solutionOfFunctional,
    solutionOfFunctional_toDual, InnerProductSpace.toDual_apply_apply]

end IsCoercive

end
