/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Coercive
import scripts.DocRoles

set_option doc.verso true

/-!
# Existence and uniqueness form of Lax--Milgram

Mathlib's Lax--Milgram theorem is packaged over $`\mathbb{R}` as
{name}`IsCoercive.continuousLinearEquivOfBilin`: a coercive continuous bilinear form
$`B` on $`V` induces a continuous linear equivalence from $`V` to itself sending
$`u` to the Riesz representative of the functional $`v \mapsto B u v`.

The variational formulation of coercive equations uses the corresponding solution API: given a
forcing functional $`\mathcal{l}`, there is a unique $`u` satisfying $`B u v = \mathcal{l} v` for
every test vector $`v`. This file records that existence/uniqueness form, both for forcing
represented by a vector $`F` ($`\ell = \langle F, \cdot \rangle`) and for an arbitrary continuous
linear functional, first for Mathlib's real {name}`IsCoercive` predicate and then over any
{name}`RCLike` scalar field $`\mathbb{k}` for bounded sesquilinear forms $`B` on $`V`
(conjugate-linear in the first argument, linear in the second) whose Fréchet--Riesz operator
$`\operatorname{continuousLinearMapOfBilin}(B)` is a unit (in particular, coercive forms satisfying
$`c \|u\|^2 \le \operatorname{re}(B(u, u))` for $`0 < c`, by
{forward}`InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive`, and real
{name}`IsCoercive` forms via {forward}`IsCoercive.isUnit_continuousLinearMapOfBilin`).

Parameterizing the constructions by the proposition
$`\operatorname{IsUnit}(\operatorname{continuousLinearMapOfBilin}(B))` keeps them independent of any
coercivity constant and provides a single canonical forcing API shared by both real variational
spectral/semigroup theory and complex/real closed-form representation:
* {forward}`InnerProductSpace.continuousLinearEquivOfBilin`: the Lax--Milgram equivalence
  from $`V` to itself, whose inverse has operator norm at most $`c^{-1}` whenever
  $`c \|u\| \le \|\operatorname{continuousLinearMapOfBilin}(B)(u)\|`;
* {forward}`InnerProductSpace.solutionOfFunctional`: the conjugate-linear dual-forcing solution map
  from $`\operatorname{StrongDual}(\mathbb{k}, V)` to $`V` of norm at most $`c^{-1}` solving
  $`B u v = \mathcal{l} v`;
* {forward}`InnerProductSpace.formSolutionMap` and
  {forward}`InnerProductSpace.formSolutionOperator`: for a continuous linear map $`j` from $`V` into
  a seminormed inner-product space $`H`, the $`\mathbb{k}`-linear $`H`-forcing map from $`H` to $`V`
  solving $`B(u, v) = \langle h, j(v) \rangle_{\mathbb{k}}`, which has dense range on a Hilbert
  space $`H` whenever $`j` is injective, and the induced bounded operator
  $`j \circ \operatorname{formSolutionMap}` from $`H` to $`H`, which is compact when $`j` is
  compact, symmetric (and self-adjoint when $`H` is a Hilbert space) when $`B` is Hermitian, has
  nonnegative real quadratic form when $`0 \le \operatorname{re}(B(u, u))` (so $`1 + S` is a unit on
  a Hilbert space $`H`), has dense range on a Hilbert space $`H` whenever $`j` is injective with
  dense range, and under diagonal nondegeneracy $`\forall u,\ B(u, u) = 0 \to u = 0` has kernel
  $`(\operatorname{range}(j))^{\perp}`, is nonzero when $`j \ne 0` and injective when $`j` has dense
  range (on normed $`H`), and has dense range on a Hilbert space $`H`.

At $`\mathbb{k} = \mathbb{R}`, {forward}`IsCoercive.isUnit_continuousLinearMapOfBilin`,
{forward}`IsCoercive.eq_zero_of_apply_self_eq_zero`,
{forward}`IsCoercive.continuousLinearEquivOfBilin_eq`, and
{forward}`IsCoercive.solutionOfFunctional_eq` bridge Mathlib's real {name}`IsCoercive` API with the
{name}`RCLike` constructions.

## Main declarations

* {forward}`TauCeti.isCoercive_innerSL`: the inner product of a real inner product space is
  coercive, so that the variational theory applies to
  $`\langle u, v \rangle_V = \kappa \langle J(u), J(v) \rangle`.
* {forward}`IsCoercive.solutionOfInner`, {forward}`IsCoercive.solutionOfFunctional`: real
  Lax--Milgram solution maps and uniqueness theorems.
* {forward}`InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive` and
  {forward}`InnerProductSpace.mul_norm_le_norm_continuousLinearMapOfBilin`: coercivity yields
  invertibility and a lower norm bound for $`\operatorname{continuousLinearMapOfBilin}(B)`.
* {forward}`InnerProductSpace.continuousLinearEquivOfBilin`: the {name}`RCLike` Lax--Milgram
  equivalence for an invertible sesquilinear form.
* {forward}`InnerProductSpace.solutionOfFunctional`: conjugate-linear dual-forcing solution map over
  {name}`RCLike` scalars, with norm bound $`c^{-1}` under a lower norm bound
  $`c \|u\| \le \|B^\sharp(u)\|`.
* {forward}`InnerProductSpace.formSolutionMap` and
  {forward}`InnerProductSpace.formSolutionOperator`: canonical $`\mathbb{k}`-linear $`H`-forcing
  solution map and induced operator on $`H`, with norm bounds, compactness under compact $`j`,
  Hermitian symmetry, nonnegativity of the real part of its quadratic form (positivity for Hermitian
  forms), kernel characterization $`(\operatorname{range}(j))^{\perp}`, nonvanishing and injectivity
  on normed $`H`, and self-adjointness, dense range, and invertibility of $`1 + S` on a Hilbert
  space $`H`, where the solution map factors as $`(B^\sharp)^{-1} \circ j^\dagger`
  ({forward}`InnerProductSpace.formSolutionMap_eq_comp_adjoint`).

## References

* P. D. Lax and A. N. Milgram, _Parabolic equations_, Contributions to the Theory of Partial
  Differential Equations, Annals of Mathematics Studies *33* (1954), 167--190.
* T. Kato, _Perturbation Theory for Linear Operators_, Springer (1995), Chapter VI, §2.1.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace IsCoercive

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
variable {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- A coercive form has nonnegative diagonal. -/
theorem apply_self_nonneg (hB : IsCoercive B) (v : V) : 0 ≤ B v v :=
  let ⟨C, hC, hle⟩ := hB
  (by positivity : 0 ≤ C * ‖v‖ * ‖v‖).trans (hle v)

end Seminormed

end IsCoercive

namespace TauCeti

/-- The inner product of a real inner product space is a coercive bilinear form, with constant $`1`.
With $`B = \operatorname{innerSL}(\mathbb{R})` on {lean}`V`, the variational problem
$`B(u, v) = \kappa \langle J(u), J(v) \rangle` is the eigenvalue problem of the form
$`\langle u, v \rangle_V - \langle J(u), J(v) \rangle_H` with eigenvalue $`\kappa - 1`. -/
theorem isCoercive_innerSL {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsCoercive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) :=
  ⟨1, one_pos, fun u ↦ by rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_mul_norm]⟩

end TauCeti

namespace IsCoercive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The solution supplied by Lax--Milgram for a represented forcing functional.

For $`F : V`, {lean}`solutionOfInner hB F` is the unique vector $`u` satisfying
$`B(u, v) = \langle F, v \rangle` for every $`v`. -/
def solutionOfInner (hB : IsCoercive B) (F : V) : V :=
  hB.continuousLinearEquivOfBilin.symm F

/-- The represented-forcing solution is the inverse Lax--Milgram operator. -/
theorem solutionOfInner_def (hB : IsCoercive B) (F : V) :
    solutionOfInner hB F = hB.continuousLinearEquivOfBilin.symm F :=
  (rfl)

/-- Applying the Lax--Milgram equivalence to the represented-forcing solution returns the
forcing vector. -/
@[simp]
theorem continuousLinearEquivOfBilin_solutionOfInner (hB : IsCoercive B) (F : V) :
    hB.continuousLinearEquivOfBilin (solutionOfInner hB F) = F := by
  simp [solutionOfInner_def]

/-- Solving against the forcing represented by a Lax--Milgram image recovers the original
vector. -/
@[simp]
theorem solutionOfInner_continuousLinearEquivOfBilin (hB : IsCoercive B) (u : V) :
    solutionOfInner hB (hB.continuousLinearEquivOfBilin u) = u := by
  simp [solutionOfInner_def]

/-- The Lax--Milgram solution satisfies the variational equation. -/
@[simp]
theorem apply_solutionOfInner_eq_inner (hB : IsCoercive B) (F v : V) :
    B (solutionOfInner hB F) v = ⟪F, v⟫_ℝ := by
  rw [← hB.continuousLinearEquivOfBilin_apply, continuousLinearEquivOfBilin_solutionOfInner]

/-- A vector satisfying the represented variational equation is the Lax--Milgram solution. -/
theorem eq_solutionOfInner (hB : IsCoercive B) {F u : V} (hu : ∀ v : V, B u v = ⟪F, v⟫_ℝ) :
    u = solutionOfInner hB F := by
  rw [solutionOfInner_def, ContinuousLinearEquiv.eq_symm_apply]
  exact (hB.unique_continuousLinearEquivOfBilin fun v => (hu v).symm).symm

/-- Lax--Milgram as an existence-and-uniqueness theorem for represented functionals.

If {lean}`B` is coercive, then for every $`F : V` there is a unique $`u` such that
$`B(u, v) = \langle F, v \rangle` for all test vectors $`v`. -/
theorem existsUnique_forall_eq_inner (hB : IsCoercive B) (F : V) :
    ∃! u : V, ∀ v : V, B u v = ⟪F, v⟫_ℝ :=
  ⟨solutionOfInner hB F, apply_solutionOfInner_eq_inner hB F,
    fun _ hu => eq_solutionOfInner hB hu⟩

/-- Lax--Milgram as an existence theorem for represented functionals. -/
theorem exists_forall_eq_inner (hB : IsCoercive B) (F : V) :
    ∃ u : V, ∀ v : V, B u v = ⟪F, v⟫_ℝ :=
  (existsUnique_forall_eq_inner hB F).exists

/-- The Lax--Milgram solution map on continuous linear functionals, as a continuous linear map.

It sends $`\mathcal{l}` to the unique vector $`u` satisfying $`B u v = \mathcal{l} v` for every
$`v`: this is {name}`solutionOfInner` applied to the Fréchet--Riesz representative of
$`\mathcal{l}`. -/
def solutionOfFunctional (hB : IsCoercive B) : StrongDual ℝ V →L[ℝ] V :=
  hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The functional solution is obtained by solving against the Fréchet--Riesz representative. -/
theorem solutionOfFunctional_apply (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    solutionOfFunctional hB ℓ =
      solutionOfInner hB ((InnerProductSpace.toDual ℝ V).symm ℓ) :=
  (rfl)

/-- For represented functionals, the functional solution agrees with {name}`solutionOfInner`. -/
@[simp]
theorem solutionOfFunctional_toDual (hB : IsCoercive B) (F : V) :
    solutionOfFunctional hB ((InnerProductSpace.toDual ℝ V) F) = solutionOfInner hB F := by
  simp [solutionOfFunctional_apply]

/-- The Lax--Milgram solution for a continuous linear functional satisfies the variational
equation. -/
@[simp]
theorem apply_solutionOfFunctional_eq (hB : IsCoercive B) (ℓ : StrongDual ℝ V) (v : V) :
    B (solutionOfFunctional hB ℓ) v = ℓ v := by
  rw [solutionOfFunctional_apply, apply_solutionOfInner_eq_inner,
    InnerProductSpace.toDual_symm_apply]

/-- A vector satisfying the variational equation for a continuous linear functional is the
Lax--Milgram solution for that functional. -/
theorem eq_solutionOfFunctional (hB : IsCoercive B) {ℓ : StrongDual ℝ V} {u : V}
    (hu : ∀ v : V, B u v = ℓ v) :
    u = solutionOfFunctional hB ℓ := by
  rw [solutionOfFunctional_apply]
  exact eq_solutionOfInner hB fun v => by rw [hu, InnerProductSpace.toDual_symm_apply]

/-- Lax--Milgram as an existence-and-uniqueness theorem for arbitrary continuous linear
functionals. -/
theorem existsUnique_forall_eq (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    ∃! u : V, ∀ v : V, B u v = ℓ v :=
  ⟨solutionOfFunctional hB ℓ, apply_solutionOfFunctional_eq hB ℓ,
    fun _ hu => eq_solutionOfFunctional hB hu⟩

/-- Lax--Milgram as an existence theorem for arbitrary continuous linear functionals. -/
theorem exists_forall_eq (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    ∃ u : V, ∀ v : V, B u v = ℓ v :=
  (existsUnique_forall_eq hB ℓ).exists

end IsCoercive

/-! ### Sesquilinear Lax--Milgram over {name}`RCLike` scalars -/

namespace InnerProductSpace

section SeminormedSesq

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A sesquilinear form whose diagonal real part dominates $`c \cdot \|u\|^2` ($`0 \le c`) has
nonnegative diagonal real part. -/
theorem re_apply_self_nonneg_of_coercive (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (B u u)) (u : V) :
    0 ≤ RCLike.re (B u u) :=
  (mul_nonneg hc (sq_nonneg ‖u‖)).trans (hB u)

end SeminormedSesq

section NormedSesq

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A vector where the diagonal real part of a coercive sesquilinear form ($`0 < c`) is
nonpositive is zero. -/
theorem eq_zero_of_re_apply_self_nonpos_of_coercive (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) {c : ℝ} (hc : 0 < c)
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (B u u)) {u : V} (hu : RCLike.re (B u u) ≤ 0) :
    u = 0 :=
  norm_eq_zero.mp <| (pow_eq_zero_iff two_ne_zero).mp <|
    le_antisymm (nonpos_of_mul_nonpos_right ((hB u).trans hu) hc) (sq_nonneg _)

end NormedSesq

section Complete

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

/-- A coercive lower bound on $`\operatorname{re}(B(u, u))` bounds the Fréchet--Riesz operator of
{lean}`B` below by $`c \cdot \|u\|`. -/
theorem mul_norm_le_norm_continuousLinearMapOfBilin (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) {c : ℝ}
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (B u u)) (u : V) :
    c * ‖u‖ ≤ ‖continuousLinearMapOfBilin B u‖ :=
  ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive (continuousLinearMapOfBilin B)
    (fun z => by simpa only [continuousLinearMapOfBilin_apply] using hB z) u

/-- *Sesquilinear Lax--Milgram invertibility.* For a bounded sesquilinear form {lean}`B` on a
Hilbert space with $`c \|u\|^2 \le \operatorname{re}(B(u, u))` ($`0 < c`), the Fréchet--Riesz
operator {lean}`continuousLinearMapOfBilin B` is a unit. -/
theorem isUnit_continuousLinearMapOfBilin_of_coercive (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) {c : ℝ}
    (hc : 0 < c) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (B u u)) :
    IsUnit (continuousLinearMapOfBilin B) :=
  ContinuousLinearMap.isUnit_of_coercive (continuousLinearMapOfBilin B) hc
    fun z => by simpa only [continuousLinearMapOfBilin_apply] using hB z

/-- *The sesquilinear Lax--Milgram equivalence* over an {name}`RCLike` field {lean}`𝕜`: an
invertible Fréchet--Riesz operator {lean}`continuousLinearMapOfBilin B` upgrades to a continuous
{lean}`𝕜`-linear equivalence {lean}`V ≃L[𝕜] V`. Because {lean}`hB` is a proposition, the equivalence
depends only on {lean}`B`. -/
def continuousLinearEquivOfBilin (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) : V ≃L[𝕜] V :=
  ContinuousLinearEquiv.ofUnit hB.unit

/-- The underlying continuous linear map of {name}`continuousLinearEquivOfBilin` is
{lean}`continuousLinearMapOfBilin B`. -/
@[simp]
theorem toContinuousLinearMap_continuousLinearEquivOfBilin (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) :
    (continuousLinearEquivOfBilin B hB : V →L[𝕜] V) = continuousLinearMapOfBilin B :=
  (rfl)

/-- Pairing {lean}`continuousLinearEquivOfBilin B hB u` against {lean}`v` evaluates {lean}`B u v`.
-/
@[simp]
theorem continuousLinearEquivOfBilin_apply (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (u v : V) :
    ⟪continuousLinearEquivOfBilin B hB u, v⟫_𝕜 = B u v :=
  continuousLinearMapOfBilin_apply B u v

/-- The inverse of the Lax--Milgram equivalence solves
$`B(u, v) = \langle f, v \rangle_{\mathbb{k}}`. -/
@[simp]
theorem apply_continuousLinearEquivOfBilin_symm (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (f v : V) :
    B ((continuousLinearEquivOfBilin B hB).symm f) v = ⟪f, v⟫_𝕜 := by
  rw [← continuousLinearEquivOfBilin_apply B hB, ContinuousLinearEquiv.apply_symm_apply]

/-- Uniqueness of the solution of $`B(u, v) = \langle f, v \rangle_{\mathbb{k}}`. -/
theorem eq_continuousLinearEquivOfBilin_symm (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {f u : V}
    (hu : ∀ v : V, B u v = ⟪f, v⟫_𝕜) :
    u = (continuousLinearEquivOfBilin B hB).symm f := by
  rw [ContinuousLinearEquiv.eq_symm_apply]
  exact ext_inner_right 𝕜 fun v => by rw [continuousLinearEquivOfBilin_apply, hu v]

/-- Pointwise norm bound $`\|e^{-1}(f)\| \le c^{-1} \|f\|` on the inverse equivalence from a lower
norm bound $`c \|u\| \le \|\operatorname{continuousLinearMapOfBilin}(B)(u)\|`. -/
theorem norm_continuousLinearEquivOfBilin_symm_apply_le (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u, c * ‖u‖ ≤ ‖continuousLinearMapOfBilin B u‖) (f : V) :
    ‖(continuousLinearEquivOfBilin B hB).symm f‖ ≤ c⁻¹ * ‖f‖ := by
  rw [le_inv_mul_iff₀ hc]
  have h := hle ((continuousLinearEquivOfBilin B hB).symm f)
  rwa [← toContinuousLinearMap_continuousLinearEquivOfBilin B hB,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h

/-- Operator-norm bound $`\|e^{-1}\| \le c^{-1}` (with $`e^{-1}` viewed as a continuous linear map
on $`V`) from a lower norm bound on {lean}`continuousLinearMapOfBilin B`. -/
theorem norm_continuousLinearEquivOfBilin_symm_le (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u, c * ‖u‖ ≤ ‖continuousLinearMapOfBilin B u‖) :
    ‖((continuousLinearEquivOfBilin B hB).symm : V →L[𝕜] V)‖ ≤ c⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
    (norm_continuousLinearEquivOfBilin_symm_apply_le B hB hc hle)

/-- *The sesquilinear dual-forcing solution map.* For an invertible bounded sesquilinear form
{lean}`B` (conjugate-linear in the first slot, linear in the second),
{lean}`solutionOfFunctional B hB` is the continuous conjugate-linear map
{lean}`StrongDual 𝕜 V →L⋆[𝕜] V` sending $`\mathcal{l}` to the unique $`u` with
$`\forall v,\ B(u, v) = \ell(v)`.
-/
def solutionOfFunctional (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) : StrongDual 𝕜 V →L⋆[𝕜] V :=
  ((continuousLinearEquivOfBilin B hB).symm : V →L[𝕜] V).comp
    ((toDual 𝕜 V).symm : StrongDual 𝕜 V →L⋆[𝕜] V)

/-- {name}`solutionOfFunctional` applies the inverse Lax--Milgram equivalence to the Fréchet--Riesz
representative of {lean}`ℓ`. -/
theorem solutionOfFunctional_apply (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (ℓ : StrongDual 𝕜 V) :
    solutionOfFunctional B hB ℓ =
      (continuousLinearEquivOfBilin B hB).symm ((toDual 𝕜 V).symm ℓ) :=
  (rfl)

/-- On {lean}`toDual 𝕜 V f`, {name}`solutionOfFunctional` agrees with the inverse Lax--Milgram
equivalence. -/
@[simp]
theorem solutionOfFunctional_toDual (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (f : V) :
    solutionOfFunctional B hB (toDual 𝕜 V f) =
      (continuousLinearEquivOfBilin B hB).symm f := by
  simp [solutionOfFunctional_apply]

/-- Applying {lean}`B` to {lean}`solutionOfFunctional B hB ℓ` recovers the forcing functional
{lean}`ℓ`. -/
@[simp]
theorem apply_solutionOfFunctional (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (ℓ : StrongDual 𝕜 V) :
    B (solutionOfFunctional B hB ℓ) = ℓ := by
  ext v
  rw [solutionOfFunctional_apply, apply_continuousLinearEquivOfBilin_symm, toDual_symm_apply]

/-- *Variational equation of {name}`solutionOfFunctional`.* -/
theorem apply_solutionOfFunctional_eq (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (ℓ : StrongDual 𝕜 V) (v : V) :
    B (solutionOfFunctional B hB ℓ) v = ℓ v := by
  rw [apply_solutionOfFunctional]

/-- Uniqueness of the solution of $`B u v = \mathcal{l} v` for a continuous linear functional
{lean}`ℓ`. -/
theorem eq_solutionOfFunctional (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {ℓ : StrongDual 𝕜 V} {u : V}
    (hu : ∀ v : V, B u v = ℓ v) :
    u = solutionOfFunctional B hB ℓ := by
  rw [solutionOfFunctional_apply]
  exact eq_continuousLinearEquivOfBilin_symm B hB fun v => by rw [hu v, toDual_symm_apply]

/-- Solving against the functional {lean}`B u` recovers {lean}`u`. -/
@[simp]
theorem solutionOfFunctional_bilin (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (u : V) :
    solutionOfFunctional B hB (B u) = u :=
  (eq_solutionOfFunctional B hB fun _ => rfl).symm

/-- *Sesquilinear Lax--Milgram existence and uniqueness* for arbitrary continuous linear
functionals over {name}`RCLike` scalars. -/
theorem existsUnique_forall_apply_eq (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (ℓ : StrongDual 𝕜 V) :
    ∃! u : V, ∀ v : V, B u v = ℓ v :=
  ⟨solutionOfFunctional B hB ℓ, apply_solutionOfFunctional_eq B hB ℓ,
    fun _ hu => eq_solutionOfFunctional B hB hu⟩

/-- Pointwise norm bound {lean}`‖solutionOfFunctional B hB ℓ‖ ≤ c⁻¹ * ‖ℓ‖`. -/
theorem norm_solutionOfFunctional_apply_le (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u, c * ‖u‖ ≤ ‖continuousLinearMapOfBilin B u‖) (ℓ : StrongDual 𝕜 V) :
    ‖solutionOfFunctional B hB ℓ‖ ≤ c⁻¹ * ‖ℓ‖ := by
  calc
    ‖solutionOfFunctional B hB ℓ‖
        ≤ c⁻¹ * ‖(toDual 𝕜 V).symm ℓ‖ :=
          norm_continuousLinearEquivOfBilin_symm_apply_le B hB hc hle _
    _ = c⁻¹ * ‖ℓ‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Operator-norm bound {lean}`‖solutionOfFunctional B hB‖ ≤ c⁻¹`. -/
theorem norm_solutionOfFunctional_le (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u, c * ‖u‖ ≤ ‖continuousLinearMapOfBilin B u‖) :
    ‖solutionOfFunctional B hB‖ ≤ c⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
    (norm_solutionOfFunctional_apply_le B hB hc hle)

/-! #### $`H`-forcing solution map and solution operator -/

section Forcing

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- *The {lean}`H`-forcing Lax--Milgram solution map* along {lean}`j : V →L[𝕜] H`: the
{lean}`𝕜`-linear continuous map {lean}`H →L[𝕜] V` sending $`h` to the unique $`u : V` with
$`\forall v,\ B(u, v) = \langle h, j(v) \rangle_{\mathbb{k}}`. Both {name}`solutionOfFunctional` and
$`\operatorname{toSesqForm}(j)` are conjugate-linear, so their composite is {lean}`𝕜`-linear. -/
def formSolutionMap (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hB : IsUnit (continuousLinearMapOfBilin B))
    (j : V →L[𝕜] H) : H →L[𝕜] V :=
  (solutionOfFunctional B hB).comp (ContinuousLinearMap.toSesqForm j)

/-- {name}`formSolutionMap` evaluates {name}`solutionOfFunctional` on {lean}`fun v ↦ ⟪h, j v⟫_𝕜`. -/
theorem formSolutionMap_apply (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hB : IsUnit (continuousLinearMapOfBilin B))
    (j : V →L[𝕜] H) (h : H) :
    formSolutionMap B hB j h = solutionOfFunctional B hB (ContinuousLinearMap.toSesqForm j h) :=
  (rfl)

/-- *The variational equation solved by {name}`formSolutionMap`.* -/
@[simp]
theorem apply_formSolutionMap (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hB : IsUnit (continuousLinearMapOfBilin B))
    (j : V →L[𝕜] H) (h : H) (v : V) :
    B (formSolutionMap B hB j h) v = ⟪h, j v⟫_𝕜 := by
  simp only [formSolutionMap_apply, apply_solutionOfFunctional,
    ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Uniqueness of the solution of $`B(u, v) = \langle h, j(v) \rangle_{\mathbb{k}}`. -/
theorem eq_formSolutionMap (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hB : IsUnit (continuousLinearMapOfBilin B))
    (j : V →L[𝕜] H) {h : H} {u : V} (hu : ∀ v : V, B u v = ⟪h, j v⟫_𝕜) :
    u = formSolutionMap B hB j h := by
  rw [formSolutionMap_apply]
  apply eq_solutionOfFunctional B hB
  simpa only [ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply] using hu

/-- Pointwise norm bound {lean}`‖formSolutionMap B hB j h‖ ≤ c⁻¹ * ‖j‖ * ‖h‖`. -/
theorem norm_formSolutionMap_apply_le (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u, c * ‖u‖ ≤ ‖continuousLinearMapOfBilin B u‖) (j : V →L[𝕜] H) (h : H) :
    ‖formSolutionMap B hB j h‖ ≤ c⁻¹ * ‖j‖ * ‖h‖ := by
  calc
    ‖formSolutionMap B hB j h‖
        ≤ c⁻¹ * ‖ContinuousLinearMap.toSesqForm j h‖ :=
          norm_solutionOfFunctional_apply_le B hB hc hle _
    _ ≤ c⁻¹ * (‖j‖ * ‖h‖) := by
          gcongr
          exact ContinuousLinearMap.toSesqForm_apply_norm_le
    _ = c⁻¹ * ‖j‖ * ‖h‖ := by ring

/-- Operator-norm bound {lean}`‖formSolutionMap B hB j‖ ≤ c⁻¹ * ‖j‖`. -/
theorem norm_formSolutionMap_le (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u, c * ‖u‖ ≤ ‖continuousLinearMapOfBilin B u‖) (j : V →L[𝕜] H) :
    ‖formSolutionMap B hB j‖ ≤ c⁻¹ * ‖j‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_formSolutionMap_apply_le B hB hc hle j)

/-- *The {lean}`H`-forcing solution operator* $`j \circ \operatorname{formSolutionMap}` from $`H` to
$`H`, sending $`h` to $`j(u)` where $`u` solves $`B(u, v) = \langle h, j(v) \rangle_{\mathbb{k}}`.
-/
def formSolutionOperator (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hB : IsUnit (continuousLinearMapOfBilin B))
    (j : V →L[𝕜] H) : H →L[𝕜] H :=
  j.comp (formSolutionMap B hB j)

/-- {name}`formSolutionOperator` applies {lean}`j` to {name}`formSolutionMap`. -/
theorem formSolutionOperator_apply (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (j : V →L[𝕜] H) (h : H) :
    formSolutionOperator B hB j h = j (formSolutionMap B hB j h) :=
  (rfl)

/-- {name}`formSolutionOperator` factors as {lean}`j ∘L formSolutionMap B hB j`. -/
theorem formSolutionOperator_eq_comp (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (j : V →L[𝕜] H) :
    formSolutionOperator B hB j = j.comp (formSolutionMap B hB j) :=
  (rfl)

/-- Operator-norm bound {lean}`‖formSolutionOperator B hB j‖ ≤ c⁻¹ * ‖j‖ ^ 2`. -/
theorem norm_formSolutionOperator_le (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u, c * ‖u‖ ≤ ‖continuousLinearMapOfBilin B u‖) (j : V →L[𝕜] H) :
    ‖formSolutionOperator B hB j‖ ≤ c⁻¹ * ‖j‖ ^ 2 := by
  calc
    ‖formSolutionOperator B hB j‖
        ≤ ‖j‖ * ‖formSolutionMap B hB j‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖j‖ * (c⁻¹ * ‖j‖) := by
          gcongr
          exact norm_formSolutionMap_le B hB hc hle j
    _ = c⁻¹ * ‖j‖ ^ 2 := by ring

/-- When {lean}`j : V →L[𝕜] H` is a compact operator, {lean}`formSolutionOperator B hB j` is
compact. -/
theorem isCompactOperator_formSolutionOperator (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {j : V →L[𝕜] H} (hj : IsCompactOperator j) :
    IsCompactOperator (formSolutionOperator B hB j) := by
  rw [formSolutionOperator_eq_comp]
  exact hj.comp_clm _

/-- The quadratic form of {name}`formSolutionOperator` equals the energy of the variational
solution. -/
theorem inner_formSolutionOperator_self (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (j : V →L[𝕜] H) (h : H) :
    ⟪h, formSolutionOperator B hB j h⟫_𝕜 =
      B (formSolutionMap B hB j h) (formSolutionMap B hB j h) :=
  (apply_formSolutionMap B hB j h _).symm

/-- The real part of {lean}`⟪h, formSolutionOperator B hB j h⟫_𝕜` is nonnegative whenever
$`0 \le \operatorname{re}(B(u, u))` for all $`u`. -/
theorem re_inner_formSolutionOperator_self_nonneg (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (hpos : ∀ u, 0 ≤ RCLike.re (B u u))
    (j : V →L[𝕜] H) (h : H) :
    0 ≤ RCLike.re ⟪h, formSolutionOperator B hB j h⟫_𝕜 := by
  rw [inner_formSolutionOperator_self]
  exact hpos _

/-- If {lean}`B` is Hermitian ($`B(u, v) = \operatorname{star}(B(v, u))`), the solution operator on
{lean}`H` is symmetric. -/
theorem isSymmetric_formSolutionOperator (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (j : V →L[𝕜] H)
    (hHermitian : ∀ u v : V, B u v = star (B v u)) :
    LinearMap.IsSymmetric (formSolutionOperator B hB j : H →ₗ[𝕜] H) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, formSolutionOperator_apply]
  calc
    ⟪j (formSolutionMap B hB j x), y⟫_𝕜
        = star ⟪y, j (formSolutionMap B hB j x)⟫_𝕜 := (inner_conj_symm _ _).symm
    _ = star (B (formSolutionMap B hB j y) (formSolutionMap B hB j x)) := by
          rw [apply_formSolutionMap]
    _ = B (formSolutionMap B hB j x) (formSolutionMap B hB j y) :=
          (hHermitian _ _).symm
    _ = ⟪x, j (formSolutionMap B hB j y)⟫_𝕜 := apply_formSolutionMap B hB j x _

/-- When {lean}`B` has no nonzero isotropic vectors ($`B u u = 0 \to u = 0`), the quadratic form of
{name}`formSolutionOperator` vanishes at {lean}`h` if and only if {name}`formSolutionOperator` kills
{lean}`h`. -/
theorem inner_formSolutionOperator_self_eq_zero_iff (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (hdef : ∀ u, B u u = 0 → u = 0)
    (j : V →L[𝕜] H) (h : H) :
    ⟪h, formSolutionOperator B hB j h⟫_𝕜 = 0 ↔ formSolutionOperator B hB j h = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, inner_zero_right]⟩
  rw [inner_formSolutionOperator_self] at h0
  rw [formSolutionOperator_apply, hdef _ h0, map_zero]

/-- When {lean}`B` has no nonzero isotropic vectors ($`B u u = 0 \to u = 0`), the solution operator
kills precisely the vectors orthogonal to the range of {lean}`j`. -/
theorem formSolutionOperator_apply_eq_zero_iff (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (hdef : ∀ u, B u u = 0 → u = 0)
    (j : V →L[𝕜] H) (h : H) :
    formSolutionOperator B hB j h = 0 ↔ ∀ v : V, ⟪h, j v⟫_𝕜 = 0 := by
  constructor
  · intro hzero v
    have hself : B (formSolutionMap B hB j h) (formSolutionMap B hB j h) = 0 := by
      rw [← inner_formSolutionOperator_self, hzero, inner_zero_right]
    rw [← apply_formSolutionMap B hB j h v, hdef _ hself, map_zero, zero_apply]
  · intro horth
    have hsol : (0 : V) = formSolutionMap B hB j h :=
      eq_formSolutionMap B hB j fun v => by rw [horth v, map_zero, zero_apply]
    rw [formSolutionOperator_apply, ← hsol, map_zero]

end Forcing

section NormedTarget

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The solution operator is nonzero whenever $`j \ne 0` and {lean}`B` has no nonzero isotropic
vectors. -/
theorem formSolutionOperator_ne_zero (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (hdef : ∀ u, B u u = 0 → u = 0)
    {j : V →L[𝕜] H} (hj : j ≠ 0) :
    formSolutionOperator B hB j ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w : V, j w ≠ 0 := by
    simpa only [zero_apply] using DFunLike.ne_iff.mp hj
  intro hzero
  have hjw : formSolutionOperator B hB j (j w) = 0 := by rw [hzero, zero_apply]
  exact hw (inner_self_eq_zero.mp
    ((formSolutionOperator_apply_eq_zero_iff B hB hdef j (j w)).mp hjw w))

/-- *The kernel of the solution operator* is the orthogonal complement of the range of {lean}`j`
when {lean}`B` has no nonzero isotropic vectors. -/
theorem ker_formSolutionOperator (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (hdef : ∀ u, B u u = 0 → u = 0)
    (j : V →L[𝕜] H) :
    LinearMap.ker (formSolutionOperator B hB j : H →ₗ[𝕜] H) =
      (LinearMap.range (j : V →ₗ[𝕜] H))ᗮ := by
  ext h
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    formSolutionOperator_apply_eq_zero_iff B hB hdef j h, Submodule.mem_orthogonal]
  constructor
  · rintro hh - ⟨v, rfl⟩
    exact inner_eq_zero_symm.mp (hh v)
  · intro hh v
    exact inner_eq_zero_symm.mp (hh (j v) ⟨v, rfl⟩)

/-- When {lean}`j` has dense range and {lean}`B` has no nonzero isotropic vectors,
{name}`formSolutionOperator` is injective. -/
theorem formSolutionOperator_injective (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (hdef : ∀ u, B u u = 0 → u = 0)
    {j : V →L[𝕜] H} (hdense : DenseRange j) :
    Function.Injective (formSolutionOperator B hB j) := by
  intro h₁ h₂ hh
  have hsub : formSolutionOperator B hB j (h₁ - h₂) = 0 := by rw [map_sub, hh, sub_self]
  exact sub_eq_zero.mp (hdense.eq_zero_of_inner_left 𝕜
    ((formSolutionOperator_apply_eq_zero_iff B hB hdef j (h₁ - h₂)).mp hsub))

/-- On a Hilbert space {lean}`H`, {name}`formSolutionOperator` has dense range whenever {lean}`j`
has dense range and {lean}`B` has no nonzero isotropic vectors. -/
theorem denseRange_formSolutionOperator [CompleteSpace H] (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (hdef : ∀ u, B u u = 0 → u = 0)
    {j : V →L[𝕜] H} (hdense : DenseRange j) :
    DenseRange (formSolutionOperator B hB j) := by
  rw [DenseRange, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro h hh
  have h0 : ⟪h, formSolutionOperator B hB j h⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ h) hh
  exact formSolutionOperator_injective B hB hdef hdense <|
    ((inner_formSolutionOperator_self_eq_zero_iff B hB hdef j h).mp h0).trans (map_zero _).symm

/-- On a Hilbert space {lean}`H`, the solution map is the inverse Lax--Milgram equivalence applied
to the adjoint of {lean}`j`:
$`\operatorname{formSolutionMap}(B, hB, j) = (B^\sharp)^{-1} \circ j^\dagger`. -/
theorem formSolutionMap_eq_comp_adjoint [CompleteSpace H] (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (j : V →L[𝕜] H) :
    formSolutionMap B hB j =
      ((continuousLinearEquivOfBilin B hB).symm : V →L[𝕜] V).comp j.adjoint :=
  ContinuousLinearMap.ext fun h =>
    (eq_formSolutionMap B hB j fun v => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        apply_continuousLinearEquivOfBilin_symm, ContinuousLinearMap.adjoint_inner_left]).symm

/-- On a Hilbert space {lean}`H`, the solution map {lean}`formSolutionMap B hB j : H →L[𝕜] V` has
dense range whenever {lean}`j` is injective, without requiring dense range of {lean}`j` or
Hermiticity of {lean}`B`. -/
theorem denseRange_formSolutionMap [CompleteSpace H] (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {j : V →L[𝕜] H} (hj : Function.Injective j) :
    DenseRange (formSolutionMap B hB j) := by
  -- The orthogonal complement of the range of `j†` is the kernel of `j`.
  have hadj : DenseRange j.adjoint :=
    ContinuousLinearMap.adjoint_injective_iff_denseRange.1 <| by
      rwa [ContinuousLinearMap.adjoint_adjoint]
  let e := continuousLinearEquivOfBilin B hB
  rw [formSolutionMap_eq_comp_adjoint, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
  exact e.symm.surjective.denseRange.comp hadj e.symm.continuous

/-- On a Hilbert space {lean}`H`, {name}`formSolutionOperator` has dense range whenever {lean}`j` is
injective with dense range, without requiring diagonal nondegeneracy or Hermiticity of {lean}`B`. -/
theorem denseRange_formSolutionOperator_of_injective [CompleteSpace H] (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) {j : V →L[𝕜] H}
    (hj : Function.Injective j) (hdense : DenseRange j) :
    DenseRange (formSolutionOperator B hB j) :=
  hdense.comp (denseRange_formSolutionMap B hB hj) j.continuous

/-- On a complete Hilbert space {lean}`H`, the solution operator of an invertible Hermitian form is
bounded self-adjoint. -/
theorem isSelfAdjoint_formSolutionOperator [CompleteSpace H] (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (j : V →L[𝕜] H)
    (hHermitian : ∀ u v : V, B u v = star (B v u)) :
    IsSelfAdjoint (formSolutionOperator B hB j) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_formSolutionOperator B hB j hHermitian)

/-- The solution operator of a Hermitian form with nonnegative diagonal real part,
$`0 \le \operatorname{re}(B(u, u))`, is a positive operator: it is symmetric and
$`0 \le \operatorname{re}\langle S(h), h \rangle_{\mathbb{k}}`. -/
theorem isPositive_formSolutionOperator (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (j : V →L[𝕜] H)
    (hHermitian : ∀ u v : V, B u v = star (B v u)) (hpos : ∀ u, 0 ≤ RCLike.re (B u u)) :
    (formSolutionOperator B hB j).IsPositive :=
  ⟨isSymmetric_formSolutionOperator B hB j hHermitian, fun h => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
    exact re_inner_formSolutionOperator_self_nonneg B hB hpos j h⟩

/-- On a complete Hilbert space {lean}`H`, {lean}`1 + formSolutionOperator B hB j` is invertible
whenever $`0 \le \operatorname{re}(B(u, u))` for all $`u`. -/
theorem isUnit_one_add_formSolutionOperator [CompleteSpace H] (B : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (hB : IsUnit (continuousLinearMapOfBilin B)) (hpos : ∀ u, 0 ≤ RCLike.re (B u u))
    (j : V →L[𝕜] H) :
    IsUnit (1 + formSolutionOperator B hB j) := by
  refine ContinuousLinearMap.isUnit_of_coercive _ one_pos fun h => ?_
  have hS : 0 ≤ RCLike.re ⟪h, formSolutionOperator B hB j h⟫_𝕜 :=
    re_inner_formSolutionOperator_self_nonneg B hB hpos j h
  rw [one_mul, add_apply, one_apply_eq_self, inner_add_left, map_add, inner_self_eq_norm_sq,
    inner_re_symm]
  linarith

end NormedTarget

end Complete

end InnerProductSpace

/-! ### Compatibility of the real and {name}`RCLike` Lax--Milgram APIs -/

namespace IsCoercive

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- A coercive real bilinear form has no nonzero isotropic vectors. -/
theorem eq_zero_of_apply_self_eq_zero (hB : IsCoercive B) {u : V} (hu : B u u = 0) : u = 0 :=
  let ⟨c, hc, hle⟩ := hB
  InnerProductSpace.eq_zero_of_re_apply_self_nonpos_of_coercive B hc
    (fun v => by simpa only [RCLike.re_to_real, sq, mul_assoc] using hle v)
    (by rw [RCLike.re_to_real, hu])

end Normed

section Complete

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- Over $`\mathbb{R}`, a coercive bilinear form has invertible Fréchet--Riesz operator
{lean}`InnerProductSpace.continuousLinearMapOfBilin B`. -/
theorem isUnit_continuousLinearMapOfBilin (hB : IsCoercive B) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin B) :=
  let ⟨c, hc, hle⟩ := hB
  InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_coercive B hc fun u => by
    simpa only [RCLike.re_to_real, sq, mul_assoc] using hle u

/-- Over $`\mathbb{R}`, Mathlib's {name}`IsCoercive.continuousLinearEquivOfBilin` agrees with
{name}`InnerProductSpace.continuousLinearEquivOfBilin`. -/
theorem continuousLinearEquivOfBilin_eq (hB : IsCoercive B) :
    hB.continuousLinearEquivOfBilin =
      InnerProductSpace.continuousLinearEquivOfBilin B hB.isUnit_continuousLinearMapOfBilin := by
  ext u
  exact ext_inner_right ℝ fun v => by
    rw [hB.continuousLinearEquivOfBilin_apply,
      InnerProductSpace.continuousLinearEquivOfBilin_apply]

/-- Over $`\mathbb{R}`, {name}`IsCoercive.solutionOfFunctional` agrees with
{name}`InnerProductSpace.solutionOfFunctional`. -/
theorem solutionOfFunctional_eq (hB : IsCoercive B) :
    hB.solutionOfFunctional =
      InnerProductSpace.solutionOfFunctional B hB.isUnit_continuousLinearMapOfBilin := by
  ext ℓ
  exact (hB.eq_solutionOfFunctional
    (InnerProductSpace.apply_solutionOfFunctional_eq B hB.isUnit_continuousLinearMapOfBilin
      ℓ)).symm

end Complete

end IsCoercive
