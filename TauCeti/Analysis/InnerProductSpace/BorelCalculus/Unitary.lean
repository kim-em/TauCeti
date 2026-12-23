/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Order
import TauCeti.MeasureTheory.Function.BoundedBorel.Exponential
import scripts.DocRoles

set_option doc.verso true

/-!
# Putnam–Wintner Borel logarithms and norm-path-connectedness of the unitary group on $`H`

In a general unital C⋆-algebra $`A`, the principal-branch argument {name}`Unitary.argSelfAdjoint`
from {module}`Mathlib.Analysis.CStarAlgebra.Unitary.Connected` uses the continuous functional
calculus and recovers a unitary $`u` as $`\exp (I \cdot x)` only when {name}`Complex.arg` is
continuous on $`\operatorname{spectrum}(\mathbb{C}, u)` (for example when $`\|u - 1\| < 2`); indeed,
$`\operatorname{unitary}(C(S^1, \mathbb{C}))` has $`\mathbb{Z}`-many connected components and the
coordinate unitary $`z \mapsto z` admits no self-adjoint logarithm at all.

On a complex Hilbert space $`H`, the algebra of continuous $`\mathbb{C}`-linear operators on $`H`
carries the bounded Borel functional calculus for normal operators, and {lean}`Complex.arg : ℂ → ℝ`
is Borel measurable ({name}`Complex.measurable_arg`) and bounded by $`\pi`, with
{forward_lean}`Complex.exp (Complex.arg z * Complex.I) = z` for every $`z` on the unit circle.
Applying the functional calculus {name}`ContinuousLinearMap.borelCalculus` of $`u` (as an operator
on $`H`) to {name}`Complex.arg` therefore produces, for _every_ unitary operator $`u` in the unitary
group of continuous $`\mathbb{C}`-linear operators on $`H` without any spectral gap hypothesis, a
canonical self-adjoint operator $`\operatorname{borelArg}(u)` ({forward}`Unitary.borelArg` of $`u`),
an element of the self-adjoint part of the operators on $`H` satisfying
$`\|\operatorname{borelArg}(u)\| \le \pi`,
$`-(\pi \cdot 1) \le \operatorname{borelArg}(u) \le \pi \cdot 1`, and
$`\operatorname{expUnitary}(\operatorname{borelArg}(u)) = u`.

Rescaling the exponent along $`t \in [0, 1]` via {name}`selfAdjoint.expUnitaryPathToOne` applied
to $`\operatorname{borelArg}(u)` joins $`1` to $`u` by an explicit norm-continuous path
inside $`\operatorname{unitary}(H \to_{L[\mathbb{C}]} H)` that stays inside the closed ball around
$`1` of radius $`\|u - 1\|`, proving that $`\operatorname{unitary}(H \to_{L[\mathbb{C}]} H)`
is norm-path-connected in arbitrary Hilbert dimension (Putnam–Wintner, 1952).

## Main declarations

* {forward}`Unitary.borelArg`: canonical self-adjoint Borel argument of
  $`u \in \operatorname{unitary}(H \to_{L[\mathbb{C}]} H)` with spectrum in $`[-\pi, \pi]`.
* {forward}`Unitary.norm_borelArg_le_pi`, {forward}`Unitary.neg_pi_smul_one_le_borelArg`,
  {forward}`Unitary.borelArg_le_pi_smul_one`: operator-norm and Loewner order bounds on
  $`\operatorname{borelArg}(u)`.
* {forward}`Unitary.exp_I_smul_borelArg`, {forward}`Unitary.expUnitary_borelArg`: Putnam–Wintner
  theorem $`\exp(I \cdot \operatorname{borelArg}(u)) = u`, hence
  {forward}`selfAdjoint.expUnitary_surjective`.
* {forward}`Unitary.norm_borelArg`: unconditional formula
  $`\|\operatorname{borelArg}(u)\| = \arccos(1 - \|u - 1\|^2 / 2)`.
* {forward}`Unitary.borelArg_eq_argSelfAdjoint_of_continuousOn`,
  {forward}`Unitary.borelArg_eq_argSelfAdjoint`, {forward}`Unitary.borelArg_expUnitary`: agreement
  with {name}`Unitary.argSelfAdjoint` whenever {name}`Complex.arg` is continuous on
  $`\operatorname{spectrum}(\mathbb{C}, u)` (in particular on $`\operatorname{ball}(1, 2)`) and
  left-inverse identity on $`\operatorname{ball}(0, \pi)`.
* {forward}`Unitary.borelArg_one`, {forward}`Unitary.borelArg_neg_one`: values at $`1` and $`-1`.
* {forward}`Unitary.borelPathToOne`, {forward}`Unitary.instPathConnectedSpaceContinuousLinearMap`,
  {forward}`Unitary.isPathConnected_continuousLinearMap`: explicit norm-continuous path from $`1`
  to $`u` and norm-path-connectedness of $`\operatorname{unitary}(H \to_{L[\mathbb{C}]} H)`.

## References

* C. R. Putnam, A. Wintner, _The Orthogonal Group in Hilbert Space_,
  Amer. J. Math. *74* (1952), 52–78.
* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Springer (1990), §IX.2.
* R. G. Douglas, _Banach Algebra Techniques in Operator Theory_, 2nd ed., Springer (1998),
  Proposition 4.29.
-/

public section

noncomputable section

open MeasureTheory NormedSpace TauCeti
open scoped InnerProductSpace Real unitInterval

section Unitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Unitary

/-- The real-valued bounded Borel symbol {lean}`fun z : ℂ ↦ Complex.arg z` on
{lean}`spectrum ℂ (u : H →L[ℂ] H)`.
-/
def borelArgSymbol (u : unitary (H →L[ℂ] H)) :
    BoundedBorelFunction (spectrum ℂ (u : H →L[ℂ] H)) :=
  BoundedBorelFunction.ofRealFunction (fun z ↦ Complex.arg (z : ℂ))
    (Complex.measurable_arg.comp measurable_subtypeVal)
    ⟨π, Real.pi_nonneg, fun z ↦ Complex.abs_arg_le_pi (z : ℂ)⟩

/-- Evaluating {lean}`borelArgSymbol u` at a spectral value {lean}`z` gives
{lean}`(Complex.arg z : ℂ)`. -/
@[simp]
theorem borelArgSymbol_apply (u : unitary (H →L[ℂ] H)) (z : spectrum ℂ (u : H →L[ℂ] H)) :
    borelArgSymbol u z = Complex.arg (z : ℂ) := by
  simp [borelArgSymbol]

/-- The *Borel argument* of a unitary operator {lean}`u : unitary (H →L[ℂ] H)`: the self-adjoint
operator obtained by applying the Borel functional calculus of {lean}`u` to the principal argument
{name}`Complex.arg`, with values in $`(-\pi, \pi]`. Unlike {name}`Unitary.argSelfAdjoint`, this
requires no continuity hypothesis on {lean}`spectrum ℂ (u : H →L[ℂ] H)`. -/
def borelArg (u : unitary (H →L[ℂ] H)) : selfAdjoint (H →L[ℂ] H) :=
  ⟨(u : H →L[ℂ] H).borelCalculus (borelArgSymbol u),
    (u : H →L[ℂ] H).isSelfAdjoint_borelCalculus_ofRealFunction _ _ _⟩

/-- Coercing {lean}`borelArg u` to {lean}`H →L[ℂ] H` gives the Borel calculus of {lean}`u` at
{lean}`borelArgSymbol u`. -/
@[simp]
theorem borelArg_coe (u : unitary (H →L[ℂ] H)) :
    (borelArg u : H →L[ℂ] H) = (u : H →L[ℂ] H).borelCalculus (borelArgSymbol u) :=
  (rfl)

/-- The operator norm of {lean}`borelArg u` is at most $`\pi`. -/
theorem norm_borelArg_le_pi (u : unitary (H →L[ℂ] H)) : ‖borelArg u‖ ≤ π :=
  (u : H →L[ℂ] H).norm_borelCalculus_le Real.pi_nonneg fun z ↦ by
    simpa [borelArgSymbol] using Complex.abs_arg_le_pi (z : ℂ)

/-- Loewner lower bound {lean}`-(π • 1) ≤ borelArg u`. -/
theorem neg_pi_smul_one_le_borelArg (u : unitary (H →L[ℂ] H)) :
    -(π • (1 : H →L[ℂ] H)) ≤ (borelArg u : H →L[ℂ] H) := by
  rw [← neg_smul, borelArg_coe]
  exact (u : H →L[ℂ] H).smul_one_le_borelCalculus_ofRealFunction _ _
    fun z ↦ (Complex.neg_pi_lt_arg (z : ℂ)).le

/-- Loewner upper bound {lean}`borelArg u ≤ π • 1`. -/
theorem borelArg_le_pi_smul_one (u : unitary (H →L[ℂ] H)) :
    (borelArg u : H →L[ℂ] H) ≤ π • (1 : H →L[ℂ] H) :=
  (u : H →L[ℂ] H).borelCalculus_ofRealFunction_le_smul_one _ _
    fun z ↦ Complex.arg_le_pi (z : ℂ)

/-- *Putnam–Wintner unitary logarithm theorem.* Every unitary operator {lean}`u` on a complex
Hilbert space is the Banach-algebra exponential of {lean}`Complex.I • (borelArg u : H →L[ℂ] H)`. -/
theorem exp_I_smul_borelArg (u : unitary (H →L[ℂ] H)) :
    NormedSpace.exp (Complex.I • (borelArg u : H →L[ℂ] H)) = (u : H →L[ℂ] H) := by
  rw [borelArg_coe, ← map_smul, ← (u : H →L[ℂ] H).borelCalculus_exp]
  have hsym : NormedSpace.exp (Complex.I • borelArgSymbol u) =
      (u : H →L[ℂ] H).spectrumId := by
    ext z
    have hz : ‖(z : ℂ)‖ = 1 := spectrum.norm_eq_one_of_unitary u.property z.property
    simp only [BoundedBorelFunction.exp_apply, smul_apply, smul_eq_mul,
      borelArgSymbol_apply, mul_comm Complex.I,
      ContinuousLinearMap.spectrumId_apply]
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hsym, (u : H →L[ℂ] H).borelCalculus_spectrumId]

/-- Bundled unitary form of {name}`exp_I_smul_borelArg`: {name}`selfAdjoint.expUnitary` is a left
inverse to {name}`borelArg` on the entire unitary group {lean}`unitary (H →L[ℂ] H)`. -/
@[simp]
theorem expUnitary_borelArg (u : unitary (H →L[ℂ] H)) :
    selfAdjoint.expUnitary (borelArg u) = u :=
  Subtype.ext (exp_I_smul_borelArg u)

/-- Every unitary operator on a complex Hilbert space has a self-adjoint logarithm of norm at most
$`\pi`. -/
theorem exists_norm_le_pi_expUnitary_eq (u : unitary (H →L[ℂ] H)) :
    ∃ a : selfAdjoint (H →L[ℂ] H), ‖a‖ ≤ π ∧ selfAdjoint.expUnitary a = u :=
  ⟨borelArg u, norm_borelArg_le_pi u, expUnitary_borelArg u⟩

/-- Exact relation between {lean}`‖borelArg u‖` and $`\|u - 1\|`, valid for _all_ unitary operators
on {lean}`H` without any spectral gap hypothesis. -/
theorem two_mul_one_sub_cos_norm_borelArg (u : unitary (H →L[ℂ] H)) :
    2 * (1 - Real.cos ‖borelArg u‖) = ‖(u - 1 : H →L[ℂ] H)‖ ^ 2 := by
  conv_rhs => rw [← expUnitary_borelArg u]
  exact (selfAdjoint.norm_sq_expUnitary_sub_one (norm_borelArg_le_pi u)).symm

/-- Exact norm formula for {lean}`borelArg u`, valid unconditionally for every
{lean}`u : unitary (H →L[ℂ] H)`.
-/
theorem norm_borelArg (u : unitary (H →L[ℂ] H)) :
    ‖borelArg u‖ = Real.arccos (1 - ‖(u - 1 : H →L[ℂ] H)‖ ^ 2 / 2) := by
  refine (Real.arccos_eq_of_eq_cos (norm_nonneg _) (norm_borelArg_le_pi u) ?_).symm
  linarith [two_mul_one_sub_cos_norm_borelArg u]

/-- Whenever {name}`Complex.arg` is continuous on {lean}`spectrum ℂ (u : H →L[ℂ] H)` (for instance
when $`-1` is absent or isolated in the spectrum), {lean}`borelArg u` agrees with the continuous
functional calculus logarithm {lean}`Unitary.argSelfAdjoint u`. -/
theorem borelArg_eq_argSelfAdjoint_of_continuousOn {u : unitary (H →L[ℂ] H)}
    (h : ContinuousOn Complex.arg (spectrum ℂ (u : H →L[ℂ] H))) :
    borelArg u = argSelfAdjoint u := by
  ext1
  have hcont : ContinuousOn (fun z : ℂ ↦ (Complex.arg z : ℂ)) (spectrum ℂ (u : H →L[ℂ] H)) :=
    Complex.continuous_ofReal.comp_continuousOn h
  have hsym : borelArgSymbol u = BoundedBorelFunction.ofContinuousMap
      ⟨(spectrum ℂ (u : H →L[ℂ] H)).domRestrict (fun z : ℂ ↦ (Complex.arg z : ℂ)),
        hcont.domRestrict⟩ := by
    ext z
    simp
  rw [borelArg_coe, hsym,
    (u : H →L[ℂ] H).borelCalculus_ofContinuousMap_domRestrict _ hcont, argSelfAdjoint_coe]

/-- On the open ball {lean}`‖(u - 1 : H →L[ℂ] H)‖ < 2` where the spectrum avoids $`-1`,
{lean}`borelArg u` coincides with {lean}`Unitary.argSelfAdjoint u`. -/
theorem borelArg_eq_argSelfAdjoint {u : unitary (H →L[ℂ] H)}
    (hu : ‖(u - 1 : H →L[ℂ] H)‖ < 2) :
    borelArg u = argSelfAdjoint u :=
  borelArg_eq_argSelfAdjoint_of_continuousOn <|
    Complex.continuousOn_arg.mono ((spectrum_subset_slitPlane_iff_norm_lt_two u.property).2 hu)

-- Elaborate `expUnitary x` before unifying its `Monoid` projection with `borelArg`'s domain.
/-- On the open ball $`\|x\| < \pi` in {lean}`selfAdjoint (H →L[ℂ] H)`, {name}`borelArg` is a left
inverse to {name}`selfAdjoint.expUnitary`. -/
theorem borelArg_expUnitary {x : selfAdjoint (H →L[ℂ] H)} (hx : ‖x‖ < π) :
    borelArg (selfAdjoint.expUnitary x : _) = x := by
  have hcos : -1 < Real.cos ‖x‖ :=
    Real.cos_pi ▸ Real.cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg x) le_rfl hx
  have hsq : ‖((selfAdjoint.expUnitary x : _) - 1 : H →L[ℂ] H)‖ ^ 2 = 2 * (1 - Real.cos ‖x‖) :=
    selfAdjoint.norm_sq_expUnitary_sub_one hx.le
  have hu : ‖((selfAdjoint.expUnitary x : _) - 1 : H →L[ℂ] H)‖ < 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), hsq]
    linarith
  rw [borelArg_eq_argSelfAdjoint hu]
  refine (congrArg argSelfAdjoint (Subtype.ext ?_)).trans (argSelfAdjoint_expUnitary hx)
  simp only [selfAdjoint.expUnitary_coe]

/-- The Borel argument of the identity unitary $`1` is $`0`. -/
@[simp]
theorem borelArg_one : borelArg (1 : unitary (H →L[ℂ] H)) = 0 := by
  simpa using borelArg_expUnitary (x := (0 : selfAdjoint (H →L[ℂ] H))) (by simpa using Real.pi_pos)

/-- At the antipodal unitary $`-1`, {lean}`borelArg (-1 : unitary (H →L[ℂ] H))` equals
$`\pi \cdot 1` (since {lean}`Complex.arg (-1) = π`). -/
@[simp]
theorem borelArg_neg_one :
    borelArg (-1 : unitary (H →L[ℂ] H)) = π • (1 : selfAdjoint (H →L[ℂ] H)) := by
  ext1
  nontriviality (H →L[ℂ] H)
  have hspec : spectrum ℂ ((-1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = {-1} := by
    simp [coe_neg, OneMemClass.coe_one, ← spectrum.neg_eq, spectrum.one_eq]
  have hsym : borelArgSymbol (-1 : unitary (H →L[ℂ] H)) =
      algebraMap ℂ (BoundedBorelFunction (spectrum ℂ ((-1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)))
        π := by
    ext ⟨z, hz⟩
    rw [hspec, Set.mem_singleton_iff] at hz
    subst hz
    simp
  simp [hsym]

/-- The canonical norm-continuous path {lean}`fun t : ℝ ↦ selfAdjoint.expUnitary (t • borelArg u)`
from $`1` to {lean}`u` in {lean}`unitary (H →L[ℂ] H)`. -/
def borelPathToOne (u : unitary (H →L[ℂ] H)) : Path 1 u :=
  (selfAdjoint.expUnitaryPathToOne (A := H →L[ℂ] H) (borelArg u)).cast rfl
    (expUnitary_borelArg u).symm

/-- Evaluating {lean}`borelPathToOne u` at {lean}`t` gives
{lean}`selfAdjoint.expUnitary ((t : ℝ) • borelArg u)`. -/
@[simp]
theorem borelPathToOne_apply (u : unitary (H →L[ℂ] H)) (t : I) :
    borelPathToOne u t = selfAdjoint.expUnitary ((t : ℝ) • borelArg u) := by
  rw [borelPathToOne, Path.cast_coe, selfAdjoint.expUnitaryPathToOne_apply]

/-- Along {lean}`borelPathToOne u`, the distance from $`1` never exceeds
{lean}`‖(u - 1 : H →L[ℂ] H)‖`. -/
theorem norm_borelPathToOne_sub_one_le (u : unitary (H →L[ℂ] H)) (t : I) :
    ‖((borelPathToOne u t : unitary (H →L[ℂ] H)) - 1 : H →L[ℂ] H)‖ ≤
      ‖(u - 1 : H →L[ℂ] H)‖ := by
  have ht : ‖(t : ℝ) • borelArg u‖ ≤ ‖borelArg u‖ := by
    rw [AddSubgroup.coe_norm (s := selfAdjoint _), AddSubgroup.coe_norm (s := selfAdjoint _),
      selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.left]
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.right
  have hsq : ‖(selfAdjoint.expUnitary ((t : ℝ) • borelArg u) - 1 : H →L[ℂ] H)‖ ^ 2 =
      2 * (1 - Real.cos ‖(t : ℝ) • borelArg u‖) :=
    selfAdjoint.norm_sq_expUnitary_sub_one (ht.trans (norm_borelArg_le_pi u))
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), borelPathToOne_apply, hsq,
    ← two_mul_one_sub_cos_norm_borelArg u]
  gcongr
  exact Real.cos_le_cos_of_nonneg_of_le_pi (norm_nonneg _) (norm_borelArg_le_pi u) ht

/-- *Putnam–Wintner theorem.* The unitary group {lean}`unitary (H →L[ℂ] H)` of any complex Hilbert
space {lean}`H` is norm-path-connected. -/
instance instPathConnectedSpaceContinuousLinearMap : PathConnectedSpace (unitary (H →L[ℂ] H)) where
  nonempty := ⟨1⟩
  joined u v := ⟨(borelPathToOne u).symm.trans (borelPathToOne v)⟩

/-- The set of unitary operators in {lean}`H →L[ℂ] H` is path-connected in the operator norm
topology. -/
theorem isPathConnected_continuousLinearMap :
    IsPathConnected (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H)) := by
  rw [← Subtype.range_val (s := (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H)))]
  exact isPathConnected_range (X := unitary (H →L[ℂ] H)) continuous_subtypeVal

end Unitary

/-- The exponential map
{lean}`selfAdjoint.expUnitary : selfAdjoint (H →L[ℂ] H) → unitary (H →L[ℂ] H)` is surjective on any
complex Hilbert space {lean}`H`. -/
theorem selfAdjoint.expUnitary_surjective :
    Function.Surjective (selfAdjoint.expUnitary : selfAdjoint (H →L[ℂ] H) → unitary (H →L[ℂ] H)) :=
  fun u ↦ ⟨Unitary.borelArg u, Unitary.expUnitary_borelArg u⟩

end Unitary
