/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.WeightedSubst
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphy factors on Tate algebras and their slash actions

Let $`R` be a complete ultrametric normed commutative ring with $`\|1\| = 1`, and let $`M` be a
monoid. A _restricted automorphy factor_ for $`M` on the unit Tate algebra
$`R\langle X_1, \ldots, X_k\rangle` is a pair of families

* $`w \gamma = (w \gamma_1, \ldots, w \gamma_k)` of restricted series of Gauss norm at most one, so
  that $`f \mapsto f(w \gamma)` is an analytic self-map of the closed unit polydisc, and
* $`j \gamma` of restricted series, the factor itself,

satisfying the identity and cocycle laws

```
w 1 = X,    w (γ δ) = (w γ)(w δ),    j 1 = 1,    j (γ δ) = (j γ)(w δ) · j δ.
```

These laws are stated entirely inside the Tate algebra, by analytic substitution, and need no
evaluation at points: they make sense, and the construction below applies, over nonreduced or
integral coefficient rings, where a series need not be determined by its values at points.

The _slash operator_ of $`\gamma` is the weighted substitution
$`f \mapsto f|\gamma = j \gamma \cdot f(w \gamma)`
({name}`TauCeti.MvPowerSeries.restrictedWeightedSubstCLM`). The cocycle laws are exactly what the
composition law of weighted substitutions needs to give $`f|1 = f` and
$`(f|\gamma)|\delta = f|(\gamma \delta)`, so the slash operators form a right action of $`M` on
$`R\langle X\rangle` by continuous $`R`-linear maps
({forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.slash`), each bounded by the norm of its
factor. Indexed by the automorphy factor, playing the role of the weight, these operators form a
Mathlib {name}`SlashAction`, so lemmas stated for an arbitrary slash action apply to them.

This is the shape of the weight-$`\kappa` actions of $`\operatorname{GL}_2`-type monoids on the
coefficient modules of overconvergent and $`p`-adic families of automorphic forms, where $`w \gamma`
is a Möbius transformation and $`j \gamma` is built from a character evaluated on $`c z + d`; the
Möbius case is in {module -checked}`TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Moebius.Basic`.

## Main definitions

* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor`: an automorphy factor for $`M` on the
  unit Tate algebra in $`k` variables.
* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.slash`: the right action a monoid
  homomorphism from $`M^{mop}` to the continuous $`R`-linear endomorphisms of $`R\langle X\rangle`
  by the slash operators $`f \mapsto j \gamma \cdot f(w \gamma)`.
* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.instSlashAction`: the same operators as
  a {name}`SlashAction` indexed by the automorphy factors.
* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.slashRep`: the same operators as a
  {name}`ContRepresentation` of $`M^{mop}`.
* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist`: the twist of an automorphy
  factor by a character $`\chi`, a monoid homomorphism from $`M` to $`R`, whose slash operators are
  scaled by $`\chi` ({forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_slash_apply`).
* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.comp`: the pullback of an automorphy
  factor along a monoid homomorphism, whose slash action is the original one through the
  homomorphism ({forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.comp_slash`).

## Main results

* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.slash_apply`: the formula for
  $`f|\gamma`.
* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.slash_mul_apply`:
  $`(f|\gamma)|\delta = f|(\gamma \delta)`.
* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.norm_slash_apply_le`:
  $`\|f|\gamma\| \le \|j \gamma\| \|f\|`.

## References

* K. Buzzard, _Eigenvarieties_, in _L-functions and Galois representations_, LMS Lecture Note
  Ser. 320 (2007), 59–120, §§9–10.
* D. Jacobs, _Slopes of compact Hecke operators_, PhD thesis, Imperial College London (2003),
  §1.5.
-/

public section

open MvPowerSeries MulOpposite

namespace TauCeti.MvPowerSeries

variable (M R : Type*) [Monoid M] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  (k : ℕ)

/-- A *restricted automorphy factor* for the monoid {lean}`M` on the unit Tate algebra
$`R\langle X_1, \ldots, X_k\rangle`: substitutions $`w \gamma` into the closed unit polydisc and
factors $`j \gamma` satisfying $`w(1) = X`, $`w(\gamma \delta) = w(\gamma)(w(\delta))`, $`j(1) = 1`
and the cocycle law $`j(\gamma \delta) = j(\gamma)(w(\delta)) \cdot j(\delta)`, all stated by
analytic substitution in the Tate algebra. -/
@[ext]
structure RestrictedAutomorphyFactor where
  /-- The substitution $`w \gamma`, a {lean}`k`-tuple of series in the closed unit ball. -/
  subst : M → Fin k → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)
  /-- Each coordinate of $`w \gamma` has Gauss norm at most one. -/
  norm_subst_le : ∀ γ i, ‖subst γ i‖ ≤ 1
  /-- The automorphy factor $`j \gamma`. -/
  factor : M → IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)
  /-- The substitution of the identity is the identity: $`w(1) = X`. -/
  subst_one : ∀ i, subst 1 i = ⟨X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩
  /-- The substitutions compose contravariantly: $`w(\gamma \delta) = w(\gamma)(w(\delta))`. -/
  subst_mul : ∀ γ δ i,
    subst (γ * δ) i = restrictedAnalyticSubst (subst δ) (norm_subst_le δ) (subst γ i)
  /-- The factor of the identity is one. -/
  factor_one : factor 1 = 1
  /-- *The cocycle law* $`j(\gamma \delta) = j(\gamma)(w(\delta)) \cdot j(\delta)`. -/
  factor_mul : ∀ γ δ,
    factor (γ * δ) = restrictedAnalyticSubst (subst δ) (norm_subst_le δ) (factor γ) * factor δ

namespace RestrictedAutomorphyFactor

variable {M R k} (A : RestrictedAutomorphyFactor M R k)

variable {M' : Type*} [Monoid M']

/-- The *pullback* of a restricted automorphy factor for {lean}`M` along a monoid homomorphism
{lean}`φ : M' →* M`: the substitutions and factors of $`\varphi \gamma`. Its slash action is that of
{lean}`M` through {lean}`φ`. -/
def comp (φ : M' →* M) : RestrictedAutomorphyFactor M' R k where
  subst γ := A.subst (φ γ)
  norm_subst_le γ := A.norm_subst_le (φ γ)
  factor γ := A.factor (φ γ)
  subst_one i := by rw [map_one, A.subst_one]
  subst_mul γ δ i := by rw [map_mul, A.subst_mul]
  factor_one := by rw [map_one, A.factor_one]
  factor_mul γ δ := by rw [map_mul, A.factor_mul]

@[simp]
theorem comp_subst (φ : M' →* M) (γ : M') : (A.comp φ).subst γ = A.subst (φ γ) :=
  (rfl)

@[simp]
theorem comp_factor (φ : M' →* M) (γ : M') : (A.comp φ).factor γ = A.factor (φ γ) :=
  (rfl)

/-- The *twist* of a restricted automorphy factor by a character {lean}`χ : M →* R`: the same
substitutions, with factors $`\chi \gamma \cdot j \gamma`. Twisting by
$`\gamma \mapsto \nu(\det \gamma)` adds the determinant character to the weight. -/
noncomputable def twist (χ : M →* R) : RestrictedAutomorphyFactor M R k where
  subst := A.subst
  norm_subst_le := A.norm_subst_le
  factor γ := χ γ • A.factor γ
  subst_one := A.subst_one
  subst_mul := A.subst_mul
  factor_one := by rw [map_one, one_smul, A.factor_one]
  factor_mul γ δ := by
    rw [map_mul, A.factor_mul, map_smul, smul_mul_smul_comm, mul_comm (χ γ)]

@[simp]
theorem twist_subst (χ : M →* R) : (A.twist χ).subst = A.subst :=
  (rfl)

@[simp]
theorem twist_factor (χ : M →* R) (γ : M) : (A.twist χ).factor γ = χ γ • A.factor γ :=
  (rfl)

variable [NormOneClass R]

/-- The *slash action* of a restricted automorphy factor: the right action of {lean}`M` on the unit
Tate algebra by the continuous {lean}`R`-linear operators
$`f \mapsto f|\gamma = j \gamma \cdot f(w \gamma)`, written as a monoid homomorphism out of
$`M^{mop}`, so that $`(f|\gamma)|\delta = f|(\gamma \delta)`. -/
noncomputable def slash :
    Mᵐᵒᵖ →* ((IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) →L[R]
      IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) where
  toFun γ := restrictedWeightedSubstCLM (A.factor (unop γ)) (A.subst (unop γ))
    (A.norm_subst_le (unop γ))
  map_one' := by
    simp_rw [unop_one, A.factor_one]
    convert restrictedWeightedSubstCLM_one_X (R := R) (r := fun _ : Fin k ↦ (1 : ℝ)) using 2
    exact funext A.subst_one
  map_mul' γ δ := by
    rw [ContinuousLinearMap.mul_def, restrictedWeightedSubstCLM_comp]
    congr 1
    · rw [unop_mul, A.factor_mul, mul_comm]
    · exact funext (A.subst_mul (unop δ) (unop γ))

/-- The slash operator of {lean}`γ` is the weighted substitution
$`f \mapsto j \gamma \cdot f(w \gamma)`. -/
theorem slash_op (γ : M) :
    A.slash (op γ) =
      restrictedWeightedSubstCLM (A.factor γ) (A.subst γ) (A.norm_subst_le γ) :=
  (rfl)

/-- *The slash formula* $`f|\gamma = j \gamma \cdot f(w \gamma)`. -/
@[simp]
theorem slash_apply (γ : M) (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    A.slash (op γ) f = A.factor γ * restrictedAnalyticSubst (A.subst γ) (A.norm_subst_le γ) f := by
  rw [slash_op, restrictedWeightedSubstCLM_apply]

/-- Slashing the constant function $`1` gives the factor: $`1|\gamma = j \gamma`. -/
theorem slash_apply_one (γ : M) : A.slash (op γ) 1 = A.factor γ := by
  rw [slash_apply, map_one, mul_one]

/-- The identity acts trivially: $`f|1 = f`. -/
theorem slash_one_apply (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    A.slash (op 1) f = f := by
  rw [op_one, map_one, one_apply_eq_self]

/-- *The right action law* $`(f|\gamma)|\delta = f|(\gamma \delta)`. -/
theorem slash_mul_apply (γ δ : M) (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    A.slash (op (γ * δ)) f = A.slash (op δ) (A.slash (op γ) f) := by
  rw [op_mul, map_mul, mul_apply_eq_comp]

/-- The slash operator of {lean}`γ` is bounded by the norm of its factor:
$`\|f|\gamma\| \le \|j \gamma\| \|f\|`. In particular it is a contraction when
$`\|j \gamma\| \le 1`. -/
theorem norm_slash_apply_le (γ : M) (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    ‖A.slash (op γ) f‖ ≤ ‖A.factor γ‖ * ‖f‖ := by
  rw [slash_op]
  exact norm_restrictedWeightedSubstCLM_apply_le _ _ _ f

/-- The slash operators of all restricted automorphy factors for {lean}`M`, as a Mathlib slash
action indexed by the automorphy factor: $`f \mid [A] \gamma` is
{name}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.slash` of $`A` applied to
$`\operatorname{op}(\gamma)` and $`f`. -/
noncomputable instance instSlashAction :
    SlashAction (RestrictedAutomorphyFactor M R k) M
      (IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) where
  map A γ f := A.slash (op γ) f
  zero_slash A γ := map_zero (A.slash (op γ))
  slash_one A f := A.slash_one_apply f
  slash_mul A γ δ f := A.slash_mul_apply γ δ f
  add_slash A γ f g := map_add (A.slash (op γ)) f g

@[simp]
theorem slashAction_map (γ : M) (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    SlashAction.map A γ f = A.slash (op γ) f :=
  (rfl)

/-- The slash operators of a twist are those of the original factor, scaled by the character:
$`f|_{\operatorname{twist}(A, \chi)} \gamma = \chi(\gamma) \cdot f|_A \gamma`. -/
theorem twist_slash_apply (χ : M →* R) (γ : M)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (A.twist χ).slash (op γ) f = χ γ • A.slash (op γ) f := by
  simp

/-- The slash action of a pullback is the slash action through the homomorphism:
$`f|_{\operatorname{comp}(A, \varphi)} \gamma = f|_A (\varphi(\gamma))`. -/
theorem comp_slash (φ : M' →* M) (γ : M') : (A.comp φ).slash (op γ) = A.slash (op (φ γ)) :=
  (rfl)

/-- The slash action as a continuous representation of $`M^{mop}` on the unit Tate algebra:
$`\gamma` acts by $`f \mapsto f|\gamma`. Its underlying {name}`Representation`
({name}`ContRepresentation.toRepresentation`) is the form in which equivariant maps of coefficient
modules ({name}`Representation.IntertwiningMap`) are stated. -/
noncomputable def slashRep :
    ContRepresentation R Mᵐᵒᵖ (IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :=
  .ofMonoidHom A.slash

@[simp]
theorem slashRep_apply (γ : Mᵐᵒᵖ) : A.slashRep γ = A.slash γ :=
  (rfl)

end RestrictedAutomorphyFactor

end TauCeti.MvPowerSeries
