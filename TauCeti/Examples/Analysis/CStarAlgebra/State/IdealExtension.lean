/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.IdealExtension
public import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Basic
public import TauCeti.Analysis.CStarAlgebra.Matrix.VectorState
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the extension of tracial states from closed ideals

For the closed ideal $`I = M_2 \oplus 0` of $`A = M_2 \oplus \mathbb{C}` (the kernel of the second
projection) and the tracial state $`\tau = tr_2` of
{forward (full := TauCeti.IdealExtensionExample.I)}`I`:

* $`\tau` is a tracial state of {forward (full := TauCeti.IdealExtensionExample.I)}`I`
  ({forward (full := TauCeti.IdealExtensionExample.isTracialState_trace)}`isTracialState_trace`),
  and the tracial state $`\gamma(x, \lambda) = \operatorname{tr}_2(x)` of
  {forward (full := TauCeti.IdealExtensionExample.A)}`A`
  ({forward (full := TauCeti.IdealExtensionExample.isTracialState_traceFst)}`isTracialState_traceFst`)
  restricts to it;
* $`\gamma` is the only extension: every positive functional of norm at most one on
  {forward (full := TauCeti.IdealExtensionExample.A)}`A` restricting to $`\tau` is $`\gamma`
  ({forward (full := TauCeti.IdealExtensionExample.eq_traceFst_of_apply_coe_eq)}`eq_traceFst_of_apply_coe_eq`),
  and $`\gamma` vanishes at $`(0, 1)`
  ({forward (full := TauCeti.IdealExtensionExample.traceFst_zero_one)}`traceFst_zero_one`);
* the unit $`e = (1, 0)` of {forward (full := TauCeti.IdealExtensionExample.I)}`I` is an increasing
  approximate unit of {forward (full := TauCeti.IdealExtensionExample.I)}`I`
  ({forward (full := TauCeti.IdealExtensionExample.isIncreasingApproximateUnit_pure_unit)}`isIncreasingApproximateUnit_pure_unit`),
  and the extension formula reads
  $`\gamma(x, \lambda) = \tau(e (x, \lambda) e) = \operatorname{tr}_2(x)`
  ({forward (full := TauCeti.IdealExtensionExample.trace_unit_mul_mul_unit)}`trace_unit_mul_mul_unit`,
  {forward (full := TauCeti.IdealExtensionExample.tendsto_trace_unit_mul_mul_unit)}`tendsto_trace_unit_mul_mul_unit`).

The traciality of $`\tau` is what makes the extension tracial: for $`I = A = M_2` the state
$`\omega(x) = x_{11}`, the vector state of the first basis vector, is its own extension, and the
step $`\omega((ea)(be)) = \omega((be)(ea))` with $`e = 1`, $`a = e_{12}`, $`b = e_{21}` would read
$`1 = 0`
({forward (full := TauCeti.IdealExtensionExample.vectorFunctional_single_mul_ne)}`vectorFunctional_single_mul_ne`).
-/

public section

open Filter Topology PositiveContinuousLinearMap CStarMatrix
open scoped ComplexOrder

namespace TauCeti.IdealExtensionExample

/-- The $`2 \times 2` complex matrices. -/
abbrev M₂ : Type := CStarMatrix (Fin 2) (Fin 2) ℂ

/-- The C⋆-algebra $`A = M_2 \oplus \mathbb{C}`. -/
abbrev A : Type := M₂ × ℂ

/-- The closed ideal $`I = M_2 \oplus 0` of {name}`A`, the kernel of the second projection. -/
def I : TwoSidedIdeal A :=
  TwoSidedIdeal.ker (NonUnitalStarAlgHom.snd ℂ M₂ ℂ)

/-- $`(x, \lambda) \in I` exactly when $`\lambda = 0`. -/
theorem mem_I_iff (a : A) : a ∈ I ↔ a.2 = 0 :=
  TwoSidedIdeal.mem_ker _

/-- $`I = M_2 \oplus 0` is closed. -/
instance isClosed_I : IsClosed (I : Set A) :=
  TwoSidedIdeal.isClosed_ker continuous_snd

/-- The tracial state $`\gamma(x, \lambda) = \operatorname{tr}_2(x)` of {name}`A`. -/
noncomputable def traceFst : A →P[ℂ] ℂ :=
  (normalizedTrace (n := Fin 2)).comp (.ofClass (NonUnitalStarAlgHom.fst ℂ M₂ ℂ))

@[simp]
theorem traceFst_apply (a : A) : traceFst a = normalizedTrace a.1 := by
  simp [traceFst]

/-- The tracial state $`\tau = tr_2` of $`I = M_2 \oplus 0`. -/
noncomputable def trace : I →P[ℂ] ℂ :=
  traceFst.comp (.ofClass I.starAlgHom)

@[simp]
theorem trace_apply (c : I) : trace c = normalizedTrace (c : A).1 := by
  simp [trace]

/-- $`\gamma` restricts to $`\tau` on {name}`I`. -/
theorem traceFst_apply_coe (c : I) : traceFst c = trace c := by
  simp

/-- $`\gamma(x, \lambda) = \operatorname{tr}_2(x)` is a tracial state of {name}`A`. -/
theorem isTracialState_traceFst : traceFst.IsTracialState :=
  isTracialState_normalizedTrace.comp_of_surjective (NonUnitalStarAlgHom.fst ℂ M₂ ℂ)
    Prod.fst_surjective

/-- *$`\gamma` vanishes at $`(0, 1)`.* -/
theorem traceFst_zero_one : traceFst ((0, 1) : A) = 0 := by
  simp [normalizedTrace_apply]

/-- The unit $`e = (1, 0)` of {name}`I`. -/
def unit : I :=
  ⟨(1, 0), (mem_I_iff _).mpr rfl⟩

/-- Every element of {name}`I` has the form $`(x, 0)`. -/
theorem coe_eq_mk (c : I) : (c : A) = ((c : A).1, 0) :=
  Prod.ext rfl ((mem_I_iff _).mp c.property)

/-- $`e` is a left unit of {name}`I`. -/
theorem unit_mul (c : I) : unit * c = c :=
  Subtype.ext <| by rw [MulMemClass.coe_mul, coe_eq_mk c]; simp [unit]

/-- $`e` is a right unit of {name}`I`. -/
theorem mul_unit (c : I) : c * unit = c :=
  Subtype.ext <| by rw [MulMemClass.coe_mul, coe_eq_mk c]; simp [unit]

/-- $`\tau(e) = 1`. -/
theorem trace_unit : trace unit = 1 := by
  simp [unit, normalizedTrace_one]

/-- $`\|e\| = 1`. -/
theorem norm_unit : ‖unit‖ = 1 := by
  rw [AddSubgroupClass.coe_norm]
  simp [unit, Prod.norm_def]

/-- *$`\tau = tr_2` is a tracial state of {name}`I`.* -/
theorem isTracialState_trace : IsTracialState (A := I) trace :=
  isTracialState_normalizedTrace.comp_of_surjective
    ((NonUnitalStarAlgHom.fst ℂ M₂ ℂ).comp I.starAlgHom)
    fun x ↦ ⟨⟨(x, 0), (mem_I_iff _).mpr rfl⟩, by simp⟩

/-- *Uniqueness of the extension.* Every positive functional of norm at most one on {name}`A` that
restricts to $`\tau` on {name}`I` is $`\gamma(x, \lambda) = \operatorname{tr}_2(x)`. -/
theorem eq_traceFst_of_apply_coe_eq {γ : A →P[ℂ] ℂ} (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ 1)
    (h : ∀ c : I, γ c = trace c) : γ = traceFst :=
  eq_of_apply_coe_eq (hγ.trans isTracialState_trace.norm_eq_one.ge)
    (isTracialState_traceFst.norm_eq_one.trans isTracialState_trace.norm_eq_one.symm).le
    h traceFst_apply_coe

/-- $`\tau` has exactly one tracial extension to {name}`A` (it is {name}`traceFst`, see
{name}`eq_traceFst_of_apply_coe_eq`). -/
theorem existsUnique_isTracialState_apply_coe_eq :
    ∃! γ : A →P[ℂ] ℂ, γ.IsTracialState ∧ ∀ c : I, γ c = trace c :=
  isTracialState_trace.existsUnique_isTracialState_apply_coe_eq

/-- *The unit of {name}`I` is an increasing approximate unit* of {name}`I`, as the constant filter.
-/
theorem isIncreasingApproximateUnit_pure_unit : (pure unit : Filter I).IsIncreasingApproximateUnit
    where
  tendsto_mul_left c := by simpa [mul_unit] using tendsto_pure_nhds (c * ·) unit
  tendsto_mul_right c := by simpa [unit_mul] using tendsto_pure_nhds (· * c) unit
  eventually_nonneg := Filter.eventually_pure.mpr <| Subtype.coe_le_coe.mp <| by
    simp [unit, Prod.le_def]
  eventually_norm := Filter.eventually_pure.mpr norm_unit.le

/-- *The extension formula.*
$`\tau(e (x, \lambda) e) = \operatorname{tr}_2(x) = \gamma(x, \lambda)`. The element
$`e (x, \lambda) e` of {name}`I` is written as the anonymous constructor used by
{name}`PositiveContinuousLinearMap.tendsto_apply_mul_mul_of_apply_coe_eq'`. -/
theorem trace_unit_mul_mul_unit (a : A) :
    trace ⟨(unit : A) * a * unit, I.mul_mem_left _ _ unit.property⟩ = traceFst a := by
  simp [unit]

/-- The extension formula along the approximate unit $`\operatorname{pure}(e)`, from the general
{name}`PositiveContinuousLinearMap.tendsto_apply_mul_mul_of_apply_coe_eq'`. -/
theorem tendsto_trace_unit_mul_mul_unit (a : A) :
    Tendsto (fun e : I ↦ trace ⟨(e : A) * a * e, I.mul_mem_left _ _ e.property⟩) (pure unit)
      (𝓝 (traceFst a)) :=
  tendsto_apply_mul_mul_of_apply_coe_eq'
    (isTracialState_traceFst.norm_eq_one.trans isTracialState_trace.norm_eq_one.symm).le
    traceFst_apply_coe isIncreasingApproximateUnit_pure_unit a

/-- The matrix unit {name}`e₁₂`. -/
abbrev e₁₂ : M₂ := CStarMatrix.ofMatrix (Matrix.single 0 1 1)

/-- The matrix unit {name}`e₂₁`. -/
abbrev e₂₁ : M₂ := CStarMatrix.ofMatrix (Matrix.single 1 0 1)

/-- *Traciality of $`\tau` cannot be dropped.* The vector state $`\omega(x) = x_{11}` of {name}`M₂`
takes the value $`1` at $`e_{12} e_{21}` and $`0` at $`e_{21} e_{12}`. -/
theorem vectorFunctional_single_mul_ne :
    vectorFunctional (Pi.single 0 1) (e₁₂ * e₂₁) ≠ vectorFunctional (Pi.single 0 1) (e₂₁ * e₁₂) :=
  by
  rw [vectorFunctional_single, vectorFunctional_single]
  simp [e₁₂, e₂₁, CStarMatrix.mul_apply, Matrix.single_apply]

end TauCeti.IdealExtensionExample
