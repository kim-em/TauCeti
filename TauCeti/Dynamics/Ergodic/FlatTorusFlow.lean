/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Basic
import TauCeti.Dynamics.Ergodic.Action.Eigenfunction
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Koopman
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear flows on flat tori are not weakly mixing

For an additive subgroup $`\Lambda` of $`\mathbb{C}` and $`\theta \in \mathbb{C}`, the linear flow
$`z \mapsto z + t\theta` is an action of $`\mathbb{R}` on $`\mathbb{C} / \Lambda`
({forward_lean}`TauCeti.FlatTorusFlow Λ θ`), a flat torus when $`\Lambda` is a lattice. Each
time-$`t` map is a translation, so every left-invariant measure on $`\mathbb{C} / \Lambda` is
invariant under the flow ({forward}`TauCeti.FlatTorusFlow.instVAddInvariantMeasure`). For closed
$`\Lambda` the flow is jointly measurable in time and position.

For $`\mu` in the dual lattice of $`\Lambda` ({name}`ZLattice.dual`), that is
$`\langle\mu, \lambda\rangle \in \mathbb{Z}` for every $`\lambda \in \Lambda` with the real inner
product of $`\mathbb{C}`, the function $`f(z) = \exp(2\pi i\langle\mu, z\rangle)` is a well-defined
additive character of $`\mathbb{C} / \Lambda` of modulus $`1`
({forward}`TauCeti.FlatTorusFlow.mode`). It satisfies the eigenfunction equation
$`f(t +_{\mathrm{v}} x) = \exp(2\pi i a t) f(x)` everywhere, with eigenvalue
$`a = \langle\mu, \theta\rangle` ({forward}`TauCeti.FlatTorusFlow.mode_vadd`), so for
$`\langle\mu, \theta\rangle \ne 0` it is not almost everywhere constant for any nonzero invariant
measure ({forward}`TauCeti.FlatTorusFlow.not_exists_ae_eq_const_mode`).

When $`\Lambda` is discrete and $`\theta \ne 0`, the dual lattice contains some $`\mu` with
$`\langle\mu, \theta\rangle \ne 0` ({name}`ZLattice.exists_mem_dual_inner_ne_zero`). Its mode is a
nonconstant eigenfunction, so by the eigenfunction criterion of weak mixing the linear flow is not
weakly mixing for any nonzero finite invariant measure
({forward}`TauCeti.FlatTorusFlow.not_isWeaklyMixing`). Discreteness is not fullness: cylinders
$`\mathbb{C} / \mathbb{Z}v` are included.

## Main definitions

* {forward_lean}`TauCeti.FlatTorusFlow Λ θ`: the quotient $`\mathbb{C} / \Lambda` with the linear
  flow $`t +_{\mathrm{v}} [z] = [z + t\theta]`.
* {forward_lean}`TauCeti.FlatTorusFlow.mode μ`: the character
  $`[z] \mapsto \exp(2\pi i\langle\mu, z\rangle)` for $`\mu` in the dual lattice.

## Main results

* {forward}`TauCeti.FlatTorusFlow.mode_vadd`: the mode is an eigenfunction with eigenvalue
  $`\langle\mu, \theta\rangle`.
* {forward}`TauCeti.FlatTorusFlow.not_isWeaklyMixing`: for discrete $`\Lambda` and $`\theta \ne 0`,
  the linear flow is not weakly mixing for any nonzero finite invariant measure.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped Real RealInnerProductSpace

namespace TauCeti

/-- The quotient $`\mathbb{C} / \Lambda`, a flat torus when {lean}`Λ` is a lattice, carrying the
linear flow $`z \mapsto z + t\theta` as its action of $`\mathbb{R}`. -/
def FlatTorusFlow (Λ : AddSubgroup ℂ) (_θ : ℂ) : Type := ℂ ⧸ Λ

namespace FlatTorusFlow

variable {Λ : AddSubgroup ℂ} {θ : ℂ}

instance instAddCommGroup : AddCommGroup (FlatTorusFlow Λ θ) :=
  inferInstanceAs (AddCommGroup (ℂ ⧸ Λ))

instance instMeasurableSpace : MeasurableSpace (FlatTorusFlow Λ θ) :=
  inferInstanceAs (MeasurableSpace (ℂ ⧸ Λ))

/-- The class in $`\mathbb{C} / \Lambda` of a complex number. -/
def mk (z : ℂ) : FlatTorusFlow Λ θ := (z : ℂ ⧸ Λ)

theorem mk_surjective : Function.Surjective (mk : ℂ → FlatTorusFlow Λ θ) :=
  QuotientAddGroup.mk_surjective

theorem mk_eq_mk_iff {z w : ℂ} : (mk z : FlatTorusFlow Λ θ) = mk w ↔ -z + w ∈ Λ :=
  QuotientAddGroup.eq

@[simp] theorem mk_zero : (mk 0 : FlatTorusFlow Λ θ) = 0 := (rfl)

@[simp] theorem mk_add (z w : ℂ) : (mk (z + w) : FlatTorusFlow Λ θ) = mk z + mk w := (rfl)

@[simp] theorem mk_neg (z : ℂ) : (mk (-z) : FlatTorusFlow Λ θ) = -mk z := (rfl)

@[simp] theorem mk_sub (z w : ℂ) : (mk (z - w) : FlatTorusFlow Λ θ) = mk z - mk w := (rfl)

@[simp] theorem mk_eq_zero_iff {z : ℂ} : (mk z : FlatTorusFlow Λ θ) = 0 ↔ z ∈ Λ :=
  QuotientAddGroup.eq_zero_iff z

/-- A function on $`\mathbb{C} / \Lambda` is measurable exactly when its composite with {name}`mk`
is. -/
theorem measurable_from_mk {β : Type*} [MeasurableSpace β] {f : FlatTorusFlow Λ θ → β} :
    Measurable f ↔ Measurable (f ∘ mk) :=
  measurable_from_quotient

@[fun_prop] theorem measurable_mk : Measurable (mk : ℂ → FlatTorusFlow Λ θ) :=
  measurable_from_mk.1 measurable_id

/-- The flow $`t \mapsto [t\theta]` as an additive map $`\mathbb{R} \to \mathbb{C} / \Lambda`. -/
def flowHom (Λ : AddSubgroup ℂ) (θ : ℂ) : ℝ →+ FlatTorusFlow Λ θ :=
  (QuotientAddGroup.mk' Λ).comp ((AddMonoidHom.mulRight θ).comp Complex.ofRealHom.toAddMonoidHom)

@[simp] theorem flowHom_apply (t : ℝ) : flowHom Λ θ t = mk (t * θ) := (rfl)

/-- The linear flow $`z \mapsto z + t\theta` on $`\mathbb{C} / \Lambda`,
$`t +_{\mathrm{v}} [z] = [z + t\theta]`. -/
instance instAddAction : AddAction ℝ (FlatTorusFlow Λ θ) :=
  AddAction.compHom (FlatTorusFlow Λ θ) (flowHom Λ θ)

/-- The flow at time {lean}`t` is translation by the class of $`t\theta`. -/
theorem vadd_eq_mk_add (t : ℝ) (x : FlatTorusFlow Λ θ) : t +ᵥ x = mk (t * θ) + x :=
  (AddAction.compHom_vadd_def (flowHom Λ θ) t x).trans (by rw [flowHom_apply, vadd_eq_add])

@[simp] theorem vadd_mk (t : ℝ) (z : ℂ) : t +ᵥ (mk z : FlatTorusFlow Λ θ) = mk (z + t * θ) := by
  rw [vadd_eq_mk_add, ← mk_add, add_comm]

/-- Each time-$`t` map of the flow is measurable. -/
instance instMeasurableConstVAdd : MeasurableConstVAdd ℝ (FlatTorusFlow Λ θ) where
  measurable_const_vadd t := by
    refine measurable_from_mk.2 ?_
    simp only [Function.comp_def, vadd_mk]
    exact measurable_mk.comp (measurable_add_const _)

/-- For closed {lean}`Λ` (a lattice, say), the flow is jointly measurable in time and position. -/
instance instMeasurableVAdd₂ [IsClosed (Λ : Set ℂ)] : MeasurableVAdd₂ ℝ (FlatTorusFlow Λ θ) where
  measurable_vadd := by
    have h : (Function.uncurry (· +ᵥ ·) : ℝ × FlatTorusFlow Λ θ → FlatTorusFlow Λ θ) =
        fun p => mk (p.1 * θ) + p.2 :=
      funext fun p => vadd_eq_mk_add p.1 p.2
    rw [h]
    -- Through the synonym `FlatTorusFlow Λ θ = ℂ ⧸ Λ`, this map is continuous, and the quotient
    -- σ-algebra on `ℂ ⧸ Λ` is Borel as `Λ` is closed.
    exact (by fun_prop : Continuous fun p : ℝ × (ℂ ⧸ Λ) => ((p.1 * θ : ℂ) : ℂ ⧸ Λ) + p.2).measurable

/-- A left-invariant measure on $`\mathbb{C} / \Lambda` is invariant under the flow, whose time-$`t`
maps are translations. -/
instance instVAddInvariantMeasure (ν : Measure (FlatTorusFlow Λ θ)) [ν.IsAddLeftInvariant] :
    VAddInvariantMeasure ℝ (FlatTorusFlow Λ θ) ν where
  measure_preimage_vadd t s hs := by
    rw [← Measure.map_apply (measurable_const_vadd t) hs,
      show (fun x : FlatTorusFlow Λ θ => t +ᵥ x) = (mk (t * θ) + ·) from
        funext (vadd_eq_mk_add t),
      Measure.IsAddLeftInvariant.map_add_left_eq_self]

/-- $`\exp(2\pi i\langle\mu, z\rangle)` only depends on {lean}`z` modulo {lean}`Λ` for {lean}`μ` in
the dual lattice of {lean}`Λ`. -/
private theorem exp_inner_eq_of_sub_mem {μ : ℂ} (hμ : μ ∈ ZLattice.dual Λ.toIntSubmodule)
    {z w : ℂ} (h : -z + w ∈ Λ) :
    exp (2 * π * ⟪μ, z⟫ * I) = exp (2 * π * ⟪μ, w⟫ * I) := by
  obtain ⟨n, hn⟩ := ZLattice.mem_dual.1 hμ _ h
  have hw : ⟪μ, w⟫ = ⟪μ, z⟫ + n := by
    rw [← hn, ← inner_add_right, add_neg_cancel_left]
  exact exp_eq_exp_iff_exists_int.2 ⟨-n, by rw [hw]; push_cast; ring⟩

/-- The mode $`[z] \mapsto \exp(2\pi i\langle\mu, z\rangle)` on $`\mathbb{C} / \Lambda`, for
{lean}`μ` in the dual lattice of {lean}`Λ`, as an additive character. -/
def mode (μ : ZLattice.dual Λ.toIntSubmodule) : AddChar (FlatTorusFlow Λ θ) ℂ where
  toFun := Quotient.lift (fun z : ℂ => exp (2 * π * ⟪(μ : ℂ), z⟫ * I)) fun _ _ h =>
    exp_inner_eq_of_sub_mem μ.property (QuotientAddGroup.leftRel_apply.1 h)
  -- `toFun` is a `Quotient.lift`, which reduces definitionally on a class `mk z`, and `0` is by
  -- definition the class `mk 0`; the `change`s below unfold the lift on such classes.
  map_zero_eq_one' := by
    change exp (2 * π * ⟪(μ : ℂ), 0⟫ * I) = 1
    simp
  map_add_eq_mul' x y := by
    obtain ⟨z, rfl⟩ := mk_surjective x
    obtain ⟨w, rfl⟩ := mk_surjective y
    -- `mk z + mk w` is by definition `mk (z + w)`, on which the lift reduces as above.
    change exp (2 * π * ⟪(μ : ℂ), z + w⟫ * I) =
      exp (2 * π * ⟪(μ : ℂ), z⟫ * I) * exp (2 * π * ⟪(μ : ℂ), w⟫ * I)
    rw [← exp_add, inner_add_right]
    congr 1
    push_cast
    ring

variable (μ : ZLattice.dual Λ.toIntSubmodule)

@[simp] theorem mode_mk (z : ℂ) :
    mode (θ := θ) μ (mk z) = exp (2 * π * ⟪(μ : ℂ), z⟫ * I) :=
  (rfl)

/-- The mode has modulus $`1`. -/
@[simp] theorem norm_mode (x : FlatTorusFlow Λ θ) : ‖mode μ x‖ = 1 := by
  obtain ⟨z, rfl⟩ := mk_surjective x
  rw [mode_mk, show 2 * π * (⟪(μ : ℂ), z⟫ : ℂ) * I = ((2 * π * ⟪(μ : ℂ), z⟫ : ℝ) : ℂ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I]

@[fun_prop] theorem measurable_mode : Measurable ⇑(mode (θ := θ) μ) :=
  measurable_from_mk.2 <| by
    simp only [Function.comp_def, mode_mk]
    fun_prop

/-- *The mode is an eigenfunction* of the linear flow, with eigenvalue $`\langle\mu, \theta\rangle`:
$`f(t +_{\mathrm{v}} x) = \exp(2\pi i\langle\mu, \theta\rangle t) f(x)` for every {lean}`x`. -/
theorem mode_vadd (t : ℝ) (x : FlatTorusFlow Λ θ) :
    mode μ (t +ᵥ x) = exp (2 * π * ⟪(μ : ℂ), θ⟫ * t * I) * mode μ x := by
  obtain ⟨z, rfl⟩ := mk_surjective x
  rw [vadd_mk, mode_mk, mode_mk, ← exp_add, inner_add_right,
    show (t : ℂ) * θ = ((t : ℝ) • θ : ℂ) by simp, real_inner_smul_right]
  congr 1
  push_cast
  ring

/-- *A mode with nonzero eigenvalue is not almost everywhere constant* for any nonzero measure
invariant under the flow. -/
theorem not_exists_ae_eq_const_mode (hθ : ⟪(μ : ℂ), θ⟫ ≠ 0) {ν : Measure (FlatTorusFlow Λ θ)}
    [VAddInvariantMeasure ℝ (FlatTorusFlow Λ θ) ν] (hν : ν ≠ 0) :
    ¬ ∃ c : ℂ, ⇑(mode μ) =ᵐ[ν] Function.const _ c := by
  refine not_exists_ae_eq_const_of_eigenfunction hθ
    (fun t => Filter.Eventually.of_forall fun x => mode_vadd μ t x) fun h0 => hν ?_
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (fun x _ => ?_) (ae_iff.1 h0)
  have := norm_mode μ x
  intro hx
  simp [hx] at this

/-- *Linear flows on flat tori are not weakly mixing.* For a discrete subgroup {lean}`Λ` of
$`\mathbb{C}`, such as a lattice, and a nonzero velocity {lean}`θ`, the linear flow
$`z \mapsto z + t\theta` on $`\mathbb{C} / \Lambda` is not weakly mixing for any nonzero finite
invariant measure, for instance any left-invariant probability measure
({name}`TauCeti.FlatTorusFlow.instVAddInvariantMeasure`). -/
theorem not_isWeaklyMixing [DiscreteTopology Λ] (hθ : θ ≠ 0) (ν : Measure (FlatTorusFlow Λ θ))
    [IsFiniteMeasure ν] [NeZero ν] [VAddInvariantMeasure ℝ (FlatTorusFlow Λ θ) ν] :
    ¬ ν.IsWeaklyMixing := by
  have : IsClosed (Λ : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  -- `Λ.toIntSubmodule` has the same elements as `Λ`, so its subtype is that of `Λ`.
  have : DiscreteTopology Λ.toIntSubmodule := ‹DiscreteTopology Λ›
  obtain ⟨μ, hμ, hμθ⟩ := ZLattice.exists_mem_dual_inner_ne_zero Λ.toIntSubmodule hθ
  intro h
  exact not_exists_ae_eq_const_mode ⟨μ, hμ⟩ hμθ (NeZero.ne ν)
    (h.exists_ae_eq_const_of_eigenfunction (measurable_mode _).aestronglyMeasurable
      fun t => Filter.Eventually.of_forall fun x => mode_vadd _ t x)

end FlatTorusFlow

end TauCeti
