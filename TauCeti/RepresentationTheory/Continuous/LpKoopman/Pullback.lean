/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.RepresentationTheory.Continuous.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^p` pullback representation of a measure-preserving monoid action

Let a monoid $`M` act on a measurable space $`X`, preserving a measure $`\mu`: $`h\mu`, stating
{name}`MeasureTheory.MeasurePreserving` for $`(m \cdot \cdot)` from $`\mu` to $`\mu`, for every
$`m`. The Koopman operator of $`m` on $`\operatorname{Lp}(E, p, \mu)` is the pullback
$`C_m f = f \circ (m \cdot \cdot)`, Mathlib's
{name (full := MeasureTheory.Lp.compMeasurePreservingₗᵢ)}`Lp.compMeasurePreservingₗᵢ`. Pullbacks
compose in the reverse order, $`C_{m \cdot n} = C_n \circ C_m`, so $`op m \mapsto C_m` is a
representation of the opposite monoid $`M^{mop}` by isometries, {forward}`TauCeti.lpPullback` with
arguments 𝕜, E, p, μ, hμ. Its invariant vectors are the classes $`f` with $`f (m \cdot x) = f x`
almost everywhere for every $`m`. For a group, the usual representation
{name (scope := "TauCeti.RepresentationTheory.Continuous.LpKoopman")}`TauCeti.lpKoopman`,
$`\pi(g) f = f \circ (g^{-1} \cdot \cdot)`, is defined as the restriction of this one along
$`g \mapsto op g^{-1}`, so that $`\pi(g) = C_{g^{-1}}`
({name (scope := "TauCeti.RepresentationTheory.Continuous.LpKoopman")}`TauCeti.lpKoopman_apply_eq_lpPullback`).

## Main definitions

* {forward}`TauCeti.lpPullback` with arguments 𝕜, E, p, μ, hμ: the representation
  $`op m \mapsto (f \mapsto f \circ (m \cdot \cdot))` of $`M^{mop}` on
  $`\operatorname{Lp}(E, p, \mu)`.

## Main results

* {forward}`TauCeti.lpPullback_op_mul`: $`C_{m \cdot n} = C_n \circ C_m`.
* {forward}`TauCeti.norm_lpPullback_apply`: each $`C_m` is an isometry.
* {forward}`TauCeti.mem_invariants_lpPullback_iff`: the invariant vectors.
-/

public section

namespace TauCeti

open MeasureTheory MulOpposite
open scoped ENNReal

variable {M X 𝕜 E : Type*} [Monoid M] [MulAction M X] [MeasurableSpace X] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) (hμ : ∀ m : M, MeasurePreserving (m • ·) μ μ)

variable (𝕜 E) in
/-- The $`L^p` pullback representation of a measure-preserving monoid action: the opposite monoid
acts by the Koopman operators $`C_m f = f \circ (m \cdot \cdot)`. -/
noncomputable def lpPullback : ContRepresentation 𝕜 Mᵐᵒᵖ (Lp E p μ) :=
  .ofMonoidHom
    { toFun m := (Lp.compMeasurePreservingₗᵢ 𝕜 (m.unop • ·) (hμ m.unop)).toContinuousLinearMap
      map_one' := by
        ext f : 1
        simp only [unop_one, one_smul, LinearIsometry.coe_toContinuousLinearMap,
          Lp.compMeasurePreservingₗᵢ_apply, one_apply_eq_self]
        exact Lp.compMeasurePreserving_id_apply f
      map_mul' m n := by
        ext f : 1
        have : (fun x : X ↦ (m * n).unop • x) = (n.unop • ·) ∘ (m.unop • ·) := by
          ext x
          simp [mul_smul]
        simp only [LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply,
          mul_apply_eq_comp, this]
        exact Lp.compMeasurePreserving_comp_apply f (hμ n.unop) (hμ m.unop) }

variable {p μ hμ}

/-- $`C_m` is the pullback along $`x \mapsto m \cdot x`. -/
theorem lpPullback_apply (m : Mᵐᵒᵖ) (f : Lp E p μ) :
    lpPullback 𝕜 E p μ hμ m f = Lp.compMeasurePreserving (m.unop • ·) (hμ m.unop) f :=
  (rfl)

/-- $`(C_m f)(x) = f (m \cdot x)` for almost every $`x`. -/
theorem coeFn_lpPullback (m : Mᵐᵒᵖ) (f : Lp E p μ) :
    lpPullback 𝕜 E p μ hμ m f =ᵐ[μ] fun x ↦ f (m.unop • x) :=
  Lp.coeFn_compMeasurePreserving f (hμ m.unop)

/-- *Pullbacks compose in the reverse order.* $`C_{m \cdot n} = C_n \circ C_m`. -/
theorem lpPullback_op_mul (m n : M) (f : Lp E p μ) :
    lpPullback 𝕜 E p μ hμ (op (m * n)) f =
      lpPullback 𝕜 E p μ hμ (op n) (lpPullback 𝕜 E p μ hμ (op m) f) := by
  rw [op_mul, map_mul, mul_apply_eq_comp]

/-- Each $`C_m` is an isometry. -/
@[simp]
theorem norm_lpPullback_apply (m : Mᵐᵒᵖ) (f : Lp E p μ) : ‖lpPullback 𝕜 E p μ hμ m f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (hμ m.unop)

/-- $`C_m` sends the indicator of a measurable set {lean}`A` to the indicator of
$`(m \cdot \cdot)^{-1}(A)`. -/
theorem lpPullback_indicatorConstLp {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : E)
    (m : Mᵐᵒᵖ) :
    lpPullback 𝕜 E p μ hμ m (indicatorConstLp p hA hμA c) =
      indicatorConstLp p (hA.preimage (hμ m.unop).measurable)
        (by rwa [(hμ m.unop).measure_preimage hA.nullMeasurableSet]) c :=
  Lp.indicatorConstLp_compMeasurePreserving hA hμA c (hμ m.unop)

/-- *The invariants of the pullback representation.* A class $`f \in L^p` is fixed by every $`C_m`
exactly when $`f (m \cdot x) = f x` for almost every $`x`, for every $`m`. -/
theorem mem_invariants_lpPullback_iff {f : Lp E p μ} :
    f ∈ (lpPullback 𝕜 E p μ hμ).invariants ↔ ∀ m : M, (fun x ↦ f (m • x)) =ᵐ[μ] f := by
  rw [ContRepresentation.mem_invariants, opEquiv.symm.forall_congr_left]
  refine forall_congr' fun m ↦ ?_
  rw [Lp.ext_iff]
  exact (coeFn_lpPullback (𝕜 := 𝕜) (hμ := hμ) (op m) f).congr_left

end TauCeti
