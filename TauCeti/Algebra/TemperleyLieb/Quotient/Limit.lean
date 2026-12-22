/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Quotient.Tower
public import TauCeti.Algebra.Star.StarAlgHom
public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The C⋆-inductive limit of the positive Jones quotients and its trace

For an admissible loop parameter
{forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`δ ∈ jonesLoopParameters`, the quotients
$`Q_n = TL_n / R_n` of the Temperley–Lieb algebras by the trace radicals of a Markov trace are
finite-dimensional C⋆-algebras, and the strand inclusions $`Q_n \to Q_{n+1}` are isometric unital
$`\star`-homomorphisms ({name}`TauCeti.TemperleyLieb.IsMarkovTrace.isometry_quotientStrandIncl`).
This file forms their C⋆-inductive limit $`B_{\delta}` (written
{forward}`TauCeti.TemperleyLieb.IsMarkovTrace.JonesAlgebra` for the Markov trace $`htr`) and puts on
it the limit $`\tau` of the normalised traces $`tr_n = \delta^{-n} T_n`.

The trace $`\tau` is a faithful tracial state with $`\tau \circ \iota_n = tr_n` on each stage, and
it is the only positive functional with this property. Faithfulness makes the GNS representation of
$`B_{\delta}` on $`L^2(B_{\delta}, \tau)` injective. The Jones projections $`p_n \in Q_{n+2}`
satisfy Jones's Markov relation $`\tau(x p_n) = \delta^{-2} \tau(x)` for $`x \in Q_{n+1}` in the
limit as well. This is the tracial C⋆-algebra whose weak closure in the GNS representation carries
the Temperley–Lieb subfactors.

The first-strand shift induces a trace-preserving isometry
{forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.jonesShift)}`jonesShift` of the limit. Its
range is the norm closure of the shifted row of finite quotients, whose weak closure in the trace
representation provides the smaller algebra in the Temperley–Lieb inclusion.

## Main definitions

* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.JonesAlgebra`: the C⋆-inductive limit $`B_{\delta}`
  of the positive Jones quotients along the strand inclusions.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.toJonesAlgebra`: the canonical unital
  $`\star`-homomorphism $`Q_n \to B_{\delta}`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientTracialState`: the normalised trace $`tr_n`
  on $`Q_n` as a positive continuous functional.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.jonesTrace`: the trace $`\tau` on $`B_{\delta}`.

## Main statements

* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.isometry_toJonesAlgebra`: the canonical maps are
  isometric.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.jonesTrace_toJonesAlgebra`: $`\tau` restricts to
  $`tr_n` on $`Q_n`, and {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.eq_jonesTrace` characterises
  it by this.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.isTracialState_jonesTrace`: $`\tau` is a tracial
  state.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.isFaithfulTrace_jonesTrace`: $`\tau` is faithful.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.gnsStarAlgHom_jonesTrace_injective`: the GNS
  representation of $`\tau` is faithful.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.jonesTrace_toJonesAlgebra_mul_jonesProjection`:
  the Markov relation in the limit.

## References

* V. F. R. Jones, _Index for subfactors_, Invent. Math. 72 (1983), 1–25, §§4–5.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, _Coxeter graphs and towers of algebras_,
  MSRI Publications 14, Springer, 1989, §§2.6 and 3.2.
* D. Penneys, _Unitary Quantum Symmetries Lite_, Chapter 4, Sections 4.4–4.5.
-/

public section

noncomputable section

open scoped ComplexOrder CStarAlgebra

namespace TauCeti.TemperleyLieb.IsMarkovTrace

variable {δ : ℝ} [Fact (IsSelfAdjoint (δ : ℂ))]
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ (δ : ℂ) tr)
  [hδ : Fact (δ ∈ jonesLoopParameters)]

/-! ### The normalised quotient traces as tracial states -/

/-- The normalised trace $`tr_n = \delta^{-n} T_n` on the positive Jones quotient $`Q_n`, as a
positive continuous functional for the C⋆-algebra structure of $`Q_n`. It is a faithful tracial
state. -/
def quotientTracialState (n : ℕ) : htr.Quotient n →P[ℂ] ℂ :=
  (PositiveLinearMap.mk₀ (htr.normalizedQuotientTrace hδ.out n).toLinearMap fun x hx ↦ by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    exact (htr.normalizedQuotientTrace hδ.out n).square_nonneg y).toPositiveContinuousLinearMap

/-- {name}`quotientTracialState` evaluates to {name}`normalizedQuotientTrace`. -/
@[simp]
theorem quotientTracialState_apply (n : ℕ) (x : htr.Quotient n) :
    htr.quotientTracialState n x = htr.normalizedQuotientTrace hδ.out n x :=
  (rfl)

/-- The normalised quotient trace is a tracial state. -/
theorem isTracialState_quotientTracialState (n : ℕ) :
    (htr.quotientTracialState n).IsTracialState :=
  PositiveContinuousLinearMap.isTracialState_iff_map_one.mpr
    ⟨by simp, fun x y ↦ by simp [htr.normalizedQuotientTrace_mul_comm]⟩

/-- The normalised quotient trace has norm one. -/
theorem norm_quotientTracialState (n : ℕ) :
    ‖(htr.quotientTracialState n : htr.Quotient n →L[ℂ] ℂ)‖ = 1 :=
  (htr.isTracialState_quotientTracialState n).norm_eq_one

/-- The normalised quotient trace is faithful. -/
theorem isFaithfulTrace_quotientTracialState (n : ℕ) :
    (htr.quotientTracialState n).IsFaithfulTrace :=
  PositiveContinuousLinearMap.isFaithfulTrace_iff.mpr fun x hx ↦ by
    have hmem : x ∈ (htr.normalizedQuotientTrace hδ.out n).nullSubmodule :=
      (StarPositiveFunctional.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero _ x).mpr
        (by rwa [quotientTracialState_apply] at hx)
    rwa [htr.nullSubmodule_normalizedQuotientTrace, Submodule.mem_bot] at hmem

/-! ### The C⋆-inductive limit -/

/-- The *C⋆-algebra of the positive Jones quotients* $`B_{\delta}`: the C⋆-inductive limit of the
quotients $`Q_n = TL_n / R_n` along the strand inclusions, for an admissible loop parameter
{lean}`δ ∈ jonesLoopParameters`. -/
abbrev JonesAlgebra : Type :=
  CStarInductiveLimit htr.Quotient (StarAlgHom.natLERec htr.quotientStrandStarAlgHom)

/-- The canonical unital $`\star`-homomorphism from the quotient $`Q_n` into $`B_{\delta}`. -/
def toJonesAlgebra (n : ℕ) : htr.Quotient n →⋆ₐ[ℂ] htr.JonesAlgebra :=
  CStarInductiveLimit.ofStarAlgHom _ _ n

/-- The canonical map $`Q_n \to B_{\delta}` is the canonical map of the C⋆-inductive limit. -/
theorem coe_toJonesAlgebra (n : ℕ) :
    ⇑(htr.toJonesAlgebra n) =
      CStarInductiveLimit.of htr.Quotient (StarAlgHom.natLERec htr.quotientStrandStarAlgHom) n :=
  CStarInductiveLimit.coe_ofStarAlgHom n

/-- The canonical map $`Q_n \to B_{\delta}` is the canonical map of the C⋆-inductive limit. -/
theorem toJonesAlgebra_apply (n : ℕ) (x : htr.Quotient n) :
    htr.toJonesAlgebra n x =
      CStarInductiveLimit.of htr.Quotient (StarAlgHom.natLERec htr.quotientStrandStarAlgHom) n x :=
  congrFun (htr.coe_toJonesAlgebra n) x

/-- The canonical maps into $`B_{\delta}` are compatible with the strand inclusions. -/
@[simp]
theorem toJonesAlgebra_quotientStrandIncl (n : ℕ) (x : htr.Quotient n) :
    htr.toJonesAlgebra (n + 1) (htr.quotientStrandIncl n x) = htr.toJonesAlgebra n x := by
  rw [toJonesAlgebra_apply, toJonesAlgebra_apply, ← quotientStrandStarAlgHom_apply,
    ← StarAlgHom.natLERec_self_succ htr.quotientStrandStarAlgHom n n.le_succ,
    CStarInductiveLimit.of_f]

/-- The strand inclusions out of every quotient are injective at an admissible loop parameter. -/
private theorem natLERec_injective (m k : ℕ) (h : m ≤ k) :
    Function.Injective (StarAlgHom.natLERec htr.quotientStrandStarAlgHom m k h) :=
  StarAlgHom.natLERec_injective (fun n _ _ hxy ↦ (htr.isometry_quotientStrandIncl n).injective
    (by simpa only [quotientStrandStarAlgHom_apply] using hxy)) m k h

/-- The canonical maps $`Q_n \to B_{\delta}` are isometric. -/
theorem isometry_toJonesAlgebra (n : ℕ) : Isometry (htr.toJonesAlgebra n) := by
  rw [coe_toJonesAlgebra]
  exact CStarInductiveLimit.isometry_of (htr.natLERec_injective n)

/-- The canonical maps $`Q_n \to B_{\delta}` preserve norms. -/
@[simp]
theorem norm_toJonesAlgebra (n : ℕ) (x : htr.Quotient n) : ‖htr.toJonesAlgebra n x‖ = ‖x‖ := by
  rw [toJonesAlgebra_apply]
  exact CStarInductiveLimit.norm_of_of_injective (htr.natLERec_injective n) x

/-- The canonical maps $`Q_n \to B_{\delta}` are injective. -/
theorem toJonesAlgebra_injective (n : ℕ) : Function.Injective (htr.toJonesAlgebra n) :=
  (htr.isometry_toJonesAlgebra n).injective

/-- The images of the quotients are dense in $`B_{\delta}`. -/
theorem dense_iUnion_range_toJonesAlgebra : Dense (⋃ n, Set.range (htr.toJonesAlgebra n)) := by
  simp only [coe_toJonesAlgebra]
  exact CStarInductiveLimit.dense_iUnion_range_of _ _

/-! ### The trace -/

/-- The normalised quotient traces are compatible with the connecting maps of the system. -/
private theorem quotientTracialState_natLERec (m k : ℕ) (h : m ≤ k) (x : htr.Quotient m) :
    htr.quotientTracialState k (StarAlgHom.natLERec htr.quotientStrandStarAlgHom m k h x) =
      htr.quotientTracialState m x := by
  induction k, h using Nat.le_induction with
  | base => rw [StarAlgHom.natLERec_self, StarAlgHom.coe_id, id_eq]
  | succ k hmk ih =>
    rw [StarAlgHom.natLERec_succ _ hmk, StarAlgHom.comp_apply, quotientStrandStarAlgHom_apply,
      ← ih]
    simp

/-- The *trace of $`B_{\delta}`*: the limit of the normalised quotient traces
$`tr_n = \delta^{-n} T_n`. It is a faithful tracial state ({forward}`isTracialState_jonesTrace`,
{forward}`isFaithfulTrace_jonesTrace`). -/
def jonesTrace : htr.JonesAlgebra →P[ℂ] ℂ :=
  CStarInductiveLimit.liftPositiveFunctional htr.quotientTracialState
    htr.quotientTracialState_natLERec fun n ↦ (htr.norm_quotientTracialState n).le

/-- The trace of $`B_{\delta}` restricts to the normalised trace $`tr_n` on $`Q_n`. -/
@[simp]
theorem jonesTrace_toJonesAlgebra (n : ℕ) (x : htr.Quotient n) :
    htr.jonesTrace (htr.toJonesAlgebra n x) = htr.normalizedQuotientTrace hδ.out n x := by
  rw [jonesTrace, toJonesAlgebra_apply, CStarInductiveLimit.liftPositiveFunctional_of,
    quotientTracialState_apply]

/-- *Uniqueness of the trace.* A positive functional on $`B_{\delta}` that restricts to the
normalised trace $`tr_n` on every $`Q_n` is the trace of $`B_{\delta}`. -/
theorem eq_jonesTrace (φ : htr.JonesAlgebra →P[ℂ] ℂ)
    (hφ : ∀ n x, φ (htr.toJonesAlgebra n x) = htr.normalizedQuotientTrace hδ.out n x) :
    φ = htr.jonesTrace :=
  CStarInductiveLimit.eq_liftPositiveFunctional _ _ _ φ fun n x ↦ by
    rw [← toJonesAlgebra_apply, hφ, quotientTracialState_apply]

/-- The trace of $`B_{\delta}` is a tracial state. -/
theorem isTracialState_jonesTrace : htr.jonesTrace.IsTracialState :=
  CStarInductiveLimit.isTracialState_liftPositiveFunctional _ _ _
    htr.isTracialState_quotientTracialState

/-- The trace of $`B_{\delta}` takes the value $`1` at $`1`. -/
@[simp]
theorem jonesTrace_one : htr.jonesTrace 1 = 1 := by
  rw [← _root_.map_one (htr.toJonesAlgebra 0), jonesTrace_toJonesAlgebra,
    normalizedQuotientTrace_one]

/-- The trace of $`B_{\delta}` is tracial. -/
theorem jonesTrace_mul_comm (x y : htr.JonesAlgebra) :
    htr.jonesTrace (x * y) = htr.jonesTrace (y * x) :=
  htr.isTracialState_jonesTrace.map_mul_comm x y

/-- *The trace of $`B_{\delta}` is faithful.* -/
theorem isFaithfulTrace_jonesTrace : htr.jonesTrace.IsFaithfulTrace :=
  CStarInductiveLimit.isFaithfulTrace_liftPositiveFunctional _ _ _
    (fun n ↦ (htr.isTracialState_quotientTracialState n).map_mul_comm)
    htr.isFaithfulTrace_quotientTracialState

/-- *The GNS representation of $`B_{\delta}` on $`L^2(B_{\delta}, \tau)` is faithful.* -/
theorem gnsStarAlgHom_jonesTrace_injective :
    Function.Injective (htr.jonesTrace : htr.JonesAlgebra →ₚ[ℂ] ℂ).gnsStarAlgHom :=
  (PositiveContinuousLinearMap.isFaithfulTrace_iff_gnsNonUnitalStarAlgHom_injective
    htr.jonesTrace_mul_comm).mp htr.isFaithfulTrace_jonesTrace

/-- *Markov relation in $`B_{\delta}`.* For $`x \in Q_{n+1}` and the Jones projection
$`p_n \in Q_{n+2}`, $`\tau(x p_n) = \delta^{-2} \tau(x)`. -/
theorem jonesTrace_toJonesAlgebra_mul_jonesProjection (n : ℕ)
    (x : htr.Quotient (n + 1)) :
    htr.jonesTrace
        (htr.toJonesAlgebra (n + 1) x * htr.toJonesAlgebra (n + 2) (htr.jonesProjection n)) =
      (δ : ℂ)⁻¹ ^ 2 * htr.jonesTrace (htr.toJonesAlgebra (n + 1) x) := by
  rw [← htr.toJonesAlgebra_quotientStrandIncl (n + 1) x, ← map_mul, jonesTrace_toJonesAlgebra,
    jonesTrace_toJonesAlgebra, normalizedQuotientTrace_quotientStrandIncl_mul_jonesProjection,
    normalizedQuotientTrace_quotientStrandIncl]

/-! ### The shift on the C⋆-inductive limit -/

/-- Compatibility of the shifted stage maps with all connecting maps. -/
private theorem toJonesAlgebra_quotientShift_natLERec (i j : ℕ) (h : i ≤ j)
    (x : htr.Quotient i) :
    ((htr.toJonesAlgebra (j + 1)).comp (htr.quotientShiftStarAlgHom j))
        (StarAlgHom.natLERec htr.quotientStrandStarAlgHom i j h x) =
      ((htr.toJonesAlgebra (i + 1)).comp (htr.quotientShiftStarAlgHom i)) x := by
  induction j, h using Nat.le_induction with
  | base => simp [StarAlgHom.natLERec_self]
  | succ j hij ih => rw [StarAlgHom.natLERec_succ _ hij]; simpa using ih

/-- The unital shift endomorphism of the Jones algebra, induced by adding a first strand. -/
def jonesShift : htr.JonesAlgebra →⋆ₐ[ℂ] htr.JonesAlgebra :=
  CStarInductiveLimit.liftStarAlgHom
    (fun n ↦ (htr.toJonesAlgebra (n + 1)).comp (htr.quotientShiftStarAlgHom n))
    htr.toJonesAlgebra_quotientShift_natLERec

/-- The limit shift acts by the quotient shift on each stage. -/
@[simp]
theorem jonesShift_toJonesAlgebra (n : ℕ) (x : htr.Quotient n) :
    htr.jonesShift (htr.toJonesAlgebra n x) =
      htr.toJonesAlgebra (n + 1) (htr.quotientShift n x) := by
  rw [jonesShift, toJonesAlgebra_apply, CStarInductiveLimit.liftStarAlgHom_of,
    StarAlgHom.comp_apply, quotientShiftStarAlgHom_apply]

/-- A unital ⋆-endomorphism of the Jones algebra is the shift if it acts by the
quotient shift on every finite stage. -/
theorem eq_jonesShift (φ : htr.JonesAlgebra →⋆ₐ[ℂ] htr.JonesAlgebra)
    (hφ : ∀ n x, φ (htr.toJonesAlgebra n x) =
      htr.toJonesAlgebra (n + 1) (htr.quotientShift n x)) :
    φ = htr.jonesShift := by
  refine CStarInductiveLimit.starAlgHom_ext fun n ↦ StarAlgHom.ext fun x ↦ ?_
  rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, CStarInductiveLimit.ofStarAlgHom_apply,
    ← toJonesAlgebra_apply, hφ, jonesShift_toJonesAlgebra]

/-- The shift is injective, including for the discrete loop parameters. -/
theorem jonesShift_injective : Function.Injective htr.jonesShift := by
  rw [jonesShift, CStarInductiveLimit.liftStarAlgHom_injective_iff]
  intro i a ha
  have hi : Function.Injective ((htr.toJonesAlgebra (i + 1)).comp
      (htr.quotientShiftStarAlgHom i)) := by
    rw [StarAlgHom.coe_comp,
      ← StarAlgHom.coe_toAlgHom (f := htr.quotientShiftStarAlgHom i),
      quotientShiftStarAlgHom_toAlgHom]
    exact (htr.toJonesAlgebra_injective (i + 1)).comp (htr.isometry_quotientShift i).injective
  have ha0 := hi (ha.trans (map_zero _).symm)
  rw [ha0, map_zero]

/-- The shift is an isometric embedding of the Jones algebra into itself. -/
theorem isometry_jonesShift : Isometry htr.jonesShift :=
  NonUnitalStarAlgHom.isometry _ htr.jonesShift_injective

/-- The Jones shift preserves norms. -/
@[simp↓]
theorem norm_jonesShift (x : htr.JonesAlgebra) : ‖htr.jonesShift x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map _ htr.jonesShift_injective x

/-- The shift preserves the faithful normalized trace on the Jones algebra. -/
@[simp↓]
theorem jonesTrace_jonesShift (x : htr.JonesAlgebra) :
    htr.jonesTrace (htr.jonesShift x) = htr.jonesTrace x := by
  have h := htr.eq_jonesTrace
    (htr.jonesTrace.comp (.ofClass htr.jonesShift.toNonUnitalStarAlgHom))
    (fun n a ↦ by simp)
  simpa using DFunLike.congr_fun h x

/-- The shifted algebra is the norm closure of the union of the shifted finite stages. -/
theorem range_jonesShift :
    Set.range htr.jonesShift = closure (⋃ n,
      Set.range fun x ↦ htr.toJonesAlgebra (n + 1) (htr.quotientShift n x)) := by
  rw [jonesShift, CStarInductiveLimit.range_liftStarAlgHom]
  simp only [StarAlgHom.coe_comp, Function.comp_def, quotientShiftStarAlgHom_apply]

end TauCeti.TemperleyLieb.IsMarkovTrace
