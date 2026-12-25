/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation-invariance in {name (full := MeasureTheory.Lp)}`Lp`, and the class functions

Conjugation $`g \mapsto h \cdot g \cdot h^{-1}` on a group is left translation followed by right
translation, so a measure that is invariant under both is invariant under conjugation. Normalized
Haar measure on a compact group is such a measure, which is what makes "class function" a meaningful
condition on an almost-everywhere equivalence class.

This file records that invariance as the two typeclasses Mathlib's machinery consumes: the
conjugation action of {forward_lean}`ConjAct G` on $`G` is measurable and measure-preserving, so
Mathlib's {name}`DomMulAct` action supplies an isometric action of {forward_lean}`(ConjAct G)ᵈᵐᵃ` on
$`\operatorname{Lp}(E, p, \mu)` by precomposition, $`(c \cdot f)(g) = f(h \cdot g \cdot h^{-1})`.
The *class functions* {forward (full := TauCeti.classFunctionLp)}`classFunctionLp` are the vectors
that action fixes: a closed submodule, since each conjugation acts by an isometry.

Only conjugation-invariance,
{forward_lean}`MeasureTheory.SMulInvariantMeasure (ConjAct G) G μ`, is asked of $`\mu` for that
theory; two-sided translation invariance appears just once, as the hypothesis under which
{forward}`TauCeti.instSMulInvariantMeasureConjAct` supplies it.

The statements about the conjugation action itself (its measurability, its invariant measures and
its action on {name (full := MeasureTheory.Lp)}`Lp`) need only a {name}`DivInvMonoid`, the level at
which Mathlib defines that action; the class functions are developed over a group.

The condition is on the _class_, not on a representative, and that is the point of packaging it this
way rather than as a pointwise slogan: pointwise conjugation-invariance of a function is not stable
under changing it on a null set, so it does not descend to {name (full := MeasureTheory.Lp)}`Lp` at
all. What descends is {forward}`TauCeti.mem_classFunctionLp_iff_ae`, invariance up to a null set.

## Main definitions

* {forward}`TauCeti.classFunctionLp`: the class functions in $`\operatorname{Lp}(E, p, \mu)`, a
  submodule.
* {forward}`TauCeti.conjLpₗᵢ`: conjugation by a fixed element, as a linear isometric equivalence of
  $`\operatorname{Lp}(E, p, \mu)`. This is the same operation as the
  {forward_lean}`(ConjAct G)ᵈᵐᵃ`-action; for $`p = 2`, the bundled linear isometry gives
  inner-product preservation through
  {name (scope := "Mathlib.Analysis.InnerProductSpace.LinearMap")}`LinearIsometry.inner_map_map`.

## Main statements

* {forward}`TauCeti.instMeasurableConstSMulConjAct` and
  {forward}`TauCeti.instSMulInvariantMeasureConjAct`: the two instances that unlock
  {name}`DomMulAct`'s action on {name (full := MeasureTheory.Lp)}`Lp`, the second deriving
  conjugation-invariance from two-sided translation invariance.
* {forward}`TauCeti.measurePreserving_conj`: conjugation preserves a conjugation-invariant measure,
  stated through the group operation.
* {forward}`TauCeti.conjAct_smul_Lp_ae_eq`: the induced action on
  {name (full := MeasureTheory.Lp)}`Lp` is precomposition with conjugation.
* {forward}`TauCeti.compMeasurePreserving_conj_eq_smul`: precomposition with conjugation is that
  action.
* {forward}`TauCeti.mem_classFunctionLp_iff_ae`: membership read on representatives, as invariance
  almost everywhere.
* {forward}`TauCeti.isClosed_classFunctionLp`: the class functions are a closed subspace, hence
  ({forward}`TauCeti.instCompleteSpaceClassFunctionLp`) complete.
* {forward}`TauCeti.mem_classFunctionLp_of_ae_eq_of_conj_invariant`: a pointwise invariant
  representative makes a class function.
* {forward}`TauCeti.conjLpₗᵢ_apply_of_mem_classFunctionLp`: a class function is fixed by every
  conjugation isometry.

The compact-group specialization -- that the character of a continuous representation is a class
function in $`L^2(G)` -- is in
{module -checked}`TauCeti.RepresentationTheory.Compact.ClassFunctionLp`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure G}

section DivInvMonoid

variable [DivInvMonoid G] [MeasurableMul G]

/-- Conjugation by a fixed element is measurable, so the conjugation action of {lean}`ConjAct G` on
{lean}`G` has measurable orbit maps. -/
instance instMeasurableConstSMulConjAct : MeasurableConstSMul (ConjAct G) G where
  measurable_const_smul c := by
    simp only [ConjAct.smul_def]
    exact (measurable_id.const_mul _).mul_const _

/-- *A two-sided invariant measure is invariant under conjugation.* -/
instance instSMulInvariantMeasureConjAct [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] :
    SMulInvariantMeasure (ConjAct G) G μ where
  measure_preimage_smul c s hs := by
    simp only [ConjAct.smul_def]
    exact ((measurePreserving_mul_right μ (ConjAct.ofConjAct c)⁻¹).comp
      (measurePreserving_mul_left μ (ConjAct.ofConjAct c))).measure_preimage hs.nullMeasurableSet

/-- *Conjugation preserves a conjugation-invariant measure*, stated in terms of the group operation
rather than the action of {lean}`ConjAct G`. Bi-invariant measures are the intended source of the
hypothesis ({name}`TauCeti.instSMulInvariantMeasureConjAct`). -/
theorem measurePreserving_conj (μ : Measure G) [SMulInvariantMeasure (ConjAct G) G μ] (h : G) :
    MeasurePreserving (fun g ↦ h * g * h⁻¹) μ μ :=
  measurePreserving_smul (ConjAct.toConjAct h) μ

variable [SMulInvariantMeasure (ConjAct G) G μ]

/-- The action of {lean}`(ConjAct G)ᵈᵐᵃ` on {lean}`Lp E p μ` is precomposition with conjugation: the
class of {lean}`f` is sent to the class of {lean}`fun g ↦ f (h * g * h⁻¹)`. -/
theorem conjAct_smul_Lp_ae_eq (h : G) (f : Lp E p μ) :
    DomMulAct.mk (ConjAct.toConjAct h) • f =ᵐ[μ] fun g ↦ f (h * g * h⁻¹) := by
  simpa only [Equiv.symm_apply_apply, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] using
    DomMulAct.smul_Lp_ae_eq (DomMulAct.mk (ConjAct.toConjAct h)) f

/-- *Precomposition by conjugation is the {lean}`(ConjAct G)ᵈᵐᵃ`-action.* -/
@[simp]
theorem compMeasurePreserving_conj_eq_smul (h : G) (f : Lp E p μ) :
    Lp.compMeasurePreserving (fun g ↦ h * g * h⁻¹) (measurePreserving_conj μ h) f =
      DomMulAct.mk (ConjAct.toConjAct h) • f :=
  Lp.ext ((Lp.coeFn_compMeasurePreserving f (measurePreserving_conj μ h)).trans
    (conjAct_smul_Lp_ae_eq h f).symm)

end DivInvMonoid

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

section Group

variable [Group G] [MeasurableMul G] [SMulInvariantMeasure (ConjAct G) G μ]

/-- *The class functions in {name}`Lp`.* The submodule of {lean}`Lp E p μ` fixed by every
conjugation, for a conjugation-invariant measure {lean}`μ` on a group {lean}`G`.

Invariance is a condition on the _class_, not on a representative: an element of {name}`Lp` is a
class function exactly when each of its conjugates agrees with it almost everywhere
({forward}`TauCeti.mem_classFunctionLp_iff_ae`). Asking instead for a pointwise identity would not
define a submodule of {name}`Lp` at all, since it is not stable under changing a representative on a
null set. -/
def classFunctionLp (𝕜 E : Type*) [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (p : ℝ≥0∞) (μ : Measure G) [SMulInvariantMeasure (ConjAct G) G μ] :
    Submodule 𝕜 (Lp E p μ) where
  carrier := {f | ∀ c : (ConjAct G)ᵈᵐᵃ, c • f = f}
  add_mem' hf hg c := by rw [DomMulAct.smul_Lp_add, hf c, hg c]
  zero_mem' c := DomMulAct.smul_Lp_zero c
  smul_mem' a _ hf c := by rw [smul_comm, hf c]

variable {𝕜} in
/-- Membership of {name}`classFunctionLp` is invariance under the action of {lean}`(ConjAct G)ᵈᵐᵃ`.
-/
@[simp]
theorem mem_classFunctionLp_iff {f : Lp E p μ} :
    f ∈ classFunctionLp 𝕜 E p μ ↔ ∀ c : (ConjAct G)ᵈᵐᵃ, c • f = f :=
  Iff.rfl

variable {𝕜} in
/-- *Membership of {name}`classFunctionLp`, read on representatives.*  A class lies in
{name}`classFunctionLp` exactly when each of its conjugates agrees with it almost everywhere. -/
theorem mem_classFunctionLp_iff_ae {f : Lp E p μ} :
    f ∈ classFunctionLp 𝕜 E p μ ↔ ∀ h : G, (fun g ↦ f (h * g * h⁻¹)) =ᵐ[μ] f := by
  constructor
  · intro hf h
    refine ((conjAct_smul_Lp_ae_eq h f).symm.trans ?_)
    rw [hf (DomMulAct.mk (ConjAct.toConjAct h))]
  · intro hf c
    obtain ⟨a, rfl⟩ := DomMulAct.mk.surjective c
    obtain ⟨h, rfl⟩ := ConjAct.toConjAct.surjective a
    exact Lp.ext ((conjAct_smul_Lp_ae_eq h f).trans (hf h))

section Topology

-- Only the statements in this section need `1 ≤ p`, for the norm topology on `Lp E p μ`;
-- membership of `classFunctionLp` is an algebraic condition, meaningful for every exponent.
variable [Fact (1 ≤ p)]

/-- *The class functions form a closed subspace.* -/
theorem isClosed_classFunctionLp : IsClosed (classFunctionLp 𝕜 E p μ : Set (Lp E p μ)) := by
  have : (classFunctionLp 𝕜 E p μ : Set (Lp E p μ)) =
      ⋂ c : (ConjAct G)ᵈᵐᵃ, {f : Lp E p μ | c • f = f} := by
    ext f
    simp
  rw [this]
  exact isClosed_iInter fun c ↦ isClosed_eq (continuous_const_smul c) continuous_id

/-- *The class functions are complete.*  In particular {lean}`classFunctionLp 𝕜 𝕜 2 μ` is a Hilbert
space for {lean}`RCLike 𝕜`. -/
instance instCompleteSpaceClassFunctionLp [CompleteSpace E] :
    CompleteSpace (classFunctionLp 𝕜 E p μ) :=
  (isClosed_classFunctionLp 𝕜).completeSpace_coe

end Topology

/-- *A genuinely invariant representative makes a class function.* If some representative {lean}`F`
of {lean}`f` is constant on conjugacy classes on the nose, then {lean}`f` is a class function. -/
theorem mem_classFunctionLp_of_ae_eq_of_conj_invariant {f : Lp E p μ} {F : G → E} (hF : ⇑f =ᵐ[μ] F)
    (hFconj : ∀ g h : G, F (h * g * h⁻¹) = F g) : f ∈ classFunctionLp 𝕜 E p μ := by
  refine mem_classFunctionLp_iff_ae.2 fun h ↦ ?_
  refine ((measurePreserving_conj μ h).quasiMeasurePreserving.ae_eq_comp hF).trans ?_
  exact Filter.EventuallyEq.trans (.of_eq (funext fun g ↦ hFconj g h)) hF.symm

/-- A constant is a class function. -/
theorem const_mem_classFunctionLp [IsFiniteMeasure μ] (a : E) :
    Lp.const p μ a ∈ classFunctionLp 𝕜 E p μ :=
  fun c ↦ DomMulAct.smul_Lp_const c a

section Isometry

variable [Fact (1 ≤ p)]

/-- *Conjugation by a fixed element, as a linear isometric equivalence of {lean}`Lp E p μ`.* It
agrees with the action of {lean}`(ConjAct G)ᵈᵐᵃ`
({name}`TauCeti.compMeasurePreserving_conj_eq_smul`), is represented by precomposition with
conjugation ({forward}`TauCeti.coeFn_conjLpₗᵢ`), and its inverse is conjugation by $`h^{-1}`. For
$`p = 2`, the underlying linear isometry records inner-product preservation through
{name (scope := "Mathlib.Analysis.InnerProductSpace.LinearMap")}`LinearIsometry.inner_map_map`. -/
noncomputable def conjLpₗᵢ (h : G) : Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_conj μ h)
    (measurePreserving_conj μ h⁻¹)
    (.of_eq (funext fun g ↦ by simp [mul_assoc]))

variable {𝕜}

/-- Conjugation as an isometric equivalence applies by {name}`Lp.compMeasurePreserving`. -/
@[simp]
theorem conjLpₗᵢ_apply (h : G) (f : Lp E p μ) :
    conjLpₗᵢ 𝕜 h f = Lp.compMeasurePreserving (fun g ↦ h * g * h⁻¹)
      (measurePreserving_conj μ h) f :=
  Lp.compMeasurePreservingₗᵢEquiv_apply 𝕜 _ _ _ f

/-- The conjugation isometry is represented by {lean}`fun g ↦ f (h * g * h⁻¹)`. -/
theorem coeFn_conjLpₗᵢ (h : G) (f : Lp E p μ) : conjLpₗᵢ 𝕜 h f =ᵐ[μ] fun g ↦ f (h * g * h⁻¹) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_conj μ h)
    (measurePreserving_conj μ h⁻¹) _ f

/-- The inverse of conjugation by {lean}`h` is conjugation by $`h^{-1}`. -/
@[simp]
theorem conjLpₗᵢ_symm (h : G) :
    (conjLpₗᵢ (E := E) (p := p) (μ := μ) 𝕜 h).symm =
      conjLpₗᵢ (E := E) (p := p) (μ := μ) 𝕜 h⁻¹ := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, conjLpₗᵢ_apply, conjLpₗᵢ_apply]
  exact (Lp.leftInverse_compMeasurePreserving (E := E) (p := p)
    (measurePreserving_conj μ h⁻¹) (measurePreserving_conj μ h)
    (.of_eq (funext fun g ↦ by simp [mul_assoc])) f).symm

/-- *A class function is fixed by every conjugation isometry.*  This is the definition of
{name}`TauCeti.classFunctionLp`, read on the bundled operation. -/
theorem conjLpₗᵢ_apply_of_mem_classFunctionLp {f : Lp E p μ} (hf : f ∈ classFunctionLp 𝕜 E p μ)
    (h : G) : conjLpₗᵢ 𝕜 h f = f :=
  Lp.ext ((coeFn_conjLpₗᵢ h f).trans (mem_classFunctionLp_iff_ae.1 hf h))

end Isometry

end Group

/-- On a commutative group every element of {name}`Lp` is a class function: conjugation is trivial.
-/
theorem classFunctionLp_eq_top_of_commGroup [CommGroup G] [MeasurableMul G]
    [SMulInvariantMeasure (ConjAct G) G μ] : classFunctionLp 𝕜 E p μ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_classFunctionLp_of_ae_eq_of_conj_invariant 𝕜 .rfl fun g h ↦ by
    rw [mul_comm h, mul_inv_cancel_right]

end TauCeti
