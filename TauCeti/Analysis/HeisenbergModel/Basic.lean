/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Complex.Order
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import scripts.DocRoles

set_option doc.verso true

/-!
# Heisenberg data, vacua and multipliers

Let $`W` be an abelian topological group. A _Heisenberg datum_ on $`W` is a continuous function
$`\beta : W \to W \to \mathbb{C}`, multiplicative in each variable, with values of modulus one and
$`\beta x x = 1`: the commutator pairing of a Heisenberg group over $`W`. A _representation_ of
$`\beta` on a complex normed space $`X` is a jointly continuous family of linear isometries
$`\varrho x` with $`\varrho(x)(\varrho(y)(v)) = \beta(x, y) \cdot \varrho(x + y)(v)`.

For a measure $`\mu` on $`W`, a _vacuum_ is a continuous, integrable, even, real-valued function
$`e` with $`e(0) = 1` that satisfies the twisted convolution identity
$`\int e(z) \, \beta(z, y) \, \beta(z + y, x) \, e(x - (z + y)) \, d\mu(z) = e(y) \, e(x)`. It plays
the part of the matrix coefficient of a vacuum vector: a Gaussian at the real places, or a twisted
lattice indicator at the finite places. A vacuum has $`L^2` norm one and is bounded by one.

A group $`G` acting on $`W` by automorphisms that preserve $`\beta` and $`\mu` carries
_multipliers_: continuous functions $`\Delta : G \to \mathbb{C}` with $`\Delta 1 = 1` and
$`\Delta(g^{-1}) = \operatorname{conj}(\Delta(g))`. The _cocycle_ of $`\Delta` for a vacuum $`e` is
the scalar
$`c(g, h) = \Delta(g) \, \Delta(h) \, \Delta((g h)^{-1}) \iint e(h \cdot x) \, e((g h) \cdot y) \, \beta(x, y) \, e(x + y)`,
which measures the failure of the Weil operators of $`\Delta` to multiply
({name (scope := "TauCeti.Analysis.HeisenbergModel.WeilOperators")}`TauCeti.ReproducingModel.weilOp_inv_mul_weilOp_mul_weilOp`).

## Main definitions

* {forward}`TauCeti.HeisenbergDatum` on $`W`: a Heisenberg datum on $`W`.
* {forward}`TauCeti.HeisenbergDatum.prod`: the product
  $`\beta_1 \boxtimes \beta_2((x_1, x_2), (y_1, y_2)) = \beta_1(x_1, y_1) \cdot \beta_2(x_2, y_2)`
  of two Heisenberg data, a Heisenberg datum on $`W_1 \times W_2`.
* {forward}`TauCeti.HeisenbergDatum.Representation`: a representation of $`\beta` on $`X`.
* {forward}`TauCeti.HeisenbergDatum.Representation.conj`: the transport
  $`x \mapsto U \circ \varrho x \circ U^{-1}` of a representation $`\varrho` along a linear isometry
  equivalence $`U`.
* {forward}`TauCeti.HeisenbergDatum.IsVacuum`: $`e` is a vacuum for $`\beta` and $`\mu`.
* {forward}`TauCeti.HeisenbergDatum.Multiplier`: a multiplier for an action of $`G` that preserves
  $`\beta` and $`\mu`, and {forward}`TauCeti.HeisenbergDatum.Multiplier.cocycle`, its cocycle for a
  vacuum.

## Main results

* {forward}`TauCeti.HeisenbergDatum.IsVacuum.integral_norm_sq_eq_one`,
  {forward}`TauCeti.HeisenbergDatum.IsVacuum.norm_le_one`: a vacuum has $`L^2` norm one and modulus
  at most one.
* {forward}`TauCeti.HeisenbergDatum.IsVacuum.map_apply`: the identity and complex conjugation fix
  the values of a vacuum.
* {forward}`TauCeti.HeisenbergDatum.IsVacuum.isNegInvariant`: on a second countable group, a
  translation invariant measure carrying a vacuum is invariant under negation.
* {forward}`TauCeti.HeisenbergDatum.Representation.apply_apply_comm`: the commutation relation
  $`\varrho(x)(\varrho(y)(v)) = \beta(x, y)^2 \cdot \varrho(y)(\varrho(x)(v))`.
* {forward}`TauCeti.HeisenbergDatum.Representation.topologicalClosure_span_mem_invtSubmodule`: the
  closed span of an orbit $`\varrho y \xi` is invariant under every $`\varrho x`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/Lib/Weil/Construction/HeisenbergModel.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Weil/Construction/HeisenbergModel.lean)
(the source's Heisenberg structure, its representation structure, its vacuum class, its multiplier
action, its lemma that a vacuum has $`L^2` norm one, its lemma that a vacuum is bounded by one).
Here the cocycle is a function of the multiplier rather than a parameter of the action, and the
vacuum class takes its measure and function as ordinary arguments.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.
* S. Kudla, _Notes on the local theta correspondence_, lectures at the European School in Group
  Theory (1996).
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

/-- A _Heisenberg datum_ on an abelian topological group {lean}`W`: a continuous function
$`\beta : W \to W \to \mathbb{C}`, multiplicative in each variable, with values of modulus one and
$`\beta x x = 1`. -/
structure HeisenbergDatum (W : Type*) [AddCommGroup W] [TopologicalSpace W] where
  /-- The pairing $`\beta x y`. -/
  toFun : W → W → ℂ
  map_add_left' (x x' y : W) : toFun (x + x') y = toFun x y * toFun x' y
  map_add_right' (x y y' : W) : toFun x (y + y') = toFun x y * toFun x y'
  apply_self' (x : W) : toFun x x = 1
  norm_apply' (x y : W) : ‖toFun x y‖ = 1
  continuous_uncurry' : Continuous fun p : W × W ↦ toFun p.1 p.2

namespace HeisenbergDatum

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]

instance : FunLike (HeisenbergDatum W) W (W → ℂ) where
  coe := toFun
  coe_injective β β' h := by cases β; cases β'; congr

variable (β : HeisenbergDatum W) (x x' y y' : W)

@[ext]
theorem ext {β β' : HeisenbergDatum W} (h : ∀ x y, β x y = β' x y) : β = β' :=
  DFunLike.ext _ _ fun x ↦ funext (h x)

@[simp]
theorem toFun_eq_coe : β.toFun = β := rfl

theorem map_add_left : β (x + x') y = β x y * β x' y := β.map_add_left' x x' y

theorem map_add_right : β x (y + y') = β x y * β x y' := β.map_add_right' x y y'

@[simp]
theorem apply_self : β x x = 1 := β.apply_self' x

@[simp]
theorem norm_apply : ‖β x y‖ = 1 := β.norm_apply' x y

theorem continuous_uncurry : Continuous fun p : W × W ↦ β p.1 p.2 := β.continuous_uncurry'

@[simp]
theorem enorm_apply : ‖β x y‖ₑ = 1 := by
  rw [← ofReal_norm, β.norm_apply, ENNReal.ofReal_one]

@[fun_prop]
theorem continuous_apply_apply {α : Type*} [TopologicalSpace α] {f g : α → W} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a ↦ β (f a) (g a) :=
  β.continuous_uncurry.comp (hf.prodMk hg)

@[simp]
theorem apply_ne_zero : β x y ≠ 0 := by simp [← norm_pos_iff]

@[simp]
theorem zero_apply : β 0 y = 1 := by simpa using β.map_add_left 0 0 y

/-- A Heisenberg datum is alternating: {lean}`β x y * β y x = 1`. -/
@[simp]
theorem apply_mul_apply_swap : β x y * β y x = 1 := by
  have h := β.apply_self (x + y)
  rwa [map_add_left, map_add_right, map_add_right, apply_self, apply_self, one_mul, mul_one] at h

@[simp]
theorem apply_zero : β y 0 = 1 := by simpa using β.apply_mul_apply_swap 0 y

@[simp]
theorem neg_apply : β (-x) y = β y x := by
  have h : β x y * β (-x) y = 1 := by rw [← map_add_left, add_neg_cancel, zero_apply]
  exact inv_unique h (β.apply_mul_apply_swap x y)

@[simp]
theorem apply_neg : β x (-y) = β y x := by rw [← neg_apply, neg_neg]

theorem map_sub_right : β x (y - y') = β x y * β y' x := by
  rw [sub_eq_add_neg, map_add_right, apply_neg]

theorem map_sub_left : β (x - x') y = β x y * β y x' := by
  rw [sub_eq_add_neg, map_add_left, neg_apply]

@[simp]
theorem conj_apply : conj (β x y) = β y x := by
  rw [← Complex.inv_eq_conj (β.norm_apply x y)]
  exact inv_eq_of_mul_eq_one_right (β.apply_mul_apply_swap x y)

/-- The phase {lean}`β x y` cancels against its conjugate:
$`\beta(x, y) \cdot a \cdot \operatorname{conj}(\beta(x, y) \cdot b) = a \cdot \operatorname{conj}(b)`.
-/
theorem mul_mul_conj_mul (a b : ℂ) : β x y * a * conj (β x y * b) = a * conj b := by
  rw [map_mul, conj_apply, mul_mul_mul_comm, apply_mul_apply_swap, one_mul]

/-- The phase {lean}`β x y` cancels against its conjugate:
$`\operatorname{conj}(\beta(x, y) \cdot a) \cdot (\beta(x, y) \cdot b) = \operatorname{conj}(a) \cdot b`.
-/
theorem conj_mul_mul_mul (a b : ℂ) : conj (β x y * a) * (β x y * b) = conj a * b := by
  rw [mul_comm, mul_mul_conj_mul, mul_comm]

/-- The product
$`\beta_1 \boxtimes \beta_2((x_1, x_2), (y_1, y_2)) = \beta_1(x_1, y_1) \cdot \beta_2(x_2, y_2)` of
two Heisenberg data, a Heisenberg datum on $`W_1 \times W_2`. -/
def prod {W₁ W₂ : Type*} [AddCommGroup W₁] [TopologicalSpace W₁] [AddCommGroup W₂]
    [TopologicalSpace W₂] (β₁ : HeisenbergDatum W₁) (β₂ : HeisenbergDatum W₂) :
    HeisenbergDatum (W₁ × W₂) where
  toFun x y := β₁ x.1 y.1 * β₂ x.2 y.2
  map_add_left' x x' y := by
    rw [Prod.fst_add, Prod.snd_add, map_add_left, map_add_left]
    ring
  map_add_right' x y y' := by
    rw [Prod.fst_add, Prod.snd_add, map_add_right, map_add_right]
    ring
  apply_self' x := by rw [apply_self, apply_self, mul_one]
  norm_apply' x y := by rw [norm_mul, norm_apply, norm_apply, mul_one]
  continuous_uncurry' := by fun_prop

@[simp]
theorem prod_apply {W₁ W₂ : Type*} [AddCommGroup W₁] [TopologicalSpace W₁] [AddCommGroup W₂]
    [TopologicalSpace W₂] (β₁ : HeisenbergDatum W₁) (β₂ : HeisenbergDatum W₂) (x y : W₁ × W₂) :
    β₁.prod β₂ x y = β₁ x.1 y.1 * β₂ x.2 y.2 :=
  (rfl)

/-- A _representation_ of a Heisenberg datum {lean}`β` on a complex normed space {lean}`X`: linear
isometries $`\varrho x`, jointly continuous in $`(x, v)`, with
$`\varrho(x)(\varrho(y)(v)) = \beta(x, y) \cdot \varrho(x + y)(v)`.
-/
structure Representation (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The operator $`\varrho x`. -/
  toFun : W → X →L[ℂ] X
  apply_apply' (x y : W) (v : X) : toFun x (toFun y v) = β x y • toFun (x + y) v
  norm_apply' (x : W) (v : X) : ‖toFun x v‖ = ‖v‖
  continuous_uncurry' : Continuous fun p : W × X ↦ toFun p.1 p.2

namespace Representation

variable {β} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (ϱ : β.Representation X)
  (v : X)

instance : CoeFun (β.Representation X) fun _ ↦ W → X →L[ℂ] X := ⟨toFun⟩

theorem apply_apply : ϱ x (ϱ y v) = β x y • ϱ (x + y) v := ϱ.apply_apply' x y v

/-- *The commutation relation*: {lean}`ϱ x` and {lean}`ϱ y` commute up to the phase
{lean}`β x y ^ 2`. -/
theorem apply_apply_comm : ϱ x (ϱ y v) = β x y ^ 2 • ϱ y (ϱ x v) := by
  rw [apply_apply, apply_apply, smul_smul, add_comm y x, sq, mul_assoc,
    β.apply_mul_apply_swap, mul_one]

/-- If {lean}`β x y = 1`, the operators {lean}`ϱ x` and {lean}`ϱ y` compose without a phase:
{lean}`ϱ (x + y) v = ϱ x (ϱ y v)`. -/
theorem apply_add_of_apply_eq_one {x y : W} (h : β x y = 1) (v : X) :
    ϱ (x + y) v = ϱ x (ϱ y v) := by
  rw [apply_apply, h, one_smul]

@[simp]
theorem norm_apply : ‖ϱ x v‖ = ‖v‖ := ϱ.norm_apply' x v

@[simp]
theorem enorm_apply : ‖ϱ x v‖ₑ = ‖v‖ₑ := by
  rw [← ofReal_norm, ϱ.norm_apply, ofReal_norm]

theorem continuous_uncurry : Continuous fun p : W × X ↦ ϱ p.1 p.2 := ϱ.continuous_uncurry'

@[fun_prop]
theorem continuous_apply_apply {α : Type*} [TopologicalSpace α] {f : α → W} {g : α → X}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a ↦ ϱ (f a) (g a) :=
  ϱ.continuous_uncurry.comp (hf.prodMk hg)

@[simp]
theorem zero_apply : ϱ 0 v = v := by
  have h : ϱ 0 (ϱ 0 v) = ϱ 0 v := by rw [apply_apply, β.zero_apply, one_smul, add_zero]
  rw [← sub_eq_zero, ← norm_eq_zero, ← ϱ.norm_apply 0, map_sub, h, sub_self, norm_zero]

@[simp]
theorem apply_neg_apply : ϱ x (ϱ (-x) v) = v := by simp [apply_apply]

/-- The closed span of the orbit $`\{\varrho(y)(\xi)\}` of a vector {lean}`ξ` is invariant under
every operator $`\varrho x`. -/
theorem topologicalClosure_span_mem_invtSubmodule (ξ : X) (x : W) :
    (Submodule.span ℂ (Set.range fun y ↦ ϱ y ξ)).topologicalClosure ∈
      Module.End.invtSubmodule (ϱ x : Module.End ℂ X) := by
  refine Submodule.topologicalClosure_mem_invtSubmodule
    ((Module.End.mem_invtSubmodule _).2 (Submodule.span_le.2 ?_))
  rintro _ ⟨y, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, apply_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x + y, rfl⟩)

section Conj

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

-- The name is quoted because `conj` is the complex conjugation notation in this file.
/-- The transport of a representation {lean}`ϱ` of {lean}`β` on {lean}`X` along a linear isometry
equivalence {lean}`U : X ≃ₗᵢ[ℂ] Y`: the representation $`x \mapsto U \circ \varrho x \circ U^{-1}`
of {lean}`β` on {lean}`Y`. -/
def «conj» (U : X ≃ₗᵢ[ℂ] Y) : β.Representation Y where
  toFun x := (U : X →L[ℂ] Y) ∘L ϱ x ∘L (U.symm : Y →L[ℂ] X)
  apply_apply' x y w := by simp [apply_apply]
  norm_apply' x w := by simp
  continuous_uncurry' := U.continuous.comp <|
    ϱ.continuous_apply_apply continuous_fst (U.symm.continuous.comp continuous_snd)

/-- The transport {lean}`ϱ.conj U` acts by $`U \circ \varrho x \circ U^{-1}`. -/
@[simp]
theorem conj_apply (U : X ≃ₗᵢ[ℂ] Y) (x : W) (w : Y) : ϱ.conj U x w = U (ϱ x (U.symm w)) :=
  (rfl)

/-- Transport along the identity does not change a representation. -/
@[simp]
theorem conj_refl : ϱ.conj (LinearIsometryEquiv.refl ℂ X) = ϱ := by
  cases ϱ
  simp [«conj»]

/-- Transport along {lean}`U.trans U'` is transport along {lean}`U` followed by transport along
{lean}`U'`. -/
@[simp]
theorem conj_trans {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (U : X ≃ₗᵢ[ℂ] Y)
    (U' : Y ≃ₗᵢ[ℂ] Z) : ϱ.conj (U.trans U') = (ϱ.conj U).conj U' :=
  -- By definition both sides have the operators `U' ∘ U ∘ ϱ x ∘ U.symm ∘ U'.symm`.
  (rfl)

/-- Transport along {lean}`U` and then along {lean}`U.symm` gives back the representation. -/
@[simp]
theorem conj_conj_symm (U : X ≃ₗᵢ[ℂ] Y) : (ϱ.conj U).conj U.symm = ϱ := by
  rw [← conj_trans, LinearIsometryEquiv.self_trans_symm, conj_refl]

/-- Transport along {lean}`U.symm` and then along {lean}`U` gives back the representation. -/
@[simp]
theorem conj_symm_conj (U : Y ≃ₗᵢ[ℂ] X) : (ϱ.conj U.symm).conj U = ϱ := by
  rw [← conj_trans, LinearIsometryEquiv.symm_trans_self, conj_refl]

end Conj

end Representation

/-- A _vacuum_ for a Heisenberg datum {lean}`β` and a measure {lean}`μ`: a continuous, integrable,
even, real-valued function {lean}`e` with {lean}`e 0 = 1` and the twisted convolution identity
$`\int e(z) \, (\beta(z, y) \, (\beta(z + y, x) \, e(x - (z + y)))) \, d\mu(z) = e(y) \, e(x)`. -/
class IsVacuum [MeasurableSpace W] (μ : Measure W) (e : W → ℂ) : Prop where
  continuous : Continuous e
  integrable : Integrable e μ
  apply_zero : e 0 = 1
  apply_neg (x : W) : e (-x) = e x
  conj_apply (x : W) : conj (e x) = e x
  integral_mul_apply (y x : W) :
    ∫ z : W, e z * (β z y * (β (z + y) x * e (x - (z + y)))) ∂μ = e y * e x

namespace IsVacuum

variable {β} [MeasurableSpace W] {μ : Measure W} {e : W → ℂ}

/-- An isometric ring endomorphism of $`\mathbb{C}` (the identity or complex conjugation) fixes the
values of a vacuum, since they are real. -/
theorem map_apply (he : β.IsVacuum μ e) (σ : ℂ →+* ℂ) [RingHomIsometric σ] (x : W) :
    σ (e x) = e x := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous σ.isometry.continuous with rfl | rfl
  · simp
  · exact he.conj_apply x

/-- A vacuum has $`L^2` norm one. -/
theorem integral_norm_sq_eq_one (he : β.IsVacuum μ e) : ∫ x : W, ‖e x‖ ^ 2 ∂μ = 1 := by
  have h_conv : ∫ z : W, e z * e z ∂μ = 1 := by
    simpa [he.apply_zero, he.apply_neg] using he.integral_mul_apply 0 0
  have h_sq (z : W) : e z * e z = (‖e z‖ : ℂ) ^ 2 := by
    rw [← Complex.mul_conj', he.conj_apply]
  rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
  simpa [← h_sq] using h_conv

/-- A vacuum has modulus at most one. -/
theorem norm_le_one (he : β.IsVacuum μ e) (x : W) : ‖e x‖ ≤ 1 := by
  have h_norm (z : W) :
      ‖e z * (β z x * (β (z + x) x * e (x - (z + x))))‖ = ‖e z‖ ^ 2 := by
    simp [he.apply_neg, sq]
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  calc ‖e x‖ ^ 2 = ‖∫ z : W, e z * (β z x * (β (z + x) x * e (x - (z + x)))) ∂μ‖ := by
        rw [he.integral_mul_apply, norm_mul, sq]
    _ ≤ ∫ z : W, ‖e z * (β z x * (β (z + x) x * e (x - (z + x))))‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = 1 := by simpa only [h_norm] using he.integral_norm_sq_eq_one

/-- The reproducing kernel {lean}`β y x * e (x - y)` of a vacuum has modulus at most one. -/
theorem norm_kernel_le_one (he : β.IsVacuum μ e) (x y : W) : ‖β y x * e (x - y)‖ ≤ 1 := by
  simpa using he.norm_le_one (x - y)

/-- A translation invariant measure that carries a vacuum is invariant under negation: it is
finite on the open neighbourhood $`\{\|e\| > 1/2\}` of $`0`, hence locally finite, and an s-finite
translation invariant measure on an abelian group is invariant under negation. -/
theorem isNegInvariant [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
    (he : β.IsVacuum μ e) [μ.IsAddLeftInvariant] : μ.IsNegInvariant := by
  have hUo : IsOpen {z : W | 1 / 2 < ‖e z‖} := isOpen_lt continuous_const he.continuous.norm
  have hU0 : (0 : W) ∈ {z : W | 1 / 2 < ‖e z‖} := by norm_num [he.apply_zero]
  have hUfin : μ {z : W | 1 / 2 < ‖e z‖} ≠ ⊤ :=
    ((measure_mono (Set.ofPred_subset_ofPred.2 fun _ hz ↦ hz.le :
      {z : W | 1 / 2 < ‖e z‖} ⊆ {z | 1 / 2 ≤ ‖e z‖})).trans_lt
      (he.integrable.measure_norm_ge_lt_top (by norm_num))).ne
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_vaddInvariant W hUo ⟨0, hU0⟩ hUfin
  exact Measure.isNegInvariant_of_isAddRightInvariant μ

end IsVacuum

/-- A _multiplier_ for an action of a topological group {lean}`G` on {lean}`W` by automorphisms that
preserve the Heisenberg datum {lean}`β` and the measure {lean}`μ`: a continuous
$`\Delta : G \to \mathbb{C}` with $`\Delta 1 = 1` and
$`\Delta(g^{-1}) = \operatorname{conj}(\Delta(g))`. The preservation of {lean}`β` and {lean}`μ` by
the action is part of the data. -/
structure Multiplier [MeasurableSpace W] (μ : Measure W) (G : Type*) [Group G]
    [TopologicalSpace G] [DistribMulAction G W] where
  /-- The multiplier $`\Delta g`. -/
  toFun : G → ℂ
  apply_smul_smul (g : G) (x y : W) : β (g • x) (g • y) = β x y
  measurePreserving_smul (g : G) : MeasurePreserving (g • · : W → W) μ μ
  continuous_toFun : Continuous toFun
  map_one' : toFun 1 = 1
  map_inv' (g : G) : toFun g⁻¹ = conj (toFun g)

namespace Multiplier

variable {β} [MeasurableSpace W] {μ : Measure W} {G : Type*} [Group G] [TopologicalSpace G]
  [DistribMulAction G W] (Δ : β.Multiplier μ G)

instance : CoeFun (β.Multiplier μ G) fun _ ↦ G → ℂ := ⟨toFun⟩

@[fun_prop]
theorem continuous : Continuous Δ := Δ.continuous_toFun

@[simp]
theorem map_one : Δ 1 = 1 := Δ.map_one'

theorem map_inv (g : G) : Δ g⁻¹ = conj (Δ g) := Δ.map_inv' g

/-- The _cocycle_ of the multiplier {lean}`Δ` for a function {lean}`e` on {lean}`W`:
$`c(g, h) = \Delta(g) \, \Delta(h) \, \Delta((g h)^{-1}) \iint e(h \cdot x) \, e((g h) \cdot y) \, \beta(x, y) \, e(x + y)`.
-/
noncomputable def cocycle (e : W → ℂ) (g h : G) : ℂ :=
  Δ g * Δ h * Δ (g * h)⁻¹ *
    ∫ x : W, ∫ y : W, e (h • x) * e ((g * h) • y) * β x y * e (x + y) ∂μ ∂μ

theorem cocycle_def (e : W → ℂ) (g h : G) : Δ.cocycle e g h = Δ g * Δ h * Δ (g * h)⁻¹ *
    ∫ x : W, ∫ y : W, e (h • x) * e ((g * h) • y) * β x y * e (x + y) ∂μ ∂μ := (rfl)

end Multiplier

end HeisenbergDatum

end TauCeti
