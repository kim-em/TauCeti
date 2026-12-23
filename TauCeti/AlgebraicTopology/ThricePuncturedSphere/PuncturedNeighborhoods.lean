/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Anharmonic
import scripts.DocRoles

set_option doc.verso true

/-!
# Standard punctured neighborhoods of the three punctures

This file fixes pairwise disjoint standard neighborhoods of the punctures $`0`, $`1`, and $`\infty`
in the thrice-punctured sphere. In the affine coordinate they are

* {forward (full := TauCeti.ThricePuncturedSphere.puncturedNeighborhoodZero)}`puncturedNeighborhoodZero`
  $`= \{z \mid \|z\| < 1 / 2\}`;
* {forward (full := TauCeti.ThricePuncturedSphere.puncturedNeighborhoodOne)}`puncturedNeighborhoodOne`
  $`= \{z \mid \|z - 1\| < 1 / 2\}`;
* {forward (full := TauCeti.ThricePuncturedSphere.puncturedNeighborhoodInf)}`puncturedNeighborhoodInf`
  $`= \{z \mid 2 < \|z\|\}`.

The missing center of each finite disc is already excluded from
{forward_lean (ns := TauCeti.ThricePuncturedSphere.Puncture)}`ThricePuncturedSphere`. The anharmonic
maps $`z \mapsto 1 - z` and $`z \mapsto 1 / z` identify the neighborhoods at $`1` and $`\infty` with
the one at $`0`. Thus all three are copies of the same punctured disc, expressed in the standard
local coordinates at the three punctures.

These neighborhoods are the local geometric input for extending a finite cover across the three
punctures: their pairwise disjointness lets the three fillings be performed independently.

## Main definitions

* {forward (full := TauCeti.ThricePuncturedSphere.puncturedDiscOneHalf)}`puncturedDiscOneHalf`: the
  punctured complex disc of radius $`1 / 2`.
* {forward (full := TauCeti.ThricePuncturedSphere.puncturedNeighborhoodZero)}`puncturedNeighborhoodZero`,
  {forward (full := TauCeti.ThricePuncturedSphere.puncturedNeighborhoodOne)}`puncturedNeighborhoodOne`,
  {forward (full := TauCeti.ThricePuncturedSphere.puncturedNeighborhoodInf)}`puncturedNeighborhoodInf`:
  the three standard neighborhoods.
* {forward (full := TauCeti.ThricePuncturedSphere.puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf)}`puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf`,
  {forward (full := TauCeti.ThricePuncturedSphere.puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf)}`puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf`,
  and
  {forward (full := TauCeti.ThricePuncturedSphere.puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf)}`puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf`:
  their standard local coordinates.
* {forward (full := TauCeti.ThricePuncturedSphere.puncturedDiscOneHalfHomeomorphPuncturedDisc)}`puncturedDiscOneHalfHomeomorphPuncturedDisc`:
  multiplication by $`2`, from the disc of radius $`1 / 2` to the punctured unit disc
  {lean}`Metric.ball (0 : ℂ) 1 \ {0}` that carries the power-map covers.
* {forward (full := TauCeti.ThricePuncturedSphere.Puncture)}`Puncture`: the three punctures, with
  {forward (full := TauCeti.ThricePuncturedSphere.Puncture.neighborhood)}`Puncture.neighborhood` and
  {forward (full := TauCeti.ThricePuncturedSphere.Puncture.coord)}`Puncture.coord` the standard
  neighborhood of each and its coordinate $`z \mapsto 2 \cdot z`, $`z \mapsto 2 \cdot (1 - z)` or
  $`z \mapsto 2 / z`, valued in the punctured unit disc. These index the three neighborhoods
  uniformly, so that a construction over all three punctures is made once.
* {forward (full := TauCeti.ThricePuncturedSphere.Puncture.coordInv)}`Puncture.coordInv` and
  {forward (full := TauCeti.ThricePuncturedSphere.Puncture.coordInv_coord)}`Puncture.coordInv_coord`:
  the inverse coordinate on $`\mathbb{C}` and its compatibility with the puncture coordinate.
* {forward (full := TauCeti.ThricePuncturedSphere.Puncture.endFilter)}`Puncture.endFilter`: the end
  of the thrice-punctured sphere at each puncture, the filter of its punctured neighborhoods, which
  is nontrivial.
-/

public section

open Set

namespace TauCeti

namespace ThricePuncturedSphere

/-! ### The three neighborhoods -/

/-- The complex punctured disc of radius $`1 / 2`, used as the common coordinate model for the
three standard punctured neighborhoods. -/
def puncturedDiscOneHalf : Set ℂ :=
  {z | 0 < ‖z‖ ∧ ‖z‖ < 1 / 2}

/-- The standard punctured disc of radius $`1 / 2` about $`0` in the thrice-punctured sphere.
The center is absent because points of {name}`ThricePuncturedSphere` are nonzero. -/
def puncturedNeighborhoodZero : Set ThricePuncturedSphere :=
  {z | ‖(z : ℂ)‖ < 1 / 2}

/-- The standard punctured disc of radius $`1 / 2` about $`1` in the thrice-punctured sphere.
The center is absent because points of {name}`ThricePuncturedSphere` are not equal to $`1`. -/
def puncturedNeighborhoodOne : Set ThricePuncturedSphere :=
  {z | ‖(z : ℂ) - 1‖ < 1 / 2}

/-- The standard punctured neighborhood of $`\infty`, represented in the affine coordinate by the
exterior of the closed disc of radius $`2`. -/
def puncturedNeighborhoodInf : Set ThricePuncturedSphere :=
  {z | 2 < ‖(z : ℂ)‖}

@[simp]
theorem mem_puncturedNeighborhoodZero {z : ThricePuncturedSphere} :
    z ∈ puncturedNeighborhoodZero ↔ ‖(z : ℂ)‖ < 1 / 2 :=
  Iff.rfl

@[simp]
theorem mem_puncturedNeighborhoodOne {z : ThricePuncturedSphere} :
    z ∈ puncturedNeighborhoodOne ↔ ‖(z : ℂ) - 1‖ < 1 / 2 :=
  Iff.rfl

@[simp]
theorem mem_puncturedNeighborhoodInf {z : ThricePuncturedSphere} :
    z ∈ puncturedNeighborhoodInf ↔ 2 < ‖(z : ℂ)‖ :=
  Iff.rfl

@[simp]
theorem mem_puncturedDiscOneHalf {z : ℂ} :
    z ∈ puncturedDiscOneHalf ↔ 0 < ‖z‖ ∧ ‖z‖ < 1 / 2 :=
  Iff.rfl

/-- The standard punctured neighborhood of $`0` is open. -/
theorem isOpen_puncturedNeighborhoodZero : IsOpen puncturedNeighborhoodZero :=
  isOpen_lt continuous_subtypeVal.norm continuous_const

/-- The standard punctured neighborhood of $`1` is open. -/
theorem isOpen_puncturedNeighborhoodOne : IsOpen puncturedNeighborhoodOne :=
  isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const

/-- The standard punctured neighborhood of $`\infty` is open. -/
theorem isOpen_puncturedNeighborhoodInf : IsOpen puncturedNeighborhoodInf :=
  isOpen_lt continuous_const continuous_subtypeVal.norm

/-! ### Disjointness -/

/-- The standard punctured neighborhoods of $`0` and $`1` are disjoint. -/
theorem disjoint_puncturedNeighborhoodZero_puncturedNeighborhoodOne :
    Disjoint puncturedNeighborhoodZero puncturedNeighborhoodOne := by
  have hZero : puncturedNeighborhoodZero =
      ((↑) : ThricePuncturedSphere → ℂ) ⁻¹' Metric.ball 0 (1 / 2) := by
    ext z
    simp only [mem_puncturedNeighborhoodZero, Set.mem_preimage, Metric.mem_ball,
      dist_zero_right]
  have hOne : puncturedNeighborhoodOne =
      ((↑) : ThricePuncturedSphere → ℂ) ⁻¹' Metric.ball 1 (1 / 2) := by
    ext z
    simp only [mem_puncturedNeighborhoodOne, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
  rw [hZero, hOne]
  exact (Metric.ball_disjoint_ball (x := (0 : ℂ)) (y := 1) (δ := 1 / 2) (ε := 1 / 2)
    (by norm_num)).preimage ((↑) : ThricePuncturedSphere → ℂ)

/-- The standard punctured neighborhoods of $`0` and $`\infty` are disjoint. -/
theorem disjoint_puncturedNeighborhoodZero_puncturedNeighborhoodInf :
    Disjoint puncturedNeighborhoodZero puncturedNeighborhoodInf := by
  rw [Set.disjoint_left]
  intro z hz hInf
  rw [mem_puncturedNeighborhoodZero] at hz
  rw [mem_puncturedNeighborhoodInf] at hInf
  linarith

/-- The standard punctured neighborhoods of $`1` and $`\infty` are disjoint. -/
theorem disjoint_puncturedNeighborhoodOne_puncturedNeighborhoodInf :
    Disjoint puncturedNeighborhoodOne puncturedNeighborhoodInf := by
  rw [Set.disjoint_left]
  intro z hOne hInf
  have hle : ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - 1‖ + 1 := calc
    ‖(z : ℂ)‖ = ‖((z : ℂ) - 1) + 1‖ := by ring_nf
    _ ≤ ‖(z : ℂ) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ = ‖(z : ℂ) - 1‖ + 1 := by norm_num
  rw [mem_puncturedNeighborhoodOne] at hOne
  rw [mem_puncturedNeighborhoodInf] at hInf
  linarith

/-! ### Standard local coordinates -/

private theorem puncturedDiscOneHalf_subset_range :
    puncturedDiscOneHalf ⊆ Set.range ((↑) : ThricePuncturedSphere → ℂ) := by
  intro z hz
  rw [mem_puncturedDiscOneHalf] at hz
  refine ⟨⟨z, norm_pos_iff.mp hz.1, ?_⟩, rfl⟩
  intro h
  rw [h, norm_one] at hz
  norm_num at hz

/-- The affine coordinate identifies the standard neighborhood of $`0` with the complex
punctured disc of radius $`1 / 2`. -/
noncomputable def puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf :
    ↥puncturedNeighborhoodZero ≃ₜ ↥puncturedDiscOneHalf :=
  (Homeomorph.setCongr (by
    ext z
    simp only [mem_puncturedNeighborhoodZero, Set.mem_preimage, mem_puncturedDiscOneHalf]
    exact (and_iff_right (norm_pos_iff.mpr z.ne_zero)).symm)).trans
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      puncturedDiscOneHalf_subset_range)

@[simp]
theorem coe_puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf
    (z : ↥puncturedNeighborhoodZero) :
    (puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf z : ℂ) =
      (z : ThricePuncturedSphere) := by
  unfold puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf
  exact Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe
    Topology.IsEmbedding.subtypeVal puncturedDiscOneHalf_subset_range _

/-- The inverse affine coordinate on the punctured disc is $`w \mapsto w`. -/
@[simp]
theorem coe_puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf_symm_apply
    (w : ↥puncturedDiscOneHalf) :
    ((puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf.symm w :
      ↥puncturedNeighborhoodZero) : ThricePuncturedSphere) = (w : ℂ) := by
  simpa only [coe_puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf] using
    congrArg Subtype.val
      (puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf.apply_symm_apply w)

/-- The local coordinate $`z \mapsto 1 - z` identifies the punctured neighborhood of $`1` with the
punctured neighborhood of $`0`. -/
private noncomputable def puncturedNeighborhoodOneHomeomorphZero :
    ↥puncturedNeighborhoodOne ≃ₜ ↥puncturedNeighborhoodZero :=
  mob01.subtype fun z ↦ by
    rw [mem_puncturedNeighborhoodOne, mem_puncturedNeighborhoodZero, coe_mob01]
    rw [norm_sub_rev]

private theorem coe_puncturedNeighborhoodOneHomeomorphZero
    (z : ↥puncturedNeighborhoodOne) :
    (((puncturedNeighborhoodOneHomeomorphZero z : ↥puncturedNeighborhoodZero) :
      ThricePuncturedSphere) : ℂ) = 1 - ((z : ThricePuncturedSphere) : ℂ) := by
  rw [puncturedNeighborhoodOneHomeomorphZero]
  simp only [← Homeomorph.coe_toEquiv, Homeomorph.subtype_toEquiv,
    Equiv.subtypeEquiv_apply]
  exact coe_mob01 (z : ThricePuncturedSphere)

/-- The coordinate $`z \mapsto 1 - z` identifies the standard neighborhood of $`1` with the complex
punctured disc of radius $`1 / 2`. -/
noncomputable def puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf :
    ↥puncturedNeighborhoodOne ≃ₜ ↥puncturedDiscOneHalf :=
  puncturedNeighborhoodOneHomeomorphZero.trans
    puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf

@[simp]
theorem coe_puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf
    (z : ↥puncturedNeighborhoodOne) :
    (puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf z : ℂ) =
      1 - (z : ThricePuncturedSphere) := by
  rw [puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf, Homeomorph.trans_apply,
    coe_puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf,
    coe_puncturedNeighborhoodOneHomeomorphZero]

/-- The inverse coordinate at $`1` is $`w \mapsto 1 - w`. -/
@[simp]
theorem coe_puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf_symm_apply
    (w : ↥puncturedDiscOneHalf) :
    ((puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf.symm w :
      ↥puncturedNeighborhoodOne) : ThricePuncturedSphere) = 1 - (w : ℂ) := by
  have h := congrArg Subtype.val
    (puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf.apply_symm_apply w)
  rw [coe_puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf] at h
  calc
    (((puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf.symm w :
        ↥puncturedNeighborhoodOne) : ThricePuncturedSphere) : ℂ) =
        1 - (1 - ((puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf.symm w :
          ↥puncturedNeighborhoodOne) : ThricePuncturedSphere)) := by ring
    _ = 1 - (w : ℂ) := congrArg (1 - ·) h

/-- The local coordinate $`z \mapsto 1 / z` identifies the punctured neighborhood of $`\infty` with
the punctured neighborhood of $`0`. -/
private noncomputable def puncturedNeighborhoodInfHomeomorphZero :
    ↥puncturedNeighborhoodInf ≃ₜ ↥puncturedNeighborhoodZero :=
  mob0Inf.subtype fun z ↦ by
    rw [mem_puncturedNeighborhoodInf, mem_puncturedNeighborhoodZero, coe_mob0Inf,
      norm_div, norm_one]
    have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
    constructor
    · intro h
      rw [div_lt_iff₀ hz]
      nlinarith
    · intro h
      rw [div_lt_iff₀ hz] at h
      nlinarith

private theorem coe_puncturedNeighborhoodInfHomeomorphZero
    (z : ↥puncturedNeighborhoodInf) :
    (((puncturedNeighborhoodInfHomeomorphZero z : ↥puncturedNeighborhoodZero) :
      ThricePuncturedSphere) : ℂ) = 1 / ((z : ThricePuncturedSphere) : ℂ) := by
  rw [puncturedNeighborhoodInfHomeomorphZero]
  simp only [← Homeomorph.coe_toEquiv, Homeomorph.subtype_toEquiv,
    Equiv.subtypeEquiv_apply]
  exact coe_mob0Inf (z : ThricePuncturedSphere)

/-- The coordinate $`z \mapsto 1 / z` identifies the standard neighborhood of $`\infty` with the
complex punctured disc of radius $`1 / 2`. This is the standard chart at $`\infty`. -/
noncomputable def puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf :
    ↥puncturedNeighborhoodInf ≃ₜ ↥puncturedDiscOneHalf :=
  puncturedNeighborhoodInfHomeomorphZero.trans
    puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf

@[simp]
theorem coe_puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf
    (z : ↥puncturedNeighborhoodInf) :
    (puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf z : ℂ) =
      1 / (z : ThricePuncturedSphere) := by
  rw [puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf, Homeomorph.trans_apply,
    coe_puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf,
    coe_puncturedNeighborhoodInfHomeomorphZero]

/-- The inverse coordinate at $`\infty` is $`w \mapsto 1 / w`. -/
@[simp]
theorem coe_puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf_symm_apply
    (w : ↥puncturedDiscOneHalf) :
    ((puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf.symm w :
      ↥puncturedNeighborhoodInf) : ThricePuncturedSphere) = 1 / (w : ℂ) := by
  have h := congrArg Subtype.val
    (puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf.apply_symm_apply w)
  rw [coe_puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf] at h
  calc
    (((puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf.symm w :
        ↥puncturedNeighborhoodInf) : ThricePuncturedSphere) : ℂ) =
        1 / (1 / ((puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf.symm w :
          ↥puncturedNeighborhoodInf) : ThricePuncturedSphere)) := by rw [one_div_one_div]
    _ = 1 / (w : ℂ) := congrArg (1 / ·) h

/-! ### Rescaling to the punctured unit disc -/

/-- Multiplication by $`2` identifies the punctured disc of radius $`1 / 2` with the punctured unit
disc {lean}`Metric.ball (0 : ℂ) 1 \ {0}`, on which the power-map covers
{name (scope := "TauCeti.Topology.Covering.PuncturedDisc")}`TauCeti.puncturedDiscPow` live. -/
noncomputable def puncturedDiscOneHalfHomeomorphPuncturedDisc :
    ↥puncturedDiscOneHalf ≃ₜ ↥(Metric.ball (0 : ℂ) 1 \ {0}) :=
  (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).subtype fun z ↦ by
    simp only [mem_puncturedDiscOneHalf, Homeomorph.coe_mulLeft₀, mem_sdiff, Metric.mem_ball,
      dist_zero_right, mem_singleton_iff, norm_mul, Complex.norm_ofNat, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, norm_pos_iff]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, h0⟩
    · rintro ⟨h1, h0⟩
      exact ⟨h0, by linarith⟩

@[simp]
theorem coe_puncturedDiscOneHalfHomeomorphPuncturedDisc (w : ↥puncturedDiscOneHalf) :
    (puncturedDiscOneHalfHomeomorphPuncturedDisc w : ℂ) = 2 * (w : ℂ) :=
  (rfl)

@[simp]
theorem coe_puncturedDiscOneHalfHomeomorphPuncturedDisc_symm_apply
    (z : ↥(Metric.ball (0 : ℂ) 1 \ {0})) :
    (puncturedDiscOneHalfHomeomorphPuncturedDisc.symm z : ℂ) = (z : ℂ) / 2 := by
  have h := congrArg Subtype.val (puncturedDiscOneHalfHomeomorphPuncturedDisc.apply_symm_apply z)
  rw [coe_puncturedDiscOneHalfHomeomorphPuncturedDisc] at h
  rw [← h]
  ring

/-! ### The three punctures -/

/-- The three punctures $`0`, $`1` and $`\infty` of the thrice-punctured sphere, indexing its
standard punctured neighborhoods. -/
inductive Puncture : Type
  | zero
  | one
  | inf
  deriving DecidableEq

namespace Puncture

instance : Fintype Puncture :=
  ⟨{zero, one, inf}, fun q => by cases q <;> simp⟩

/-- A statement about the punctures other than $`0` holds at each of them once it holds at $`1` and
at $`\infty`. -/
theorem forall_ne_zero_of_one_of_inf {P : ∀ q : Puncture, q ≠ zero → Prop}
    (h₁ : P one (by decide)) (h_inf : P inf (by decide)) (q : Puncture) (hq : q ≠ zero) :
    P q hq :=
  match q with
  | zero => absurd rfl hq
  | one => h₁
  | inf => h_inf

/-- A product over the three punctures is the product of its values at $`0`, $`1` and $`\infty`. -/
@[to_additive /-- A sum over the three punctures is the sum of its values at $`0`, $`1` and
$`\infty`. -/]
theorem prod_univ {M : Type*} [CommMonoid M] (f : Puncture → M) :
    ∏ q, f q = f zero * f one * f inf := by
  rw [show (Finset.univ : Finset Puncture) = {zero, one, inf} by ext q; cases q <;> simp,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    mul_assoc]

/-- The standard punctured neighborhood of a puncture: {name}`puncturedNeighborhoodZero`,
{name}`puncturedNeighborhoodOne` or {name}`puncturedNeighborhoodInf`. The body is exposed so that
types over {forward_lean}`p ⁻¹' zero.neighborhood` are those over
{forward_lean}`p ⁻¹' puncturedNeighborhoodZero`, and likewise at $`1` and $`\infty`. -/
@[expose] def neighborhood : Puncture → Set ThricePuncturedSphere
  | zero => puncturedNeighborhoodZero
  | one => puncturedNeighborhoodOne
  | inf => puncturedNeighborhoodInf

@[simp]
theorem neighborhood_zero : zero.neighborhood = puncturedNeighborhoodZero :=
  (rfl)

@[simp]
theorem neighborhood_one : one.neighborhood = puncturedNeighborhoodOne :=
  (rfl)

@[simp]
theorem neighborhood_inf : inf.neighborhood = puncturedNeighborhoodInf :=
  (rfl)

/-- The standard punctured neighborhoods are open. -/
theorem isOpen_neighborhood (q : Puncture) : IsOpen q.neighborhood := by
  cases q
  exacts [isOpen_puncturedNeighborhoodZero, isOpen_puncturedNeighborhoodOne,
    isOpen_puncturedNeighborhoodInf]

open Function in
/-- The standard punctured neighborhoods of distinct punctures are disjoint. -/
theorem pairwise_disjoint_neighborhood : Pairwise (Disjoint on neighborhood) := by
  have h01 := disjoint_puncturedNeighborhoodZero_puncturedNeighborhoodOne
  have h0i := disjoint_puncturedNeighborhoodZero_puncturedNeighborhoodInf
  have h1i := disjoint_puncturedNeighborhoodOne_puncturedNeighborhoodInf
  rintro (_ | _ | _) (_ | _ | _) h <;> try exact absurd rfl h
  exacts [h01, h0i, h01.symm, h1i, h0i.symm, h1i.symm]

/-- The standard coordinate of the punctured neighborhood of a puncture, identifying it with the
punctured unit disc: $`z \mapsto 2 \cdot z` at $`0`, $`z \mapsto 2 \cdot (1 - z)` at $`1` and
$`z \mapsto 2 / z` at $`\infty`. -/
noncomputable def coord : (q : Puncture) → q.neighborhood ≃ₜ ↥(Metric.ball (0 : ℂ) 1 \ {0})
  | zero => puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf.trans
      puncturedDiscOneHalfHomeomorphPuncturedDisc
  | one => puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf.trans
      puncturedDiscOneHalfHomeomorphPuncturedDisc
  | inf => puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf.trans
      puncturedDiscOneHalfHomeomorphPuncturedDisc

theorem coord_zero :
    zero.coord = puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf.trans
      puncturedDiscOneHalfHomeomorphPuncturedDisc :=
  (rfl)

theorem coord_one :
    one.coord = puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf.trans
      puncturedDiscOneHalfHomeomorphPuncturedDisc :=
  (rfl)

theorem coord_inf :
    inf.coord = puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf.trans
      puncturedDiscOneHalfHomeomorphPuncturedDisc :=
  (rfl)

@[simp]
theorem coe_coord_zero (z : zero.neighborhood) :
    (zero.coord z : ℂ) = 2 * (z : ThricePuncturedSphere) :=
  congrArg (2 * ·) (coe_puncturedNeighborhoodZeroHomeomorphPuncturedDiscOneHalf z)

@[simp]
theorem coe_coord_one (z : one.neighborhood) :
    (one.coord z : ℂ) = 2 * (1 - (z : ThricePuncturedSphere)) :=
  congrArg (2 * ·) (coe_puncturedNeighborhoodOneHomeomorphPuncturedDiscOneHalf z)

@[simp]
theorem coe_coord_inf (z : inf.neighborhood) :
    (inf.coord z : ℂ) = 2 / (z : ThricePuncturedSphere) :=
  (congrArg (2 * ·) (coe_puncturedNeighborhoodInfHomeomorphPuncturedDiscOneHalf z)).trans
    (mul_one_div _ _)

/-- The inverse puncture coordinate on $`\mathbb{C}`: $`w / 2` at $`0`, $`1 - w / 2` at $`1`, and
$`2 / w` at $`\infty`. -/
noncomputable def coordInv : Puncture → ℂ → ℂ
  | .zero, w => w / 2
  | .one, w => 1 - w / 2
  | .inf, w => 2 / w

/-- The inverse coordinate at the puncture $`0`. -/
@[simp]
theorem coordInv_zero : coordInv zero = fun w => w / 2 :=
  (rfl)

/-- The inverse coordinate at the puncture $`1`. -/
@[simp]
theorem coordInv_one : coordInv one = fun w => 1 - w / 2 :=
  (rfl)

/-- The inverse coordinate at the puncture $`\infty`. -/
@[simp]
theorem coordInv_inf : coordInv inf = fun w => 2 / w :=
  (rfl)

/-- Applying the inverse puncture coordinate to the coordinate of a point recovers its affine
complex coordinate. -/
@[simp]
theorem coordInv_coord (q : Puncture) (y : q.neighborhood) :
    coordInv q (q.coord y) = ((y : ThricePuncturedSphere) : ℂ) := by
  cases q <;> simp [coordInv]

/-! ### The ends at the punctures -/

open Filter Topology

/-- The end of the thrice-punctured sphere at a puncture, the filter of its punctured neighborhoods:
the pullback along the affine coordinate of {lean}`𝓝 0` at $`0`, of {lean}`𝓝 1` at $`1` and of
{lean}`cocompact ℂ` at $`\infty`. A map tends to a limit along it when it extends continuously
across the puncture. -/
noncomputable def endFilter : Puncture → Filter ThricePuncturedSphere
  | zero => comap ((↑) : ThricePuncturedSphere → ℂ) (𝓝 0)
  | one => comap ((↑) : ThricePuncturedSphere → ℂ) (𝓝 1)
  | inf => comap ((↑) : ThricePuncturedSphere → ℂ) (cocompact ℂ)

@[simp]
theorem endFilter_zero : zero.endFilter = comap ((↑) : ThricePuncturedSphere → ℂ) (𝓝 0) :=
  (rfl)

@[simp]
theorem endFilter_one : one.endFilter = comap ((↑) : ThricePuncturedSphere → ℂ) (𝓝 1) :=
  (rfl)

@[simp]
theorem endFilter_inf : inf.endFilter = comap ((↑) : ThricePuncturedSphere → ℂ) (cocompact ℂ) :=
  (rfl)

/-- The end at each puncture is nontrivial: the thrice-punctured sphere is dense in $`\mathbb{C}`,
so it meets every neighborhood of $`0` and of $`1` and every complement of a compact set. -/
instance (q : Puncture) : q.endFilter.NeBot := by
  have hd : DenseRange ((↑) : ThricePuncturedSphere → ℂ) := by
    rw [DenseRange, range_coe, show ({0, 1} : Set ℂ)ᶜ = {1}ᶜ \ {0} by ext; simp [and_comm]]
    exact (dense_compl_singleton 1).sdiff_singleton 0
  cases q
  · exact comap_neBot fun t ht => hd.mem_nhds ht
  · exact comap_neBot fun t ht => hd.mem_nhds ht
  · refine comap_neBot fun t ht => ?_
    obtain ⟨K, hK, hKt⟩ := mem_cocompact.1 ht
    obtain ⟨a, ha⟩ := hd.exists_mem_open hK.isClosed.isOpen_compl
      (nonempty_of_mem hK.compl_mem_cocompact)
    exact ⟨a, hKt ha⟩

end Puncture

end ThricePuncturedSphere

end TauCeti
