/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.Algebra.Module.ZLattice.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Scaling a lattice

For a $`\mathbb{Z}`-submodule $`L` of a real vector space $`E` and $`c : \mathbb{R}`, the _scaled
lattice_ $`c \cdot L` is the image of $`L` under multiplication by $`c`, Mathlib's pointwise action
of $`\mathbb{R}` on the $`\mathbb{Z}`-submodules of $`E` ({name}`Submodule`). This file records how
the dual, the covolume, the determinant and the integrality, evenness and unimodularity of a lattice
in a real inner product space behave under scaling.

For $`c \ne 0` the lattice $`c \cdot L` is the pullback of $`L` along the linear automorphism
$`c^{-1} \cdot \cdot` ({forward}`ZLattice.smul_eq_comap`), so a full lattice scales to a full
lattice (and a discrete lattice scales to a discrete lattice for every $`c`), with dual
$`(c \cdot L)^\vee = c^{-1} \cdot L^\vee`, covolume $`|c|^n \operatorname{covolume}(L)` and
determinant $`c^{2n} \det L` in dimension $`n`. A negative scalar gives the same lattice as its
absolute value ({name}`Submodule.neg_smul_eq_smul`).

Scaling is not an invariance of any of the three predicates. The lattice $`c \cdot L` is integral
exactly when $`c^2 \langle x, y \rangle \in \mathbb{Z}` for all $`x, y \in L`
({forward}`ZLattice.isIntegral_smul_iff`), and even exactly when $`c^2 \|x\|^2 \in 2\mathbb{Z}` for
all $`x \in L` ({forward}`ZLattice.isEven_smul_iff`). In particular, scaling by $`\sqrt{m}` for a
natural number $`m` preserves integrality: $`\sqrt{m} \cdot L` is integral when $`L` is, and even
when $`L` is even or when $`L` is integral and $`m` is even, with
$`\det (\sqrt{m} \cdot L) = m^n \det L` (and $`\sqrt{m} \cdot L` is a full lattice whenever $`L` is
full and $`m \ne 0`). Thus $`\sqrt{2} \cdot E_8` is even and integral.

In positive dimension, scaling an integral lattice by $`|c| > 1` never produces a unimodular
lattice, since its determinant is $`c^{2n} \det L \ge c^{2n} > 1`; in particular $`\sqrt{m} \cdot L`
is not unimodular for $`m > 1`, so $`\sqrt{2} \cdot E_8` is not unimodular. A unimodular lattice
scaled by $`|c| \ne 1` is never unimodular. Positive dimension is needed: the zero lattice of the
zero space is even, unimodular and fixed by every scaling. Scaling _down_ can create unimodularity,
$`(1/\sqrt{2}) \cdot (\sqrt{2} \mathbb{Z}) = \mathbb{Z}`, so the first statement does not extend to
$`|c| < 1`.

## Main statements

* {forward}`ZLattice.smul_eq_comap`: for $`c \ne 0`, $`c \cdot L` is the pullback of $`L` along
  $`c^{-1} \cdot \cdot`, for real scalars and for any division ring of scalars commuting with them,
  such as $`\mathbb{C}`.
* {forward}`ZLattice.basisSmul`: for $`c \ne 0`, a $`\mathbb{Z}`-basis $`b` of $`L` gives the
  $`\mathbb{Z}`-basis $`c \cdot b` of $`c \cdot L`.
* {forward}`ZLattice.exists_forall_ne_zero_lt_norm`: scaling up the integer span of a basis gives
  full lattices all of whose nonzero vectors are longer than a prescribed bound.
* {forward}`ZLattice.exists_forall_add_mem_eq_zero_of_isBounded`: a bounded set meets none of its
  translates by the nonzero vectors of such a lattice.
* {forward}`ZLattice.dual_smul`: $`(c \cdot L)^\vee = c^{-1} \cdot L^\vee` for $`c \ne 0`.
* {forward}`ZLattice.covolume_smul`, {forward}`ZLattice.det_smul`:
  $`\operatorname{covolume}(c \cdot L) = |c|^n \operatorname{covolume}(L)` and
  $`\det (c \cdot L) = c^{2n} \det L` (for $`c = 0` in positive dimension both sides vanish).
* {forward}`ZLattice.covolume_natCast_smul`:
  $`\operatorname{covolume}(c \cdot L) = c^n \operatorname{covolume}(L)` for a natural number $`c`.
* {forward}`ZLattice.isIntegral_smul_iff`, {forward}`ZLattice.isEven_smul_iff`: the exact criteria
  for $`c \cdot L` to be integral or even.
* {forward}`ZLattice.IsIntegral.sqrt_smul`, {forward}`ZLattice.IsEven.sqrt_smul`,
  {forward}`ZLattice.IsIntegral.isEven_sqrt_smul`: $`\sqrt{m} \cdot L` is integral when $`L` is, and
  even when $`L` is even or when $`L` is integral and $`m` is even.
* {forward}`ZLattice.det_sqrt_smul`,
  {forward}`ZLattice.IsIntegral.card_discriminantGroup_sqrt_smul`:
  $`\det (\sqrt{m} \cdot L) = m^n \det L` (and $`|A_{\sqrt{m} \cdot L}| = m^n |A_L|` for any
  integral submodule $`L`, where {name}`Nat.card` is $`0` for an infinite group), and
  {forward}`ZLattice.det_sqrt_smul_span_orthonormalBasis`:
  $`\det (\sqrt{m} \cdot \mathbb{Z}^n) = m^n`.
* {forward}`ZLattice.IsIntegral.not_isUnimodular_smul`,
  {forward}`ZLattice.IsIntegral.not_isUnimodular_sqrt_smul`,
  {forward}`ZLattice.IsUnimodular.not_isUnimodular_smul`: in positive dimension, scaling an integral
  lattice by $`|c| > 1`, or a unimodular lattice by $`|c| \ne 1`, does not give a unimodular
  lattice.

## References

* W. Ebeling, _Lattices and Codes_, 3rd ed., Springer, 2013, Chapter 1.
* J. H. Conway, N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, 3rd ed., Springer, 1999,
  Chapter 2, §2.

## Source note

The statements and proofs of this file adapt the Tau Ceti formalization in
[TauCeti PR #20860](https://github.com/TauCetiProject/TauCeti/pull/20860) by
@tauceti-ai-for-science.
-/

public section

open Module Submodule MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

/-! ### Evenness -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℤ E)

/-- The scaled lattice $`c \cdot L` is even exactly when $`c^2 \|x\|^2 \in 2\mathbb{Z}` for every
$`x \in L`. -/
theorem isEven_smul_iff (c : ℝ) :
    IsEven (c • L) ↔ ∀ x ∈ L, ∃ m : ℤ, c ^ 2 * ‖x‖ ^ 2 = 2 * m := by
  simp only [isEven_iff, mem_smul_pointwise_iff_exists, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

variable {L}

/-- Scaling an even lattice by the square root of a natural number gives an even lattice. -/
theorem IsEven.sqrt_smul (h : IsEven L) (m : ℕ) : IsEven (√(m : ℝ) • L) := by
  refine (isEven_smul_iff L _).mpr fun x hx ↦ ?_
  obtain ⟨a, ha⟩ := isEven_iff.mp h x hx
  exact ⟨m * a, by rw [Real.sq_sqrt m.cast_nonneg, ha]; push_cast; ring⟩

end Seminormed

/-! ### Scaling as a change of variables -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℤ E)

section Scalar

variable {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] [SMulCommClass 𝕜 ℝ E]

/-- For $`c \ne 0`, the scaled lattice $`c \cdot L` is the pullback of {lean}`L` along the
real-linear automorphism $`x \mapsto c^{-1} \cdot x`. The scalar {lean}`c` may lie in any division
ring acting continuously on {lean}`E` and commuting with the real scalars, such as $`\mathbb{R}`
itself or $`\mathbb{C}` acting on a complex space. -/
theorem smul_eq_comap {c : 𝕜} (hc : c ≠ 0) :
    c • L = ZLattice.comap ℝ L
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)⁻¹ : E ≃L[ℝ] E).toLinearMap := by
  ext x
  rw [← SetLike.mem_coe, coe_pointwise_smul, Set.mem_smul_set_iff_inv_smul_mem₀ hc,
    ← SetLike.mem_coe, coe_comap]
  simp [Units.smul_def]

/-- Scaling a discrete lattice by any scalar gives a discrete lattice. -/
instance [DiscreteTopology L] (c : 𝕜) : DiscreteTopology (c • L : Submodule ℤ E) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_eq_bot]
    infer_instance
  · rw [smul_eq_comap L hc]
    infer_instance

/-- Scaling a full lattice by a nonzero scalar gives a full lattice. -/
instance [DiscreteTopology L] [IsZLattice ℝ L] (c : 𝕜) [NeZero c] :
    IsZLattice ℝ (c • L : Submodule ℤ E) where
  span_top := by
    rw [smul_eq_comap L (NeZero.ne c)]
    exact IsZLattice.span_top

end Scalar

/-- Scaling a full lattice by $`\sqrt{m}`, for a nonzero natural number {lean}`m`, gives a full
lattice. -/
instance [DiscreteTopology L] [IsZLattice ℝ L] (m : ℕ) [NeZero m] :
    IsZLattice ℝ (√(m : ℝ) • L : Submodule ℤ E) :=
  have : NeZero √(m : ℝ) := ⟨Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos m))⟩
  inferInstance

section Basis

variable {L} {ι : Type*}

/-- For $`c \ne 0`, a $`\mathbb{Z}`-basis {lean}`b` of {lean}`L` scales to the $`\mathbb{Z}`-basis
$`c \cdot b` of $`c \cdot L`. -/
noncomputable def basisSmul (b : Basis ι ℤ L) {c : ℝ} (hc : c ≠ 0) :
    Basis ι ℤ (c • L : Submodule ℤ E) :=
  b.map ((L.equivMapOfInjective _ (smul_right_injective E hc)).trans
    (LinearEquiv.ofEq _ _ pointwise_smul_def.symm))

/-- The {lean}`i`-th vector of the scaled basis {lean}`basisSmul b hc` is $`c \cdot b i`. -/
@[simp]
theorem coe_basisSmul_apply (b : Basis ι ℤ L) {c : ℝ} (hc : c ≠ 0) (i : ι) :
    (basisSmul b hc i : E) = c • (b i : E) := by
  simp only [basisSmul, Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  -- `c • L` is by definition the image of `L` under `c • ·` (`Submodule.pointwise_smul_def`).
  exact coe_equivMapOfInjective_apply _ _ _ _

end Basis

/-! ### Lattices with long nonzero vectors -/

/-- A finite-dimensional real normed space has full lattices whose nonzero vectors are all longer
than any prescribed {lean}`R`. -/
theorem exists_forall_ne_zero_lt_norm [FiniteDimensional ℝ E] (R : ℝ) :
    ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ∀ ℓ ∈ L, ℓ ≠ 0 → R < ‖ℓ‖ := by
  -- Scale up the integer span of a basis, whose nonzero vectors have norm at least some `δ`.
  set L₀ := span ℤ (Set.range (Module.finBasis ℝ E))
  obtain ⟨δ, hδ, hL₀⟩ := Metric.isOpen_singleton_iff.1 (isOpen_discrete ({0} : Set L₀))
  set c : ℝ := (|R| + 1) / δ
  have hc : 0 < c := by positivity
  have : NeZero c := ⟨hc.ne'⟩
  refine ⟨c • L₀, inferInstance, inferInstance, fun ℓ hℓ hne ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hℓ
  have hδy : δ ≤ ‖y‖ := by
    by_contra! h
    have h0 := hL₀ ⟨y, hy⟩ (by simpa [dist_eq_norm] using h)
    exact hne (by rw [show y = 0 from congrArg Subtype.val h0, smul_zero])
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  calc R < |R| + 1 := by linarith [le_abs_self R]
    _ = c * δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ c * ‖y‖ := by gcongr

/-- A bounded subset {lean}`s` of a finite-dimensional real normed space meets none of its
translates by the nonzero vectors of some full lattice $`L`. -/
theorem exists_forall_add_mem_eq_zero_of_isBounded [FiniteDimensional ℝ E] {s : Set E}
    (hs : Bornology.IsBounded s) :
    ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ∀ x ∈ s, ∀ ℓ ∈ L, x + ℓ ∈ s → ℓ = 0 := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  obtain ⟨L, hd, hz, hL⟩ := exists_forall_ne_zero_lt_norm (E := E) (2 * R)
  refine ⟨L, hd, hz, fun x hx ℓ hℓ hxℓ ↦ by_contra fun hne ↦ ?_⟩
  have hx' := mem_closedBall_zero_iff.1 (hR hx)
  have hxℓ' := mem_closedBall_zero_iff.1 (hR hxℓ)
  have h := norm_sub_le (x + ℓ) x
  rw [add_sub_cancel_left] at h
  linarith [hL ℓ hℓ hne]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L]

/-- Scaling a full lattice by {lean}`c` multiplies its covolume by $`|c|^n`, where $`n` is the
dimension of the space, for any Haar measure. For $`c = 0` in positive dimension both sides vanish:
the zero lattice has the whole space as a fundamental domain, of infinite measure. -/
@[simp]
theorem covolume_smul {c : ℝ} (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    covolume (c • L) μ = |c| ^ finrank ℝ E * covolume L μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, abs_zero]
    rcases (finrank ℝ E).eq_zero_or_pos with hE | hE
    · have : Subsingleton E := finrank_zero_iff.mp hE
      rw [hE, pow_zero, one_mul, Subsingleton.elim L 0]
    · have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
      have h : IsAddFundamentalDomain (⊥ : Submodule ℤ E) (Set.univ : Set E) μ :=
        { nullMeasurableSet := .univ
          ae_covers := .of_forall fun x ↦ ⟨0, Set.mem_univ _⟩
          aedisjoint := fun g g' hgg' ↦ (hgg' (Subsingleton.elim g g')).elim }
      have : VAddInvariantMeasure (⊥ : Submodule ℤ E) E μ :=
        (inferInstance : VAddInvariantMeasure (⊥ : Submodule ℤ E).toAddSubgroup E μ)
      rw [zero_pow hE.ne', zero_mul, zero_eq_bot, covolume, h.covolume_eq_volume,
        measure_univ_of_isAddLeftInvariant, ENNReal.toReal_top]
  have hA : ((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)⁻¹ : E ≃L[ℝ] E) : E →ₗ[ℝ] E) =
      c⁻¹ • LinearMap.id := by
    ext x
    simp [Units.smul_def]
  rw [smul_eq_comap L hc, covolume_comap_continuousLinearEquiv L _ μ, hA, LinearMap.det_smul,
    LinearMap.det_id, mul_one, abs_pow, abs_inv, inv_pow, inv_inv]

/-- Scaling a full lattice by a natural number {lean}`c` multiplies its covolume by $`c^n`, where
$`n` is the dimension of the space, for any Haar measure. -/
theorem covolume_natCast_smul (c : ℕ) (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    covolume ((c : ℝ) • L) μ = (c : ℝ) ^ finrank ℝ E * covolume L μ := by
  rw [covolume_smul L μ, Nat.abs_cast]

end Normed

/-! ### Duality, integrality and the determinant -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)

/-- The dual of the scaled lattice $`c \cdot L` is {lean}`c⁻¹ • L^∨`, for $`c \ne 0`. -/
@[simp]
theorem dual_smul {c : ℝ} (hc : c ≠ 0) : dual (c • L) = c⁻¹ • dual L := by
  ext x
  refine Iff.trans ?_ (Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc) (dual L : Set E) x).symm
  rw [inv_inv, SetLike.mem_coe]
  simp only [mem_dual, mem_smul_pointwise_iff_exists, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, real_inner_smul_left, real_inner_smul_right]

/-- The scaled lattice $`c \cdot L` is integral exactly when
$`c^2 \langle x, y \rangle \in \mathbb{Z}` for all $`x, y \in L`.
-/
theorem isIntegral_smul_iff (c : ℝ) :
    IsIntegral (c • L) ↔ ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, c ^ 2 * ⟪x, y⟫ = m := by
  simp only [isIntegral_iff, mem_smul_pointwise_iff_exists, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, sq]

variable {L}

/-- Scaling an integral lattice by the square root of a natural number gives an integral
lattice. -/
theorem IsIntegral.sqrt_smul (h : IsIntegral L) (m : ℕ) : IsIntegral (√(m : ℝ) • L) := by
  refine (isIntegral_smul_iff L _).mpr fun x hx y hy ↦ ?_
  obtain ⟨a, ha⟩ := isIntegral_iff.mp h x hx y hy
  exact ⟨m * a, by rw [Real.sq_sqrt m.cast_nonneg, ha]; push_cast; ring⟩

/-- Scaling an integral lattice by the square root of an even natural number gives an even
lattice. -/
theorem IsIntegral.isEven_sqrt_smul (h : IsIntegral L) {m : ℕ} (hm : Even m) :
    IsEven (√(m : ℝ) • L) := by
  refine (isEven_smul_iff L _).mpr fun x hx ↦ ?_
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨a, ha⟩ := isIntegral_iff.mp h x hx x hx
  rw [real_inner_self_eq_norm_sq] at ha
  exact ⟨k * a, by rw [Real.sq_sqrt (k + k).cast_nonneg, ha]; push_cast; ring⟩

variable (L) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L]

/-- Scaling a full lattice by {lean}`c` multiplies its determinant by $`c^{2n}`, where $`n` is the
dimension of the space. -/
@[simp]
theorem det_smul {c : ℝ} : det (c • L) = c ^ (2 * finrank ℝ E) * det L := by
  rw [det_def, det_def, covolume_smul L volume, mul_pow, ← pow_mul, mul_comm (finrank ℝ E),
    pow_mul, pow_mul, sq_abs]

/-- Scaling a full lattice by $`\sqrt{m}`, for a natural number {lean}`m`, multiplies its
determinant by $`m^n`, where $`n` is the dimension of the space. -/
theorem det_sqrt_smul {m : ℕ} : det (√(m : ℝ) • L) = m ^ finrank ℝ E * det L := by
  rw [det_smul L, pow_mul, Real.sq_sqrt m.cast_nonneg]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- For an orthonormal basis {lean}`b` and a natural number {lean}`m`, the scaled cubic lattice
$`\sqrt{m} \cdot \mathbb{Z} b` has determinant $`m^n`, where $`n` is the dimension of the space. For
instance $`\sqrt{2} \mathbb{Z}^2` has determinant $`4`. -/
theorem det_sqrt_smul_span_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {m : ℕ} : det (√(m : ℝ) • span ℤ (Set.range b)) = m ^ finrank ℝ E := by
  have hu := isUnimodular_span_orthonormalBasis b
  -- The lattice instances of `span ℤ (Set.range b)` are those of the `ℤ`-span of a basis.
  rw [← b.coe_toBasis] at hu ⊢
  rw [det_sqrt_smul, hu.det_eq_one, mul_one]

variable {L}

omit [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Scaling an integral lattice {lean}`L` in a space of dimension $`n` by $`\sqrt{m}` multiplies the
order of its discriminant group by $`m^n`, where the order is the junk value $`0` if the group is
infinite. For $`m = 0` both sides vanish when the space is nontrivial, and equal $`1` otherwise; if
{lean}`L` does not span the space, both sides vanish. -/
theorem IsIntegral.card_discriminantGroup_sqrt_smul (h : IsIntegral L) {m : ℕ} :
    Nat.card (DiscriminantGroup (√(m : ℝ) • L)) =
      m ^ finrank ℝ E * Nat.card (DiscriminantGroup L) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.cast_zero, Real.sqrt_zero, zero_smul, Submodule.zero_eq_bot]
    rcases subsingleton_or_nontrivial E with _ | _
    · simp [Module.finrank_zero_of_subsingleton]
    · rw [Nat.card_eq_zero_of_infinite, zero_pow Module.finrank_pos.ne', zero_mul]
  by_cases hfull : span ℝ (L : Set E) = ⊤
  · borelize E
    have := h.discreteTopology
    have : IsZLattice ℝ L := ⟨hfull⟩
    have : NeZero √(m : ℝ) := ⟨Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))⟩
    refine Nat.cast_injective (R := ℝ) ?_
    rw [← (h.sqrt_smul m).det_eq_card_discriminantGroup, det_sqrt_smul L,
      h.det_eq_card_discriminantGroup, Nat.cast_mul, Nat.cast_pow]
  · have hne : span ℝ ((√(m : ℝ) • L : Submodule ℤ E) : Set E) ≠ ⊤ := fun hc ↦
      hfull <| top_unique <| by
        rw [← hc, coe_pointwise_smul]
        exact Submodule.span_smul_le _ _
    have := infinite_discriminantGroup_of_span_ne_top hne
    have := infinite_discriminantGroup_of_span_ne_top hfull
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite, mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- For an orthonormal basis {lean}`b` and a natural number {lean}`m`, the discriminant group of the
scaled cubic lattice $`\sqrt{m} \cdot \mathbb{Z} b` has {name}`Nat.card` equal to $`m^n`, where $`n`
is the dimension of the space, which for $`m \ne 0` is $`\det(\sqrt{m} \cdot \mathbb{Z}(b))`. For
$`m = 0` the lattice is $`0` and its discriminant group is the whole space: for $`n > 0` it is
infinite, so {name}`Nat.card` returns the junk value $`0 = 0^n`, and for $`n = 0` it is trivial and
{name}`Nat.card` returns $`1 = 0^0`. For instance the discriminant group $`(\mathbb{Z}/2)^2` of
$`\sqrt{2} \mathbb{Z}^2` has order $`4`. -/
theorem natCard_discriminantGroup_sqrt_smul_span_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {m : ℕ} :
    Nat.card (DiscriminantGroup (√(m : ℝ) • span ℤ (Set.range b))) = m ^ finrank ℝ E := by
  have := b.toBasis.finiteDimensional_of_finite
  have hu := isUnimodular_span_orthonormalBasis b
  rw [hu.isIntegral.card_discriminantGroup_sqrt_smul, hu.card_discriminantGroup_eq_one, mul_one]

omit [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- In positive dimension, scaling an integral lattice by {lean}`c` with $`1 < |c|` never gives a
unimodular lattice: if $`c \cdot L` is unimodular then {lean}`L` is full, and the determinant
becomes $`c^{2n} \det L > 1`. -/
theorem IsIntegral.not_isUnimodular_smul [Nontrivial E] (h : IsIntegral L) {c : ℝ}
    (hc : 1 < |c|) : ¬ IsUnimodular (c • L) := by
  borelize E
  have := h.discreteTopology
  have hc0 : c ≠ 0 := abs_pos.mp (one_pos.trans hc)
  have : NeZero c := ⟨hc0⟩
  intro hu
  -- A unimodular lattice spans the space, and `c • L` spans no more than `L` does.
  have : IsZLattice ℝ L := ⟨top_unique <| by
    rw [← hu.span_eq_top, coe_pointwise_smul]
    exact Submodule.span_smul_le _ c⟩
  have hdet := hu.det_eq_one
  rw [det_smul L, pow_mul, ← sq_abs, ← pow_mul] at hdet
  have hlt : 1 < |c| ^ (2 * finrank ℝ E) :=
    one_lt_pow₀ hc (mul_ne_zero two_ne_zero finrank_pos.ne')
  nlinarith [h.one_le_det]

omit [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- In positive dimension, scaling an integral lattice by $`\sqrt{m}` for a natural number $`m > 1`
never gives a unimodular lattice. For instance $`\sqrt{2} \cdot E_8` is even and integral but not
unimodular. -/
theorem IsIntegral.not_isUnimodular_sqrt_smul [Nontrivial E] (h : IsIntegral L) {m : ℕ}
    (hm : 1 < m) : ¬ IsUnimodular (√(m : ℝ) • L) :=
  h.not_isUnimodular_smul <| by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.lt_sqrt zero_le_one, one_pow]
    exact_mod_cast hm

omit [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- In positive dimension, scaling a unimodular lattice by {lean}`c` with $`|c| \ne 1` never gives a
unimodular lattice. In the zero space every lattice is unimodular
({name}`ZLattice.isUnimodular_of_subsingleton`). -/
theorem IsUnimodular.not_isUnimodular_smul [Nontrivial E] (h : IsUnimodular L) {c : ℝ}
    (hc : |c| ≠ 1) : ¬ IsUnimodular (c • L) := by
  borelize E
  have := h.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨h.span_eq_top⟩
  intro hu
  rcases eq_or_ne c 0 with rfl | hc0
  · -- The lattice `0 • L` is zero, which is unimodular only in the zero space.
    rw [zero_smul, zero_eq_bot, isUnimodular_bot_iff] at hu
    exact not_subsingleton E hu
  · have : NeZero c := ⟨hc0⟩
    have hdet := hu.det_eq_one
    rw [det_smul L, h.det_eq_one, mul_one, pow_mul, ← sq_abs, ← pow_mul,
      pow_eq_one_iff_of_nonneg (abs_nonneg c) (mul_ne_zero two_ne_zero finrank_pos.ne')] at hdet
    exact hc hdet

end InnerProductSpace

end ZLattice
