/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
public import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The order $`\mathbb{Z} + f \mathcal{O} K`

For a positive integer $`f`, the set $`\mathbb{Z} + f \mathcal{O} K` of algebraic integers congruent
to a rational integer modulo $`f` is an order of the number field $`K`. In a quadratic field it is
the order of conductor $`f`, and every order arises this way for exactly one $`f`; that comparison
lives in
{module -checked}`TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor`. This
file collects what holds in every degree $`n = [K : \mathbb{Q}]`.

Modulo $`f \mathcal{O} K`, the order $`\mathbb{Z} + f \mathcal{O} K` is the image of $`\mathbb{Z}`.
Since a rational integer divisible by $`f` in $`\mathcal{O} K` is divisible by $`f` in
$`\mathbb{Z}`, this image is $`\mathbb{Z} / f`, of size $`f` inside a ring of size $`f^n`. Hence
$`[\mathcal{O} K : \mathbb{Z} + f \mathcal{O} K] = f^{n - 1}`, the discriminant is
$`f^{2(n - 1)} \operatorname{disc}(K)`, and the residue ring of the order modulo $`f \mathcal{O} K`
is $`\mathbb{Z} / f`. Moreover, for $`f > 1`, the only roots of unity in
$`\mathbb{Z} + f \mathcal{O} K` are $`\pm1`: replacing $`a` in $`\zeta = a + f y` by its balanced
residue modulo $`f` places $`y` strictly inside the unit disk at every infinite place, forcing
$`y = 0`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.intAddMulOrder` of $`K` and $`f`: the order
  $`\mathbb{Z} + f \mathcal{O} K`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.quotientIntAddMulOrderEquiv`: the residue
  ring of $`\mathbb{Z} + f \mathcal{O} K` modulo $`f \mathcal{O} K` is {forward_lean}`ZMod f`; it
  sends the class of $`a + f y` to $`a`
  ({forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.quotientIntAddMulOrderEquiv_mk`).

## Main results

* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.index_intAddMulOrder`:
  $`[\mathcal{O} K : \mathbb{Z} + f \mathcal{O} K] = f^{n - 1}`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.discr_intAddMulOrder`: the discriminant of
  $`\mathbb{Z} + f \mathcal{O} K` is $`f^{2(n - 1)} \operatorname{disc}(K)`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.intAddMulOrder_le_intAddMulOrder_iff`: for
  $`n \ge 2`, $`\mathbb{Z} + f \mathcal{O} K \subseteq \mathbb{Z} + g \mathcal{O} K` exactly when
  $`g \mid f`; the inclusion for $`g \mid f` holds in every degree
  ({forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.intAddMulOrder_le_intAddMulOrder_of_dvd`).
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.intAddMulOrder_inj`: for $`n \ge 2`, the
  orders $`\mathbb{Z} + f \mathcal{O} K` are pairwise distinct.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.mem_intAddMulOrder_iff_exists_of_forall_exists`,
  {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.toSubmodule_intAddMulOrder_eq_span_of_forall_exists`,
  {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.intAddMulOrder_eq_adjoin_of_forall_exists`:
  if $`\mathcal{O} K = \mathbb{Z} + \mathbb{Z} \theta`, as in a quadratic field, then
  $`\mathbb{Z} + f \mathcal{O} K = \mathbb{Z} + \mathbb{Z} \cdot f \theta = \mathbb{Z}[f \theta]`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.map_mem_intAddMulOrder_iff`: an isomorphism
  of number fields $`K \simeq_{+*} L` carries $`\mathbb{Z} + f \mathcal{O} K` onto
  $`\mathbb{Z} + f \mathcal{O} L`; conversely, for $`n \ge 2`, it carries
  $`\mathbb{Z} + f \mathcal{O} K` onto $`\mathbb{Z} + g \mathcal{O} L` only if $`f = g`
  ({forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.eq_of_forall_map_mem_intAddMulOrder_iff`).
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.card_pic_intAddMulOrder_one`: the Picard
  group of $`\mathbb{Z} + 1 \mathcal{O} K` has $`h_K` elements.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.index_range_unitsMap_intAddMulOrder_one`:
  the units of $`\mathbb{Z} + 1 \mathcal{O} K` have index $`1` in the units of $`\mathcal{O} K`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.eq_one_or_eq_neg_one_of_mem_intAddMulOrder`:
  for $`f > 1`, the only roots of unity in $`\mathbb{Z} + f \mathcal{O} K` are $`\pm1`.
* {forward}`TauCeti.GlobalNumberFields.NumberFieldOrder.card_units_quotientIntAddMulOrder`: the
  residue ring of $`\mathbb{Z} + f \mathcal{O} K` modulo $`f \mathcal{O} K` has $`\varphi(f)` units.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §7, Lemma 7.2.
* J. Neukirch, _Algebraic Number Theory_, Chapter I, §12.
-/

public section
noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (f : ℕ) [NeZero f]

/-- The $`\mathbb{Z}`-subalgebra $`\mathbb{Z} + f \mathcal{O} K` of {lean}`K`. -/
private def intAddMulSubalgebra : Subalgebra ℤ K where
  carrier := {x | ∃ a : ℤ, ∃ y : 𝓞 K, x = a + f * (y : K)}
  mul_mem' := by
    rintro _ _ ⟨a, y, rfl⟩ ⟨b, z, rfl⟩
    refine ⟨a * b, a * z + b * y + f * y * z, ?_⟩
    simp only [map_add, map_mul, map_intCast, map_natCast]
    push_cast
    ring
  add_mem' := by
    rintro _ _ ⟨a, y, rfl⟩ ⟨b, z, rfl⟩
    exact ⟨a + b, y + z, by simp only [map_add]; push_cast; ring⟩
  algebraMap_mem' a := ⟨a, 0, by simp⟩

/-- *The order $`\mathbb{Z} + f \mathcal{O} K`*: the algebraic integers congruent to a rational
integer modulo {lean}`f`.
-/
def intAddMulOrder : NumberFieldOrder K where
  toSubalgebra := intAddMulSubalgebra K f
  finite := by
    have h : intAddMulSubalgebra K f ≤ integralClosure ℤ K := by
      rintro _ ⟨a, y, rfl⟩
      exact add_mem (Subalgebra.algebraMap_mem _ a)
        (mul_mem (Subalgebra.natCast_mem _ f) y.property)
    have : Module.Finite ℤ (integralClosure ℤ K) := inferInstanceAs (Module.Finite ℤ (𝓞 K))
    exact Module.Finite.of_injective (Subalgebra.inclusion h).toLinearMap
      (Subalgebra.inclusion_injective h)
  spans := by
    refine top_unique ((maximalNumberFieldOrder K).spans.symm.trans_le (Submodule.span_le.mpr ?_))
    intro y hy
    rw [SetLike.mem_coe, maximalNumberFieldOrder_toSubalgebra] at hy
    have hf : (f : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
    have hy' : y = (f : ℚ)⁻¹ • ((f : K) * y) := by
      rw [Rat.smul_def]
      push_cast
      field_simp
    rw [hy']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ⟨y, hy⟩, by simp⟩)

namespace NumberFieldOrder

variable {K f}

/-- An element of {lean}`K` lies in $`\mathbb{Z} + f \mathcal{O} K` exactly when it is a rational
integer plus {lean}`f` times an algebraic integer. -/
@[simp]
theorem mem_intAddMulOrder {x : K} :
    x ∈ (intAddMulOrder K f).toSubalgebra ↔ ∃ a : ℤ, ∃ y : 𝓞 K, x = a + f * (y : K) :=
  Iff.rfl

/-- An algebraic integer lies in $`\mathbb{Z} + f \mathcal{O} K` exactly when it is a rational
integer plus {lean}`f` times an algebraic integer. -/
theorem mem_toRingOfIntegers_intAddMulOrder {x : 𝓞 K} :
    x ∈ (intAddMulOrder K f).toRingOfIntegers ↔ ∃ a : ℤ, ∃ y : 𝓞 K, x = a + f * y := by
  rw [mem_toRingOfIntegers, mem_intAddMulOrder]
  refine exists_congr fun a ↦ exists_congr fun y ↦ ?_
  rw [← RingOfIntegers.coe_injective.eq_iff]
  simp

/-- An algebraic integer lies in $`\mathbb{Z} + f \mathcal{O} K` exactly when its residue modulo
{lean}`f` is the residue of a rational integer. -/
private theorem mem_toRingOfIntegers_intAddMulOrder_iff_mk {x : 𝓞 K} :
    x ∈ (intAddMulOrder K f).toRingOfIntegers ↔
      ∃ a : ℤ, (a : 𝓞 K ⧸ Ideal.span {(f : 𝓞 K)}) = Ideal.Quotient.mk _ x := by
  rw [mem_toRingOfIntegers_intAddMulOrder]
  refine exists_congr fun a ↦ ?_
  rw [← map_intCast (Ideal.Quotient.mk (Ideal.span {(f : 𝓞 K)})) a, eq_comm, Ideal.Quotient.eq,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by ring⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [mul_comm, hy]; ring⟩

variable (K f)

/-- *The index of $`\mathbb{Z} + f \mathcal{O} K`.* For a number field of degree $`n`,
$`[\mathcal{O} K : \mathbb{Z} + f \mathcal{O} K] = f^{n - 1}`. -/
@[simp]
theorem index_intAddMulOrder :
    (intAddMulOrder K f).index = f ^ (Module.finrank ℚ K - 1) := by
  set I := Ideal.span {(f : 𝓞 K)}
  set π := Ideal.Quotient.mk I
  -- The order is the preimage of the additive subgroup `ℤ · 1` of `𝓞 K / f`.
  have hS : (Subalgebra.toSubmodule (intAddMulOrder K f).toRingOfIntegers).toAddSubgroup =
      (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ I)).comap π.toAddMonoidHom := by
    ext x
    rw [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule,
      mem_toRingOfIntegers_intAddMulOrder_iff_mk]
    simp [AddSubgroup.mem_zmultiples_iff, π, I]
  have hindex : (intAddMulOrder K f).index = (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ I)).index := by
    rw [index_eq_addSubgroup_index, hS,
      AddSubgroup.index_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  -- `𝓞 K / f` has `f ^ n` elements, and its subgroup `ℤ · 1` has `f`.
  have hcard : Nat.card (𝓞 K ⧸ I) = f ^ Module.finrank ℚ K :=
    RingOfIntegers.natCard_quotient_span_natCast f
  have hone : Nat.card (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ I)) = f := by
    rw [Nat.card_zmultiples, CharP.eq _ (CharP.addOrderOf_one _)
      (RingOfIntegers.charP_quotient_span_natCast K f)]
  have hmul := (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ I)).index_mul_card
  rw [hone, hcard, ← pow_sub_one_mul Module.finrank_pos.ne'] at hmul
  exact hindex.trans (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_neZero f) hmul)

/-- *The discriminant of $`\mathbb{Z} + f \mathcal{O} K`.* For a number field of degree $`n`, the
order $`\mathbb{Z} + f \mathcal{O} K` has discriminant $`f^{2(n - 1)} \operatorname{disc}(K)`. -/
theorem discr_intAddMulOrder :
    (intAddMulOrder K f).discr =
      (f : ℤ) ^ (2 * (Module.finrank ℚ K - 1)) * NumberField.discr K := by
  rw [discr_eq_index_sq_mul, index_intAddMulOrder]
  push_cast
  ring

/-- $`\mathbb{Z} + 1 \mathcal{O} K` is the maximal order. -/
@[simp]
theorem intAddMulOrder_one : intAddMulOrder K 1 = maximalNumberFieldOrder K :=
  (index_eq_one_iff _).mp (by simp [index_intAddMulOrder])

/-- *The maximal-order specialization.* The Picard group of $`\mathbb{Z} + 1 \mathcal{O} K` has
$`h_K` elements. -/
theorem card_pic_intAddMulOrder_one :
    Nat.card (Pic (intAddMulOrder K 1)) = Nat.card (ClassGroup (𝓞 K)) := by
  rw [intAddMulOrder_one]
  exact Nat.card_congr (maximalOrderPicEquiv K).toEquiv

/-- *The unit index of the maximal order.* Every unit of {lean}`𝓞 K` is a unit of
$`\mathbb{Z} + 1 \mathcal{O} K`, so $`[(\mathcal{O} K)^x : O_1^x] = 1`. -/
@[simp]
theorem index_range_unitsMap_intAddMulOrder_one :
    (Units.map ((intAddMulOrder K 1).toRingOfIntegers.val :
      (intAddMulOrder K 1).toRingOfIntegers →* 𝓞 K)).range.index = 1 := by
  rw [Subgroup.index_eq_one, MonoidHom.range_eq_top]
  intro ε
  have hmem (x : 𝓞 K) : x ∈ (intAddMulOrder K 1).toRingOfIntegers :=
    mem_toRingOfIntegers_intAddMulOrder.mpr ⟨0, x, by simp⟩
  exact ⟨⟨⟨ε, hmem _⟩, ⟨_, hmem _⟩, Subtype.ext ε.mul_inv, Subtype.ext ε.inv_mul⟩,
    Units.ext rfl⟩

/-- If $`g \mid f`, then $`\mathbb{Z} + f \mathcal{O} K \subseteq \mathbb{Z} + g \mathcal{O} K`. -/
theorem intAddMulOrder_le_intAddMulOrder_of_dvd {f g : ℕ} [NeZero f] [NeZero g] (h : g ∣ f) :
    (intAddMulOrder K f).toSubalgebra ≤ (intAddMulOrder K g).toSubalgebra := by
  obtain ⟨k, rfl⟩ := h
  rintro _ ⟨a, y, rfl⟩
  exact ⟨a, k * y, by push_cast; ring⟩

variable {K}

/-- For {lean}`z` on the unit circle with $`z \ne -1` and a balanced residue $`-n < 2 r \le n`
modulo $`n > 1`, the distance $`\|z - r\|` is strictly less than {lean}`n`. -/
private theorem norm_sub_intCast_lt_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ -1)
    {n : ℕ} (hn : 1 < n) {r : ℤ} (hlo : -(n : ℤ) < 2 * r) (hhi : 2 * r ≤ n) :
    ‖z - (r : ℂ)‖ < (n : ℝ) := by
  by_cases h21 : n = 2 ∧ r = 1
  · rcases h21 with ⟨rfl, rfl⟩
    have hpos : 0 < ‖z + 1‖ := norm_pos_iff.mpr fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
    have h1 := Complex.norm_sub_one_sq_eq_of_norm_eq_one hz
    have h2 := Complex.norm_sub_one_sq_eq_of_norm_eq_one (z := -z) (by simpa using hz)
    rw [show -z - 1 = -(z + 1) by ring, norm_neg, Complex.neg_re] at h2
    push_cast
    nlinarith [norm_nonneg (z - 1)]
  · have h1r : (1 : ℝ) + |(r : ℝ)| < (n : ℝ) := by
      exact_mod_cast (show (1 : ℤ) + |r| < n by
        rcases le_or_gt 0 r with hr0 | hr0
        · rw [abs_of_nonneg hr0]; omega
        · rw [abs_of_neg hr0]; omega)
    calc ‖z - (r : ℂ)‖ ≤ ‖z‖ + ‖(r : ℂ)‖ := norm_sub_le _ _
      _ = 1 + |(r : ℝ)| := by rw [hz, Complex.norm_intCast]
      _ < n := h1r

variable {f} in
/-- *Roots of unity in $`\mathbb{Z} + f \mathcal{O} K`.* In any number field, a root of unity lying
in the order $`\mathbb{Z} + f \mathcal{O} K` with $`f > 1` is $`1` or $`-1`. -/
theorem eq_one_or_eq_neg_one_of_mem_intAddMulOrder (hf : 1 < f)
    {u : (𝓞 K)ˣ} (hu : u ∈ NumberField.Units.torsion K)
    (huf : (u : 𝓞 K) ∈ (intAddMulOrder K f).toRingOfIntegers) : u = 1 ∨ u = -1 := by
  by_cases hm1 : u = -1
  · exact Or.inr hm1
  obtain ⟨a, y, hy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp huf
  -- Replace `a` by its balanced representative `r` modulo `f`, with `-f < 2 * r ≤ f`.
  obtain ⟨r, y', hy', hr_lo, hr_hi⟩ :
      ∃ (r : ℤ) (y' : 𝓞 K), (u : 𝓞 K) = r + f * y' ∧ -(f : ℤ) < 2 * r ∧ 2 * r ≤ f := by
    let q : ℤ := if 2 * (a % f) ≤ f then a / f else a / f + 1
    refine ⟨a - f * q, q + y, by rw [hy]; push_cast; ring, ?_⟩
    have := Int.emod_add_mul_ediv a f
    have := Int.emod_nonneg a (show (f : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos a (show (0 : ℤ) < f by omega)
    dsimp only [q]; split_ifs
    · omega
    · rw [mul_add, mul_one]; omega
  -- Every infinite place maps `y'` strictly inside the unit disk, forcing `y' = 0`.
  have hlt : ∀ w : InfinitePlace K, w (y' : K) < 1 := by
    intro w
    set φ : K →+* ℂ := w.embedding
    have hφu : ‖φ ((u : 𝓞 K) : K)‖ = 1 := by
      simpa [φ, InfinitePlace.norm_embedding_eq] using (NumberField.Units.mem_torsion K).mp hu w
    have hφne : φ ((u : 𝓞 K) : K) ≠ -1 := fun h ↦
      hm1 (Units.ext (RingOfIntegers.coe_injective (φ.injective (by simpa using h))))
    have hφeq : φ ((u : 𝓞 K) : K) - (r : ℂ) = (f : ℂ) * φ (y' : K) := by
      have hK : ((u : 𝓞 K) : K) = (r : K) + (f : K) * (y' : K) := by
        simpa using congrArg (algebraMap (𝓞 K) K) hy'
      simpa [sub_eq_iff_eq_add', add_comm] using congrArg φ hK
    have hnorm_lt := norm_sub_intCast_lt_of_norm_eq_one hφu hφne hf hr_lo hr_hi
    have hfy : (f : ℝ) * w (y' : K) = ‖φ ((u : 𝓞 K) : K) - (r : ℂ)‖ := by
      rw [hφeq, norm_mul, Complex.norm_natCast, ← InfinitePlace.norm_embedding_eq w]
    nlinarith [show (0 : ℝ) < f by exact_mod_cast (show 0 < f by omega)]
  have hy'0 : y' = 0 := by
    by_contra hy'0
    exact (hlt (Classical.arbitrary _)).not_ge
      (InfinitePlace.one_le_of_lt_one hy'0 fun z _ ↦ hlt z)
  have hur : (u : 𝓞 K) = r := by simpa [hy'0] using hy'
  have hr1 : |r| = 1 := by
    have h1 := (NumberField.Units.mem_torsion K).mp hu (Classical.arbitrary _)
    rw [← InfinitePlace.norm_embedding_eq] at h1
    exact_mod_cast (show |(r : ℝ)| = 1 by simpa [hur] using h1)
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hr1 with rfl | rfl
  · exact Or.inl (Units.ext (by simpa using hur))
  · exact Or.inr (Units.ext (by simpa using hur))

/-- *Inclusions between the orders $`\mathbb{Z} + f \mathcal{O} K`.* In degree at least two,
$`\mathbb{Z} + f \mathcal{O} K \subseteq \mathbb{Z} + g \mathcal{O} K` exactly when $`g \mid f`. -/
theorem intAddMulOrder_le_intAddMulOrder_iff (hK : 1 < Module.finrank ℚ K) {f g : ℕ}
    [NeZero f] [NeZero g] :
    (intAddMulOrder K f).toSubalgebra ≤ (intAddMulOrder K g).toSubalgebra ↔ g ∣ f := by
  refine ⟨fun h ↦ ?_, intAddMulOrder_le_intAddMulOrder_of_dvd K⟩
  have hdvd := index_dvd_index_of_le h
  rwa [index_intAddMulOrder, index_intAddMulOrder, Nat.pow_dvd_pow_iff (by omega)] at hdvd

/-- *The orders $`\mathbb{Z} + f \mathcal{O} K` are pairwise distinct* in degree at least two. -/
theorem intAddMulOrder_inj (hK : 1 < Module.finrank ℚ K) {f g : ℕ} [NeZero f] [NeZero g] :
    intAddMulOrder K f = intAddMulOrder K g ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hindex := congrArg index h
  rwa [index_intAddMulOrder, index_intAddMulOrder,
    Nat.pow_left_inj (by omega)] at hindex

section Generator

/-! ### Rings of integers of the form $`\mathbb{Z} + \mathbb{Z} \theta` -/

variable {f} {θ : 𝓞 K} (hθ : ∀ y : 𝓞 K, ∃ m n : ℤ, y = m + n * θ)
include hθ

/-- *$`\mathbb{Z} + f \mathcal{O} K = \mathbb{Z} + \mathbb{Z} \cdot f \theta`.* If every algebraic
integer of {lean}`K` is $`m + n \theta` with $`m, n \in \mathbb{Z}`, as in a quadratic field, then
the elements of $`\mathbb{Z} + f \mathcal{O} K` are the $`a + b f \theta` with
$`a, b \in \mathbb{Z}`. -/
theorem mem_intAddMulOrder_iff_exists_of_forall_exists {x : K} :
    x ∈ (intAddMulOrder K f).toSubalgebra ↔ ∃ a b : ℤ, x = a + b * (f * (θ : K)) := by
  rw [mem_intAddMulOrder]
  constructor
  · rintro ⟨a, y, rfl⟩
    obtain ⟨m, n, rfl⟩ := hθ y
    exact ⟨a + f * m, n, by simp; ring⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b * θ, by simp; ring⟩

/-- *$`\mathbb{Z} + f \mathcal{O} K = \mathbb{Z} + \mathbb{Z} \cdot f \theta`* as
$`\mathbb{Z}`-modules, when every algebraic integer of {lean}`K` is $`m + n \theta` with
$`m, n \in \mathbb{Z}`. -/
theorem toSubmodule_intAddMulOrder_eq_span_of_forall_exists :
    Subalgebra.toSubmodule (intAddMulOrder K f).toSubalgebra =
      Submodule.span ℤ {1, (f : K) * θ} := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_intAddMulOrder_iff_exists_of_forall_exists hθ,
    Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

/-- *$`\mathbb{Z} + f \mathcal{O} K = \mathbb{Z}[f \theta]`* when every algebraic integer of
{lean}`K` is $`m + n \theta` with $`m, n \in \mathbb{Z}`. -/
theorem intAddMulOrder_eq_adjoin_of_forall_exists :
    (intAddMulOrder K f).toSubalgebra = Algebra.adjoin ℤ {(f : K) * θ} := by
  refine le_antisymm (fun x hx ↦ ?_) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    ((mem_intAddMulOrder_iff_exists_of_forall_exists hθ).mpr ⟨0, 1, by simp⟩)))
  obtain ⟨a, b, rfl⟩ := (mem_intAddMulOrder_iff_exists_of_forall_exists hθ).mp hx
  exact add_mem (intCast_mem _ a)
    (mul_mem (intCast_mem _ b) (Algebra.self_mem_adjoin_singleton _ _))

end Generator

section Map

variable {L : Type*} [Field L] [NumberField L] {f}

/-- A ring homomorphism of number fields {lean}`K →+* L` maps $`\mathbb{Z} + f \mathcal{O} K` into
$`\mathbb{Z} + f \mathcal{O} L`. -/
theorem map_mem_intAddMulOrder (e : K →+* L) {x : K}
    (hx : x ∈ (intAddMulOrder K f).toSubalgebra) : e x ∈ (intAddMulOrder L f).toSubalgebra := by
  obtain ⟨a, y, rfl⟩ := hx
  exact ⟨a, RingOfIntegers.mapRingHom e y, by simp⟩

/-- *Isomorphisms of number fields preserve the orders $`\mathbb{Z} + f \mathcal{O} K`*: an
isomorphism {lean}`e : K ≃+* L` carries $`\mathbb{Z} + f \mathcal{O} K` onto
$`\mathbb{Z} + f \mathcal{O} L`. -/
theorem map_mem_intAddMulOrder_iff (e : K ≃+* L) {x : K} :
    e x ∈ (intAddMulOrder L f).toSubalgebra ↔ x ∈ (intAddMulOrder K f).toSubalgebra :=
  ⟨fun h ↦ by simpa using map_mem_intAddMulOrder (e.symm : L →+* K) h,
    map_mem_intAddMulOrder (e : K →+* L)⟩

/-- *The integer {lean}`f` is an isomorphism invariant of $`\mathbb{Z} + f \mathcal{O} K`.* In
degree at least two, if an isomorphism of number fields {lean}`e : K ≃+* L` carries
$`\mathbb{Z} + f \mathcal{O} K` onto $`\mathbb{Z} + g \mathcal{O} L`, then $`f = g`. -/
theorem eq_of_forall_map_mem_intAddMulOrder_iff (hK : 1 < Module.finrank ℚ K) (e : K ≃+* L)
    {f g : ℕ} [NeZero f] [NeZero g]
    (h : ∀ x, e x ∈ (intAddMulOrder L g).toSubalgebra ↔ x ∈ (intAddMulOrder K f).toSubalgebra) :
    f = g :=
  (intAddMulOrder_inj hK).mp
    (ext (Subalgebra.ext fun x ↦ (h x).symm.trans (map_mem_intAddMulOrder_iff e)))

end Map

variable {f} in
/-- An element $`a + f y` of $`\mathbb{Z} + f \mathcal{O} K` is congruent to {lean}`a` modulo
$`f \mathcal{O} K`. -/
private theorem mk_eq_intCast {x : (intAddMulOrder K f).toRingOfIntegers} {a : ℤ} {y : 𝓞 K}
    (hxy : (x : 𝓞 K) = a + f * y) :
    Ideal.Quotient.mk ((Ideal.span {(f : 𝓞 K)}).comap
      ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →+* 𝓞 K)) x = a := by
  exact (Ideal.Quotient.eq.mpr (by simp [hxy, Ideal.mem_span_singleton])).trans (map_intCast _ a)

variable (K)

/-- *The residue ring of $`\mathbb{Z} + f \mathcal{O} K` modulo $`f \mathcal{O} K` is
$`\mathbb{Z} / f`.* Every element of the order is congruent to a rational integer modulo
$`f \mathcal{O} K`, and a rational integer lies in $`f \mathcal{O} K` exactly when {lean}`f` divides
it. -/
def quotientIntAddMulOrderEquiv :
    (intAddMulOrder K f).toRingOfIntegers ⧸ (Ideal.span {(f : 𝓞 K)}).comap
      ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →+* 𝓞 K) ≃+* ZMod f :=
  let O := (intAddMulOrder K f).toRingOfIntegers
  let J := (Ideal.span {(f : 𝓞 K)}).comap (O.val : O →+* 𝓞 K)
  let ψ := Int.castRingHom (O ⧸ J)
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, y, hxy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp x.property
    exact ⟨a, by rw [eq_intCast, mk_eq_intCast hxy]⟩
  have hker : RingHom.ker ψ = Ideal.span {(f : ℤ)} := by
    ext a
    rw [RingHom.mem_ker, eq_intCast, ← map_intCast (Ideal.Quotient.mk J),
      Ideal.Quotient.eq_zero_iff_mem]
    simp only [J, Ideal.mem_comap, map_intCast, Ideal.mem_span_singleton]
    norm_cast
  ((RingHom.quotientKerEquivOfSurjective hsurj).symm.trans (Ideal.quotEquivOfEq hker)).trans
    (Int.quotientSpanNatEquivZMod f)

variable {f} in
/-- The residue of $`a + f y` in $`\mathbb{Z} / f` is the residue of {lean}`a`. -/
theorem quotientIntAddMulOrderEquiv_mk {x : (intAddMulOrder K f).toRingOfIntegers} {a : ℤ}
    {y : 𝓞 K} (hxy : (x : 𝓞 K) = a + f * y) :
    quotientIntAddMulOrderEquiv K f (Ideal.Quotient.mk _ x) = a := by
  rw [mk_eq_intCast hxy, map_intCast]

/-- *The residue ring of $`\mathbb{Z} + f \mathcal{O} K` modulo $`f \mathcal{O} K` has $`\varphi(f)`
units.* -/
theorem card_units_quotientIntAddMulOrder :
    Nat.card ((intAddMulOrder K f).toRingOfIntegers ⧸ (Ideal.span {(f : 𝓞 K)}).comap
      ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →+* 𝓞 K))ˣ = f.totient := by
  rw [Nat.card_congr (Units.mapEquiv (quotientIntAddMulOrderEquiv K f).toMulEquiv).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

end NumberFieldOrder

end TauCeti.GlobalNumberFields
