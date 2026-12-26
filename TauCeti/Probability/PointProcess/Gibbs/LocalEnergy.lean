/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
public import TauCeti.Probability.PointProcess.Finite.Papangelou
import scripts.DocRoles

set_option doc.verso true

/-!
# Local energies, Boltzmann factors and finite range

An _energy_ of a Gibbs point process is a function $`H` on the finite configurations of a space $`S`
with values in $`(-\infty, \infty]`, here {lean}`WithTop ℝ`. This file sets up the quantities
through which such an energy enters the equilibrium equations of the infinite-volume theory.

* The _local energy_ $`\operatorname{localEnergy}(H, x, \xi)` of a point $`\xi` in a configuration
  $`x` is $`H(x \cup \{\xi\}) - H(x)`, with the convention $`\infty - \infty = 0`: it is $`0` when
  $`H x = \top`. The configuration comes first and the point second, as for
  {name}`TauCeti.Probability.papangelou`.
* The _Boltzmann factor_ {forward_lean (ns := TauCeti.Probability.IsFiniteRange)}`boltzmann β e` is
  $`\exp(-\beta(e))` for a finite energy $`e`; for $`e = \top` it is $`0` when $`\beta \ne 0` and
  $`1` when $`\beta = 0`, so that at $`\beta = 0` every weight is $`1`.
* $`H` has _finite range_ $`R` ($`\operatorname{IsFiniteRange}(H, R)`) if at every configuration of
  finite energy the local energy of a new point depends only on the points within distance $`R` of
  it. The restriction to configurations of finite energy is needed for hard cores: there the local
  energy is $`0` at a configuration of infinite energy, by the convention above, and $`\top` at a
  subconfiguration with a point within the hard-core distance.
* $`H` is _translation invariant_ ($`\operatorname{IsTranslationInvariant}(H)`) if
  $`H(x + v) = H(x)` for every configuration $`x` and every vector $`v`.

## Main results

* {forward (full := TauCeti.Probability.add_localEnergy)}`add_localEnergy`:
  $`H(x) + \operatorname{localEnergy}(H, x, \xi) = H(x \cup \{\xi\})` when $`H x \ne \top`;
  conversely
  {forward (full := TauCeti.Probability.localEnergy_eq_of_add_eq)}`localEnergy_eq_of_add_eq`
  identifies the local energy by this equation.
* {forward (full := TauCeti.Probability.localEnergy_of_mem)}`localEnergy_of_mem`: the local energy
  of a point of the configuration is $`0`.
* {forward (full := TauCeti.Probability.boltzmann_add)}`boltzmann_add`: the Boltzmann factor is
  multiplicative, including at $`\top` and at $`\beta = 0`.
* {forward (full := TauCeti.Probability.papangelou_boltzmann)}`papangelou_boltzmann`: at a
  configuration of finite energy, the Papangelou intensity of the weight
  $`x \mapsto \operatorname{boltzmann}(\beta, H(x))` is the Boltzmann factor of the local energy.
* {forward (full := TauCeti.Probability.localEnergy_sum_offDiag)}`localEnergy_sum_offDiag`,
  {forward (full := TauCeti.Probability.isFiniteRange_sum_offDiag)}`isFiniteRange_sum_offDiag`: for
  a pair interaction $`g`, the energy $`\sum_{\xi \ne \eta} g \xi \eta` has local energy
  $`\sum_{\eta \in x} (g \xi \eta + g \eta \xi)` at a configuration of finite energy and a new point
  $`\xi \notin x`, and it has finite range $`R` when $`g \xi \eta = 0` for
  $`\operatorname{dist} \xi \eta > R`.
* {forward (full := TauCeti.Probability.IsFiniteRange.mono)}`IsFiniteRange.mono`: for an energy that
  is finite on subconfigurations of configurations of finite energy, finite range $`R` implies
  finite range $`R'` for every $`R' \ge R`.
* {forward (full := TauCeti.Probability.IsTranslationInvariant.localEnergy_image)}`IsTranslationInvariant.localEnergy_image`:
  the local energy of a translation-invariant energy is translation invariant.

All statements are in the namespace TauCeti.Probability.

## References

* D. Dereudre, Introduction to the theory of Gibbs point processes, in D. Coupier (ed.),
  _Stochastic Geometry_, Lecture Notes in Mathematics 2237, Springer, 2019, pp. 181–229:
  Definitions 5.3–5.4, pp. 190–192, and Definition 5.7, p. 198.

The definitions are adapted from the file MSSS/GibbsPointProcesses/InfiniteVolume.lean of B. Braams,
[bjbraams/lean-MSSS](https://github.com/bjbraams/lean-MSSS),
{url}`https://github.com/bjbraams/lean-MSSS`.
-/

public section

open Finset

namespace TauCeti.Probability

variable {S : Type*}

/-! ### The local energy -/

section LocalEnergy

variable [DecidableEq S] {H : Finset S → WithTop ℝ} {x : Finset S} {ξ : S}

/-- The _local energy_ {lean}`H (x ∪ {ξ}) - H x` of a point {lean}`ξ` in a finite configuration
{lean}`x`, with values in $`(-\infty, \infty]` and the convention $`\infty - \infty = 0`: it is $`0`
when {lean}`H x = ⊤`, and $`\top` when {lean}`H x ≠ ⊤` and {lean}`H (x ∪ {ξ}) = ⊤`. The
configuration comes first. -/
noncomputable def localEnergy (H : Finset S → WithTop ℝ) (x : Finset S) (ξ : S) : WithTop ℝ :=
  if H x = ⊤ then 0 else if h : H (insert ξ x) = ⊤ then ⊤ else
    (((H (insert ξ x)).untop h - (H x).untopD 0 : ℝ) : WithTop ℝ)

theorem localEnergy_def (H : Finset S → WithTop ℝ) (x : Finset S) (ξ : S) :
    localEnergy H x ξ = if H x = ⊤ then 0 else if h : H (insert ξ x) = ⊤ then ⊤ else
      (((H (insert ξ x)).untop h - (H x).untopD 0 : ℝ) : WithTop ℝ) :=
  (rfl)

/-- The local energy at a configuration of infinite energy is $`0`, by the convention
$`\infty - \infty = 0`, whatever the energy with the point added. -/
@[simp]
theorem localEnergy_of_eq_top (hx : H x = ⊤) (ξ : S) : localEnergy H x ξ = 0 := by
  rw [localEnergy_def, ite_eq_left hx]

/-- The local energy of a point whose addition makes a finite energy infinite is $`\top`. -/
@[simp]
theorem localEnergy_of_insert_eq_top (hx : H x ≠ ⊤) (h : H (insert ξ x) = ⊤) :
    localEnergy H x ξ = ⊤ := by
  rw [localEnergy_def, ite_eq_right hx, dite_eq_left h]

/-- The local energy between two configurations of finite energy is the difference of the
energies. -/
theorem localEnergy_of_ne_top (hx : H x ≠ ⊤) (h : H (insert ξ x) ≠ ⊤) :
    localEnergy H x ξ = (((H (insert ξ x)).untop h - (H x).untop hx : ℝ) : WithTop ℝ) := by
  rw [localEnergy_def, ite_eq_right hx, dite_eq_right h]
  congr 2
  exact (WithTop.untopD_eq_iff.2 (Or.inl (WithTop.coe_untop _ hx).symm))

/-- At a configuration of finite energy, adding the local energy of a point to the energy gives
the energy of the configuration with the point added. -/
theorem add_localEnergy (hx : H x ≠ ⊤) (ξ : S) : H x + localEnergy H x ξ = H (insert ξ x) := by
  by_cases h : H (insert ξ x) = ⊤
  · rw [localEnergy_of_insert_eq_top hx h, WithTop.add_top, h]
  · rw [localEnergy_of_ne_top hx h]
    nth_rw 1 [← WithTop.coe_untop _ hx]
    rw [← WithTop.coe_add, add_sub_cancel, WithTop.coe_untop]

/-- At a configuration of finite energy, the local energy of {lean}`ξ` is the unique {lean}`e` with
{lean}`H x + e = H (x ∪ {ξ})`. -/
theorem localEnergy_eq_of_add_eq (hx : H x ≠ ⊤) {e : WithTop ℝ} (h : H x + e = H (insert ξ x)) :
    localEnergy H x ξ = e :=
  WithTop.add_left_cancel hx ((add_localEnergy hx ξ).trans h.symm)

/-- The local energy is $`\top` exactly when adding the point makes a finite energy infinite. -/
@[simp]
theorem localEnergy_eq_top_iff : localEnergy H x ξ = ⊤ ↔ H x ≠ ⊤ ∧ H (insert ξ x) = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ localEnergy_of_insert_eq_top h.1 h.2⟩
  have hx : H x ≠ ⊤ := fun hx ↦ WithTop.zero_ne_top ((localEnergy_of_eq_top hx ξ).symm.trans h)
  exact ⟨hx, by rw [← add_localEnergy hx ξ, h, WithTop.add_top]⟩

/-- The local energy of a point that already belongs to the configuration is $`0`. -/
@[simp]
theorem localEnergy_of_mem (H : Finset S → WithTop ℝ) (hξ : ξ ∈ x) : localEnergy H x ξ = 0 := by
  by_cases hx : H x = ⊤
  · exact localEnergy_of_eq_top hx ξ
  · exact localEnergy_eq_of_add_eq hx (by rw [add_zero, insert_eq_of_mem hξ])

/-- The local energy of a real-valued energy is the difference of the energies. -/
@[simp]
theorem localEnergy_coe (h : Finset S → ℝ) (x : Finset S) (ξ : S) :
    localEnergy (fun y ↦ (h y : WithTop ℝ)) x ξ = ((h (insert ξ x) - h x : ℝ) : WithTop ℝ) :=
  localEnergy_eq_of_add_eq WithTop.coe_ne_top (by rw [← WithTop.coe_add, add_sub_cancel])

/-- The local energy depends only on the energies of the configuration and of the configuration
with the point added. -/
theorem localEnergy_congr {S' : Type*} [DecidableEq S'] {H' : Finset S' → WithTop ℝ}
    {x' : Finset S'} {ξ' : S'} (h₁ : H x = H' x') (h₂ : H (insert ξ x) = H' (insert ξ' x')) :
    localEnergy H x ξ = localEnergy H' x' ξ' := by
  by_cases hx : H x = ⊤
  · rw [localEnergy_of_eq_top hx, localEnergy_of_eq_top (h₁ ▸ hx)]
  · exact localEnergy_eq_of_add_eq hx (by rw [h₁, h₂, add_localEnergy (h₁ ▸ hx)])

end LocalEnergy

/-! ### The Boltzmann factor -/

section Boltzmann

/-- The _Boltzmann factor_ $`\exp(-\beta(e))` of an energy {lean}`e` in $`(-\infty, \infty]` at
inverse temperature {lean}`β`. For $`e = \top` it is $`0` when $`\beta \ne 0` and $`1` when
$`\beta = 0`. -/
noncomputable def boltzmann (β : ℝ) (e : WithTop ℝ) : ℝ :=
  if h : e = ⊤ then (if β = 0 then 1 else 0) else Real.exp (-β * e.untop h)

theorem boltzmann_def (β : ℝ) (e : WithTop ℝ) :
    boltzmann β e = if h : e = ⊤ then (if β = 0 then 1 else 0) else Real.exp (-β * e.untop h) :=
  (rfl)

/-- The Boltzmann factor of a finite energy {lean}`e` is $`\exp(-\beta(e))`. -/
@[simp]
theorem boltzmann_coe (β e : ℝ) : boltzmann β (e : WithTop ℝ) = Real.exp (-β * e) := by
  rw [boltzmann_def, dite_eq_right WithTop.coe_ne_top, WithTop.untop_coe]

/-- The Boltzmann factor of an infinite energy is $`1` at $`\beta = 0` and $`0` otherwise. -/
@[simp]
theorem boltzmann_top (β : ℝ) : boltzmann β ⊤ = if β = 0 then 1 else 0 := by
  rw [boltzmann_def, dite_eq_left rfl]

/-- The Boltzmann factor of an infinite energy vanishes for $`\beta \ne 0`. -/
theorem boltzmann_top_of_ne_zero {β : ℝ} (hβ : β ≠ 0) : boltzmann β ⊤ = 0 := by
  rw [boltzmann_top, ite_eq_right hβ]

/-- At $`\beta = 0` every Boltzmann factor is $`1`, including that of an infinite energy. -/
@[simp]
theorem boltzmann_zero_left (e : WithTop ℝ) : boltzmann 0 e = 1 := by
  induction e using WithTop.recTopCoe with
  | top => rw [boltzmann_top, ite_eq_left rfl]
  | coe e => rw [boltzmann_coe, neg_zero, zero_mul, Real.exp_zero]

/-- The Boltzmann factor of the energy $`0` is $`1`. -/
@[simp]
theorem boltzmann_zero_right (β : ℝ) : boltzmann β 0 = 1 := by
  rw [← WithTop.coe_zero, boltzmann_coe, mul_zero, Real.exp_zero]

/-- The Boltzmann factor is nonnegative. -/
theorem boltzmann_nonneg (β : ℝ) (e : WithTop ℝ) : 0 ≤ boltzmann β e := by
  induction e using WithTop.recTopCoe with
  | top => rw [boltzmann_top]; split_ifs <;> norm_num
  | coe e => rw [boltzmann_coe]; exact (Real.exp_pos _).le

/-- The Boltzmann factor vanishes exactly for an infinite energy at $`\beta \ne 0`. -/
@[simp]
theorem boltzmann_eq_zero_iff {β : ℝ} {e : WithTop ℝ} : boltzmann β e = 0 ↔ β ≠ 0 ∧ e = ⊤ := by
  induction e using WithTop.recTopCoe with
  | top => by_cases hβ : β = 0 <;> simp [boltzmann_top, hβ]
  | coe e => simp [(Real.exp_pos _).ne']

/-- The Boltzmann factor is multiplicative: {lean}`boltzmann β (e₁ + e₂)` is the product of the
factors of {lean}`e₁` and {lean}`e₂`, also when an energy is infinite and when $`\beta = 0`. -/
theorem boltzmann_add (β : ℝ) (e₁ e₂ : WithTop ℝ) :
    boltzmann β (e₁ + e₂) = boltzmann β e₁ * boltzmann β e₂ := by
  by_cases hβ : β = 0
  · simp [hβ]
  induction e₁ using WithTop.recTopCoe with
  | top => rw [WithTop.top_add, boltzmann_top_of_ne_zero hβ, zero_mul]
  | coe e₁ =>
    induction e₂ using WithTop.recTopCoe with
    | top => rw [WithTop.add_top, boltzmann_top_of_ne_zero hβ, mul_zero]
    | coe e₂ => rw [← WithTop.coe_add, boltzmann_coe, boltzmann_coe, boltzmann_coe, mul_add,
        Real.exp_add]

/-- For $`\beta \ge 0`, the Boltzmann factor of a nonnegative energy is at most $`1`. -/
theorem boltzmann_le_one {β : ℝ} (hβ : 0 ≤ β) {e : WithTop ℝ} (he : 0 ≤ e) :
    boltzmann β e ≤ 1 := by
  induction e using WithTop.recTopCoe with
  | top => rw [boltzmann_top]; split_ifs <;> norm_num
  | coe e =>
    rw [boltzmann_coe, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hβ) (WithTop.coe_nonneg.1 he)

/-- At a configuration {lean}`x` of finite energy, the Papangelou intensity of the Gibbs weight
{lean}`fun y ↦ boltzmann β (H y)` is the Boltzmann factor of the local energy. -/
theorem papangelou_boltzmann [DecidableEq S] (β : ℝ) {H : Finset S → WithTop ℝ} {x : Finset S}
    (hx : H x ≠ ⊤) (ξ : S) :
    papangelou (fun y ↦ boltzmann β (H y)) x ξ = boltzmann β (localEnergy H x ξ) := by
  rw [papangelou_def, ← add_localEnergy hx ξ, boltzmann_add,
    mul_div_cancel_left₀ _ fun h ↦ hx (boltzmann_eq_zero_iff.1 h).2]

end Boltzmann

/-! ### Pair interactions -/

section Pair

variable [DecidableEq S] {g : S → S → WithTop ℝ} {x : Finset S} {ξ : S}

/-- The local energy of the pair-interaction energy $`x \mapsto \sum_{\xi \ne \eta} g \xi \eta`, the
sum over the ordered pairs of distinct points of {lean}`x`, at a configuration of finite energy and
a new point {lean}`ξ`: it is $`\sum_{\eta \in x} (g \xi \eta + g \eta \xi)`. -/
theorem localEnergy_sum_offDiag (hx : ∑ p ∈ x.offDiag, g p.1 p.2 ≠ ⊤) (hξ : ξ ∉ x) :
    localEnergy (fun y ↦ ∑ p ∈ y.offDiag, g p.1 p.2) x ξ = ∑ η ∈ x, (g ξ η + g η ξ) :=
  localEnergy_eq_of_add_eq hx (sum_offDiag_insert hξ fun p ↦ g p.1 p.2).symm

end Pair

/-! ### Finite range -/

section FiniteRange

variable [DecidableEq S] {H : Finset S → WithTop ℝ} {R R' : ℝ}

/-- The energy {lean}`H` has _finite range_ {lean}`R`: at every configuration $`x` of finite energy,
the local energy of a point $`\xi \notin x` is its local energy in the configuration of the points
of $`x` within distance {lean}`R` of $`\xi`. -/
def IsFiniteRange [Dist S] (H : Finset S → WithTop ℝ) (R : ℝ) : Prop :=
  ∀ x ξ, ξ ∉ x → H x ≠ ⊤ → localEnergy H x ξ = localEnergy H (x.filter fun η ↦ dist ξ η ≤ R) ξ

theorem isFiniteRange_def [Dist S] : IsFiniteRange H R ↔ ∀ x ξ, ξ ∉ x → H x ≠ ⊤ →
    localEnergy H x ξ = localEnergy H (x.filter fun η ↦ dist ξ η ≤ R) ξ :=
  Iff.rfl

/-- For an energy of finite range {lean}`R`, the local energy of a new point at a configuration of
finite energy is computed from the points within distance {lean}`R`. -/
theorem IsFiniteRange.localEnergy_eq [Dist S] (h : IsFiniteRange H R) {x : Finset S} {ξ : S}
    (hξ : ξ ∉ x) (hx : H x ≠ ⊤) :
    localEnergy H x ξ = localEnergy H (x.filter fun η ↦ dist ξ η ≤ R) ξ :=
  h x ξ hξ hx

/-- A constant energy has every range. -/
theorem isFiniteRange_const [Dist S] (c : WithTop ℝ) (R : ℝ) :
    IsFiniteRange (fun _ : Finset S ↦ c) R :=
  fun _ _ _ _ ↦ localEnergy_congr rfl rfl

/-- Let {lean}`H` be finite on every subconfiguration of a configuration of finite energy. If
{lean}`H` has finite range {lean}`R`, then it has finite range {lean}`R'` for every $`R' \ge R`. -/
theorem IsFiniteRange.mono [Dist S] (h : IsFiniteRange H R)
    (hH : ∀ x y, y ⊆ x → H x ≠ ⊤ → H y ≠ ⊤) (hR : R ≤ R') : IsFiniteRange H R' := by
  intro x ξ hξ hx
  calc localEnergy H x ξ = localEnergy H (x.filter fun η ↦ dist ξ η ≤ R) ξ := h x ξ hξ hx
    _ = localEnergy H ((x.filter fun η ↦ dist ξ η ≤ R').filter fun η ↦ dist ξ η ≤ R) ξ := by
      rw [filter_filter]
      congr 1
      exact filter_congr fun η _ ↦ ⟨fun hη ↦ ⟨hη.trans hR, hη⟩, fun hη ↦ hη.2⟩
    _ = localEnergy H (x.filter fun η ↦ dist ξ η ≤ R') ξ :=
      (h _ ξ (fun hmem ↦ hξ (mem_of_mem_filter _ hmem)) (hH x _ (filter_subset _ _) hx)).symm

/-- A pair-interaction energy $`x \mapsto \sum_{\xi \ne \eta} g \xi \eta` whose interaction
$`g \xi \eta` vanishes for $`\operatorname{dist} \xi \eta > R` has finite range {lean}`R`. The
interaction takes values in $`(-\infty, \infty]`, so hard cores are covered; a pairwise potential
$`g(\xi, \eta) = \varphi(\operatorname{dist}(\xi, \eta))` with $`\varphi = 0` on $`(R, \infty)` is a
special case. -/
theorem isFiniteRange_sum_offDiag [PseudoMetricSpace S] {g : S → S → WithTop ℝ}
    (hg : ∀ ξ η, R < dist ξ η → g ξ η = 0) :
    IsFiniteRange (fun y ↦ ∑ p ∈ y.offDiag, g p.1 p.2) R := by
  intro x ξ hξ hx
  have hsub : (x.filter fun η ↦ dist ξ η ≤ R).offDiag ⊆ x.offDiag :=
    offDiag_mono (filter_subset _ _)
  have hx' : ∑ p ∈ (x.filter fun η ↦ dist ξ η ≤ R).offDiag, g p.1 p.2 ≠ ⊤ :=
    WithTop.sum_ne_top.2 fun p hp ↦ WithTop.sum_ne_top.1 hx p (hsub hp)
  rw [localEnergy_sum_offDiag hx hξ,
    localEnergy_sum_offDiag hx' fun hmem ↦ hξ (mem_of_mem_filter _ hmem)]
  refine (sum_filter_of_ne fun η _ hη ↦ ?_).symm
  by_contra hlt
  rw [not_le] at hlt
  exact hη (by rw [hg ξ η hlt, hg η ξ (by rwa [dist_comm]), add_zero])

end FiniteRange

/-! ### Translation invariance -/

section TranslationInvariant

variable [DecidableEq S] [Add S] {M : Type*} {H : Finset S → M}

/-- A function {lean}`H` on finite configurations, such as an energy, is _translation invariant_ if
$`H(x + v) = H(x)` for every configuration $`x` and every vector $`v`. -/
def IsTranslationInvariant (H : Finset S → M) : Prop :=
  ∀ x v, H (x.image (· + v)) = H x

theorem isTranslationInvariant_def :
    IsTranslationInvariant H ↔ ∀ x v, H (x.image (· + v)) = H x :=
  Iff.rfl

/-- A translation-invariant function takes the same value on a configuration and on its
translate. -/
theorem IsTranslationInvariant.apply_image_add_right (h : IsTranslationInvariant H)
    (x : Finset S) (v : S) : H (x.image (· + v)) = H x :=
  h x v

/-- A constant function on configurations is translation invariant. -/
theorem isTranslationInvariant_const (c : M) : IsTranslationInvariant fun _ : Finset S ↦ c :=
  fun _ _ ↦ rfl

/-- A function of the number of points is translation invariant. -/
theorem isTranslationInvariant_comp_card [IsRightCancelAdd S] (f : ℕ → M) :
    IsTranslationInvariant fun x : Finset S ↦ f x.card :=
  fun x v ↦ congrArg f (card_image_of_injective x (add_left_injective v))

/-- The local energy of a translation-invariant energy is translation invariant. -/
theorem IsTranslationInvariant.localEnergy_image {H : Finset S → WithTop ℝ}
    (h : IsTranslationInvariant H) (x : Finset S) (ξ v : S) :
    localEnergy H (x.image (· + v)) (ξ + v) = localEnergy H x ξ :=
  localEnergy_congr (h x v) ((congrArg H (image_insert (· + v) ξ x).symm).trans (h _ v))

end TranslationInvariant

end TauCeti.Probability
