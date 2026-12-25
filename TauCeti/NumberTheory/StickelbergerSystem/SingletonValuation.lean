/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.NumberTheory.StickelbergerSystem
import TauCeti.RingTheory.Valuation.AddValuation
import scripts.DocRoles

set_option doc.verso true

/-!
# The valuation of a Stickelberger element at one place

Let $`v` be an additive valuation on a division ring $`K`, and let $`b` have valuation $`0`, with
$`a \equiv b` and $`q \equiv 1` up to valuation $`M`, that is, $`M \le v (a - b)` and
$`M \le v (q - 1)`. If $`v(b - 1) < M`, each factor $`1 - a^{\pm1} \cdot q^{-e}` of the symmetric
Euler factor {name}`TauCeti.symmetricEulerFactor` of the exponent list $`\operatorname{exps}`, $`a`
and $`q` has the valuation of $`b - 1`, so the Euler factor has valuation $`(2 r) \cdot v (b - 1)`,
where $`r` is the length of $`\operatorname{exps}`.

For a Stickelberger system with twisting character $`\vartheta`, base element $`g_0` and $`r`
exponents, the norm relation at one auxiliary place $`P_0` with Frobenius element $`\varphi` gives
$`1(\Theta_{P_0}) = 1(\Theta_\emptyset) \cdot \operatorname{Eul}(\vartheta(\varphi), q(P_0))` for
the trivial character $`1`
({name}`TauCeti.IsStickelbergerSystem.evalMonoidAlgebra_element_singleton`). When
$`\vartheta(\varphi) \equiv \vartheta(g_0)` and $`q(P_0) \equiv 1` up to valuation $`M`, and
$`v(\vartheta(g_0) - 1) < M`, this gives
$`v(1(\Theta_{P_0})) = v(1(\Theta_\emptyset)) + (2 r) \cdot v(\vartheta(g_0) - 1)`. If instead $`v`
is nonnegative on the coefficients of $`\Theta_\emptyset` and
$`\beta = v(1(\Theta_\emptyset)) + (2 r) \cdot v(\vartheta(g_0) - 1) < M` (which for $`r > 0`
implies $`v(\vartheta(g_0) - 1) < M`), then $`v(1(\Theta_{P_0})) \le \beta`. This is typically
applied with $`v` an $`\mathcal{l}`-adic valuation and a place $`P_0` with $`q(P_0) \equiv 1` modulo
$`\mathcal{l}^N` for some $`N \ge M`.

## Main results

* {forward}`TauCeti.addValuation_symmetricEulerFactor`: the valuation $`(2 r) \cdot v (b - 1)` of a
  symmetric Euler factor at $`a \equiv b` and a parameter $`q \equiv 1` up to valuation
  $`M > v(b - 1)`.
* {forward}`TauCeti.IsStickelbergerSystem.addValuation_evalMonoidAlgebra_element_singleton`: the
  valuation of $`1(\Theta_{P_0})` is $`v(1(\Theta_\emptyset)) + (2 r) \cdot v(\vartheta(g_0) - 1)`
  under the congruences above.
* {forward}`TauCeti.IsStickelbergerSystem.addValuation_evalMonoidAlgebra_element_singleton_le`:
  $`v(1(\Theta_{P_0})) \le \beta` when $`\beta < M` and $`v` is nonnegative on the coefficients.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/New/Congruences/Selmer/StickelbergerLine.lean][StickelbergerLine], declarations the
source's Stickelberger-system lemma bounding the valuation of the trivial-character evaluation of
the one-place element, the source's lemma bounding the valuation of an Euler factor and
[ellVal\_one\_sub\_mul\_one\_sub\_inv\_le][StickelbergerLine-128], stated
there for the valuation of an algebraic closure of $`\mathbb{Q}_{\mathcal{l}}`.

[StickelbergerLine]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/StickelbergerLine.lean
[StickelbergerLine-128]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/StickelbergerLine.lean#L128
-/

public section

namespace TauCeti

section DivisionRing

variable {K Γ : Type*} [DivisionRing K] [LinearOrderedAddCommMonoidWithTop Γ]
  (v : AddValuation K Γ)

/-- Let {lean}`b` have valuation $`0`, with $`a \equiv b` and $`q \equiv 1` up to valuation
{lean}`M`, and let {lean}`v (b - 1) < M`. Then each factor $`1 - a^{\pm1} \cdot q^{-e}` of the
symmetric Euler factor has the valuation of $`b - 1`, so the symmetric Euler factor has valuation
$`(2 r) \cdot v (b - 1)`, where $`r` is the length of {lean}`exps`. -/
theorem addValuation_symmetricEulerFactor (exps : List ℤ) {a b q : K} {M : Γ} (hb : v b = 0)
    (hab : M ≤ v (a - b)) (hqM : M ≤ v (q - 1)) (hbM : v (b - 1) < M) :
    v (symmetricEulerFactor exps a q) = (2 * exps.length) • v (b - 1) := by
  have hM : 0 < M := (by simpa [hb] using v.map_sub b 1 : 0 ≤ v (b - 1)).trans_lt hbM
  have ha : v a = 0 := (v.map_eq_of_lt_sub (by rw [hb]; exact hM.trans_le hab)).trans hb
  have hq : v q = 0 :=
    (v.map_eq_of_lt_sub (by rw [v.map_one]; exact hM.trans_le hqM)).trans v.map_one
  have hab' : M ≤ v (a⁻¹ - b⁻¹) := hab.trans_eq (v.map_inv_sub_inv ha hb).symm
  have hb' : v (b⁻¹ - 1) = v (b - 1) := by simpa using v.map_inv_sub_inv hb v.map_one
  induction exps with
  | nil => simp
  | cons e exps ih =>
    have hqe : M ≤ v (q ^ (-e) - 1) := hqM.trans (v.map_sub_one_le_map_zpow_sub_one hq _)
    rw [symmetricEulerFactor_cons, v.map_mul, v.map_mul, ih,
      v.map_one_sub_mul_eq ha.ge hab hqe hbM,
      v.map_one_sub_mul_eq (v.map_inv_of_map_eq_zero ha).ge hab' hqe (hb'.trans_lt hbM), hb',
      List.length_cons, mul_add, add_nsmul]
    abel

end DivisionRing

namespace IsStickelbergerSystem

variable {K Γ : Type*} [Field K] [LinearOrderedAddCommMonoidWithTop Γ] (v : AddValuation K Γ)

variable {O ι G : Type*} [DecidableEq ι] [CommSemiring O] [Algebra O K] [Monoid G]
  {C : Finset ι → Type*} {lift : ∀ Q : Finset ι, C Q → G}
  {IsAux : Finset ι → Prop} {HasModulus : Finset ι → (G →* K) → Prop}
  {q : ι → K} {IsFrob : ι → G → Prop} {g₀ : G} {twistChar : G →* Kˣ} {exponents : List ℤ}
  {element : ∀ Q : Finset ι, MonoidAlgebra O (C Q)}

/-- *The valuation of a Stickelberger element at one place.* Let {lean}`P₀` be a place with
{lean}`IsAux {P₀}` and Frobenius element {lean}`φ`, at which the trivial character has modulus
$`\emptyset`. Suppose that $`\vartheta(g_0)` has valuation $`0`, that
$`\vartheta(\varphi) \equiv \vartheta(g_0)` and $`q(P_0) \equiv 1` up to valuation {lean}`M`, and
that $`v(\vartheta(g_0) - 1) < M`. Then
$`v(1(\Theta_{P_0})) = v(1(\Theta_\emptyset)) + (2 r) \cdot v(\vartheta(g_0) - 1)`, where $`r` is
the number of exponents. -/
theorem addValuation_evalMonoidAlgebra_element_singleton
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    {P₀ : ι} {φ : G} {M : Γ} (hAux : IsAux {P₀}) (hMod : HasModulus ∅ 1) (hφ : IsFrob P₀ φ)
    (hg₀ : v (twistChar g₀ : K) = 0) (hφM : M ≤ v ((twistChar φ : K) - twistChar g₀))
    (hqM : M ≤ v (q P₀ - 1)) (hg₀M : v ((twistChar g₀ : K) - 1) < M) :
    v (evalMonoidAlgebra (lift {P₀}) (1 : G →* K) (element {P₀})) =
      v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) := by
  rw [h.evalMonoidAlgebra_element_singleton hAux hMod hφ, v.map_mul,
    addValuation_symmetricEulerFactor v exponents hg₀ hφM hqM hg₀M]

/-- *The $`\le` bound under nonnegative coefficients.* In the setting of
{name}`IsStickelbergerSystem.addValuation_evalMonoidAlgebra_element_singleton`, let {lean}`v` be
nonnegative on the image of {lean}`O`, and let
$`\beta = v(1(\Theta_\emptyset)) + (2 r) \cdot v(\vartheta(g_0) - 1) < M`. Then
$`v(1(\Theta_{P_0})) \le \beta`. -/
theorem addValuation_evalMonoidAlgebra_element_singleton_le
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    {P₀ : ι} {φ : G} {M : Γ} (hAux : IsAux {P₀}) (hMod : HasModulus ∅ 1) (hφ : IsFrob P₀ φ)
    (hO : ∀ o : O, 0 ≤ v (algebraMap O K o)) (hg₀ : v (twistChar g₀ : K) = 0)
    (hφM : M ≤ v ((twistChar φ : K) - twistChar g₀)) (hqM : M ≤ v (q P₀ - 1))
    (hβ : v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) < M) :
    v (evalMonoidAlgebra (lift {P₀}) (1 : G →* K) (element {P₀})) ≤
      v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) +
        (2 * exponents.length) • v ((twistChar g₀ : K) - 1) := by
  by_cases hne : exponents = []
  · subst hne
    simp [h.evalMonoidAlgebra_element_singleton hAux hMod hφ]
  obtain ⟨o, ho⟩ := evalMonoidAlgebra_const_one_mem_range (K := K) (lift ∅) (element ∅)
  have h_nonneg : 0 ≤ v (evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅)) :=
    (hO o).trans_eq (congrArg v ho)
  have h_unit : 0 ≤ v ((twistChar g₀ : K) - 1) := by
    simpa [hg₀] using v.map_sub (twistChar g₀ : K) 1
  have hg₀M : v ((twistChar g₀ : K) - 1) < M :=
    calc v ((twistChar g₀ : K) - 1)
        ≤ (2 * exponents.length) • v ((twistChar g₀ : K) - 1) :=
          le_self_nsmul h_unit (by simpa using hne)
      _ ≤ _ := le_add_of_nonneg_left h_nonneg
      _ < M := hβ
  exact (h.addValuation_evalMonoidAlgebra_element_singleton v hAux hMod hφ hg₀ hφM hqM hg₀M).le

end IsStickelbergerSystem

end TauCeti
