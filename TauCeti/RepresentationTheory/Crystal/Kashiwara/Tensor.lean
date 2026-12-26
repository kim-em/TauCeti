/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Basic
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Order.SuccPred.WithBot
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of Kashiwara crystals

For crystals $`B_1` and $`B_2` over a Cartan datum $`D` ({name}`TauCeti.KashiwaraCrystal`), the
tensor product $`B_1 \otimes B_2` is the crystal on $`B_1 \times B_2` with weight
$`wt (b_1 \otimes b_2) = wt b_1 + wt b_2`, string functions

* $`\varepsilon_i(b_1 \otimes b_2) = \max(\varepsilon_i(b_1), \varepsilon_i(b_2) - \langle wt(b_1), h_i\rangle)`,
* $`\varphi_i(b_1 \otimes b_2) = \max(\varphi_i(b_1) + \langle wt(b_2), h_i\rangle, \varphi_i(b_2))`

in $`\mathbb{Z} \cup \{-\infty\}`, and root operators acting on one factor by Kashiwara's rule:

* $`e_i (b_1 \otimes b_2) = e_i b_1 \otimes b_2` if $`\varphi_i b_1 \ge \varepsilon_i b_2`, and
  $`b_1 \otimes e_i b_2` otherwise;
* $`f_i (b_1 \otimes b_2) = f_i b_1 \otimes b_2` if $`\varphi_i b_1 > \varepsilon_i b_2`, and
  $`b_1 \otimes f_i b_2` otherwise.

If the operator on the factor it acts on returns $`0` ({name}`none`), so does the operator on the
tensor product. On a tie $`\varphi_i b_1 = \varepsilon_i b_2` the raising operator acts on the left
factor and the lowering operator on the right one; this is the convention of
{name (scope := "TauCeti.RepresentationTheory.Crystal.Tensor")}`TauCeti.NormalCrystal.tensor`, under
which the concatenation of Littelmann paths corresponds to the tensor product.

The tensor product is associative: {forward}`TauCeti.KashiwaraCrystal.tensor_assoc` identifies
$`(B_1 \otimes B_2) \otimes B_3` with the transport of $`B_1 \otimes (B_2 \otimes B_3)` along the
associator of the product types. Tensoring with the one-element crystal $`T_\lambda`
({name}`TauCeti.KashiwaraCrystal.ofWeight`) on the right shifts weights by $`\lambda`, keeps
$`\varepsilon_i`, adds $`\langle \lambda, h_i \rangle` to $`\varphi_i` and lets the root operators
act on the left factor.

## Main definitions

* {forward}`TauCeti.KashiwaraCrystal.tensor`: the tensor product of two crystals.

## Main results

* {forward}`TauCeti.KashiwaraCrystal.tensor_e_of_le`,
  {forward}`TauCeti.KashiwaraCrystal.tensor_e_of_lt`,
  {forward}`TauCeti.KashiwaraCrystal.tensor_f_of_lt`,
  {forward}`TauCeti.KashiwaraCrystal.tensor_f_of_le`: the tensor product rule on each side of the
  tie.
* {forward}`TauCeti.KashiwaraCrystal.tensor_assoc`: associativity of the tensor product.
* {forward}`TauCeti.KashiwaraCrystal.tensor_ofWeight_ε`,
  {forward}`TauCeti.KashiwaraCrystal.tensor_ofWeight_φ`,
  {forward}`TauCeti.KashiwaraCrystal.tensor_ofWeight_e`,
  {forward}`TauCeti.KashiwaraCrystal.tensor_ofWeight_f`: the crystal $`B \otimes T_\lambda`.

## References

* M. Kashiwara, _On crystal bases_, CMS Conf. Proc. 16 (1995), §7.3 and Lemma 7.1.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B B₁ B₂ B₃ : Type*}

/-! ### Arithmetic in $`\mathbb{Z} \cup \{-\infty\}`

Each identity below is checked by splitting every variable into $`-\infty` and an integer. -/

/-- The identity behind $`\varphi_i = \varepsilon_i + \langle wt, h_i\rangle` on a tensor product.
-/
private lemma max_add_add_coe_eq (a b : WithBot ℤ) (m n : ℤ) :
    max (a + (m : WithBot ℤ) + n) (b + n) =
      max a (b + ((-m : ℤ) : WithBot ℤ)) + ((m + n : ℤ) : WithBot ℤ) := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp [← WithBot.coe_add, ← WithBot.coe_sup] <;> omega

/-- The shift of $`\varepsilon_i` on a tensor product when the raising operator acts on the left
factor. -/
private lemma max_add_one_of_le {a b : WithBot ℤ} {m : ℤ} (hb : b ≤ a + 1 + (m : WithBot ℤ)) :
    max a (b + ((-(m + 2) : ℤ) : WithBot ℤ)) + 1 = max (a + 1) (b + ((-m : ℤ) : WithBot ℤ)) := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp_all [← WithBot.coe_add, ← WithBot.coe_sup, ← WithBot.coe_one]
  omega

/-- The shift of $`\varepsilon_i` on a tensor product when the raising operator acts on the right
factor. -/
private lemma max_add_one_of_not_le {a b : WithBot ℤ} {m : ℤ}
    (hb : ¬b + 1 ≤ a + (m : WithBot ℤ)) :
    max a (b + ((-m : ℤ) : WithBot ℤ)) + 1 = max a (b + 1 + ((-m : ℤ) : WithBot ℤ)) := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp_all [← WithBot.coe_add, ← WithBot.coe_sup, ← WithBot.coe_one] <;> omega

section Tensor

variable (c : KashiwaraCrystal D B₁) (d : KashiwaraCrystal D B₂)

/-- The *tensor product* $`B_1 \otimes B_2` of two crystals, on the product type, with Kashiwara's
rule: $`e_i` acts on the left factor when $`\varepsilon_i b_2 \le \varphi_i b_1` and $`f_i` when
$`\varepsilon_i b_2 < \varphi_i b_1`, and both act on the right factor otherwise. -/
def tensor : KashiwaraCrystal D (B₁ × B₂) where
  wt x := c.wt x.1 + d.wt x.2
  e i x := if d.ε i x.2 ≤ c.φ i x.1 then (c.e i x.1).map (·, x.2) else (d.e i x.2).map (x.1, ·)
  f i x := if d.ε i x.2 < c.φ i x.1 then (c.f i x.1).map (·, x.2) else (d.f i x.2).map (x.1, ·)
  ε i x := max (c.ε i x.1) (d.ε i x.2 + ((-D.pairing (c.wt x.1) (D.coroot i) : ℤ) : WithBot ℤ))
  φ i x := max (c.φ i x.1 + (D.pairing (d.wt x.2) (D.coroot i) : WithBot ℤ)) (d.φ i x.2)
  φ_eq_ε_add i x := by
    rw [c.φ_eq_ε_add, d.φ_eq_ε_add, map_add, LinearMap.add_apply]
    exact max_add_add_coe_eq _ _ _ _
  f_eq_some_iff {i x y} := by
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    dsimp only
    constructor
    · intro h
      split_ifs at h with hx
      · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzy
        have hle : d.ε i x₂ ≤ c.φ i z :=
          WithBot.le_of_lt_add_one (by rwa [c.φ_of_f_eq_some hz])
        rw [ite_eq_left hle, c.e_eq_some_iff.2 hz, Option.map_some]
      · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzy
        have hlt : c.φ i x₁ < d.ε i z := by
          rw [d.ε_of_f_eq_some hz]
          exact (not_lt.1 hx).trans_lt (WithBot.lt_add_one (d.ε_ne_bot_of_f_eq_some hz))
        rw [ite_eq_right hlt.not_ge, d.e_eq_some_iff.2 hz, Option.map_some]
    · intro h
      split_ifs at h with hy
      · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
        have hlt : d.ε i y₂ < c.φ i z := by
          rw [c.φ_of_e_eq_some hz]
          exact hy.trans_lt (WithBot.lt_add_one (mt c.φ_eq_bot_iff.1 (c.ε_ne_bot_of_e_eq_some hz)))
        rw [ite_eq_left hlt, c.f_eq_some_iff.2 hz, Option.map_some]
      · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
        have hle : c.φ i y₁ ≤ d.ε i z :=
          WithBot.le_of_lt_add_one (by rw [d.ε_of_e_eq_some hz]; exact not_le.1 hy)
        rw [ite_eq_right (not_lt.2 hle), d.f_eq_some_iff.2 hz, Option.map_some]
  wt_of_e_eq_some {i x y} h := by
    obtain ⟨x₁, x₂⟩ := x
    dsimp only at h ⊢
    split_ifs at h
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [c.wt_of_e_eq_some hz, add_right_comm]
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [d.wt_of_e_eq_some hz, add_assoc]
  ε_of_e_eq_some {i x y} h := by
    obtain ⟨x₁, x₂⟩ := x
    dsimp only at h ⊢
    split_ifs at h with hx <;> rw [c.φ_eq_ε_add] at hx
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [← c.ε_of_e_eq_some hz] at hx ⊢
      rw [c.wt_of_e_eq_some hz, D.pairing_add_root_coroot_self]
      exact max_add_one_of_le hx
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [← d.ε_of_e_eq_some hz] at hx ⊢
      exact max_add_one_of_not_le hx
  e_eq_none_of_ε_eq_bot {i x} h := by
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨h₁, h₂⟩ := max_eq_bot.1 h
    have h₂' : d.ε i x₂ = ⊥ := by simpa using h₂
    dsimp only
    split_ifs
    · rw [c.e_eq_none_of_ε_eq_bot h₁, Option.map_none]
    · rw [d.e_eq_none_of_ε_eq_bot h₂', Option.map_none]

variable {c d}

@[simp]
theorem tensor_wt (x : B₁ × B₂) : (c.tensor d).wt x = c.wt x.1 + d.wt x.2 := (rfl)

@[simp]
theorem tensor_ε (i : ι) (x : B₁ × B₂) :
    (c.tensor d).ε i x =
      max (c.ε i x.1) (d.ε i x.2 + ((-D.pairing (c.wt x.1) (D.coroot i) : ℤ) : WithBot ℤ)) :=
  (rfl)

@[simp]
theorem tensor_φ (i : ι) (x : B₁ × B₂) :
    (c.tensor d).φ i x =
      max (c.φ i x.1 + (D.pairing (d.wt x.2) (D.coroot i) : WithBot ℤ)) (d.φ i x.2) :=
  (rfl)

theorem tensor_e (i : ι) (x : B₁ × B₂) :
    (c.tensor d).e i x = if d.ε i x.2 ≤ c.φ i x.1 then (c.e i x.1).map (·, x.2)
      else (d.e i x.2).map (x.1, ·) := (rfl)

theorem tensor_f (i : ι) (x : B₁ × B₂) :
    (c.tensor d).f i x = if d.ε i x.2 < c.φ i x.1 then (c.f i x.1).map (·, x.2)
      else (d.f i x.2).map (x.1, ·) := (rfl)

variable {i : ι} {x₁ : B₁} {x₂ : B₂}

/-- The tensor product rule for raising, when it acts on the left factor (including the tie). -/
@[simp]
theorem tensor_e_of_le (h : d.ε i x₂ ≤ c.φ i x₁) :
    (c.tensor d).e i (x₁, x₂) = (c.e i x₁).map (·, x₂) :=
  ite_eq_left h

/-- The tensor product rule for raising, when it acts on the right factor. -/
@[simp]
theorem tensor_e_of_lt (h : c.φ i x₁ < d.ε i x₂) :
    (c.tensor d).e i (x₁, x₂) = (d.e i x₂).map (x₁, ·) :=
  ite_eq_right h.not_ge

/-- The tensor product rule for lowering, when it acts on the left factor. -/
@[simp]
theorem tensor_f_of_lt (h : d.ε i x₂ < c.φ i x₁) :
    (c.tensor d).f i (x₁, x₂) = (c.f i x₁).map (·, x₂) :=
  ite_eq_left h

/-- The tensor product rule for lowering, when it acts on the right factor (including the
tie). -/
@[simp]
theorem tensor_f_of_le (h : c.φ i x₁ ≤ d.ε i x₂) :
    (c.tensor d).f i (x₁, x₂) = (d.f i x₂).map (x₁, ·) :=
  ite_eq_right h.not_gt

end Tensor

/-! ### Associativity -/

section Assoc

/-- The three-term identity behind associativity of the string functions $`\varepsilon_i`. -/
private lemma max_max_add_coe (a₁ a₂ a₃ : WithBot ℤ) (m n : ℤ) :
    max (max a₁ (a₂ + ((-m : ℤ) : WithBot ℤ))) (a₃ + ((-(m + n) : ℤ) : WithBot ℤ)) =
      max a₁ (max a₂ (a₃ + ((-n : ℤ) : WithBot ℤ)) + ((-m : ℤ) : WithBot ℤ)) := by
  induction a₁ using WithBot.recBotCoe <;> induction a₂ using WithBot.recBotCoe <;>
    induction a₃ using WithBot.recBotCoe <;> simp [← WithBot.coe_add, ← WithBot.coe_sup]
  all_goals omega

/-- The raising operator of $`(b_1 \otimes b_2) \otimes b_3` acts on $`b_1` exactly when that of
$`b_1 \otimes (b_2 \otimes b_3)` does; here $`p_1 = \varphi_i b_1`, $`a_2 = \varepsilon_i b_2`,
$`a_3 = \varepsilon_i b_3` and $`n = \langle wt b_2, h_i\rangle`. -/
private lemma assoc_left_iff (p₁ a₂ a₃ : WithBot ℤ) (n : ℤ) :
    (a₃ ≤ max (p₁ + (n : WithBot ℤ)) (a₂ + n) ∧ a₂ ≤ p₁) ↔
      max a₂ (a₃ + ((-n : ℤ) : WithBot ℤ)) ≤ p₁ := by
  induction p₁ using WithBot.recBotCoe <;> induction a₂ using WithBot.recBotCoe <;>
    induction a₃ using WithBot.recBotCoe <;> simp [← WithBot.coe_add, ← WithBot.coe_sup]
  omega

/-- The raising operator of $`(b_1 \otimes b_2) \otimes b_3` acts on $`b_2` exactly when that of
$`b_1 \otimes (b_2 \otimes b_3)` does. -/
private lemma assoc_mid_iff (p₁ a₂ a₃ : WithBot ℤ) (n : ℤ) :
    (a₃ ≤ max (p₁ + (n : WithBot ℤ)) (a₂ + n) ∧ ¬a₂ ≤ p₁) ↔
      (¬max a₂ (a₃ + ((-n : ℤ) : WithBot ℤ)) ≤ p₁ ∧ a₃ ≤ a₂ + n) := by
  induction p₁ using WithBot.recBotCoe <;> induction a₂ using WithBot.recBotCoe <;>
    induction a₃ using WithBot.recBotCoe <;> simp [← WithBot.coe_add, ← WithBot.coe_sup]
  omega

variable (c₁ : KashiwaraCrystal D B₁) (c₂ : KashiwaraCrystal D B₂) (c₃ : KashiwaraCrystal D B₃)

/-- The raising operators of $`(B_1 \otimes B_2) \otimes B_3` and $`B_1 \otimes (B_2 \otimes B_3)`
correspond under the associator of the product types. -/
theorem tensor_tensor_e (i : ι) (x : (B₁ × B₂) × B₃) :
    ((c₁.tensor c₂).tensor c₃).e i x =
      ((c₁.tensor (c₂.tensor c₃)).e i (Equiv.prodAssoc B₁ B₂ B₃ x)).map
        (Equiv.prodAssoc B₁ B₂ B₃).symm := by
  obtain ⟨⟨x₁, x₂⟩, x₃⟩ := x
  have hφ₂ := c₂.φ_eq_ε_add i x₂
  have hL := assoc_left_iff (c₁.φ i x₁) (c₂.ε i x₂) (c₃.ε i x₃) (D.pairing (c₂.wt x₂) (D.coroot i))
  have hM := assoc_mid_iff (c₁.φ i x₁) (c₂.ε i x₂) (c₃.ε i x₃) (D.pairing (c₂.wt x₂) (D.coroot i))
  rw [← hφ₂] at hL hM
  simp only [Equiv.prodAssoc_apply]
  by_cases hR : (c₂.tensor c₃).ε i (x₂, x₃) ≤ c₁.φ i x₁
  · obtain ⟨hO, hI⟩ := hL.2 hR
    rw [tensor_e_of_le (by simpa using hO), tensor_e_of_le hI, tensor_e_of_le hR]
    simp [Option.map_map, Function.comp_def]
  · by_cases hR' : c₃.ε i x₃ ≤ c₂.φ i x₂
    · obtain ⟨hO, hI⟩ := hM.2 ⟨hR, hR'⟩
      rw [tensor_e_of_le (by simpa using hO), tensor_e_of_lt (not_le.1 hI),
        tensor_e_of_lt (not_le.1 hR), tensor_e_of_le hR']
      simp [Option.map_map, Function.comp_def]
    · have hO : ¬c₃.ε i x₃ ≤ (c₁.tensor c₂).φ i (x₁, x₂) := fun hO => by
        by_cases hI : c₂.ε i x₂ ≤ c₁.φ i x₁
        · exact hR (hL.1 ⟨by simpa using hO, hI⟩)
        · exact hR' (hM.1 ⟨by simpa using hO, hI⟩).2
      rw [tensor_e_of_lt (not_le.1 hO), tensor_e_of_lt (not_le.1 hR), tensor_e_of_lt (not_le.1 hR')]
      simp [Option.map_map, Function.comp_def]

/-- *Associativity of the tensor product* (Kashiwara's Lemma 7.1): $`(B_1 \otimes B_2) \otimes B_3`
is the transport of $`B_1 \otimes (B_2 \otimes B_3)` along the associator
$`B_1 \times (B_2 \times B_3) \simeq (B_1 \times B_2) \times B_3`. -/
theorem tensor_assoc :
    (c₁.tensor c₂).tensor c₃ =
      (c₁.tensor (c₂.tensor c₃)).transport (Equiv.prodAssoc B₁ B₂ B₃).symm := by
  refine KashiwaraCrystal.ext ?_ ?_ ?_
  · funext x
    simp [add_assoc]
  · funext i x
    rw [tensor_tensor_e, transport_e, Equiv.symm_symm]
  · funext i x
    simp only [tensor_ε, tensor_wt, transport_ε, Equiv.symm_symm, Equiv.prodAssoc_apply, map_add,
      LinearMap.add_apply]
    exact max_max_add_coe _ _ _ _ _

end Assoc

/-! ### Tensoring with $`T_\lambda` -/

section OfWeight

variable (c : KashiwaraCrystal D B) (μ : X) (i : ι) (x : B) (u : Unit)

/-- Tensoring with $`T_\lambda` on the right keeps $`\varepsilon_i`. -/
theorem tensor_ofWeight_ε : (c.tensor (ofWeight D μ)).ε i (x, u) = c.ε i x := by
  simp

/-- Tensoring with $`T_\lambda` on the right adds $`\langle \lambda, h_i \rangle` to $`\varphi_i`.
-/
theorem tensor_ofWeight_φ :
    (c.tensor (ofWeight D μ)).φ i (x, u) = c.φ i x + (D.pairing μ (D.coroot i) : WithBot ℤ) := by
  simp

/-- On $`B \otimes T_\lambda` the raising operators act on the left factor. -/
theorem tensor_ofWeight_e : (c.tensor (ofWeight D μ)).e i (x, u) = (c.e i x).map (·, u) :=
  tensor_e_of_le (by simp)

/-- On $`B \otimes T_\lambda` the lowering operators act on the left factor. -/
@[simp]
theorem tensor_ofWeight_f : (c.tensor (ofWeight D μ)).f i (x, u) = (c.f i x).map (·, u) := by
  rcases eq_or_ne (c.φ i x) ⊥ with h | h
  · rw [tensor_f_of_le (by simp [h]), c.f_eq_none_of_φ_eq_bot h]
    simp
  · exact tensor_f_of_lt (by simpa [bot_lt_iff_ne_bot] using h)

end OfWeight

end KashiwaraCrystal

end TauCeti
