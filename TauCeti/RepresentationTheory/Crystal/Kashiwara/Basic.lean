/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Kashiwara crystals over a Cartan datum

Fix a symmetrizable Cartan datum $`D : \operatorname{CartanDatum}(\iota, X, Y)`, with simple roots
$`\alpha_i \in X` ({name}`TauCeti.CartanDatum.root` of $`D` at $`i`), simple coroots $`h_i \in Y`
({name}`TauCeti.CartanDatum.coroot` of $`D` at $`i`) and pairing $`\langle \lambda, h_i\rangle`
({name}`TauCeti.CartanDatum.pairing` of $`D` applied to $`\lambda` and $`h_i`). A _crystal_ over
$`D` in Kashiwara's sense is a type $`B` with a weight map $`wt : B \to X`, string functions
$`\varepsilon_i, \varphi_i : B \to \mathbb{Z} \cup \{-\infty\}` (here {lean}`WithBot ℤ`) and raising
and lowering operators $`e_i, f_i : B \to B \cup \{0\}` (Kashiwara's operators, usually written with
a tilde; here {forward_lean}`B → Option B`, with {name}`none` playing the role of $`0`), such that

* $`\varphi_i b = \varepsilon_i b + \langle wt b, h_i\rangle`;
* if $`e_i b = b'` then $`wt b' = wt b + \alpha_i` and $`\varepsilon_i b' = \varepsilon_i b - 1`;
* $`f_i b = b'` if and only if $`e_i b' = b`;
* if $`\varepsilon_i b = -\infty` then $`e_i b = 0`.

The remaining axioms of Kashiwara's list (the shifts of $`\varphi_i` along $`e_i`, the shifts of
{forward (full := TauCeti.KashiwaraCrystal.wt)}`wt`, $`\varepsilon_i` and $`\varphi_i` along $`f_i`,
and $`e_i b = f_i b = 0` when $`\varphi_i b = -\infty`) follow from these and are proved below.

Unlike {name (scope := "TauCeti.RepresentationTheory.Crystal.Basic")}`TauCeti.NormalCrystal`, the
string functions are not required to measure the lengths of the $`e_i`- and $`f_i`-strings, and they
may take the value $`-\infty`. This generality is needed for the crystals $`T_\lambda`
({forward}`TauCeti.KashiwaraCrystal.ofWeight`) and $`B_i`
({forward}`TauCeti.KashiwaraCrystal.elementary`), which are not seminormal, and for the crystal
$`B(\infty)`.

A crystal records $`\varphi_i` and $`f_i` as data, but {forward}`TauCeti.KashiwaraCrystal.ext` shows
that it is determined by {forward (full := TauCeti.KashiwaraCrystal.wt)}`wt`, $`e_i` and
$`\varepsilon_i`.

## Main definitions

* {forward}`TauCeti.KashiwaraCrystal` $`D` $`B`: a crystal structure over $`D` on the type $`B`.
* {forward}`TauCeti.KashiwaraCrystal.transport`: the transport of a crystal along a bijection.
* {forward}`TauCeti.KashiwaraCrystal.ofWeight`: the one-element crystal $`T_\lambda = \{t_\lambda\}`
  of weight $`\lambda`, with $`\varepsilon_i = \varphi_i = -\infty` and $`e_i = f_i = 0`.
* {forward}`TauCeti.KashiwaraCrystal.elementary`: the elementary crystal
  $`B_i = \{b_i(n) : n \in \mathbb{Z}\}`, with $`wt b_i(n) = n \alpha_i`,
  $`\varepsilon_i b_i(n) = -n`, $`\varphi_i b_i(n) = n`, $`e_i b_i(n) = b_i(n + 1)` and
  $`f_i b_i(n) = b_i(n - 1)`, and $`\varepsilon_j = \varphi_j = -\infty`, $`e_j = f_j = 0` for
  $`j \ne i`.

## Main results

* {forward}`TauCeti.KashiwaraCrystal.ext`: a crystal is determined by
  {forward (full := TauCeti.KashiwaraCrystal.wt)}`wt`, $`e_i` and $`\varepsilon_i`.
* {forward}`TauCeti.KashiwaraCrystal.wt_of_f_eq_some`,
  {forward}`TauCeti.KashiwaraCrystal.ε_of_f_eq_some`,
  {forward}`TauCeti.KashiwaraCrystal.φ_of_e_eq_some`,
  {forward}`TauCeti.KashiwaraCrystal.φ_of_f_eq_some`: the shifts of weights and string functions
  along the root operators.
* {forward}`TauCeti.KashiwaraCrystal.e_eq_none_of_φ_eq_bot`,
  {forward}`TauCeti.KashiwaraCrystal.f_eq_none_of_φ_eq_bot`: the root operators vanish where
  $`\varphi_i = -\infty`.
* {forward}`TauCeti.KashiwaraCrystal.e_ne_some_self`,
  {forward}`TauCeti.KashiwaraCrystal.f_ne_some_self`: no root operator fixes an element.

## References

* M. Kashiwara, _On crystal bases_, CMS Conf. Proc. 16 (1995), §7.2, (7.1)–(7.5), and
  Examples 7.3–7.4.
-/

public section

namespace TauCeti

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- A *crystal* over the Cartan datum {lean}`D` in Kashiwara's sense, on the type {lean}`B`: a
weight map {forward (full := TauCeti.KashiwaraCrystal.wt)}`wt`, raising and lowering operators
{forward (full := TauCeti.KashiwaraCrystal.e)}`e` $`i`,
{forward (full := TauCeti.KashiwaraCrystal.f)}`f` $`i` (the value {name}`none` standing for
Kashiwara's $`0`) and string functions $`\varepsilon i`, $`\varphi i` with values in
$`\mathbb{Z} \cup \{-\infty\}`, such that $`\varphi_i = \varepsilon_i + \langle wt, h_i\rangle`,
raising adds $`\alpha_i` to the weight and lowers $`\varepsilon_i` by one,
{forward (full := TauCeti.KashiwaraCrystal.f)}`f` $`i` is the partial inverse of
{forward (full := TauCeti.KashiwaraCrystal.e)}`e` $`i`, and
{forward (full := TauCeti.KashiwaraCrystal.e)}`e` $`i` vanishes where $`\varepsilon_i = -\infty`. -/
structure KashiwaraCrystal (B : Type*) where
  /-- The weight map. -/
  wt : B → X
  /-- The raising operator $`e_i`. -/
  e : ι → B → Option B
  /-- The lowering operator $`f_i`. -/
  f : ι → B → Option B
  /-- The string function $`\varepsilon_i`. -/
  ε : ι → B → WithBot ℤ
  /-- The string function $`\varphi_i`. -/
  φ : ι → B → WithBot ℤ
  /-- $`\varphi_i b = \varepsilon_i b + \langle wt b, h_i\rangle`. -/
  φ_eq_ε_add (i : ι) (x : B) : φ i x = ε i x + (D.pairing (wt x) (D.coroot i) : WithBot ℤ)
  /-- Lowering and raising are partial inverses. -/
  f_eq_some_iff {i : ι} {x y : B} : f i x = some y ↔ e i y = some x
  /-- Raising adds the simple root to the weight. -/
  wt_of_e_eq_some {i : ι} {x y : B} : e i x = some y → wt y = wt x + D.root i
  /-- Raising lowers $`\varepsilon_i` by one. -/
  ε_of_e_eq_some {i : ι} {x y : B} : e i x = some y → ε i y + 1 = ε i x
  /-- Raising vanishes where $`\varepsilon_i = -\infty`. -/
  e_eq_none_of_ε_eq_bot {i : ι} {x : B} : ε i x = ⊥ → e i x = none

namespace KashiwaraCrystal

variable {D} {B B' : Type*}

section Basic

variable (c : KashiwaraCrystal D B) {i : ι} {x y : B}

theorem e_eq_some_iff : c.e i x = some y ↔ c.f i y = some x :=
  c.f_eq_some_iff.symm

/-- Lowering subtracts the simple root from the weight. -/
theorem wt_of_f_eq_some (h : c.f i x = some y) : c.wt y = c.wt x - D.root i := by
  rw [c.wt_of_e_eq_some (c.f_eq_some_iff.1 h), add_sub_cancel_right]

/-- Lowering raises $`\varepsilon_i` by one. -/
theorem ε_of_f_eq_some (h : c.f i x = some y) : c.ε i y = c.ε i x + 1 :=
  (c.ε_of_e_eq_some (c.f_eq_some_iff.1 h)).symm

/-- Raising is defined only where $`\varepsilon_i` is finite. -/
theorem ε_ne_bot_of_e_eq_some (h : c.e i x = some y) : c.ε i x ≠ ⊥ :=
  fun hx => by simp [c.e_eq_none_of_ε_eq_bot hx] at h

/-- Lowering is defined only where $`\varepsilon_i` is finite. -/
theorem ε_ne_bot_of_f_eq_some (h : c.f i x = some y) : c.ε i x ≠ ⊥ := by
  intro hx
  have := c.ε_ne_bot_of_e_eq_some (c.f_eq_some_iff.1 h)
  rw [← c.ε_of_e_eq_some (c.f_eq_some_iff.1 h), hx] at this
  exact this rfl

/-- Lowering vanishes where $`\varepsilon_i = -\infty`. -/
theorem f_eq_none_of_ε_eq_bot (hx : c.ε i x = ⊥) : c.f i x = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ h => c.ε_ne_bot_of_f_eq_some h hx

theorem φ_eq_bot_iff : c.φ i x = ⊥ ↔ c.ε i x = ⊥ := by
  simp [c.φ_eq_ε_add]

/-- Raising vanishes where $`\varphi_i = -\infty`. -/
theorem e_eq_none_of_φ_eq_bot (hx : c.φ i x = ⊥) : c.e i x = none :=
  c.e_eq_none_of_ε_eq_bot (c.φ_eq_bot_iff.1 hx)

/-- Lowering vanishes where $`\varphi_i = -\infty`. -/
theorem f_eq_none_of_φ_eq_bot (hx : c.φ i x = ⊥) : c.f i x = none :=
  c.f_eq_none_of_ε_eq_bot (c.φ_eq_bot_iff.1 hx)

/-- Raising raises $`\varphi_i` by one. -/
theorem φ_of_e_eq_some (h : c.e i x = some y) : c.φ i y = c.φ i x + 1 := by
  rw [c.φ_eq_ε_add, c.φ_eq_ε_add, c.wt_of_e_eq_some h, ← c.ε_of_e_eq_some h,
    D.pairing_add_root_coroot_self]
  induction c.ε i y using WithBot.recBotCoe with
  | bot => simp
  | coe n => norm_cast; omega

/-- Lowering lowers $`\varphi_i` by one. -/
theorem φ_of_f_eq_some (h : c.f i x = some y) : c.φ i y + 1 = c.φ i x :=
  (c.φ_of_e_eq_some (c.f_eq_some_iff.1 h)).symm

/-- No raising operator fixes an element, since it changes the weight by a simple root. -/
theorem e_ne_some_self : c.e i x ≠ some x := fun h =>
  D.linearIndependent_root.ne_zero i (by simpa using c.wt_of_e_eq_some h)

/-- No lowering operator fixes an element. -/
theorem f_ne_some_self : c.f i x ≠ some x :=
  fun h => c.e_ne_some_self (c.f_eq_some_iff.1 h)

/-- *A crystal is determined by its weight map, its raising operators and its string functions
$`\varepsilon_i`.* -/
@[ext]
theorem ext {c d : KashiwaraCrystal D B} (hwt : c.wt = d.wt) (he : c.e = d.e) (hε : c.ε = d.ε) :
    c = d := by
  have hφ : c.φ = d.φ := funext₂ fun i x => by rw [c.φ_eq_ε_add, d.φ_eq_ε_add, hwt, hε]
  have hf : c.f = d.f := funext₂ fun i x => Option.ext fun y => by
    rw [c.f_eq_some_iff, d.f_eq_some_iff, he]
  cases c; cases d
  simp_all

end Basic

/-! ### Transport along a bijection -/

section Transport

variable (c : KashiwaraCrystal D B) (σ : B ≃ B')

/-- The *transport* of a crystal along a bijection $`\sigma : B \simeq B'`: the crystal on
{lean}`B'` for which {lean}`σ` preserves weights and string functions and commutes with the root
operators. -/
def transport : KashiwaraCrystal D B' where
  wt y := c.wt (σ.symm y)
  e i y := (c.e i (σ.symm y)).map σ
  f i y := (c.f i (σ.symm y)).map σ
  ε i y := c.ε i (σ.symm y)
  φ i y := c.φ i (σ.symm y)
  φ_eq_ε_add i y := c.φ_eq_ε_add i (σ.symm y)
  f_eq_some_iff {i x y} := by
    simp only [Option.map_eq_some_iff, ← Equiv.eq_symm_apply, exists_eq_right, c.f_eq_some_iff]
  wt_of_e_eq_some {i x y} h := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Equiv.symm_apply_apply, c.wt_of_e_eq_some hz]
  ε_of_e_eq_some {i x y} h := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Equiv.symm_apply_apply, c.ε_of_e_eq_some hz]
  e_eq_none_of_ε_eq_bot {i x} h := by
    rw [c.e_eq_none_of_ε_eq_bot h, Option.map_none]

@[simp]
theorem transport_wt (y : B') : (c.transport σ).wt y = c.wt (σ.symm y) := (rfl)

@[simp]
theorem transport_e (i : ι) (y : B') : (c.transport σ).e i y = (c.e i (σ.symm y)).map σ := (rfl)

@[simp]
theorem transport_f (i : ι) (y : B') : (c.transport σ).f i y = (c.f i (σ.symm y)).map σ := (rfl)

@[simp]
theorem transport_ε (i : ι) (y : B') : (c.transport σ).ε i y = c.ε i (σ.symm y) := (rfl)

@[simp]
theorem transport_φ (i : ι) (y : B') : (c.transport σ).φ i y = c.φ i (σ.symm y) := (rfl)

@[simp]
theorem transport_refl : c.transport (Equiv.refl B) = c := by
  ext <;> simp

theorem transport_trans {B'' : Type*} (τ : B' ≃ B'') :
    c.transport (σ.trans τ) = (c.transport σ).transport τ := by
  ext <;> simp [Option.map_map]

end Transport

/-! ### The crystals $`T_\lambda` -/

section OfWeight

variable (D) (μ : X)

/-- The crystal $`T_\lambda = \{t_\lambda\}` of a weight $`\lambda` (Kashiwara's Example 7.3): one
element of weight $`\lambda`, with $`\varepsilon_i = \varphi_i = -\infty` and $`e_i = f_i = 0`. It
is not seminormal. -/
def ofWeight : KashiwaraCrystal D Unit where
  wt _ := μ
  e _ _ := none
  f _ _ := none
  ε _ _ := ⊥
  φ _ _ := ⊥
  φ_eq_ε_add _ _ := (WithBot.bot_add _).symm
  f_eq_some_iff := by simp
  wt_of_e_eq_some h := by simp at h
  ε_of_e_eq_some h := by simp at h
  e_eq_none_of_ε_eq_bot _ := rfl

@[simp]
theorem ofWeight_wt (x : Unit) : (ofWeight D μ).wt x = μ := (rfl)

@[simp]
theorem ofWeight_e (i : ι) (x : Unit) : (ofWeight D μ).e i x = none := (rfl)

@[simp]
theorem ofWeight_f (i : ι) (x : Unit) : (ofWeight D μ).f i x = none := (rfl)

@[simp]
theorem ofWeight_ε (i : ι) (x : Unit) : (ofWeight D μ).ε i x = ⊥ := (rfl)

@[simp]
theorem ofWeight_φ (i : ι) (x : Unit) : (ofWeight D μ).φ i x = ⊥ := (rfl)

end OfWeight

/-! ### The elementary crystals $`B_i` -/

section Elementary

variable (D) [DecidableEq ι] (i : ι)

/-- The *elementary crystal* $`B_i = \{b_i(n) : n \in \mathbb{Z}\}` (Kashiwara's Example 7.4), with
$`b_i(n)` represented by $`n : \mathbb{Z}`: $`wt b_i(n) = n \alpha_i`, $`\varepsilon_i b_i(n) = -n`,
$`\varphi_i b_i(n) = n`, $`e_i b_i(n) = b_i(n + 1)` and $`f_i b_i(n) = b_i(n - 1)`, while for
$`j \ne i`, $`\varepsilon_j = \varphi_j = -\infty` and $`e_j = f_j = 0`. It is not seminormal: its
$`e_i`-strings are infinite. -/
def elementary : KashiwaraCrystal D ℤ where
  wt n := n • D.root i
  e j n := if j = i then some (n + 1) else none
  f j n := if j = i then some (n - 1) else none
  ε j n := if j = i then ((-n : ℤ) : WithBot ℤ) else ⊥
  φ j n := if j = i then ((n : ℤ) : WithBot ℤ) else ⊥
  φ_eq_ε_add j n := by
    split_ifs with hj
    · subst hj
      rw [map_zsmul, LinearMap.smul_apply, D.pairing_root_coroot_self, smul_eq_mul]
      norm_cast
      omega
    · rfl
  f_eq_some_iff {j m n} := by
    split_ifs
    · simp only [Option.some.injEq]
      omega
    · simp
  wt_of_e_eq_some {j m n} h := by
    split_ifs at h with hj
    · cases hj
      cases h
      rw [add_smul, one_smul]
  ε_of_e_eq_some {j m n} h := by
    split_ifs at h with hj
    · cases h
      simp only [hj, ↓reduceIte]
      norm_cast
      omega
  e_eq_none_of_ε_eq_bot {j n} h := by
    split_ifs at h ⊢ with hj
    · exact absurd h (WithBot.coe_ne_bot)
    · rfl

variable {i}

@[simp]
theorem elementary_wt (n : ℤ) : (elementary D i).wt n = n • D.root i := (rfl)

@[simp]
theorem elementary_e_self (n : ℤ) : (elementary D i).e i n = some (n + 1) := by simp [elementary]

@[simp]
theorem elementary_f_self (n : ℤ) : (elementary D i).f i n = some (n - 1) := by simp [elementary]

@[simp]
theorem elementary_ε_self (n : ℤ) : (elementary D i).ε i n = ((-n : ℤ) : WithBot ℤ) := by
  simp [elementary]

@[simp]
theorem elementary_φ_self (n : ℤ) : (elementary D i).φ i n = (n : WithBot ℤ) := by simp [elementary]

variable {j : ι}

@[simp]
theorem elementary_e_of_ne (hj : j ≠ i) (n : ℤ) : (elementary D i).e j n = none := by
  simp [elementary, hj]

@[simp]
theorem elementary_f_of_ne (hj : j ≠ i) (n : ℤ) : (elementary D i).f j n = none := by
  simp [elementary, hj]

@[simp]
theorem elementary_ε_of_ne (hj : j ≠ i) (n : ℤ) : (elementary D i).ε j n = ⊥ := by
  simp [elementary, hj]

@[simp]
theorem elementary_φ_of_ne (hj : j ≠ i) (n : ℤ) : (elementary D i).φ j n = ⊥ := by
  simp [elementary, hj]

end Elementary

end KashiwaraCrystal

end TauCeti
