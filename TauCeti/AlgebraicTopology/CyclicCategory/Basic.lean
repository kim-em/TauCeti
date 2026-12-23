/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.AddConstMap.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Connes' cyclic category and cyclic objects

This file constructs the paracyclic category $`\Lambda_{\infty}` and Connes' cyclic category
$`\Lambda`, both with objects $`[n]` for $`n : \mathbb{N}`, together with the inclusion of the
simplex category $`\Delta \to \Lambda_{\infty} \to \Lambda`, the cyclic operator $`\tau_n`, and
cyclic objects, the functors $`\Lambda^{\mathrm{op}} \to C`.

## The model

A morphism $`[m] \longrightarrow [n]` of $`\Lambda_{\infty}` is a monotone map
$`f : \mathbb{Z} \to \mathbb{Z}` with $`f(x + (m + 1)) = f(x) + (n + 1)`; composition is composition
of maps. A morphism of $`\Lambda` is such a map up to translation of the target by multiples of
$`n + 1`. A monotone map $`\alpha : \operatorname{Fin}(m + 1) \to \operatorname{Fin}(n + 1)` of
$`\Delta` gives the morphism $`q (m + 1) + r \mapsto q (n + 1) + \alpha r` ($`0 \le r \le m`) of
$`\Lambda_{\infty}`; the resulting functors $`\Delta \to \Lambda_{\infty}` and $`\Delta \to \Lambda`
are faithful. The cyclic operator $`\tau_n : [n] \longrightarrow [n]` is $`x \mapsto x - 1`. It is
an automorphism of infinite order in $`\Lambda_{\infty}`, and of order exactly $`n + 1` in
$`\Lambda` ({forward}`TauCeti.CyclicCategory.orderOf_τ`). It satisfies the relation
$`\tau_n \circ d_0 = d_n` with the coface maps ({forward}`TauCeti.ParacyclicCategory.δ_zero_comp_τ`,
{forward}`TauCeti.CyclicCategory.δ_zero_comp_τ`).

## Main definitions

* {forward}`TauCeti.ParacyclicCategory`: the paracyclic category $`\Lambda_{\infty}`.
* {forward}`TauCeti.CyclicCategory`: Connes' cyclic category $`\Lambda`, the quotient of
  $`\Lambda_{\infty}` by the congruence {forward}`TauCeti.ParacyclicCategory.homRel`.
* {forward}`TauCeti.ParacyclicCategory.fromSimplex`: the inclusion $`\Delta \to \Lambda_{\infty}`.
* {forward}`TauCeti.ParacyclicCategory.toCyclic`: the quotient functor
  $`\Lambda_{\infty} \to \Lambda`, full.
* {forward}`TauCeti.CyclicCategory.fromSimplex`: the faithful inclusion $`\Delta \to \Lambda`.
* {forward}`TauCeti.ParacyclicCategory.τ`, {forward}`TauCeti.CyclicCategory.τ`: the cyclic operator.
* {forward}`TauCeti.ParacyclicCategory.τZPow`: the integer powers $`x \mapsto x - j` of the cyclic
  operator of $`\Lambda_{\infty}`.
* {forward}`TauCeti.CyclicCategory.τZModPow`: the powers $`\tau_m^k` of the cyclic operator of
  $`\Lambda`, for $`k : \mathbb{Z}/(m + 1)`.
* {forward}`TauCeti.ConnesCyclicObject` of $`C`: the cyclic objects $`\Lambda^{\mathrm{op}} \to C`
  of a category $`C`, with {forward}`TauCeti.ConnesCyclicObject.toSimplicial` restricting along
  $`\Delta \to \Lambda` and {forward}`TauCeti.ConnesCyclicObject.whiskering` postcomposing with a
  functor. The operator presentation of cyclic objects by simplicial objects with operators $`t_n`
  is {name (scope := "TauCeti.AlgebraicTopology.CyclicObject.Basic")}`TauCeti.CyclicObject`.

## References

* T. Nikolaus and P. Scholze, _On topological cyclic homology_, Acta Math. 221 (2018) 203-409,
  Appendix B.
* J.-L. Loday and D. Quillen, _Cyclic homology and the Lie algebra homology of matrices_,
  Comment. Math. Helv. 59 (1984) 565-591, §1.
-/

public section

open CategoryTheory

namespace TauCeti

/-- The paracyclic category $`\Lambda_{\infty}`. Its objects are $`[n]` for $`n : \mathbb{N}`, and a
morphism $`[m] \longrightarrow [n]` is a monotone map $`f : \mathbb{Z} \to \mathbb{Z}` with
$`f(x + (m + 1)) = f(x) + (n + 1)`. -/
structure ParacyclicCategory : Type where
  /-- The object {lean}`[len]`. -/
  mk ::
  /-- The integer $`n` of the object $`[n]`. -/
  len : ℕ

namespace ParacyclicCategory

open scoped AddConstMap

/-- A morphism $`[m] \longrightarrow [n]` of the paracyclic category: a monotone map
$`\mathbb{Z} \to \mathbb{Z}` commuting with the translations by $`m + 1` on the source and by
$`n + 1` on the target, that is, a monotone {name}`AddConstMap`. -/
@[ext]
structure Hom (a b : ParacyclicCategory) where
  /-- The underlying map {forward_lean}`ℤ →+c[m + 1, n + 1] ℤ`. -/
  toAddConstMap : ℤ →+c[(a.len : ℤ) + 1, (b.len : ℤ) + 1] ℤ
  /-- The underlying map is monotone. -/
  monotone : Monotone toAddConstMap

instance : Category ParacyclicCategory where
  Hom := Hom
  id _ := ⟨.id, monotone_id⟩
  comp f g := ⟨g.toAddConstMap.comp f.toAddConstMap, g.monotone.comp f.monotone⟩

variable {a b c : ParacyclicCategory}

/-- A morphism $`[m] \longrightarrow [n]` coerces to its underlying map
$`\mathbb{Z} \to \mathbb{Z}`. -/
instance : FunLike (a ⟶ b) ℤ ℤ where
  coe f := f.toAddConstMap
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

/-- A morphism $`[m] \longrightarrow [n]` sends $`x + (m + 1)` to $`f(x) + (n + 1)`. -/
instance : AddConstMapClass (a ⟶ b) ℤ ℤ ((a.len : ℤ) + 1) ((b.len : ℤ) + 1) where
  map_add_const f := f.toAddConstMap.map_add_const'

/-- A morphism of $`\Lambda_{\infty}` is monotone as a map $`\mathbb{Z} \to \mathbb{Z}`. -/
lemma Hom.monotone_coe {a b : ParacyclicCategory} (f : a ⟶ b) : Monotone f :=
  f.monotone

/-- A morphism $`[m] \longrightarrow [n]` sends $`x + k(m + 1)` to $`f(x) + k(n + 1)`. -/
lemma map_add_mul_len {a b : ParacyclicCategory} (f : a ⟶ b) (x k : ℤ) :
    f (x + k * ((a.len : ℤ) + 1)) = f x + k * ((b.len : ℤ) + 1) := by
  rw [← smul_eq_mul k, AddConstMapClass.map_add_zsmul, smul_eq_mul]

/-- {name}`map_add_mul_len` for a morphism $`[m] \longrightarrow [n]` written with {lean}`mk m` and
{lean}`mk n`, with the periods stated as $`m + 1` and $`n + 1`. -/
lemma map_add_mul_mk {m n : ℕ} (f : mk m ⟶ mk n) (x q : ℤ) :
    f (x + q * ((m : ℤ) + 1)) = f x + q * ((n : ℤ) + 1) :=
  map_add_mul_len f x q

@[ext]
lemma hom_ext {f g : a ⟶ b} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp]
lemma id_apply (x : ℤ) : (𝟙 a : a ⟶ a) x = x := rfl

@[simp]
lemma comp_apply (f : a ⟶ b) (g : b ⟶ c) (x : ℤ) :
    (f ≫ g) x = g (f x) := rfl

private lemma exists_eq_add_mul (m : ℕ) (x : ℤ) :
    ∃ r q : ℤ, 0 ≤ r ∧ r < (m : ℤ) + 1 ∧ x = r + q * ((m : ℤ) + 1) :=
  have hc : (0 : ℤ) < (m : ℤ) + 1 := by positivity
  ⟨_, _, Int.emod_nonneg x hc.ne', Int.emod_lt_of_pos x hc,
    (Int.emod_add_ediv_mul x ((m : ℤ) + 1)).symm⟩

/-- A morphism $`[m] \longrightarrow [n]` is determined by its values at $`0, \ldots, m`. -/
lemma hom_ext_of_le {f g : a ⟶ b} (h : ∀ r : ℕ, r ≤ a.len → f r = g r) : f = g := by
  ext x
  obtain ⟨r, q, h0, h1, rfl⟩ := exists_eq_add_mul a.len x
  rw [map_add_mul_len, map_add_mul_len, ← Int.toNat_of_nonneg h0, h _ (by omega)]

/-- The map {lean}`ℤ →+c[m + 1, n + 1] ℤ` underlying {lean}`ofFin m n g`: it sends $`r + q(m + 1)`
to $`g(r) + q(n + 1)` for $`0 \le r \le m`. -/
private def ofFinFun (m n : ℕ) (g : Fin (m + 1) → ℤ) : ℤ →+c[(m : ℤ) + 1, (n : ℤ) + 1] ℤ where
  toFun x := g (Fin.ofNat (m + 1) (x % ((m : ℤ) + 1)).toNat) + x / ((m : ℤ) + 1) * ((n : ℤ) + 1)
  map_add_const' x := by
    rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by positivity)]
    ring

/-- {lean}`ofFinFun m n g` sends {lean}`r` to $`g(r)` for $`0 \le r \le m`. -/
private lemma ofFinFun_of_lt (m n : ℕ) (g : Fin (m + 1) → ℤ) {r : ℤ} (h0 : 0 ≤ r)
    (h1 : r < (m : ℤ) + 1) : ofFinFun m n g r = g (Fin.ofNat (m + 1) r.toNat) := by
  rw [ofFinFun, AddConstMap.coe_mk, Int.emod_eq_of_lt h0 h1, Int.ediv_eq_zero_of_lt h0 h1,
    zero_mul, add_zero]

/-- For $`0 \le r \le m`, the element {lean}`r` of {lean}`Fin (m + 1)` has value {lean}`r`. -/
private lemma val_ofNat_toNat {m : ℕ} {r : ℤ} (h0 : 0 ≤ r) (h1 : r < (m : ℤ) + 1) :
    ((Fin.ofNat (m + 1) r.toNat : ℕ) : ℤ) = r := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The morphism $`[m] \longrightarrow [n]` determined by a monotone map {lean}`g : Fin (m + 1) → ℤ`
with $`g m \le g 0 + (n + 1)`: it sends $`r + q(m + 1)` to $`g(r) + q(n + 1)` for $`0 \le r \le m`.
-/
def ofFin (m n : ℕ) (g : Fin (m + 1) → ℤ) (hg : Monotone g)
    (hlast : g (Fin.last m) ≤ g 0 + ((n : ℤ) + 1)) : mk m ⟶ mk n where
  toAddConstMap := ofFinFun m n g
  monotone := by
    -- An `AddConstMap` is monotone once it is monotone on one period `[0, m + 1]`, where
    -- `ofFinFun m n g` takes the values `g 0, …, g m` and then `g 0 + (n + 1)`.
    refine (AddConstMapClass.monotone_iff_Icc (by positivity) 0).2
      fun x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy ↦ ?_
    simp only [zero_add] at hx1 hy1
    have hval0 : ofFinFun m n g 0 = g 0 := by
      rw [ofFinFun_of_lt _ _ _ le_rfl (by positivity)]
      congr
    rcases hy1.lt_or_eq with hy | rfl
    · rw [ofFinFun_of_lt _ _ _ hx0 (by omega), ofFinFun_of_lt _ _ _ hy0 hy]
      apply hg
      have := val_ofNat_toNat hx0 (by omega : x < (m : ℤ) + 1)
      have := val_ofNat_toNat hy0 hy
      rw [Fin.le_def]
      omega
    · have hlast' := AddConstMapClass.map_add_const (ofFinFun m n g) 0
      rw [zero_add, hval0] at hlast'
      rw [hlast']
      rcases hx1.lt_or_eq with hx | rfl
      · rw [ofFinFun_of_lt _ _ _ hx0 hx]
        exact (hg (Fin.le_last _)).trans hlast
      · rw [hlast']

private lemma ofFin_apply_eq (m n : ℕ) (g : Fin (m + 1) → ℤ) (hg : Monotone g)
    (hlast : g (Fin.last m) ≤ g 0 + ((n : ℤ) + 1)) (x : ℤ) :
    ofFin m n g hg hlast x = ofFinFun m n g x := rfl

/-- {lean}`ofFin m n g` sends $`r + q(m + 1)` to $`g(r) + q(n + 1)`. -/
@[simp]
lemma ofFin_apply_add_mul (m n : ℕ) (g : Fin (m + 1) → ℤ) (hg : Monotone g)
    (hlast : g (Fin.last m) ≤ g 0 + ((n : ℤ) + 1)) (r : Fin (m + 1)) (q : ℤ) :
    ofFin m n g hg hlast ((r : ℤ) + q * ((m : ℤ) + 1)) = g r + q * ((n : ℤ) + 1) := by
  have hr : ((r : ℕ) : ℤ) < (m : ℤ) + 1 := by have := r.isLt; omega
  rw [map_add_mul_len, ofFin_apply_eq, ofFinFun_of_lt _ _ _ (by omega) hr]
  congr 2
  ext
  simp

/-- {lean}`ofFin m n g` agrees with {lean}`g` on $`0, \ldots, m`. -/
@[simp]
lemma ofFin_apply (m n : ℕ) (g : Fin (m + 1) → ℤ) (hg : Monotone g)
    (hlast : g (Fin.last m) ≤ g 0 + ((n : ℤ) + 1)) (r : Fin (m + 1)) :
    ofFin m n g hg hlast r = g r := by
  simpa using ofFin_apply_add_mul m n g hg hlast r 0

/-- {lean}`ofFin m n g` agrees with {lean}`g` at each $`r \le m`. -/
lemma ofFin_apply_of_le (m n : ℕ) (g : Fin (m + 1) → ℤ) (hg : Monotone g)
    (hlast : g (Fin.last m) ≤ g 0 + ((n : ℤ) + 1)) (r : ℕ) (hr : r ≤ m) :
    ofFin m n g hg hlast r = g ⟨r, by omega⟩ :=
  ofFin_apply m n g hg hlast ⟨r, by omega⟩

private lemma monotone_coe_toOrderHom {m n : SimplexCategory} (α : m ⟶ n) :
    Monotone fun r : Fin (m.len + 1) ↦ ((α.toOrderHom r : ℕ) : ℤ) :=
  fun _ _ h ↦ Int.ofNat_le.2 (α.toOrderHom.monotone h)

private lemma coe_toOrderHom_last_le {m n : SimplexCategory} (α : m ⟶ n) :
    ((α.toOrderHom (Fin.last m.len) : ℕ) : ℤ) ≤ ((α.toOrderHom 0 : ℕ) : ℤ) + ((n.len : ℤ) + 1) := by
  have := (α.toOrderHom (Fin.last m.len)).isLt
  omega

/-- The inclusion of the simplex category into the paracyclic category: a monotone map
$`\alpha : \operatorname{Fin}(m + 1) \to \operatorname{Fin}(n + 1)` gives
$`r + q (m + 1) \mapsto \alpha r + q (n + 1)`. -/
@[expose]
def fromSimplex : SimplexCategory ⥤ ParacyclicCategory where
  obj n := mk n.len
  map {m n} α := ofFin m.len n.len (fun r ↦ ((α.toOrderHom r : ℕ) : ℤ))
    (by exact monotone_coe_toOrderHom α) (by exact coe_toOrderHom_last_le α)
  map_id n := hom_ext_of_le fun r hr ↦ by
    rw [ofFin_apply_of_le n.len n.len _ _ _ r hr, id_apply]
    simp
  map_comp {l m n} α β := hom_ext_of_le fun r hr ↦ by
    -- `hr : r ≤ (mk l.len).len`, which is `r ≤ l.len` by definition of `ParacyclicCategory.len`.
    change r ≤ l.len at hr
    rw [comp_apply, ofFin_apply_of_le l.len n.len _ _ _ r hr,
      ofFin_apply_of_le l.len m.len _ _ _ r hr]
    exact (ofFin_apply m.len n.len _ (monotone_coe_toOrderHom β) (coe_toOrderHom_last_le β)
      (α.toOrderHom ⟨r, by omega⟩)).symm

@[simp]
lemma fromSimplex_obj_len (n : SimplexCategory) : (fromSimplex.obj n).len = n.len := rfl

/-- On $`0, \ldots, m`, the morphism of $`\Lambda_{\infty}` attached to
$`\alpha : [m] \longrightarrow [n]` is {lean}`α`. -/
@[simp]
lemma fromSimplex_map_apply {m n : SimplexCategory} (α : m ⟶ n) (r : Fin (m.len + 1)) :
    fromSimplex.map α r = ((α.toOrderHom r : ℕ) : ℤ) :=
  ofFin_apply m.len n.len _ (monotone_coe_toOrderHom α) (coe_toOrderHom_last_le α) r

/-- The morphism of $`\Lambda_{\infty}` attached to $`\alpha : [m] \longrightarrow [n]` sends
$`r + q(m + 1)` to $`\alpha r + q (n + 1)`. -/
@[simp]
lemma fromSimplex_map_apply_add_mul {m n : SimplexCategory} (α : m ⟶ n) (r : Fin (m.len + 1))
    (q : ℤ) :
    fromSimplex.map α ((r : ℤ) + q * ((m.len : ℤ) + 1)) =
      ((α.toOrderHom r : ℕ) : ℤ) + q * ((n.len : ℤ) + 1) :=
  ofFin_apply_add_mul m.len n.len _ (monotone_coe_toOrderHom α) (coe_toOrderHom_last_le α) r q

/-- The inclusion of the simplex category into the paracyclic category is faithful. -/
instance : fromSimplex.Faithful where
  map_injective {m n} α β h := by
    apply SimplexCategory.Hom.ext
    ext r
    have := congrArg (fun f : fromSimplex.obj m ⟶ fromSimplex.obj n ↦ f r) h
    simp only [fromSimplex_map_apply] at this
    exact_mod_cast this

/-- The cyclic operator $`\tau_n : [n] \longrightarrow [n]`, $`x \mapsto x - 1`. -/
@[expose]
def τ (n : ℕ) : mk n ⟶ mk n where
  toAddConstMap := ⟨fun x ↦ x - 1, fun x ↦ add_sub_right_comm x _ 1⟩
  monotone _ _ h := by simpa using h

@[simp]
lemma τ_apply (n : ℕ) (x : ℤ) : τ n x = x - 1 := rfl

/-- The {lean}`k`-th power of $`\tau_n` in the monoid $`\operatorname{End} [n]` is
$`x \mapsto x - k`. -/
@[simp]
lemma τ_pow_apply (n k : ℕ) (x : ℤ) :
    ((End.of (τ n)) ^ k).asHom x = x - k := by
  induction k generalizing x with
  | zero => simp [End.one_asHom]
  | succ k ih =>
    rw [pow_succ, End.mul_asHom, comp_apply, τ_apply, ih]
    push_cast
    ring

/-- The cyclic operator has infinite order in the paracyclic category. -/
lemma τ_pow_injective (n : ℕ) : Function.Injective fun k : ℕ ↦ (End.of (τ n)) ^ k := by
  intro k l h
  have := congrArg (fun f : End (mk n) ↦ f.asHom 0) h
  simp only [τ_pow_apply] at this
  omega

/-- The integer power $`\tau_n^j : [n] \longrightarrow [n]` of the cyclic operator,
$`x \mapsto x - j`. -/
def τZPow (n : ℕ) (j : ℤ) : mk n ⟶ mk n where
  toAddConstMap := ⟨fun x ↦ x - j, fun x ↦ add_sub_right_comm x _ j⟩
  monotone _ _ h := by simpa using h

@[simp]
lemma τZPow_apply (n : ℕ) (j x : ℤ) : τZPow n j x = x - j := (rfl)

@[simp]
lemma τZPow_zero (n : ℕ) : τZPow n 0 = 𝟙 _ := by
  ext x
  simp

lemma τZPow_add (n : ℕ) (i j : ℤ) : τZPow n (i + j) = τZPow n i ≫ τZPow n j := by
  ext x
  simp only [τZPow_apply, comp_apply]
  ring

@[simp]
lemma τZPow_one (n : ℕ) : τZPow n 1 = τ n := (rfl)

/-- For $`k : \mathbb{N}`, {lean}`τZPow n k` is the {lean}`k`-th power of $`\tau_n` in the monoid
$`\operatorname{End} [n]`. -/
lemma τZPow_natCast (n k : ℕ) : τZPow n k = ((End.of (τ n)) ^ k).asHom := by
  ext x
  simp

/-- The integer powers of the cyclic operator are isomorphisms. -/
instance (n : ℕ) (j : ℤ) : IsIso (τZPow n j) :=
  ⟨⟨τZPow n (-j), by rw [← τZPow_add, add_neg_cancel, τZPow_zero],
    by rw [← τZPow_add, neg_add_cancel, τZPow_zero]⟩⟩

/-- The inverse of $`\tau_n^j` is $`\tau_n^{-j}`. -/
@[simp]
lemma inv_τZPow (n : ℕ) (j : ℤ) : inv (τZPow n j) = τZPow n (-j) :=
  IsIso.inv_eq_of_hom_inv_id (by rw [← τZPow_add, add_neg_cancel, τZPow_zero])

/-- The cyclic operator is an isomorphism of $`\Lambda_{\infty}`, with inverse $`x \mapsto x + 1`.
-/
instance (n : ℕ) : IsIso (τ n) :=
  inferInstanceAs (IsIso (τZPow n 1))

/-- The inverse of the cyclic operator is $`x \mapsto x + 1`. -/
@[simp]
lemma inv_τ_apply (n : ℕ) (x : ℤ) : inv (τ n) x = x + 1 := by
  simp only [← τZPow_one, inv_τZPow, τZPow_apply, sub_neg_eq_add]

/-- *$`\tau_n \circ d_0 = d_n`.* The cyclic operator turns the first coface map into the last one.
-/
lemma δ_zero_comp_τ (n : ℕ) :
    fromSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫ τ (n + 1) =
      fromSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) := by
  refine hom_ext_of_le fun r hr ↦ ?_
  simp only [fromSimplex_obj_len] at hr
  have h1 := fromSimplex_map_apply (SimplexCategory.δ (0 : Fin (n + 2))) ⟨r, by simp; omega⟩
  have h2 := fromSimplex_map_apply (SimplexCategory.δ (Fin.last (n + 1))) ⟨r, by simp; omega⟩
  simp only at h1 h2
  -- Unfold the composite with `τ (n + 1)` to `x ↦ (fromSimplex.map (δ 0)) x - 1`. A plain
  -- `rw [comp_apply, τ_apply]` cannot match it, because `fromSimplex.obj ⦋n + 1⦌` is
  -- `mk (n + 1)` only up to unfolding `fromSimplex`.
  change fromSimplex.map _ r - 1 = fromSimplex.map _ r
  rw [h1, h2]
  simp [SimplexCategory.δ, Fin.succAbove_last]

/-- The relation on morphisms of $`\Lambda_{\infty}` whose quotient is Connes' cyclic category: two
morphisms $`[m] \longrightarrow [n]` are related when they differ by a translation of the target by
a multiple of $`n + 1`. -/
def homRel : HomRel ParacyclicCategory := fun ⦃_ b⦄ f g ↦
  ∃ k : ℤ, ∀ x, g x = f x + k * ((b.len : ℤ) + 1)

@[simp]
lemma homRel_iff {a b : ParacyclicCategory} (f g : a ⟶ b) :
    homRel f g ↔ ∃ k : ℤ, ∀ x, g x = f x + k * ((b.len : ℤ) + 1) :=
  Iff.rfl

/-- Translation of the target by multiples of $`n + 1` is a congruence on $`\Lambda_{\infty}`. -/
instance : Congruence homRel where
  equivalence :=
    { refl _ := ⟨0, by simp⟩
      symm := fun ⟨k, h⟩ ↦ ⟨-k, fun x ↦ by rw [h]; ring⟩
      trans := fun ⟨k, h⟩ ⟨l, h'⟩ ↦ ⟨k + l, fun x ↦ by rw [h', h]; ring⟩ }
  comp_left _ := fun ⟨k, h⟩ ↦ ⟨k, fun x ↦ by rw [comp_apply, comp_apply, h]⟩
  comp_right _ := fun ⟨k, h⟩ ↦ ⟨k, fun x ↦ by
    rw [comp_apply, comp_apply, h, map_add_mul_len]⟩

end ParacyclicCategory

/-- Connes' cyclic category $`\Lambda`: the quotient of the paracyclic category $`\Lambda_{\infty}`
by {name}`ParacyclicCategory.homRel`. Its objects are $`[n]` for $`n : \mathbb{N}`, and its
morphisms are those of $`\Lambda_{\infty}` up to translation of the target by multiples of $`n + 1`.
-/
abbrev CyclicCategory : Type := CategoryTheory.Quotient ParacyclicCategory.homRel

namespace CyclicCategory

/-- The object $`[n]` of Connes' cyclic category. -/
@[expose]
def mk (n : ℕ) : CyclicCategory := ⟨ParacyclicCategory.mk n⟩

/-- The integer $`n` of the object $`[n]` of Connes' cyclic category. -/
@[expose]
def len (a : CyclicCategory) : ℕ := a.as.len

@[simp]
lemma len_mk (n : ℕ) : (mk n).len = n := rfl

end CyclicCategory

namespace ParacyclicCategory

/-- The quotient functor $`\Lambda_{\infty} \to \Lambda`. It is an
{kw}`abbrev`, so that Mathlib's instances
{name}`Quotient.full_functor` and {name}`Quotient.essSurj_functor` make it full and essentially
surjective. -/
abbrev toCyclic : ParacyclicCategory ⥤ CyclicCategory := Quotient.functor homRel

@[simp]
lemma toCyclic_obj_len (a : ParacyclicCategory) : (toCyclic.obj a).len = a.len := rfl

/-- Two morphisms $`[m] \longrightarrow [n]` of $`\Lambda_{\infty}` have the same image in
$`\Lambda` exactly when they differ by a translation of the target by a multiple of $`n + 1`. -/
lemma toCyclic_map_eq_iff {a b : ParacyclicCategory} (f g : a ⟶ b) :
    toCyclic.map f = toCyclic.map g ↔
      ∃ k : ℤ, ∀ x, g x = f x + k * ((b.len : ℤ) + 1) :=
  Quotient.functor_map_eq_iff homRel f g

end ParacyclicCategory

namespace CyclicCategory

/-- The inclusion $`\Delta \to \Lambda` of the simplex category into Connes' cyclic category. -/
@[expose]
def fromSimplex : SimplexCategory ⥤ CyclicCategory :=
  ParacyclicCategory.fromSimplex ⋙ ParacyclicCategory.toCyclic

@[simp]
lemma fromSimplex_obj_len (n : SimplexCategory) : (fromSimplex.obj n).len = n.len := rfl

@[simp]
lemma _root_.TauCeti.ParacyclicCategory.toCyclic_map_fromSimplex_map {m n : SimplexCategory}
    (α : m ⟶ n) :
    ParacyclicCategory.toCyclic.map (ParacyclicCategory.fromSimplex.map α) = fromSimplex.map α :=
  rfl

/-- *The inclusion $`\Delta \to \Lambda` is faithful.* -/
instance : fromSimplex.Faithful where
  map_injective {m n} α β h := by
    -- `fromSimplex.map` is `toCyclic.map ∘ ParacyclicCategory.fromSimplex.map` by definition, so
    -- the images of `α` and `β` in `Λ_∞` differ by some `k (n + 1)`. Both take values in
    -- `0, …, n` at `0`, so `k = 0`.
    obtain ⟨k, hk⟩ := (ParacyclicCategory.toCyclic_map_eq_iff _ _).1 h
    have hk' (r : Fin (m.len + 1)) := hk r
    simp only [ParacyclicCategory.fromSimplex_map_apply,
      ParacyclicCategory.fromSimplex_obj_len] at hk'
    have hk0 : k = 0 := by
      have h0 := hk' 0
      have hα : ((α.toOrderHom 0 : ℕ) : ℤ) < n.len + 1 := by exact_mod_cast (α.toOrderHom 0).isLt
      have hβ : ((β.toOrderHom 0 : ℕ) : ℤ) < n.len + 1 := by exact_mod_cast (β.toOrderHom 0).isLt
      rcases lt_trichotomy k 0 with hk | hk | hk
      · nlinarith
      · exact hk
      · nlinarith
    apply SimplexCategory.Hom.ext
    ext r
    have := hk' r
    rw [hk0, zero_mul, add_zero] at this
    exact_mod_cast this.symm

/-- The cyclic operator $`\tau_n : [n] \longrightarrow [n]` of Connes' cyclic category. -/
@[expose]
def τ (n : ℕ) : mk n ⟶ mk n :=
  ParacyclicCategory.toCyclic.map (ParacyclicCategory.τ n)

@[simp]
lemma _root_.TauCeti.ParacyclicCategory.toCyclic_map_τ (n : ℕ) :
    ParacyclicCategory.toCyclic.map (ParacyclicCategory.τ n) = τ n :=
  rfl

/-- The cyclic operator is an automorphism of $`[n]` in Connes' cyclic category. -/
instance (n : ℕ) : IsIso (τ n) :=
  inferInstanceAs (IsIso (ParacyclicCategory.toCyclic.map _))

/-- *$`\tau_n \circ d_0 = d_n`* in Connes' cyclic category. -/
lemma δ_zero_comp_τ (n : ℕ) :
    fromSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫ τ (n + 1) =
      fromSimplex.map (SimplexCategory.δ (Fin.last (n + 1))) :=
  -- `fromSimplex` and `τ` are the images under `toCyclic` of their paracyclic versions.
  (ParacyclicCategory.toCyclic.map_comp _ _).symm.trans
    (congrArg ParacyclicCategory.toCyclic.map (ParacyclicCategory.δ_zero_comp_τ n))

/-- The powers of $`\tau_n` in $`\Lambda` are the images of the powers of $`\tau_n` in
$`\Lambda_{\infty}`. -/
@[simp]
lemma τ_pow_asHom (n k : ℕ) :
    ((End.of (τ n)) ^ k).asHom =
      ParacyclicCategory.toCyclic.map ((End.of (ParacyclicCategory.τ n)) ^ k).asHom :=
  -- `toCyclic.mapEnd` is a monoid hom sending `End.of (ParacyclicCategory.τ n)` to `End.of (τ n)`.
  congrArg End.asHom (map_pow (ParacyclicCategory.toCyclic.mapEnd (ParacyclicCategory.mk n))
    (End.of (ParacyclicCategory.τ n)) k).symm

/-- $`\tau_n^k` is the identity of $`[n]` in $`\Lambda` exactly when $`n + 1` divides {lean}`k`. -/
lemma τ_pow_eq_one_iff (n k : ℕ) : (End.of (τ n)) ^ k = 1 ↔ n + 1 ∣ k := by
  have key : (End.of (τ n)) ^ k = 1 ↔
      ParacyclicCategory.toCyclic.map (𝟙 (ParacyclicCategory.mk n)) =
        ParacyclicCategory.toCyclic.map ((End.of (ParacyclicCategory.τ n)) ^ k).asHom :=
    End.homEquiv.injective.eq_iff.symm.trans (by
      rw [End.homEquiv_apply, End.homEquiv_apply, τ_pow_asHom, End.one_asHom]
      exact eq_comm)
  rw [key, ParacyclicCategory.toCyclic_map_eq_iff]
  simp only [ParacyclicCategory.τ_pow_apply, ParacyclicCategory.id_apply]
  constructor
  · rintro ⟨j, hj⟩
    have h := hj 0
    have hk : (k : ℤ) = -j * ((n : ℤ) + 1) := by linear_combination -h
    have hj0 : 0 ≤ -j := by
      by_contra hneg
      have : (k : ℤ) < 0 := by nlinarith
      omega
    refine ⟨(-j).toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hj0, hk]
    ring
  · rintro ⟨j, rfl⟩
    exact ⟨-(j : ℤ), fun x ↦ by push_cast; ring⟩

/-- *$`\tau_n^{n + 1} = 𝟙`.* -/
@[simp]
lemma τ_pow_len_succ (n : ℕ) : (End.of (τ n)) ^ (n + 1) = 1 :=
  (τ_pow_eq_one_iff n (n + 1)).2 dvd_rfl

/-- *The cyclic operator $`\tau_n` has order exactly $`n + 1`.* -/
lemma orderOf_τ (n : ℕ) : orderOf (End.of (τ n)) = n + 1 :=
  orderOf_eq_iff (Nat.succ_pos n) |>.2
    ⟨τ_pow_len_succ n, fun k hk hk0 h ↦ by
      have := Nat.le_of_dvd hk0 ((τ_pow_eq_one_iff n k).1 h)
      omega⟩

/-- The power $`\tau_m^k` of the cyclic operator of $`\Lambda`, for $`k : \mathbb{Z}/(m + 1)`. -/
def τZModPow (m : ℕ) (k : ZMod (m + 1)) : mk m ⟶ mk m :=
  ((End.of (τ m)) ^ k.val).asHom

/-- The image in $`\Lambda` of $`\tau_m^j` is $`\tau_m^{j \bmod (m + 1)}`. -/
@[simp]
lemma _root_.TauCeti.ParacyclicCategory.toCyclic_map_τZPow (m : ℕ) (j : ℤ) :
    ParacyclicCategory.toCyclic.map (ParacyclicCategory.τZPow m j) = τZModPow m j := by
  rw [τZModPow, τ_pow_asHom, ← ParacyclicCategory.τZPow_natCast,
    ParacyclicCategory.toCyclic_map_eq_iff]
  refine ⟨j / ((m : ℤ) + 1), fun x ↦ ?_⟩
  have h1 : (((j : ZMod (m + 1)).val : ℕ) : ℤ) = j % ((m : ℤ) + 1) := by
    exact_mod_cast ZMod.val_intCast (n := m + 1) j
  have h2 := Int.emod_add_ediv_mul j ((m : ℤ) + 1)
  simp only [ParacyclicCategory.τZPow_apply]
  linarith

/-- For $`k : \mathbb{N}`, {lean}`τZModPow m k` is the {lean}`k`-th power of $`\tau_m` in the monoid
$`\operatorname{End} [m]`. -/
lemma τZModPow_natCast (m k : ℕ) : τZModPow m k = ((End.of (τ m)) ^ k).asHom := by
  rw [← Int.cast_natCast, ← ParacyclicCategory.toCyclic_map_τZPow,
    ParacyclicCategory.τZPow_natCast, τ_pow_asHom]

@[simp]
lemma τZModPow_zero (m : ℕ) : τZModPow m 0 = 𝟙 _ := by
  rw [τZModPow, ZMod.val_zero, pow_zero, End.one_asHom]

lemma τZModPow_add (m : ℕ) (k l : ZMod (m + 1)) :
    τZModPow m (k + l) = τZModPow m k ≫ τZModPow m l := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective k
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective l
  rw [← Int.cast_add, ← ParacyclicCategory.toCyclic_map_τZPow,
    ← ParacyclicCategory.toCyclic_map_τZPow, ← ParacyclicCategory.toCyclic_map_τZPow,
    ParacyclicCategory.τZPow_add, Functor.map_comp]
  -- The two sides differ only in the implicit objects of `≫`: `toCyclic.obj (mk m)` on the left
  -- and `CyclicCategory.mk m` on the right, equal by unfolding `CyclicCategory.mk`.
  rfl

@[simp]
lemma τZModPow_one (m : ℕ) : τZModPow m 1 = τ m := by
  rw [← Int.cast_one, ← ParacyclicCategory.toCyclic_map_τZPow, ParacyclicCategory.τZPow_one,
    ParacyclicCategory.toCyclic_map_τ]

/-- The powers $`\tau_m^k`, $`k : \mathbb{Z}/(m + 1)`, are automorphisms of $`[m]` in $`\Lambda`. -/
instance (m : ℕ) (k : ZMod (m + 1)) : IsIso (τZModPow m k) :=
  ⟨⟨τZModPow m (-k), by rw [← τZModPow_add, add_neg_cancel, τZModPow_zero],
    by rw [← τZModPow_add, neg_add_cancel, τZModPow_zero]⟩⟩

/-- The inverse of $`\tau_m^k` is $`\tau_m^{-k}`. -/
@[simp]
lemma inv_τZModPow (m : ℕ) (k : ZMod (m + 1)) : inv (τZModPow m k) = τZModPow m (-k) :=
  IsIso.inv_eq_of_hom_inv_id (by rw [← τZModPow_add, add_neg_cancel, τZModPow_zero])

end CyclicCategory

/-- A cyclic object of a category {lean}`C`: a functor $`\Lambda^{\mathrm{op}} \to C` out of the
opposite of Connes' cyclic category.
({name (scope := "TauCeti.AlgebraicTopology.CyclicObject.Basic")}`TauCeti.CyclicObject` is the
operator presentation by simplicial objects.) -/
abbrev ConnesCyclicObject (C : Type*) [Category C] : Type _ := CyclicCategoryᵒᵖ ⥤ C

namespace ConnesCyclicObject

variable (C : Type*) [Category C]

/-- The underlying simplicial object of a cyclic object, by restriction along $`\Delta \to \Lambda`.
-/
@[expose]
def toSimplicial : ConnesCyclicObject C ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft _ _ C).obj CyclicCategory.fromSimplex.op

variable {C}

@[simp]
lemma toSimplicial_obj_map (X : ConnesCyclicObject C) {m n : SimplexCategoryᵒᵖ}
    (f : m ⟶ n) :
    ((toSimplicial C).obj X).map f = X.map (CyclicCategory.fromSimplex.map f.unop).op := rfl

variable (C) in
/-- Postcomposition with a functor {lean}`C ⥤ D` sends cyclic objects of {lean}`C` to cyclic objects
of {lean}`D`, functorially in the functor (identities and compositions are preserved on the nose).
-/
abbrev whiskering (D : Type*) [Category D] :
    (C ⥤ D) ⥤ ConnesCyclicObject C ⥤ ConnesCyclicObject D :=
  Functor.whiskeringRight _ _ _

/-- Restriction to simplicial objects commutes with postcomposition. -/
lemma toSimplicial_comp_whiskering {D : Type*} [Category D] (F : C ⥤ D) :
    toSimplicial C ⋙ (SimplicialObject.whiskering C D).obj F =
      (whiskering C D).obj F ⋙ toSimplicial D :=
  rfl

/-- In a cyclic object {lean}`X`, the operator $`t_n = X(\tau_n)` on $`X_n` satisfies
$`t_n^{n + 1} = id`: the $`(n + 1)`-fold composite of $`t_n` is the identity. -/
lemma map_τ_pow_len_succ (X : ConnesCyclicObject C) (n : ℕ) :
    (End.of (X.map (CyclicCategory.τ n).op)) ^ (n + 1) = 1 := by
  -- `X` sends the `k`-th power of `τ_n` to the `k`-th power of `t_n`.
  have key (k : ℕ) : (End.of (X.map (CyclicCategory.τ n).op)) ^ k =
      End.of (X.map ((End.of (CyclicCategory.τ n)) ^ k).asHom.op) := by
    induction k with
    -- Each closing `rfl` holds because `End.of` and `End.asHom` are inverse by definition and
    -- the product of `End` is reversed composition.
    | zero => rw [pow_zero, pow_zero, End.one_asHom, op_id, X.map_id]; rfl
    | succ k ih =>
      rw [pow_succ, ih, pow_succ', End.mul_asHom, op_comp, X.map_comp]
      rfl
  -- `End.of (𝟙 _)` is `1` by definition.
  rw [key, CyclicCategory.τ_pow_len_succ, End.one_asHom, op_id, X.map_id]
  rfl

end ConnesCyclicObject

end TauCeti
