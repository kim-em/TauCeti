/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Unique factorisation in the cyclic category

Every morphism $`[m] \longrightarrow [n]` of the paracyclic category $`\Lambda_{\infty}` is uniquely
a power $`\tau_m^j` ($`j : \mathbb{Z}`) of the cyclic operator followed by a morphism of the simplex
category $`\Delta`, and every morphism $`[m] \longrightarrow [n]` of Connes' cyclic category
$`\Lambda` is uniquely $`\tau_m^k` ($`k : \mathbb{Z}/(m + 1)`) followed by a morphism of $`\Delta`:
$`\Lambda_{\infty}([m], [n]) \simeq \mathbb{Z} \times \Delta([m], [n])` and
$`\Lambda([m], [n]) \simeq \mathbb{Z}/(m + 1) \times \Delta([m], [n])`.

For $`f : [m] \longrightarrow [n]` in $`\Lambda_{\infty}`, the exponent is the least
$`j : \mathbb{Z}` with $`0 \le f j` ({forward}`TauCeti.ParacyclicCategory.rotationIndex`); then $`f`
sends $`j, \ldots, j + m` into $`0, \ldots, n`, and the morphism of $`\Delta` is
$`r \mapsto f (j + r)` ({forward}`TauCeti.ParacyclicCategory.simplexPart`).

## Main definitions and results

* {forward}`TauCeti.ParacyclicCategory.homEquiv`:
  $`\Lambda_{\infty}([m], [n]) \simeq \mathbb{Z} \times \Delta([m], [n])`, inverse to
  $`(j, \varphi) \mapsto \tau_m^j \gg \varphi`.
* {forward}`TauCeti.CyclicCategory.homEquiv`:
  $`\Lambda([m], [n]) \simeq \operatorname{ZMod}(m + 1) \times \Delta([m], [n])`, inverse to
  $`(k, \varphi) \mapsto \tau_m^k \gg \varphi`.
* {forward}`TauCeti.CyclicCategory.existsUnique_factorization`: every morphism of $`\Lambda` is
  uniquely a cyclic automorphism followed by a morphism of $`\Delta`.

## References

* T. Nikolaus and P. Scholze, _On topological cyclic homology_, Acta Math. 221 (2018) 203-409,
  Appendix B.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti

namespace ParacyclicCategory

variable {m n : ℕ}

/-- The set of $`z : \mathbb{Z}` with {lean}`0 ≤ f z` is bounded below. -/
private lemma rotationIndex_bdd (f : mk m ⟶ mk n) :
    ∀ z : ℤ, 0 ≤ f z → -((|f 0| + 1) * ((m : ℤ) + 1)) ≤ z := by
  intro z hz
  by_contra! h
  have key := map_add_mul_mk f 0 (-(|f 0| + 1))
  have hle : f z ≤ f (0 + -(|f 0| + 1) * ((m : ℤ) + 1)) :=
    f.monotone (by linarith)
  have : f 0 ≤ |f 0| := le_abs_self _
  have : (0 : ℤ) ≤ n := by positivity
  nlinarith [abs_nonneg (f 0)]

/-- Some $`z : \mathbb{Z}` has $`0 \le f z`. -/
private lemma rotationIndex_inh (f : mk m ⟶ mk n) : ∃ z : ℤ, 0 ≤ f z := by
  refine ⟨0 + (|f 0| + 1) * ((m : ℤ) + 1), ?_⟩
  rw [map_add_mul_mk]
  have : -|f 0| ≤ f 0 := neg_abs_le _
  have : (0 : ℤ) ≤ n := by positivity
  nlinarith [abs_nonneg (f 0)]

/-- The rotation index of $`f : [m] \longrightarrow [n]` in $`\Lambda_{\infty}`: the least
$`j : \mathbb{Z}` with $`0 \le f j`. It is the exponent of the cyclic operator in the factorisation
$`f = \tau_m^j \gg \varphi`. -/
def rotationIndex (f : mk m ⟶ mk n) : ℤ :=
  Int.leastOfBdd _ (rotationIndex_bdd f) (rotationIndex_inh f)

lemma apply_rotationIndex_nonneg (f : mk m ⟶ mk n) : 0 ≤ f (rotationIndex f) :=
  (Int.leastOfBdd _ (rotationIndex_bdd f) (rotationIndex_inh f)).property.1

lemma rotationIndex_le (f : mk m ⟶ mk n) {z : ℤ} (hz : 0 ≤ f z) : rotationIndex f ≤ z :=
  (Int.leastOfBdd _ (rotationIndex_bdd f) (rotationIndex_inh f)).property.2 z hz

lemma apply_rotationIndex_sub_one_neg (f : mk m ⟶ mk n) : f (rotationIndex f - 1) < 0 := by
  by_contra! h
  have := rotationIndex_le f h
  omega

/-- The rotation index is characterised by {lean}`0 ≤ f j` and {lean}`f (j - 1) < 0`. -/
lemma rotationIndex_eq_iff (f : mk m ⟶ mk n) (j : ℤ) :
    rotationIndex f = j ↔ 0 ≤ f j ∧ f (j - 1) < 0 := by
  constructor
  · rintro rfl
    exact ⟨apply_rotationIndex_nonneg f, apply_rotationIndex_sub_one_neg f⟩
  · rintro ⟨h0, h1⟩
    refine le_antisymm (rotationIndex_le f h0) ?_
    by_contra! h
    have : f (rotationIndex f) ≤ f (j - 1) := f.monotone (by omega)
    have := apply_rotationIndex_nonneg f
    omega

/-- {lean}`f` sends $`j, \ldots, j + m` into $`0, \ldots, n`, where $`j` is the rotation index. -/
lemma apply_rotationIndex_add_mem (f : mk m ⟶ mk n) (r : Fin (m + 1)) :
    0 ≤ f (rotationIndex f + r) ∧ f (rotationIndex f + r) < (n : ℤ) + 1 := by
  have hr := r.isLt
  refine ⟨(apply_rotationIndex_nonneg f).trans (f.monotone (by omega)), ?_⟩
  have key := map_add_mul_mk f (rotationIndex f - 1) 1
  have : f (rotationIndex f + r) ≤ f (rotationIndex f - 1 + 1 * ((m : ℤ) + 1)) :=
    f.monotone (by omega)
  have := apply_rotationIndex_sub_one_neg f
  omega

/-- The morphism $`r \mapsto f (j + r)` of $`\Delta`, where $`j` is the rotation index of {lean}`f`.
-/
def simplexPart (f : mk m ⟶ mk n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun r := ⟨(f (rotationIndex f + r)).toNat, by
        have := apply_rotationIndex_add_mem f r
        omega⟩
      monotone' r s h := by
        rw [Fin.mk_le_mk]
        have : f (rotationIndex f + r) ≤ f (rotationIndex f + s) :=
          f.monotone (by have := Fin.le_def.1 h; omega)
        omega }

private lemma simplexPart_apply (f : mk m ⟶ mk n) (r : Fin (m + 1)) :
    ((simplexPart f).toOrderHom r : ℕ) = (f (rotationIndex f + r)).toNat :=
  rfl

lemma coe_simplexPart_apply (f : mk m ⟶ mk n) (r : Fin (m + 1)) :
    (((simplexPart f).toOrderHom r : ℕ) : ℤ) = f (rotationIndex f + r) := by
  have := apply_rotationIndex_add_mem f r
  rw [simplexPart_apply]
  omega

/-- A morphism $`\varphi : [m] \longrightarrow [n]` of $`\Delta`, as a morphism
$`[m] \longrightarrow [n]` of $`\Lambda_{\infty}`: this is {lean}`fromSimplex.map φ`, with source
and target written {lean}`mk m` and {lean}`mk n`. -/
def ofSimplex (φ : ⦋m⦌ ⟶ ⦋n⦌) : mk m ⟶ mk n :=
  fromSimplex.map φ

lemma ofSimplex_eq (φ : ⦋m⦌ ⟶ ⦋n⦌) : ofSimplex φ = fromSimplex.map φ :=
  (rfl)

@[simp]
lemma ofSimplex_id (m : ℕ) : ofSimplex (𝟙 ⦋m⦌) = 𝟙 (mk m) :=
  fromSimplex.map_id _

@[simp]
lemma ofSimplex_comp {l : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    ofSimplex (φ ≫ ψ) = ofSimplex φ ≫ ofSimplex ψ :=
  fromSimplex.map_comp _ _

@[simp]
lemma ofSimplex_apply (φ : ⦋m⦌ ⟶ ⦋n⦌) (r : Fin (m + 1)) :
    ofSimplex φ r = ((φ.toOrderHom r : ℕ) : ℤ) :=
  fromSimplex_map_apply φ r

lemma ofSimplex_apply_of_le (φ : ⦋m⦌ ⟶ ⦋n⦌) {r : ℕ} (hr : r ≤ m) :
    ofSimplex φ r = ((φ.toOrderHom ⟨r, Nat.lt_add_one_of_le hr⟩ : ℕ) : ℤ) :=
  ofSimplex_apply φ ⟨r, _⟩

@[simp]
lemma ofSimplex_apply_zero (φ : ⦋m⦌ ⟶ ⦋n⦌) : ofSimplex φ 0 = ((φ.toOrderHom 0 : ℕ) : ℤ) :=
  ofSimplex_apply_of_le φ (Nat.zero_le m)

/-- *Factorisation in $`\Lambda_{\infty}`.* $`f = \tau_m^j \gg \varphi` with $`j` the rotation index
and $`\varphi` the simplicial part of {lean}`f`. -/
lemma τZPow_comp_ofSimplex_simplexPart (f : mk m ⟶ mk n) :
    τZPow m (rotationIndex f) ≫ ofSimplex (simplexPart f) = f := by
  -- Both sides agree after precomposing with `τ_m ^ (-j)`, by their values at `0, …, m`.
  suffices h : ofSimplex (simplexPart f) = τZPow m (-rotationIndex f) ≫ f by
    rw [h, ← Category.assoc, ← τZPow_add, add_neg_cancel, τZPow_zero, Category.id_comp]
  refine hom_ext_of_le fun r hr ↦ ?_
  dsimp only at hr
  rw [ofSimplex_apply_of_le _ hr, coe_simplexPart_apply, comp_apply, τZPow_apply]
  congr 1
  push_cast
  ring

/-- *Uniqueness of the factorisation in $`\Lambda_{\infty}`*, for the rotation index. -/
@[simp]
lemma rotationIndex_τZPow_comp (j : ℤ) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    rotationIndex (τZPow m j ≫ ofSimplex φ) = j := by
  -- `τZPow m j ≫ ofSimplex φ` sends `j` to `φ 0 ≥ 0`, and `j - 1` to `-1`, which is `m` shifted
  -- one period back, so to `φ m - (n + 1) < 0`.
  have hshift : ofSimplex φ (-1) = ofSimplex φ m - ((n : ℤ) + 1) := by
    have := map_add_mul_mk (ofSimplex φ) m (-1)
    rw [show (m : ℤ) + -1 * ((m : ℤ) + 1) = -1 by ring] at this
    linarith
  have hlast : (φ.toOrderHom ⟨m, Nat.lt_add_one m⟩ : ℕ) < n + 1 :=
    (φ.toOrderHom ⟨m, Nat.lt_add_one m⟩).isLt
  rw [rotationIndex_eq_iff]
  simp [τZPow_apply, hshift, ofSimplex_apply_of_le φ le_rfl]
  omega

/-- *Uniqueness of the factorisation in $`\Lambda_{\infty}`*, for the simplicial part. -/
@[simp]
lemma simplexPart_τZPow_comp (j : ℤ) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    simplexPart (τZPow m j ≫ ofSimplex φ) = φ := by
  ext r : 3
  have h := coe_simplexPart_apply (τZPow m j ≫ ofSimplex φ) r
  rw [rotationIndex_τZPow_comp, comp_apply, τZPow_apply, add_sub_cancel_left,
    ofSimplex_apply] at h
  exact Fin.ext (by exact_mod_cast h)

/-- *Unique factorisation in $`\Lambda_{\infty}`.*
$`\Lambda_{\infty}([m], [n]) \simeq \mathbb{Z} \times \Delta([m], [n])`: every morphism is uniquely
$`\tau_m^j \gg \varphi` with $`j : \mathbb{Z}` and $`\varphi` a morphism of $`\Delta`. -/
def homEquiv (m n : ℕ) : (mk m ⟶ mk n) ≃ ℤ × (⦋m⦌ ⟶ ⦋n⦌) where
  toFun f := (rotationIndex f, simplexPart f)
  invFun p := τZPow m p.1 ≫ ofSimplex p.2
  left_inv f := τZPow_comp_ofSimplex_simplexPart f
  right_inv p := Prod.ext (rotationIndex_τZPow_comp p.1 p.2) (simplexPart_τZPow_comp p.1 p.2)

@[simp]
lemma homEquiv_apply (f : mk m ⟶ mk n) : homEquiv m n f = (rotationIndex f, simplexPart f) :=
  (rfl)

@[simp]
lemma homEquiv_symm_apply (p : ℤ × (⦋m⦌ ⟶ ⦋n⦌)) :
    (homEquiv m n).symm p = τZPow m p.1 ≫ ofSimplex p.2 :=
  (rfl)

/-- Translating the target of {lean}`f` by $`q(n + 1)` lowers its rotation index by $`q(m + 1)` and
leaves its simplicial part unchanged. -/
lemma homEquiv_of_homRel {f g : mk m ⟶ mk n} (q : ℤ) (h : ∀ x, g x = f x + q * ((n : ℤ) + 1)) :
    homEquiv m n g = (rotationIndex f - q * ((m : ℤ) + 1), simplexPart f) := by
  have hg : g = τZPow m (rotationIndex f - q * ((m : ℤ) + 1)) ≫ ofSimplex (simplexPart f) := by
    rw [sub_eq_neg_add, τZPow_add, Category.assoc, τZPow_comp_ofSimplex_simplexPart]
    ext x
    rw [h, comp_apply, τZPow_apply, sub_neg_eq_add]
    exact (map_add_mul_mk f x q).symm
  rw [hg, homEquiv_apply, rotationIndex_τZPow_comp, simplexPart_τZPow_comp]

end ParacyclicCategory

namespace CyclicCategory

open ParacyclicCategory (rotationIndex simplexPart τZPow)

variable {m n : ℕ}

/-- A morphism $`\varphi : [m] \longrightarrow [n]` of $`\Delta`, as a morphism
$`[m] \longrightarrow [n]` of $`\Lambda`: this is {lean}`fromSimplex.map φ`, with source and target
written {lean}`mk m` and {lean}`mk n`. -/
def ofSimplex (φ : ⦋m⦌ ⟶ ⦋n⦌) : mk m ⟶ mk n :=
  fromSimplex.map φ

lemma ofSimplex_eq (φ : ⦋m⦌ ⟶ ⦋n⦌) : ofSimplex φ = fromSimplex.map φ :=
  (rfl)

@[simp]
lemma ofSimplex_id (m : ℕ) : ofSimplex (𝟙 ⦋m⦌) = 𝟙 (mk m) :=
  fromSimplex.map_id _

@[simp]
lemma ofSimplex_comp {l : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    ofSimplex (φ ≫ ψ) = ofSimplex φ ≫ ofSimplex ψ :=
  fromSimplex.map_comp _ _

@[simp]
lemma _root_.TauCeti.ParacyclicCategory.toCyclic_map_ofSimplex (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    ParacyclicCategory.toCyclic.map (ParacyclicCategory.ofSimplex φ) = ofSimplex φ :=
  (rfl)

/-- The factorisation of $`f : [m] \longrightarrow [n]` in $`\Lambda`: the factorisation in
$`\Lambda_{\infty}` of a lift of {lean}`f`, with the rotation index reduced modulo $`m + 1`. It does
not depend on the lift ({forward}`TauCeti.CyclicCategory.factorization_toCyclic_map`). -/
private noncomputable def factorization (f : mk m ⟶ mk n) : ZMod (m + 1) × (⦋m⦌ ⟶ ⦋n⦌) :=
  let f' : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n :=
    ParacyclicCategory.toCyclic.preimage f
  ((rotationIndex f' : ZMod (m + 1)), simplexPart f')

/-- On the image of {lean}`f` of $`\Lambda_{\infty}`, {name}`factorization` is the factorisation of
{lean}`f` in $`\Lambda_{\infty}`, with the rotation index reduced modulo $`m + 1`. -/
private lemma factorization_toCyclic_map
    (f : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n) :
    factorization (ParacyclicCategory.toCyclic.map f) =
      ((rotationIndex f : ZMod (m + 1)), simplexPart f) := by
  have h := ParacyclicCategory.toCyclic.map_preimage (X := ParacyclicCategory.mk m)
    (Y := ParacyclicCategory.mk n) (ParacyclicCategory.toCyclic.map f)
  obtain ⟨q, hq⟩ := (ParacyclicCategory.toCyclic_map_eq_iff _ _).1 h
  have := ParacyclicCategory.homEquiv_of_homRel q hq
  rw [ParacyclicCategory.homEquiv_apply, Prod.mk.injEq] at this
  simp only [factorization, this.1, this.2, Prod.mk.injEq, and_true]
  have h0 : ((m : ZMod (m + 1)) + 1) = 0 := by exact_mod_cast ZMod.natCast_self (m + 1)
  push_cast
  rw [h0, mul_zero, sub_zero]

/-- The image in $`\Lambda` of $`\tau_m^j \gg \varphi` is $`\tau_m^{j \bmod (m + 1)} \gg \varphi`.
-/
private lemma toCyclic_map_τZPow_comp (j : ℤ) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    ParacyclicCategory.toCyclic.map (τZPow m j ≫ ParacyclicCategory.ofSimplex φ) =
      τZModPow m j ≫ ofSimplex φ := by
  rw [Functor.map_comp, ParacyclicCategory.toCyclic_map_τZPow,
    ParacyclicCategory.toCyclic_map_ofSimplex]
  -- The two sides differ only in the implicit objects of `≫`: `toCyclic.obj (mk m)` on the left
  -- and `CyclicCategory.mk m` on the right, equal by unfolding `CyclicCategory.mk`.
  rfl

/-- *Unique factorisation in $`\Lambda`.*
$`\Lambda([m], [n]) \simeq \mathbb{Z}/(m + 1) \times \Delta([m], [n])`: every morphism is uniquely
$`\tau_m^k \gg \varphi` with $`k : \mathbb{Z}/(m + 1)` and $`\varphi` a morphism of $`\Delta`. -/
noncomputable def homEquiv (m n : ℕ) : (mk m ⟶ mk n) ≃ ZMod (m + 1) × (⦋m⦌ ⟶ ⦋n⦌) where
  toFun := factorization
  invFun p := τZModPow m p.1 ≫ ofSimplex p.2
  left_inv f := by
    obtain ⟨f', rfl⟩ := ParacyclicCategory.toCyclic.map_surjective f
    rw [factorization_toCyclic_map]
    exact (toCyclic_map_τZPow_comp _ _).symm.trans
      (congrArg _ (ParacyclicCategory.τZPow_comp_ofSimplex_simplexPart f'))
  right_inv := by
    rintro ⟨k, φ⟩
    dsimp only
    have hk : ((k.val : ℤ) : ZMod (m + 1)) = k := by simp
    rw [← hk, ← toCyclic_map_τZPow_comp, factorization_toCyclic_map,
      ParacyclicCategory.rotationIndex_τZPow_comp, ParacyclicCategory.simplexPart_τZPow_comp]

@[simp]
lemma homEquiv_symm_apply (p : ZMod (m + 1) × (⦋m⦌ ⟶ ⦋n⦌)) :
    (homEquiv m n).symm p = τZModPow m p.1 ≫ ofSimplex p.2 :=
  (rfl)

/-- The factorisation of $`\tau_m^k \gg \varphi` in $`\Lambda` is $`(k, \varphi)`. -/
@[simp]
lemma homEquiv_τZModPow_comp (k : ZMod (m + 1)) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    homEquiv m n (τZModPow m k ≫ ofSimplex φ) = (k, φ) :=
  (homEquiv m n).apply_symm_apply (k, φ)

/-- On the image of $`f : [m] \longrightarrow [n]` of $`\Lambda_{\infty}`, the factorisation in
$`\Lambda` is that of {lean}`f`, with the rotation index reduced modulo $`m + 1`. -/
@[simp]
lemma homEquiv_toCyclic_map (f : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n) :
    homEquiv m n (ParacyclicCategory.toCyclic.map f) =
      ((rotationIndex f : ZMod (m + 1)), simplexPart f) :=
  factorization_toCyclic_map f

/-- *Every morphism of $`\Lambda` is uniquely a cyclic automorphism followed by a morphism of
$`\Delta`.* -/
lemma existsUnique_factorization (f : mk m ⟶ mk n) :
    ∃! p : ZMod (m + 1) × (⦋m⦌ ⟶ ⦋n⦌), τZModPow m p.1 ≫ ofSimplex p.2 = f :=
  (homEquiv m n).symm.bijective.existsUnique f

end CyclicCategory

end TauCeti
