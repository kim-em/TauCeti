/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.GroupTheory.Perm.Basic
public import TauCeti.LinearAlgebra.Alternating.Uncurry.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Alternatization and interior products

For a continuous linear map $`f : E \to_L[\Bbbk] E [\Lambda^{\mathrm{Fin}(n + 1)}] \to_L[\Bbbk] F`
and a vector $`y`, the two ways of combining the alternatization
{name}`ContinuousAlternatingMap.alternatizeUncurryFin` with the interior product $`\iota_y` =
{name}`ContinuousAlternatingMap.curryLeft` applied to $`y` add up to evaluation at $`y`:

$`\operatorname{alternatizeUncurryFin}(\iota_y \circ f) + \iota_y(\operatorname{alternatizeUncurryFin}(f)) = f(y)`.

Applied to the derivative $`f = D\omega(x)` of a differential form, this is the pointwise form of
Cartan's formula $`d \iota_y + \iota_y d = L_y` for the constant vector field $`y`. It is the
algebraic identity behind the homotopy formula of the Poincaré lemma.

Up to the factor $`n!`, $`\operatorname{alternatizeUncurryFin}(f)` is also the signed sum over all
permutations of the uncurried map $`v \mapsto f(v(0))(\operatorname{Fin.tail}(v))`. This expresses
it as an alternatization and lets it be combined with other permutation sums, such as those
defining wedge products.

## Main declarations

* {forward}`ContinuousAlternatingMap.alternatizeUncurryFin_neg`,
  {forward}`ContinuousAlternatingMap.alternatizeUncurryFin_sub`: alternatization commutes with
  negation and subtraction, complementing Mathlib's
  {name (scope := "Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin")}`ContinuousAlternatingMap.alternatizeUncurryFin_add`.
* {forward}`ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp_add_curryLeft`: the
  identity above.
* {forward}`ContinuousAlternatingMap.sum_neg_one_pow_smul_sum_removeNth_eq_zero_of_symmetric`: twice
  alternating a symmetric bilinear form times an alternating map gives zero, written as an
  explicit double sum.
* {forward}`ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp`: alternating contractions
  with $`A v` gives the derivative at the identity, in the direction $`A`, of pullback of
  alternating maps, over any nontrivially normed field.
* {forward}`ContinuousAlternatingMap.sum_neg_one_pow_smul_apply_vecCons_removeNth`: the same
  identity evaluated on a family of vectors.
* {forward}`ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousLinearMap`: alternatization
  commutes with pullback along a continuous linear map.
* {forward}`ContinuousAlternatingMap.alternatizeUncurryFin_fderivCompContinuousLinearMap_comp_apply`:
  the alternation of the derivative of pullback composed with a bilinear map $`h` only sees the
  antisymmetric part of $`h`.
* {forward}`ContinuousAlternatingMap.sub_compContinuousLinearMap_id_sub_smulRight`: for
  $`P = id - l \otimes e`, $`f - f \circ P = l \land ((\iota_e f) \circ P)`.
* {forward}`ContinuousAlternatingMap.factorial_smul_alternatizeUncurryFin_apply`: the
  permutation-sum formula.
* {forward}`ContinuousAlternatingMap.alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum`: the
  same formula normalized by $`n!`, in characteristic zero.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ}

namespace ContinuousAlternatingMap

/-- Alternatization commutes with negation. -/
@[simp]
theorem alternatizeUncurryFin_neg (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    alternatizeUncurryFin (-f) = -alternatizeUncurryFin f :=
  map_neg (alternatizeUncurryFinCLM 𝕜 E F) f

/-- Alternatization commutes with subtraction. -/
@[simp]
theorem alternatizeUncurryFin_sub (f g : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    alternatizeUncurryFin (f - g) = alternatizeUncurryFin f - alternatizeUncurryFin g :=
  map_sub (alternatizeUncurryFinCLM 𝕜 E F) f g

/-- *Twice alternating a symmetric bilinear form gives zero.* Let {lean}`B` be a symmetric bilinear
form and {lean}`c` an alternating map of {lean}`n` vectors. Remove an entry $`v_j` from {lean}`v`,
leaving $`w`, and then an entry $`w_i` from $`w`. The sum over all $`j` and $`i` of
$`B(v_j, w_i) \cdot c(\operatorname{removeNth}_i(w))`, with signs $`(-1)^j` and $`(-1)^i`, vanishes.
This is {name}`alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric` for the symmetric
bilinear map $`(a, b) \mapsto B a b \cdot c`, written out as a sum. -/
theorem sum_neg_one_pow_smul_sum_removeNth_eq_zero_of_symmetric {B : E →L[𝕜] E →L[𝕜] 𝕜}
    (hB : ∀ a b, B a b = B b a) (c : E [⋀^Fin n]→L[𝕜] F) (v : Fin (n + 2) → E) :
    ∑ j : Fin (n + 2), (-1 : 𝕜) ^ (j : ℕ) • ∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) •
      (B (v j) (j.removeNth v i) • c (i.removeNth (j.removeNth v))) = 0 := by
  have h := congrArg (fun A ↦ A v)
    (alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      (f := ContinuousLinearMap.compL 𝕜 E 𝕜 _ ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c) ∘L B)
      fun a b ↦ by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, hB])
  simp only [zero_apply, alternatizeUncurryFin_apply, ContinuousLinearMap.comp_apply,
    alternatizeUncurryFinCLM_apply, smul_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at h
  simpa only [← Int.cast_smul_eq_zsmul 𝕜, Int.cast_pow, Int.cast_neg, Int.cast_one] using h

/-- Alternatizing the interior product with {lean}`y` of a family of forms, plus the interior
product with {lean}`y` of its alternatization, is evaluation of the family at {lean}`y`. This is the
pointwise constant-coefficient case of Cartan's formula $`d \iota_y + \iota_y d = L_y`. -/
theorem alternatizeUncurryFin_curryLeft_comp_add_curryLeft
    (f : E →L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] F) (y : E) :
    alternatizeUncurryFin (curryLeftFlipL y ∘L f) + (alternatizeUncurryFin f).curryLeft y =
      f y := by
  ext v
  have hremove (i : Fin (n + 1)) :
      Fin.removeNth i.succ (Matrix.vecCons y v) = Matrix.vecCons y (Fin.removeNth i v) := by
    funext j
    rw [Fin.removeNth_apply, Matrix.vecCons, Matrix.vecCons, ← Fin.cons_comp_succ_succAbove y v i,
      Function.comp_apply]
  rw [add_apply, curryLeft_apply_apply, alternatizeUncurryFin_apply, alternatizeUncurryFin_apply,
    Fin.sum_univ_succ (n := n + 1)]
  simp [hremove, pow_succ]

/-- Alternatization commutes with pullback along a continuous linear map {lean}`L`: pulling back the
alternatization of {lean}`f` is alternatizing {lean}`f` with its argument and its values pulled
back. Applied to the derivative of a differential form, this is the pointwise linear case of the
naturality of the exterior derivative. -/
theorem alternatizeUncurryFin_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) (L : E' →L[𝕜] E) :
    (alternatizeUncurryFin f).compContinuousLinearMap L =
      alternatizeUncurryFin (compContinuousLinearMapCLM L ∘L f ∘L L) := by
  ext v
  simp +unfoldPartialApp [alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]

/-- Up to the factor $`n!`, the alternatization of a linear family of {lean}`n`-forms is the signed
sum over all permutations of the uncurried map: the entry moved to the first slot is fed to
{lean}`f`, and the remaining entries to the resulting form. -/
theorem factorial_smul_alternatizeUncurryFin_apply (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F)
    (v : Fin (n + 1) → E) :
    n.factorial • alternatizeUncurryFin f v =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        Equiv.Perm.sign σ • f (v (σ 0)) (fun i => v (σ i.succ)) := by
  -- Expand the signed sum along the entry moved to the first slot; each inner sum over
  -- rearrangements of the remaining entries contributes `n!` copies of the same term.
  have h := TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth
    (fun u => f (u 0) (fun i => u i.succ)) v
  have hperm (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
      f (v j) (fun i => j.removeNth v (τ i)) = Equiv.Perm.sign τ • f (v j) (j.removeNth v) := by
    simpa [Function.comp_def] using (f (v j)).toAlternatingMap.map_perm (j.removeNth v) τ
  simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, hperm, smul_smul,
    Int.units_mul_self, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at h
  rw [h, alternatizeUncurryFin_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

/-- In characteristic zero, the alternatization of a linear family of {lean}`n`-forms is the signed
sum over all permutations of the uncurried map, normalized by $`n!`. -/
theorem alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum [CharZero 𝕜]
    (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) (v : Fin (n + 1) → E) :
    alternatizeUncurryFin f v = (n.factorial : 𝕜)⁻¹ •
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        Equiv.Perm.sign σ • f (v (σ 0)) (fun i => v (σ i.succ)) := by
  rw [← factorial_smul_alternatizeUncurryFin_apply, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul]

/-- The alternation of $`D \circ h`, for $`D` the derivative of $`L \mapsto f \circ L` at
{lean}`g` and {lean}`h` a bilinear map, only sees the antisymmetric part $`h(a, b) - h(b, a)` of
{lean}`h`. This complements Mathlib's
{name}`alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero` for symmetric {lean}`h`. -/
theorem alternatizeUncurryFin_fderivCompContinuousLinearMap_comp_apply {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (f : F [⋀^Fin (n + 1)]→L[𝕜] G) (g : E →L[𝕜] F)
    (h : E →L[𝕜] E →L[𝕜] F) (v : Fin (n + 2) → E) :
    alternatizeUncurryFin (f.fderivCompContinuousLinearMap g ∘L h) v =
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
        f (Matrix.vecCons (h (v i.castSucc) (v j.succ) - h (v j.succ) (v i.castSucc))
          (g ∘ j.removeNth (i.castSucc.removeNth v))) := by
  rw [fderivCompContinuousLinearMap_eq_alternatizeUncurryFin, ContinuousLinearMap.comp_assoc,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [map_vecCons_sub]

open ContinuousLinearMap in
/-- The alternation of $`D \circ N`, for $`D` the derivative of $`L \mapsto \omega \circ L` at the
identity and {lean}`N` the Nijenhuis-type tensor
{lean}`∀ v w, N v w = A (J v) w + A v (J w) - A (J w) v - A w (J v)`, is twice the alternation of
$`D \circ S` for $`S(v) = A(J(v)) + A(v) \circ J`; this involves only the families
$`v \mapsto D(A(J(v)))` and $`v \mapsto D(A(v) \circ J)`. -/
theorem alternatizeUncurryFin_fderivCompContinuousLinearMap_comp_eq
    {J : E →L[𝕜] E} (ω : E [⋀^Fin n]→L[𝕜] F) {A N : E →L[𝕜] E →L[𝕜] E}
    (hN : ∀ v w, N v w = A (J v) w + A v (J w) - A (J w) v - A w (J v)) :
    alternatizeUncurryFin (ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L N) =
      alternatizeUncurryFin ((ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L A) ∘L J) +
        alternatizeUncurryFin (ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L
          ((compL 𝕜 E E E).flip J ∘L A)) +
      (alternatizeUncurryFin ((ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L A) ∘L J) +
        alternatizeUncurryFin (ω.fderivCompContinuousLinearMap (.id 𝕜 E) ∘L
          ((compL 𝕜 E E E).flip J ∘L A))) := by
  set D := ω.fderivCompContinuousLinearMap (.id 𝕜 E)
  set S := A ∘L J + (compL 𝕜 E E E).flip J ∘L A
  -- The alternation of `D ∘ h` vanishes for the symmetric bilinear map `h v w = S v w + S w v`.
  have hsymm : alternatizeUncurryFin (D ∘L (S + S.flip)) = 0 :=
    alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero ω _ fun v w ↦ by
      simp only [_root_.add_apply, flip_apply, add_comm]
  have hNS : N = S - S.flip := by
    ext v w
    simp [S, hN, sub_sub]
  have hS : alternatizeUncurryFin (D ∘L S) =
      alternatizeUncurryFin ((D ∘L A) ∘L J) +
        alternatizeUncurryFin (D ∘L ((compL 𝕜 E E E).flip J ∘L A)) := by
    rw [← alternatizeUncurryFin_add]
    congr 1
    ext v
    simp [S]
  rw [comp_add, alternatizeUncurryFin_add] at hsymm
  rw [hNS, comp_sub, alternatizeUncurryFin_sub, eq_neg_of_add_eq_zero_right hsymm, sub_neg_eq_add,
    hS]

open Finset in
/-- *Splitting off one direction.* Let $`P = id - l \otimes e` be the linear map
$`v \mapsto v - l v \cdot e`. For a continuous alternating map {lean}`f` of $`n + 1` vectors,
$`f - f \circ P` is the wedge $`l \land ((\iota_e f) \circ P)`, the alternatization of
$`v \mapsto l v \cdot (\iota_e f) \circ P`. When {lean}`l e = 1`, $`P` is the projection onto
$`\ker l` along {lean}`e`, so this writes {lean}`f` as its pullback by that projection plus a form
divisible by {lean}`l`. -/
theorem sub_compContinuousLinearMap_id_sub_smulRight (f : E [⋀^Fin (n + 1)]→L[𝕜] F)
    (l : StrongDual 𝕜 E) (e : E) :
    f - f.compContinuousLinearMap (.id 𝕜 E - l.smulRight e) =
      alternatizeUncurryFin (l.smulRight
        ((f.curryLeft e).compContinuousLinearMap (.id 𝕜 E - l.smulRight e))) := by
  set P := ContinuousLinearMap.id 𝕜 E - l.smulRight e
  ext v
  -- Expand `f v = f (P ∘ v + h)`, `h i = l (v i) • e`, multilinearly around `P ∘ v`.
  have hexp : f ((P ∘ v) + fun i ↦ l (v i) • e) = f (P ∘ v) +
      ∑ i, f (Function.update (P ∘ v) i (l (v i) • e)) +
      ∑ s with 2 ≤ #s, f (s.piecewise (fun i ↦ l (v i) • e) (P ∘ v)) := by
    have h := f.toMultilinearMap.map_add_eq_map_add_linearDeriv_add (P ∘ v) fun i ↦ l (v i) • e
    rw [MultilinearMap.linearDeriv_apply] at h
    exact h
  have hv : (P ∘ v) + (fun i ↦ l (v i) • e) = v := by
    funext i
    simp [P]
  -- The terms with at least two copies of `e` vanish.
  have hzero : ∀ s ∈ univ.filter (2 ≤ #·),
      f (s.piecewise (fun i ↦ l (v i) • e) (P ∘ v)) = 0 := by
    intro s hs
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (mem_filter.1 hs).2
    have hpw : s.piecewise (fun i ↦ l (v i) • e) (P ∘ v) =
        s.piecewise (fun i ↦ l (v i) • s.piecewise (fun _ ↦ e) (P ∘ v) i)
          (s.piecewise (fun _ ↦ e) (P ∘ v)) := by
      funext m
      by_cases hm : m ∈ s <;> simp [hm]
    rw [hpw, f.map_piecewise_smul, f.map_eq_zero_of_eq _ (by simp [hi, hj]) hij, smul_zero]
  rw [hv, sum_eq_zero hzero, add_zero] at hexp
  rw [sub_apply, hexp, compContinuousLinearMap_apply, add_sub_cancel_left,
    alternatizeUncurryFin_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  -- The `i`-th term moves `e` to the front at the cost of the sign `(-1) ^ i`.
  rw [← Fin.insertNth_removeNth, map_insertNth]
  congr 1
  rw [ContinuousLinearMap.smulRight_apply, smul_apply, compContinuousLinearMap_apply,
    curryLeft_apply_apply, ← f.vecCons_smul]
  -- `Fin.removeNth i (P ∘ v)` and `P ∘ Fin.removeNth i v` are both `P ∘ v ∘ i.succAbove`.
  rfl

/-- Alternating the contractions $`v \mapsto \iota_{A v} \omega` gives the derivation of {lean}`A`
on {lean}`ω`: the derivative at the identity, in the direction {lean}`A`, of pullback of alternating
maps. -/
theorem alternatizeUncurryFin_curryLeft_comp (ω : E [⋀^Fin (n + 1)]→L[𝕜] F) (A : E →L[𝕜] E) :
    alternatizeUncurryFin (ω.curryLeft ∘L A) = ω.fderivCompContinuousLinearMap (.id 𝕜 E) A := by
  ext v
  have h := congrArg (fun f ↦ f v) (AlternatingMap.alternatizeUncurryFin_curryLeft_comp
    ω.toAlternatingMap A.toLinearMap)
  simp only [AlternatingMap.alternatizeUncurryFin_apply, LinearMap.alternatingDerivation_apply] at h
  rw [alternatizeUncurryFin_apply, fderivCompContinuousLinearMap_apply]
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ congrArg ω (funext fun j ↦ ?_))
  simpa using (Function.apply_update (fun j (L : E →L[𝕜] E) ↦ L (v j))
    (fun _ ↦ ContinuousLinearMap.id 𝕜 E) i A j).symm

/-- The alternating sum of the contractions $`\omega(A v_i, v_0, \ldots, \hat{v}_i, \ldots, v_n)` is
the derivation of {lean}`A` on {lean}`ω` evaluated at {lean}`v`, the sum of the values of {lean}`ω`
with {lean}`A` applied to one argument at a time: {name}`alternatizeUncurryFin_curryLeft_comp`
evaluated at {lean}`v`. -/
theorem sum_neg_one_pow_smul_apply_vecCons_removeNth (ω : E [⋀^Fin (n + 1)]→L[𝕜] F)
    (A : E →L[𝕜] E) (v : Fin (n + 1) → E) :
    ∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) • ω (Matrix.vecCons (A (v i)) (i.removeNth v)) =
      ∑ i, ω (Function.update v i (A (v i))) := by
  have h := congrArg (fun f ↦ f v) (AlternatingMap.alternatizeUncurryFin_curryLeft_comp
    ω.toAlternatingMap A.toLinearMap)
  simp only [AlternatingMap.alternatizeUncurryFin_apply, LinearMap.alternatingDerivation_apply,
    LinearMap.comp_apply, AlternatingMap.curryLeft_apply_apply] at h
  simpa [← Int.cast_smul_eq_zsmul 𝕜] using h

end ContinuousAlternatingMap
