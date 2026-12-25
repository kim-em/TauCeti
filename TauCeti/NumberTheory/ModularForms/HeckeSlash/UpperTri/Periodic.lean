/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Data.ZMod.FinEquiv
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Sum
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper-triangular Hecke slash sum under $`T`-invariance

The classical upper-triangular Hecke sum
$`\operatorname{heckeSlashUpperTri}(k, p, f) = \sum_{b < p} f \mid[k] \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`
preserves invariance under the translation matrix {forward_lean}`T = !![1, 1; 0, 1]`.

Right multiplication of the representative {forward_lean}`!![1, b; 0, p]` by $`T` produces
{forward_lean}`!![1, b + 1; 0, p]`. For $`b < p - 1`, this is the $`(b + 1)`-st representative; for
$`b = p - 1`, it factors as $`T \cdot \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}`. When $`f` is
$`T`-slash invariant ($`f \mid[k] T = f`), the $`T` factor on the boundary term is absorbed, so
slashing the whole sum by $`T` cyclically permutes the summands via {forward_lean}`finRotate p` and
recovers {forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri k p f`.

Pointwise on $`\mathbb{H}`, $`f \mid[k] T = f` is the 1-periodicity $`f(\tau + 1) = f(\tau)`, so the
upper-triangular sum sends 1-periodic functions to 1-periodic functions.

The same absorption proves a second statement about a $`T`-invariant $`f`: the sum commutes with the
slash by $`\operatorname{scaleRep}(d) = \operatorname{diag}(d, 1)` for $`d` coprime to $`p`. The two
slashes do *not* commute termwise —
$`\operatorname{diag}(d, 1) \cdot \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}` is
$`\begin{pmatrix} 1 & d b \\ 0 & p \end{pmatrix} \cdot \operatorname{diag}(d, 1)`, whose upper entry
$`d b` leaves the range $`b < p` — but writing $`d b = q p + r` puts the excess into a shift $`T^q`,
which the invariance absorbs, and coprimality makes $`b \mapsto r` a permutation of
{forward_lean}`Fin p`, so the sum is merely reindexed. This is the level-raising half of
$`T_p \circ V_d = V_d \circ T_p`
({Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy`).

## Main results

* {forward}`HeckeRing.GL2.upperTriRep_mul_mapGL_T_of_lt`: for
  {forward_lean (ns := HeckeRing.GL2)}`(b : Fin p).val + 1 < p`,
  $`\operatorname{upperTriRep}(p, b) \cdot \operatorname{mapGL}(\mathbb{Q}, T) = \operatorname{upperTriRep}(p, b + 1)`.
* {forward}`HeckeRing.GL2.upperTriRep_last_mul_mapGL_T`: for
  {forward_lean (ns := HeckeRing.GL2)}`(b : Fin p).val + 1 = p`,
  $`\operatorname{upperTriRep}(p, b) \cdot \operatorname{mapGL}(\mathbb{Q}, T) = \operatorname{mapGL}(\mathbb{Q}, T) \cdot \operatorname{upperTriRep}(p, 0)`.
* {forward}`HeckeRing.GL2.heckeSlashUpperTri_slash_T`: if
  $`f \mid[k] \operatorname{mapGL}(\mathbb{Q}, T) = f`, then
  $`\operatorname{heckeSlashUpperTri}(k, p, f) \mid[k] \operatorname{mapGL}(\mathbb{Q}, T) = \operatorname{heckeSlashUpperTri}(k, p, f)`.
* {forward}`HeckeRing.GL2.heckeSlashUpperTri_shift_one`: if
  $`f((1 : \mathbb{R}) +_{v} \tau) = f(\tau)` for all $`\tau`, then
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri k p f ((1 : ℝ) +ᵥ τ) = heckeSlashUpperTri k p f τ`.
* {forward}`HeckeRing.GL2.heckeSlashUpperTri_slash_scaleRep_comm`: if
  $`f \mid[k] \operatorname{mapGL}(\mathbb{Q}, T) = f` and $`d` is coprime to $`p`, then
  $`\operatorname{heckeSlashUpperTri}(k, p, f \mid[k] \operatorname{scaleRep}(d))` equals
  $`\operatorname{heckeSlashUpperTri}(k, p, f) \mid[k] \operatorname{scaleRep}(d)`.

## Provenance

{forward (full := HeckeRing.GL2.heckeSlashUpperTri_slash_scaleRep_comm)}`heckeSlashUpperTri_slash_scaleRep_comm`
and its helpers adapt the reindexing step of the level-raising comparison in the AINTLIB
[LeanModularForms](https://github.com/CBirkbeck/AINTLIB) project, file
[LeanModularForms/HeckeRIngs/GL2/Newforms/LevelRaiseComm.lean][LevelRaiseComm], commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck, lines
66–190 (the source's reduction of the upper-triangular representatives modulo p, the source's lemma
multiplying the level-raising matrix by those representatives and the source's modular reindexing
lemma, feeding the source's level-raising theorem for the upper-triangular Hecke sum). No proof code
is transcribed: that development sums over {forward_lean}`Finset.range p` by {name}`Finset.sum_nbij`
and assumes $`p` prime, whereas the statement here indexes by {forward_lean}`Fin p` through an
explicit {name}`Equiv`, assumes only $`0 < p` with {forward_lean}`Nat.Coprime d p`, and is about a
bare function rather than a cusp form. Its consumer, and the provenance note for the level-raising
theorem itself, is
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4.

[LevelRaiseComm]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Newforms/LevelRaiseComm.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable (k : ℤ) (p : ℕ)

/-- For {lean}`b.val + 1 < p`, right multiplication of {lean}`upperTriRep p b` by $`T` shifts the
offset to $`b + 1`. -/
lemma upperTriRep_mul_mapGL_T_of_lt (b : Fin p) (hb : b.val + 1 < p) :
    upperTriRep p b * mapGL ℚ ModularGroup.T = upperTriRep p ⟨b.val + 1, hb⟩ := by
  apply Units.ext
  rw [Units.val_mul, coe_upperTriRep, coe_upperTriRep]
  ext ⟨_ | _ | _, _⟩ ⟨_ | _ | _, _⟩ <;> try contradiction
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm, mapGL_coe_matrix,
    ModularGroup.coe_T]

/-- For the last representative {lean}`b.val + 1 = p`, right multiplication by $`T` factors as
$`T \cdot \operatorname{upperTriRep}(p, 0)`. -/
lemma upperTriRep_last_mul_mapGL_T (b : Fin p) (hb : b.val + 1 = p) :
    upperTriRep p b * mapGL ℚ ModularGroup.T =
      mapGL ℚ ModularGroup.T * upperTriRep p ⟨0, b.pos⟩ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_upperTriRep, coe_upperTriRep]
  have hbp : (b : ℚ) + 1 = (p : ℚ) := by
    have : (b.val : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hb
    exact this
  ext ⟨_ | _ | _, _⟩ ⟨_ | _ | _, _⟩ <;> try contradiction
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_matrix, ModularGroup.coe_T]
  linarith

/-- Slashing by {lean}`upperTriRep (n + 1) b` followed by $`T` permutes the representative by
{lean}`finRotate (n + 1)` when {lean}`f` is $`T`-invariant. -/
private lemma slash_upperTriRep_mul_T (n : ℕ) (f : ℍ → ℂ)
    (hfT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) (b : Fin (n + 1)) :
    (f ∣[k] (upperTriRep (n + 1) b : GL (Fin 2) ℚ)) ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) =
      f ∣[k] (upperTriRep (n + 1) (finRotate (n + 1) b) : GL (Fin 2) ℚ) := by
  rw [← SlashAction.slash_mul]
  by_cases hb : b.val < n
  · rw [finRotate_of_lt hb, upperTriRep_mul_mapGL_T_of_lt (n + 1) b (Nat.succ_lt_succ hb)]
  · have hbn : b = ⟨n, Nat.lt_succ_self n⟩ := by ext; dsimp; omega
    rw [hbn, finRotate_last']
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val + 1 = n + 1 := rfl
    rw [upperTriRep_last_mul_mapGL_T (n + 1) _ hlast,
      SlashAction.slash_mul, hfT]

/-- *The upper-triangular Hecke slash sum preserves $`T`-invariance.* -/
theorem heckeSlashUpperTri_slash_T (f : ℍ → ℂ)
    (hfT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    heckeSlashUpperTri k p f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) =
      heckeSlashUpperTri k p f := by
  rcases p with _ | n
  · rw [heckeSlashUpperTri_def]
    simp [SlashAction.zero_slash]
  · rw [heckeSlashUpperTri_def, SlashAction.sum_slash]
    have hsum : (∑ b : Fin (n + 1),
        (f ∣[k] (upperTriRep (n + 1) b : GL (Fin 2) ℚ)) ∣[k]
          (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ)) =
        ∑ b : Fin (n + 1),
          f ∣[k] (upperTriRep (n + 1) (finRotate (n + 1) b) : GL (Fin 2) ℚ) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact slash_upperTriRep_mul_T k (n := n) f hfT b
    rw [hsum]
    exact Equiv.sum_comp (finRotate (n + 1)) (fun b ↦ f ∣[k] (upperTriRep (n + 1) b : GL (Fin 2) ℚ))

/-- *Pointwise 1-periodicity*: {name}`heckeSlashUpperTri` preserves translation invariance
$`f((1 : \mathbb{R}) +_{v} \tau) = f(\tau)`. -/
lemma heckeSlashUpperTri_shift_one (f : ℍ → ℂ) (hf : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) (τ : ℍ) :
    heckeSlashUpperTri k p f ((1 : ℝ) +ᵥ τ) = heckeSlashUpperTri k p f τ := by
  have hfT : f ∣[k] (mapGL ℚ (ModularGroup.T : SL(2, ℤ)) : GL (Fin 2) ℚ) = f := by
    ext x
    rw [ModularForm.rat_slash, map_mapGL, ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      ← _root_.ModularForm.SL_slash]
    have ht := TauCeti.ModularForm.slash_T_zpow_apply k 1 f x
    rw [zpow_one, Int.cast_one] at ht
    exact ht.trans (hf x)
  have hTinv := heckeSlashUpperTri_slash_T k p f hfT
  have hT_eval : (heckeSlashUpperTri k p f ∣[k]
      (mapGL ℚ (ModularGroup.T : SL(2, ℤ)) : GL (Fin 2) ℚ)) τ =
        heckeSlashUpperTri k p f ((1 : ℝ) +ᵥ τ) := by
    rw [ModularForm.rat_slash, map_mapGL, ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      ← _root_.ModularForm.SL_slash]
    have ht := TauCeti.ModularForm.slash_T_zpow_apply k 1 (heckeSlashUpperTri k p f) τ
    rw [zpow_one, Int.cast_one] at ht
    exact ht
  rw [← hT_eval, hTinv]

/-! ### The sum against $`\operatorname{diag}(d, 1)` -/

section Scale

variable {d : ℕ}

/-- *The commutation of $`\operatorname{scaleRep}(d) = \operatorname{diag}(d, 1)` past an
upper-triangular representative.* Both sides are $`\begin{pmatrix} d & d b \\ 0 & p \end{pmatrix}`:
on the right, $`d b = q p + r` is split so that the representative index {lean}`r` is again in
range, at the cost of the shift $`T^q`. -/
lemma scaleRep_mul_upperTriRep (hd : 0 < d) (b : Fin p) {q r : ℕ} (hr : r < p)
    (hqr : d * (b : ℕ) = q * p + r) :
    scaleRep d * upperTriRep p b =
      mapGL ℚ (ModularGroup.T ^ q) * (upperTriRep p ⟨r, hr⟩ * scaleRep d) := by
  have hmod : (d : ℚ) * ((b : ℕ) : ℚ) = (q : ℚ) * (p : ℚ) + (r : ℚ) := by exact_mod_cast hqr
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, coe_scaleRep d hd, coe_upperTriRep,
    coe_upperTriRep]
  ext i j
  -- three of the four entries close by `simp`; the bullet makes the surviving one explicit, so a
  -- change in the simp set fails here rather than silently redirecting `linarith`.
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linarith

/-- *The upper-triangular slash sum commutes with the slash by
$`\operatorname{scaleRep}(d) = \operatorname{diag}(d, 1)`*, for {lean}`d` coprime to {lean}`p` and
any $`T`-invariant function. This is the level-raising half of
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy")}`HeckeRing.GL2.heckeTCuspNat_levelRaise`,
stated before the normalising scalar of $`V_d` is introduced.

Invariance under $`T` alone is all the reindexing consumes: the shift it produces is $`T^q` for the
quotient $`q` of $`d b` by {lean}`p`, and those powers are derived from {lean}`hT` inside the proof,
so no level and no explicit power enters the statement. A form invariant under a congruence subgroup
containing $`T` — every $`\Gamma_1(M)` — meets the hypothesis;
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy` is the
consumer. -/
@[grind =]
theorem heckeSlashUpperTri_slash_scaleRep_comm
    (hdp : Nat.Coprime d p) {f : ℍ → ℂ}
    (hT : f ∣[k] (mapGL ℚ ModularGroup.T : GL (Fin 2) ℚ) = f) :
    heckeSlashUpperTri k p (f ∣[k] (scaleRep d : GL (Fin 2) ℚ)) =
      heckeSlashUpperTri k p f ∣[k] (scaleRep d : GL (Fin 2) ℚ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [scaleRep_zero, SlashAction.slash_one]
  have hTpow (q : ℕ) : f ∣[k] (mapGL ℚ (ModularGroup.T ^ q) : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL, map_pow, ← zpow_natCast]
    exact slash_zpow_eq_self_of_slash_eq k f (by rwa [ModularForm.rat_slash_mapGL] at hT) q
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [heckeSlashUpperTri_def, SlashAction.zero_slash]
  rw [heckeSlashUpperTri_def, heckeSlashUpperTri_def, SlashAction.sum_slash]
  have : NeZero p := ⟨hp.ne'⟩
  rw [← Equiv.sum_comp (TauCeti.mulModEquiv p hdp) fun b ↦ (f ∣[k] upperTriRep p b) ∣[k]
    (scaleRep d : GL (Fin 2) ℚ)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  -- the reindexed representative is `d b mod p`, by the defining lemma of `TauCeti.mulModEquiv`
  have hb : TauCeti.mulModEquiv p hdp b = ⟨d * (b : ℕ) % p, Nat.mod_lt _ hp⟩ :=
    Fin.ext (TauCeti.mulModEquiv_apply_val p hdp b)
  rw [← SlashAction.slash_mul,
    scaleRep_mul_upperTriRep p hd b (Nat.mod_lt _ hp) (Nat.div_add_mod' (d * (b : ℕ)) p).symm,
    SlashAction.slash_mul, hTpow, SlashAction.slash_mul, hb]

end Scale

end HeckeRing.GL2

end
