/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Fricke.Normalized
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Basic
import Mathlib.Algebra.Field.ZMod
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.ModularForms.Fricke.CharacterSpace
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# $`U_p \mathcal{W}_N U_p` when the nebentypus is not defined modulo $`N / p`

Let $`p` be a prime dividing the level $`N`, and let $`\chi` be a character modulo $`N` that is not
defined modulo $`N / p`: it is not of the form
$`\chi_0 \circ (\operatorname{ZMod}(N) \to \operatorname{ZMod}(N / p))`. Equivalently, the $`p`-part
of the conductor of $`\chi` is the full $`p`-part of $`N`. On $`S_k(N, \chi)`, the bad-prime
operator $`U_p` and the Fricke operator $`\mathcal{W}_N` then satisfy

$`U_p \circ \mathcal{W}_N \circ U_p = p^{k - 1} \cdot \mathcal{W}_N`.

The computation is one of matrices. Write $`M = N / p` and {forward_lean}`W = !![0, -1; N, 0]`. The
$`U_p` representatives $`\alpha_b = \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}` satisfy

$`\alpha_b W \alpha_{b'} = p \cdot W \cdot \begin{pmatrix} 1 & b' \\ -b M & 1 - b M b' \end{pmatrix}`,

and $`\begin{pmatrix} 1 & b' \\ c M & c M b' + 1 \end{pmatrix}` is $`T^{b'}` when $`c = 0`. So
$`U_p(\mathcal{W}_N(U_p(f)))` is $`p^{k - 2}` times the sum of
$`g \mid[k] \begin{pmatrix} 1 & b' \\ c M & c M b' + 1 \end{pmatrix}` over $`c, b'` modulo $`p`,
where $`g = \mathcal{W}_N f`. The terms with $`c = 0` give $`p \cdot g`. The terms with $`c \ne 0`
cancel: $`g` has nebentypus $`\chi^{-1}`, and an element $`\gamma \in \Gamma_0(N)` whose lower-right
entry $`d` is $`1` modulo $`M` permutes their $`\Gamma_1(N)`-cosets, while it multiplies $`g` by
$`\chi(d)^{-1}`. Such a $`d` with $`\chi(d) \ne 1` exists exactly because $`\chi` is not defined
modulo $`M`.

Applied to a newform, the identity gives the absolute value of its bad-prime eigenvalue in this
case ({module -checked}`TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Ramified`).

## Main results

* {forward}`HeckeRing.GL2.heckeUCuspNat_normalizedFrickeOperatorCusp_heckeUCuspNat`:
  $`U_p(\mathcal{W}_N(U_p(f))) = p^{k - 1} \cdot \mathcal{W}_N(f)` for $`f \in S_k(N, \chi)` with
  $`\chi` not defined modulo $`N / p`.

## References

* W.-C. W. Li, _Newforms and functional equations_, Math. Ann. *212* (1975), 285–315,
  Theorem 3.
* A. P. Ogg, _On the eigenvalues of Hecke operators_, Math. Ann. *179* (1969), 101–108.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], Theorem 4.6.17.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ} {k : ℤ}

/-- The matrix
$`\begin{pmatrix} 1 & b \\ c M & c M b + 1 \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ c M & 1 \end{pmatrix} \begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}`
of $`\operatorname{SL}(2, \mathbb{Z})`. -/
private def lowerShear (M : ℕ) (c b : ℤ) : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (c * M) *
    Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) b

/-- The entries of {lean}`lowerShear M c b`. -/
private lemma coe_lowerShear (M : ℕ) (c b : ℤ) :
    (lowerShear M c b : Matrix (Fin 2) (Fin 2) ℤ) = !![1, b; c * M, c * M * b + 1] := by
  simp [lowerShear]

/-- The lower-left entry of {lean}`lowerShear M c b` is {lean}`c * M`. -/
private lemma lowerShear_one_zero (M : ℕ) (c b : ℤ) : lowerShear M c b 1 0 = c * M := by
  simp [coe_lowerShear]

/-- The lower-right entry of {lean}`lowerShear M c b` is {lean}`c * M * b + 1`. -/
private lemma lowerShear_one_one (M : ℕ) (c b : ℤ) :
    lowerShear M c b 1 1 = c * M * b + 1 := by
  simp [coe_lowerShear]

/-- The slash by {name}`lowerShear` with parameters $`M`, $`c`, $`b` depends only on $`c` and $`b`
modulo {lean}`p`, where $`M = N / p`. -/
private lemma slash_lowerShear_congr {G : ℍ → ℂ} {ψ : (ZMod N)ˣ →* ℂˣ}
    (hG : G ∈ functionCharSpace k ψ)
    (hpN : p ∣ N) {c₁ c₂ b₁ b₂ : ℤ} (hc : (c₁ : ZMod p) = c₂) (hb : (b₁ : ZMod p) = b₂) :
    G ∣[k] mapGL ℝ (lowerShear (N / p) c₁ b₁) = G ∣[k] mapGL ℝ (lowerShear (N / p) c₂ b₂) := by
  have hMp : ((N / p : ℕ) : ℤ) * p = N := by exact_mod_cast Nat.div_mul_cancel hpN
  obtain ⟨x, hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub c₂ c₁ p).mp hc.symm
  obtain ⟨y, hy⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (c₂ * b₂) (c₁ * b₁) p).mp
    (by push_cast; rw [hc, hb])
  refine slash_mapGL_eq_of_mem_functionCharSpace_of_dvd_sub hG ⟨x, ?_⟩ ⟨y, ?_⟩
  · rw [lowerShear_one_zero, lowerShear_one_zero]
    linear_combination (N / p : ℕ) * hx + x * hMp
  · rw [lowerShear_one_one, lowerShear_one_one]
    linear_combination (N / p : ℕ) * hy + y * hMp

/-- *A matrix of $`\Gamma_0(N)` permutes the right $`\Gamma_1(N)`-cosets of the {name}`lowerShear`
matrices.* Let $`g \in \Gamma_0(N)` have lower-right entry $`d = 1 + M t`, where $`M = N / p`, and
let {lean}`v` be $`d` modulo {lean}`p`. For $`c \ne 0` modulo {lean}`p`, the product
$`g \cdot \begin{pmatrix} 1 & b \\ c M & c M b + 1 \end{pmatrix}` has, modulo {lean}`N`, the lower
row of the same matrix at $`(v c, b + t (v c)^{-1})`. -/
private lemma slash_mul_lowerShear [Fact p.Prime] (hpN : p ∣ N) {G : ℍ → ℂ}
    {ψ : (ZMod N)ˣ →* ℂˣ}
    (hG : G ∈ functionCharSpace k ψ)
    (g : ↥(Gamma0 N)) {t : ℤ} (ht : (g : SL(2, ℤ)) 1 1 - 1 = (N / p : ℕ) * t) {v : (ZMod p)ˣ}
    (hv : (v : ZMod p) = (g : SL(2, ℤ)) 1 1) {c : ZMod p} (hc : c ≠ 0) (b : ZMod p) :
    G ∣[k] mapGL ℝ ((g : SL(2, ℤ)) * lowerShear (N / p) c.val b.val) =
      G ∣[k] mapGL ℝ (lowerShear (N / p) ((v : ZMod p) * c).val
        (b + t * ((v : ZMod p) * c)⁻¹).val) := by
  set M := N / p
  have hMp : (M : ℤ) * p = N := by exact_mod_cast Nat.div_mul_cancel hpN
  obtain ⟨z, hz⟩ : (N : ℤ) ∣ (g : SL(2, ℤ)) 1 0 := mem_Gamma0_iff_dvd.mp g.property
  -- the two congruences modulo `p` behind the lower rows
  obtain ⟨y₁, hy₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((g : SL(2, ℤ)) 1 1 * c.val)
    (((v : ZMod p) * c).val) p).mp (by push_cast; simp [hv])
  obtain ⟨y₂, hy₂⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ((g : SL(2, ℤ)) 1 1 * c.val * b.val + t)
    (((v : ZMod p) * c).val * (b + t * ((v : ZMod p) * c)⁻¹).val) p).mp (by
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id, ← hv]
      field_simp)
  refine slash_mapGL_eq_of_mem_functionCharSpace_of_dvd_sub hG ⟨z - y₁, ?_⟩
    ⟨z * b.val - y₂, ?_⟩ <;>
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_lowerShear, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
  · linear_combination hz - (M : ℤ) * hy₁ - y₁ * hMp
  · linear_combination b.val * hz + ht - (M : ℤ) * hy₂ - y₂ * hMp

/-- *The terms with $`c \ne 0` cancel.* Let {lean}`G` have nebentypus {lean}`ψ` for $`\Gamma_0(N)`,
and let {lean}`u` be a unit modulo {lean}`N` that is $`1` modulo $`M = N / p` with $`\psi(u) \ne 1`.
Then the sum of the slashes of {lean}`G` by
$`\begin{pmatrix} 1 & b \\ c M & c M b + 1 \end{pmatrix}` over $`c \ne 0` and $`b` modulo {lean}`p`
vanishes: a matrix of $`\Gamma_0(N)` with lower-right entry {lean}`u` permutes their right
$`\Gamma_1(N)`-cosets ({name}`slash_mul_lowerShear`) and multiplies {lean}`G` by $`\psi(u)`. -/
private lemma sum_slash_lowerShear_eq_zero [Fact p.Prime] (hpN : p ∣ N) {G : ℍ → ℂ}
    {ψ : (ZMod N)ˣ →* ℂˣ}
    (hG : G ∈ functionCharSpace k ψ)
    {u : (ZMod N)ˣ} (hu : ZMod.unitsMap (Nat.div_dvd_of_dvd hpN) u = 1) (hψ : ψ u ≠ 1) :
    ∑ c ∈ ({0}ᶜ : Finset (ZMod p)), ∑ b : ZMod p,
      G ∣[k] mapGL ℝ (lowerShear (N / p) c.val b.val) = 0 := by
  -- a matrix `g ∈ Γ₀(N)` with lower-right entry `d ≡ u (mod N)`, so that `d = 1 + (N / p) t`
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) u
  have hdN : (((g : SL(2, ℤ)) 1 1 : ℤ) : ZMod N) = u := by
    simpa [MonoidHom.coe_toHomUnits, Gamma0Map_apply] using congrArg Units.val hg
  obtain ⟨t, ht⟩ : ((N / p : ℕ) : ℤ) ∣ (g : SL(2, ℤ)) 1 1 - 1 := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ (N / p)).mp ?_
    have h := congrArg Units.val hu
    rw [ZMod.unitsMap_val, ← hdN, ZMod.cast_intCast (Nat.div_dvd_of_dvd hpN)] at h
    simpa using h.symm
  set v : (ZMod p)ˣ := ZMod.unitsMap hpN u with hv
  have hvd : (v : ZMod p) = (g : SL(2, ℤ)) 1 1 := by
    rw [hv, ZMod.unitsMap_val, ← hdN, ZMod.cast_intCast hpN]
  -- the sum is fixed by multiplication by `ψ(u) ≠ 1`
  set S := ∑ c ∈ ({0}ᶜ : Finset (ZMod p)), ∑ b : ZMod p,
    G ∣[k] mapGL ℝ (lowerShear (N / p) c.val b.val) with hS
  have hfix : (ψ u : ℂ) • S = S := by
    calc (ψ u : ℂ) • S
        = ∑ c ∈ ({0}ᶜ : Finset (ZMod p)), ∑ b : ZMod p,
            G ∣[k] mapGL ℝ ((g : SL(2, ℤ)) * lowerShear (N / p) c.val b.val) := by
          rw [hS, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_mul, SlashAction.slash_mul, (mem_functionCharSpace_iff k ψ G).mp hG g, hg,
            ModularForm.smul_slash_of_det_pos k
              (det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨_, rfl⟩))]
      _ = ∑ c ∈ ({0}ᶜ : Finset (ZMod p)), ∑ b : ZMod p,
            G ∣[k] mapGL ℝ (lowerShear (N / p) ((v : ZMod p) * c).val b.val) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hc0 : c ≠ 0 := by simpa using hc
          exact Fintype.sum_equiv (Equiv.addRight (t * ((v : ZMod p) * c)⁻¹)) _ _
            fun b ↦ slash_mul_lowerShear hpN hG g ht hvd hc0 b
      _ = S := by
          refine Finset.sum_nbij' (fun c ↦ (v : ZMod p) * c) (fun c ↦ (v⁻¹ : (ZMod p)ˣ) * c)
            ?_ ?_ (fun c _ ↦ Units.inv_mul_cancel_left v c)
            (fun c _ ↦ Units.mul_inv_cancel_left v c) fun _ _ ↦ rfl
          · intro c hc
            rw [Finset.mem_compl, Finset.mem_singleton] at hc ⊢
            exact mul_ne_zero v.ne_zero hc
          · intro c hc
            rw [Finset.mem_compl, Finset.mem_singleton] at hc ⊢
            exact mul_ne_zero v⁻¹.ne_zero hc
  have h0 : ((ψ u : ℂ) - 1) • S = 0 := by rw [sub_smul, hfix, one_smul, sub_self]
  exact (smul_eq_zero.mp h0).resolve_left
    (sub_ne_zero.mpr fun h ↦ hψ (Units.val_eq_one.mp h))

/-- *The matrix identity*
$`\alpha_b W \alpha_{b'} = p \cdot W \cdot \begin{pmatrix} 1 & b' \\ -b M & 1 - b M b' \end{pmatrix}`
in $`\operatorname{GL}(2, \mathbb{R})`, where
$`\alpha_b = \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}` is a $`U_p` representative,
{forward_lean}`W = !![0, -1; N, 0]` and $`M = N / p`. -/
private lemma map_upperTriRep_mul_frickeGL_mul_map_upperTriRep [NeZero N] [NeZero p] {M : ℕ}
    (hMp : M * p = N) (b b' : Fin p) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep p b) * frickeGL ℝ N *
        Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep p b') =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℝ) (NeZero.ne _)) *
        (frickeGL ℝ N * mapGL ℝ (lowerShear M (-(b : ℤ)) b')) := by
  have hMp' : (M : ℝ) * p = N := by exact_mod_cast hMp
  ext i j
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, coe_lowerShear,
      Matrix.GeneralLinearGroup.val_map_apply, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.vecMul, dotProduct, ← hMp'] <;> ring

/-- $`U_p(U_p(F) \mid[k] W) = p^{k - 1} \cdot (F \mid[k] W)` on functions, when $`F \mid[k] W` has a
nebentypus {lean}`ψ` for $`\Gamma_0(N)` that is not trivial on the units that are $`1` modulo
$`N / p`. -/
private lemma heckeSlashUpperTri_slash_frickeGL_heckeSlashUpperTri [NeZero N] [Fact p.Prime]
    (hpN : p ∣ N) {F : ℍ → ℂ} {ψ : (ZMod N)ˣ →* ℂˣ}
    (hG : F ∣[k] frickeGL ℝ N ∈ functionCharSpace k ψ)
    {u : (ZMod N)ˣ} (hu : ZMod.unitsMap (Nat.div_dvd_of_dvd hpN) u = 1) (hψ : ψ u ≠ 1) :
    heckeSlashUpperTri k p (heckeSlashUpperTri k p F ∣[k] frickeGL ℝ N) =
      (p : ℂ) ^ (k - 1) • (F ∣[k] frickeGL ℝ N) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- each of the `p²` terms is `p ^ (k - 2)` times a slash of `F ∣[k] W`
  have hterm : ∀ b b' : Fin p, ((F ∣[k] upperTriRep p b) ∣[k] frickeGL ℝ N) ∣[k]
      upperTriRep p b' = (p : ℂ) ^ (k - 2) •
        (F ∣[k] frickeGL ℝ N) ∣[k] mapGL ℝ (lowerShear (N / p) (-(b : ℤ)) b') := by
    intro b b'
    -- the three slashes are one slash by the product `α_b W α_{b'} = p · W · lowerShear`
    have hprod : ((F ∣[k] upperTriRep p b) ∣[k] frickeGL ℝ N) ∣[k] upperTriRep p b' =
        F ∣[k] (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℝ) (NeZero.ne _)) *
          (frickeGL ℝ N * mapGL ℝ (lowerShear (N / p) (-(b : ℤ)) b'))) := by
      rw [ModularForm.rat_slash, ModularForm.rat_slash, ← SlashAction.slash_mul,
        ← SlashAction.slash_mul, ← mul_assoc,
        map_upperTriRep_mul_frickeGL_mul_map_upperTriRep (Nat.div_mul_cancel hpN)]
    -- the scalar matrix `p` acts by `p ^ (k - 2)`, which commutes with the remaining slashes
    rw [hprod, SlashAction.slash_mul, ModularForm.slash_scalar, SlashAction.slash_mul]
    simp only [ModularForm.smul_slash_of_det_pos k val_det_frickeGL_pos,
      ModularForm.smul_slash_of_det_pos k (det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨_, rfl⟩)),
      Units.val_mk0, Complex.ofReal_natCast]
  set G := F ∣[k] frickeGL ℝ N
  -- the terms with `c = 0` are translates of `G`, hence equal to `G`
  have hzero : ∑ y : ZMod p, G ∣[k] mapGL ℝ (lowerShear (N / p) (0 : ZMod p).val y.val) =
      (p : ℂ) • G := by
    have hT : ∀ y : ZMod p, G ∣[k] mapGL ℝ (lowerShear (N / p) (0 : ZMod p).val y.val) = G :=
      fun y ↦ slash_mapGL_eq_self_of_mem_functionCharSpace_of_mem_Gamma1 hG
        (mem_Gamma1_of_dvd_lowerRow (by simp [lowerShear_one_zero])
          (by simp [lowerShear_one_one]))
    rw [Finset.sum_congr rfl fun y _ ↦ hT y, Finset.sum_const, Finset.card_univ, ZMod.card,
      ← Nat.cast_smul_eq_nsmul ℂ]
  -- reindex the double sum by residues modulo `p`
  have hreindex : ∑ b : Fin p, ∑ b' : Fin p,
      G ∣[k] mapGL ℝ (lowerShear (N / p) (-(b : ℤ)) b') =
        ∑ x : ZMod p, ∑ y : ZMod p, G ∣[k] mapGL ℝ (lowerShear (N / p) x.val y.val) := by
    refine Fintype.sum_equiv ((ZMod.finEquiv p).toEquiv.trans (Equiv.neg _)) _ _ fun b ↦ ?_
    refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun b' ↦ ?_
    refine slash_lowerShear_congr hG hpN ?_ ?_ <;>
      simp [ZMod.finEquiv_apply]
  calc heckeSlashUpperTri k p (heckeSlashUpperTri k p F ∣[k] frickeGL ℝ N)
      = ∑ b' : Fin p, ∑ b : Fin p,
          ((F ∣[k] upperTriRep p b) ∣[k] frickeGL ℝ N) ∣[k] upperTriRep p b' := by
        rw [heckeSlashUpperTri_def, heckeSlashUpperTri_def, SlashAction.sum_slash]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [SlashAction.sum_slash]
    _ = (p : ℂ) ^ (k - 2) • ∑ b : Fin p, ∑ b' : Fin p,
          G ∣[k] mapGL ℝ (lowerShear (N / p) (-(b : ℤ)) b') := by
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun b' _ ↦ hterm b b'
    _ = (p : ℂ) ^ (k - 1) • G := by
        rw [hreindex, Fintype.sum_eq_add_sum_compl 0, hzero,
          sum_slash_lowerShear_eq_zero hpN hG hu hψ, add_zero, smul_smul,
          ← zpow_add_one₀ hp0, show k - 2 + 1 = k - 1 by ring]

/-- *$`U_p \mathcal{W}_N U_p = p^{k - 1} \mathcal{W}_N` on $`S_k(N, \chi)`* when the nebentypus
{lean}`χ` is not defined modulo $`N / p`, for a prime $`p \mid N`. Here $`U_p` is the bad-prime
Hecke operator and $`\mathcal{W}_N` the normalized Fricke operator.

The hypothesis on {lean}`χ` says that the {lean}`p`-part of its conductor is the full {lean}`p`-part
of {lean}`N`. It cannot be dropped: when $`p^2 \mid N` and {lean}`χ` is defined modulo $`N / p`,
$`U_p` vanishes on the new part of $`S_k(N, \chi)`
({name (scope := "TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Vanishing")}`HeckeRing.GL2.heckeUCuspNat_eq_zero_of_mem_cuspFormsNew_of_sq_dvd`),
so the identity fails at every nonzero form of that new part. -/
theorem heckeUCuspNat_normalizedFrickeOperatorCusp_heckeUCuspNat [NeZero N] (hp : p.Prime)
    (hpN : p ∣ N) {χ : (ZMod N)ˣ →* ℂˣ}
    (hχ : ¬ ∃ χ₀ : (ZMod (N / p))ˣ →* ℂˣ, χ = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN)))
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    heckeUCuspNat k p hp hpN (normalizedFrickeOperatorCusp k (heckeUCuspNat k p hp hpN f)) =
      (p : ℂ) ^ (k - 1) • normalizedFrickeOperatorCusp k f := by
  have : Fact p.Prime := ⟨hp⟩
  -- a unit `u ≡ 1 (mod N / p)` with `χ(u) ≠ 1`: otherwise `χ` factors through `N / p`
  obtain ⟨u, hu, hχu⟩ : ∃ u : (ZMod N)ˣ,
      ZMod.unitsMap (Nat.div_dvd_of_dvd hpN) u = 1 ∧ χ u ≠ 1 := by
    by_contra! h
    have hs := ZMod.unitsMap_surjective (Nat.div_dvd_of_dvd hpN)
    exact hχ ⟨(ZMod.unitsMap _).liftOfRightInverse _ (Function.rightInverse_surjInv hs)
      ⟨χ, fun v hv ↦ h v hv⟩, (MonoidHom.liftOfRightInverse_comp (ZMod.unitsMap _) _
        (Function.rightInverse_surjInv hs) ⟨χ, fun v hv ↦ h v hv⟩).symm⟩
  -- `W f` has nebentypus `χ⁻¹`
  have hG : ⇑f ∣[k] frickeGL ℝ N ∈ functionCharSpace k χ⁻¹ := by
    rw [mem_functionCharSpace_iff]
    simpa only [coe_frickeOperatorCusp] using (mem_cuspFormCharSpace_iff_nebentypus k χ⁻¹ _).mp
      (frickeOperatorCusp_mem_cuspFormCharSpace k χ hf)
  have hψ : χ⁻¹ u ≠ 1 := by
    rw [MonoidHom.inv_apply]
    exact inv_ne_one.mpr hχu
  -- the identity on functions
  have hfun := heckeSlashUpperTri_slash_frickeGL_heckeSlashUpperTri hpN hG hu hψ
  -- unfold `U_p` and `𝒲_N` into slash sums, and pull out the normalizing scalar of `𝒲_N`
  refine DFunLike.coe_injective ?_
  simp only [heckeUCuspNat_eq_heckeTCuspNat, heckeTCuspNat_eq_upperTri k hpN,
    coe_heckeSlashUpperTriCuspFormEnd, coe_normalizedFrickeOperatorCusp, FunLike.coe_smul,
    heckeSlashUpperTri_smul]
  rw [hfun, smul_comm]

end HeckeRing.GL2
