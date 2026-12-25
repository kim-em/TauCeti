/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized
public import TauCeti.NumberTheory.ModularForms.Degeneracy
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atkin–Lehner operators on level-raises

Let $`Q \parallel N` be an exact divisor and $`W_Q` an Atkin–Lehner matrix of level $`N` for $`Q`.
Writing $`N = Q \cdot R` with $`Q` and $`R` coprime, a level-raise $`V_d` from a divisor level $`M`
splits into its $`Q`-part and its $`R`-part, and so does $`M`. Concretely, suppose

```
Q = d₁ * e₁ * Q₁,    R = d₂ * e₂ * M',    M = Q₁ * M',    d = d₁ * d₂,
```

and put $`e = e_1 \cdot d_2`. Then $`W_Q` moves past $`\operatorname{diag}(d, 1)` at the cost of
exchanging the $`Q`-part $`d_1` of $`d` for the complementary factor $`e_1`, while the $`R`-part
$`d_2` passes through unchanged:

```
diag(d, 1) · W_Q = d₁ · (W_{Q₁} · diag(e, 1)),
```

where $`W_{Q_1}` is an Atkin–Lehner matrix of the _lower_ level $`M` for the exact divisor
$`Q_1 \parallel M`. Since the scalar matrix $`d_1 \cdot I` slashes as multiplication by
$`d_1^{k - 2}`, on a form $`f` on $`\Gamma_0(M)` this reads

```
W_Q (V_d f) = d₁⁻¹ · e₁ ^ (k - 1) · V_e (W_{Q₁} f).
```

At $`Q = N` this is the Fricke identity of
{module -checked}`TauCeti.NumberTheory.ModularForms.Fricke.OldSpace`, and at $`Q = 1` it is the
statement that $`V_d` commutes with the identity.

## Main results

* {forward}`TauCeti.IsAtkinLehnerMatrix.exists_scaleGL_mul_atkinLehnerGL`: the matrix identity
  $`\operatorname{diag}(d, 1) \cdot W_Q = d_1 \cdot (W_{Q_1} \cdot \operatorname{diag}(e, 1))`.
* {forward}`TauCeti.IsAtkinLehnerMatrix.smul_slash_scaleGL_slash_atkinLehnerGL`: its consequence for
  slashing a normalized level-raise of an arbitrary function by $`W_Q`.
* {forward}`TauCeti.Nat.IsExactDivisor.atkinLehnerOperator_levelRaise`,
  {forward}`TauCeti.Nat.IsExactDivisor.atkinLehnerOperatorCusp_levelRaise`,
  {forward}`TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperator_levelRaise`,
  {forward}`TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_levelRaise`: the
  Atkin–Lehner operator, raw and normalized, on modular and on cusp forms, intertwines $`V_d` at
  level $`N` with $`V_e` at level $`M`.

## References

* A. O. L. Atkin and J. Lehner, _Hecke operators on $`\Gamma_0(m)`_, Math. Ann. 185 (1970), 134–160.
* Miyake, _Modular forms_, Section 4.6.
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm Pointwise TauCeti.ExactDivisor

namespace TauCeti

variable {N Q Q₁ M' d₁ e₁ d₂ e₂ : ℕ} {W : Matrix (Fin 2) (Fin 2) ℤ} {k : ℤ}

/-! ### Moving an Atkin–Lehner matrix past a level-raise -/

/-- *An Atkin–Lehner matrix moves past $`\operatorname{diag}(d, 1)`.* Let
$`Q = d_1 \cdot e_1 \cdot Q_1` be a divisor of $`N = Q \cdot (d_2 \cdot e_2 \cdot M')`. For an
Atkin–Lehner matrix {lean}`W` of level {lean}`N` for {lean}`Q` there is an Atkin–Lehner matrix $`W'`
of level $`Q_1 \cdot M'` for {lean}`Q₁` with
$`\operatorname{diag}(d_1 \cdot d_2, 1) \cdot W = d_1 \cdot (W' \cdot \operatorname{diag}(e_1 \cdot d_2, 1))`.
-/
theorem IsAtkinLehnerMatrix.exists_scaleGL_mul_atkinLehnerGL [NeZero d₁] [NeZero d₂]
    [NeZero e₁] (hQ : 0 < Q) (hQ₁ : 0 < Q₁) (h : IsAtkinLehnerMatrix N Q W)
    (hQd : Q = d₁ * e₁ * Q₁) (hN : N = Q * (d₂ * e₂ * M')) :
    ∃ (W' : Matrix (Fin 2) (Fin 2) ℤ) (hW' : IsAtkinLehnerMatrix (Q₁ * M') Q₁ W'),
      scaleGL (d₁ * d₂) * atkinLehnerGL hQ h =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.mk0 (d₁ : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne d₁))) *
          (atkinLehnerGL hQ₁ hW' * scaleGL (e₁ * d₂)) := by
  obtain ⟨a, b, c, d, rfl, hdet⟩ := h.exists_entries hQ.ne' hN
  have hW' : IsAtkinLehnerMatrix (Q₁ * M') Q₁
      !![(Q₁ : ℤ) * (d₁ * a), d₂ * b; (Q₁ : ℤ) * M' * (e₂ * c), (Q₁ : ℤ) * (e₁ * d)] :=
    isAtkinLehnerMatrix_of_entries rfl _ _ _ _ <| by
      subst hQd
      push_cast at hdet
      linear_combination hdet
  refine ⟨_, hW', Units.ext ?_⟩
  subst hQd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.natCast_apply] <;> ring

/-- *An Atkin–Lehner matrix moves past a level-raise*, on functions: under the matrix identity
$`\operatorname{diag}(d_1 \cdot d_2, 1) \cdot W = d_1 \cdot (W' \cdot \operatorname{diag}(e_1 \cdot d_2, 1))`
of
{name (full := TauCeti.IsAtkinLehnerMatrix.exists_scaleGL_mul_atkinLehnerGL)}`exists_scaleGL_mul_atkinLehnerGL`,
the normalized level-raise $`d^{1 - k} \cdot (F \mid[k] \operatorname{diag}(d, 1))` of any
$`F : \mathbb{H} \to \mathbb{C}`, slashed by {lean}`W`, is $`d_1^{-1} \cdot e_1^{k - 1}` times the
normalized level-raise of $`F \mid[k] W'`. -/
theorem IsAtkinLehnerMatrix.smul_slash_scaleGL_slash_atkinLehnerGL [NeZero d₁] [NeZero d₂]
    [NeZero e₁] {W' : Matrix (Fin 2) (Fin 2) ℤ} {N₁ : ℕ} (hQ : 0 < Q) (hQ₁ : 0 < Q₁)
    (h : IsAtkinLehnerMatrix N Q W) (hW' : IsAtkinLehnerMatrix N₁ Q₁ W')
    (hmul : scaleGL (d₁ * d₂) * atkinLehnerGL hQ h =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (d₁ : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne d₁))) *
        (atkinLehnerGL hQ₁ hW' * scaleGL (e₁ * d₂)))
    (F : ℍ → ℂ) :
    (((d₁ * d₂ : ℕ) : ℂ) ^ (1 - k) • (F ∣[k] scaleGL (d₁ * d₂))) ∣[k] atkinLehnerGL hQ h =
      ((d₁ : ℂ)⁻¹ * (e₁ : ℂ) ^ (k - 1)) •
        (((e₁ * d₂ : ℕ) : ℂ) ^ (1 - k) •
          ((F ∣[k] atkinLehnerGL hQ₁ hW') ∣[k] scaleGL (e₁ * d₂))) := by
  -- the scalar matrix `d₁` slashes as `d₁ ^ (k - 2)`; the rest is bookkeeping of powers
  have hscalar : ((d₁ * d₂ : ℕ) : ℂ) ^ (1 - k) * (d₁ : ℂ) ^ (k - 2) =
      (d₁ : ℂ)⁻¹ * (e₁ : ℂ) ^ (k - 1) * ((e₁ * d₂ : ℕ) : ℂ) ^ (1 - k) := by
    have hd₁ : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₁)
    have he₁ : (e₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e₁)
    push_cast
    rw [mul_zpow, mul_zpow, show k - 2 = -(1 - k) + -1 by ring, zpow_add₀ hd₁,
      show k - 1 = -(1 - k) by ring]
    simp only [_root_.zpow_neg, zpow_one]
    field_simp
  rw [ModularForm.smul_slash_of_det_pos k (val_det_atkinLehnerGL_pos _ _), ← SlashAction.slash_mul,
    hmul, SlashAction.slash_mul, ModularForm.slash_scalar, SlashAction.slash_mul,
    ModularForm.smul_slash_of_det_pos k (val_det_atkinLehnerGL_pos _ _),
    ModularForm.smul_slash_of_det_pos k val_det_scaleGL_pos, smul_smul, smul_smul, Units.val_mk0,
    Complex.ofReal_natCast, hscalar]

/-! ### The Atkin–Lehner operator on a level-raise -/

/-- The Atkin–Lehner level-raise factorizations make $`d \cdot M` divide {lean}`N`. -/
theorem levelRaise_d_mul_M_dvd {M d : ℕ} (hQ : Q = d₁ * e₁ * Q₁)
    (hN : N = Q * (d₂ * e₂ * M')) (hM : M = Q₁ * M') (hd : d = d₁ * d₂) :
    d * M ∣ N := ⟨e₁ * e₂, by rw [hN, hQ, hM, hd]; ring⟩

/-- The Atkin–Lehner level-raise factorizations make $`e \cdot M` divide {lean}`N`. -/
theorem levelRaise_e_mul_M_dvd {M e : ℕ} (hQ : Q = d₁ * e₁ * Q₁)
    (hN : N = Q * (d₂ * e₂ * M')) (hM : M = Q₁ * M') (he : e = e₁ * d₂) :
    e * M ∣ N := ⟨d₁ * e₂, by rw [hN, hQ, hM, he]; ring⟩

namespace Nat.IsExactDivisor

variable {M d e : ℕ}

/-- *The Atkin–Lehner operator intertwines the level-raises on modular forms.* Let
$`Q = d_1 \cdot e_1 \cdot Q_1` be an exact divisor of $`N = Q \cdot (d_2 \cdot e_2 \cdot M')`, and
{lean}`Q₁` an exact divisor of $`M = Q_1 \cdot M'`. For a modular form {lean}`f` on $`\Gamma_0(M)`
and $`d = d_1 \cdot d_2`, $`e = e_1 \cdot d_2`,
$`W_Q(V_d(f)) = d_1^{-1} \cdot e_1^{k - 1} \cdot V_e(W_{Q_1}(f))`, where $`W_Q` and $`W_{Q_1}` are
the Atkin–Lehner operators of levels {lean}`N` and {lean}`M`. (The exactness {lean}`h₁` of
{lean}`Q₁` follows from the other hypotheses; it is taken as an argument because it names the
operator $`W_{Q_1}`.) -/
theorem atkinLehnerOperator_levelRaise [NeZero d] [NeZero e] (h : Q ∥ N) (h₁ : Q₁ ∥ M)
    (hQ : Q = d₁ * e₁ * Q₁) (hN : N = Q * (d₂ * e₂ * M')) (hM : M = Q₁ * M')
    (hd : d = d₁ * d₂) (he : e = e₁ * d₂)
    (f : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) :
    h.atkinLehnerOperator k
      (ModularForm.levelRaise d (Gamma0_map_le_conjAct_scaleGL_of_dvd
        (levelRaise_d_mul_M_dvd hQ hN hM hd)) f) =
      ((d₁ : ℂ)⁻¹ * (e₁ : ℂ) ^ (k - 1)) •
        ModularForm.levelRaise e (Gamma0_map_le_conjAct_scaleGL_of_dvd
          (levelRaise_e_mul_M_dvd hQ hN hM he))
          (h₁.atkinLehnerOperator k f) := by
  subst hd he hM
  have : NeZero d₁ := ⟨fun h0 ↦ h.ne_zero (by rw [hQ, h0]; ring)⟩
  have : NeZero e₁ := ⟨fun h0 ↦ h.ne_zero (by rw [hQ, h0]; ring)⟩
  have : NeZero d₂ := ⟨fun h0 ↦ NeZero.ne (e₁ * d₂) (by rw [h0, mul_zero])⟩
  obtain ⟨W', hW', hmul⟩ :=
    (isAtkinLehnerMatrix_atkinLehnerMatrix h).exists_scaleGL_mul_atkinLehnerGL h.pos h₁.pos hQ hN
  refine DFunLike.coe_injective ?_
  rw [h₁.atkinLehnerOperator_eq hW', coe_atkinLehnerOperator, ModularForm.coe_levelRaise,
    FunLike.coe_smul, ModularForm.coe_levelRaise, _root_.TauCeti.coe_atkinLehnerOperator]
  exact (isAtkinLehnerMatrix_atkinLehnerMatrix h).smul_slash_scaleGL_slash_atkinLehnerGL
    h.pos h₁.pos hW' hmul _

/-- *The Atkin–Lehner operator intertwines the level-raises on cusp forms*: under the factorizations
of {name}`atkinLehnerOperator_levelRaise`,
$`W_Q(V_d(f)) = d_1^{-1} \cdot e_1^{k - 1} \cdot V_e(W_{Q_1}(f))` for a cusp form {lean}`f` on
$`\Gamma_0(M)`. -/
theorem atkinLehnerOperatorCusp_levelRaise [NeZero d] [NeZero e] (h : Q ∥ N) (h₁ : Q₁ ∥ M)
    (hQ : Q = d₁ * e₁ * Q₁) (hN : N = Q * (d₂ * e₂ * M')) (hM : M = Q₁ * M')
    (hd : d = d₁ * d₂) (he : e = e₁ * d₂)
    (f : CuspForm ((Gamma0 M).map (mapGL ℝ)) k) :
    h.atkinLehnerOperatorCusp k
      (CuspForm.levelRaise d (Gamma0_map_le_conjAct_scaleGL_of_dvd
        (levelRaise_d_mul_M_dvd hQ hN hM hd)) f) =
      ((d₁ : ℂ)⁻¹ * (e₁ : ℂ) ^ (k - 1)) •
        CuspForm.levelRaise e (Gamma0_map_le_conjAct_scaleGL_of_dvd
          (levelRaise_e_mul_M_dvd hQ hN hM he))
          (h₁.atkinLehnerOperatorCusp k f) := by
  refine DFunLike.coe_injective ?_
  have := congrArg DFunLike.coe (atkinLehnerOperator_levelRaise h h₁ hQ hN hM hd he
    (f : ModularForm ((Gamma0 M).map (mapGL ℝ)) k))
  rw [coe_atkinLehnerOperator, ModularForm.coe_levelRaise, FunLike.coe_smul,
    ModularForm.coe_levelRaise, coe_atkinLehnerOperator, ModularFormClass.coe_modularForm] at this
  rwa [coe_atkinLehnerOperatorCusp, CuspForm.coe_levelRaise, FunLike.coe_smul,
    CuspForm.coe_levelRaise, coe_atkinLehnerOperatorCusp]

/-- *The normalized Atkin–Lehner operator intertwines the level-raises on modular forms*: under the
factorizations of {name}`atkinLehnerOperator_levelRaise`,
$`\mathcal{W}_Q(V_d(f)) = (\sqrt{d_1 e_1})^{2 - k} \cdot d_1^{-1} \cdot e_1^{k - 1} \cdot V_e(\mathcal{W}_{Q_1}(f))`.
-/
theorem normalizedAtkinLehnerOperator_levelRaise [NeZero d] [NeZero e] (h : Q ∥ N)
    (h₁ : Q₁ ∥ M) (hQ : Q = d₁ * e₁ * Q₁) (hN : N = Q * (d₂ * e₂ * M')) (hM : M = Q₁ * M')
    (hd : d = d₁ * d₂) (he : e = e₁ * d₂)
    (f : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) :
    h.normalizedAtkinLehnerOperator k
      (ModularForm.levelRaise d (Gamma0_map_le_conjAct_scaleGL_of_dvd
        (levelRaise_d_mul_M_dvd hQ hN hM hd)) f) =
      (atkinLehnerNormalizer (d₁ * e₁) k * (d₁ : ℂ)⁻¹ * (e₁ : ℂ) ^ (k - 1)) •
        ModularForm.levelRaise e (Gamma0_map_le_conjAct_scaleGL_of_dvd
          (levelRaise_e_mul_M_dvd hQ hN hM he))
          (h₁.normalizedAtkinLehnerOperator k f) := by
  have hα : atkinLehnerNormalizer Q k =
      atkinLehnerNormalizer (d₁ * e₁) k * atkinLehnerNormalizer Q₁ k := by
    rw [hQ, atkinLehnerNormalizer_mul]
  rw [normalizedAtkinLehnerOperator_def, LinearMap.smul_apply,
    atkinLehnerOperator_levelRaise h h₁ hQ hN hM hd he, normalizedAtkinLehnerOperator_def,
    LinearMap.smul_apply, hα]
  ext τ
  simp only [FunLike.coe_smul, Pi.smul_apply, ModularForm.levelRaise_apply, smul_eq_mul]
  ring

/-- *The normalized Atkin–Lehner operator intertwines the level-raises on cusp forms*: under the
factorizations of {name}`atkinLehnerOperator_levelRaise`,
$`\mathcal{W}_Q(V_d(f)) = (\sqrt{d_1 e_1})^{2 - k} \cdot d_1^{-1} \cdot e_1^{k - 1} \cdot V_e(\mathcal{W}_{Q_1}(f))`.
-/
theorem normalizedAtkinLehnerOperatorCusp_levelRaise [NeZero d] [NeZero e] (h : Q ∥ N)
    (h₁ : Q₁ ∥ M) (hQ : Q = d₁ * e₁ * Q₁) (hN : N = Q * (d₂ * e₂ * M')) (hM : M = Q₁ * M')
    (hd : d = d₁ * d₂) (he : e = e₁ * d₂)
    (f : CuspForm ((Gamma0 M).map (mapGL ℝ)) k) :
    h.normalizedAtkinLehnerOperatorCusp k
      (CuspForm.levelRaise d (Gamma0_map_le_conjAct_scaleGL_of_dvd
        (levelRaise_d_mul_M_dvd hQ hN hM hd)) f) =
      (atkinLehnerNormalizer (d₁ * e₁) k * (d₁ : ℂ)⁻¹ * (e₁ : ℂ) ^ (k - 1)) •
        CuspForm.levelRaise e (Gamma0_map_le_conjAct_scaleGL_of_dvd
          (levelRaise_e_mul_M_dvd hQ hN hM he))
          (h₁.normalizedAtkinLehnerOperatorCusp k f) := by
  have hα : atkinLehnerNormalizer Q k =
      atkinLehnerNormalizer (d₁ * e₁) k * atkinLehnerNormalizer Q₁ k := by
    rw [hQ, atkinLehnerNormalizer_mul]
  rw [normalizedAtkinLehnerOperatorCusp_def, LinearMap.smul_apply,
    atkinLehnerOperatorCusp_levelRaise h h₁ hQ hN hM hd he,
    normalizedAtkinLehnerOperatorCusp_def, LinearMap.smul_apply, hα]
  ext τ
  simp only [FunLike.coe_smul, Pi.smul_apply, CuspForm.levelRaise_apply, smul_eq_mul]
  ring

end Nat.IsExactDivisor

end TauCeti
