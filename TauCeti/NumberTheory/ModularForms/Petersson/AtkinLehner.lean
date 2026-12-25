/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Gamma1
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized
public import TauCeti.NumberTheory.ModularForms.Fricke.Normalized
public import TauCeti.NumberTheory.ModularForms.Petersson.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fricke and Atkin–Lehner operators are Petersson-unitary

The Fricke matrix $`W_N = \begin{pmatrix} 0 & -1 \\ N & 0 \end{pmatrix}` normalises $`\Gamma_1(N)`,
and an Atkin–Lehner matrix $`W_Q` for an exact divisor $`Q \parallel N` normalises both
$`\Gamma_0(N)` and $`\Gamma_1(N)`. Their determinants are $`N`, respectively $`Q`, so for
$`N \ne 1`, respectively $`Q \ne 1`, they do not lie in $`\operatorname{SL}_2(\mathbb{Z})`. Slashing
both arguments of the Petersson product by such a matrix of determinant $`D` multiplies the product
by $`D^{k - 2}` ({name}`TauCeti.CuspForm.peterssonInnerCosets_slash_of_inv_conjAct_eq`), and the
arithmetic normalization $`\mathcal{W}_Q = (\sqrt{Q})^{2 - k} \cdot (\cdot \mid[k] W_Q)` is exactly
the one that cancels this factor: the normalizer is real and its square is $`Q^{2 - k}`. So the
normalized operators are *unitary* for the Petersson product,

```
⟪𝒲_N f, 𝒲_N g⟫ = ⟪f, g⟫   on S_k(Γ₁(N)),        ⟪𝒲_Q f, 𝒲_Q g⟫ = ⟪f, g⟫   on S_k(Γ₀(N)).
```

Combined with the square laws $`\mathcal{W}_N^2 = (-1)^k` and $`\mathcal{W}_Q^2 = 1`, unitarity
gives the adjoints: $`\mathcal{W}_Q` is *self-adjoint* on $`S_k(\Gamma_0(N))`, and $`\mathcal{W}_N`
is self-adjoint up to the sign $`(-1)^k` on $`S_k(\Gamma_1(N))`. Consequently the
Petersson-orthogonal complement of a subspace stable under one of these operators is again stable
under it. That is the form in which the Fricke and Atkin–Lehner operators reach the newforms: the
new subspace is the Petersson-orthogonal complement of the old subspace, so an operator preserving
the old subspace preserves the new one, and on a newform of trivial nebentypus multiplicity one then
turns $`\mathcal{W}_Q f` into a multiple $`\pm f` — the Atkin–Lehner sign.

## Main results

* {forward}`TauCeti.peterssonInnerCosets_frickeOperatorCusp`: the raw Fricke operator scales the
  Petersson product by $`N^{k - 2}`.
* {forward}`TauCeti.peterssonInnerCosets_normalizedFrickeOperatorCusp`: $`\mathcal{W}_N` is unitary.
* {forward}`TauCeti.peterssonInnerCosets_normalizedFrickeOperatorCusp_left`: its adjoint is
  $`(-1)^k \cdot \mathcal{W}_N`.
* {forward}`TauCeti.normalizedFrickeOperatorCusp_mem_peterssonOrthogonal`: the orthogonal
  complement of a $`\mathcal{W}_N`-stable subspace is $`\mathcal{W}_N`-stable.
* {forward}`TauCeti.Nat.IsExactDivisor.peterssonInnerCosets_atkinLehnerOperatorCusp`: the raw
  Atkin–Lehner operator scales the Petersson product by $`Q^{k - 2}`.
* {forward}`TauCeti.peterssonInnerCosets_atkinLehnerOperatorGamma1Cusp`: the same scaling law for an
  arbitrary choice of Atkin–Lehner matrix acting on $`S_k(\Gamma_1(N))`.
* {forward}`TauCeti.peterssonInnerCosets_atkinLehnerNormalizer_smul_atkinLehnerOperatorGamma1Cusp`:
  so the normalized operator $`(\sqrt{Q})^{2 - k} \cdot W_Q` on $`S_k(\Gamma_1(N))` is unitary.
* {forward}`TauCeti.Nat.IsExactDivisor.peterssonInnerCosets_normalizedAtkinLehnerOperatorCusp`:
  $`\mathcal{W}_Q` is unitary.
* {forward}`TauCeti.Nat.IsExactDivisor.peterssonInnerCosets_normalizedAtkinLehnerOperatorCusp_left`:
  $`\mathcal{W}_Q` is self-adjoint.
* {forward}`TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_mem_peterssonOrthogonal`:
  the orthogonal complement of a $`\mathcal{W}_Q`-stable subspace is $`\mathcal{W}_Q`-stable.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A First Course in Modular Forms_], §5.5
  and §5.10.
* Miyake, _Modular forms_, Sections 4.5 and 4.6.
* A. O. L. Atkin and J. Lehner, _Hecke operators on $`\Gamma_0(m)`_, Math. Ann. 185 (1970), 134–160.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup

open scoped MatrixGroups ModularForm ComplexConjugate TauCeti.ExactDivisor

namespace TauCeti

open _root_.CuspForm TauCeti.CuspForm

section Fricke

variable {N : ℕ} [NeZero N]

/-! ### The Fricke operator -/

/-- *The raw Fricke operator scales the Petersson product by $`N^{k - 2}`*:
$`\langle f \mid_k W_N, g \mid_k W_N \rangle = N^{k - 2} \cdot \langle f, g \rangle` on
$`S_k(\Gamma_1(N))`, the determinant of $`W_N = \begin{pmatrix} 0 & -1 \\ N & 0 \end{pmatrix}` being
{lean}`N`. -/
theorem peterssonInnerCosets_frickeOperatorCusp (k : ℤ)
    (f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    peterssonInnerCosets (frickeOperatorCusp k f) (frickeOperatorCusp k g) =
      (N : ℂ) ^ (k - 2) * peterssonInnerCosets f g := by
  rw [peterssonInnerCosets_slash_of_inv_conjAct_eq val_det_frickeGL_pos
    Gamma1_map_inv_conjAct_frickeGL_eq (coe_frickeOperatorCusp f) (coe_frickeOperatorCusp g),
    ← Matrix.GeneralLinearGroup.val_det_apply, val_det_frickeGL, Complex.ofReal_natCast]

/-- *The normalized Fricke operator is Petersson-unitary*:
$`\langle \mathcal{W}_N f, \mathcal{W}_N g \rangle = \langle f, g \rangle` on $`S_k(\Gamma_1(N))`,
in every weight. The normalizer $`(\sqrt{N})^{2 - k}` is real, so it contributes its square
$`N^{2 - k}`, cancelling the factor $`N^{k - 2}` of the raw operator. -/
@[simp]
theorem peterssonInnerCosets_normalizedFrickeOperatorCusp (k : ℤ)
    (f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    peterssonInnerCosets (normalizedFrickeOperatorCusp k f) (normalizedFrickeOperatorCusp k g) =
      peterssonInnerCosets f g := by
  rw [normalizedFrickeOperatorCusp_def, LinearMap.smul_apply, LinearMap.smul_apply,
    peterssonInnerCosets_smul_left, peterssonInnerCosets_smul_right,
    peterssonInnerCosets_frickeOperatorCusp, conj_atkinLehnerNormalizer, ← mul_assoc,
    ← mul_assoc, ← pow_two, atkinLehnerNormalizer_sq_mul (NeZero.ne N), one_mul]

/-- *The Petersson adjoint of the normalized Fricke operator* is $`(-1)^k \cdot \mathcal{W}_N`:
$`\langle \mathcal{W}_N f, g \rangle = (-1)^k \cdot \langle f, \mathcal{W}_N g \rangle` on
$`S_k(\Gamma_1(N))`. Unitarity and the square law $`\mathcal{W}_N^2 = (-1)^k` combine to this; in
even weight $`\mathcal{W}_N` is self-adjoint. -/
theorem peterssonInnerCosets_normalizedFrickeOperatorCusp_left (k : ℤ)
    (f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    peterssonInnerCosets (normalizedFrickeOperatorCusp k f) g =
      (-1 : ℂ) ^ k * peterssonInnerCosets f (normalizedFrickeOperatorCusp k g) := by
  -- write `g` as `𝒲_N ((-1) ^ k • 𝒲_N g)` and use unitarity
  have hg : normalizedFrickeOperatorCusp k ((-1 : ℂ) ^ k • normalizedFrickeOperatorCusp k g) =
      g := by
    rw [map_smul, normalizedFrickeOperatorCusp_normalizedFrickeOperatorCusp_apply, smul_smul,
      ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_smul]
  conv_lhs => rw [← hg]
  rw [peterssonInnerCosets_normalizedFrickeOperatorCusp, peterssonInnerCosets_smul_right]

/-- *The Petersson-orthogonal complement of a $`\mathcal{W}_N`-stable subspace is
$`\mathcal{W}_N`-stable.* The adjoint of $`\mathcal{W}_N` is a scalar multiple of $`\mathcal{W}_N`
itself ({name}`peterssonInnerCosets_normalizedFrickeOperatorCusp_left`), so it preserves {lean}`V`
whenever $`\mathcal{W}_N` does. -/
theorem normalizedFrickeOperatorCusp_mem_peterssonOrthogonal {k : ℤ}
    {V : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)}
    (hV : ∀ f ∈ V, normalizedFrickeOperatorCusp k f ∈ V)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ peterssonOrthogonal V) :
    normalizedFrickeOperatorCusp k f ∈ peterssonOrthogonal V :=
  map_mem_peterssonOrthogonal (S := fun g ↦ (-1 : ℂ) ^ k • normalizedFrickeOperatorCusp k g)
    (fun f g ↦ by rw [peterssonInnerCosets_normalizedFrickeOperatorCusp_left,
      peterssonInnerCosets_smul_right])
    (fun g hg ↦ V.smul_mem _ (hV g hg)) hf

end Fricke

/-! ### The Atkin–Lehner operators -/

variable {N Q : ℕ} [NeZero N] {W : Matrix (Fin 2) (Fin 2) ℤ}

/-- *An Atkin–Lehner operator on $`S_k(\Gamma_1(N))` scales the Petersson product by
$`Q^{k - 2}`.* -/
theorem peterssonInnerCosets_atkinLehnerOperatorGamma1Cusp
    (hQ : 0 < Q) (hQN : Q ∣ N) (hW : IsAtkinLehnerMatrix N Q W)
    (f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.peterssonInnerCosets (atkinLehnerOperatorGamma1Cusp hQ hQN hW k f)
        (atkinLehnerOperatorGamma1Cusp hQ hQN hW k g) =
      (Q : ℂ) ^ (k - 2) * CuspForm.peterssonInnerCosets f g := by
  rw [CuspForm.peterssonInnerCosets_slash_of_inv_conjAct_eq
      (val_det_atkinLehnerGL_pos hQ hW)
      (Gamma1_map_inv_conjAct_atkinLehnerGL_eq hQ hQN hW)
      (coe_atkinLehnerOperatorGamma1Cusp hQ hQN hW f)
      (coe_atkinLehnerOperatorGamma1Cusp hQ hQN hW g),
    ← Matrix.GeneralLinearGroup.val_det_apply, val_det_atkinLehnerGL, Complex.ofReal_natCast]

/-- *The normalized Atkin–Lehner operator on $`S_k(\Gamma_1(N))` is Petersson-unitary*:
$`\langle \mathcal{W}_Q f, \mathcal{W}_Q g \rangle = \langle f, g \rangle` for
$`\mathcal{W}_Q = (\sqrt{Q})^{2 - k} \cdot W_Q`, whatever the Atkin–Lehner matrix. The real
normalizer cancels the factor $`Q^{k - 2}` of the raw operator. -/
theorem peterssonInnerCosets_atkinLehnerNormalizer_smul_atkinLehnerOperatorGamma1Cusp
    (hQ : 0 < Q) (hQN : Q ∣ N) (hW : IsAtkinLehnerMatrix N Q W)
    (f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.peterssonInnerCosets
        (atkinLehnerNormalizer Q k • atkinLehnerOperatorGamma1Cusp hQ hQN hW k f)
        (atkinLehnerNormalizer Q k • atkinLehnerOperatorGamma1Cusp hQ hQN hW k g) =
      CuspForm.peterssonInnerCosets f g := by
  rw [CuspForm.peterssonInnerCosets_smul_left, CuspForm.peterssonInnerCosets_smul_right,
    peterssonInnerCosets_atkinLehnerOperatorGamma1Cusp, conj_atkinLehnerNormalizer, ← mul_assoc,
    ← mul_assoc, ← pow_two, atkinLehnerNormalizer_sq_mul hQ.ne', one_mul]

namespace Nat.IsExactDivisor

/-- *The raw Atkin–Lehner operator scales the Petersson product by $`Q^{k - 2}`*:
$`\langle f \mid_k W_Q, g \mid_k W_Q \rangle = Q^{k - 2} \cdot \langle f, g \rangle` on
$`S_k(\Gamma_0(N))`, the determinant of an Atkin–Lehner matrix for {lean}`Q` being {lean}`Q`. -/
theorem peterssonInnerCosets_atkinLehnerOperatorCusp (h : Q ∥ N) (k : ℤ)
    (f g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    peterssonInnerCosets (h.atkinLehnerOperatorCusp k f) (h.atkinLehnerOperatorCusp k g) =
      (Q : ℂ) ^ (k - 2) * peterssonInnerCosets f g := by
  rw [CuspForm.peterssonInnerCosets_slash_of_inv_conjAct_eq (val_det_atkinLehnerGL_pos _ _)
      (Gamma0_map_inv_conjAct_atkinLehnerGL_eq h.pos h.dvd _)
      (h.coe_atkinLehnerOperatorCusp f) (h.coe_atkinLehnerOperatorCusp g),
    ← Matrix.GeneralLinearGroup.val_det_apply, val_det_atkinLehnerGL, Complex.ofReal_natCast]

/-- *The normalized Atkin–Lehner operator is Petersson-unitary*:
$`\langle \mathcal{W}_Q f, \mathcal{W}_Q g \rangle = \langle f, g \rangle` on $`S_k(\Gamma_0(N))`.
The real normalizer $`(\sqrt{Q})^{2 - k}` cancels the factor $`Q^{k - 2}` of the raw operator. -/
@[simp]
theorem peterssonInnerCosets_normalizedAtkinLehnerOperatorCusp (h : Q ∥ N) (k : ℤ)
    (f g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    peterssonInnerCosets (h.normalizedAtkinLehnerOperatorCusp k f)
      (h.normalizedAtkinLehnerOperatorCusp k g) = peterssonInnerCosets f g := by
  rw [normalizedAtkinLehnerOperatorCusp_def, LinearMap.smul_apply, LinearMap.smul_apply,
    peterssonInnerCosets_smul_left, peterssonInnerCosets_smul_right,
    h.peterssonInnerCosets_atkinLehnerOperatorCusp, conj_atkinLehnerNormalizer, ← mul_assoc,
    ← mul_assoc, ← pow_two, atkinLehnerNormalizer_sq_mul h.ne_zero, one_mul]

/-- *The normalized Atkin–Lehner operator is Petersson self-adjoint*:
$`\langle \mathcal{W}_Q f, g \rangle = \langle f, \mathcal{W}_Q g \rangle` on $`S_k(\Gamma_0(N))`, a
unitary involution being its own adjoint. -/
theorem peterssonInnerCosets_normalizedAtkinLehnerOperatorCusp_left (h : Q ∥ N) (k : ℤ)
    (f g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    peterssonInnerCosets (h.normalizedAtkinLehnerOperatorCusp k f) g =
      peterssonInnerCosets f (h.normalizedAtkinLehnerOperatorCusp k g) := by
  conv_lhs => rw [← h.normalizedAtkinLehnerOperatorCusp_normalizedAtkinLehnerOperatorCusp_self k g]
  exact h.peterssonInnerCosets_normalizedAtkinLehnerOperatorCusp k f _

/-- *The Petersson-orthogonal complement of a $`\mathcal{W}_Q`-stable subspace is
$`\mathcal{W}_Q`-stable*, $`\mathcal{W}_Q` being self-adjoint. -/
theorem normalizedAtkinLehnerOperatorCusp_mem_peterssonOrthogonal (h : Q ∥ N) {k : ℤ}
    {V : Submodule ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k)}
    (hV : ∀ f ∈ V, h.normalizedAtkinLehnerOperatorCusp k f ∈ V)
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} (hf : f ∈ CuspForm.peterssonOrthogonal V) :
    h.normalizedAtkinLehnerOperatorCusp k f ∈ CuspForm.peterssonOrthogonal V :=
  CuspForm.map_mem_peterssonOrthogonal
    (h.peterssonInnerCosets_normalizedAtkinLehnerOperatorCusp_left k) hV hf

end Nat.IsExactDivisor

end TauCeti
