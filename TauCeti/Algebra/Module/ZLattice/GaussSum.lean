/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.FrickePartner
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.Data.Matrix.DotProduct
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.QuadraticForm.GaussSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Gauss sums of an even lattice

Let $`L` be an even lattice in a real inner product space $`E`, write $`e(x) = \exp(2 \pi i x)`, and
let $`c` be a natural number. For $`a : \mathbb{Z}` the _Gauss sum_ of $`L` is the finite sum

$`G_L(a, c) = \sum_{y \in L / cL} e(a \|y\|^2 / (2c))`,

and for $`m` in the dual lattice $`L^\vee` the _twisted Gauss sum_ is

$`G_L(a, c; m) = \sum_{y \in L / cL} e(a \|y\|^2 / (2c) + \langle y, m \rangle / c)`.

The summand is a function on the quotient $`L / cL` because $`L` is even and $`m \in L^\vee`:
replacing $`y` by $`y + c w` with $`w \in L` changes the argument of $`e` by
$`a \langle y, w \rangle + a c \|w\|^2 / 2 + \langle w, m \rangle \in \mathbb{Z}`. Both hypotheses
are needed: on the odd lattice $`\mathbb{Z} \subseteq \mathbb{R}`, with $`a = c = 1` and $`m = 0`,
the representatives $`0` and $`1` of the single class of $`\mathbb{Z} / \mathbb{Z}` give $`e(0) = 1`
and $`e(1/2) = -1`. They are therefore arguments of the summand {forward}`ZLattice.gaussTerm`: the
evenness of $`L` as a proof, and $`m` as an element of $`L^\vee` rather than of $`E`. Here $`cL` is
the lattice $`(c : \mathbb{R}) \cdot L`, read in $`L` through {name}`Submodule.submoduleOf`, so that
the classes of $`L / cL` are those used to split a theta series of $`L` into theta series of
translates of $`cL`. For a full lattice of rank $`n` and $`c \ne 0` the quotient is finite of order
$`c^n` ({name}`ZLattice.card_quotient_smul_submoduleOf`).

These sums are the arithmetic input to the transformation law of the theta series of an even lattice
under $`\Gamma_0(N)`, where $`N` equal to {name}`ZLattice.level` of $`L` is the level of $`L`: the
least $`N > 0` with $`N \|x\|^2 \in 2\mathbb{Z}` for every $`x \in L^\vee`. Splitting $`L` into
classes modulo $`c` expresses the theta series at a cusp $`a / c` through the twisted Gauss sums,
and two facts proved here reduce them to the untwisted sum. For a multiple $`c` of the level,
$`G_L(a, c; m)` vanishes unless $`m \in L`, by the shift $`y \mapsto y + c w`, $`w \in L^\vee`,
which multiplies the sum by $`e(\langle w, m \rangle)`; and for $`m \in L` and
$`a(d) \equiv 1 (\operatorname{mod}(c))`, completing the square gives
$`G_L(a, c; m) = e(-a d^2 \|m\|^2 / (2c)) G_L(a, c)`.

The reciprocity law for these sums exchanges the modulus and the coefficient and passes to the
dual lattice: its other side is the sum

$`\sum_{y \in L^\vee / cL} e(a \|y\|^2 / (2c))`

over the classes of $`L^\vee` modulo $`cL`, again well defined because $`L` is even. For an integral
full lattice of rank $`n` and $`c \ne 0` the quotient $`L^\vee / cL` is finite with
$`c^n |L^\vee / L| = c^n \det L` elements
({name}`ZLattice.IsIntegral.card_quotient_smul_submoduleOf_dual`). When the coefficient is a
multiple $`N b` of the level, the summand is invariant under the larger lattice $`c L^\vee`, and the
scaling $`y \mapsto \sqrt{N} \cdot y` turns the sum into $`|L^\vee / L|` times the Gauss sum
$`G_{\sqrt{N} \cdot L^\vee}(b, c)` of the Fricke partner $`\sqrt{N} \cdot L^\vee`, which is again an
even lattice.

At an odd modulus both sums are evaluated by the Jacobi symbol of the signed discriminant
$`D_L = (-1)^k \det L` of an even lattice of rank $`2k`, where $`\det L = |L^\vee / L|`. In a
$`\mathbb{Z}`-basis of $`L` with Gram matrix $`B`, the quotient $`L / cL` is
$`(\mathbb{Z} / c)^{2k}` ({name}`Module.Basis.quotientSmulEquivPiZMod`) and $`a \|y\|^2 / 2` is the
quadratic form $`x^T (a B / 2) x`. Since $`2` is invertible modulo an odd $`c`, $`G_L(a, c)` is the
Gauss sum of a quadratic form modulo $`c`
({name}`Matrix.IsSymm.sum_stdAddChar_dotProduct_mulVec_eq_jacobiSym`), and
$`G_L(a, c) = (D_L / c) c^k` when $`c` is prime to $`a` and to $`\det L`. The Fricke partner has
determinant $`N^{2k} / \det L`, which differs from $`\det L` by the square $`(N^k / \det L)^2`, so
the descent gives $`\sum_{y \in L^\vee / aL} e(t \|y\|^2 / (2a)) = \det L \cdot (D_L / a) \cdot a^k`
for an odd $`a` and a multiple $`t` of the level prime to $`a`.

## Main definitions

* {forward}`ZLattice.gaussTerm` with arguments $`L`, hL, $`a`, $`c`, $`m`: the summand
  $`e(a \|y\|^2 / (2c) + \langle y, m \rangle / c)` on $`L / cL`.
* {forward}`ZLattice.gaussSumTwisted` with arguments $`L`, hL, $`a`, $`c`, $`m`: the twisted Gauss
  sum $`G_L(a, c; m)`.
* {forward}`ZLattice.gaussSum` with arguments $`L`, hL, $`a`, $`c`: the Gauss sum $`G_L(a, c)`.
* {forward}`ZLattice.dualGaussTerm` with arguments $`L`, hL, $`a`, $`c`: the summand
  $`e(a \|y\|^2 / (2c))` on $`L^\vee / cL`.
* {forward}`ZLattice.dualGaussSum` with arguments $`L`, hL, $`a`, $`c`: the Gauss sum
  $`\sum_{y \in L^\vee / cL} e(a \|y\|^2 / (2c))`.

## Main statements

* {forward}`ZLattice.norm_gaussSumTwisted_le`: $`\|G_L(a, c; m)\| \le |L / cL|`.
* {forward}`ZLattice.gaussSumTwisted_eq_of_modEq`, {forward}`ZLattice.gaussSum_eq_of_modEq`: the
  Gauss sums depend on $`a` only modulo $`c`.
* {forward}`ZLattice.gaussSumTwisted_one`, {forward}`ZLattice.gaussSum_one`:
  $`G_L(a, 1; m) = G_L(a, 1) = 1`.
* {forward}`ZLattice.gaussSum_comap`: the Gauss sums are invariant under linear isometry
  equivalences.
* {forward}`ZLattice.gaussSumTwisted_orthSum`, {forward}`ZLattice.gaussSum_orthSum`: the Gauss sums
  are multiplicative under orthogonal direct sums, $`G_{L \oplus M}(a, c) = G_L(a, c) G_M(a, c)`.
* {forward}`ZLattice.gaussSumTwisted_eq_zero`: if the level of $`L` divides $`c`, then
  $`G_L(a, c; m) = 0` for $`m \in L^\vee \setminus L`.
* {forward}`ZLattice.gaussSumTwisted_eq_of_mem`: for $`m \in L` and
  $`a(d) \equiv 1 (\operatorname{mod}(c))`, $`G_L(a, c; m) = e(-a d^2 \|m\|^2 / (2c)) G_L(a, c)`.
* {forward}`ZLattice.dualGaussSum_one`: for $`c = 1` the Gauss sum over $`L^\vee / cL` is the sum
  $`\sum_{\gamma \in L^\vee / L} e(a \|\gamma\|^2 / 2)` over the discriminant group.
* {forward}`ZLattice.conj_dualGaussSum`: complex conjugation negates the coefficient of the Gauss
  sum over $`L^\vee / cL`.
* {forward}`ZLattice.dualGaussSum_level_mul`: for an even lattice of level $`N` in a
  finite-dimensional space with $`L^\vee / cL` finite,
  $`\sum_{y \in L^\vee / cL} e(N b \|y\|^2 / (2c)) = |L^\vee / L| \cdot G_{\sqrt{N} \cdot L^\vee}(b, c)`.
* {forward}`ZLattice.dualGaussSum_eq_pow_mul_card_of_dvd`: for an even full lattice of rank $`n` and
  level $`N`, if $`a N \mid t` then
  $`\sum_{y \in L^\vee / aL} e(t \|y\|^2 / (2a)) = a^n |L^\vee / L|`.
* {forward}`ZLattice.IsEven.gaussSum_eq_jacobiSym`: for odd $`c` prime to $`a` and to $`\det L`,
  $`G_L(a, c) = (D_L / c) c^k`.
* {forward}`ZLattice.IsEven.dualGaussSum_eq_jacobiSym`: for odd $`a` and a multiple $`t` of the
  level prime to $`a`,
  $`\sum_{y \in L^\vee / aL} e(t \|y\|^2 / (2a)) = \det L \cdot (D_L / a) \cdot a^k`.

## References

* B. Schoeneberg, _Elliptic Modular Functions_, Springer, 1974, Chapter IX.
* J. Milnor and D. Husemoller, _Symmetric Bilinear Forms_, Springer, 1973, Appendix 4.
-/

public section

open Complex Module Submodule
open scoped Pointwise Real RealInnerProductSpace

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The summand -/

section GaussTerm

/-- The argument of $`e` in the twisted Gauss summand, at $`v + c w`: the change from {lean}`v` is
$`a \langle v, w \rangle + a c \|w\|^2 / 2 + \langle w, m \rangle`. -/
private theorem gaussArg_add_smul (a : ℝ) {c : ℝ} (hc : c ≠ 0) (m v w : E) :
    (a * ‖v + c • w‖ ^ 2 / 2 + ⟪v + c • w, m⟫) / c =
      (a * ‖v‖ ^ 2 / 2 + ⟪v, m⟫) / c + (a * ⟪v, w⟫ + a * (c * ‖w‖ ^ 2) / 2 + ⟪w, m⟫) := by
  rw [norm_add_sq_real, norm_smul, inner_add_left, inner_smul_left, inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]
  field_simp
  ring

variable (L : Submodule ℤ E)

/-- The summand $`e(a \|y\|^2 / (2c) + \langle y, m \rangle / c)` of the twisted Gauss sums of an
even lattice {lean}`L`, as a function of the class $`y \in L / cL`. It is well defined because
{lean}`L` is even and $`m \in L^\vee`; both are therefore arguments. -/
noncomputable def gaussTerm (hL : IsEven L) (a : ℤ) (c : ℕ) (m : dual L)
    (y : L ⧸ ((c : ℝ) • L).submoduleOf L) : ℂ :=
  Quotient.liftOn' y
    (fun v : L => cexp (2 * π * I * (((a * ‖(v : E)‖ ^ 2 / 2 + ⟪(v : E), (m : E)⟫) / c : ℝ) : ℂ)))
    fun v₁ v₂ h => by
      obtain ⟨w, hw⟩ := mem_smul_submoduleOf_iff.mp (quotientRel_def _ |>.mp h)
      obtain rfl : v₁ = v₂ + c • w := by rw [hw]; abel
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
      obtain ⟨i, hi⟩ := isIntegral_iff.mp hL.isIntegral _ v₂.property _ w.property
      obtain ⟨j, hj⟩ := isEven_iff.mp hL _ w.property
      obtain ⟨k, hk⟩ := mem_dual.mp m.property _ w.property
      -- The argument changes by `a ⟪v₂, w⟫ + a c ‖w‖² / 2 + ⟪w, m⟫`, an integer.
      have hint : (a : ℝ) * i + a * (c * (2 * j)) / 2 + k = ((a * i + a * c * j + k : ℤ) : ℝ) := by
        push_cast; ring
      simp only [coe_add, Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [gaussArg_add_smul _ hc', hi, hj, real_inner_comm (m : E) (w : E), hk, hint,
        ofReal_add _ ((a * i + a * c * j + k : ℤ) : ℝ), ofReal_intCast,
        exp_two_pi_mul_I_mul_add_intCast]

variable {L}

/-- The Gauss summand of the class of $`v \in L` is
$`e((a \|v\|^2 / 2 + \langle v, m \rangle) / c)`. -/
@[simp]
theorem gaussTerm_mk (hL : IsEven L) (a : ℤ) (c : ℕ) (m : dual L) (v : L) :
    gaussTerm L hL a c m (Submodule.Quotient.mk v) =
      cexp (2 * π * I * (((a * ‖(v : E)‖ ^ 2 / 2 + ⟪(v : E), (m : E)⟫) / c : ℝ) : ℂ)) :=
  (rfl)

/-- The Gauss summand has absolute value $`1`. -/
@[simp]
theorem norm_gaussTerm (hL : IsEven L) (a : ℤ) (c : ℕ) (m : dual L)
    (y : L ⧸ ((c : ℝ) • L).submoduleOf L) : ‖gaussTerm L hL a c m y‖ = 1 := by
  induction y using Submodule.Quotient.induction_on with | H v
  rw [gaussTerm_mk, norm_exp_two_pi_mul_I_mul_ofReal]

end GaussTerm

/-! ### Gauss sums -/

variable (L : Submodule ℤ E)

/-- The twisted Gauss sum
$`G_L(a, c; m) = \sum_{y \in L / cL} e(a \|y\|^2 / (2c) + \langle y, m \rangle / c)` of an even
lattice {lean}`L`, for $`m \in L^\vee`. The quotient $`L / cL` is finite for a full lattice and
$`c \ne 0`.
-/
noncomputable def gaussSumTwisted (hL : IsEven L) (a : ℤ) (c : ℕ)
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (m : dual L) : ℂ :=
  ∑ y, gaussTerm L hL a c m y

/-- The Gauss sum $`G_L(a, c) = \sum_{y \in L / cL} e(a \|y\|^2 / (2c))` of an even lattice
{lean}`L`. -/
noncomputable def gaussSum (hL : IsEven L) (a : ℤ) (c : ℕ)
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] : ℂ :=
  ∑ y, gaussTerm L hL a c 0 y

variable {L} (hL : IsEven L)

theorem gaussSumTwisted_def (a : ℤ) (c : ℕ) [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)]
    (m : dual L) : gaussSumTwisted L hL a c m = ∑ y, gaussTerm L hL a c m y :=
  (rfl)

theorem gaussSum_def (a : ℤ) (c : ℕ) [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] :
    gaussSum L hL a c = ∑ y, gaussTerm L hL a c 0 y :=
  (rfl)

/-- The twisted Gauss sum is bounded by the number of classes of $`L / cL`. -/
theorem norm_gaussSumTwisted_le (a : ℤ) (c : ℕ) [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)]
    (m : dual L) : ‖gaussSumTwisted L hL a c m‖ ≤ Fintype.card (L ⧸ ((c : ℝ) • L).submoduleOf L) :=
  (norm_sum_le _ _).trans_eq <| by simp

/-- The twisted Gauss sum at $`m = 0` is the Gauss sum. -/
@[simp]
theorem gaussSumTwisted_zero (a : ℤ) (c : ℕ) [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] :
    gaussSumTwisted L hL a c 0 = gaussSum L hL a c :=
  (rfl)

/-- The Gauss summand depends on {lean}`a` only modulo {lean}`c`, because
$`\|y\|^2 / 2 \in \mathbb{Z}` on the even lattice {lean}`L`. -/
theorem gaussTerm_eq_of_modEq {a a' : ℤ} {c : ℕ} (h : a ≡ a' [ZMOD c]) (m : dual L)
    (y : L ⧸ ((c : ℝ) • L).submoduleOf L) : gaussTerm L hL a c m y = gaussTerm L hL a' c m y := by
  induction y using Submodule.Quotient.induction_on with | H v
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp h.symm
  obtain ⟨j, hj⟩ := isEven_iff.mp hL _ v.property
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  -- Replacing `a'` by `a' + c t` changes the argument by the integer `t j`, as `‖v‖² = 2 j`.
  have harg : (((a' + c * t : ℤ) : ℝ) * ‖(v : E)‖ ^ 2 / 2 + ⟪(v : E), (m : E)⟫) / c =
      (a' * ‖(v : E)‖ ^ 2 / 2 + ⟪(v : E), (m : E)⟫) / c + ((t * j : ℤ) : ℝ) := by
    rw [hj]; push_cast; field_simp; ring
  rw [gaussTerm_mk, gaussTerm_mk, ht, harg, ofReal_add _ ((t * j : ℤ) : ℝ), ofReal_intCast,
    exp_two_pi_mul_I_mul_add_intCast]

/-- The twisted Gauss sums depend on {lean}`a` only modulo {lean}`c`. -/
theorem gaussSumTwisted_eq_of_modEq {a a' : ℤ} {c : ℕ} (h : a ≡ a' [ZMOD c])
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (m : dual L) :
    gaussSumTwisted L hL a c m = gaussSumTwisted L hL a' c m :=
  Finset.sum_congr rfl fun y _ => gaussTerm_eq_of_modEq hL h m y

/-- The Gauss sums depend on {lean}`a` only modulo {lean}`c`. -/
theorem gaussSum_eq_of_modEq {a a' : ℤ} {c : ℕ} (h : a ≡ a' [ZMOD c])
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] : gaussSum L hL a c = gaussSum L hL a' c :=
  gaussSumTwisted_eq_of_modEq hL h 0

/-- For $`c = 1` the quotient $`L / cL` is trivial and the twisted Gauss sum is $`1`. -/
@[simp]
theorem gaussSumTwisted_one (a : ℤ) [Fintype (L ⧸ (((1 : ℕ) : ℝ) • L).submoduleOf L)]
    (m : dual L) : gaussSumTwisted L hL a 1 m = 1 := by
  have : Subsingleton (L ⧸ (((1 : ℕ) : ℝ) • L).submoduleOf L) :=
    Submodule.Quotient.subsingleton_iff.mpr <| eq_top_iff.mpr fun v _ =>
      mem_smul_submoduleOf_iff.mpr ⟨v, one_smul ℕ v⟩
  rw [gaussSumTwisted_def, Fintype.sum_subsingleton _ (Submodule.Quotient.mk 0), gaussTerm_mk]
  simp

/-- For $`c = 1` the Gauss sum is $`1`. -/
@[simp]
theorem gaussSum_one (a : ℤ) [Fintype (L ⧸ (((1 : ℕ) : ℝ) • L).submoduleOf L)] :
    gaussSum L hL a 1 = 1 :=
  gaussSumTwisted_one hL a 0

/-! ### Invariance under isometries -/

section Isometry

variable (e : F ≃ₗᵢ[ℝ] E) (hL' : IsEven (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap))
  (a : ℤ) (c : ℕ) [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)]
  [Fintype (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap ⧸
    ((c : ℝ) • ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap).submoduleOf
      (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap))]

/-- The twisted Gauss sums are invariant under linear isometry equivalences: pulling {lean}`L` back
along {lean}`e` and the twisting vector along with it does not change $`G_L(a, c; m)`. -/
theorem gaussSumTwisted_comap {m' : dual (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap)}
    {m : dual L} (hm : (m : E) = e m') :
    gaussSumTwisted (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) hL' a c m' =
      gaussSumTwisted L hL a c m := by
  let φ := ZLattice.comap_equiv ℝ L e.toLinearEquiv
  have hφ : (((c : ℝ) • L).submoduleOf L).map (φ : L →ₗ[ℤ] _) =
      ((c : ℝ) • ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap).submoduleOf
        (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) := by
    ext x
    simp only [mem_map, mem_smul_submoduleOf_iff, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨φ w, (map_nsmul φ c w).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨c • φ.symm w, ⟨φ.symm w, rfl⟩, by simp⟩
  refine (Fintype.sum_equiv (Submodule.Quotient.equiv _ _ φ hφ).toEquiv _ _ fun y => ?_).symm
  induction y using Submodule.Quotient.induction_on with | H v
  rw [LinearEquiv.coe_toEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    gaussTerm_mk, gaussTerm_mk, LinearEquiv.coe_toLinearMap, ZLattice.comap_equiv_apply, hm]
  simp only [LinearIsometryEquiv.coe_symm_toLinearEquiv, LinearIsometryEquiv.norm_map]
  rw [← e.inner_map_map, e.apply_symm_apply]

/-- The Gauss sums are invariant under linear isometry equivalences. -/
theorem gaussSum_comap :
    gaussSum (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) hL' a c = gaussSum L hL a c :=
  gaussSumTwisted_comap hL e hL' a c (by simp)

end Isometry

/-! ### Orthogonal direct sums -/

section OrthSum

variable {M : Submodule ℤ F} (hM : IsEven M) (a : ℤ) (c : ℕ)

variable [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] [Fintype (M ⧸ ((c : ℝ) • M).submoduleOf M)]
  [Fintype (orthSum L M ⧸ ((c : ℝ) • orthSum L M).submoduleOf (orthSum L M))]

/-- The twisted Gauss sums are multiplicative under orthogonal direct sums: for
$`m \in (L \oplus M)^\vee` with components $`m_1 \in L^\vee` and $`m_2 \in M^\vee`,
$`G_{L \oplus M}(a, c; m) = G_L(a, c; m_1) G_M(a, c; m_2)`. -/
theorem gaussSumTwisted_orthSum {m : dual (orthSum L M)} {m₁ : dual L} {m₂ : dual M}
    (hm : (m : WithLp 2 (E × F)) = WithLp.toLp 2 ((m₁ : E), (m₂ : F))) :
    gaussSumTwisted (orthSum L M) (isEven_orthSum_iff.mpr ⟨hL, hM⟩) a c m =
      gaussSumTwisted L hL a c m₁ * gaussSumTwisted M hM a c m₂ := by
  rw [gaussSumTwisted_def, gaussSumTwisted_def, gaussSumTwisted_def, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (quotientSmulOrthSumEquiv L M c).toEquiv _ _ fun y => ?_
  induction y using Submodule.Quotient.induction_on with | H x
  simp only [LinearEquiv.coe_toEquiv, quotientSmulOrthSumEquiv_mk, gaussTerm_mk,
    coe_orthSumEquivProd_apply_fst, coe_orthSumEquivProd_apply_snd, hm,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
  rw [← exp_add]
  congr 1
  push_cast
  ring

/-- The Gauss sums are multiplicative under orthogonal direct sums:
$`G_{L \oplus M}(a, c) = G_L(a, c) G_M(a, c)`. -/
theorem gaussSum_orthSum :
    gaussSum (orthSum L M) (isEven_orthSum_iff.mpr ⟨hL, hM⟩) a c =
      gaussSum L hL a c * gaussSum M hM a c :=
  gaussSumTwisted_orthSum hL hM a c rfl

end OrthSum

/-! ### Vanishing and completing the square -/

/-- For a multiple {lean}`c` of the level of {lean}`L`, that is, $`c \|x\|^2 \in 2\mathbb{Z}` for
every $`x \in L^\vee`, the twisted Gauss sum $`G_L(a, c; m)` vanishes unless $`m \in L`. Indeed
{lean}`c • L^∨ ≤ L`, and shifting the summation variable by $`c w`, $`w \in L^\vee`, multiplies the
sum by $`e(\langle w, m \rangle)`; as {lean}`L = (L^∨)^∨`, some $`w \in L^\vee` has
$`\langle w, m \rangle \notin \mathbb{Z}` when $`m \notin L`. -/
theorem gaussSumTwisted_eq_zero [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]
    (a : ℤ) {c : ℕ} [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)]
    (hc : level L ∣ c) {m : dual L} (hm : (m : E) ∉ L) :
    gaussSumTwisted L hL a c m = 0 := by
  have : NeZero c := ⟨by
    rintro rfl
    have h0 : (((0 : ℕ) : ℝ) • L).submoduleOf L = ⊥ := by
      ext x; simp [Submodule.submoduleOf]
    have hfin : Finite L := Finite.of_equiv _ (Submodule.quotEquivOfEqBot _ h0).toEquiv
    have hL0 : L = ⊥ := by
      refine bot_unique fun x hx ↦ ?_
      have : HasUniqueDiv E := .of_isTorsionFree ℝ E
      have : IsAddTorsionFree L := inferInstanceAs (IsAddTorsionFree L.toAddSubgroup)
      simpa using congrArg Subtype.val (isOfFinAddOrder_of_finite (⟨x, hx⟩ : L)).eq_zero'
    have hspan : (Submodule.span ℝ (L : Set E)) = ⊤ := IsZLattice.span_top
    rw [hL0] at hspan
    have hm0 : (m : E) = 0 := by
      have : (m : E) ∈ (⊤ : Submodule ℝ E) := trivial
      rw [← hspan] at this
      simpa using this
    exact hm (hm0 ▸ L.zero_mem)⟩
  obtain ⟨w, hw, hwm⟩ : ∃ w ∈ dual L, ∀ k : ℤ, ⟪(m : E), w⟫ ≠ k := by
    by_contra! h
    exact hm ((dual_dual L).le (mem_dual.mpr h))
  have hcw : (c : ℝ) • w ∈ L := by
    obtain ⟨k, hk⟩ := hc
    rw [hk, Nat.cast_smul_eq_nsmul, mul_comm, mul_smul]
    exact L.nsmul_mem (level_nsmul_mem hw) k
  let u : L := ⟨(c : ℝ) • w, hcw⟩
  -- Shifting by the class of `c w ∈ L` multiplies every term by `e(⟪m, w⟫)`.
  have hshift (y : L ⧸ ((c : ℝ) • L).submoduleOf L) :
      gaussTerm L hL a c m (y + Submodule.Quotient.mk u) =
        cexp (2 * π * I * (⟪(m : E), w⟫ : ℂ)) * gaussTerm L hL a c m y := by
    induction y using Submodule.Quotient.induction_on with | H v
    obtain ⟨i, hi⟩ := mem_dual.mp hw _ v.property
    obtain ⟨j, hj⟩ := level_dvd_iff.mp hc w hw
    -- The argument changes by `⟪m, w⟫` plus the integer `a ⟪v, w⟫ + a c ‖w‖² / 2 = a i + a j`.
    have harg (x : ℝ) : x + (a * i + a * (2 * j) / 2 + ⟪(m : E), w⟫) =
        (x + ⟪(m : E), w⟫) + ((a * i + a * j : ℤ) : ℝ) := by
      push_cast; ring
    rw [← Submodule.Quotient.mk_add, gaussTerm_mk, gaussTerm_mk, coe_add,
      gaussArg_add_smul _ (Nat.cast_ne_zero.mpr (NeZero.ne c)), real_inner_comm w (v : E), hi, hj,
      real_inner_comm (m : E) w, harg, ofReal_add _ ((a * i + a * j : ℤ) : ℝ), ofReal_intCast,
      exp_two_pi_mul_I_mul_add_intCast, ofReal_add, mul_add, exp_add, mul_comm]
  have hne : cexp (2 * π * I * (⟪(m : E), w⟫ : ℂ)) ≠ 1 := by
    rw [Ne, exp_eq_one_iff]
    rintro ⟨k, hk⟩
    refine hwm k (ofReal_injective ?_)
    rw [ofReal_intCast]
    have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    exact mul_left_cancel₀ this (hk.trans (mul_comm _ _))
  have h : gaussSumTwisted L hL a c m =
      cexp (2 * π * I * (⟪(m : E), w⟫ : ℂ)) * gaussSumTwisted L hL a c m := by
    rw [gaussSumTwisted_def, Finset.mul_sum,
      ← Equiv.sum_comp (Equiv.addRight (Submodule.Quotient.mk u)) (gaussTerm L hL a c m)]
    exact Finset.sum_congr rfl fun y _ => hshift y
  by_contra h0
  exact hne (mul_eq_right₀ h0 |>.mp h.symm)

/-- *Completing the square.* For $`m \in L` and $`a(d) \equiv 1 (\operatorname{mod}(c))`, the
twisted Gauss sum is a multiple of the untwisted one:
$`G_L(a, c; m) = e(-a d^2 \|m\|^2 / (2c)) G_L(a, c)`. The shift $`y \mapsto y + d m` turns
$`e(a \|y\|^2 / (2c))` into $`e(a d^2 \|m\|^2 / (2c))` times the twisted summand. -/
theorem gaussSumTwisted_eq_of_mem {a d : ℤ} {c : ℕ} [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)]
    (had : a * d ≡ 1 [ZMOD c]) {m : dual L} (hm : (m : E) ∈ L) :
    gaussSumTwisted L hL a c m =
      cexp (-(2 * π * I * ((a * d ^ 2 * ‖(m : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ))) *
        gaussSum L hL a c := by
  let u : L := d • ⟨m, hm⟩
  have hterm (y : L ⧸ ((c : ℝ) • L).submoduleOf L) :
      gaussTerm L hL a c 0 (y + Submodule.Quotient.mk u) =
        cexp (2 * π * I * ((a * d ^ 2 * ‖(m : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
          gaussTerm L hL a c m y := by
    induction y using Submodule.Quotient.induction_on with | H v
    rw [← Submodule.Quotient.mk_add, gaussTerm_mk, gaussTerm_mk, ← exp_add, ← mul_add,
      ← ofReal_add]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp had.symm
    obtain ⟨i, hi⟩ := mem_dual.mp m.property _ v.property
    have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    have had' : (a : ℝ) * d = 1 + c * t := by exact_mod_cast ht
    have huv : ((v + u : L) : E) = v + (d : ℝ) • (m : E) := by
      simp [u, ← Int.cast_smul_eq_zsmul ℝ]
    have harg : (a * ‖(v : E) + (d : ℝ) • (m : E)‖ ^ 2 / 2) / c =
        a * d ^ 2 * ‖(m : E)‖ ^ 2 / (2 * c) + (a * ‖(v : E)‖ ^ 2 / 2 + ⟪(v : E), (m : E)⟫) / c +
          ((t * i : ℤ) : ℝ) := by
      rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm, hi]
      push_cast
      field_simp
      linear_combination (2 * (i : ℝ)) * had'
    rw [huv, ZeroMemClass.coe_zero, inner_zero_right, add_zero, harg,
      ofReal_add _ ((t * i : ℤ) : ℝ), ofReal_intCast, exp_two_pi_mul_I_mul_add_intCast]
  have h : gaussSum L hL a c =
      cexp (2 * π * I * ((a * d ^ 2 * ‖(m : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
        gaussSumTwisted L hL a c m := by
    rw [gaussSum_def, gaussSumTwisted_def, Finset.mul_sum,
      ← Equiv.sum_comp (Equiv.addRight (Submodule.Quotient.mk u)) (gaussTerm L hL a c 0)]
    exact Finset.sum_congr rfl fun y _ => hterm y
  rw [h, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-! ### Gauss sums over $`L^\vee / cL` -/

section DualGaussSum

variable (L) in
/-- The summand $`e(a \|y\|^2 / (2c))` of the Gauss sums of an even lattice {lean}`L` over
$`L^\vee / cL`, as a function of the class {lean}`y`. It is well defined because {lean}`L` is even:
replacing $`y \in L^\vee` by $`y + c w` with $`w \in L` changes the argument of $`e` by the integer
$`a \langle y, w \rangle + a c \|w\|^2 / 2`. -/
noncomputable def dualGaussTerm (hL : IsEven L) (a : ℤ) (c : ℕ)
    (y : dual L ⧸ ((c : ℝ) • L).submoduleOf (dual L)) : ℂ :=
  Quotient.liftOn' y (fun v : dual L => cexp (2 * π * I * ((a * ‖(v : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ)))
    fun v₁ v₂ h => by
      rw [quotientRel_def, submoduleOf, Submodule.mem_comap, subtype_apply,
        mem_smul_pointwise_iff_exists] at h
      obtain ⟨w, hw, hvw⟩ := h
      have hv : (v₁ : E) = v₂ + (c : ℝ) • w := by rw [hvw, AddSubgroupClass.coe_sub]; abel
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      obtain ⟨k, hk⟩ := mem_dual.mp v₂.property w hw
      obtain ⟨j, hj⟩ := isEven_iff.mp hL w hw
      -- The argument changes by `a ⟪v₂, w⟫ + a c ‖w‖² / 2 = a k + a c j`, an integer.
      have harg : a * ‖(v₂ : E) + (c : ℝ) • w‖ ^ 2 / (2 * c) =
          a * ‖(v₂ : E)‖ ^ 2 / (2 * c) + ((a * k + a * c * j : ℤ) : ℝ) := by
        rw [norm_add_sq_real, norm_smul, inner_smul_right, hk, Real.norm_eq_abs, mul_pow, sq_abs,
          hj]
        push_cast
        field_simp
        ring
      rw [hv, harg, ofReal_add _ ((a * k + a * c * j : ℤ) : ℝ), ofReal_intCast,
        exp_two_pi_mul_I_mul_add_intCast]

/-- The dual Gauss summand of the class of $`v \in L^\vee` is $`e(a \|v\|^2 / (2c))`. -/
@[simp]
theorem dualGaussTerm_mk (a : ℤ) (c : ℕ) (v : dual L) :
    dualGaussTerm L hL a c (Submodule.Quotient.mk v) =
      cexp (2 * π * I * ((a * ‖(v : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) :=
  (rfl)

variable (L) in
/-- The Gauss sum $`\sum_{y \in L^\vee / cL} e(a \|y\|^2 / (2c))` of an even lattice {lean}`L` over
the classes of its dual lattice modulo $`cL`. For a full lattice of rank $`n` and $`c \ne 0` the
quotient is finite of order $`c^n |L^\vee / L|`
({name}`ZLattice.IsIntegral.card_quotient_smul_submoduleOf_dual`). -/
noncomputable def dualGaussSum (hL : IsEven L) (a : ℤ) (c : ℕ)
    [Fintype (dual L ⧸ ((c : ℝ) • L).submoduleOf (dual L))] : ℂ :=
  ∑ y, dualGaussTerm L hL a c y

theorem dualGaussSum_def (a : ℤ) (c : ℕ) [Fintype (dual L ⧸ ((c : ℝ) • L).submoduleOf (dual L))] :
    dualGaussSum L hL a c = ∑ y, dualGaussTerm L hL a c y :=
  (rfl)

/-- For $`c = 1` the Gauss sum over $`L^\vee / cL` is the sum
$`\sum_{\gamma \in L^\vee / L} e(a \|\gamma\|^2 / 2)` over the discriminant group, computed with any
function {lean}`f` on $`L^\vee / L` taking the value $`e(a \|v\|^2 / 2)` at the class of each
$`v \in L^\vee`. -/
theorem dualGaussSum_one (a : ℤ) [Fintype (dual L ⧸ (((1 : ℕ) : ℝ) • L).submoduleOf (dual L))]
    [Fintype (DiscriminantGroup L)] (f : DiscriminantGroup L → ℂ)
    (hf : ∀ v : dual L,
      f (Submodule.Quotient.mk v) = cexp (2 * π * I * ((a * ‖(v : E)‖ ^ 2 / 2 : ℝ) : ℂ))) :
    dualGaussSum L hL a 1 = ∑ γ, f γ := by
  have h : (((1 : ℕ) : ℝ) • L).submoduleOf (dual L) = L.submoduleOf (dual L) := by
    rw [Nat.cast_one, one_smul]
  rw [dualGaussSum_def]
  refine Fintype.sum_equiv (Submodule.quotEquivOfEq _ _ h).toEquiv _ _ fun y ↦ ?_
  induction y using Submodule.Quotient.induction_on with | H v
  rw [LinearEquiv.coe_toEquiv, Submodule.quotEquivOfEq_mk, hf, dualGaussTerm_mk, Nat.cast_one,
    mul_one]

/-- Complex conjugation negates the coefficient of the Gauss sum over $`L^\vee / cL`:
$`\operatorname{conj}(\sum_y e(a \|y\|^2 / (2c))) = \sum_y e(-a \|y\|^2 / (2c))`. -/
@[simp]
theorem conj_dualGaussSum (a : ℤ) (c : ℕ)
    [Fintype (dual L ⧸ ((c : ℝ) • L).submoduleOf (dual L))] :
    starRingEnd ℂ (dualGaussSum L hL a c) = dualGaussSum L hL (-a) c := by
  rw [dualGaussSum_def, dualGaussSum_def, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  induction y using Submodule.Quotient.induction_on with | H v
  rw [dualGaussTerm_mk, dualGaussTerm_mk, ← exp_conj]
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I]
  congr 1
  push_cast
  ring

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- The descent to the Fricke partner $`M = \sqrt{N} \cdot L^\vee`, with {lean}`M` kept abstract.
The summand $`e(N b \|y\|^2 / (2c))` is invariant under translation by $`c L^\vee`, the scaling
$`x \mapsto \sqrt{N} \cdot x` induces a surjection $`L^\vee / cL \to M / cM` under which the
summands correspond, and its fibres are copies of $`c L^\vee / cL \cong L^\vee / L`. -/
private theorem dualGaussSum_level_mul_aux (b : ℤ) (c : ℕ)
    [Fintype (dual L ⧸ ((c : ℝ) • L).submoduleOf (dual L))] {M : Submodule ℤ E}
    (hM : M = √(level L : ℝ) • dual L) (hMe : IsEven M)
    [Fintype (M ⧸ ((c : ℝ) • M).submoduleOf M)] :
    dualGaussSum L hL (level L * b) c = Nat.card (DiscriminantGroup L) * gaussSum M hMe b c := by
  have hN : (0 : ℝ) < level L := Nat.cast_pos.mpr hL.isIntegral.level_pos
  have : NeZero √(level L : ℝ) := ⟨(Real.sqrt_pos.mpr hN).ne'⟩
  have : DiscreteTopology M := by subst hM; infer_instance
  have : IsZLattice ℝ M := by subst hM; infer_instance
  -- The scaling `L^∨ → M`, `x ↦ √N • x`, followed by the reduction modulo `cM`.
  let g : dual L →ₗ[ℤ] M := LinearMap.codRestrict M
    (DistribSMul.toLinearMap ℤ E √(level L : ℝ) ∘ₗ (dual L).subtype)
    fun x => hM ▸ smul_mem_pointwise_smul _ _ _ x.property
  -- `g` is a local definition, so its values are computed by unfolding it.
  have hg (x : dual L) : (g x : E) = √(level L : ℝ) • (x : E) := (rfl)
  let f₀ := (((c : ℝ) • M).submoduleOf M).mkQ ∘ₗ g
  have hle : ((c : ℝ) • L).submoduleOf (dual L) ≤ LinearMap.ker f₀ := by
    intro x hx
    rw [submoduleOf, Submodule.mem_comap, subtype_apply, mem_smul_pointwise_iff_exists] at hx
    obtain ⟨w, hw, hwx⟩ := hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Submodule.Quotient.mk_eq_zero,
      submoduleOf, Submodule.mem_comap, subtype_apply, hg, ← hwx, smul_comm, hM]
    exact smul_mem_pointwise_smul _ _ _ <| smul_mem_pointwise_smul _ _ _ <|
      isIntegral_iff_le_dual.mp hL.isIntegral hw
  let f := (((c : ℝ) • L).submoduleOf (dual L)).liftQ f₀ hle
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨⟨m, hm⟩, rfl⟩ := mkQ_surjective _ z
    obtain ⟨x, hx, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp (hM ▸ hm)
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
  -- The kernel of `f` has `|L^∨ / L|` elements, by counting `L^∨ / cL` and `M / cM`.
  have hker : Nat.card f.toAddMonoidHom.ker = Nat.card (DiscriminantGroup L) := by
    have hcard := f.toAddMonoidHom.natCard_preimage_of_surjective hf Set.univ
    rw [Set.preimage_univ, Nat.card_univ, Nat.card_univ,
      hL.isIntegral.card_quotient_smul_submoduleOf_dual, card_quotient_smul_submoduleOf] at hcard
    have hpos : 0 < c ^ finrank ℝ E := card_quotient_smul_submoduleOf M c ▸ Nat.card_pos
    exact (Nat.eq_of_mul_eq_mul_left hpos hcard).symm
  have hterm (y : dual L ⧸ ((c : ℝ) • L).submoduleOf (dual L)) :
      dualGaussTerm L hL (level L * b) c y = gaussTerm M hMe b c 0 (f.toAddMonoidHom y) := by
    induction y using Submodule.Quotient.induction_on with | H v
    rw [LinearMap.toAddMonoidHom_coe, liftQ_apply, dualGaussTerm_mk, LinearMap.comp_apply,
      mkQ_apply, gaussTerm_mk, hg, ZeroMemClass.coe_zero, inner_zero_right, add_zero, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hN.le]
    push_cast
    ring_nf
  rw [dualGaussSum_def, gaussSum_def, Fintype.sum_congr _ _ hterm,
    AddMonoidHom.sum_comp_of_surjective f.toAddMonoidHom hf, hker, nsmul_eq_mul]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- *Descent to the Fricke partner.* Let {lean}`L` be an even lattice of level $`N` in a
finite-dimensional space {lean}`E`, with $`L^\vee / cL` finite, which forces {lean}`L` to span
{lean}`E` ({name}`ZLattice.span_eq_top_of_finite_quotient_smul_submoduleOf_dual`), so that {lean}`L`
is an even full lattice. For a coefficient $`N b` divisible by the level, the Gauss sum over
$`L^\vee / cL` is $`|L^\vee / L|` times the Gauss sum of the Fricke partner
$`\sqrt{N} \cdot L^\vee`:
$`\sum_{y \in L^\vee / cL} e(N b \|y\|^2 / (2c)) = |L^\vee / L| \cdot G_{\sqrt{N} \cdot L^\vee}(b, c)`.
Here $`|L^\vee / L| = \det L` ({name}`ZLattice.IsIntegral.det_eq_card_discriminantGroup`), and the
right side is a sum over $`L^\vee / c L^\vee`, read on the scaled lattice $`\sqrt{N} \cdot L^\vee`.
-/
theorem dualGaussSum_level_mul (b : ℤ) (c : ℕ)
    [Fintype (dual L ⧸ ((c : ℝ) • L).submoduleOf (dual L))]
    [Fintype ((√(level L : ℝ) • dual L : Submodule ℤ E) ⧸
      ((c : ℝ) • (√(level L : ℝ) • dual L)).submoduleOf (√(level L : ℝ) • dual L))] :
    dualGaussSum L hL (level L * b) c =
      Nat.card (DiscriminantGroup L) *
        gaussSum (√(level L : ℝ) • dual L) (isEven_sqrt_level_smul_dual L) b c := by
  have := hL.discreteTopology
  have : IsZLattice ℝ L := ⟨span_eq_top_of_finite_quotient_smul_submoduleOf_dual (c : ℝ)⟩
  exact dualGaussSum_level_mul_aux hL b c rfl _

/-- *The trivial dual Gauss sum.* Let {lean}`L` be an even full lattice of rank $`n` and level $`N`.
If $`a N` divides {lean}`t`, then every summand $`e(t \|y\|^2 / (2a))` is $`1`, since
$`N \|y\|^2 / 2 \in \mathbb{Z}` for $`y \in L^\vee`, and the Gauss sum over $`L^\vee / aL` is its
number of classes: $`\sum_{y \in L^\vee / aL} e(t \|y\|^2 / (2a)) = a^n |L^\vee / L|`. -/
theorem dualGaussSum_eq_pow_mul_card_of_dvd {t : ℤ} {a : ℕ}
    [Fintype (dual L ⧸ ((a : ℝ) • L).submoduleOf (dual L))] (h : (a * level L : ℤ) ∣ t) :
    dualGaussSum L hL t a = a ^ finrank ℝ E * Nat.card (DiscriminantGroup L) := by
  obtain ⟨s, rfl⟩ := h
  have hterm (y : dual L ⧸ ((a : ℝ) • L).submoduleOf (dual L)) :
      dualGaussTerm L hL (a * level L * s) a y = 1 := by
    induction y using Submodule.Quotient.induction_on with | H v
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨j, hj⟩ := exists_level_mul_norm_sq_eq v.property
    -- The argument of `e` is `s N ‖v‖² / 2 = s j`, an integer.
    have harg : ((a * level L * s : ℤ) : ℝ) * ‖(v : E)‖ ^ 2 / (2 * a) = ((s * j : ℤ) : ℝ) := by
      have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
      rw [show ((a * level L * s : ℤ) : ℝ) * ‖(v : E)‖ ^ 2 / (2 * a) =
          s * ((level L : ℝ) * ‖(v : E)‖ ^ 2) / 2 by push_cast; field_simp, hj]
      push_cast
      ring
    rw [dualGaussTerm_mk, harg, ofReal_intCast, mul_comm, exp_int_mul_two_pi_mul_I]
  rw [dualGaussSum_def, Fintype.sum_congr _ _ hterm, Finset.sum_const, Finset.card_univ,
    nsmul_one, ← Nat.card_eq_fintype_card, hL.isIntegral.card_quotient_smul_submoduleOf_dual]
  norm_cast

end DualGaussSum

/-! ### Evaluation at an odd modulus -/

section OddModulus

open Matrix

/-- If $`2 u = (c + 1) a`, the Gauss summand of $`v \in L` is $`e(u \langle v, v \rangle / c)`: as
$`\|v\|^2 = \langle v, v \rangle` is even,
$`u \langle v, v \rangle / c - a \|v\|^2 / (2c) = a \|v\|^2 / 2 \in \mathbb{Z}`. -/
private theorem gaussTerm_mk_eq_stdAddChar {a u : ℤ} {c : ℕ} [NeZero c]
    (hu : 2 * u = (c + 1) * a) (v : L) :
    gaussTerm L hL a c 0 (Submodule.Quotient.mk v) =
      ZMod.stdAddChar ((u * hL.isIntegral.integralForm v v : ℤ) : ZMod c) := by
  obtain ⟨j, hj⟩ := isEven_iff.mp hL _ v.property
  have hv : hL.isIntegral.integralForm v v = 2 * j := Int.cast_injective (α := ℝ) <| by
    rw [IsIntegral.integralForm_cast, real_inner_self_eq_norm_sq, hj]
    push_cast
    ring
  have hu' : 2 * (u : ℂ) = (c + 1) * a := by exact_mod_cast hu
  have harg : 2 * π * I * ((u * hL.isIntegral.integralForm v v : ℤ) : ℂ) / c =
      2 * π * I * ((((a * ‖(v : E)‖ ^ 2 / 2 + ⟪(v : E), ((0 : dual L) : E)⟫) / c : ℝ) : ℂ) +
        ((a * j : ℤ) : ℂ)) := by
    have hc : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
    rw [ZeroMemClass.coe_zero, inner_zero_right, add_zero, hj, hv]
    push_cast
    field_simp
    linear_combination (j : ℂ) * hu'
  rw [ZMod.stdAddChar_coe, gaussTerm_mk, harg, exp_two_pi_mul_I_mul_add_intCast]

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- *Gauss sums of an even lattice at an odd modulus.* Let {lean}`L` be an even full lattice of even
rank $`2k`, and {lean}`c` an odd modulus prime to {lean}`a` and to $`\det L = |L^\vee / L|`. With
the Jacobi symbol $`(\cdot / c)`,
$`G_L(a, c) = \sum_{y \in L / cL} e(a \|y\|^2 / (2c)) = ((-1)^k \det L / c) c^k`. -/
theorem IsEven.gaussSum_eq_jacobiSym {k : ℕ} (hk : finrank ℝ E = 2 * k) {a : ℤ} {c : ℕ}
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (hc : Odd c) (ha : IsCoprime a c)
    (hdet : IsCoprime (Nat.card (DiscriminantGroup L) : ℤ) c) :
    gaussSum L hL a c =
      jacobiSym ((-1) ^ k * Nat.card (DiscriminantGroup L)) c * (c : ℂ) ^ k := by
  classical
  have : NeZero c := ⟨hc.pos.ne'⟩
  -- In a `ℤ`-basis `b` of `L` with integral Gram matrix `G`, the class of `v` has coordinates
  -- `x = b.repr v` modulo `c`, and `⟪v, v⟫ = xᵀ G x`.
  let b := Free.chooseBasis ℤ L
  let G := LinearMap.BilinForm.toMatrix b hL.isIntegral.integralForm
  let F := b.quotientSmulEquivPiZMod c
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = 2 * k := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, hk]
  -- `u = (c + 1) a / 2` is `a / 2` modulo `c`, and the summand is `e(xᵀ (u G) x / c)`.
  obtain ⟨r, hr⟩ := id hc
  obtain ⟨u, hu₀⟩ : ∃ u : ℤ, u = (r + 1) * a := ⟨_, rfl⟩
  have hterm (y : L ⧸ ((c : ℝ) • L).submoduleOf L) : gaussTerm L hL a c 0 y =
      ZMod.stdAddChar (F y ⬝ᵥ (u • G).map (Int.cast : ℤ → ZMod c) *ᵥ F y) := by
    induction y using Submodule.Quotient.induction_on with | H v
    have hFv : F (Submodule.Quotient.mk v) = fun i ↦ (b.repr v i : ZMod c) :=
      funext (b.quotientSmulEquivPiZMod_mk c v)
    have hq : u * hL.isIntegral.integralForm v v = b.repr v ⬝ᵥ (u • G) *ᵥ b.repr v := by
      rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b, smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    -- Reduce `xᵀ (u G) x` modulo `c` entrywise.
    rw [gaussTerm_mk_eq_stdAddChar hL (u := u) (by rw [hu₀, hr]; push_cast; ring), hq, hFv,
      intCast_dotProduct_mulVec]
  -- The Gauss sum of `x ↦ xᵀ (u G) x` modulo `c`, with `det (u G) = u^(2k) det G` and
  -- `det G = |L^∨ / L|`.
  have hu : IsCoprime u c := by
    refine hu₀ ▸ IsCoprime.mul_left ⟨2, -1, ?_⟩ ha
    rw [hr]
    push_cast
    ring
  have hdetG : (u • G).det = u ^ (2 * k) * Nat.card (DiscriminantGroup L) := by
    rw [Matrix.det_smul, hcard, hL.isIntegral.det_toMatrix_integralForm b]
  have hG : (u • G).IsSymm := Matrix.IsSymm.smul
    ((LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).2 hL.isIntegral.isSymm_integralForm) u
  rw [gaussSum_def, Fintype.sum_bijective F F.bijective _
      (fun z ↦ ZMod.stdAddChar (z ⬝ᵥ (u • G).map (Int.cast : ℤ → ZMod c) *ᵥ z)) hterm,
    hG.sum_stdAddChar_dotProduct_mulVec_eq_jacobiSym hcard hc
      (hdetG ▸ hu.pow_left.mul_left hdet), hdetG,
    TauCeti.jacobiSym_mul_pow_two_mul_mul_of_isCoprime hu]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- *The dual Gauss sum at an odd modulus.* Let {lean}`L` be an even lattice of level $`N` in a
finite-dimensional space of even dimension $`\operatorname{finrank}(\mathbb{R}, E) = 2k`, with
$`L^\vee / aL` finite, which forces {lean}`L` to span {lean}`E`
({name}`ZLattice.span_eq_top_of_finite_quotient_smul_submoduleOf_dual`), so that {lean}`L` is an
even full lattice of rank $`2k`. Let {lean}`a` be an odd modulus and {lean}`t` a multiple of $`N`
prime to {lean}`a`. With the Jacobi symbol $`(\cdot / a)` and the signed discriminant
$`D_L = (-1)^k \det L`, where $`\det L = |L^\vee / L|`,
$`\sum_{y \in L^\vee / aL} e(t \|y\|^2 / (2a)) = \det L \cdot (D_L / a) \cdot a^k`. At $`t = -c`,
for a multiple $`c` of the level prime to {lean}`a`, this evaluates the side over $`L^\vee / aL` of
the reciprocity law for the Gauss sums $`G_L(a, c)`. -/
theorem IsEven.dualGaussSum_eq_jacobiSym {k : ℕ} (hk : finrank ℝ E = 2 * k) {t : ℤ} {a : ℕ}
    [Fintype (dual L ⧸ ((a : ℝ) • L).submoduleOf (dual L))] (ha : Odd a)
    (hN : (level L : ℤ) ∣ t) (ht : IsCoprime t a) :
    dualGaussSum L hL t a = Nat.card (DiscriminantGroup L) *
      jacobiSym ((-1) ^ k * Nat.card (DiscriminantGroup L)) a * (a : ℂ) ^ k := by
  have := hL.discreteTopology
  have : IsZLattice ℝ L := ⟨span_eq_top_of_finite_quotient_smul_submoduleOf_dual (a : ℝ)⟩
  have : NeZero a := ⟨ha.pos.ne'⟩
  obtain ⟨s, rfl⟩ := hN
  -- The sum descends to the Fricke partner `L' = √N • L^∨`, an even full lattice.
  have : NeZero √(level L : ℝ) :=
    ⟨(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL.isIntegral.level_pos)).ne'⟩
  set D := Nat.card (DiscriminantGroup L)
  set D' := Nat.card (DiscriminantGroup (√(level L : ℝ) • dual L))
  -- `det L · det L' = N^(2k)`, so `det L'` is prime to `a` and `det L' ≡ det L` up to a square.
  have hDD' : (D : ℤ) * D' = (level L : ℤ) ^ (2 * k) := by
    borelize E
    have h : (D : ℝ) * D' = (level L : ℝ) ^ (2 * k) := by
      rw [← hL.isIntegral.det_eq_card_discriminantGroup,
        ← (isIntegral_sqrt_level_smul_dual (L := L)).det_eq_card_discriminantGroup,
        det_sqrt_level_smul_dual, hk]
      field_simp [(det_pos L).ne']
    exact_mod_cast h
  have hNa : IsCoprime ((level L : ℤ) ^ k) a := ht.of_mul_left_left.pow_left
  have hDD'a : IsCoprime ((D : ℤ) * D') a := by rw [hDD', pow_mul']; exact hNa.pow_left
  have hJ : jacobiSym ((-1) ^ k * D') a = jacobiSym ((-1) ^ k * D) a := by
    rw [← TauCeti.jacobiSym_sq_mul_of_isCoprime hDD'a.of_mul_left_left,
      ← TauCeti.jacobiSym_sq_mul_of_isCoprime hNa ((-1) ^ k * D)]
    congr 1
    linear_combination (-1) ^ k * (D : ℤ) * hDD'
  rw [dualGaussSum_level_mul hL s a,
    (isEven_sqrt_level_smul_dual L).gaussSum_eq_jacobiSym hk ha ht.of_mul_left_right
      hDD'a.of_mul_left_right, hJ, mul_assoc]

end OddModulus

end ZLattice
