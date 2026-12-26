/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.UnitaryModel
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix elements of the irreducible representations of $`\operatorname{SU}(2)`

The matrix element $`D^j_{m'm}(g) = \langle e_{m'}, T^j(g) e_m \rangle`
({forward}`TauCeti.SU2.matrixElement`) is read in the unitary model
{forward_lean}`TauCeti.SU2.unitaryModel d` of spin $`j = d / 2`, whose $`i`-th basis vector is the
normalized monomial $`e_i = z_1^i z_2^{d-i} / \sqrt{i! (d - i)!}` with magnetic quantum number
$`m = i - d / 2`. These are Wigner's $`D`-functions in Edmonds's convention: the inner product is
conjugate linear in its first argument, so $`D_{m'm}` is the conjugate of the matrix coefficient
$`g \mapsto \langle T(g) e_m, e_{m'} \rangle`.

Since $`T(g)` substitutes $`z_1 \mapsto g_{00} z_1 + g_{10} z_2` and
$`z_2 \mapsto g_{01} z_1 + g_{11} z_2`, the binomial expansion of
$`(g_{00} z_1 + g_{10} z_2)^k (g_{01} z_1 + g_{11} z_2)^{d-k}` writes every matrix element as an
explicit polynomial in the four entries of $`g` ({forward}`TauCeti.SU2.matrixElement_eq_entrySum`).
This is the formula from which the matrix elements in Euler angles and their expressions through
Jacobi and Legendre polynomials are computed. In spin $`1/2` it recovers the defining
representation. The group law, unitarity and the action of the torus and of the centre $`\{\pm 1\}`
on the matrix elements follow from the corresponding properties of the unitary model. Since the
centre acts by $`(-1)^d`, for even $`d` the unitary model factors through the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)`.

## Main definitions

* {forward}`TauCeti.SU2.matrixElement`: the matrix element $`D^j_{m'm}(g)` of spin $`j = d / 2`.
* {forward}`TauCeti.SU2.entrySum`: the polynomial in the entries of a $`2 \times 2` matrix that
  computes it.

## Main results

* {forward}`TauCeti.SU2.unitaryModel_single`: the basis expansion
  $`T(g) e_m = \sum_{m'} D_{m'm}(g) e_{m'}`.
* {forward}`TauCeti.SU2.matrixElement_eq_entrySum`: the explicit polynomial formula for
  $`D^j_{m'm}(g)`.
* {forward}`TauCeti.SU2.matrixElement_spinHalf`: in spin $`1/2` the matrix of $`T(g)` is $`g`.
* {forward}`TauCeti.SU2.matrixElement_last_last`: the highest-weight element
  $`D^j_{jj}(g) = g_{00}^{2j}`.
* {forward}`TauCeti.SU2.matrixElement_mul`: the group law $`D(gh) = D(g) D(h)`.
* {forward}`TauCeti.SU2.matrixElement_inv`: unitarity, $`D_{m'm}(g^{-1}) = \overline{D_{mm'}(g)}`.
* {forward}`TauCeti.SU2.sum_conj_matrixElement_mul_matrixElement`,
  {forward}`TauCeti.SU2.sum_matrixElement_mul_conj_matrixElement`: the columns and the rows of
  $`D(g)` are orthonormal.
* {forward}`TauCeti.SU2.matrixElement_torusExp_pi_mul`: the centre element $`-1` acts by $`(-1)^d`.
* {forward}`TauCeti.SU2.exists_unitaryModel_eq_comp_pauliRotation`: for even $`d` there is a
  continuous unitary representation $`\rho` of $`\operatorname{SO}(3)` with
  $`\rho(\operatorname{pauliRotation}(g)) = T(g)`, so the
  unitary model factors through the double cover {name}`TauCeti.SU2.toSO3`.

## References

* A. R. Edmonds, _Angular Momentum in Quantum Mechanics_, Princeton University Press, 1957, §4.1,
  (4.1.5), p. 54, (4.1.10), p. 55, and p. 56: the matrix elements and their spinor computation;
  (4.1.13), p. 56: spin one half; §4.2, (4.2.1), p. 59: the centre.
* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §6.3.1, p. 280, (3): the matrix elements as polynomials in the entries of $`g`,
  in the opposite indexing.
-/

public section

open MvPolynomial Finset
open scoped InnerProductSpace Nat ComplexConjugate Real

namespace TauCeti

namespace SU2

variable (d : ℕ)

/-- *The matrix element* $`D^j_{m'm}(g) = \langle e_{m'}, T^j(g) e_m \rangle` of the unitary model
of spin $`j = d / 2`, with $`m' = i - d / 2` and $`m = k - d / 2`. -/
noncomputable def matrixElement (i k : Fin (d + 1)) (g : SU2) : ℂ :=
  ⟪EuclideanSpace.single i (1 : ℂ), unitaryModel d g (EuclideanSpace.single k 1)⟫_ℂ

theorem matrixElement_def (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g =
      ⟪EuclideanSpace.single i (1 : ℂ), unitaryModel d g (EuclideanSpace.single k 1)⟫_ℂ :=
  (rfl)

/-- The matrix element $`D_{m'm}(g)` is the $`m'`-th coordinate of $`T(g) e_m`. -/
theorem matrixElement_eq_apply (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g = unitaryModel d g (EuclideanSpace.single k 1) i := by
  simp [matrixElement_def, EuclideanSpace.inner_single_left]

/-- The matrix element $`D_{m'm}(g)` is the $`m'`-th coordinate of $`g e_m` in the weight-basis
model {lean}`TauCeti.SU2.symPowerModel d`, rescaled by $`\sqrt{i! (d - i)!} / \sqrt{k! (d - k)!}`.
-/
theorem matrixElement_eq_monomialNorm_div_mul_symPowerModel_apply (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g = ((monomialNorm d i / monomialNorm d k : ℝ) : ℂ) *
      symPowerModel d g (EuclideanSpace.single k 1) i := by
  simp only [matrixElement_eq_apply, unitaryModel_apply, monomialScale_apply,
    monomialScale_symm_single, map_smul, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_div]
  ring

/-- *The basis expansion* $`T(g) e_m = \sum_{m'} D_{m'm}(g) e_{m'}`. -/
theorem unitaryModel_single (g : SU2) (k : Fin (d + 1)) :
    unitaryModel d g (EuclideanSpace.single k 1) =
      ∑ i, matrixElement d i k g • EuclideanSpace.single i 1 := by
  conv_lhs => rw [← (EuclideanSpace.basisFun _ ℂ).sum_repr (unitaryModel d g _)]
  simp [matrixElement_eq_apply]

/-- The matrix element is the conjugate of the matrix coefficient
$`g \mapsto \langle T(g) e_m, e_{m'} \rangle`. -/
theorem matrixElement_eq_conj_matrixCoeff (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g =
      conj (ContRepresentation.matrixCoeff (unitaryModel d) (continuous_unitaryModel d)
        (EuclideanSpace.single k 1) (EuclideanSpace.single i 1) g) := by
  simp [matrixElement_def]

/-- The matrix coefficient $`\langle T(g) e_m, e_{m'} \rangle` is the conjugate of the matrix
element $`D_{m'm}(g)`. -/
theorem inner_unitaryModel_single_single (i k : Fin (d + 1)) (g : SU2) :
    ⟪unitaryModel d g (EuclideanSpace.single k 1), EuclideanSpace.single i 1⟫_ℂ =
      conj (matrixElement d i k g) := by
  rw [matrixElement_def, inner_conj_symm]

/-- *The entry polynomial* of the matrix elements: the polynomial
$`\sum_s \frac{\sqrt{i! (d - i)! j! (d - j)!} A_{00}^{s+i+j-d} A_{01}^{d-j-s} A_{10}^{d-i-s} A_{11}^s}{s! (s + i + j - d)! (d - j - s)! (d - i - s)!}`
in the entries of {lean}`A`, summed over the $`s` for which every exponent is a natural number. -/
noncomputable def entrySum (i j : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ s ∈ range (d + 1),
    if d ≤ s + i + j ∧ s + i ≤ d ∧ s + j ≤ d then
      ((√(i ! * (d - i)! * j ! * (d - j)!) /
          (s ! * (s + i + j - d)! * (d - j - s)! * (d - i - s)!) : ℝ) : ℂ) *
        A 0 0 ^ (s + i + j - d) * A 0 1 ^ (d - j - s) * A 1 0 ^ (d - i - s) * A 1 1 ^ s
    else 0

theorem entrySum_def (i j : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i j A = ∑ s ∈ range (d + 1),
      if d ≤ s + i + j ∧ s + i ≤ d ∧ s + j ≤ d then
        ((√(i ! * (d - i)! * j ! * (d - j)!) /
            (s ! * (s + i + j - d)! * (d - j - s)! * (d - i - s)!) : ℝ) : ℂ) *
          A 0 0 ^ (s + i + j - d) * A 0 1 ^ (d - j - s) * A 1 0 ^ (d - i - s) * A 1 1 ^ s
      else 0 :=
  (rfl)

/-- The factorial coefficient of {name}`entrySum` as a product of binomial coefficients,
rescaled by the ratio of monomial norms, on the summation support. -/
theorem entrySum_coeff_eq_choose {i k s : ℕ}
    (h : d ≤ s + i + k ∧ s + i ≤ d ∧ s + k ≤ d) :
    (√(i ! * (d - i)! * k ! * (d - k)!) /
      (s ! * (s + i + k - d)! * (d - k - s)! * (d - i - s)!) : ℝ) =
    √(i ! * (d - i)!) / √(k ! * (d - k)!) *
      (k.choose (s + i + k - d) * (d - k).choose (d - k - s) : ℕ) := by
  have hp : k - (s + i + k - d) = d - i - s := by omega
  have hr : d - k - (d - k - s) = s := by omega
  have hv : √(k ! * (d - k)! : ℝ) ^ 2 = k ! * (d - k)! := Real.sq_sqrt (by positivity)
  have hv0 : √(k ! * (d - k)! : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Nat.cast_mul, Nat.cast_choose ℝ (by omega : s + i + k - d ≤ k),
    Nat.cast_choose ℝ (Nat.sub_le _ _), hp, hr,
    show (i ! * (d - i)! * k ! * (d - k)! : ℝ) = (i ! * (d - i)!) * (k ! * (d - k)!) by ring,
    Real.sqrt_mul (by positivity)]
  field_simp
  rw [hv]

/-- The coefficients of {name}`entrySum`, read off the expansion of
$`(A_{00} z_1 + A_{10} z_2)^k (A_{01} z_1 + A_{11} z_2)^{d-k}`: the term of index $`s` is the
coefficient of $`A_{00}^l A_{10}^{k-l} A_{01}^{i-l} A_{11}^{d-k-(i-l)}` with $`l = s + i + k - d`.
-/
private theorem entrySum_eq_sum_range {i k : ℕ} (hk : k ≤ d)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i k A = ((√(i ! * (d - i)!) / √(k ! * (d - k)!) : ℝ) : ℂ) *
      ∑ l ∈ range (k + 1), if l ≤ i ∧ i - l ≤ d - k then
        k.choose l * (d - k).choose (i - l) * A 0 0 ^ l * A 1 0 ^ (k - l) * A 0 1 ^ (i - l) *
          A 1 1 ^ (d - k - (i - l)) else 0 := by
  rw [entrySum_def, ← sum_filter, ← sum_filter, mul_sum]
  refine sum_nbij' (fun s ↦ s + i + k - d) (fun l ↦ d - k - (i - l)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_range] at hs ⊢
    omega
  · intro l hl
    simp only [mem_filter, mem_range] at hl ⊢
    omega
  · intro s hs
    simp only [mem_filter, mem_range] at hs
    omega
  · intro l hl
    simp only [mem_filter, mem_range] at hl
    omega
  · intro s hs
    simp only [mem_filter, mem_range] at hs
    have hp : k - (s + i + k - d) = d - i - s := by omega
    have hq : i - (s + i + k - d) = d - k - s := by omega
    have hr : d - k - (d - k - s) = s := by omega
    simp only [entrySum_coeff_eq_choose d hs.2, hp, hq, hr]
    push_cast
    ring

/-- *The explicit polynomial formula*: $`D^j_{m'm}(g)` is the polynomial {name}`entrySum` in the
four entries of {lean}`g`. -/
theorem matrixElement_eq_entrySum (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g = entrySum d i k (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  set A := (g : Matrix (Fin 2) (Fin 2) ℂ)
  calc matrixElement d i k g
      -- the matrix element is a rescaled coefficient of the binary form of `T(g) e_k`
      = ((√(i ! * (d - i)!) / √(k ! * (d - k)!) : ℝ) : ℂ) *
          (toBinaryForm d (symPowerModel d g (EuclideanSpace.single k 1))).coeff
            (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (d - i)) := by
        rw [matrixElement_eq_monomialNorm_div_mul_symPowerModel_apply, coeff_toBinaryForm,
          monomialNorm_def, monomialNorm_def]
    -- that binary form is `z₁^k z₂^{d-k}` under the substitution by `gᵀ`
    _ = ((√(i ! * (d - i)!) / √(k ! * (d - k)!) : ℝ) : ℂ) *
          (linearSubst A.transpose (X 0 ^ (k : ℕ) * X 1 ^ (d - k))).coeff
            (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (k + (d - k) - i)) := by
        rw [Nat.add_sub_cancel' k.is_le, toBinaryForm_symPowerModel, toBinaryForm_single,
          polynomialMonomial_of_le (Nat.sub_le _ _), Nat.sub_sub_self k.is_le,
          polynomialAction_eq_linearSubst_transpose]
    -- its coefficients are the binomial expansion, reindexed to Edmonds's summation variable
    _ = entrySum d i k A := by
        rw [coeff_linearSubst_X_pow_mul_X_pow, entrySum_eq_sum_range d k.is_le]
        simp only [Matrix.transpose_apply]

/-- *Spin one half is the defining representation.* In the order $`i = 1, 0` of the magnetic
quantum numbers $`m = 1/2, -1/2`, the matrix of $`T^{1/2}(g)` is {lean}`g`. -/
theorem matrixElement_spinHalf (i j : Fin 2) (g : SU2) :
    matrixElement 1 i j g = (g : Matrix (Fin 2) (Fin 2) ℂ) (Fin.rev i) (Fin.rev j) := by
  rw [matrixElement_eq_entrySum]
  fin_cases i <;> fin_cases j <;> simp [entrySum_def, sum_range_succ]

/-- *The highest-weight matrix element.* $`D^j_{jj}(g) = g_{00}^{2j}`, the {lean}`d`-th power of the
top-left entry of {lean}`g`, where $`j = d / 2`. -/
theorem matrixElement_last_last (g : SU2) :
    matrixElement d (Fin.last d) (Fin.last d) g = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ d := by
  rw [matrixElement_eq_entrySum, entrySum_def, Fin.val_last, sum_eq_single 0]
  · have h : (0 : ℝ) < (d ! : ℝ) := by positivity
    simp [← sq, Real.sqrt_sq h.le, h.ne']
  · intro s _ hs
    exact ite_eq_right (by omega)
  · simp

/-! ### The group law, unitarity and the centre -/

/-- The matrix elements of the identity form the identity matrix. -/
@[simp]
theorem matrixElement_one (i j : Fin (d + 1)) :
    matrixElement d i j 1 = if i = j then 1 else 0 := by
  simp [matrixElement_def, EuclideanSpace.inner_single_left]

/-- *The group law* $`D(gh) = D(g) D(h)`. -/
theorem matrixElement_mul (i j : Fin (d + 1)) (g h : SU2) :
    matrixElement d i j (g * h) = ∑ k, matrixElement d i k g * matrixElement d k j h := by
  rw [matrixElement_def, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    unitaryModel_single, map_sum, inner_sum]
  simp [inner_smul_right, matrixElement_def, mul_comm]

/-- *Unitarity*: $`D_{m'm}(g^{-1}) = \overline{D_{mm'}(g)}`. -/
@[simp]
theorem matrixElement_inv (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j g⁻¹ = conj (matrixElement d j i g) := by
  rw [matrixElement_def, (isUnitary_unitaryModel d).inner_map_right, inv_inv, matrixElement_def,
    inner_conj_symm]

/-- The columns of $`D(g)` are orthonormal. -/
theorem sum_conj_matrixElement_mul_matrixElement (i j : Fin (d + 1)) (g : SU2) :
    ∑ k, conj (matrixElement d k i g) * matrixElement d k j g = if i = j then 1 else 0 := by
  simp_rw [← matrixElement_inv, ← matrixElement_mul, inv_mul_cancel, matrixElement_one]

/-- The rows of $`D(g)` are orthonormal. -/
theorem sum_matrixElement_mul_conj_matrixElement (i j : Fin (d + 1)) (g : SU2) :
    ∑ k, matrixElement d i k g * conj (matrixElement d j k g) = if i = j then 1 else 0 := by
  simp_rw [← matrixElement_inv, ← matrixElement_mul, mul_inv_cancel, matrixElement_one]

/-- The torus is diagonal in the matrix elements:
$`D_{m'm}(\operatorname{diag}(e^{i\theta}, e^{-i\theta}))` is $`e^{2im\theta}` when $`m' = m` and
$`0` otherwise. -/
@[simp]
theorem matrixElement_torusExp (i j : Fin (d + 1)) (θ : ℝ) :
    matrixElement d i j (torusExp θ) =
      if i = j then Complex.exp (2 * magneticWeight d i * θ * Complex.I) else 0 := by
  rw [matrixElement_def, unitaryModel_torusExp_single, inner_smul_right,
    EuclideanSpace.inner_single_left]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- *The centre*: $`\operatorname{torusExp}(\pi) = -1` acts by $`(-1)^d`. -/
theorem matrixElement_torusExp_pi_mul (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j (torusExp π * g) = (-1) ^ d * matrixElement d i j g := by
  simp [matrixElement_mul, exp_two_mul_magneticWeight_mul_pi_mul_I]

/-- *The representations of SO(3).* For even {lean}`d` the unitary model factors through the double
cover {name}`TauCeti.SU2.toSO3`, whose matrix is {name}`TauCeti.pauliRotation`: there is a
continuous unitary representation $`\rho` of $`\operatorname{SO}(3)` with
$`\rho(\operatorname{pauliRotation}(g)) = \operatorname{unitaryModel}(d, g)`. -/
theorem exists_unitaryModel_eq_comp_pauliRotation (hd : Even d) :
    ∃ ρ : ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (EuclideanSpace ℂ (Fin (d + 1))),
      Continuous ρ ∧ ContRepresentation.IsUnitary ρ ∧
        ∀ (g : SU2) (hg : pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g)
            ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ),
          ρ ⟨pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g), hg⟩ =
            unitaryModel d g := by
  have hker : ∀ g ∈ toSO3.ker, (unitaryModel d).toMonoidHom g = 1 := by
    intro g hg
    rcases (toSO3_eq_one_iff g).1 hg with h | h
    · rw [show g = 1 from Subtype.ext h, map_one]
    · rw [show g = torusExp π from Subtype.ext (h.trans coe_torusExp_pi.symm),
        ContRepresentation.toMonoidHom_apply, unitaryModel_torusExp_pi, hd.neg_one_pow, one_smul]
      rw [ContinuousLinearMap.one_def]
  let ψ := QuotientGroup.lift toSO3.ker (unitaryModel d).toMonoidHom hker
  let ρ : ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (EuclideanSpace ℂ (Fin (d + 1))) :=
    .ofMonoidHom (ψ.comp quotientKerToSO3.symm.toMulEquiv.toMonoidHom)
  have hρ : ∀ g : SU2, ρ (toSO3 g) = unitaryModel d g := fun g ↦ by
    have hmk : quotientKerToSO3.symm (toSO3 g) = (g : SU2 ⧸ toSO3.ker) := by
      rw [ContinuousMulEquiv.symm_apply_eq, quotientKerToSO3_mk]
    -- `ofMonoidHom` is the structure constructor; reduce only this wrapper and composition.
    rw [← ContRepresentation.toMonoidHom_apply]
    dsimp only [ρ, MonoidHom.comp_apply]
    simp only [MulEquiv.coe_toMonoidHom, ContinuousMulEquiv.toMulEquiv_eq_coe,
      MulEquiv.coe_toMulEquiv]
    rw [hmk]
    simpa only [ContRepresentation.toMonoidHom_apply] using
      (QuotientGroup.lift_mk toSO3.ker hker g)
  have hψ_mk : ψ ∘ QuotientGroup.mk = unitaryModel d := funext fun g ↦ by
    simpa only [Function.comp_apply, ψ, ContRepresentation.toMonoidHom_apply] using
      (QuotientGroup.lift_mk' toSO3.ker hker g)
  have hψ : Continuous ψ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (by
    rw [hψ_mk]
    exact continuous_unitaryModel d)
  have hρ_cont : Continuous ρ := by
    -- Coercing the `ofMonoidHom` constructor definitionally gives the composite function;
    -- only the structure and homomorphism coercions are reduced here, not the quotient lift.
    exact hψ.comp quotientKerToSO3.symm.continuous
  refine ⟨ρ, hρ_cont,
    (ContRepresentation.isUnitary_iff_norm_map ρ).2 fun h v ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := toSO3_surjective h
    rw [hρ]
    exact (isUnitary_unitaryModel d).norm_map g v
  · rw [← hρ g]
    congr 1
    exact Subtype.ext (coe_toSO3 g).symm

end SU2

end TauCeti
