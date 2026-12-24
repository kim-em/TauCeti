/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Modular
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Fricke
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.SemidirectProduct
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants
import TauCeti.Analysis.SpecialFunctions.Elliptic.TateUniformization
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the complex uniformisation: normalizations, automorphisms and level structures

The lattice invariants of $`\Lambda_z = \mathbb{Z} z + \mathbb{Z}` are
$`g_2(\Lambda_z) = (4 \pi^4 / 3) E_4(z)` and $`g_3(\Lambda_z) = (8 \pi^6 / 27) E_6(z)`
({name}`UpperHalfPlane.g₂_periodPair`, {name}`UpperHalfPlane.g₃_periodPair`), and for $`N \ge 1`,
$`z \mapsto (E_z, 1 / N)` identifies $`\Gamma_1(N) \backslash \mathbb{H}` with the isomorphism
classes of pairs $`(E, P)` of a complex elliptic curve and a point of exact order $`N`
({name}`TauCeti.gamma1QuotientEquivExactOrder`). These checks evaluate both at the places where a
wrong constant or convention would show. The theta function of the Tate curve is checked against the
calibration of the Weil pairing at $`N = 3` in
{module -checked}`TauCeti.Examples.AlgebraicGeometry.EllipticCurve.TateCurve.Theta`.

New facts that hold at every $`z` belong to the library, and the checks here that hold at every $`z`
restate library lemmas. The model of $`E_z` adapted to $`du` has $`c_4 = 16 \pi^4 E_4(z)`, and the
model adapted to $`2 \pi i du` has $`c_4 = E_4(z)` and discriminant $`\Delta(z)`, with no powers of
$`\pi` ({name}`UpperHalfPlane.weierstrassCurve_c₄_periodPair`,
{name}`UpperHalfPlane.weierstrassCurve_c₄_two_pi_I_smul_periodPair`,
{name}`UpperHalfPlane.weierstrassCurve_Δ_two_pi_I_smul_periodPair`). The constants
$`2 \zeta(4) = \pi^4 / 45` and $`2 \zeta(6) = 2 \pi^6 / 945`
({forward (full := TauCeti.Examples.ComplexUniformization.G_four_periodPair)}`G_four_periodPair`,
{forward (full := TauCeti.Examples.ComplexUniformization.G_six_periodPair)}`G_six_periodPair`)
restate {name}`UpperHalfPlane.g₂_periodPair` and {name}`UpperHalfPlane.g₃_periodPair`, and give
$`1728 g_2^3 / (g_2^3 - 27 g_3^2) = 1728 \cdot 64 / (27 \cdot 4096) \cdot E_4^3 / \Delta`
({forward (full := TauCeti.Examples.ComplexUniformization.mul_g₂_pow_three_div_periodPair_eq)}`mul_g₂_pow_three_div_periodPair_eq`),
which is $`E_4^3 / \Delta = j` ({name}`UpperHalfPlane.weierstrassCurve_j_periodPair`) as
$`1728 \cdot 64 = 27 \cdot 4096`
({forward (full := TauCeti.Examples.ComplexUniformization.j_constant)}`j_constant`). The
automorphism $`-1` of $`E_z` fixes $`1 / N` exactly for $`N \le 2`
({name}`UpperHalfPlane.neg_weierstrassPoint_inv_natCast_eq_iff`). For $`N \ge 1` this matches
$`-I \in \Gamma_1(N)`, which holds exactly when $`N \mid 2`
({name}`CongruenceSubgroup.neg_one_mem_Gamma1_iff`). For $`\gamma = S` the marked point
$`(c z + d) / N` of $`E_z` is $`z / N` ({name}`UpperHalfPlane.smul_mk_weierstrassPoint_denom_div`
with {name}`ModularGroup.denom_S`), the Tate point $`q^{1/N} = e^{2\pi i z / N}`
({name}`UpperHalfPlane.complexTateVariableChange_smul_mk_weierstrassPoint` at $`z / N`).

## Main results

* *Without the constants $`2 \zeta(2m)` there is no pole*
  ({forward (full := TauCeti.Examples.ComplexUniformization.tendsto_unnormalized_j_atImInfty)}`tendsto_unnormalized_j_atImInfty`).
  With $`g_2 = 60 E_4` and $`g_3 = 140 E_6`, $`1728 g_2^3 / (g_2^3 - 27 g_3^2)` tends to
  $`1728 \cdot 216000 / (216000 - 529200)` at the cusp, while $`j` has a simple pole there
  ({name}`TauCeti.ModularForm.orderTop_laurentQExpansion_j`).
* *An automorphism of order $`3` at $`N = 3`*
  ({forward (full := TauCeti.Examples.ComplexUniformization.coe_z₀)}`coe_z₀`,
  {forward (full := TauCeti.Examples.ComplexUniformization.coe_γ₀)}`coe_γ₀`,
  {forward (full := TauCeti.Examples.ComplexUniformization.γ₀_mem_Gamma1)}`γ₀_mem_Gamma1`,
  {forward (full := TauCeti.Examples.ComplexUniformization.denom_γ₀_z₀)}`denom_γ₀_z₀`,
  {forward (full := TauCeti.Examples.ComplexUniformization.γ₀_smul_z₀)}`γ₀_smul_z₀`,
  {forward (full := TauCeti.Examples.ComplexUniformization.smul_pointedWeierstrassCurve_z₀)}`smul_pointedWeierstrassCurve_z₀`,
  {forward (full := TauCeti.Examples.ComplexUniformization.orderOf_variableChange_inv_ρ)}`orderOf_variableChange_inv_ρ`).
  The point $`z_0 = 1 / 2 + i \sqrt{3} / 6 = (\rho + 2) / 3` is fixed by
  $`\gamma_0 = \begin{pmatrix} 1 & -1 \\ 3 & -2 \end{pmatrix} \in \Gamma_1(3)`, with
  $`3 z_0 - 2 = \rho`. So the change of variables $`u = \rho^{-1}`, of order $`3`, is an
  automorphism of $`(E_{z_0}, 1 / 3)`, and the threshold $`N \ge 4` for pairs $`(E, P)` with $`P` of
  exact order $`N` to have no automorphism besides the identity is sharp.
* *The constants $`2 \zeta(4)` and $`2 \zeta(6)`*
  ({forward (full := TauCeti.Examples.ComplexUniformization.G_four_periodPair)}`G_four_periodPair`,
  {forward (full := TauCeti.Examples.ComplexUniformization.G_six_periodPair)}`G_six_periodPair`):
  $`G_4(\mathbb{Z} z + \mathbb{Z}) = (\pi^4 / 45) E_4(z)` and
  $`G_6(\mathbb{Z} z + \mathbb{Z}) = (2 \pi^6 / 945) E_6(z)`, so that $`g_2 = 60 G_4` and
  $`g_3 = 140 G_6` are $`(4 \pi^4 / 3) E_4` and $`(8 \pi^6 / 27) E_6`.
* *The constants of $`j` cancel*
  ({forward (full := TauCeti.Examples.ComplexUniformization.mul_g₂_pow_three_div_periodPair_eq)}`mul_g₂_pow_three_div_periodPair_eq`,
  {forward (full := TauCeti.Examples.ComplexUniformization.j_constant)}`j_constant`): the lattice
  formula $`1728 g_2^3 / (g_2^3 - 27 g_3^2)` for $`j` is
  $`1728 \cdot 64 / (27 \cdot 4096) \cdot E_4^3 / \Delta`, and
  $`1728 \cdot 64 = 27 \cdot 4096 = 110592`, so the constant is $`1`.
* *The Fricke involution at $`N = 5` and $`z = i`*
  ({forward (full := TauCeti.Examples.ComplexUniformization.coe_frickeGL_smul_I)}`coe_frickeGL_smul_I`,
  {forward (full := TauCeti.Examples.ComplexUniformization.quotientPointedWeierstrassCurve_I)}`quotientPointedWeierstrassCurve_I`,
  {forward (full := TauCeti.Examples.ComplexUniformization.smul_quotientPointedWeierstrassCurve_I)}`smul_quotientPointedWeierstrassCurve_I`).
  The quotient of $`(E_i, 1 / 5)` by its marked point is marked by $`-i / 5`, and $`u \mapsto i u`
  carries it to $`(E_{i / 5}, 1 / 5)`, where $`i / 5 = w_5 i`.
* *$`\langle4\rangle \ne \langle2\rangle` at $`N = 7`*
  ({forward (full := TauCeti.Examples.ComplexUniformization.unitTwo_inv)}`unitTwo_inv`,
  {forward (full := TauCeti.Examples.ComplexUniformization.val_unitFour_inv_mul_unitTwo_ne)}`val_unitFour_inv_mul_unitTwo_ne`,
  {forward (full := TauCeti.Examples.ComplexUniformization.gamma1QuotientFricke_unitTwo_smul)}`gamma1QuotientFricke_unitTwo_smul`,
  {forward (full := TauCeti.Examples.ComplexUniformization.twoI_mem_fdo)}`twoI_mem_fdo`,
  {forward (full := TauCeti.Examples.ComplexUniformization.unitFour_smul_ne_unitTwo_smul)}`unitFour_smul_ne_unitTwo_smul`).
  The Fricke involution carries $`\langle2\rangle` to $`\langle2^{-1}\rangle = \langle4\rangle`, and
  $`\langle4\rangle` differs from $`\langle2\rangle` on $`\Gamma_1(7) \backslash \mathbb{H}`, at the
  class of $`2 i`, since $`4^{-1} \cdot 2 = 4 \not\equiv \pm1` modulo $`7`, that is,
  $`4 \not\equiv \pm2`.
* *The cusp $`0`*, in the examples at the end. $`(E_{S z}, 1 / N)` is isomorphic to the Tate curve
  at $`q = e^{2\pi i z}` with the point $`q^{1/N}`. The cusp $`S \infty = 0` of $`\Gamma_1(N)` has
  width $`N` ({name}`TauCeti.conj_T_zpow_mem_Gamma1_iff` at $`\gamma = S`), and at it a form $`f` on
  $`\Gamma_1(N)` is a series in $`q^{1/N}`: $`f \mid S` is the sum of its $`q`-expansion of period
  $`N` ({name}`ModularForm.hasSum_qExpansion_translate` at $`\gamma = S`).

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Theorem 1.5.1, §2.4 and §5.5.
* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.3 and §VI.5.
-/

public section

open Complex UpperHalfPlane ModularForm CongruenceSubgroup WeierstrassCurve Filter Topology

open scoped Real MatrixGroups Modular

namespace TauCeti.Examples.ComplexUniformization

/-! ### Without the constants $`2 \zeta(2m)` there is no pole -/

/-- *Without the constants $`2 \zeta(2m)` there is no pole*: with $`g_2 = 60 E_4` and
$`g_3 = 140 E_6`, $`1728 g_2^3 / (g_2^3 - 27 g_3^2)` tends to
$`1728 \cdot 216000 / (216000 - 529200)` at the cusp. The correct constants give
$`j = E_4^3 / \Delta` ({name}`UpperHalfPlane.weierstrassCurve_j_periodPair`), whose Laurent
expansion starts in degree $`-1` ({name}`TauCeti.ModularForm.orderTop_laurentQExpansion_j`). -/
theorem tendsto_unnormalized_j_atImInfty :
    Tendsto (fun z : ℍ ↦
        1728 * (60 * E₄ z) ^ 3 / ((60 * E₄ z) ^ 3 - 27 * (140 * E₆ z) ^ 2)) atImInfty
      (𝓝 (1728 * 216000 / (216000 - 529200))) := by
  have h4 : Tendsto (fun z : ℍ ↦ 60 * E₄ z) atImInfty (𝓝 60) := by
    simpa using (EisensteinSeries.tendsto_E_atImInfty (k := 4)).const_mul (60 : ℂ)
  have h6 : Tendsto (fun z : ℍ ↦ 140 * E₆ z) atImInfty (𝓝 140) := by
    simpa using (EisensteinSeries.tendsto_E_atImInfty (k := 6)).const_mul (140 : ℂ)
  have e : (1728 : ℂ) * 60 ^ 3 / (60 ^ 3 - 27 * 140 ^ 2) = 1728 * 216000 / (216000 - 529200) := by
    norm_num
  rw [← e]
  exact ((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub ((h6.pow 2).const_mul 27)) (by norm_num)

/-! ### An automorphism of order $`3` at $`N = 3` -/

/-- The point $`z_0 = 1 / 2 + i \sqrt{3} / 6` of the upper half-plane. -/
noncomputable def z₀ : ℍ := ⟨1 / 2 + √3 / 6 * I, by simp⟩

/-- The matrix $`\gamma_0 = \begin{pmatrix} 1 & -1 \\ 3 & -2 \end{pmatrix}` of
$`\operatorname{SL}(2, \mathbb{Z})`. -/
def γ₀ : SL(2, ℤ) := ⟨!![1, -1; 3, -2], by norm_num [Matrix.det_fin_two_of]⟩

/-- $`z_0 = (\rho + 2) / 3`, as $`\rho = -1 / 2 + i \sqrt{3} / 2`. -/
theorem coe_z₀ : (z₀ : ℂ) = (ρ + 2) / 3 := by
  norm_num [Complex.ext_iff, z₀, ρ, div_div]

/-- The entries of {name}`γ₀`. -/
theorem coe_γ₀ : (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 3, -2] :=
  (rfl)

/-- $`\gamma_0 = \begin{pmatrix} 1 & -1 \\ 3 & -2 \end{pmatrix}` lies in $`\Gamma_1(3)`. -/
theorem γ₀_mem_Gamma1 : γ₀ ∈ Gamma1 3 := by
  rw [Gamma1_mem]
  decide

/-- *The automorphy factor of {name}`γ₀` at {name}`z₀` is {name}`ρ`*: $`3 z_0 - 2 = \rho`. -/
theorem denom_γ₀_z₀ : denom γ₀ z₀ = ρ := by
  have h₁₀ : (γ₀ 1 0 : ℂ) = 3 := by simp [coe_γ₀]
  have h₁₁ : (γ₀ 1 1 : ℂ) = -2 := by simp [coe_γ₀]
  rw [ModularGroup.denom_apply, h₁₀, h₁₁, coe_z₀]
  ring

/-- *{name}`z₀` is the fixed point of {name}`γ₀`*: $`\gamma_0 z_0 = (z_0 - 1) / \rho`, and
$`z_0 - 1 = \rho z_0` because $`3 z_0 = \rho + 2` and $`\rho^2 + \rho + 1 = 0`. -/
theorem γ₀_smul_z₀ : γ₀ • z₀ = z₀ := by
  have hnum : (algebraMap ℤ ℝ (γ₀ 0 0) : ℂ) * z₀ + (algebraMap ℤ ℝ (γ₀ 0 1) : ℂ) = z₀ - 1 := by
    simp [coe_γ₀, sub_eq_add_neg]
  have hden : (algebraMap ℤ ℝ (γ₀ 1 0) : ℂ) * z₀ + (algebraMap ℤ ℝ (γ₀ 1 1) : ℂ) = ρ := by
    simpa [ModularGroup.denom_apply] using denom_γ₀_z₀
  ext1
  rw [coe_specialLinearGroup_apply, hnum, hden, div_eq_iff (ne_zero ρ), coe_z₀]
  linear_combination (-1 / 3 : ℂ) * ρ_sq

/-- *$`(E_{z_0}, 1 / 3)` has the automorphism $`u = \rho^{-1}`.* Since $`\gamma_0 \in \Gamma_1(3)`
fixes {name}`z₀` with automorphy factor {name}`ρ`, the change of variables $`u = \rho^{-1}`,
multiplication by $`\rho^{-1}` on $`\mathbb{C} / \Lambda_{z_0}`, carries $`(E_{z_0}, 1 / 3)` to
itself ({name}`UpperHalfPlane.smul_pointedWeierstrassCurve_of_mem_Gamma1`). -/
theorem smul_pointedWeierstrassCurve_z₀ :
    (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        z₀.pointedWeierstrassCurve 3 = z₀.pointedWeierstrassCurve 3 := by
  have hC : (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) =
      ⟨(Units.mk0 _ (denom_ne_zero γ₀ z₀))⁻¹, 0, 0, 0⟩ :=
    congrArg (fun u : ℂˣ ↦ (⟨u⁻¹, 0, 0, 0⟩ : VariableChange ℂ)) (Units.ext denom_γ₀_z₀.symm)
  rw [hC, smul_pointedWeierstrassCurve_of_mem_Gamma1 γ₀_mem_Gamma1, γ₀_smul_z₀]

/-- *The automorphism $`u = \rho^{-1}` has order $`3`*: the changes of variables $`(u, 0, 0, 0)`
form a copy of $`\mathbb{C}^x` ({name}`WeierstrassCurve.VariableChange.scaling`), in which {name}`ρ`
has order $`3`, since $`\rho^3 = 1` and $`\rho \ne 1`. -/
theorem orderOf_variableChange_inv_ρ :
    orderOf (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) = 3 := by
  have hρ3 : (ρ : ℂ) ^ 3 = 1 := by linear_combination ((ρ : ℂ) - 1) * ρ_sq
  have hρ1 : (ρ : ℂ) ≠ 1 := fun h ↦ ρ.im_pos.ne' (by rw [← coe_im, h, one_im])
  rw [← VariableChange.scaling_apply, orderOf_injective _
      (Function.LeftInverse.injective (g := VariableChange.scalingHom ℂ) fun _ ↦ by simp),
    orderOf_inv, ← orderOf_units, Units.val_mk0]
  exact orderOf_eq_prime hρ3 hρ1

/-! ### The constants $`2 \zeta(4)`, $`2 \zeta(6)` and those of {name}`j` -/

/-- *$`2 \zeta(4) = \pi^4 / 45`*:
$`G_4(\mathbb{Z} z + \mathbb{Z}) = 2 \zeta(4) E_4(z) = (\pi^4 / 45) E_4(z)`
({name}`UpperHalfPlane.G_periodPair`, {name}`riemannZeta_four`), so that
$`g_2 = 60 G_4 = (4 \pi^4 / 3) E_4`, as in {name}`UpperHalfPlane.g₂_periodPair`. -/
theorem G_four_periodPair (z : ℍ) : z.periodPair.G 4 = π ^ 4 / 45 * E₄ z := by
  rw [G_periodPair z (by norm_num), Nat.cast_ofNat, riemannZeta_four]
  ring

/-- *$`2 \zeta(6) = 2 \pi^6 / 945`*: $`G_6(\mathbb{Z} z + \mathbb{Z}) = (2 \pi^6 / 945) E_6(z)`,
since $`g_3 = 140 G_6` is $`(8 \pi^6 / 27) E_6` ({name}`UpperHalfPlane.g₃_periodPair`). -/
theorem G_six_periodPair (z : ℍ) : z.periodPair.G 6 = 2 * π ^ 6 / 945 * E₆ z := by
  have h := g₃_periodPair z
  rw [PeriodPair.g₃] at h
  linear_combination h / 140

/-- *The constants of {name}`j` before they cancel*: as $`g_2^3 = (64 \pi^{12} / 27) E_4^3` and
$`g_2^3 - 27 g_3^2 = (2 \pi)^{12} \Delta = 4096 \pi^{12} \Delta`, the lattice formula
$`1728 g_2^3 / (g_2^3 - 27 g_3^2)` for the {name}`j`-invariant
({name}`PeriodPair.weierstrassCurve_j`) is $`1728 \cdot 64 / (27 \cdot 4096) \cdot E_4^3 / \Delta`.
-/
theorem mul_g₂_pow_three_div_periodPair_eq (z : ℍ) :
    1728 * z.periodPair.g₂ ^ 3 / (z.periodPair.g₂ ^ 3 - 27 * z.periodPair.g₃ ^ 2) =
      1728 * 64 / (27 * 4096) * (E₄ z ^ 3 / discriminant z) := by
  rw [← PeriodPair.weierstrassCurve_Δ, weierstrassCurve_Δ_periodPair, g₂_periodPair]
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp
  ring

/-- *$`1728 \cdot 64 = 27 \cdot 4096 = 110592`*: the constant $`1728 \cdot 64 / (27 \cdot 4096)` of
{name}`mul_g₂_pow_three_div_periodPair_eq` is $`1`, as in
{name}`UpperHalfPlane.weierstrassCurve_j_periodPair`. -/
theorem j_constant : (1728 * 64 : ℕ) = 110592 ∧ (27 * 4096 : ℕ) = 110592 := by
  norm_num

/-! ### The Fricke involution at $`N = 5` and $`z = i` -/

/-- *$`w_5 i = i / 5`*: the Fricke involution $`w_N z = -1 / (N z)` sends $`i` to $`i / 5`. -/
theorem coe_frickeGL_smul_I : ((frickeGL ℝ 5 • UpperHalfPlane.I : ℍ) : ℂ) = Complex.I / 5 := by
  rw [coe_frickeGL_smul, UpperHalfPlane.coe_I, div_eq_div_iff (by simp) (by norm_num)]
  push_cast
  linear_combination (-5 : ℂ) * I_sq

/-- *The quotient of $`(E_i, 1 / 5)` is marked by $`-i / 5`*: it is the curve of
$`\mathbb{Z} i + \mathbb{Z} / 5` with the point of $`-i / 5`, the image of the point $`-i / 5` of
$`E_i` under the quotient map ({name}`UpperHalfPlane.quotientPointHom_weierstrassPoint`). -/
theorem quotientPointedWeierstrassCurve_I :
    UpperHalfPlane.I.quotientPointedWeierstrassCurve 5 =
      ⟨(UpperHalfPlane.I.quotientPeriodPair 5).weierstrassCurve,
        (UpperHalfPlane.I.quotientPeriodPair 5).weierstrassPoint (-Complex.I / 5)⟩ := by
  rw [quotientPointedWeierstrassCurve_def, UpperHalfPlane.coe_I, Nat.cast_ofNat]

/-- *$`W_5 (E_i, 1 / 5)` is $`(E_{i / 5}, 1 / 5)`*: the change of variables $`u = i`, which is
$`u \mapsto i u` on the uniformizing variable, carries the quotient of $`(E_i, 1 / 5)` by its marked
point, marked by $`-i / 5`, to $`E_{w_5 i} = E_{i / 5}` ({name}`coe_frickeGL_smul_I`) with the point
$`1 / 5`. -/
theorem smul_quotientPointedWeierstrassCurve_I :
    (⟨Units.mk0 Complex.I I_ne_zero, 0, 0, 0⟩ : VariableChange ℂ) •
        UpperHalfPlane.I.quotientPointedWeierstrassCurve 5 =
      (frickeGL ℝ 5 • UpperHalfPlane.I).pointedWeierstrassCurve 5 := by
  have h : (⟨Units.mk0 Complex.I I_ne_zero, 0, 0, 0⟩ : VariableChange ℂ) =
      UpperHalfPlane.I.frickeVariableChange := by
    ext <;> simp [Complex.inv_I]
  rw [h, frickeVariableChange_smul_quotientPointedWeierstrassCurve]

/-! ### Diamond operators at $`N = 7` -/

/-- The unit $`2` of $`\mathbb{Z} / 7\mathbb{Z}`, with inverse $`4` since $`2 \cdot 4 = 8 \equiv 1`.
-/
def unitTwo : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- The unit $`4` of $`\mathbb{Z} / 7\mathbb{Z}`, with inverse $`2`. -/
def unitFour : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩

/-- $`2^{-1} = 4` modulo $`7`. -/
theorem unitTwo_inv : unitTwo⁻¹ = unitFour := by
  decide

/-- *$`4^{-1} \cdot 2 \not\equiv \pm1` modulo $`7`*: it is $`2 \cdot 2 = 4`. This is what separates
$`\langle4\rangle` from $`\langle2\rangle` ({forward}`unitFour_smul_ne_unitTwo_smul`). -/
theorem val_unitFour_inv_mul_unitTwo_ne :
    ((unitFour⁻¹ * unitTwo : (ZMod 7)ˣ) : ZMod 7) ≠ 1 ∧
      ((unitFour⁻¹ * unitTwo : (ZMod 7)ˣ) : ZMod 7) ≠ -1 := by
  decide

/-- *The Fricke involution carries $`\langle2\rangle` to $`\langle4\rangle` at level $`7`*:
$`w_7 \langle2\rangle = \langle2^{-1}\rangle w_7 = \langle4\rangle w_7` on
$`\Gamma_1(7) \backslash \mathbb{H}` ({name}`TauCeti.gamma1QuotientFricke_smul`). -/
theorem gamma1QuotientFricke_unitTwo_smul (q : MulAction.orbitRel.Quotient (Gamma1 7) ℍ) :
    gamma1QuotientFricke 7 (unitTwo • q) = unitFour • gamma1QuotientFricke 7 q := by
  rw [gamma1QuotientFricke_smul, unitTwo_inv]

/-- The point $`2 i` of the upper half-plane. -/
def twoI : ℍ := ⟨2 * Complex.I, by simp⟩

/-- $`2 i` lies in the open fundamental domain, so only $`\pm1` in
$`\operatorname{SL}(2, \mathbb{Z})` fix it. -/
theorem twoI_mem_fdo : twoI ∈ 𝒟ᵒ := by
  refine ⟨?_, ?_⟩ <;> norm_num [twoI, Complex.normSq_apply, UpperHalfPlane.re]

/-- *$`\langle4\rangle \ne \langle2\rangle` on $`\Gamma_1(7) \backslash \mathbb{H}`*, already at the
class of $`2 i`. If the diamonds agreed there, $`\langle4^{-1} \cdot 2\rangle` would fix the class.
By {name}`TauCeti.units_smul_gamma1Quotient_mk_eq_self_iff`, a lift in $`\Gamma_0(7)` with
lower-right entry $`4^{-1} \cdot 2 \equiv 4` would fix $`2 i`. Only $`\pm1` fix $`2 i`
({name}`twoI_mem_fdo`), and $`4 \not\equiv \pm1` modulo $`7`
({name}`val_unitFour_inv_mul_unitTwo_ne`): equivalently, $`4 \not\equiv \pm2`. -/
theorem unitFour_smul_ne_unitTwo_smul :
    unitFour • (⟦twoI⟧ : MulAction.orbitRel.Quotient (Gamma1 7) ℍ) ≠ unitTwo • ⟦twoI⟧ := by
  intro h
  obtain ⟨γ, hγ, hfix⟩ := (units_smul_gamma1Quotient_mk_eq_self_iff 7
    (unitFour⁻¹ * unitTwo) twoI).mp (by rw [mul_smul, ← h, inv_smul_smul])
  have hval : (((γ : SL(2, ℤ)) 1 1 : ℤ) : ZMod 7) =
      ((unitFour⁻¹ * unitTwo : (ZMod 7)ˣ) : ZMod 7) := by
    rw [← Gamma0Map_apply, ← MonoidHom.coe_toHomUnits, hγ]
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo twoI_mem_fdo
    (hfix.symm ▸ twoI_mem_fdo) with h1 | h1 <;>
    simp only [h1, Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.neg_apply, Matrix.one_apply_eq, Int.cast_neg, Int.cast_one] at hval
  exacts [val_unitFour_inv_mul_unitTwo_ne.1 hval.symm, val_unitFour_inv_mul_unitTwo_ne.2 hval.symm]

/-! ### The cusp $`0`: the point $`z / N` and the parameter $`q^{1/N}` -/

/-- *At the cusp `0` the marked point is `q^{1/N}`*: `(E_{S z}, 1 / N)` is a change of variables
of the complex Tate curve at `q = e^(2π i z)` with the class of `q^{1/N} = e^(2π i z / N)`, for
`N ≠ 0` an `N`-th root of `q` (`TauCeti.Periodic.qParam_nat_mul_pow` with `h = 1`). The point of
`E_z` that `S` marks is `z / N` (`UpperHalfPlane.smul_mk_weierstrassPoint_denom_div` with
`ModularGroup.denom_S`), and the Tate change of variables carries it to `q^{1/N}`
(`UpperHalfPlane.complexTateVariableChange_smul_mk_weierstrassPoint` at `z / N`). -/
example (N : ℕ) (z : ℍ) {q : ℂˣ} (hq : (q : ℂ) = cexp (2 * π * Complex.I * z)) :
    ∃ C : VariableChange ℂ, C • (ModularGroup.S • z).pointedWeierstrassCurve N =
      ⟨complexTateCurve q, complexTateUniformization z hq
        (.ofMul ↑(Units.mk0 (Function.Periodic.qParam N z)
          (Function.Periodic.qParam_ne_zero _)))⟩ := by
  have h := smul_mk_weierstrassPoint_denom_div N ModularGroup.S z
  simp only [ModularGroup.denom_S] at h
  refine ⟨complexTateVariableChange *
    (⟨(Units.mk0 (z : ℂ) z.ne_zero)⁻¹, 0, 0, 0⟩ : VariableChange ℂ)⁻¹, ?_⟩
  rw [← h, mul_smul, inv_smul_smul, complexTateVariableChange_smul_mk_weierstrassPoint z hq]
  simp only [Function.Periodic.qParam, mul_div_assoc, Complex.ofReal_natCast]

/-- *The cusp `0` of `Γ₁(N)` has width `N`*: the translation `S Tʲ S⁻¹ = [1, 0; -j, 1]` fixing
`S ∞ = 0` lies in `Γ₁(N)` exactly when `N ∣ j` (`TauCeti.conj_T_zpow_mem_Gamma1_iff` at
`γ = S`). -/
example (N : ℕ) (j : ℤ) :
    ModularGroup.S * ModularGroup.T ^ j * ModularGroup.S⁻¹ ∈ Gamma1 N ↔ (N : ℤ) ∣ j := by
  simpa [ModularGroup.coe_S] using conj_T_zpow_mem_Gamma1_iff N ModularGroup.S j

/-- *At the cusp `0` a form on `Γ₁(N)` is a series in `q^{1/N}`*: for `f ∈ M_k(Γ₁(N))`, `f ∣ S`
is the sum of its `q`-expansion of period `N` (`ModularForm.hasSum_qExpansion_translate` at
`Γ(N) ≤ Γ₁(N)` and `γ = S`). -/
example (N : ℕ) [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion (N : ℝ)
        (ModularForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S))).coeff m *
      Function.Periodic.qParam N τ ^ m) (((f : ℍ → ℂ) ∣[k] ModularGroup.S) τ) :=
  hasSum_qExpansion_translate
    (Subgroup.map_mono (f := Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma_le_Gamma1 N))
    ModularGroup.S f τ

end TauCeti.Examples.ComplexUniformization
