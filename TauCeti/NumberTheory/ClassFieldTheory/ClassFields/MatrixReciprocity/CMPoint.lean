/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.ComplexMultiplication
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.QuadraticPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication-matrix reciprocity at the CM point $`\tau_D`

Let $`K` be an imaginary quadratic field of discriminant $`D`, with a complex embedding $`\varphi`,
and let $`\tau_D` = {name}`TauCeti.BinaryQuadraticForm.cmPoint` $`D` be the CM point of minimal
polynomial $`X^2 + B X + C`. The ring isomorphism
{name}`TauCeti.BinaryQuadraticForm.cmPointRingEquiv`, of type
$`\mathcal{O} K \simeq_{+*} \operatorname{QuadraticAlgebra}\ \mathbb{Z}\ (-C)\ (-B)` (see
{name}`QuadraticAlgebra`), writes algebraic integers in the basis $`(\tau_D, 1)`, so that the
multiplication matrix of $`s \tau_D + t` is
$`\begin{pmatrix} t - B s & -C s \\ s & t \end{pmatrix}`. Feeding it to
{name}`TauCeti.ClassFieldTheory.periodMatrixArtinHom` gives the action of these matrices on the ray
class field $`K_N` over the Hilbert class field $`H_K`. This file computes the kernel of that
action, the reduction of the units of $`\mathcal{O} K`, in each case:

* {forward (full := TauCeti.ClassFieldTheory.ker_periodMatrixArtinHom_cmPointRingEquiv_of_discr_lt_neg_four)}`ker_periodMatrixArtinHom_cmPointRingEquiv_of_discr_lt_neg_four`:
  for $`D < -4` the kernel is $`\{\pm 1\}`;
* {forward (full := TauCeti.ClassFieldTheory.zpowers_neg_one_lt_ker_periodMatrixArtinHom_cmPointRingEquiv_iff)}`zpowers_neg_one_lt_ker_periodMatrixArtinHom_cmPointRingEquiv_iff`:
  for $`N \ge 2` the kernel is strictly larger than $`\{\pm 1\}` exactly when $`D \in \{-3, -4\}`;
* {forward (full := TauCeti.ClassFieldTheory.mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_four)}`mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_four`:
  for $`D = -4` ($`\tau_D = i`, $`B = 0`, $`C = 1`) the kernel is
  $`\{\pm 1, \pm\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}\}`, the matrices of $`\pm1, \pm i`;
* {forward (full := TauCeti.ClassFieldTheory.mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_three)}`mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_three`:
  for $`D = -3` ($`\tau_D = (3 + \sqrt{-}3) / 2`, $`B = -3`, $`C = 3`) the kernel consists of the
  six matrices of the sixth roots of unity $`\pm1, \pm(\tau_D - 1), \pm(\tau_D - 2)`.

The same matrices act on the field $`F_N` of level-$`N` modular functions with Fourier coefficients
in $`\mathbb{Q}(\zeta_N)` ({name}`TauCeti.modularFunctionFieldGLAction`), and the value
$`F^M(\tau_D)` depends only on the automorphism of $`K_N` over $`H_K` that $`M` induces
({forward (full := TauCeti.ClassFieldTheory.modularFunctionFieldGLAction_apply_ofQuotient_cmPoint_eq_of_periodMatrixArtinHom_eq)}`modularFunctionFieldGLAction_apply_ofQuotient_cmPoint_eq_of_periodMatrixArtinHom_eq`).
So sending the automorphism $`\sigma_M` induced by $`M` to the family of values
$`F \mapsto F^M(\tau_D)`, the right-hand side of Shimura reciprocity, is well defined on
$`\operatorname{Gal}(K_N/H_K)`.

On the Fricke functions $`f_a`, which generate $`F_N` over $`\mathbb{Q}(\zeta_N)(j)`, this
right-hand side is explicit: the matrix of multiplication by $`x \in \mathcal{O} K` sends the value
$`f_a(\tau_D)`, the Fricke formula at the $`N`-division point $`(a_0 \tau_D + a_1) / N` of
$`\varphi(\mathcal{O} K) = \mathbb{Z} \tau_D + \mathbb{Z}`, to the Fricke formula at $`\varphi(x)`
times that point
({forward (full := TauCeti.ClassFieldTheory.unop_modularFunctionFieldGLAction_frickeModularFunction_apply_cmPoint)}`unop_modularFunctionFieldGLAction_frickeModularFunction_apply_cmPoint`).
For $`D < -4`, where $`j(\tau_D) \ne 0, 1728`, a multiplication matrix fixes every Fricke value at
$`\tau_D` exactly when it acts trivially on $`K_N` over $`H_K`
({forward (full := TauCeti.ClassFieldTheory.forall_frickeModularFunction_apply_cmPoint_eq_iff_mem_ker_periodMatrixArtinHom)}`forall_frickeModularFunction_apply_cmPoint_eq_iff_mem_ker_periodMatrixArtinHom`).
For $`D = -3, -4` every Fricke function vanishes at $`\tau_D`
({forward (full := TauCeti.ClassFieldTheory.frickeModularFunction_apply_cmPoint_of_neg_four_le)}`frickeModularFunction_apply_cmPoint_of_neg_four_le`),
so the Fricke values do not see the exceptional unit kernels there.

## References

* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §2 (the group
  $`W_{N, \tau_K}` and Proposition 2.5).
* D. A. Cox, _Primes of the Form x² + ny²_, §§9, 11.
-/

public noncomputable section

open Module NumberField QuadraticAlgebra TauCeti.GlobalNumberFields TauCeti.BinaryQuadraticForm
open scoped NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- *The kernel away from $`D = -3, -4`.* For an imaginary quadratic field of discriminant
$`D < -4`, a multiplication matrix in the basis $`(\tau_D, 1)` acts trivially on $`K_N` over $`H_K`
exactly when it is $`\pm1`. -/
theorem ker_periodMatrixArtinHom_cmPointRingEquiv_of_discr_lt_neg_four
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) (hD : discr K < -4)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))] :
    (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker = Subgroup.zpowers (-1) := by
  rw [ker_periodMatrixArtinHom, unitPeriodMatrixSubgroup_eq_zpowers_neg_one]
  rwa [discr_neg_cmNormCoeff_neg_cmTraceCoeff
    (NumberField.discr_emod_four_eq_zero_or_one K)]

/-- *The kernel exceeds $`\{\pm 1\}` exactly at $`D = -3, -4`.* For an imaginary quadratic field of
discriminant $`D` and a level $`N \ge 2`, the kernel of the multiplication-matrix action on $`K_N`
over $`H_K` strictly contains $`\{\pm 1\}` if and only if $`-4 \le D`, that is $`D \in \{-3, -4\}`.
-/
theorem zpowers_neg_one_lt_ker_periodMatrixArtinHom_cmPointRingEquiv_iff
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))] (hN : N ≠ 1) :
    Subgroup.zpowers (-1) < (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker ↔
      -4 ≤ discr K := by
  have hd := discr_neg_cmNormCoeff_neg_cmTraceCoeff
    (NumberField.discr_emod_four_eq_zero_or_one K)
  rw [ker_periodMatrixArtinHom,
    zpowers_neg_one_lt_unitPeriodMatrixSubgroup_iff (hd.symm ▸ hD0) hN, hd]

/-- *The exceptional kernel at $`D = -4`.* For an imaginary quadratic field of discriminant $`-4`,
where $`\tau_D = i`, a multiplication matrix in the basis $`(i, 1)` acts trivially on $`K_N` over
$`H_K` exactly when it is one of the matrices $`\pm1`,
$`\pm\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}` of the units $`\pm1, \pm i`. -/
theorem mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_four
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) (hD : discr K = -4)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)} :
    M ∈ (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker ↔
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = -1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![0, -1; 1, 0] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![0, 1; -1, 0] := by
  rw [ker_periodMatrixArtinHom]
  generalize ha : -cmNormCoeff (discr K) = a at M ⊢
  generalize hb : -cmTraceCoeff (discr K) = b at M ⊢
  norm_num [hD, cmNormCoeff_def, cmTraceCoeff_def] at ha hb
  subst a b
  exact mem_unitPeriodMatrixSubgroup_neg_one_zero_iff

/-- *The exceptional kernel at $`D = -3`.* For an imaginary quadratic field of discriminant $`-3`,
where $`\tau_D = (3 + \sqrt{-}3) / 2` has minimal polynomial $`X^2 - 3X + 3`, a multiplication
matrix in the basis $`(\tau_D, 1)` acts trivially on $`K_N` over $`H_K` exactly when it is one of
the matrices $`\pm1`, $`\pm\begin{pmatrix} 2 & -3 \\ 1 & -1 \end{pmatrix}`,
$`\pm\begin{pmatrix} 1 & -3 \\ 1 & -2 \end{pmatrix}` of the six units
$`\pm1, \pm(\tau_D - 1), \pm(\tau_D - 2)`. -/
theorem mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_three
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) (hD : discr K = -3)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)} :
    M ∈ (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker ↔
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = -1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![2, -3; 1, -1] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![-2, 3; -1, 1] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![1, -3; 1, -2] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![-1, 3; -1, 2] := by
  rw [ker_periodMatrixArtinHom]
  generalize ha : -cmNormCoeff (discr K) = a at M ⊢
  generalize hb : -cmTraceCoeff (discr K) = b at M ⊢
  norm_num [hD, cmNormCoeff_def, cmTraceCoeff_def] at ha hb
  subst a b
  exact mem_unitPeriodMatrixSubgroup_neg_three_three_iff

section Values

open CongruenceSubgroup MulOpposite _root_.Subgroup.CompactifiedQuotient TauCeti.RiemannSurface

/-- *Values at $`\tau_D` factor through $`\operatorname{Gal}(K_N/H_K)`.* For an imaginary quadratic
field {lean}`K` of discriminant $`D`, if two level-{lean}`N` multiplication matrices {lean}`M`,
{lean}`M'` in the basis $`(\tau_D, 1)` act as the same automorphism of $`K_N` over $`H_K`, then
$`F^M` and $`F^{M'}` take the same value at $`\tau_D` for every $`F \in F_N`. -/
theorem modularFunctionFieldGLAction_apply_ofQuotient_cmPoint_eq_of_periodMatrixArtinHom_eq
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {M M' : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)}
    (h : periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N M =
      periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N M')
    (F : modularFunctionField N) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) =
      (unop (modularFunctionFieldGLAction N M') F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) := by
  refine modularFunctionFieldGLAction_apply_ofQuotient_eq_of_mk_eq
    (cmPoint_quadratic hD0 (NumberField.discr_emod_four_eq_zero_or_one K))
    (QuotientGroup.eq.mpr ?_) F
  rw [← ker_periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N, MonoidHom.mem_ker, map_mul,
    map_inv, h, inv_mul_cancel]

open PeriodPair in
open scoped Real in
/-- *Multiplication matrices on Fricke values at $`\tau_D`.* For an imaginary quadratic field
{lean}`K` with complex embedding {lean}`φ` and $`x \in \mathcal{O} K`, let {lean}`M` be the
reduction modulo {lean}`N` of the matrix of multiplication by {lean}`x` in the basis $`(\tau_D, 1)`.
Then $`f_a^M` takes at $`\tau_D` the value of the Fricke formula at the {lean}`N`-division point
$`\varphi(x) (a_0 \tau_D + a_1) / N` of the lattice
$`\varphi(\mathcal{O} K) = \mathbb{Z} \tau_D + \mathbb{Z}`: the matrix of {lean}`x` acts on the
Fricke values at $`\tau_D` by multiplying division points by $`\varphi(x)`. -/
theorem unop_modularFunctionFieldGLAction_frickeModularFunction_apply_cmPoint
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) {N : ℕ} [NeZero N] (x : 𝓞 K)
    {M : GL (Fin 2) (ZMod N)}
    (hM : (M : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      (cmPointRingEquiv hK hD0 φ x).periodMulMatrix.map (Int.castRingHom (ZMod N)))
    (a : Fin 2 → ZMod N) :
    (unop (modularFunctionFieldGLAction N M) (frickeModularFunction a) :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) =
      ((_root_.ModularForm.E₄ (cmPoint (discr K) hD0) *
            _root_.ModularForm.E₆ (cmPoint (discr K) hD0) /
          _root_.ModularForm.discriminant (cmPoint (discr K) hD0) *
          (((N : ℂ) ^ 2)⁻¹ * ℘[(cmPoint (discr K) hD0).periodPair]
            (φ x * (((a 0).val * (cmPoint (discr K) hD0 : ℂ) + (a 1).val) / N))) /
        (2 * π * Complex.I) ^ 2 : ℂ) : OnePoint ℂ) := by
  rw [unop_modularFunctionFieldGLAction_frickeModularFunction_apply_ofQuotient_of_quadratic
    (cmPoint_quadratic hD0 (NumberField.discr_emod_four_eq_zero_or_one K)) _ hM,
    ← (cmPointRingEquiv_apply_eq_iff hK hD0 φ).mp rfl]

/-- *The Fricke values at $`\tau_D` see exactly the Artin kernel, for $`D < -4`.* For an imaginary
quadratic field {lean}`K` of discriminant $`D < -4`, a level-{lean}`N` multiplication matrix
{lean}`M` in the basis $`(\tau_D, 1)` fixes the value at $`\tau_D` of every Fricke function $`f_a`,
$`a \ne 0`, of $`F_N` exactly when it acts trivially on $`K_N` over $`H_K`. Both conditions say
$`M = \pm 1`: here $`j(\tau_D) \ne 0, 1728`, so the Fricke values separate the residues up to sign,
and the units of {lean}`𝓞 K` are $`\pm 1`. -/
theorem forall_frickeModularFunction_apply_cmPoint_eq_iff_mem_ker_periodMatrixArtinHom
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) (hD : discr K < -4)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)} :
    (∀ a : Fin 2 → ZMod N, a ≠ 0 →
      (unop (modularFunctionFieldGLAction N M) (frickeModularFunction a) :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) =
        (frickeModularFunction a :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0)))) ↔
      M ∈ (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker := by
  have hmod := NumberField.discr_emod_four_eq_zero_or_one K
  have h₄ : _root_.ModularForm.E₄ (cmPoint (discr K) hD0) ≠ 0 := by
    rw [Ne, ← ModularForm.j_eq_zero_iff, j_cmPoint_eq_zero_iff hD0 hmod]
    omega
  have h₆ : _root_.ModularForm.E₆ (cmPoint (discr K) hD0) ≠ 0 := by
    rw [Ne, ← ModularForm.j_eq_1728_iff, j_cmPoint_eq_1728_iff hD0 hmod]
    omega
  rw [forall_unop_modularFunctionFieldGLAction_frickeModularFunction_apply_ofQuotient_eq_iff h₄ h₆,
    ker_periodMatrixArtinHom_cmPointRingEquiv_of_discr_lt_neg_four hK hD0 φ hD,
    Subgroup.mem_zpowers_neg_one_iff, Subtype.ext_iff, Subtype.ext_iff, coe_neg_periodMatrixGroup,
    OneMemClass.coe_one]

/-- *At $`D = -3, -4` the Fricke functions vanish at $`\tau_D`.* For an imaginary quadratic field of
discriminant $`D \in \{-3, -4\}`, $`j(\tau_D)` is $`0` or $`1728`, where $`E_4` or $`E_6` vanishes,
so every Fricke function of $`F_N` vanishes at $`\tau_D`. Their values cannot detect the exceptional
unit kernels of {name}`TauCeti.ClassFieldTheory.periodMatrixArtinHom` at these discriminants. -/
theorem frickeModularFunction_apply_cmPoint_of_neg_four_le (hD0 : discr K < 0)
    (hD : -4 ≤ discr K) {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) :
    (frickeModularFunction a :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) = ((0 : ℂ) : OnePoint ℂ) := by
  have hmod := NumberField.discr_emod_four_eq_zero_or_one K
  rw [coe_frickeModularFunction, frickeMeromorphicFunction_ofQuotient_mk,
    frickeFunction_apply_eq_zero_of_E₄_mul_E₆_eq_zero]
  rw [mul_eq_zero, ← ModularForm.j_eq_zero_iff, ← ModularForm.j_eq_1728_iff,
    j_cmPoint_eq_zero_iff hD0 hmod, j_cmPoint_eq_1728_iff hD0 hmod]
  omega

end Values

end TauCeti.ClassFieldTheory
