/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.Divisors
public import TauCeti.NumberTheory.ModularForms.Cusps.Rat.Slash
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule

import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.LevelOneCosets
import TauCeti.NumberTheory.ModularForms.QExpansion.Scalar
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke operators $`T_n` at level one

For a positive integer $`n`, the classical Hecke operator $`T_n` on modular forms of weight $`k` on
$`\operatorname{SL}(2, \mathbb{Z})` sums the slashes of $`f` over a set of representatives of
$`\operatorname{SL}(2, \mathbb{Z}) \backslash \mathcal{M}_n`, where $`\mathcal{M}_n` is the set of
integral matrices of determinant $`n`. With the upper-triangular representatives
$`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}`, $`ad = n`, $`0 < a`, $`0 \le b < d`, of
{forward_lean}`FixedDetMatrices.reps n`, this is

$`T_n f = \sum_{\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}} f \mid_k \begin{pmatrix} a & b \\ 0 & d \end{pmatrix}`,

which, with Mathlib's normalization of the slash action, is
$`(T_n f)(\tau) = n^{k-1} \sum_{ad = n} \sum_{0 \le b < d} d^{-k} f((a\tau + b)/d)`.

Unlike the operator
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators")}`HeckeRing.GL2.heckeTNat`
of the single double coset
$`\operatorname{SL}(2, \mathbb{Z}) \operatorname{diag}(1, n) \operatorname{SL}(2, \mathbb{Z})`, the
sum runs over all of $`\mathcal{M}_n`, that is over every double coset
$`\operatorname{SL}(2, \mathbb{Z}) \operatorname{diag}(a, d) \operatorname{SL}(2, \mathbb{Z})` with
$`a \mid d` and $`ad = n`; so it is the classical $`T_n` at every $`n`, not only at squarefree ones.
The representatives are those through which Popa and Zagier compute the Hecke action on period
polynomials. At squarefree $`n` every matrix of $`\mathcal{M}_n` is primitive, so the sum runs over
the primitive representatives {forward_lean}`FixedDetMatrices.primitiveReps n`, and at $`n = p^2`
the only other representative is the scalar matrix $`p`, which slashes by $`p^{k-2}`; the comparison
with the single double coset is made in
{module -checked}`TauCeti.NumberTheory.ModularForms.LevelOne.SingleCoset`.

On $`q`-expansions, $`T_n` has the classical divisor-sum formula

$`a_m(T_n f) = \sum_{d \mid (m, n)} d^{k-1} a_{mn/d^2}(f)`,

for every $`m \ge 0`, which is the arithmetic normalization of the Hecke operators fixed by
Diamond–Shurman. It is computed from the factorization
$`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} = \begin{pmatrix} 1 & b \\ 0 & d \end{pmatrix} \cdot \operatorname{diag}(a, 1)`
of the representatives. The $`d` representatives with the same diagonal $`(a, d)` sum to
$`(U_d f) \mid_k \operatorname{diag}(a, 1)`, where
$`U_d f = \sum_{b < d} f \mid_k \begin{pmatrix} 1 & b \\ 0 & d \end{pmatrix}` has coefficients
$`a_m(U_d f) = a_{dm}(f)`, and slashing by $`\operatorname{diag}(a, 1)` spreads an expansion along
$`a \mathbb{N}` and multiplies it by $`a^{k-1}`. Summing over the factor pairs $`ad = n` gives the
formula. In particular $`a_1(T_n f) = a_n(f)` and $`a_0(T_n f) = (\sum_{d \mid n} d^{k-1}) a_0(f)`.
The formula has the shape of the level-$`N` formula
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula")}`HeckeRing.GL2.qExpansion_coeff_heckeRingHomCharSpace_heckeTCompositeGamma0_of_ne_zero`
for the Hecke-ring element
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula")}`HeckeRing.GL2.heckeTCompositeGamma0`
applied to $`N` and $`n`, with trivial character; no comparison of the two operators is made here.

The sum is independent of the representatives in the sense that matters here: right multiplication
by $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` permutes the cosets
$`\operatorname{SL}(2, \mathbb{Z}) A`, so $`T_n f` is invariant under
$`\operatorname{SL}(2, \mathbb{Z})` when $`f` is ({forward}`TauCeti.heckeSlashLevelOne_slash_eq`).
Holomorphy and the behaviour at the cusps pass through finite sums of rational slashes, so $`T_n`
preserves modular and cusp forms.

## Main definitions

* {forward}`TauCeti.heckeSlashLevelOne` applied to $`k`, $`n` and $`f`: the slash sum
  $`\sum f \mid_k \begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` over the representatives
  {forward_lean}`FixedDetMatrices.reps n`, for a function $`f : \mathbb{H} \to \mathbb{C}`.
* {forward}`TauCeti.heckeTLevelOne` applied to $`k` and $`n`: $`T_n` on
  $`M_k(\operatorname{SL}(2, \mathbb{Z}))`.
* {forward}`TauCeti.heckeTCuspLevelOne` applied to $`k` and $`n`: $`T_n` on
  $`S_k(\operatorname{SL}(2, \mathbb{Z}))`.

## Main results

* {forward}`TauCeti.heckeSlashLevelOne_slash_eq`: the slash sum of an
  $`\operatorname{SL}(2, \mathbb{Z})`-invariant function is
  $`\operatorname{SL}(2, \mathbb{Z})`-invariant.
* {forward}`TauCeti.mdifferentiable_heckeSlashLevelOne`: the slash sum of a holomorphic
  function is holomorphic.
* {forward}`TauCeti.heckeSlashLevelOne_of_squarefree` and
  {forward}`TauCeti.heckeSlashLevelOne_prime_sq`: at squarefree $`n` the slash sum runs over
  {forward_lean}`FixedDetMatrices.primitiveReps n`, and at $`p^2` it is the slash sum over
  $`\operatorname{primitiveReps}(p^2)` plus $`p^{k-2}` times the function.
* {forward}`TauCeti.coe_heckeTLevelOne`, {forward}`TauCeti.coe_heckeTCuspLevelOne`: both
  operators are the slash sum on underlying functions, and
  {forward}`TauCeti.heckeTLevelOne_coe_cuspForm`: they agree on cusp forms.
* {forward}`TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash`: the slash sum is
  $`\sum_{ad = n} (U_d f) \mid_k \operatorname{diag}(a, 1)`.
* {forward}`TauCeti.hasSum_qExpansion_heckeSlashLevelOne`: the $`q`-expansion of the slash sum of a
  $`1`-periodic holomorphic function bounded at $`i\infty`.
* {forward}`TauCeti.qExpansion_coeff_heckeTLevelOne`,
  {forward}`TauCeti.qExpansion_coeff_heckeTCuspLevelOne`: the coefficient formula
  $`a_m(T_n f) = \sum_{d \mid (m, n)} d^{k-1} a_{mn/d^2}(f)`.
* {forward}`TauCeti.qExpansion_coeff_one_heckeTLevelOne`,
  {forward}`TauCeti.qExpansion_coeff_one_heckeTCuspLevelOne`: $`a_1(T_n f) = a_n(f)`;
  {forward}`TauCeti.qExpansion_coeff_zero_heckeTLevelOne`:
  $`a_0(T_n f) = (\sum_{d \mid n} d^{k-1}) a_0(f)`.

## References

* {cite "serre1973"}[J.-P. Serre, _A course in arithmetic_], Chapter VII, §5.
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.3.1.
* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_,
  J. Reine Angew. Math. *762* (2020), 105–122, arXiv:1711.00327, §2.
-/

public section

open Matrix UpperHalfPlane FixedDetMatrices HeckeRing.GL2 HeckeRing.GLn Function
open Matrix.SpecialLinearGroup (mapGL)

open scoped MatrixGroups ModularForm Manifold

namespace TauCeti

variable (k : ℤ) (n : ℕ) [NeZero n]

/-- The determinant {lean}`n` of a Hecke operator $`T_n`, as a nonzero integer. -/
private theorem natCast_ne_zero : (n : ℤ) ≠ 0 :=
  Int.natCast_ne_zero.2 (NeZero.ne n)

/-- *The level-one Hecke slash sum* $`\sum f \mid_k \begin{pmatrix} a & b \\ 0 & d \end{pmatrix}`,
over the upper-triangular representatives $`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` of
$`\operatorname{SL}(2, \mathbb{Z}) \backslash \mathcal{M}_n` in {lean}`FixedDetMatrices.reps n`. On
a level-one modular form this is the classical Hecke operator $`T_n`
({forward}`TauCeti.heckeTLevelOne`). -/
noncomputable def heckeSlashLevelOne (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ A : reps (n : ℤ), f ∣[k] toGL (natCast_ne_zero n) A.val

/-- The defining equation of {name}`heckeSlashLevelOne`. -/
theorem heckeSlashLevelOne_def (f : ℍ → ℂ) :
    heckeSlashLevelOne k n f =
      ∑ A : reps (n : ℤ), f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A.val := (rfl)

/-- The slash sum is additive in {lean}`f`. -/
@[simp]
theorem heckeSlashLevelOne_add (f g : ℍ → ℂ) :
    heckeSlashLevelOne k n (f + g) = heckeSlashLevelOne k n f + heckeSlashLevelOne k n g := by
  simp [heckeSlashLevelOne_def, Finset.sum_add_distrib]

/-- The slash sum is homogeneous in {lean}`f`: every representative has positive determinant
{lean}`n`, so scalars pass through the slashes. -/
@[simp]
theorem heckeSlashLevelOne_smul (c : ℂ) (f : ℍ → ℂ) :
    heckeSlashLevelOne k n (c • f) = c • heckeSlashLevelOne k n f := by
  rw [heckeSlashLevelOne_def, heckeSlashLevelOne_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ModularForm.rat_smul_slash_of_det_pos k ?_ f c
  rw [det_toGL]
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

/-! ### Invariance under $`\operatorname{SL}(2, \mathbb{Z})` -/

/-- *The slash sum of an $`\operatorname{SL}(2, \mathbb{Z})`-invariant function is
$`\operatorname{SL}(2, \mathbb{Z})`-invariant.* Right multiplication by
$`\gamma \in \operatorname{SL}(2, \mathbb{Z})` permutes the cosets
$`\operatorname{SL}(2, \mathbb{Z}) A`, $`A \in \mathcal{M}_n`, and the slash of an invariant
function by $`A` depends only on the coset of $`A`. -/
theorem heckeSlashLevelOne_slash_eq {f : ℍ → ℂ} (hf : ∀ γ ∈ 𝒮ℒ, f ∣[k] γ = f) {γ : GL (Fin 2) ℝ}
    (hγ : γ ∈ 𝒮ℒ) : heckeSlashLevelOne k n f ∣[k] γ = heckeSlashLevelOne k n f := by
  obtain ⟨σ, rfl⟩ := MonoidHom.mem_range.mp hγ
  have hn := natCast_ne_zero n
  have hfσ (g : SL(2, ℤ)) : f ∣[k] (mapGL ℚ g : GL (Fin 2) ℚ) = f := by
    rw [ModularForm.rat_slash_mapGL]
    exact hf _ ⟨g, rfl⟩
  -- slashing the summand of `A` by `σ` gives the summand of the representative of `A σ`, which
  -- is `repsRightMul hn σ⁻¹ A`
  have hperm (A : reps (n : ℤ)) :
      (f ∣[k] toGL hn A.val) ∣[k] (mapGL ℚ σ : GL (Fin 2) ℚ) =
        f ∣[k] toGL hn (repsRightMul hn σ⁻¹ A.val) := by
    rw [toGL_repsRightMul, inv_inv, SlashAction.slash_mul, SlashAction.slash_mul, hfσ,
      ← SlashAction.slash_mul]
  have hmaps : Set.MapsTo (repsRightMul hn σ⁻¹) (reps (n : ℤ)) (reps (n : ℤ)) :=
    fun A _ ↦ repsRightMul_mem_reps hn σ⁻¹ A
  let e := Equiv.ofBijective _
    ((hmaps.restrict_inj).2 (repsRightMul_injOn hn σ⁻¹)).bijective_of_finite
  rw [← ModularForm.rat_slash_mapGL, heckeSlashLevelOne_def, SlashAction.sum_slash]
  exact Fintype.sum_equiv e _ _ hperm

/-! ### The operators on modular forms and cusp forms -/

/-- The slash sum of a holomorphic function is holomorphic. -/
theorem mdifferentiable_heckeSlashLevelOne {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (heckeSlashLevelOne k n f) := by
  rw [heckeSlashLevelOne_def]
  refine MDifferentiable.sum fun A _ ↦ ?_
  rw [ModularForm.rat_slash]
  exact hf.slash k _

/-! ### Squarefree and prime-square determinants -/

/-- *The level-one slash sum at squarefree {lean}`n`* is the slash sum over {lean}`primitiveReps n`:
an integral matrix of squarefree determinant is primitive
({name}`FixedDetMatrices.isPrimitive_of_squarefree`). -/
theorem heckeSlashLevelOne_of_squarefree (hn : Squarefree n) (f : ℍ → ℂ) :
    heckeSlashLevelOne k n f =
      ∑ A ∈ primitiveReps (n : ℤ), f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A := by
  rw [heckeSlashLevelOne_def,
    primitiveReps_eq_toFinset_reps_of_squarefree (Int.squarefree_natCast.mpr hn),
    Finset.sum_set_coe (f := fun A ↦ f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A)]

/-- *The level-one slash sum at $`p^2`*: the representatives of determinant $`p^2` are the primitive
ones and the scalar matrix {lean}`p`, which slashes by $`p^{k-2}`. -/
theorem heckeSlashLevelOne_prime_sq (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ) :
    heckeSlashLevelOne k (p ^ 2) f =
      ∑ A ∈ primitiveReps ((p ^ 2 : ℕ) : ℤ),
          f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne (p ^ 2))) A +
        (p : ℂ) ^ (k - 2) • f := by
  classical
  have hp : p.Prime := Fact.out
  rw [heckeSlashLevelOne_def,
    Finset.sum_set_coe (f := fun A ↦ f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne (p ^ 2))) A),
    toFinset_reps_eq_insert_scalarRep_primitiveReps hp, Finset.sum_insert fun h ↦
      not_isPrimitive_scalarRep hp.ne_one (mem_primitiveReps.mp h).right,
    toGL_scalarRep, ModularForm.rat_slash_natDiagGL_const, add_comm]

/-- $`T_n` as a map of modular forms. -/
private noncomputable def heckeTLevelOneAux (f : ModularForm 𝒮ℒ k) : ModularForm 𝒮ℒ k where
  toFun := heckeSlashLevelOne k n f
  slash_action_eq' _ hγ := heckeSlashLevelOne_slash_eq k n
    (fun γ hγ ↦ SlashInvariantFormClass.slash_action_eq f γ hγ) hγ
  holo' := mdifferentiable_heckeSlashLevelOne k n (ModularFormClass.holo f)
  bdd_at_cusps' hc := OnePoint.isBoundedAt_sum_rat_slash k _ _
    (fun _ hc ↦ ModularFormClass.bdd_at_cusps f hc) hc

private theorem coe_heckeTLevelOneAux (f : ModularForm 𝒮ℒ k) :
    ⇑(heckeTLevelOneAux k n f) = heckeSlashLevelOne k n f := (rfl)

/-- $`T_n` as a map of cusp forms. -/
private noncomputable def heckeTCuspLevelOneAux (f : CuspForm 𝒮ℒ k) : CuspForm 𝒮ℒ k :=
  { heckeTLevelOneAux k n (f : ModularForm 𝒮ℒ k) with
    zero_at_cusps' := fun hc ↦ OnePoint.isZeroAt_sum_rat_slash k _ _
      (fun _ hc ↦ CuspFormClass.zero_at_cusps f hc) hc }

private theorem coe_heckeTCuspLevelOneAux (f : CuspForm 𝒮ℒ k) :
    ⇑(heckeTCuspLevelOneAux k n f) = heckeSlashLevelOne k n f := (rfl)

/-- *The Hecke operator $`T_n` on $`M_k(\operatorname{SL}(2, \mathbb{Z}))`*,
$`f \mapsto \sum f \mid_k \begin{pmatrix} a & b \\ 0 & d \end{pmatrix}`, the sum over the
upper-triangular representatives of $`\operatorname{SL}(2, \mathbb{Z}) \backslash \mathcal{M}_n`. It
runs over all of $`\mathcal{M}_n`, so it is the classical $`T_n` at every $`n \ge 1`. -/
noncomputable def heckeTLevelOne : Module.End ℂ (ModularForm 𝒮ℒ k) where
  toFun := heckeTLevelOneAux k n
  map_add' f g := by ext τ; simp [coe_heckeTLevelOneAux]
  map_smul' c f := by ext τ; simp [coe_heckeTLevelOneAux]

/-- *The Hecke operator $`T_n` on $`S_k(\operatorname{SL}(2, \mathbb{Z}))`*: the operator
{name}`heckeTLevelOne` restricted to cusp forms, which it preserves. -/
noncomputable def heckeTCuspLevelOne : Module.End ℂ (CuspForm 𝒮ℒ k) where
  toFun := heckeTCuspLevelOneAux k n
  map_add' f g := by ext τ; simp [coe_heckeTCuspLevelOneAux]
  map_smul' c f := by ext τ; simp [coe_heckeTCuspLevelOneAux]

/-- On underlying functions, $`T_n` is the slash sum over the representatives of
$`\operatorname{SL}(2, \mathbb{Z}) \backslash \mathcal{M}_n`. -/
@[simp]
theorem coe_heckeTLevelOne (f : ModularForm 𝒮ℒ k) :
    ⇑(heckeTLevelOne k n f) = heckeSlashLevelOne k n f := (rfl)

/-- On underlying functions, the cusp-form $`T_n` is the slash sum over the representatives of
$`\operatorname{SL}(2, \mathbb{Z}) \backslash \mathcal{M}_n`. -/
@[simp]
theorem coe_heckeTCuspLevelOne (f : CuspForm 𝒮ℒ k) :
    ⇑(heckeTCuspLevelOne k n f) = heckeSlashLevelOne k n f := (rfl)

/-- $`T_n` commutes with the inclusion of cusp forms into modular forms. -/
theorem heckeTLevelOne_coe_cuspForm (f : CuspForm 𝒮ℒ k) :
    heckeTLevelOne k n (f : ModularForm 𝒮ℒ k) = (heckeTCuspLevelOne k n f : ModularForm 𝒮ℒ k) :=
  ModularForm.ext fun _ ↦ rfl

/-! ### Fourier coefficients -/

/-- The representative $`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` of the factor pair $`(a, d)`
and the residue $`b` is
$`\begin{pmatrix} 1 & b \\ 0 & d \end{pmatrix} \cdot \operatorname{diag}(a, 1)`. -/
private theorem toGL_repsEquiv_symm
    (x : Σ p : ↥(n : ℤ).natAbs.divisorsAntidiagonal, Fin p.val.2) :
    toGL (natCast_ne_zero n) ((repsEquiv (natCast_ne_zero n)).symm x).val =
      upperTriRep x.1.val.2 x.2 * natDiagGL 2 ![x.1.val.1, 1] := by
  have ha : 0 < x.1.val.1 :=
    Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal x.1.property)
  apply Units.ext
  rw [Units.val_mul, coe_toGL, coe_repsEquiv_symm_apply, coe_upperTriRep,
    natDiagGL_coe 2 _ fun i ↦ by fin_cases i <;> simp [ha]]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Int.sign_natCast_of_ne_zero (NeZero.ne n)]

/-- *The slash sum by diagonal type*:
$`\sum f \mid_k \begin{pmatrix} a & b \\ 0 & d \end{pmatrix} = \sum_{ad = n} (U_d f) \mid_k \operatorname{diag}(a, 1)`,
where $`U_d f = \sum_{b < d} f \mid_k \begin{pmatrix} 1 & b \\ 0 & d \end{pmatrix}` is
{forward_lean}`HeckeRing.GL2.heckeSlashUpperTri k d f`. -/
theorem heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash (f : ℍ → ℂ) :
    heckeSlashLevelOne k n f =
      ∑ p ∈ n.divisorsAntidiagonal,
        heckeSlashUpperTri k p.2 f ∣[k] (natDiagGL 2 ![p.1, 1] : GL (Fin 2) ℚ) := by
  rw [heckeSlashLevelOne_def, ← (repsEquiv (natCast_ne_zero n)).symm.sum_comp,
    Fintype.sum_sigma]
  have h (i : ↥(n : ℤ).natAbs.divisorsAntidiagonal) :
      ∑ b : Fin i.val.2, f ∣[k] toGL (natCast_ne_zero n)
          ((repsEquiv (natCast_ne_zero n)).symm ⟨i, b⟩).val =
        heckeSlashUpperTri k i.val.2 f ∣[k] (natDiagGL 2 ![i.val.1, 1] : GL (Fin 2) ℚ) := by
    simp only [toGL_repsEquiv_symm, SlashAction.slash_mul, heckeSlashUpperTri_def,
      SlashAction.sum_slash]
  rw [Fintype.sum_congr _ _ h, Finset.sum_coe_sort (n : ℤ).natAbs.divisorsAntidiagonal
    fun p ↦ heckeSlashUpperTri k p.2 f ∣[k] (natDiagGL 2 ![p.1, 1] : GL (Fin 2) ℚ),
    Int.natAbs_natCast]

local notation "𝕢" => Function.Periodic.qParam

/-- *The $`q`-expansion of the level-one Hecke slash sum.* For a $`1`-periodic holomorphic {lean}`f`
bounded at $`i\infty`, the slash sum $`\sum f \mid_k \begin{pmatrix} a & b \\ 0 & d \end{pmatrix}`
has the expansion $`\sum_m \left(\sum_{d \mid (m, n)} d^{k-1} a_{mn/d^2}(f)\right) q^m` at every
point. -/
theorem hasSum_qExpansion_heckeSlashLevelOne {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f)
    (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (∑ d ∈ (m.gcd n).divisors,
        (d : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m * n / d ^ 2)) • 𝕢 1 (τ : ℂ) ^ m)
      (heckeSlashLevelOne k n f τ) := by
  have hfper' : ∀ x : ℂ, f (ofComplex (x + 1)) = f (ofComplex x) := by
    simpa only [Periodic, Function.comp_apply] using hfper
  -- the expansion of the summand of each factor pair `(a, d)`
  have h : ∀ p ∈ n.divisorsAntidiagonal, HasSum (fun j : ℕ ↦ (if p.1 ∣ j then
      (p.1 : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (p.2 * (j / p.1)) else 0) • 𝕢 1 (τ : ℂ) ^ j)
      ((heckeSlashUpperTri k p.2 f ∣[k] (natDiagGL 2 ![p.1, 1] : GL (Fin 2) ℚ)) τ) := by
    intro p hp
    have : NeZero p.1 := ⟨Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp⟩
    have hd : 0 < p.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    have h := hasSum_slash_natDiagGL_d_one (d := p.1) k (N := 1) one_pos
      (by simpa using periodic_heckeSlashUpperTri k p.2 hfper)
      (mdifferentiable_heckeSlashUpperTri k p.2 hfhol)
      (isBoundedAtImInfty_heckeSlashUpperTri k p.2 hfbdd) τ
    simpa only [Nat.cast_one, qExpansion_coeff_heckeSlashUpperTri k p.2 hd hfper' hfhol hfbdd]
      using h
  rw [heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash, Finset.sum_apply]
  refine (hasSum_sum h).congr_fun fun m ↦ ?_
  rw [← Finset.sum_smul, Nat.sum_divisorsAntidiagonal_ite_dvd (NeZero.ne n) m
    fun a j ↦ (a : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff j]

/-- *The coefficient formula for $`T_n` on $`M_k(\operatorname{SL}(2, \mathbb{Z}))`*:
$`a_m(T_n f) = \sum_{d \mid (m, n)} d^{k-1} a_{mn/d^2}(f)` for every {lean}`m`. -/
theorem qExpansion_coeff_heckeTLevelOne (f : ModularForm 𝒮ℒ k) (m : ℕ) :
    (qExpansion 1 (heckeTLevelOne k n f)).coeff m =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m * n / d ^ 2) := by
  have h τ := hasSum_qExpansion_heckeSlashLevelOne k n
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) τ
  simp only [← coe_heckeTLevelOne] at h
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL h m).symm

/-- *The coefficient formula for $`T_n` on $`S_k(\operatorname{SL}(2, \mathbb{Z}))`*:
$`a_m(T_n f) = \sum_{d \mid (m, n)} d^{k-1} a_{mn/d^2}(f)` for every {lean}`m`. -/
theorem qExpansion_coeff_heckeTCuspLevelOne (f : CuspForm 𝒮ℒ k) (m : ℕ) :
    (qExpansion 1 (heckeTCuspLevelOne k n f)).coeff m =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m * n / d ^ 2) := by
  have h τ := hasSum_qExpansion_heckeSlashLevelOne k n
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) τ
  simp only [← coe_heckeTCuspLevelOne] at h
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL h m).symm

/-- The first coefficient of $`T_n f` is the {lean}`n`-th coefficient of {lean}`f`:
$`a_1(T_n f) = a_n(f)`. -/
theorem qExpansion_coeff_one_heckeTLevelOne (f : ModularForm 𝒮ℒ k) :
    (qExpansion 1 (heckeTLevelOne k n f)).coeff 1 = (qExpansion 1 f).coeff n := by
  rw [qExpansion_coeff_heckeTLevelOne]
  simp

/-- The first coefficient of $`T_n f` is the {lean}`n`-th coefficient of {lean}`f`:
$`a_1(T_n f) = a_n(f)`. -/
theorem qExpansion_coeff_one_heckeTCuspLevelOne (f : CuspForm 𝒮ℒ k) :
    (qExpansion 1 (heckeTCuspLevelOne k n f)).coeff 1 = (qExpansion 1 f).coeff n := by
  rw [qExpansion_coeff_heckeTCuspLevelOne]
  simp

/-- The coefficient of $`T_p f` at any index, including the constant term. -/
theorem qExpansion_coeff_heckeTLevelOne_prime (p : Nat.Primes) (f : ModularForm 𝒮ℒ k)
    (m : ℕ) :
    (qExpansion 1 (heckeTLevelOne k p.val f)).coeff m =
      (qExpansion 1 f).coeff (m * p.val) +
        if p.val ∣ m then (p.val : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m / p.val)
        else 0 := by
  rw [qExpansion_coeff_heckeTLevelOne,
    p.property.sum_divisors_gcd m fun d j ↦ (d : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff j]
  simp

/-- The eigenvector equation for one prime is equivalent to the prime equations
on the Fourier coefficients, with the same scalar. -/
theorem heckeTLevelOne_prime_eq_smul_iff (p : Nat.Primes) (f : ModularForm 𝒮ℒ k)
    (a : ℂ) :
    heckeTLevelOne k p.val f = a • f ↔
      ∀ m : ℕ, a * (qExpansion 1 f).coeff m = (qExpansion 1 f).coeff (m * p.val) +
        if p.val ∣ m then (p.val : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m / p.val)
        else 0 := by
  rw [eq_comm, ← (ModularForm.qExpansion_injective one_pos one_mem_strictPeriods_SL).eq_iff,
    PowerSeries.ext_iff]
  simp only [FunLike.coe_smul, ModularForm.qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL,
    qExpansion_coeff_heckeTLevelOne_prime]

/-- For an eigenvector of $`T_n` with nonzero first coefficient, the eigenvalue is
the ratio of its {lean}`n`-th and first Fourier coefficients. -/
theorem eq_div_of_heckeTLevelOne_eq_smul (f : ModularForm 𝒮ℒ k) {a : ℂ}
    (h1 : (qExpansion 1 f).coeff 1 ≠ 0) (ha : heckeTLevelOne k n f = a • f) :
    a = (qExpansion 1 f).coeff n / (qExpansion 1 f).coeff 1 := by
  rw [eq_div_iff h1, ← qExpansion_coeff_one_heckeTLevelOne k n f, ha, FunLike.coe_smul,
    ModularForm.qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL]

/-- The coefficient of $`T_p f` at any index, including the constant term. -/
theorem qExpansion_coeff_heckeTCuspLevelOne_prime (p : Nat.Primes) (f : CuspForm 𝒮ℒ k)
    (m : ℕ) :
    (qExpansion 1 (heckeTCuspLevelOne k p.val f)).coeff m =
      (qExpansion 1 f).coeff (m * p.val) +
        if p.val ∣ m then (p.val : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m / p.val)
        else 0 := by
  simpa only [heckeTLevelOne_coe_cuspForm, ModularFormClass.coe_modularForm] using
    qExpansion_coeff_heckeTLevelOne_prime k p (f : ModularForm 𝒮ℒ k) m

/-- The eigenvector equation for one prime is equivalent to the prime equations
on the Fourier coefficients, with the same scalar. -/
theorem heckeTCuspLevelOne_prime_eq_smul_iff (p : Nat.Primes) (f : CuspForm 𝒮ℒ k)
    (a : ℂ) :
    heckeTCuspLevelOne k p.val f = a • f ↔
      ∀ m : ℕ, a * (qExpansion 1 f).coeff m = (qExpansion 1 f).coeff (m * p.val) +
        if p.val ∣ m then (p.val : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m / p.val)
        else 0 := by
  rw [← CuspForm.toModularFormₗ_injective.eq_iff, map_smul, CuspForm.toModularFormₗ_eq_coe,
    CuspForm.toModularFormₗ_eq_coe, ← heckeTLevelOne_coe_cuspForm,
    heckeTLevelOne_prime_eq_smul_iff, ModularFormClass.coe_modularForm]

/-- For an eigenvector of $`T_n` with nonzero first coefficient, the eigenvalue is
the ratio of its {lean}`n`-th and first Fourier coefficients. -/
theorem eq_div_of_heckeTCuspLevelOne_eq_smul (f : CuspForm 𝒮ℒ k) {a : ℂ}
    (h1 : (qExpansion 1 f).coeff 1 ≠ 0) (ha : heckeTCuspLevelOne k n f = a • f) :
    a = (qExpansion 1 f).coeff n / (qExpansion 1 f).coeff 1 := by
  have h := congrArg CuspForm.toModularFormₗ ha
  rw [map_smul, CuspForm.toModularFormₗ_eq_coe, CuspForm.toModularFormₗ_eq_coe,
    ← heckeTLevelOne_coe_cuspForm] at h
  simpa only [ModularFormClass.coe_modularForm] using
    eq_div_of_heckeTLevelOne_eq_smul k n (f : ModularForm 𝒮ℒ k)
      (by rwa [ModularFormClass.coe_modularForm]) h

/-- The constant coefficient of $`T_n f` is $`a_0(T_n f) = (\sum_{d \mid n} d^{k-1}) a_0(f)`. -/
theorem qExpansion_coeff_zero_heckeTLevelOne (f : ModularForm 𝒮ℒ k) :
    (qExpansion 1 (heckeTLevelOne k n f)).coeff 0 =
      (∑ d ∈ n.divisors, (d : ℂ) ^ (k - 1)) * (qExpansion 1 f).coeff 0 := by
  rw [qExpansion_coeff_heckeTLevelOne]
  simp [Finset.sum_mul]

end TauCeti
