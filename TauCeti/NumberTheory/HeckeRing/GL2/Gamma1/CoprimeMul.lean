/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.ElementaryDivisors
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.UpperTriCosets
public import TauCeti.NumberTheory.HeckeRing.GLn.CoprimeMul
import Mathlib.Data.Nat.Prime.Int
import TauCeti.Data.ZMod.Units
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Coprime products of the double cosets
$`\Gamma_1(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_1(N)`

Write $`D_n = \Gamma_1(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_1(N)` for the double coset
whose operator is the Hecke operator $`T_n` at level $`\Gamma_1(N)`. For coprime $`m` and $`n` this
file proves

$`D_m \cdot D_n = D_{mn}`,

and that the products $`a b` of elements $`a \in D_m`, $`b \in D_n` have no right-coset collisions
beyond those of the factors: the right coset $`\Gamma_1(N) a b` determines $`\Gamma_1(N) b`.
Together these are the two hypotheses of the single-coset composition law for Hecke operators, so
they give $`T_{mn} = T_m T_n` for the Hecke operators on modular symbols
({name (scope := "TauCeti.NumberTheory.ModularForms.ModularSymbols.Hecke.Composition")}`TauCeti.ModularSymbols.heckeTSymbol_mul_of_coprime`).
No condition relating $`m` or $`n` to the level is needed.

The first identity runs through the elementary divisors at level $`\Gamma_0(N)`
({name}`HeckeRing.GL2.mem_doubleCoset_natDiagGL_of_primitive`): an element of $`D_m D_n` is
primitive because the determinants are coprime, so it lies in
$`\Gamma_0(N) \cdot \operatorname{diag}(1, mn) \cdot \Gamma_0(N)`, and the congruence
$`a \equiv 1 (\operatorname{mod}(N))` on its upper-left entry brings it down to $`\Gamma_1(N)`
({forward}`HeckeRing.GL2.mem_doubleCoset_Gamma1_of_mem_doubleCoset_Gamma0`). The descent moves a
diamond label across $`\operatorname{diag}(1, n)` by a matrix of $`\Gamma_0(N)` whose upper-right
entry is divisible by $`n`, which exists for every $`n`, whether or not it is prime to the level.

The second is integrality: if $`\Gamma_1(N) a b = \Gamma_1(N) a' b'`, then $`b' b^{-1}` becomes
integral after multiplication by $`n` (as $`b'` and $`b` have determinant $`n`) and after
multiplication by $`m` (as it is conjugate through $`a`, $`a'` to an element of $`\Gamma_1(N)`),
hence is integral, and the congruences satisfied by $`b` and $`b'` put it in $`\Gamma_1(N)`.

## Main results

* {forward}`HeckeRing.GL2.mem_doubleCoset_Gamma1_of_mem_doubleCoset_Gamma0`: an element of
  $`\Gamma_0(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_0(N)` with upper-left entry
  $`\equiv 1 (\operatorname{mod}(N))` lies in $`D_n`.
* {forward}`HeckeRing.GL2.mem_doubleCoset_natDiagGL_Gamma1_of_primitive`: a primitive integral
  matrix of determinant $`n` which is $`\begin{pmatrix} 1 & * \\ 0 & * \end{pmatrix}` modulo $`N`
  lies in $`D_n`.
* {forward}`HeckeRing.GL2.natDiagGL_mul_mapGL_mul_natDiagGL_mem_doubleCoset`: for coprime $`m`, $`n`
  and $`\gamma \in \Gamma_1(N)`,
  $`\operatorname{diag}(1, m) \, \gamma \, \operatorname{diag}(1, n) \in D_{mn}`.
* {forward}`HeckeRing.GL2.doubleCoset_natDiagGL_mul_of_coprime`: $`D_{mn} = D_m \cdot D_n` for
  coprime $`m`, $`n`.
* {forward}`HeckeRing.GL2.op_smul_eq_of_op_mul_smul_eq`: for coprime $`m`, $`n`, $`a, a' \in D_m`
  and $`b, b' \in D_n`, the equality $`\Gamma_1(N) a b = \Gamma_1(N) a' b'` forces
  $`\Gamma_1(N) b = \Gamma_1(N) b'`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.3–3.4: Proposition 3.32 for the elementary divisors at level $`\Gamma_0(N)`, and
  Proposition 3.16 for the level-one coprime product,
  {name}`HeckeRing.GLn.mul_mem_doubleCoset_of_coprime`.
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.2.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup DoubleCoset HeckeRing.GLn

open scoped MatrixGroups Pointwise

namespace HeckeRing.GL2

variable {N : ℕ}

/-- *The elements of $`D_n` are $`\begin{pmatrix} 1 & * \\ 0 & * \end{pmatrix}` modulo {lean}`N`.*
Every element of $`\Gamma_1(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_1(N)` is represented by
an integral matrix whose upper-left entry is $`1` and whose lower-left entry is $`0` modulo
{lean}`N`. -/
theorem exists_intMatrix_of_mem_doubleCoset_natDiagGL {n : ℕ} {x : GL (Fin 2) ℚ}
    (hx : x ∈ doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ))) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℤ,
      (↑x : Matrix (Fin 2) (Fin 2) ℚ) = X.map (Int.cast : ℤ → ℚ) ∧
        ((X 0 0 : ℤ) : ZMod N) = 1 ∧ ((X 1 0 : ℤ) : ZMod N) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [natDiagGL_one_zero, TauCeti.doubleCoset_one_self] at hx
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨h00, -, h10⟩ := (Gamma1_mem N g).mp hg
    exact ⟨g, coe_mapGL_int g, h00, h10⟩
  obtain ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩ := mem_doubleCoset.mp hx
  obtain ⟨h₁00, -, h₁10⟩ := (Gamma1_mem N g₁).mp hg₁
  obtain ⟨h₂00, -, h₂10⟩ := (Gamma1_mem N g₂).mp hg₂
  refine ⟨_, mapGL_mul_coe_eq_intMatrix 2 g₁ g₂ _ _ (coe_natDiagGL_one_eq_map hn), ?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    simp [h₁00, h₂00, h₂10]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    simp [h₁10, h₂00, h₂10]

/-- *Descent from $`\Gamma_0(N)` to $`\Gamma_1(N)`.* An element of
$`\Gamma_0(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_0(N)` whose integral matrix has
upper-left entry $`\equiv 1 (\operatorname{mod}(N))` lies in
$`\Gamma_1(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_1(N)`. No condition relating {lean}`n` to
{lean}`N` is needed.

Writing the element as $`g_1 \cdot \operatorname{diag}(1, n) \cdot g_2` with $`g_i \in \Gamma_0(N)`,
the congruence says that the diamond labels of $`g_1` and $`g_2` are inverse to each other, and a
matrix $`A \in \Gamma_0(N)` with upper-right entry divisible by {lean}`n` and the label of $`g_1`
moves across $`\operatorname{diag}(1, n)` to correct both factors at once. -/
theorem mem_doubleCoset_Gamma1_of_mem_doubleCoset_Gamma0 {n : ℕ}
    {x : GL (Fin 2) ℚ} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : (↑x : Matrix (Fin 2) (Fin 2) ℚ) = X.map (Int.cast : ℤ → ℚ))
    (hX00 : ((X 0 0 : ℤ) : ZMod N) = 1)
    (hx : x ∈ doubleCoset (natDiagGL 2 ![1, n]) ((Gamma0 N).map (mapGL ℚ))
      ((Gamma0 N).map (mapGL ℚ))) :
    x ∈ doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [natDiagGL_one_zero, TauCeti.doubleCoset_one_self] at hx ⊢
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
    refine Subgroup.mem_map.mpr ⟨g, ?_, rfl⟩
    have hXg : X = (g : Matrix (Fin 2) (Fin 2) ℤ) :=
      Matrix.map_injective Int.cast_injective (hX.symm.trans (coe_mapGL_int g))
    have h := intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hg
    rw [hXg] at hX00
    rw [mem_Gamma1_iff]
    exact ⟨hg, by rwa [hX00, one_mul] at h⟩
  obtain ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩ := mem_doubleCoset.mp hx
  have hXeq : X = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, (n : ℤ)] * g₂ :=
    Matrix.map_injective Int.cast_injective
      (hX.symm.trans (mapGL_mul_coe_eq_intMatrix 2 g₁ g₂ _ _ (coe_natDiagGL_one_eq_map hn)))
  -- the upper-left entry of `x` is `g₁₀₀ g₂₀₀` modulo `N`, so `g₂₀₀ ≡ g₁₁₁` modulo `N`
  have h₁ := intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hg₁
  have h₀₀ : ((g₁ 0 0 : ℤ) : ZMod N) * ((g₂ 0 0 : ℤ) : ZMod N) = 1 := by
    rw [hXeq] at hX00
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hX00
    push_cast at hX00
    simpa [Gamma0_mem.mp hg₂] using hX00
  have h₂₁ : ((g₂ 0 0 : ℤ) : ZMod N) = ((g₁ 1 1 : ℤ) : ZMod N) := by
    linear_combination (g₁ 1 1 : ZMod N) * h₀₀ - (g₂ 0 0 : ZMod N) * h₁
  -- an integer `t ≡ g₁₁₁ (mod N)` coprime to `n N`
  have : NeZero n := ⟨hn.ne'⟩
  let u : (ZMod N)ˣ := ⟨g₁ 1 1, g₁ 0 0, by rw [mul_comm]; exact h₁, h₁⟩
  obtain ⟨t, htc, htu⟩ := ZMod.exists_isCoprime_mul_intCast_eq n u
  have ht : ((t : ℤ) : ZMod N) = ((g₁ 1 1 : ℤ) : ZMod N) := htu
  obtain ⟨A, A', hA10, hA11, hA'10, hA'11, hcomm⟩ :=
    exists_natDiagGL_mul_mapGL_eq_of_isCoprime hn htc
  refine mem_doubleCoset.mpr ⟨mapGL ℚ (g₁ * A'⁻¹), Subgroup.mem_map_of_mem _ ?_,
    mapGL ℚ (A * g₂), Subgroup.mem_map_of_mem _ ?_, ?_⟩
  · -- `g₁` and `A'` have the same lower row modulo `N`
    rw [mul_inv_mem_Gamma1_iff_dvd_sub, hA'10, hA'11]
    refine ⟨dvd_sub (mem_Gamma0_iff_dvd.mp hg₁) (dvd_mul_left _ _), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ht]
  · -- `A` and `g₂⁻¹` have the same lower row modulo `N`
    rw [← inv_inv g₂, mul_inv_mem_Gamma1_iff_dvd_sub, hA10, hA11, SL2_inv_expl]
    refine ⟨?_, ?_⟩
    · simpa using dvd_add (dvd_refl (N : ℤ)) (mem_Gamma0_iff_dvd.mp hg₂)
    · rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ht, ← h₂₁]
      simp
  · -- `A'⁻¹ · diag(1, n) · A = diag(1, n)`
    have hδ : (mapGL ℚ A')⁻¹ * natDiagGL 2 ![1, n] * mapGL ℚ A = natDiagGL 2 ![1, n] := by
      rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [map_mul, map_mul, map_inv]
    conv_lhs => rw [← hδ]
    group

/-- Left multiplication by an element {lean}`σ` of $`\Gamma_0(N)` whose upper-left entry inverts the
upper-left entry {lean}`a` of a matrix {lean}`B` modulo {lean}`N` carries the $`\Gamma_0(N)` double
coset of $`\operatorname{diag}(1, m)` into its $`\Gamma_1(N)` double coset, for {lean}`B` with
$`N \mid B_{10}` and $`B_{00} = a`. -/
theorem mapGL_mul_mem_doubleCoset_Gamma1_of_mem_doubleCoset_Gamma0 {m : ℕ}
    {σ : SL(2, ℤ)} (hσ₀ : mapGL ℚ σ ∈ (Gamma0 N).map (mapGL ℚ)) {a : ℤ}
    (hσ00 : ((σ 0 0 : ℤ) : ZMod N) * (a : ZMod N) = 1)
    {y : GL (Fin 2) ℚ} {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : (y : Matrix (Fin 2) (Fin 2) ℚ) = B.map (Int.cast : ℤ → ℚ))
    (hB00 : B 0 0 = a) (hB10 : (N : ℤ) ∣ B 1 0)
    (hy : y ∈ doubleCoset (natDiagGL 2 ![1, m]) ((Gamma0 N).map (mapGL ℚ))
      ((Gamma0 N).map (mapGL ℚ))) :
    mapGL ℚ σ * y ∈ doubleCoset (natDiagGL 2 ![1, m])
      ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) := by
  have hX := mapGL_mul_coe_eq_intMatrix 2 σ 1 y B hB
  rw [map_one, mul_one, SpecialLinearGroup.coe_one, mul_one] at hX
  refine mem_doubleCoset_Gamma1_of_mem_doubleCoset_Gamma0 hX ?_ ?_
  · obtain ⟨e, he⟩ := hB10
    simp only [Matrix.mul_apply, Fin.sum_univ_two, he]
    push_cast
    rw [hB00, hσ00, ZMod.natCast_self]
    ring
  · exact (DoubleCoset.mul_mem_doubleCoset_iff hσ₀).mpr hy

/-- *A primitive matrix that is $`\begin{pmatrix} 1 & * \\ 0 & * \end{pmatrix}` modulo {lean}`N`
lies in $`D_n`.* If $`x \in \operatorname{GL}_2(\mathbb{Q})` is represented by an integral matrix
{lean}`X` of determinant {lean}`n` whose entries have no common prime factor, with
$`X_{00} \equiv 1` and $`X_{10} \equiv 0` modulo {lean}`N`, then
$`x \in \Gamma_1(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_1(N)`. This is the $`\Gamma_1(N)`
form of Shimura's description of a double coset by its elementary divisors. -/
theorem mem_doubleCoset_natDiagGL_Gamma1_of_primitive [NeZero N] (n : ℕ) {x : GL (Fin 2) ℚ}
    {X : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : (↑x : Matrix (Fin 2) (Fin 2) ℚ) = X.map (Int.cast : ℤ → ℚ))
    (hX00 : ((X 0 0 : ℤ) : ZMod N) = 1) (hX10 : ((X 1 0 : ℤ) : ZMod N) = 0)
    (hdet : (↑x : Matrix (Fin 2) (Fin 2) ℚ).det = n)
    (hprim : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ X 0 0 ∧ (p : ℤ) ∣ X 0 1 ∧ (p : ℤ) ∣ X 1 0 ∧
      (p : ℤ) ∣ X 1 1)) :
    x ∈ doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)) := by
  refine mem_doubleCoset_Gamma1_of_mem_doubleCoset_Gamma0 hX hX00 <|
    mem_doubleCoset_natDiagGL_of_primitive N n x X hX
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hX10)
      (Int.isUnit_intCast_iff_gcd_eq_one.mp (hX00 ▸ isUnit_one)) hdet hprim

/-- If coprime {lean}`m`, {lean}`n` have $`m \cdot n = 0`, then one of them is $`0` and the other is
$`1`, so all of $`\operatorname{diag}(1, m)`, $`\operatorname{diag}(1, n)` and
$`\operatorname{diag}(1, m(n))` are the identity. -/
private lemma natDiagGL_one_eq_one_of_coprime_of_mul_eq_zero {m n : ℕ} (hmn : m.Coprime n)
    (h0 : m * n = 0) :
    natDiagGL 2 ![1, m] = 1 ∧ natDiagGL 2 ![1, n] = 1 ∧ natDiagGL 2 ![1, m * n] = 1 := by
  rcases Nat.mul_eq_zero.1 h0 with rfl | rfl
  · obtain rfl : n = 1 := by simpa using hmn
    exact ⟨natDiagGL_one_zero, natDiagGL_one_one, by rw [Nat.zero_mul]; exact natDiagGL_one_zero⟩
  · obtain rfl : m = 1 := by simpa using hmn
    exact ⟨natDiagGL_one_one, natDiagGL_one_zero, by rw [Nat.mul_zero]; exact natDiagGL_one_zero⟩

/-- *The coprime sandwich.* For coprime {lean}`m`, {lean}`n` and $`\gamma \in \Gamma_1(N)`, the
product $`\operatorname{diag}(1, m) \cdot \gamma \cdot \operatorname{diag}(1, n)` lies in
$`\Gamma_1(N) \cdot \operatorname{diag}(1, m(n)) \cdot \Gamma_1(N)`. Its integral matrix
$`\begin{pmatrix} a & b n \\ m c & m n d \end{pmatrix}` is primitive: a prime dividing $`a` and
$`b n` but not $`b` divides {lean}`n`, hence not {lean}`m`, hence divides $`c`, and no prime divides
both $`a` and $`c`. -/
theorem natDiagGL_mul_mapGL_mul_natDiagGL_mem_doubleCoset [NeZero N] {m n : ℕ}
    (hmn : m.Coprime n) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    natDiagGL 2 ![1, m] * mapGL ℚ γ * natDiagGL 2 ![1, n] ∈
      doubleCoset (natDiagGL 2 ![1, m * n]) ((Gamma1 N).map (mapGL ℚ))
        ((Gamma1 N).map (mapGL ℚ)) := by
  by_cases h0 : m * n = 0
  · obtain ⟨h1, h2, h3⟩ := natDiagGL_one_eq_one_of_coprime_of_mul_eq_zero hmn h0
    rw [h1, h2, h3, one_mul, mul_one, TauCeti.doubleCoset_one_self]
    exact Subgroup.mem_map_of_mem _ hγ
  have hm : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
  have hn : 0 < n := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
  obtain ⟨h00, -, h10⟩ := (Gamma1_mem N γ).mp hγ
  have hdet := γ.fin_two_mul_sub_mul_eq_one
  have hX : (↑(natDiagGL 2 ![1, m] * mapGL ℚ γ * natDiagGL 2 ![1, n]) :
      Matrix (Fin 2) (Fin 2) ℚ) =
      (!![γ 0 0, γ 0 1 * n; m * γ 1 0, m * n * γ 1 1]).map (Int.cast : ℤ → ℚ) := by
    rw [Units.val_mul, Units.val_mul, coe_natDiagGL_one hm, coe_natDiagGL_one hn,
      coe_mapGL_int_rat_fin_two, mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp; ring
  refine mem_doubleCoset_natDiagGL_Gamma1_of_primitive (m * n) hX (by simpa using h00)
    (by simp [h10]) ?_ ?_
  · rw [hX, ← Int.cast_det, det_fin_two_of]
    push_cast
    linear_combination ((m : ℚ) * n) * (by exact_mod_cast hdet :
      ((γ 0 0 : ℤ) : ℚ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1)
  · rintro p hp ⟨ha, hb, hc, -⟩
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    -- a prime dividing both entries of a row or a column of `γ` divides `det γ = 1`
    have hrow : ¬((p : ℤ) ∣ γ 0 0 ∧ (p : ℤ) ∣ γ 0 1) := fun h ↦ hp'.not_dvd_one <| hdet ▸
      dvd_sub (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2 _)
    have hcol : ¬((p : ℤ) ∣ γ 0 0 ∧ (p : ℤ) ∣ γ 1 0) := fun h ↦ hp'.not_dvd_one <| hdet ▸
      dvd_sub (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_right h.2 _)
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one] at ha hb hc
    rcases hp'.dvd_or_dvd hb with hb | hb
    · exact hrow ⟨ha, hb⟩
    · -- `p ∣ n`, so `p ∤ m` and `p ∣ m c` gives `p ∣ c`
      have hpm : ¬(p : ℤ) ∣ m := fun hpm ↦ hp.one_lt.ne' <| Nat.dvd_one.mp <|
        hmn ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hpm) (Int.natCast_dvd_natCast.mp hb)
      exact hcol ⟨ha, (hp'.dvd_or_dvd hc).resolve_left hpm⟩

/-- *$`D_{mn} = D_m \cdot D_n` for coprime {lean}`m`, {lean}`n`.* The product set of the double
cosets of $`\operatorname{diag}(1, m)` and $`\operatorname{diag}(1, n)` at level $`\Gamma_1(N)` is
the single double coset of $`\operatorname{diag}(1, m(n))`. -/
theorem doubleCoset_natDiagGL_mul_of_coprime [NeZero N] {m n : ℕ} (hmn : m.Coprime n) :
    doubleCoset (natDiagGL 2 ![1, m * n]) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) =
      doubleCoset (natDiagGL 2 ![1, m]) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) *
        doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 N).map (mapGL ℚ))
          ((Gamma1 N).map (mapGL ℚ)) := by
  -- if `m` or `n` is `0`, coprimality makes the other `1`, and all three diagonals are `1`
  by_cases h0 : m * n = 0
  · obtain ⟨h1, h2, h3⟩ := natDiagGL_one_eq_one_of_coprime_of_mul_eq_zero hmn h0
    rw [h1, h2, h3, TauCeti.doubleCoset_one_self]
    exact (Submonoid.coe_mul_self_eq ((Gamma1 N).map (mapGL ℚ)).toSubmonoid).symm
  have hm : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
  have hn : 0 < n := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
  have hδ : natDiagGL 2 ![1, m] * natDiagGL 2 ![1, n] = natDiagGL 2 ![1, m * n] := by
    rw [natDiagGL_mul 2 _ _ (fun i ↦ by fin_cases i <;> simp [hm]) fun i ↦ by
      fin_cases i <;> simp [hn]]
    congr 1
    ext i
    fin_cases i <;> simp
  ext x
  constructor
  · rintro hx
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_doubleCoset.mp hx
    have hsplit : h₁ * natDiagGL 2 ![1, m * n] * h₂ =
        h₁ * natDiagGL 2 ![1, m] * (natDiagGL 2 ![1, n] * h₂) := by rw [← hδ]; group
    rw [hsplit]
    exact Set.mul_mem_mul (mem_doubleCoset.mpr ⟨h₁, hh₁, 1, one_mem _, by group⟩)
      (mem_doubleCoset.mpr ⟨1, one_mem _, h₂, hh₂, by group⟩)
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_doubleCoset.mp hy
    obtain ⟨h₃, hh₃, h₄, hh₄, rfl⟩ := mem_doubleCoset.mp hz
    obtain ⟨γ, hγ, hγeq⟩ := Subgroup.mem_map.mp (mul_mem hh₂ hh₃)
    obtain ⟨k₁, hk₁, k₂, hk₂, hk⟩ :=
      mem_doubleCoset.mp (natDiagGL_mul_mapGL_mul_natDiagGL_mem_doubleCoset hmn hγ)
    refine mem_doubleCoset.mpr ⟨h₁ * k₁, mul_mem hh₁ hk₁, k₂ * h₄, mul_mem hk₂ hh₄, ?_⟩
    calc h₁ * natDiagGL 2 ![1, m] * h₂ * (h₃ * natDiagGL 2 ![1, n] * h₄)
        = h₁ * (natDiagGL 2 ![1, m] * (h₂ * h₃) * natDiagGL 2 ![1, n]) * h₄ := by group
      _ = h₁ * k₁ * natDiagGL 2 ![1, m * n] * (k₂ * h₄) := by rw [← hγeq, hk]; group

/-- The elements of $`\Gamma_1(N) \cdot \operatorname{diag}(1, k) \cdot \Gamma_1(N)` have
determinant {lean}`k`. -/
private lemma det_of_mem_doubleCoset_natDiagGL {k : ℕ} (hk : 0 < k) {y : GL (Fin 2) ℚ}
    (hy : y ∈ doubleCoset (natDiagGL 2 ![1, k]) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ))) :
    (↑y : Matrix (Fin 2) (Fin 2) ℚ).det = k := by
  have hle := (Subgroup.map_mono (Gamma1_le_Gamma0 N)).trans (Gamma0_map_le_SLnZ N)
  rw [det_eq_of_mem_doubleCoset_of_le_SLnZ 2 hle hle hy,
    natDiagGL_det 2 _ fun i ↦ by fin_cases i <;> simp [hk]]
  simp

/-- *Products from coprime double cosets have no extra right-coset collisions.* For coprime
{lean}`m`, {lean}`n`, elements $`a, a' \in D_m` and $`b, b' \in D_n` at level $`\Gamma_1(N)`, if
$`\Gamma_1(N) a b = \Gamma_1(N) a' b'` then $`\Gamma_1(N) b = \Gamma_1(N) b'`.

The quotient $`b' b^{-1}` is a determinant-one matrix which is integral after scaling by {lean}`n`,
being $`b' \cdot \operatorname{adj}(b) / n`, and after scaling by {lean}`m`, being conjugate through
{lean}`a`, {lean}`a'` to an element of $`\Gamma_1(N)`; so it is integral, and comparing
$`b' = (b' b^{-1}) b` modulo {lean}`N` puts it in $`\Gamma_1(N)`. -/
theorem op_smul_eq_of_op_mul_smul_eq {m n : ℕ}
    (hmn : m.Coprime n) {a a' b b' : GL (Fin 2) ℚ}
    (ha : a ∈ doubleCoset (natDiagGL 2 ![1, m]) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)))
    (ha' : a' ∈ doubleCoset (natDiagGL 2 ![1, m]) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)))
    (hb : b ∈ doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)))
    (hb' : b' ∈ doubleCoset (natDiagGL 2 ![1, n]) ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)))
    (h : MulOpposite.op (a * b) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      MulOpposite.op (a' * b') • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    MulOpposite.op b • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      MulOpposite.op b' • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  -- if `diag(1, n)` is the identity (the junk value, or `n = 1`), then `b, b' ∈ Γ₁(N)`
  by_cases hdeg : natDiagGL 2 ![1, n] = 1
  · rw [hdeg, TauCeti.doubleCoset_one_self] at hb hb'
    rw [rightCoset_eq_iff]
    exact mul_mem hb' (inv_mem hb)
  have h0 : m * n ≠ 0 := fun h0 ↦ hdeg (natDiagGL_one_eq_one_of_coprime_of_mul_eq_zero hmn h0).2.1
  have hn : 0 < n := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
  have hm : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
  obtain ⟨A, hA, -, -⟩ := exists_intMatrix_of_mem_doubleCoset_natDiagGL ha
  obtain ⟨A', hA', -, -⟩ := exists_intMatrix_of_mem_doubleCoset_natDiagGL ha'
  obtain ⟨B, hB, hB00, hB10⟩ := exists_intMatrix_of_mem_doubleCoset_natDiagGL hb
  obtain ⟨B', hB', hB'00, hB'10⟩ := exists_intMatrix_of_mem_doubleCoset_natDiagGL hb'
  obtain ⟨σh, -, hσh⟩ := Subgroup.mem_map.mp (rightCoset_eq_iff _ |>.mp h)
  obtain ⟨H, hH⟩ := (hasIntEntries_iff 2).mp (hasIntEntries_of_mem_SLnZ 2 (coe_mem_SLnZ 2 σh))
  set Y := b' * b⁻¹ with hYdef
  -- `Y` is integral after scaling by `n` and after scaling by `m`
  have hYn : (n : ℚ) • (↑Y : Matrix (Fin 2) (Fin 2) ℚ) =
      (B' * B.adjugate).map (Int.cast : ℤ → ℚ) := by
    rw [hYdef, Units.val_mul, ← Matrix.mul_smul, ← det_of_mem_doubleCoset_natDiagGL hn hb,
      Matrix.GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map (Int.castRingHom ℚ) hB,
      Int.coe_castRingHom, hB', Matrix.map_mul_intCast]
  have hYm : (m : ℚ) • (↑Y : Matrix (Fin 2) (Fin 2) ℚ) =
      (A'.adjugate * H * A).map (Int.cast : ℤ → ℚ) := by
    have hY : Y = a'⁻¹ * mapGL ℚ σh * a := by rw [hσh, hYdef]; group
    rw [hY, Units.val_mul, Units.val_mul, ← Matrix.smul_mul, ← Matrix.smul_mul,
      ← det_of_mem_doubleCoset_natDiagGL hm ha',
      Matrix.GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map (Int.castRingHom ℚ) hA',
      Int.coe_castRingHom, hA, hH,
      Matrix.map_mul_intCast, Matrix.map_mul_intCast]
  have hYdet : (↑Y : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
    rw [hYdef, Units.val_mul, Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv,
      det_of_mem_doubleCoset_natDiagGL hn hb', det_of_mem_doubleCoset_natDiagGL hn hb,
      Ring.inverse_eq_inv', mul_inv_cancel₀ (by exact_mod_cast hn.ne')]
  obtain ⟨σ, hσ⟩ := (mem_SLnZ_iff 2).mp <| mem_SLnZ_of_coprime_scaling 2 Y m n hmn hYdet
    (fun i j ↦ ⟨_, by simpa using congrFun (congrFun hYm i) j⟩)
    (fun i j ↦ ⟨_, by simpa using congrFun (congrFun hYn i) j⟩)
  -- `σ B = B'` over `ℤ`, and reading it modulo `N` puts `σ` in `Γ₁(N)`
  have hσB : (σ : Matrix (Fin 2) (Fin 2) ℤ) * B = B' := by
    have hmul : (mapGL ℚ σ : GL (Fin 2) ℚ) * b = b' := by rw [hσ, hYdef, inv_mul_cancel_right]
    have hQ : ((σ : Matrix (Fin 2) (Fin 2) ℤ) * B).map (Int.cast : ℤ → ℚ) =
        B'.map (Int.cast : ℤ → ℚ) := by
      rw [Matrix.map_mul_intCast, ← hB, ← hB', ← hmul, Units.val_mul]
      simp [mapGL_coe_matrix, algebraMap_int_eq]
    exact Matrix.map_injective Int.cast_injective hQ
  rw [rightCoset_eq_iff, ← hYdef, ← hσ]
  exact Subgroup.mem_map_of_mem _ (mem_Gamma1_of_mul_eq hσB hB00 hB10 hB'00 hB'10)

end HeckeRing.GL2

end
