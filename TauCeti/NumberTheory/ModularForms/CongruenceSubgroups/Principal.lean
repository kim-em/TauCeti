/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal congruence quotients, index formulas, and order obstructions

This file develops the quotient arithmetic, index formulas, and order obstructions for
$`\Gamma(N) \le \Gamma_1(N) \le \operatorname{SL}_2(\mathbb{Z})` (finite quotients for $`N \ne 0`,
and infinite quotients at $`N = 0` where {lean}`ZMod 0 = ℤ`, $`\Gamma(0) = \bot`, and
{name}`Subgroup.index`, {name}`Subgroup.relIndex`, and {name}`Nat.card` return $`0` by
Lean/Mathlib's infinite-cardinality convention):
* {forward}`CongruenceSubgroup.gamma1UpperRightHom` and
  {forward (full := CongruenceSubgroup.gamma1QuotientGammaEquiv)}`gamma1QuotientGammaEquiv`:
  $`(\Gamma_1(N) / \Gamma(N)) \simeq_{*} \operatorname{Multiplicative}(\operatorname{ZMod}(N))`,
  {forward_lean (ns := CongruenceSubgroup)}`(Gamma N).relIndex (Gamma1 N) = N` ($`0` for infinite
  index at $`N = 0`), and
  {forward_lean (ns := CongruenceSubgroup)}`(Gamma N).index = Nat.card (ZMod N) * (Gamma1 N).index`.
* Prime-factorization formula for {forward_lean (ns := CongruenceSubgroup)}`(Gamma N).index`
  ({forward (full := CongruenceSubgroup.index_Gamma_eq_prod_factorization)}`index_Gamma_eq_prod_factorization`).
* Powers deepen the level: $`\gamma \in \Gamma(a)` and $`d \mid a` give $`\gamma^d \in \Gamma(d a)`
  ({forward (full := CongruenceSubgroup.pow_mem_Gamma_mul)}`pow_mem_Gamma_mul`), and iterating,
  $`\gamma \in \Gamma(N c)` gives $`\gamma^{N^k} \in \Gamma(N^{k + 1} c)`
  ({forward (full := CongruenceSubgroup.pow_pow_mem_Gamma_pow_mul)}`pow_pow_mem_Gamma_pow_mul`).
* Order obstructions in $`\operatorname{SL}_2(\mathbb{Z})`: if $`\Gamma(N) \le \Delta`, then
  {forward_lean (ns := CongruenceSubgroup)}`Nat.card (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)).normalCore) ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod N))`,
  via the canonical surjective reduction {forward}`CongruenceSubgroup.slZModToQuotientNormalCore` (finite-order divisibility for
  $`N \ne 0`, and trivial $`\mathbb{N}`-divisibility $`\mid 0` at $`N = 0`).

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, GTM 228, Springer, 2005, §1.2.
* Goro Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton, 1971,
  §1.6.
-/

public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups

namespace CongruenceSubgroup

attribute [local instance] Gamma_normal

/-! ### Principal quotients and
$`\Gamma_1(N) / \Gamma(N) \simeq_{*} \operatorname{Multiplicative}(\operatorname{ZMod}(N))` -/

/-- The upper-right-entry homomorphism from $`\Gamma_1(N)` to
$`\operatorname{Multiplicative}(\operatorname{ZMod}(N))` given by
{lean}`fun γ : Gamma1 N ↦ Multiplicative.ofAdd (γ.val 0 1 : ZMod N)`. Since matrices in $`\Gamma_1(N)` are congruent to
$`\begin{pmatrix} 1 & * \\ 0 & 1 \end{pmatrix}` modulo {lean}`N`, matrix multiplication adds their
upper-right entries modulo {lean}`N`. -/
def gamma1UpperRightHom (N : ℕ) : Gamma1 N →* Multiplicative (ZMod N) where
  toFun g := Multiplicative.ofAdd (g.val 0 1 : ZMod N)
  map_one' := by simp
  map_mul' := fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ by
    obtain ⟨hA00, -, -⟩ := (Gamma1_mem N A).mp hA
    obtain ⟨-, hB11, -⟩ := (Gamma1_mem N B).mp hB
    rw [← ofAdd_add]
    congr 1
    simp only [Subgroup.coe_mul, coe_mul, (Matrix.two_mul_expl A.val B.val).2.1, Int.cast_add,
      Int.cast_mul, hA00, hB11, one_mul, mul_one]
    exact add_comm _ _

/-- Evaluation formula for {name}`gamma1UpperRightHom`. -/
theorem gamma1UpperRightHom_apply (N : ℕ) (g : Gamma1 N) :
    gamma1UpperRightHom N g = Multiplicative.ofAdd (g.val 0 1 : ZMod N) := (rfl)

/-- Converting the value of {lean}`gamma1UpperRightHom N g` back to {lean}`ZMod N` yields the
upper-right entry {lean}`(g : SL(2, ℤ)) 0 1` modulo {lean}`N`. -/
@[simp]
theorem toAdd_gamma1UpperRightHom_apply (N : ℕ) (g : Gamma1 N) :
    Multiplicative.toAdd (gamma1UpperRightHom N g) = (g.val 0 1 : ZMod N) := by
  rw [gamma1UpperRightHom_apply, toAdd_ofAdd]

/-- Powers of the translation matrix {name}`ModularGroup.T` witness surjectivity of
{lean}`gamma1UpperRightHom N` at every level $`N : \mathbb{N}`. -/
theorem gamma1UpperRightHom_surjective (N : ℕ) :
    Function.Surjective (gamma1UpperRightHom N) := fun x ↦ by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  exact ⟨⟨ModularGroup.T ^ z, T_zpow_mem_Gamma1 N z⟩,
    Multiplicative.toAdd.injective (by simp [ModularGroup.coe_T_zpow, hz])⟩

/-- Inside $`\Gamma_1(N)`, the kernel of the upper-right entry modulo {lean}`N` is $`\Gamma(N)`. -/
@[simp]
theorem ker_gamma1UpperRightHom (N : ℕ) :
    (gamma1UpperRightHom N).ker = (Gamma N).subgroupOf (Gamma1 N) := by
  ext ⟨A, hA⟩
  obtain ⟨hA00, hA11, hA10⟩ := (Gamma1_mem N A).mp hA
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Gamma_mem,
    ← Multiplicative.toAdd.injective.eq_iff, toAdd_gamma1UpperRightHom_apply, toAdd_one]
  exact ⟨fun hA01 ↦ ⟨hA00, hA01, hA10, hA11⟩, fun h ↦ h.2.1⟩

/-- *Canonical isomorphism
$`(\Gamma_1(N) / \Gamma(N)) \simeq_{*} \operatorname{Multiplicative}(\operatorname{ZMod}(N))`.* -/
noncomputable def gamma1QuotientGammaEquiv (N : ℕ) :
    (Gamma1 N ⧸ (Gamma N).subgroupOf (Gamma1 N)) ≃* Multiplicative (ZMod N) :=
  QuotientGroup.liftEquiv ((Gamma N).subgroupOf (Gamma1 N))
    (gamma1UpperRightHom_surjective N) (ker_gamma1UpperRightHom N).symm

/-- {lean}`gamma1QuotientGammaEquiv N` evaluates on coset representatives via
{lean}`gamma1UpperRightHom N`. -/
@[simp]
theorem gamma1QuotientGammaEquiv_mk (N : ℕ) (g : Gamma1 N) :
    gamma1QuotientGammaEquiv N (QuotientGroup.mk g) = gamma1UpperRightHom N g :=
  QuotientGroup.liftEquiv_mk _ _ _ g

/-! ### Relative and global index formulas for $`\Gamma(N)` -/

/-- At every level $`N : \mathbb{N}`, {lean}`(Gamma N).relIndex (Gamma1 N) = N`. For $`N \ne 0` this
is the finite relative index $`[\Gamma_1(N) : \Gamma(N)]`; at $`N = 0`
($`\Gamma_1(0) / \Gamma(0) \simeq_{*} \operatorname{Multiplicative}(\mathbb{Z})` is infinite), the
value $`0` reflects Lean/Mathlib's {name}`Subgroup.relIndex` / {name}`Nat.card` convention for
infinite index. -/
theorem Gamma_relIndex_Gamma1 (N : ℕ) :
    (Gamma N).relIndex (Gamma1 N) = N := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card,
    Nat.card_congr (gamma1QuotientGammaEquiv N).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Tower relation {lean}`(Gamma N).index = Nat.card (ZMod N) * (Gamma1 N).index`, valid at every
level $`N : \mathbb{N}` (for $`N \ne 0` this relates finite indices; at $`N = 0` both sides are $`0`
by the infinite index/cardinality convention). -/
theorem index_Gamma_eq_card_zmod_mul_Gamma1_index (N : ℕ) :
    (Gamma N).index = Nat.card (ZMod N) * (Gamma1 N).index := by
  rw [← Subgroup.relIndex_mul_index (Gamma_le_Gamma1 N), Gamma_relIndex_Gamma1, Nat.card_zmod]

/-- For $`N \ne 0`,
$`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma(N)] = \prod_{p^k \parallel N} p^{3k - 2}(p^2 - 1)`. -/
theorem index_Gamma_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    (Gamma N).index = N.factorization.prod fun p k ↦ p ^ (3 * k - 2) * (p ^ 2 - 1) := by
  rw [index_Gamma, Matrix.natCard_SL_zmod_eq_prod_factorization hN]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ N.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [← Matrix.natCard_SL_zmod_pow (by omega),
    TauCeti.natCard_SL_fin_two_zmod_prime_pow hp' hk]

/-! ### Powers of matrices of $`\Gamma(a)` -/

/-- *Powers deepen the level.* If $`\gamma \equiv 1 \pmod{a}` and $`d \mid a`, then
$`\gamma^d \equiv 1 \pmod{d a}`. In particular $`\Gamma(a) / \Gamma(d a)` has exponent dividing
{lean}`d`. -/
theorem pow_mem_Gamma_mul {a d : ℕ} (hd : d ∣ a) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma a) :
    γ ^ d ∈ Gamma (d * a) := by
  have hdvd : ∀ i j,
      (a : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    obtain ⟨h00, h01, h10, h11⟩ := mem_Gamma_iff_dvd.mp hγ
    intro i j
    fin_cases i <;> fin_cases j <;> simpa
  choose X hX using hdvd
  set E : Matrix (Fin 2) (Fin 2) (ZMod (d * a)) :=
    (a : ZMod (d * a)) • (Matrix.of X).map (Int.castRingHom _) with hE
  -- modulo `d a`, `γ = 1 + E` with `E² = 0` and `d E = 0`, so `γ ^ d = 1 + d E = 1`
  have hγE :
      (SpecialLinearGroup.map (Int.castRingHom (ZMod (d * a))) γ : Matrix (Fin 2) (Fin 2) _) =
        1 + E := by
    ext i j
    simp only [map_apply_coe, Matrix.map_apply, eq_intCast, hE, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [eq_add_of_sub_eq' (hX i j)]
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  have hEE : E ^ 2 = 0 := by
    rw [sq, hE, smul_mul_smul_comm, ← Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.mul_dvd_mul_right hd a), zero_smul]
  have hdE : d • E = 0 := by
    rw [hE, ← Nat.cast_smul_eq_nsmul (ZMod (d * a)), smul_smul, ← Nat.cast_mul,
      ZMod.natCast_self, zero_smul]
  refine Gamma_mem'.mpr (Subtype.ext ?_)
  simp only [map_pow, coe_pow, hγE, TauCeti.one_add_pow_of_sq_eq_zero hEE, hdE, add_zero, coe_one]

/-- Iterating {name}`pow_mem_Gamma_mul`: if $`\gamma \equiv 1 \pmod{N c}`, then
$`\gamma^{N^k} \equiv 1 \pmod{N^{k + 1} c}`. -/
theorem pow_pow_mem_Gamma_pow_mul {N c : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma (N * c)) (k : ℕ) :
    γ ^ N ^ k ∈ Gamma (N ^ (k + 1) * c) := by
  induction k with
  | zero => simpa using hγ
  | succ k ih =>
    rw [pow_succ N k, pow_mul]
    convert pow_mem_Gamma_mul (Dvd.dvd.mul_right (dvd_pow_self N k.add_one_ne_zero) c) ih using 2
    ring

/-! ### Order obstructions in $`\operatorname{SL}_2(\mathbb{Z})` -/

/-- When $`\Gamma(N) \le \Delta`, the canonical surjective homomorphism from
$`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})` to
$`\operatorname{SL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Delta)` obtained by composing
{lean}`(quotientGammaEquiv N).symm` with the canonical projection from
$`\operatorname{SL}_2(\mathbb{Z}) / \Gamma(N)` to
$`\operatorname{SL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Delta)` induced by
{lean}`Γ(N) ≤ Δ.normalCore`. -/
noncomputable def slZModToQuotientNormalCore {N : ℕ} {Δ : Subgroup SL(2, ℤ)} (h : Gamma N ≤ Δ) :
    SL(2, ZMod N) →* SL(2, ℤ) ⧸ Δ.normalCore :=
  (TauCeti.QuotientGroup.mapOfLE (Subgroup.normal_le_normalCore.mpr h)).comp
    (quotientGammaEquiv N).symm.toMonoidHom

/-- Evaluation of {name}`slZModToQuotientNormalCore` on reductions of integer matrices. -/
@[simp]
theorem slZModToQuotientNormalCore_map_intCast {N : ℕ} {Δ : Subgroup SL(2, ℤ)} (h : Gamma N ≤ Δ)
    (γ : SL(2, ℤ)) :
    slZModToQuotientNormalCore h (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) =
      QuotientGroup.mk γ := by
  rw [slZModToQuotientNormalCore, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← quotientGammaEquiv_mk, MulEquiv.symm_apply_apply, TauCeti.QuotientGroup.mapOfLE_mk]

/-- The canonical reduction homomorphism from $`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})` to
$`\operatorname{SL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Delta)` is surjective. -/
theorem slZModToQuotientNormalCore_surjective {N : ℕ} {Δ : Subgroup SL(2, ℤ)} (h : Gamma N ≤ Δ) :
    Function.Surjective (slZModToQuotientNormalCore h) :=
  (TauCeti.QuotientGroup.mapOfLE_surjective _).comp (quotientGammaEquiv N).symm.surjective

/-- *Order obstruction in $`\operatorname{SL}_2(\mathbb{Z})`:* if $`\Gamma(N) \le \Delta`, then
{lean}`Nat.card (SL(2, ℤ) ⧸ Δ.normalCore) ∣ Nat.card SL(2, ZMod N)`. For $`N \ne 0`,
{lean}`SL(2, ZMod N)` is finite and this is divisibility of finite group orders; at $`N = 0`
({lean}`ZMod 0 = ℤ`), {lean}`Nat.card SL(2, ZMod 0) = 0` because $`\operatorname{SL}_2(\mathbb{Z})`
is infinite, so the $`\mathbb{N}`-divisibility holds trivially. -/
theorem card_quotient_normalCore_dvd_of_Gamma_le {N : ℕ} {Δ : Subgroup SL(2, ℤ)}
    (h : Gamma N ≤ Δ) :
    Nat.card (SL(2, ℤ) ⧸ Δ.normalCore) ∣ Nat.card SL(2, ZMod N) :=
  Subgroup.card_dvd_of_surjective (slZModToQuotientNormalCore_surjective h)

end CongruenceSubgroup
