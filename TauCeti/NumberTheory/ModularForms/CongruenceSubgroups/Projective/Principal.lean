/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SignedQuotient
public import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Basic
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.SignedQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective principal congruence quotient
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{GammaProjective}(N)`

The principal congruence subgroup $`\Gamma(N)` does not contain $`-I` for $`N \ge 3`, so its
projective image {forward_lean (ns := TauCeti.CongruenceSubgroup)}`GammaProjective N` has half its
index: the quotient $`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{GammaProjective}(N)` is
canonically isomorphic to the signed quotient
$`\operatorname{SignedQuotient}(\operatorname{Fin}(2), \operatorname{ZMod}(N)) = \operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \{\pm I\}`.
This quotient is finite for $`N \ne 0` (of order
$`|\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})| / 2` for $`N \ge 3`, and $`1`, $`6` at $`N = 1, 2`;
at $`N = 3` the two indices are $`24` and $`12`), whereas at $`N = 0` we have
{forward_lean (ns := TauCeti.CongruenceSubgroup)}`GammaProjective 0 = ⊥` and {lean}`ZMod 0 = ℤ`, so
both sides are infinite ($`\operatorname{PSL}_2(\mathbb{Z})`) and {name}`Nat.card` /
{name}`Subgroup.index` return $`0` by convention. The projective index of $`\Gamma(N)` is the index
of {forward_lean (ns := TauCeti.CongruenceSubgroup)}`GammaProjective N`
({forward}`TauCeti.CongruenceSubgroup.projectiveIndex_Gamma`), so it is $`12` at $`N = 3`
({forward}`TauCeti.CongruenceSubgroup.projectiveIndex_Gamma_three`); and
$`[\pm\Gamma(N) : \Gamma(N)] = 2` whenever $`N \nmid 2`
({forward}`TauCeti.CongruenceSubgroup.relIndex_adjoinNegOne_Gamma_eq_two`), in particular at
$`N = 3` ({forward}`TauCeti.CongruenceSubgroup.relIndex_adjoinNegOne_Gamma_three`).

This module also records the order obstruction on the monodromy / normal-core quotient in
$`\operatorname{PSL}_2(\mathbb{Z})`: if $`\Gamma(N) \le \operatorname{liftSL}(\Gamma)` (equivalently
{forward_lean (ns := TauCeti.CongruenceSubgroup)}`GammaProjective N ≤ Γ`), then
$`|\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma)|` divides
{forward_lean (ns := TauCeti.CongruenceSubgroup)}`Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N)) = (GammaProjective N).index`,
via the canonical surjection
{forward}`TauCeti.CongruenceSubgroup.signedQuotientToQuotientNormalCore`. For $`N \ne 0` this
expresses finite-order divisibility; at $`N = 0`
({forward_lean (ns := TauCeti.CongruenceSubgroup)}`GammaProjective 0 = ⊥`, {lean}`ZMod 0 = ℤ`), the
signed source quotient is infinite ($`\operatorname{PSL}_2(\mathbb{Z})`), so the right-hand
{name}`Nat.card` is $`0` and $`\mathbb{N}`-divisibility holds trivially.

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Graduate Texts in
  Mathematics 228, Springer, 2005, §1.2 (the index of $`\Gamma(N)` and of $`\pm\Gamma(N)`).
-/

public section

open scoped MatrixGroups

namespace TauCeti.CongruenceSubgroup

/-! ### Signed quotient
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{GammaProjective}(N) \simeq_{*} \operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \{\pm I\}`
and indices -/

/-- Reduction modulo {lean}`N` descended from $`\operatorname{PSL}_2(\mathbb{Z})` to the signed
quotient
$`\operatorname{SignedQuotient}(\operatorname{Fin}(2), \operatorname{ZMod}(N)) = \operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \{\pm I\}`.
-/
noncomputable def psl2zToSignedQuotient (N : ℕ) :
    PSL(2, ℤ) →* TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N) :=
  (TauCeti.Matrix.SignedQuotient.map (Int.castRingHom (ZMod N))).comp
    (TauCeti.Matrix.SignedQuotient.equivPSL ℤ).symm.toMonoidHom

/-- {lean}`psl2zToSignedQuotient N` evaluates on coset representatives by entrywise reduction modulo
{lean}`N`.
-/
@[simp]
theorem psl2zToSignedQuotient_mk (N : ℕ) (g : SL(2, ℤ)) :
    psl2zToSignedQuotient N (QuotientGroup.mk g) =
      QuotientGroup.mk (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) g) := by
  rw [psl2zToSignedQuotient, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.Matrix.SignedQuotient.equivPSL_symm_mk, TauCeti.Matrix.SignedQuotient.map_mk]

/-- By strong approximation for $`\operatorname{SL}_2(\mathbb{Z})`, {lean}`psl2zToSignedQuotient N`
is surjective at every level. -/
theorem psl2zToSignedQuotient_surjective (N : ℕ) :
    Function.Surjective (psl2zToSignedQuotient N) :=
  (TauCeti.Matrix.SignedQuotient.map_surjective
    Matrix.SpecialLinearGroup.map_intCast_zmod_surjective).comp
    (TauCeti.Matrix.SignedQuotient.equivPSL ℤ).symm.surjective

/-- The kernel of the monoid homomorphism {lean}`psl2zToSignedQuotient N` from
$`\operatorname{PSL}_2(\mathbb{Z})` to $`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \{\pm I\}` is
precisely {lean}`GammaProjective N`. -/
@[simp]
theorem ker_psl2zToSignedQuotient (N : ℕ) :
    (psl2zToSignedQuotient N).ker = GammaProjective N := by
  apply Subgroup.liftSL_injective
  rw [Subgroup.liftSL_def, MonoidHom.comap_ker, liftSL_GammaProjective, Subgroup.withCenter_def]
  conv_rhs =>
    rw [Matrix.SpecialLinearGroup.center_eq_zpowers_neg_one,
      ← CongruenceSubgroup.ker_mk'_comp_map_intCast_zmod]
  ext g
  simp

/-- *Canonical isomorphism
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{GammaProjective}(N)
\simeq_{*} \operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \{\pm I\}`.*
-/
noncomputable def quotientGammaProjectiveEquiv (N : ℕ) :
    (PSL(2, ℤ) ⧸ GammaProjective N) ≃* TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N) :=
  QuotientGroup.liftEquiv (GammaProjective N)
    (psl2zToSignedQuotient_surjective N) (ker_psl2zToSignedQuotient N).symm

/-- Evaluation of {lean}`quotientGammaProjectiveEquiv N` on coset representatives. -/
@[simp]
theorem quotientGammaProjectiveEquiv_mk (N : ℕ) (x : PSL(2, ℤ)) :
    quotientGammaProjectiveEquiv N (QuotientGroup.mk x) = psl2zToSignedQuotient N x :=
  QuotientGroup.liftEquiv_mk _ _ _ x

/-- Equality of {name}`Subgroup.index` and {name}`Nat.card` at every level $`N : \mathbb{N}`:
{lean}`(GammaProjective N).index = Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N))`.
For $`N \ne 0` the signed quotient is finite and this gives its finite order; at $`N = 0`
({lean}`GammaProjective 0 = ⊥`, {lean}`ZMod 0 = ℤ`), both groups are infinite
($`\operatorname{PSL}_2(\mathbb{Z})`) and both sides equal $`0` by Lean's infinite-cardinality
convention. -/
theorem GammaProjective_index_eq_card (N : ℕ) :
    (GammaProjective N).index = Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N)) := by
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientGammaProjectiveEquiv N).toEquiv]

/-- *The projective index of $`\Gamma(N)`* for $`N \ge 3`: since $`-I \notin \Gamma(N)`,
{lean}`GammaProjective N` has index $`|\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})| / 2`. -/
theorem two_mul_GammaProjective_index {N : ℕ} (hN : 3 ≤ N) :
    2 * (GammaProjective N).index = Nat.card SL(2, ZMod N) := by
  rw [GammaProjective_index_eq_card,
    TauCeti.Matrix.SignedQuotient.two_mul_card_fin_two_zmod hN]

/-- {lean}`GammaProjective 3` has index $`12`, half the index of $`\Gamma(3)`, since
$`-I \notin \Gamma(3)`. -/
theorem GammaProjective_index_three : (GammaProjective 3).index = 12 := by
  have h := two_mul_GammaProjective_index le_rfl
  rw [← CongruenceSubgroup.index_Gamma, CongruenceSubgroup.index_Gamma_three] at h
  omega

/-- *The projective index of $`\Gamma(N)` is the index of {lean}`GammaProjective N`*, its image in
$`\operatorname{PSL}_2(\mathbb{Z})` ({name}`Subgroup.projectiveIndex_eq_index_map_mk'`). -/
theorem projectiveIndex_Gamma (N : ℕ) :
    (CongruenceSubgroup.Gamma N).projectiveIndex = (GammaProjective N).index := by
  rw [Subgroup.projectiveIndex_eq_index_map_mk', GammaProjective_def]

/-- *$`[\operatorname{SL}_2(\mathbb{Z}) : \pm\Gamma(3)] = 12`*, half the index
$`[\operatorname{SL}_2(\mathbb{Z}) : \Gamma(3)] = 24`. -/
theorem projectiveIndex_Gamma_three : (CongruenceSubgroup.Gamma 3).projectiveIndex = 12 := by
  rw [projectiveIndex_Gamma, GammaProjective_index_three]

/-- *$`[\pm\Gamma(N) : \Gamma(N)] = 2` when $`N \nmid 2`*, as then $`-I \notin \Gamma(N)`. -/
theorem relIndex_adjoinNegOne_Gamma_eq_two {N : ℕ} (hN : ¬ N ∣ 2) :
    (CongruenceSubgroup.Gamma N).relIndex (CongruenceSubgroup.Gamma N).adjoinNegOne = 2 :=
  Subgroup.relIndex_adjoinNegOne_eq_two (CongruenceSubgroup.neg_one_mem_Gamma_iff.not.mpr hN)

/-- *$`[\pm\Gamma(3) : \Gamma(3)] = 2`*. -/
theorem relIndex_adjoinNegOne_Gamma_three :
    (CongruenceSubgroup.Gamma 3).relIndex (CongruenceSubgroup.Gamma 3).adjoinNegOne = 2 :=
  relIndex_adjoinNegOne_Gamma_eq_two (by decide)

/-- *The order of $`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})/\{\pm 1\}`* for $`N \ge 3`:
{lean}`GammaProjective N` has index $`(N^3/2) \prod_{p \mid N} (1 - 1/p^2)`, here with the
denominators cleared. -/
theorem two_mul_GammaProjective_index_mul_prod_primeFactors_sq {N : ℕ} (hN : 3 ≤ N) :
    2 * (GammaProjective N).index * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rw [two_mul_GammaProjective_index hN]
  exact natCard_SL_fin_two_zmod_mul_prod_primeFactors N

/-- {lean}`GammaProjective 1` is all of $`\operatorname{PSL}_2(\mathbb{Z})`, of index $`1`. -/
theorem GammaProjective_index_one : (GammaProjective 1).index = 1 := by
  rw [GammaProjective_def, CongruenceSubgroup.Gamma_one_top,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _), Subgroup.index_top]

/-- {lean}`GammaProjective 2` has index $`6 = |\operatorname{SL}_2(\mathbb{F}_2)|`: since
$`-I \in \Gamma(2)`, projecting does not halve the index. -/
theorem GammaProjective_index_two : (GammaProjective 2).index = 6 := by
  rw [GammaProjective_index_eq_card, TauCeti.Matrix.SignedQuotient.card_fin_two_zmod_two]

private theorem gammaProjective_index_of_mul_prime_pow {N p a q b : ℕ}
    (hN : N = p ^ a * q ^ b) (h3 : 3 ≤ N) (hp : p.Prime) (ha : 1 ≤ a)
    (hq : q.Prime) (hb : 1 ≤ b) (hcop : (p ^ a).Coprime (q ^ b)) :
    2 * (GammaProjective N).index =
      p ^ (3 * a - 2) * (p ^ 2 - 1) * (q ^ (3 * b - 2) * (q ^ 2 - 1)) := by
  have h := two_mul_GammaProjective_index h3
  rw [hN, Matrix.natCard_SL_zmod_mul hcop,
    TauCeti.natCard_SL_fin_two_zmod_prime_pow hp ha,
    TauCeti.natCard_SL_fin_two_zmod_prime_pow hq hb] at h
  rw [hN]
  exact h

/-- {lean}`GammaProjective 6` has index
$`72 = |\operatorname{SL}_2(\mathbb{F}_2)| \cdot |\operatorname{SL}_2(\mathbb{F}_3)| / 2`. -/
theorem GammaProjective_index_six : (GammaProjective 6).index = 72 := by
  have h := gammaProjective_index_of_mul_prime_pow (N := 6) (p := 2) (a := 1) (q := 3) (b := 1)
    (by norm_num) (by norm_num) Nat.prime_two le_rfl Nat.prime_three le_rfl (by norm_num)
  norm_num at h
  omega

/-- {lean}`GammaProjective 8` has index $`192 = |\operatorname{SL}_2(\mathbb{Z}/8\mathbb{Z})| / 2`.
-/
theorem GammaProjective_index_eight : (GammaProjective 8).index = 192 := by
  have h := two_mul_GammaProjective_index (N := 8) (by norm_num)
  have hc : Nat.card SL(2, ZMod 8) = 384 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
      TauCeti.natCard_SL_fin_two_zmod_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  omega

/-- {lean}`GammaProjective 10` has index
$`360 = |\operatorname{SL}_2(\mathbb{F}_2)| \cdot |\operatorname{SL}_2(\mathbb{F}_5)| / 2`. -/
theorem GammaProjective_index_ten : (GammaProjective 10).index = 360 := by
  have h := gammaProjective_index_of_mul_prime_pow (N := 10) (p := 2) (a := 1) (q := 5) (b := 1)
    (by norm_num) (by norm_num) Nat.prime_two le_rfl Nat.prime_five le_rfl (by norm_num)
  norm_num at h
  omega

/-- {lean}`GammaProjective 12` has index
$`576 = |\operatorname{SL}_2(\mathbb{Z}/4\mathbb{Z})| \cdot |\operatorname{SL}_2(\mathbb{F}_3)| / 2`.
-/
theorem GammaProjective_index_twelve : (GammaProjective 12).index = 576 := by
  have h := gammaProjective_index_of_mul_prime_pow (N := 12) (p := 2) (a := 2) (q := 3) (b := 1)
    (by norm_num) (by norm_num) Nat.prime_two (by norm_num) Nat.prime_three le_rfl (by norm_num)
  norm_num at h
  omega

/-! ### Order obstructions in $`\operatorname{PSL}_2(\mathbb{Z})` -/

/-- When {lean}`CongruenceSubgroup.Gamma N ≤ Γ.liftSL`, the canonical surjective homomorphism from
$`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \{\pm I\}` to
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma)` obtained from
{lean}`GammaProjective N ≤ Γ.normalCore` and {lean}`quotientGammaProjectiveEquiv N`. -/
noncomputable def signedQuotientToQuotientNormalCore {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) :
    TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N) →* PSL(2, ℤ) ⧸ Γ.normalCore :=
  (TauCeti.QuotientGroup.mapOfLE
    (Subgroup.normal_le_normalCore.mpr (GammaProjective_le_iff.mpr h))).comp
    (quotientGammaProjectiveEquiv N).symm.toMonoidHom

/-- Evaluation of {name}`signedQuotientToQuotientNormalCore` on reductions of elements of
$`\operatorname{PSL}_2(\mathbb{Z})`. -/
@[simp]
theorem signedQuotientToQuotientNormalCore_psl2zToSignedQuotient {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) (x : PSL(2, ℤ)) :
    signedQuotientToQuotientNormalCore h (psl2zToSignedQuotient N x) = QuotientGroup.mk x := by
  rw [signedQuotientToQuotientNormalCore, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← quotientGammaProjectiveEquiv_mk, MulEquiv.symm_apply_apply,
    TauCeti.QuotientGroup.mapOfLE_mk]

/-- Evaluation of {name}`signedQuotientToQuotientNormalCore` on signed classes of reduced integral
matrices. -/
@[simp]
theorem signedQuotientToQuotientNormalCore_mk_map_intCast {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) (g : SL(2, ℤ)) :
    signedQuotientToQuotientNormalCore h
        (QuotientGroup.mk (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) g)) =
      QuotientGroup.mk (g : PSL(2, ℤ)) := by
  rw [← psl2zToSignedQuotient_mk, signedQuotientToQuotientNormalCore_psl2zToSignedQuotient]

/-- The canonical homomorphism from $`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \{\pm I\}` to
$`\operatorname{PSL}_2(\mathbb{Z}) / \operatorname{normalCore}(\Gamma)` is surjective. -/
theorem signedQuotientToQuotientNormalCore_surjective {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) :
    Function.Surjective (signedQuotientToQuotientNormalCore h) :=
  (TauCeti.QuotientGroup.mapOfLE_surjective _).comp
    (quotientGammaProjectiveEquiv N).symm.surjective

/-- *Order obstruction on the monodromy / normal-core quotient in
$`\operatorname{PSL}_2(\mathbb{Z})`:* if {lean}`CongruenceSubgroup.Gamma N ≤ Γ.liftSL`, then
{lean}`Nat.card (PSL(2, ℤ) ⧸ Γ.normalCore) ∣ Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N))`
(which equals {lean}`(GammaProjective N).index`). For $`N \ne 0` the signed quotient is finite and
this expresses divisibility of finite orders; at $`N = 0` ({lean}`GammaProjective 0 = ⊥`,
{lean}`ZMod 0 = ℤ`), {lean}`Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod 0)) = 0` (infinite
group $`\operatorname{PSL}_2(\mathbb{Z})`), so the $`\mathbb{N}`-divisibility holds trivially. -/
theorem card_quotient_normalCore_dvd_of_Gamma_le_liftSL {N : ℕ} {Γ : Subgroup PSL(2, ℤ)}
    (h : CongruenceSubgroup.Gamma N ≤ Γ.liftSL) :
    Nat.card (PSL(2, ℤ) ⧸ Γ.normalCore) ∣
      Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N)) :=
  Subgroup.card_dvd_of_surjective (signedQuotientToQuotientNormalCore_surjective h)

end TauCeti.CongruenceSubgroup
