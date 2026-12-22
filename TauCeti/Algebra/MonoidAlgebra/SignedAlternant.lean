/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.Perm.FiberSubgroup
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# Signed Laurent alternants

For a labelling $`\varepsilon : \iota \to S` (e.g. a sign vector) and an exponent
$`\kappa : \iota \to A` (typically $`A = \mathbb{Z}`), the signed alternant is the Laurent
polynomial $`\sum \operatorname{sgn}(w) x^{\kappa \circ w}` in the {name}`AddMonoidAlgebra` over
$`R` with exponents in $`\iota \to A`, summed over the permutations
{forward_lean (ns := TauCeti.IsWeylAntisymm)}`w ∈ fiberSubgroup ε` preserving $`\varepsilon`.

This differs from
{name (scope := "TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant")}`TauCeti.alternant`, the
determinant $`\det(X_i^{\alpha_j})` in
{name (scope := "Mathlib.Algebra.MvPolynomial.Basic")}`MvPolynomial` with natural exponents and
all permutations, and from
{name (scope := "TauCeti.LinearAlgebra.RootSystem.Weyl.Numerator")}`TauCeti.weylNumerator`, the
alternating sum over the Weyl group of an abstract root pairing. Here the group is the
stabiliser of $`\varepsilon` in the symmetric group (the Weyl group of $`U(p) \times U(q)` inside
that of $`U(p+q)`).

## Main definitions

* {forward}`TauCeti.signedAlternant` (of $`R`, $`\varepsilon` and $`\kappa`): the signed alternant
  $`\sum_{w \in \operatorname{fiberSubgroup}(\varepsilon)} \operatorname{sgn}(w) x^{\kappa \circ w}`.
* {forward}`TauCeti.IsWeylAntisymm` (of $`\varepsilon` and $`t`):
  $`t (\gamma \circ w) = \operatorname{sgn}(w) t \gamma` for all
  {forward_lean (ns := TauCeti.IsWeylAntisymm)}`w ∈ fiberSubgroup ε`.

## Main results

* {forward}`TauCeti.coeff_signedAlternant`: the coefficient at $`\gamma` is the sum of
  $`\operatorname{sgn}(w)` over the
  {forward_lean (ns := TauCeti.IsWeylAntisymm)}`w ∈ fiberSubgroup ε` with
  $`\kappa \circ w = \gamma`; if $`i \mapsto (\varepsilon i, \kappa i)` is injective, it is $`1` at
  $`\kappa`.
* {forward}`TauCeti.exists_of_coeff_signedAlternant_ne_zero`: the exponents of the signed alternant
  of $`\kappa` are contained in the orbit
  $`\{\kappa \circ w \mid w \in \operatorname{fiberSubgroup}(\varepsilon)\}`.
* {forward}`TauCeti.signedAlternant_comp_perm`, {forward}`TauCeti.isWeylAntisymm_signedAlternant`,
  {forward}`TauCeti.signedAlternant_eq_zero`: reindexing by
  {forward_lean (ns := TauCeti.IsWeylAntisymm)}`w ∈ fiberSubgroup ε` multiplies by
  $`\operatorname{sgn}(w)`, the coefficients are antisymmetric, and it vanishes if two indices share
  label and exponent.
* {forward}`TauCeti.eq_smul_of_coeff_eq_on`: antisymmetric Laurent polynomials whose exponents all
  have conjugates in a set $`L` and that agree on $`L` up to a scalar are proportional.

## References

* grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC): the source's definition
  New.Orbital.alternant, the source's predicate New.Orbital.IsWeylAntisymm, the source's lemma
  alternant_apply, the source's lemma isWeylAntisymm_alternant in
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean
  and the source's lemma coeff_alternant_self,
  [eq\_smul\_of\_coeff\_eq\_of\_level\_le][FormalDegree-276] in
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/FormalDegree.lean.

[FormalDegree-276]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/FormalDegree.lean#L276
-/

public section

namespace TauCeti

open AddMonoidAlgebra Equiv Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S A : Type*}

/-- A function {lean}`t` on $`A^{\iota}` is *Weyl antisymmetric* for the labelling {lean}`ε` if
$`t (\gamma \circ w) = \operatorname{sgn}(w) t \gamma` for every permutation $`w` in
{lean}`fiberSubgroup ε`. -/
def IsWeylAntisymm {R : Type*} [Mul R] [IntCast R] (ε : ι → S) (t : (ι → A) → R) : Prop :=
  ∀ w ∈ fiberSubgroup ε, ∀ γ : ι → A, t (γ ∘ w) = (Perm.sign w : ℤ) * t γ

theorem isWeylAntisymm_iff {R : Type*} [Mul R] [IntCast R] {ε : ι → S} {t : (ι → A) → R} :
    IsWeylAntisymm ε t ↔ ∀ w ∈ fiberSubgroup ε, ∀ γ, t (γ ∘ w) = (Perm.sign w : ℤ) * t γ :=
  Iff.rfl

theorem IsWeylAntisymm.apply {R : Type*} [Mul R] [IntCast R] {ε : ι → S} {t : (ι → A) → R}
    (ht : IsWeylAntisymm ε t) {w : Perm ι} (hw : w ∈ fiberSubgroup ε) (γ : ι → A) :
    t (γ ∘ w) = (Perm.sign w : ℤ) * t γ :=
  ht w hw γ

section Ring

variable (R : Type*) [Ring R]

open Classical in
/-- The *signed alternant* $`\sum \operatorname{sgn}(w) x^{\kappa \circ w}` of
$`\kappa : \iota \to A`, summed over the permutations $`w` in {lean}`fiberSubgroup ε`, the
stabiliser of the labelling {lean}`ε` in {lean}`Perm ι`. -/
noncomputable def signedAlternant (ε : ι → S) (κ : ι → A) : AddMonoidAlgebra R (ι → A) :=
  ∑ w ∈ univ.filter (· ∈ fiberSubgroup ε), single (κ ∘ w) ((Perm.sign w : ℤ) : R)

variable {R}

open Classical in
theorem signedAlternant_def (ε : ι → S) (κ : ι → A) :
    signedAlternant R ε κ =
      ∑ w ∈ univ.filter (· ∈ fiberSubgroup ε), single (κ ∘ w) ((Perm.sign w : ℤ) : R) :=
  (rfl)

/-- For a constant labelling the signed alternant is the full alternant. -/
theorem signedAlternant_const (s : S) (κ : ι → A) :
    signedAlternant R (fun _ ↦ s) κ = ∑ w : Perm ι, single (κ ∘ w) ((Perm.sign w : ℤ) : R) := by
  simp [signedAlternant]

open Classical in
/-- The coefficient of $`x^{\gamma}` in the signed alternant of {lean}`κ` is the sum of the signs of
the permutations {forward_lean}`w ∈ fiberSubgroup ε` with $`\kappa \circ w = \gamma`. -/
theorem coeff_signedAlternant (ε : ι → S) (κ γ : ι → A) :
    (signedAlternant R ε κ).coeff γ =
      ∑ w ∈ univ.filter fun w ↦ w ∈ fiberSubgroup ε ∧ κ ∘ w = γ, ((Perm.sign w : ℤ) : R) := by
  rw [signedAlternant, coeff_sum, sum_apply, sum_filter, sum_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp_all [coeff_single]

/-- If $`i \mapsto (\varepsilon i, \kappa i)` is injective, the coefficient of $`x^{\kappa}` in the
alternant of {lean}`κ` is $`1`. -/
@[simp]
theorem coeff_signedAlternant_self {ε : ι → S} {κ : ι → A} (hεκ : Injective fun i ↦ (ε i, κ i)) :
    (signedAlternant R ε κ).coeff κ = 1 := by
  classical
  rw [coeff_signedAlternant, sum_eq_single_of_mem 1 (by simp) fun w hw hne ↦ absurd (Perm.ext
    fun a ↦ hεκ (Prod.ext (mem_fiberSubgroup.1 (mem_filter.1 hw).2.1 a)
    (congrFun (mem_filter.1 hw).2.2 a))) hne]
  simp

/-- If the coefficient of $`x^{\gamma}` in the signed alternant of {lean}`κ` is nonzero, then
$`\gamma = \kappa \circ w` for some {forward_lean}`w ∈ fiberSubgroup ε`. -/
theorem exists_of_coeff_signedAlternant_ne_zero {ε : ι → S} {κ γ : ι → A}
    (h : (signedAlternant R ε κ).coeff γ ≠ 0) : ∃ w ∈ fiberSubgroup ε, κ ∘ w = γ := by
  classical
  obtain ⟨w, hw, -⟩ := exists_ne_zero_of_sum_ne_zero (by rwa [coeff_signedAlternant] at h)
  exact ⟨w, (mem_filter.1 hw).2⟩

/-- Reindexing {lean}`κ` by {lean}`w ∈ fiberSubgroup ε` multiplies the signed alternant by
$`\operatorname{sgn}(w)`. -/
@[simp]
theorem signedAlternant_comp_perm {ε : ι → S} {w : Perm ι} (hw : w ∈ fiberSubgroup ε)
    (κ : ι → A) :
    signedAlternant R ε (κ ∘ w) = ((Perm.sign w : ℤ) : R) • signedAlternant R ε κ := by
  classical
  rw [signedAlternant_def, signedAlternant_def, smul_sum]
  refine sum_equiv (Equiv.mulLeft w) (fun u ↦ ?_) fun u _ ↦ ?_
  · simp only [mem_filter_univ, Equiv.coe_mulLeft, (fiberSubgroup ε).mul_mem_cancel_left hw]
  · simp [smul_single, Perm.sign_mul, ← mul_assoc, ← Int.cast_mul, Perm.coe_mul, comp_assoc]

/-- If two indices share their label and exponent, the signed alternant vanishes. -/
theorem signedAlternant_eq_zero {ε : ι → S} {κ : ι → A} {i j : ι} (hij : i ≠ j)
    (hε : ε i = ε j) (hκ : κ i = κ j) : signedAlternant R ε κ = 0 := by
  classical
  refine sum_involution (fun u _ ↦ swap i j * u) (fun u _ ↦ ?_) (fun u _ _ h ↦ ?_)
    (fun u hu ↦ by simpa using mul_mem (swap_mem_fiberSubgroup hε) (mem_filter.1 hu).2)
    (fun u _ ↦ swap_mul_self_mul i j u)
  · have hκs : κ ∘ swap i j = κ := funext fun x ↦ by
      simp only [comp_apply, swap_apply_def]; split_ifs <;> simp_all
    rw [Perm.coe_mul, ← comp_assoc, hκs, ← single_add, Perm.sign_mul, Perm.sign_swap hij]
    simp
  · exact hij (by simpa [swap_eq_one_iff] using h)

/-- The product of a Weyl antisymmetric {lean}`P` with a {lean}`Q` whose coefficients are invariant
under {lean}`fiberSubgroup ε` is Weyl antisymmetric. -/
theorem IsWeylAntisymm.mul_left [AddMonoid A] {ε : ι → S} {P Q : AddMonoidAlgebra R (ι → A)}
    (hP : IsWeylAntisymm ε P.coeff)
    (hQ : ∀ w ∈ fiberSubgroup ε, ∀ γ : ι → A, Q.coeff (γ ∘ w) = Q.coeff γ) :
    IsWeylAntisymm ε (Q * P).coeff := by
  intro w hw γ
  let e : (ι → A) ≃+ (ι → A) :=
    { toFun := (· ∘ w.symm), invFun := (· ∘ w), left_inv := fun _ ↦ by simp [comp_assoc],
      right_inv := fun _ ↦ by simp [comp_assoc], map_add' := fun _ _ ↦ rfl }
  have key (F : AddMonoidAlgebra R (ι → A)) (δ : ι → A) :
      (mapDomainRingEquiv R e F).coeff δ = F.coeff (δ ∘ w) := by
    rw [coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]; rfl
  have hQ' : mapDomainRingEquiv R e Q = Q := by ext δ; rw [key, hQ w hw]
  have hP' : mapDomainRingEquiv R e P = (Perm.sign w : ℤ) • P := by
    ext δ; rw [key, hP w hw, coeff_smul_apply, zsmul_eq_mul]
  rw [← key, map_mul, hQ', hP', mul_smul_comm, coeff_smul_apply, zsmul_eq_mul]

/-- The coefficients of a signed alternant are Weyl antisymmetric. -/
@[simp]
theorem isWeylAntisymm_signedAlternant (ε : ι → S) (κ : ι → A) :
    IsWeylAntisymm ε (signedAlternant R ε κ).coeff := by
  classical
  intro w hw γ
  rw [coeff_signedAlternant, coeff_signedAlternant, mul_sum]
  refine (sum_equiv (Equiv.mulRight w) (fun u ↦ ?_) fun u _ ↦ ?_).symm
  · simp only [mem_filter_univ, Equiv.coe_mulRight, Perm.coe_mul, ← comp_assoc,
      w.surjective.injective_comp_right.eq_iff, (fiberSubgroup ε).mul_mem_cancel_right hw]
  · simp [Perm.sign_mul, mul_comm]

end Ring

/-- Let {lean}`P` and {lean}`Q` be Weyl antisymmetric, and let each of their exponents have a
conjugate in the set {lean}`L`. If {lean}`P` and $`c \cdot Q` agree at every exponent in {lean}`L`,
they are equal. -/
theorem eq_smul_of_coeff_eq_on {R : Type*} [Ring R] {ε : ι → S} {L : Set (ι → A)} {c : R}
    {P Q : AddMonoidAlgebra R (ι → A)} (hP : IsWeylAntisymm ε P.coeff)
    (hQ : IsWeylAntisymm ε Q.coeff)
    (hP_low : ∀ γ : ι → A, P.coeff γ ≠ 0 → ∃ w ∈ fiberSubgroup ε, γ ∘ w ∈ L)
    (hQ_low : ∀ γ : ι → A, Q.coeff γ ≠ 0 → ∃ w ∈ fiberSubgroup ε, γ ∘ w ∈ L)
    (h_low : ∀ γ ∈ L, P.coeff γ = c * Q.coeff γ) : P = c • Q := by
  ext γ
  by_contra ne
  obtain ⟨w, hw, low_w⟩ := (em (P.coeff γ = 0)).elim
    (fun P_γ ↦ hQ_low γ fun Q_γ ↦ ne (by simp [P_γ, Q_γ])) (hP_low γ)
  have conj_eq : (Perm.sign w : ℤ) * P.coeff γ = c * ((Perm.sign w : ℤ) * Q.coeff γ) := by
    rw [← hP w hw γ, ← hQ w hw γ, h_low _ low_w]
  have hsq : ((Perm.sign w : ℤ) : R) * (Perm.sign w : ℤ) = 1 := by simp [← Int.cast_mul]
  apply ne
  simpa [(Int.cast_commute _ c).left_comm, ← mul_assoc, hsq] using
    congrArg ((Perm.sign w : ℤ) * · : R → R) conj_eq

end TauCeti
