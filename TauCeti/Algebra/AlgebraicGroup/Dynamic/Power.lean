/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import scripts.DocRoles

set_option doc.verso true

/-!
# Dynamic subgroups of a power of a cocharacter

For a cocharacter $`\lambda : \mathbb{G}_m \to G` and an integer $`n`, the power
$`\lambda^n : t \mapsto \lambda(t^n)` is again a cocharacter. On coordinates it is $`\lambda`
followed by the substitution $`T \mapsto T^n` of the Laurent variable, so conjugation by the generic
point of $`\lambda^n` is conjugation by the generic point of $`\lambda` followed by that
substitution. For $`n > 0` the substitution matches the negative coefficients of the two conjugation
families and preserves the constant coefficient. Hence

* $`P(\lambda^n) = P(\lambda)` and $`U(\lambda^n) = U(\lambda)` for $`n > 0`, and the two limit
  homomorphisms agree;
* $`Z(\lambda^n) = Z(\lambda)` for $`n \ne 0`, because the substitution is injective.

These hold on points over every commutative value semiring, and for the defining Hopf ideals
over a commutative ring, with no field, smoothness or finite-type hypothesis. The power
{name}`BialgHom.powCocharacter` and its point formula are in
{module}`TauCeti.Algebra.AlgebraicGroup.Dynamic.Points`.

## Main declarations

* {forward}`BialgHom.conjugate_powCocharacter`: generic conjugation by $`\lambda^n` is generic
  conjugation by $`\lambda` followed by $`T \mapsto T^n`;
  {forward}`BialgHom.coeff_conjugate_powCocharacter` is its coefficientwise form.
* {forward}`BialgHom.parabolic_powCocharacter`, {forward}`BialgHom.levi_powCocharacter`,
  {forward}`BialgHom.unipotent_powCocharacter` and {forward}`BialgHom.limit_powCocharacter`: the
  dynamic subgroups and the limit homomorphism of $`\lambda^n`.
* {forward}`BialgHom.parabolicDefiningHopfIdeal_powCocharacter`,
  {forward}`BialgHom.leviDefiningHopfIdeal_powCocharacter` and
  {forward}`BialgHom.unipotentDefiningHopfIdeal_powCocharacter`: the same closed subgroup schemes.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, §2.1.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter

namespace BialgHom

section HopfAlgebra

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [CommSemiring A] [Algebra R A]

/-- *Generic conjugation by a power of a cocharacter*: conjugation by the generic point of
$`\lambda^n` is conjugation by the generic point of $`\lambda` followed by the substitution
$`T \mapsto T^n`. -/
theorem conjugate_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ)
    (g : WithConv (H →ₐ[R] A)) :
    conjugate A (l.powCocharacter n) g =
      AlgHom.mapValue (AddMonoidAlgebra.mapDomainAlgHom R A (AddMonoidHom.mulRight n))
        (conjugate A l g) := by
  set ψ : LaurentPolynomial A →ₐ[R] LaurentPolynomial A :=
    AddMonoidAlgebra.mapDomainAlgHom R A (AddMonoidHom.mulRight n)
  have hu : Units.map ψ.toMonoidHom (LaurentPolynomial.genericUnit A) =
      LaurentPolynomial.genericUnit A ^ n := by
    apply Units.ext
    simp only [Units.coe_map, LaurentPolynomial.genericUnit_val,
      LaurentPolynomial.genericUnit_zpow_val, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ψ,
      LaurentPolynomial.mapDomainAlgHom_mulRight_T, one_mul]
  rw [mapValue_conjugate, hu, LaurentPolynomial.mapDomainAlgHom_mulRight_comp_toAlgHom,
    conjugate_apply,
    genericPoint_eq_pointsHom, pointsHom_powCocharacter, constPoint_apply, AlgHom.mapValue_apply]

/-- The Laurent coefficients of generic conjugation by $`\lambda^n` are those of generic conjugation
by $`\lambda`, moved along the substitution $`T \mapsto T^n` of exponents. -/
theorem coeff_conjugate_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ)
    (g : WithConv (H →ₐ[R] A)) (h : H) (k : ℤ) :
    ((conjugate A (l.powCocharacter n) g).ofConv h).coeff k =
      Finsupp.mapDomain (· * n) ((conjugate A l g).ofConv h).coeff k := by
  rw [conjugate_powCocharacter]
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidHom.coe_mulRight,
    AddMonoidAlgebra.coeff_mapDomain]

/-- *The dynamic parabolic of a positive power*: $`P(\lambda^n) = P(\lambda)` for $`n > 0`. -/
@[simp]
theorem parabolic_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) {n : ℤ} (hn : 0 < n) :
    parabolic A (l.powCocharacter n) = parabolic A l := by
  have hinj : Function.Injective (· * n) := mul_left_injective₀ hn.ne'
  ext g
  rw [mem_parabolic_iff_forall_coeff_conjugate_eq_zero,
    mem_parabolic_iff_forall_coeff_conjugate_eq_zero]
  refine forall_congr' fun h ↦ ?_
  simp only [coeff_conjugate_powCocharacter]
  constructor
  · intro hc k hk
    rw [← Finsupp.mapDomain_apply_of_injective hinj]
    exact hc (k * n) (mul_neg_of_neg_of_pos hk hn)
  · intro hc k hk
    by_cases hk' : k ∈ Set.range (· * n)
    · obtain ⟨j, rfl⟩ := hk'
      rw [Finsupp.mapDomain_apply_of_injective hinj]
      exact hc j (neg_of_mul_neg_left hk hn.le)
    · exact Finsupp.mapDomain_of_notMem_range _ _ hk'

/-- *The limit homomorphism of a power*: for $`n \ne 0`, a point in the dynamic parabolics of
both $`\lambda^n` and $`\lambda` has the same limit for both cocharacters. -/
theorem limit_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) {n : ℤ} (hn : n ≠ 0)
    {g : WithConv (H →ₐ[R] A)} (hgn : g ∈ parabolic A (l.powCocharacter n))
    (hg : g ∈ parabolic A l) :
    limit A (l.powCocharacter n) ⟨g, hgn⟩ = limit A l ⟨g, hg⟩ := by
  ext h
  rw [limit_apply_eq_coeff_conjugate, limit_apply_eq_coeff_conjugate,
    coeff_conjugate_powCocharacter]
  simpa only [zero_mul] using
    Finsupp.mapDomain_apply_of_injective (mul_left_injective₀ hn) _ (0 : ℤ)

/-- *The dynamic unipotent subgroup of a positive power*: $`U(\lambda^n) = U(\lambda)` for $`n > 0`.
-/
@[simp]
theorem unipotent_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) {n : ℤ} (hn : 0 < n) :
    unipotent A (l.powCocharacter n) = unipotent A l := by
  ext g
  simp only [mem_unipotent_iff]
  constructor
  · rintro ⟨hgn, h1⟩
    have hg : g ∈ parabolic A l := by rwa [← parabolic_powCocharacter l hn]
    exact ⟨hg, by rwa [← limit_powCocharacter l hn.ne' hgn hg]⟩
  · rintro ⟨hg, h1⟩
    have hgn : g ∈ parabolic A (l.powCocharacter n) := by rwa [parabolic_powCocharacter l hn]
    exact ⟨hgn, by rwa [limit_powCocharacter l hn.ne' hgn hg]⟩

/-- *The dynamic Levi subgroup of a nonzero power*: $`Z(\lambda^n) = Z(\lambda)` for $`n \ne 0`. -/
@[simp]
theorem levi_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) {n : ℤ} (hn : n ≠ 0) :
    levi A (l.powCocharacter n) = levi A l := by
  set ψ : LaurentPolynomial A →ₐ[R] LaurentPolynomial A :=
    AddMonoidAlgebra.mapDomainAlgHom R A (AddMonoidHom.mulRight n)
  have hψ : Function.Injective ψ :=
    AddMonoidAlgebra.mapDomain_injective (mul_left_injective₀ hn)
  have hconst (g : WithConv (H →ₐ[R] A)) :
      AlgHom.mapValue ψ (constPoint A g) = constPoint A g := by
    rw [constPoint_apply, AlgHom.mapValue_apply, ofConv_toConv, ← AlgHom.comp_assoc,
      LaurentPolynomial.mapDomainAlgHom_mulRight_comp_toAlgHom]
  ext g
  rw [mem_levi_iff, mem_levi_iff, conjugate_powCocharacter]
  refine Iff.trans ?_ (AlgHom.mapValue_injective hψ).eq_iff
  rw [hconst]

end HopfAlgebra

/-! ### The defining Hopf ideals -/

section HopfIdeal

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The defining Hopf ideal of the dynamic parabolic of $`\lambda^n` is that of $`\lambda`, for
$`n > 0`. -/
@[simp]
theorem parabolicDefiningHopfIdeal_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) {n : ℤ}
    (hn : 0 < n) : parabolicDefiningHopfIdeal (l.powCocharacter n) =
      parabolicDefiningHopfIdeal l := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := _root_.CommHopfAlgCat.of R H)
  rintro ⟨A⟩
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    quotientPointsSubgroup_parabolicDefiningHopfIdeal, parabolic_powCocharacter l hn]

/-- The defining Hopf ideal of the dynamic Levi of $`\lambda^n` is that of $`\lambda`, for
$`n \ne 0`. -/
@[simp]
theorem leviDefiningHopfIdeal_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) {n : ℤ}
    (hn : n ≠ 0) : leviDefiningHopfIdeal (l.powCocharacter n) = leviDefiningHopfIdeal l := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := _root_.CommHopfAlgCat.of R H)
  intro A
  rw [quotientPointsSubgroup_leviDefiningHopfIdeal, quotientPointsSubgroup_leviDefiningHopfIdeal,
    levi_powCocharacter l hn]

/-- The defining Hopf ideal of the dynamic unipotent subgroup of $`\lambda^n` is that of $`\lambda`,
for $`n > 0`. -/
@[simp]
theorem unipotentDefiningHopfIdeal_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) {n : ℤ}
    (hn : 0 < n) :
    (l.powCocharacter n).unipotentDefiningHopfIdeal = l.unipotentDefiningHopfIdeal := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := _root_.CommHopfAlgCat.of R H)
  rintro ⟨A⟩
  rw [quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    quotientPointsSubgroup_unipotentDefiningHopfIdeal, unipotent_powCocharacter l hn]

end HopfIdeal

end BialgHom
