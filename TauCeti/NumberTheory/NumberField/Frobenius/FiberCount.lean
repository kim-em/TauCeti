/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# How many primes carry a given Frobenius element

Let $`L / K` be a finite Galois extension of number fields, $`\mathfrak{p}` an ideal of
$`\mathcal{O} K` and $`\sigma` an element of $`\operatorname{Gal}(L/K)`. The primes of
$`\mathcal{O} L` above $`\mathfrak{p}` at which $`\sigma` is an arithmetic Frobenius form the
_fiber_ of $`\sigma`, and {name}`Ideal.frobenius_fiber_card_eq_of_isConj` shows that conjugate
elements have fibers of the same size. This file computes that size, at a prime where $`\sigma` is a
Frobenius and $`L / K` is unramified:

```
#(fiber of σ) * orderOf σ = #Centralizer_{Gal(L/K)}(σ)
```

The reason is that the fiber is a single orbit. $`\operatorname{Gal}(L/K)` acts transitively on the
primes above $`\mathfrak{p}`, and the Frobenius at $`\tau \cdot Q` is $`\tau \sigma \tau^{-1}`, so
the elements carrying $`Q` to another member of the fiber are exactly those commuting with
$`\sigma`. The stabilizer of $`Q` inside that centralizer is the decomposition group
$`\langle\sigma\rangle`, whose order is $`\operatorname{orderOf}(\sigma)`, and the orbit-stabilizer
theorem gives the count.

The identity is stated as a product rather than as
$`\#\operatorname{Centralizer}(\sigma) / \operatorname{orderOf}(\sigma)` so that it says something
without a separate divisibility: $`\operatorname{orderOf}(\sigma)` divides the centralizer's order
because $`\langle\sigma\rangle` is a subgroup of it, and
{name (scope := "TauCeti.Algebra.Group.Conj")}`ConjClasses.card_carrier_mul_orderOf_dvd` records the
companion divisibility for a whole conjugacy class.

## Main results

* {forward}`Ideal.frobenius_fiber_eq_orbit_centralizer`: the fiber of $`\sigma` above
  $`\mathfrak{p}` is the orbit of any of its members under the centralizer of $`\sigma`.
* {forward}`Ideal.frobenius_fiber_card_mul_orderOf_eq_card_centralizer`: its size, times
  $`\operatorname{orderOf}(\sigma)`, is the order of that centralizer.
* {forward (full := IsDedekindDomain.HeightOneSpectrum.frobeniusFiberEquiv)}`HeightOneSpectrum.frobeniusFiberEquiv`:
  the height-one-prime and ideal representations of the fiber are equivalent.

## References

* Sharifi, _Algebraic Number Theory_, Theorem 7.2.2 (p. 143).
* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter I, §9.
-/

public section

open scoped NumberField Pointwise
open IsDedekindDomain (HeightOneSpectrum)

namespace Ideal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- *The Frobenius fiber is an orbit of the centralizer.* Let {lean}`Q` be a prime of {lean}`𝓞 L`
above an ideal {lean}`𝔭` of {lean}`𝓞 K`, unramified over {lean}`𝓞 K`, with {lean}`σ` an arithmetic
Frobenius at {lean}`Q`. Then the primes above {lean}`𝔭` admitting {lean}`σ` as a Frobenius are
exactly the translates of {lean}`Q` by elements commuting with {lean}`σ`.

The Frobenius elements at $`\tau \cdot Q` are the conjugates $`\tau \sigma \tau^{-1}`
({name}`Ideal.isArithFrobAt_pointwise_smul_iff_eq_conj`), so an element of
$`\operatorname{Gal}(L/K)` carries {lean}`Q` into the fiber exactly when conjugation by it fixes
{lean}`σ`; the translates by such elements lie in the fiber by
{name}`Ideal.exists_isArithFrobAt_smul`. Transitivity of the action on the primes above {lean}`𝔭` is
what makes every member of the fiber such a translate. -/
theorem frobenius_fiber_eq_orbit_centralizer (𝔭 : Ideal (𝓞 K)) {σ : L ≃ₐ[K] L}
    (Q : Ideal (𝓞 L)) [IsGalois K L] [Q.IsPrime] [Q.LiesOver 𝔭]
    [Algebra.IsUnramifiedAt (𝓞 K) Q]
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    {P : Ideal (𝓞 L) | ∃ (_ : P.IsPrime) (_ : P.LiesOver 𝔭) (_ : P ≠ ⊥),
        IsArithFrobAt (𝓞 K) σ P}
      = MulAction.orbit (Subgroup.centralizer {σ}) Q := by
  ext P
  constructor
  · rintro ⟨_, _, -, hfrob⟩
    obtain ⟨τ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup 𝔭 Q P (L ≃ₐ[K] L)
    have h := (Q.isArithFrobAt_pointwise_smul_iff_eq_conj hσ τ σ).mp hfrob
    exact ⟨⟨τ, Subgroup.mem_centralizer_singleton_iff.mpr (eq_mul_inv_iff_mul_eq.mp h).symm⟩,
      Subgroup.smul_def _ Q⟩
  · rintro ⟨⟨τ, hτ⟩, hP⟩
    simp only [Subgroup.smul_def] at hP
    subst hP
    have hconj : τ * σ * τ⁻¹ = σ := by
      rw [mul_inv_eq_iff_eq_mul, Subgroup.mem_centralizer_singleton_iff.mp hτ]
    exact Ideal.exists_isArithFrobAt_smul hconj ⟨inferInstance, inferInstance, hσ.ne_bot, hσ⟩

/-- *The size of a Frobenius fiber.* At an unramified prime {lean}`Q` above an ideal {lean}`𝔭` with
arithmetic Frobenius {lean}`σ`, the number of primes above {lean}`𝔭` admitting {lean}`σ` as a
Frobenius, times the order of {lean}`σ`, is the order of the centralizer of {lean}`σ` in
$`\operatorname{Gal}(L/K)`.

This is the orbit-stabilizer theorem applied to {name}`frobenius_fiber_eq_orbit_centralizer`: the
stabilizer of {lean}`Q` in the centralizer is the decomposition group $`\langle\sigma\rangle`, of
order {lean}`orderOf σ`.

Compare {name}`Ideal.frobenius_fiber_card_eq_of_isConj`, which says fibers of conjugate elements
have equal size without saying what that size is. -/
theorem frobenius_fiber_card_mul_orderOf_eq_card_centralizer (𝔭 : Ideal (𝓞 K))
    {σ : L ≃ₐ[K] L} (Q : Ideal (𝓞 L)) [IsGalois K L] [Q.IsPrime] [Q.LiesOver 𝔭]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Nat.card {P : Ideal (𝓞 L) // ∃ (_ : P.IsPrime) (_ : P.LiesOver 𝔭) (_ : P ≠ ⊥),
        IsArithFrobAt (𝓞 K) σ P} * orderOf σ
      = Nat.card (Subgroup.centralizer {σ}) := by
  have hle : Subgroup.zpowers σ ≤ Subgroup.centralizer {σ} :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have hstab : MulAction.stabilizer (Subgroup.centralizer {σ}) Q
      = (Subgroup.zpowers σ).subgroupOf (Subgroup.centralizer {σ}) := by
    ext τ
    rw [Subgroup.mem_subgroupOf, Q.zpowers_eq_stabilizer_of_isArithFrobAt hσ,
      MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  have key := Nat.card_congr
    (MulAction.orbitProdStabilizerEquivGroup (Subgroup.centralizer {σ}) Q)
  rw [Nat.card_prod, hstab, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
    Nat.card_zpowers] at key
  have hcard : Nat.card {P : Ideal (𝓞 L) // ∃ (_ : P.IsPrime) (_ : P.LiesOver 𝔭) (_ : P ≠ ⊥),
      IsArithFrobAt (𝓞 K) σ P}
      = Nat.card (MulAction.orbit (Subgroup.centralizer {σ}) Q) :=
    Nat.card_congr (Set.equivOfEq (frobenius_fiber_eq_orbit_centralizer 𝔭 Q hσ))
  rw [hcard]
  exact key

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- The equivalence between the height-one-prime and ideal representations of a Frobenius fiber
above {lean}`p`, induced by {name}`HeightOneSpectrum.asIdeal`. -/
noncomputable def frobeniusFiberEquiv
    (p : HeightOneSpectrum (𝓞 K)) (sigma : L ≃ₐ[K] L) :
    {Q : HeightOneSpectrum (𝓞 L) //
        Q.under (𝓞 K) = p ∧ IsArithFrobAt (𝓞 K) sigma Q.asIdeal} ≃
      {Q : Ideal (𝓞 L) // ∃ (_ : Q.IsPrime) (_ : Q.LiesOver p.asIdeal) (_ : Q ≠ ⊥),
        IsArithFrobAt (𝓞 K) sigma Q} := by
  let hdiv : ∀ Q : HeightOneSpectrum (𝓞 L),
      Q.under (𝓞 K) = p ↔
        Q.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal := fun Q ↦ by
    rw [← Ideal.liesOver_iff_dvd_map Q.isPrime.ne_top]
    exact ⟨fun h ↦ ⟨(congrArg HeightOneSpectrum.asIdeal h).symm⟩,
      fun h ↦ HeightOneSpectrum.ext h.over.symm⟩
  let domainEquiv :
      {Q : HeightOneSpectrum (𝓞 L) //
          Q.under (𝓞 K) = p ∧ IsArithFrobAt (𝓞 K) sigma Q.asIdeal} ≃
        {Q : {Q : HeightOneSpectrum (𝓞 L) //
            Q.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal} //
          IsArithFrobAt (𝓞 K) sigma Q.val.asIdeal} :=
    (Equiv.subtypeEquivRight fun Q ↦ and_congr (hdiv Q) Iff.rfl).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  let coreEquiv :
      {Q : {Q : HeightOneSpectrum (𝓞 L) //
          Q.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal} //
        IsArithFrobAt (𝓞 K) sigma Q.val.asIdeal} ≃
        {Q : p.asIdeal.primesOver (𝓞 L) // IsArithFrobAt (𝓞 K) sigma Q.val} :=
    (HeightOneSpectrum.equivPrimesOver (𝓞 L) p.ne_bot).subtypeEquiv fun _ ↦ Iff.rfl
  let codomainEquiv :
      {Q : p.asIdeal.primesOver (𝓞 L) // IsArithFrobAt (𝓞 K) sigma Q.val} ≃
        {Q : Ideal (𝓞 L) // ∃ (_ : Q.IsPrime) (_ : Q.LiesOver p.asIdeal) (_ : Q ≠ ⊥),
          IsArithFrobAt (𝓞 K) sigma Q} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun Q : Ideal (𝓞 L) ↦ Q ∈ p.asIdeal.primesOver (𝓞 L))
      (fun Q ↦ IsArithFrobAt (𝓞 K) sigma Q)).trans
      (Equiv.subtypeEquivRight fun Q ↦ by
        constructor
        · rintro ⟨hQ, hfrob⟩
          exact ⟨hQ.1, hQ.2, Ideal.ne_bot_of_mem_primesOver p.ne_bot hQ, hfrob⟩
        · rintro ⟨hprime, hover, -, hfrob⟩
          exact ⟨⟨hprime, hover⟩, hfrob⟩)
  exact domainEquiv.trans (coreEquiv.trans codomainEquiv)

@[simp]
theorem frobeniusFiberEquiv_apply
    (p : HeightOneSpectrum (𝓞 K)) (sigma : L ≃ₐ[K] L)
    (Q : {Q : HeightOneSpectrum (𝓞 L) //
      Q.under (𝓞 K) = p ∧ IsArithFrobAt (𝓞 K) sigma Q.asIdeal}) :
    (p.frobeniusFiberEquiv sigma Q : Ideal (𝓞 L)) = Q.val.asIdeal := by
  -- `subtypeEquivRight` and `subtypeSubtypeEquivSubtypeInter` only reassociate predicates and
  -- proof fields, so they have no value-level application lemma. Reducing those identity-on-values
  -- wrappers is stable; the sole data-changing component is `equivPrimesOver`, whose public
  -- application lemma completes the proof below.
  change ((HeightOneSpectrum.equivPrimesOver (𝓞 L) p.ne_bot) _ : Ideal (𝓞 L)) =
    Q.val.asIdeal
  rw [HeightOneSpectrum.equivPrimesOver_apply]
  rfl

@[simp]
theorem frobeniusFiberEquiv_symm_apply_asIdeal
    (p : HeightOneSpectrum (𝓞 K)) (sigma : L ≃ₐ[K] L)
    (Q : {Q : Ideal (𝓞 L) // ∃ (_ : Q.IsPrime) (_ : Q.LiesOver p.asIdeal) (_ : Q ≠ ⊥),
      IsArithFrobAt (𝓞 K) sigma Q}) :
    ((p.frobeniusFiberEquiv sigma).symm Q).val.asIdeal = Q.val := by
  calc
    ((p.frobeniusFiberEquiv sigma).symm Q).val.asIdeal =
        (p.frobeniusFiberEquiv sigma
          ((p.frobeniusFiberEquiv sigma).symm Q) : Ideal (𝓞 L)) :=
      (p.frobeniusFiberEquiv_apply sigma _).symm
    _ = Q.val := congrArg Subtype.val
      ((p.frobeniusFiberEquiv sigma).apply_symm_apply Q)

/-- *The absolute Frobenius fibre, counted.* The primes of {lean}`L` over {lean}`p` at which
{lean}`σ` is an arithmetic Frobenius form a single orbit of the centralizer of {lean}`σ`, whose
stabilizer is $`\langle\sigma\rangle`, so there are
$`\#\operatorname{Centralizer}(\sigma) / \operatorname{orderOf}(\sigma)` of them.

This is {name}`Ideal.frobenius_fiber_card_mul_orderOf_eq_card_centralizer` solved for the fibre and
re-indexed: that theorem states the product and is indexed by ideals lying over {lean}`p.asIdeal`,
while counting arguments over a number field index by {name}`HeightOneSpectrum` primes contracting
to {lean}`p`. {name}`HeightOneSpectrum.frobeniusFiberEquiv` bridges the two indexings, and the
division is exact because {lean}`orderOf σ` is the size of a stabilizer inside the acting group. -/
theorem frobenius_fiber_card_eq_card_centralizer_div_orderOf (p : HeightOneSpectrum (𝓞 K))
    {σ : L ≃ₐ[K] L} (Q : Ideal (𝓞 L)) [IsGalois K L] [Q.IsPrime] [Q.LiesOver p.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Nat.card {R : HeightOneSpectrum (𝓞 L) //
        R.under (𝓞 K) = p ∧ IsArithFrobAt (𝓞 K) σ R.asIdeal} =
      Nat.card (Subgroup.centralizer {σ}) / orderOf σ :=
  (Nat.card_congr (p.frobeniusFiberEquiv σ)).trans <|
    Nat.eq_div_of_mul_eq_left (orderOf_pos σ).ne'
      (Ideal.frobenius_fiber_card_mul_orderOf_eq_card_centralizer p.asIdeal Q hσ)

end IsDedekindDomain.HeightOneSpectrum
