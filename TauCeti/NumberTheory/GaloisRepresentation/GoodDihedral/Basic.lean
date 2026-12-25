/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Data.Nat.ModEq
import scripts.DocRoles

set_option doc.verso true

/-!
# Good-dihedral primes

Let $`\rho : G_{\mathbb{Q}} \to \operatorname{GL}_2(K)` be a residual representation of
characteristic $`p` and conductor $`N`. Khare and Wintenberger call a prime $`q \ne p`
_good-dihedral_ for $`\rho` if

1. the restriction of $`\rho` to the inertia group $`I_q` is conjugate to
   $`\operatorname{diag}(\psi, \psi^q)` for a character $`\psi` of $`I_q` whose order is a positive
   power $`t^a` of a prime $`t` with $`t \mid q + 1` and $`t > \max(Q(N/q^2), 5, p)`; and
2. $`q \equiv 1 (\operatorname{mod}(8))` and $`q \equiv 1 (\operatorname{mod}(s))` for every prime
   $`s \le \max(Q(N/q^2), p)`,

where $`Q(n)` is the greatest prime factor {forward_lean}`Nat.maxPrimeFac n` (with $`Q(1) = 1`). The
representation is _locally good-dihedral_ if such a prime exists. Since $`t \mid q + 1` and
$`t > 2`, $`t` does not divide $`q - 1`, so $`\psi` has niveau two and $`\psi^q \ne \psi`. Khare and
Wintenberger (Lemma 6.3) show that a locally good-dihedral residual Galois representation has
non-solvable image with projective image other than $`A_5`; that lemma is not proved here.

The predicates here are algebraic: they take a matrix representation a monoid homomorphism $`\rho`
from $`G` to $`\operatorname{GL}_2(K)` of an arbitrary group, a family a monoid homomorphism
$`\iota q` from $`I q` to $`G` of inertia homomorphisms, the characteristic $`p` and the conductor
$`N` as parameters. For a residual Galois representation, $`p` is the characteristic of $`K`, $`N`
its Artin conductor away from $`p`, and $`\iota q` the inclusion of the inertia group at a chosen
prime above $`q`.

## Main definitions

* {forward}`MonoidHom.IsGoodDihedralAt` ρ ι p N q: $`q` is a good-dihedral prime for $`\rho`.
* {forward}`MonoidHom.IsLocallyGoodDihedral` ρ ι p N: some prime is good-dihedral for $`\rho`.

## Main statements

* {forward}`MonoidHom.IsGoodDihedralAt.mod_eq_one_of_prime_le`,
  {forward}`MonoidHom.IsGoodDihedralAt.mod_eq_one`: the congruence conditions, including at the
  upper end $`s = p`.
* {forward}`MonoidHom.IsGoodDihedralAt.exists_pow_ne_self`: the two inertia characters $`\psi` and
  $`\psi^q` are distinct.
* {forward}`MonoidHom.IsGoodDihedralAt.exists_apply_pow_ne_apply`: some element of inertia has the
  two distinct eigenvalues $`\psi x` and $`\psi x^q`.
* {forward}`MonoidHom.isGoodDihedralAt_conj_iff`,
  {forward}`MonoidHom.isLocallyGoodDihedral_conj_iff`: both predicates are invariant under
  conjugation by $`\operatorname{GL}_2(K)`.
* {forward}`MonoidHom.IsGoodDihedralAt.map`, {forward}`MonoidHom.IsLocallyGoodDihedral.map`: both
  predicates transport along an injective ring homomorphism of the coefficients.
* {forward}`MonoidHom.not_isGoodDihedralAt_of_forall_eq_one`,
  {forward}`MonoidHom.not_isLocallyGoodDihedral_of_forall_eq_one`: a representation trivial on
  inertia is not good-dihedral.

## References

* C. Khare and J.-P. Wintenberger, _Serre's modularity conjecture (I)_, Invent. Math. 178
  (2009), Definition 2.1 and Lemma 6.3.
-/

public section

open Matrix

namespace MonoidHom

variable {G K : Type*} [Group G] [CommSemiring K] {I : ℕ → Type*} [∀ q, Group (I q)]
  {ρ : G →* GL (Fin 2) K} {ι : ∀ q, I q →* G} {p N q : ℕ}

/-- The prime {lean}`q` is *good-dihedral* for the representation
{lean}`(ρ : G →* GL (Fin 2) K)`, with respect to the inertia homomorphisms {lean}`ι`, the
characteristic {lean}`p` and the conductor {lean}`N` (Khare and Wintenberger, Definition 2.1):
{lean}`q` is a prime different from {lean}`p`; the restriction of {lean}`ρ` along {lean}`ι q` is
conjugate to $`\operatorname{diag}(\psi, \psi^q)` for a character $`\psi` of exact
order $`t^a`, where $`a > 0` and $`t` is a prime dividing $`q + 1` with
$`t > \max(Q(N/q^2), 5, p)`; and $`q \equiv 1` modulo $`8` and modulo every prime
$`s \le \max(Q(N/q^2), p)`. Here $`Q` is {name}`Nat.maxPrimeFac`. The bound $`t > 5` makes $`t` odd.
-/
structure IsGoodDihedralAt (ρ : G →* GL (Fin 2) K) (ι : ∀ q, I q →* G) (p N q : ℕ) : Prop where
  /-- A good-dihedral prime is prime. -/
  prime : q.Prime
  /-- A good-dihedral prime differs from the characteristic. -/
  ne : q ≠ p
  /-- On inertia, {lean}`ρ` is conjugate to $`\operatorname{diag}(\psi, \psi^q)` for a character
  $`\psi` of exact order $`t^a`, with $`a > 0` and $`t` a prime dividing $`q + 1` that exceeds
  $`\max(Q(N/q^2), 5, p)`. -/
  inertia : ∃ t a : ℕ, ∃ ψ : I q →* Kˣ, t.Prime ∧ t ∣ q + 1 ∧
    max (max (N / q ^ 2).maxPrimeFac 5) p < t ∧ 0 < a ∧ orderOf ψ = t ^ a ∧
    ∃ B : GL (Fin 2) K, ∀ x, ((B⁻¹ * ρ (ι q x) * B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      diagonal ![(ψ x : K), (ψ x : K) ^ q]
  /-- A good-dihedral prime is congruent to $`1` modulo $`8`. -/
  mod_eight_eq_one : q % 8 = 1
  /-- A good-dihedral prime is congruent to $`1` modulo every prime $`s \le \max(Q(N/q^2), p)`. -/
  mod_eq_one_of_prime_le : ∀ s : ℕ, s.Prime → s ≤ max (N / q ^ 2).maxPrimeFac p → q % s = 1

/-- The representation {lean}`ρ` is *locally good-dihedral* (with respect to the inertia
homomorphisms {lean}`ι`, the characteristic {lean}`p` and the conductor {lean}`N`) if some prime
$`q` is good-dihedral for it. -/
def IsLocallyGoodDihedral (ρ : G →* GL (Fin 2) K) (ι : ∀ q, I q →* G) (p N : ℕ) : Prop :=
  ∃ q, ρ.IsGoodDihedralAt ι p N q

/-- The defining condition of {name}`MonoidHom.IsLocallyGoodDihedral`. -/
theorem isLocallyGoodDihedral_iff :
    ρ.IsLocallyGoodDihedral ι p N ↔ ∃ q, ρ.IsGoodDihedralAt ι p N q :=
  Iff.rfl

/-- A good-dihedral prime makes the representation locally good-dihedral. -/
theorem IsGoodDihedralAt.isLocallyGoodDihedral (h : ρ.IsGoodDihedralAt ι p N q) :
    ρ.IsLocallyGoodDihedral ι p N :=
  ⟨q, h⟩

/-- A locally good-dihedral representation has a good-dihedral prime. -/
theorem IsLocallyGoodDihedral.exists_isGoodDihedralAt (h : ρ.IsLocallyGoodDihedral ι p N) :
    ∃ q, ρ.IsGoodDihedralAt ι p N q :=
  h

namespace IsGoodDihedralAt

/-- A good-dihedral prime is congruent to $`1` modulo the characteristic {lean}`p` when {lean}`p` is
prime: the congruence conditions include the upper end $`s = p` of their range. -/
theorem mod_eq_one (h : ρ.IsGoodDihedralAt ι p N q) (hp : p.Prime) : q % p = 1 :=
  h.mod_eq_one_of_prime_le p hp (le_max_right _ _)

/-- A good-dihedral prime is congruent to $`1` modulo $`Q(N/q^2)` when this number is prime, that
is, when $`N/q^2 > 1`. -/
theorem mod_maxPrimeFac_eq_one (h : ρ.IsGoodDihedralAt ι p N q)
    (hN : (N / q ^ 2).maxPrimeFac.Prime) : q % (N / q ^ 2).maxPrimeFac = 1 :=
  h.mod_eq_one_of_prime_le _ hN (le_max_left _ _)

/-- At a good-dihedral prime {lean}`q`, the two characters $`\psi` and $`\psi^q` by which inertia
acts are distinct: the order $`t^a` of $`\psi` does not divide $`q - 1`, because the prime $`t > 2`
divides $`q + 1`. -/
theorem exists_pow_ne_self (h : ρ.IsGoodDihedralAt ι p N q) :
    ∃ ψ : I q →* Kˣ, ψ ^ q ≠ ψ ∧ ∃ B : GL (Fin 2) K, ∀ x,
      ((B⁻¹ * ρ (ι q x) * B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        diagonal ![(ψ x : K), (ψ x : K) ^ q] := by
  obtain ⟨t, a, ψ, -, htq, hlt, ha, hψ, hB⟩ := h.inertia
  refine ⟨ψ, fun hψq => ?_, hB⟩
  have hq := h.prime.one_le
  have h5 : 5 < t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hlt
  -- `ψ ^ q = ψ ^ 1`, so `t ∣ t ^ a ∣ q - 1`, which is impossible as `t > 2` divides `q + 1`.
  have hdvd : t ∣ q - 1 := (dvd_pow_self t ha.ne').trans <| hψ ▸ (Nat.modEq_iff_dvd' hq).mp
    ((pow_eq_pow_iff_modEq (x := ψ) (m := 1)).mp (by rwa [pow_one])).symm
  exact Nat.not_dvd_sub_one_of_dvd_add_one (by omega) htq hdvd

/-- At a good-dihedral prime {lean}`q`, some element $`x` of inertia has $`\psi x^q \ne \psi x`, so
$`\rho(\iota_q x)` has the two distinct eigenvalues $`\psi x` and $`\psi x^q`. -/
theorem exists_apply_pow_ne_apply (h : ρ.IsGoodDihedralAt ι p N q) :
    ∃ ψ : I q →* Kˣ, ∃ x, ψ x ^ q ≠ ψ x ∧ ∃ B : GL (Fin 2) K, ∀ y,
      ((B⁻¹ * ρ (ι q y) * B : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        diagonal ![(ψ y : K), (ψ y : K) ^ q] := by
  obtain ⟨ψ, hψq, hB⟩ := h.exists_pow_ne_self
  obtain ⟨x, hx⟩ : ∃ x, ψ x ^ q ≠ ψ x := by
    contrapose! hψq
    ext1 x
    simp [hψq x]
  exact ⟨ψ, x, hx, hB⟩

end IsGoodDihedralAt

/-- Good-dihedrality transports along conjugation of the representation by
$`B \in \operatorname{GL}_2(K)`. -/
theorem IsGoodDihedralAt.conj (h : ρ.IsGoodDihedralAt ι p N q) (B : GL (Fin 2) K) :
    ((MulAut.conj B : GL (Fin 2) K →* GL (Fin 2) K).comp ρ).IsGoodDihedralAt ι p N q := by
  obtain ⟨t, a, ψ, ht, htq, hlt, ha, hψ, B', hB'⟩ := h.inertia
  refine { h with inertia := ⟨t, a, ψ, ht, htq, hlt, ha, hψ, B * B', fun x => ?_⟩ }
  rw [← hB' x]
  congr 1
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply]
  group

/-- Good-dihedrality transports along an injective ring homomorphism {lean}`f : K →+* L` of the
coefficients, such as the inclusion of a field into an algebraic closure. -/
theorem IsGoodDihedralAt.map {K L : Type*} [CommRing K] [CommRing L] {ρ : G →* GL (Fin 2) K}
    (h : ρ.IsGoodDihedralAt ι p N q) {f : K →+* L} (hf : Function.Injective f) :
    ((GeneralLinearGroup.map f).comp ρ).IsGoodDihedralAt ι p N q := by
  obtain ⟨t, a, ψ, ht, htq, hlt, ha, hψ, B, hB⟩ := h.inertia
  refine { h with inertia := ⟨t, a, (Units.map (f : K →* L)).comp ψ, ht, htq, hlt, ha, ?_,
    GeneralLinearGroup.map f B, fun x => ?_⟩ }
  · rw [← hψ]
    refine orderOf_eq_orderOf_iff.2 fun n => ?_
    simp only [MonoidHom.ext_iff, MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
      ← map_pow, (Units.map_injective (f := (f : K →* L)) hf).eq_iff' (map_one _)]
  · rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
    ext i j
    rw [GeneralLinearGroup.map_apply, hB x]
    fin_cases i <;> fin_cases j <;> simp

/-- Local good-dihedrality transports along an injective ring homomorphism {lean}`f : K →+* L` of
the coefficients. -/
theorem IsLocallyGoodDihedral.map {K L : Type*} [CommRing K] [CommRing L] {ρ : G →* GL (Fin 2) K}
    (h : ρ.IsLocallyGoodDihedral ι p N) {f : K →+* L} (hf : Function.Injective f) :
    ((GeneralLinearGroup.map f).comp ρ).IsLocallyGoodDihedral ι p N :=
  let ⟨_, hq⟩ := h.exists_isGoodDihedralAt
  (hq.map hf).isLocallyGoodDihedral

/-- *Good-dihedrality is invariant under conjugation* of the representation by
$`B \in \operatorname{GL}_2(K)`. -/
@[simp]
theorem isGoodDihedralAt_conj_iff (B : GL (Fin 2) K) :
    ((MulAut.conj B : GL (Fin 2) K →* GL (Fin 2) K).comp ρ).IsGoodDihedralAt ι p N q ↔
      ρ.IsGoodDihedralAt ι p N q := by
  refine ⟨fun h => ?_, fun h => h.conj B⟩
  have hρ : (MulAut.conj B⁻¹ : GL (Fin 2) K →* GL (Fin 2) K).comp
      ((MulAut.conj B : GL (Fin 2) K →* GL (Fin 2) K).comp ρ) = ρ := by
    ext1 x
    simp [MulAut.conj_apply, mul_assoc]
  simpa only [hρ] using h.conj B⁻¹

/-- *Local good-dihedrality is invariant under conjugation* of the representation by
$`B \in \operatorname{GL}_2(K)`. -/
@[simp]
theorem isLocallyGoodDihedral_conj_iff (B : GL (Fin 2) K) :
    ((MulAut.conj B : GL (Fin 2) K →* GL (Fin 2) K).comp ρ).IsLocallyGoodDihedral ι p N ↔
      ρ.IsLocallyGoodDihedral ι p N := by
  simp only [isLocallyGoodDihedral_iff, isGoodDihedralAt_conj_iff]

/-- A representation that is trivial on the inertia at {lean}`q` is not good-dihedral at {lean}`q`:
the inertia character $`\psi` would be trivial, but it has order $`t^a` with $`t` prime and
$`a > 0`. -/
theorem not_isGoodDihedralAt_of_forall_eq_one (hρ : ∀ x, ρ (ι q x) = 1) :
    ¬ ρ.IsGoodDihedralAt ι p N q := by
  intro h
  obtain ⟨t, a, ψ, ht, -, -, ha, hψ, B, hB⟩ := h.inertia
  have hψ1 : ψ = 1 := by
    ext x
    have := congrFun₂ (hB x) 0 0
    simpa [hρ] using this.symm
  rw [hψ1, orderOf_one] at hψ
  exact (Nat.one_lt_pow ha.ne' ht.one_lt).ne hψ

/-- A representation that is trivial on every inertia group is not locally good-dihedral. -/
theorem not_isLocallyGoodDihedral_of_forall_eq_one (hρ : ∀ q x, ρ (ι q x) = 1) :
    ¬ ρ.IsLocallyGoodDihedral ι p N :=
  fun ⟨q, h⟩ => not_isGoodDihedralAt_of_forall_eq_one (hρ q) h

end MonoidHom
