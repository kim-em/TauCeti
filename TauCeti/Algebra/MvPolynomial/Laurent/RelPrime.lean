/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.MonoidAlgebra.RayRelPrime
public import TauCeti.Algebra.MvPolynomial.Division
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Units and relative primality between polynomial and Laurent rings

Inverting the variables via
{forward_lean (ns := TauCeti.LaurentRing)}`(MvPolynomial.toLaurent : MvPolynomial K R →ₐ[R] LaurentRing R K)`
turns every monic monomial {forward_lean (ns := MvPolynomial)}`monomial n 1` into a unit while
preserving all divisibility relations that are prime to the coordinate hyperplanes $`X_i = 0`.
Over a commutative semiring $`R` without zero divisors, this file characterizes the polynomials
that become units in the Laurent ring, establishes descent and unconditional ascent of
{name}`IsRelPrime` along {name}`MvPolynomial.toLaurent`, and transfers ray relative primality
from {name}`AddMonoidAlgebra` to both $`\operatorname{LaurentRing}(R, K)` and
$`\operatorname{MvPolynomial}(K, R)`.

In {forward_lean (ns := TauCeti.LaurentRing)}`LaurentRing ℤ (Fin 2)` (and in multivariable
polynomial or Laurent rings of dimension at least two), {name}`IsRelPrime` is strictly weaker than
ideal coprimality {name}`IsCoprime`: for instance
{forward_lean (ns := TauCeti.LaurentRing)}`(1 + X 0 : LaurentRing ℤ (Fin 2))` and
{forward_lean (ns := TauCeti.LaurentRing)}`(1 + X 1 : LaurentRing ℤ (Fin 2))` have only unit common
divisors yet both vanish under evaluation at $`(-1, -1)`, so the ideal they span is proper.

## Main results

* {forward}`MvPolynomial.isUnit_toLaurent_iff`: over a nontrivial semiring without zero divisors,
  $`\operatorname{toLaurent}(p)` is a unit iff $`p = \operatorname{monomial}(n, r)` with $`r` a
  unit.
* {forward}`MvPolynomial.isUnit_iff_isUnit_toLaurent_and_forall_not_X_dvd`: $`p` is a unit of
  $`\operatorname{MvPolynomial}(K, R)` iff $`\operatorname{toLaurent}(p)` is a unit and no variable
  $`X_i` divides $`p`.
* {forward}`MvPolynomial.isRelPrime_of_toLaurent`: if $`\operatorname{toLaurent}(p)` and
  $`\operatorname{toLaurent}(q)` are relatively prime and no variable $`X_i` divides both $`p` and
  $`q`, then $`\operatorname{IsRelPrime}(p, q)`.
* {forward}`MvPolynomial.toLaurent_dvd_toLaurent_iff_of_forall_not_X_dvd`: when no variable divides
  $`g`, $`\operatorname{toLaurent}(g) \mid \operatorname{toLaurent}(p) \leftrightarrow g \mid p`.
* {forward}`MvPolynomial.isRelPrime_toLaurent` and
  {forward}`MvPolynomial.isRelPrime_iff_isRelPrime_toLaurent`: {name}`IsRelPrime` ascends
  unconditionally along {name (full := MvPolynomial.toLaurent)}`toLaurent`, giving the full
  equivalence
  $`\operatorname{IsRelPrime}(p, q) \leftrightarrow \operatorname{IsRelPrime}(\operatorname{toLaurent}(p), \operatorname{toLaurent}(q)) \land \forall i, \lnot (X(i) \mid p \land X(i) \mid q)`.
* {forward}`MvPolynomial.isRelPrime_prod_one_add_monomial` and
  {forward}`TauCeti.LaurentRing.isRelPrime_prod_one_add_smul_X`: relative primality of binomials and
  finite products of binomials along $`\mathbb{Z}`-linearly independent rays in
  $`\operatorname{MvPolynomial}(K, R)` and along distinct variables in
  $`\operatorname{LaurentRing}(R, K)`.
-/

public section

open AddMonoidAlgebra TauCeti

namespace MvPolynomial

section CommSemiring

variable {R K : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- Over a nontrivial commutative semiring without zero divisors, {lean}`toLaurent p` is a unit of
{lean}`LaurentRing R K` if and only if {lean}`p` is a monomial with a unit coefficient. -/
theorem isUnit_toLaurent_iff [Nontrivial R] {p : MvPolynomial K R} :
    IsUnit (toLaurent p) ↔ ∃ (n : K →₀ ℕ) (r : R), IsUnit r ∧ p = monomial n r := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨m, r, -, hr, heq⟩ := (AddMonoidAlgebra.isUnit_iff_exists_single _).mp hu
    have hm_supp : m ∈ (toLaurent p).coeff.support := by
      simpa [heq] using hr.ne_zero
    have hm_nonneg : ∀ i, 0 ≤ m i :=
      mem_range_toLaurent_iff.mp (AlgHom.mem_range_self toLaurent p) m hm_supp
    let n : K →₀ ℕ := m.mapRange Int.toNat Int.toNat_zero
    have hnm : n.mapRange Nat.cast Nat.cast_zero = m := by
      ext i
      simpa [n] using hm_nonneg i
    refine ⟨n, r, hr, toLaurent_injective ?_⟩
    rw [heq, toLaurent_monomial, hnm]
  · rintro ⟨n, r, hr, rfl⟩
    rw [toLaurent_monomial]
    exact (AddMonoidAlgebra.isUnit_single_iff _ r).mpr ⟨⟨toAddUnits _, rfl⟩, hr⟩

/-- Over a nontrivial commutative semiring without zero divisors, {lean}`p : MvPolynomial K R` is a
unit if and only if {lean}`toLaurent p` is a unit and no variable $`X_i` divides {lean}`p`. -/
theorem isUnit_iff_isUnit_toLaurent_and_forall_not_X_dvd [Nontrivial R] {p : MvPolynomial K R} :
    IsUnit p ↔ IsUnit (toLaurent p) ∧ ∀ i : K, ¬ X i ∣ p := by
  refine ⟨fun hp ↦ ⟨hp.map toLaurent,
    fun i hXi ↦ not_isUnit_X i (isUnit_of_dvd_unit hXi hp)⟩, fun ⟨hu, hX⟩ ↦ ?_⟩
  obtain ⟨n, r, hr, rfl⟩ := isUnit_toLaurent_iff.mp hu
  have hn0 : n = 0 := by
    ext i
    by_contra hni
    exact hX i (X_dvd_monomial.mpr (Or.inr hni))
  rw [hn0, monomial_zero']
  exact hr.map C

/-- *Descent of relative primality from {name}`LaurentRing` to {name}`MvPolynomial`.* If
{lean}`toLaurent p` and {lean}`toLaurent q` are relatively prime and no variable $`X_i` divides both
{lean}`p` and {lean}`q`, then {lean}`p` and {lean}`q` are relatively prime in
{lean}`MvPolynomial K R`. -/
theorem isRelPrime_of_toLaurent {p q : MvPolynomial K R}
    (hL : IsRelPrime (toLaurent p) (toLaurent q))
    (hX : ∀ i : K, ¬ (X i ∣ p ∧ X i ∣ q)) : IsRelPrime p q := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact fun d _ _ ↦ isUnit_of_subsingleton d
  refine fun d hdp hdq ↦ isUnit_iff_isUnit_toLaurent_and_forall_not_X_dvd.mpr
    ⟨hL (map_dvd toLaurent hdp) (map_dvd toLaurent hdq),
      fun i hXd ↦ hX i ⟨dvd_trans hXd hdp, dvd_trans hXd hdq⟩⟩

/-- *Finite products of binomials along $`\mathbb{Z}`-linearly independent exponent rays in
{name}`MvPolynomial` are relatively prime.* -/
theorem isRelPrime_prod_one_add_monomial {a b : K →₀ ℕ}
    (hlin : LinearIndependent ℤ
      ![a.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero, b.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero])
    {κ₁ κ₂ : Type*} (s : Finset κ₁) (u : Finset κ₂) (c : κ₁ → R) (d : κ₂ → R) :
    IsRelPrime (∏ r ∈ s, (1 + monomial a (c r) : MvPolynomial K R))
      (∏ t ∈ u, (1 + monomial b (d t) : MvPolynomial K R)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact fun h _ _ ↦ isUnit_of_subsingleton h
  have ha0 : a ≠ 0 := fun ha ↦ by simpa [ha] using hlin.ne_zero 0
  have hconst : constantCoeff (∏ r ∈ s, (1 + monomial a (c r) : MvPolynomial K R)) ≠ 0 := by
    rw [map_prod, Finset.prod_eq_one fun r _ ↦ by classical simp [constantCoeff_monomial, ha0]]
    exact one_ne_zero
  refine isRelPrime_of_toLaurent ?_ fun i h ↦ not_X_dvd_of_constantCoeff_ne_zero hconst i h.1
  simpa only [map_prod, map_add, map_one, toLaurent_monomial] using
    AddMonoidAlgebra.isRelPrime_prod_one_add_single hlin s u c d

/-- *Binomials {lean}`1 + monomial a c` and {lean}`1 + monomial b d` along $`\mathbb{Z}`-linearly
independent exponent rays in {name}`MvPolynomial` are relatively prime.* -/
theorem isRelPrime_one_add_monomial {a b : K →₀ ℕ}
    (hlin : LinearIndependent ℤ
      ![a.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero, b.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero])
    (c d : R) :
    IsRelPrime (1 + monomial a c : MvPolynomial K R) (1 + monomial b d : MvPolynomial K R) := by
  simpa using isRelPrime_prod_one_add_monomial hlin ({()} : Finset Unit) ({()} : Finset Unit)
    (fun _ ↦ c) (fun _ ↦ d)

end CommSemiring

/-! ### Ascent of relative primality from {name}`MvPolynomial` to {name}`LaurentRing` -/

section Ascent

variable {R K : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- If no variable $`X_i` divides {lean}`g`, divisibility by {lean}`toLaurent g` in
{lean}`LaurentRing R K` descends to divisibility by {lean}`g` in {lean}`MvPolynomial K R`. -/
theorem dvd_of_toLaurent_dvd_of_forall_not_X_dvd {g p : MvPolynomial K R}
    (hX : ∀ i : K, ¬ X i ∣ g) (hdvd : toLaurent g ∣ toLaurent p) : g ∣ p := by
  obtain ⟨u, hu⟩ := hdvd
  obtain ⟨m, u₁, hu₁, -⟩ := LaurentRing.exists_mul_toLaurent_monomial u
  have hdvd_mon : g ∣ monomial m 1 * p := ⟨u₁, toLaurent_injective <| by
    rw [map_mul, mul_comm _ (toLaurent p), hu, mul_assoc, hu₁, map_mul]⟩
  exact (dvd_monomial_one_mul_iff_of_forall_not_X_dvd hX).mp hdvd_mon

/-- When no variable $`X_i` divides {lean}`g`, {name}`toLaurent` reflects and preserves divisibility
by {lean}`g`. -/
theorem toLaurent_dvd_toLaurent_iff_of_forall_not_X_dvd {g p : MvPolynomial K R}
    (hX : ∀ i : K, ¬ X i ∣ g) : toLaurent g ∣ toLaurent p ↔ g ∣ p :=
  ⟨dvd_of_toLaurent_dvd_of_forall_not_X_dvd hX, map_dvd toLaurent⟩

/-- *Unconditional ascent of relative primality along {name}`toLaurent`.* Over a commutative
semiring without zero divisors, relatively prime polynomials remain relatively prime in the Laurent
ring. -/
theorem isRelPrime_toLaurent {p q : MvPolynomial K R} (hpq : IsRelPrime p q) :
    IsRelPrime (toLaurent p) (toLaurent q) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact fun f _ _ ↦ isUnit_of_subsingleton f
  intro f hfp hfq
  by_cases hf0 : f = 0
  · subst hf0
    exact absurd (hpq (toLaurent_eq_zero.mp (zero_dvd_iff.mp hfp) ▸ dvd_rfl)
      (toLaurent_eq_zero.mp (zero_dvd_iff.mp hfq) ▸ dvd_rfl)) not_isUnit_zero
  obtain ⟨n, g₀, hfg₀, -⟩ := LaurentRing.exists_mul_toLaurent_monomial f
  obtain ⟨vn, hvn⟩ := isUnit_toLaurent_monomial_one (R := R) n
  have hg₀0 : g₀ ≠ 0 := fun h0 ↦ hf0 <|
    (mul_eq_zero.mp (by rwa [h0, map_zero, ← hvn] at hfg₀)).resolve_right vn.ne_zero
  obtain ⟨k, g, rfl, hgX⟩ := exists_eq_monomial_mul_and_forall_not_X_dvd hg₀0
  let vk : LaurentRing R K := toLaurent (monomial k (1 : R))
  let winv : LaurentRing R K := ((vn⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)
  have hf_eq : f = vk * toLaurent g * winv := by
    rw [← mul_one f, ← Units.mul_inv vn, ← mul_assoc, hvn, hfg₀, map_mul]
  have hg_dvd_f : toLaurent g ∣ f := ⟨vk * winv, by rw [hf_eq, mul_assoc, mul_left_comm]⟩
  have hug : IsUnit (toLaurent g) :=
    (hpq (dvd_of_toLaurent_dvd_of_forall_not_X_dvd hgX (dvd_trans hg_dvd_f hfp))
      (dvd_of_toLaurent_dvd_of_forall_not_X_dvd hgX (dvd_trans hg_dvd_f hfq))).map toLaurent
  exact hf_eq ▸ (((isUnit_toLaurent_monomial_one k).mul hug).mul vn⁻¹.isUnit)

/-- *Characterization of polynomial relative primality via {name}`LaurentRing`.* Over a nontrivial
commutative semiring without zero divisors, two polynomials {lean}`p` and {lean}`q` are relatively
prime if and only if {lean}`toLaurent p` and {lean}`toLaurent q` are relatively prime and no
variable $`X_i` divides both {lean}`p` and {lean}`q`. -/
theorem isRelPrime_iff_isRelPrime_toLaurent [Nontrivial R] {p q : MvPolynomial K R} :
    IsRelPrime p q ↔ IsRelPrime (toLaurent p) (toLaurent q) ∧ ∀ i : K, ¬ (X i ∣ p ∧ X i ∣ q) :=
  ⟨fun h ↦ ⟨isRelPrime_toLaurent h, fun i ⟨hp, hq⟩ ↦ not_isUnit_X i (h hp hq)⟩,
    fun ⟨hL, hX⟩ ↦ isRelPrime_of_toLaurent hL hX⟩

end Ascent

end MvPolynomial

namespace TauCeti.LaurentRing

section CoordinateRays

variable {R K : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- Finite products of linear binomials in distinct Laurent variables are relatively prime. -/
theorem isRelPrime_prod_one_add_smul_X {i j : K} (hij : i ≠ j)
    {κ₁ κ₂ : Type*} (s : Finset κ₁) (u : Finset κ₂) (c : κ₁ → R) (d : κ₂ → R) :
    IsRelPrime (∏ r ∈ s, (1 + c r • X i : LaurentRing R K))
      (∏ t ∈ u, (1 + d t • X j : LaurentRing R K)) := by
  have hlin : LinearIndependent ℤ ![Finsupp.single i (1 : ℤ), Finsupp.single j (1 : ℤ)] := by
    have h := (Finsupp.basisSingleOne (ι := K) (R := ℤ)).linearIndependent.comp ![i, j]
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all
    convert h using 1
    ext k
    fin_cases k <;> simp [Finsupp.coe_basisSingleOne]
  simpa only [X_def, smul_single, smul_eq_mul, mul_one] using
    AddMonoidAlgebra.isRelPrime_prod_one_add_single hlin s u c d

/-- Linear binomials $`1 + c \cdot X i` and $`1 + d \cdot X j` in distinct Laurent variables are
relatively prime. -/
theorem isRelPrime_one_add_smul_X {i j : K} (hij : i ≠ j) (c d : R) :
    IsRelPrime (1 + c • X i : LaurentRing R K) (1 + d • X j : LaurentRing R K) := by
  simpa using isRelPrime_prod_one_add_smul_X hij ({()} : Finset Unit) ({()} : Finset Unit)
    (fun _ ↦ c) (fun _ ↦ d)

/-- {lean}`(1 + X i : LaurentRing R K)` and {lean}`(1 + X j : LaurentRing R K)` are relatively prime
in {lean}`LaurentRing R K` whenever $`i \ne j`. -/
theorem isRelPrime_one_add_X {i j : K} (hij : i ≠ j) :
    IsRelPrime (1 + X i : LaurentRing R K) (1 + X j : LaurentRing R K) := by
  simpa using isRelPrime_one_add_smul_X (R := R) hij 1 1

end CoordinateRays

/-! ### Checks -/

example : IsRelPrime (1 + X 0 : LaurentRing ℤ (Fin 2)) (1 + X 1) := isRelPrime_one_add_X (by decide)

/-- `1 + X 0` and `1 + X 1` are `IsRelPrime` in `LaurentRing ℤ (Fin 2)` yet span a proper ideal. -/
example : Ideal.span ({1 + X 0, 1 + X 1} : Set (LaurentRing ℤ (Fin 2))) ≠ ⊤ := fun htop ↦ by
  let φ : LaurentRing ℤ (Fin 2) →ₐ[ℤ] ℤ := aeval fun _ ↦ (-1 : ℤˣ)
  have hle : Ideal.span ({1 + X 0, 1 + X 1} : Set (LaurentRing ℤ (Fin 2))) ≤
      RingHom.ker φ.toRingHom := Ideal.span_le.mpr <| by rintro p (rfl | rfl) <;> simp [φ]
  have h1 : (1 : LaurentRing ℤ (Fin 2)) ∈ RingHom.ker φ.toRingHom :=
    hle (htop.symm ▸ Submodule.mem_top)
  simp [φ] at h1

example : ¬ IsRelPrime (1 + X 0 : LaurentRing ℤ (Fin 2)) (1 + X 0 ^ 3) := fun hrel ↦ by
  have hu := (hrel dvd_rfl ⟨1 - X 0 + X 0 ^ 2, by ring⟩).map (aeval fun _ ↦ (-1 : ℤˣ))
  simp at hu

end TauCeti.LaurentRing
