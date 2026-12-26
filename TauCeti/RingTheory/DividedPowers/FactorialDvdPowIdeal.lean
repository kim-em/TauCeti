/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.RingTheory.WittVector.AdicLift
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Choose.Factorization
import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.Jacobson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The ideal of elements with divided powers

For a commutative semiring $`R`, {forward}`TauCeti.factorialDvdPowIdeal` of $`R` is the ideal
$`\mathfrak{d}(R)` of elements $`x` such that $`n!` divides $`x^n` for every $`n`. Ring maps send
$`\mathfrak{d}` into $`\mathfrak{d}`, and every ideal carrying a divided power structure lies in
$`\mathfrak{d}`, since $`x^n = n! \gamma_n(x)`. When $`R` has no $`\mathbb{Z}`-torsion,
$`\mathfrak{d}(R)` is the set of $`x` whose divided powers $`x^n / n!`, computed in
$`\mathbb{Q} \otimes R`, lie in $`R`. The name records the defining condition: $`\mathfrak{d}(R)` is
not a divided power ideal in the sense of Mathlib's {name}`DividedPowers`, as it comes with no
chosen divided powers, and every ring has one.

Let $`p` be a prime and $`S` a commutative ring. Every $`x \in \mathfrak{d}(S)` has $`x^p \in p S`,
so $`x \mapsto x^p` induces a ring map $`S / \mathfrak{d}(S) \to S / p`, Tau Ceti's
{name (scope := "TauCeti.RingTheory.Ideal.Quotient.Frobenius")}`Ideal.frobeniusQuot`. If a natural
number $`n` lies in the Jacobson radical of $`S`, for instance if $`S` is $`n`-adically complete,
then $`n \in \mathfrak{d}(S)`: for every $`k`, $`k! = g m` with $`g \mid n^k` and $`m` prime to
$`n`, hence a unit of $`S`, since by Legendre's formula a prime divides $`k!` at most $`k` times. If
moreover $`n \ne 0`, then $`\mathfrak{d}(S)` lies in the Jacobson radical, and the reduction
$`S \to S / \mathfrak{d}(S)` reflects units.

If $`S` is $`p`-adically complete, maps out of perfect objects into $`S / \mathfrak{d}(S)` lift
uniquely to $`S`, as maps into $`S / p` do: monoid maps from a commutative monoid on which
$`x \mapsto x^p` is bijective, and, through the Witt vectors, ring maps from a perfect ring of
characteristic $`p`. These are the Teichmüller construction and the universal property of the Witt
vectors carried out modulo $`\mathfrak{d}(S)` instead of modulo $`p`. Rings of the form
$`S / \mathfrak{d}(S)`, for $`p`-complete and $`p`-torsion-free $`S`, play the role of divided power
thickenings in comparisons with crystalline period rings.

## Main definitions

* {forward}`TauCeti.factorialDvdPowIdeal` of $`R`: the ideal of $`x : R` with $`n! \mid x^n` for
  every $`n`.

## Main results

* {forward}`TauCeti.mem_factorialDvdPowIdeal`: the defining property.
* {forward}`TauCeti.mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow`: closure of $`\mathfrak{d}(R)`
  under dividing $`x^n` by $`n!` for $`n \ne 0` when $`n!` is regular.
* {forward}`TauCeti.map_mem_factorialDvdPowIdeal`, {forward}`TauCeti.factorialDvdPowIdeal_le_comap`:
  ring maps send $`\mathfrak{d}` into $`\mathfrak{d}`.
* {forward}`DividedPowers.le_factorialDvdPowIdeal`: an ideal with divided powers lies in
  $`\mathfrak{d}`.
* {forward}`TauCeti.pow_mem_span_natCast_of_mem_factorialDvdPowIdeal`: $`x^n \in n R` for
  $`x \in \mathfrak{d}(R)` and $`n \ne 0`. For a prime $`p`, this is the hypothesis of
  {name (scope := "TauCeti.RingTheory.Ideal.Quotient.Frobenius")}`Ideal.frobeniusQuot` for the map
  $`R / \mathfrak{d}(R) \to R / p`, $`x \mapsto x^p`.
* {forward}`IsSMulRegular.factorial_of_mem_factorialDvdPowIdeal`: if $`x : R` is regular on $`R` and
  lies in $`\mathfrak{d}(R)`, then every factorial $`n!` is regular on $`R`.
* {forward}`TauCeti.natCast_mem_factorialDvdPowIdeal`: $`n \in \mathfrak{d}(S)` when $`n` lies in
  the Jacobson radical.
* {forward}`TauCeti.factorialDvdPowIdeal_le_jacobson`,
  {forward}`TauCeti.isLocalHom_mk_factorialDvdPowIdeal`: then, for $`n \ne 0`, $`\mathfrak{d}(S)`
  lies in the Jacobson radical, and $`S \to S / \mathfrak{d}(S)` is a local homomorphism.
* {forward}`TauCeti.span_natCast_le_factorialDvdPowIdeal`: $`n S \le \mathfrak{d}(S)` for
  $`n`-adically complete $`S`.
* {forward}`TauCeti.bijective_mk_factorialDvdPowIdeal_comp_monoidHom`: for $`p`-adically complete
  $`S`, monoid maps $`M \to S` from a monoid on which $`x \mapsto x^p` is bijective correspond to
  monoid maps $`M \to S / \mathfrak{d}(S)`.
* {forward}`TauCeti.WittVector.existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff`,
  {forward}`TauCeti.WittVector.factorialDvdPowReduction`,
  {forward}`TauCeti.WittVector.factorialDvdPowReductionEquiv`: for $`p`-adically complete $`S` and a
  perfect ring $`k` of characteristic $`p`, reduction modulo $`\mathfrak{d}(S)` gives a natural
  bijection between ring homomorphisms $`\mathbb{W}(k) \to S` and ring homomorphisms
  $`k \to S / \mathfrak{d}(S)`.
* {forward}`TauCeti.isTorsionFree_int_of_isSMulRegular`: a ring in which $`p` lies in the Jacobson
  radical and is a non-zero-divisor (for instance a $`p`-adically complete $`p`-torsion-free ring)
  is $`\mathbb{Z}`-torsion-free.

## References

* P. Berthelot, A. Ogus, _Notes on crystalline cohomology_, Princeton Univ. Press (1978), §3
  (divided powers).
* J.-P. Serre, _Local Fields_, Graduate Texts in Mathematics 67, Springer (1979), Chapter II
  (multiplicative representatives and Witt vectors).
* The formal proof whose route this file follows: the folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean (Apache 2.0) at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open scoped Nat

namespace TauCeti

section Semiring

variable (R : Type*) [CommSemiring R]

/-- The ideal $`\mathfrak{d}(R)` of elements $`x` such that $`n!` divides $`x^n` for every $`n`.
When {lean}`R` has no $`\mathbb{Z}`-torsion, these are the elements whose divided powers $`x^n / n!`
lie in {lean}`R`; no divided power structure is chosen. -/
def factorialDvdPowIdeal : Ideal R where
  carrier := {x | ∀ n, (n ! : R) ∣ x ^ n}
  zero_mem' n := by cases n <;> simp
  add_mem' {x y} hx hy n := by
    -- In `(x + y) ^ n = ∑ (n choose m) xᵐ yⁿ⁻ᵐ`, each term is a multiple of
    -- `(n choose m) m! (n - m)! = n!`.
    rw [add_pow]
    refine Finset.dvd_sum fun m hm ↦ ?_
    obtain ⟨a, ha⟩ := hx m
    obtain ⟨b, hb⟩ := hy (n - m)
    rw [ha, hb, ← Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    exact ⟨a * b, by push_cast; ring⟩
  smul_mem' c x hx n := by
    rw [smul_eq_mul, mul_pow]
    exact dvd_mul_of_dvd_right (hx n) _

variable {R}

/-- $`x \in \mathfrak{d}(R)` if and only if $`n!` divides $`x^n` for every $`n`. -/
theorem mem_factorialDvdPowIdeal {x : R} : x ∈ factorialDvdPowIdeal R ↔ ∀ n, (n ! : R) ∣ x ^ n :=
  Iff.rfl

/-- Ring maps send elements with divided powers to elements with divided powers. -/
theorem map_mem_factorialDvdPowIdeal {S F : Type*} [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) {x : R} (hx : x ∈ factorialDvdPowIdeal R) :
    f x ∈ factorialDvdPowIdeal S := fun n ↦ by
  simpa only [map_pow, map_natCast] using map_dvd f (hx n)

/-- A ring map sends $`\mathfrak{d}` into $`\mathfrak{d}`, so it induces a map of the quotients by
$`\mathfrak{d}`. -/
theorem factorialDvdPowIdeal_le_comap {S : Type*} [CommSemiring S] (f : R →+* S) :
    factorialDvdPowIdeal R ≤ (factorialDvdPowIdeal S).comap f :=
  fun _ hx ↦ map_mem_factorialDvdPowIdeal f hx

/-- The canonical {lean}`S ⧸ factorialDvdPowIdeal S`-algebra structure on
{lean}`B ⧸ factorialDvdPowIdeal B` for any {lean}`S`-algebra {lean}`B`, built via
{name}`Ideal.Quotient.algebraQuotientOfLEComap`. -/
@[instance_reducible]
noncomputable def factorialDvdPowQuotientAlgebra (S B : Type*) [CommRing S] [CommRing B]
    [Algebra S B] :
    Algebra (S ⧸ factorialDvdPowIdeal S) (B ⧸ factorialDvdPowIdeal B) :=
  Ideal.Quotient.algebraQuotientOfLEComap (factorialDvdPowIdeal_le_comap (algebraMap S B))

/-- On cosets, the structure map of {name}`factorialDvdPowQuotientAlgebra` applies
{lean}`algebraMap S B`. -/
@[simp]
theorem factorialDvdPowQuotientAlgebra_algebraMap_mk {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] (s : S) :
    @algebraMap (S ⧸ factorialDvdPowIdeal S) (B ⧸ factorialDvdPowIdeal B) _ _
        (factorialDvdPowQuotientAlgebra S B) (Ideal.Quotient.mk (factorialDvdPowIdeal S) s) =
      Ideal.Quotient.mk (factorialDvdPowIdeal B) (algebraMap S B s) := by
  rfl

/-- If $`x \in \mathfrak{d}(R)`, $`n \ne 0`, {lean}`n !` is regular in {lean}`R`, and
{lean}`n ! * y = x ^ n`, then $`y \in \mathfrak{d}(R)`. -/
theorem mem_factorialDvdPowIdeal_of_factorial_mul_eq_pow {x y : R}
    (hx : x ∈ factorialDvdPowIdeal R) {n : ℕ} (hn : n ≠ 0)
    (hreg : IsSMulRegular R (n ! : R)) (hxy : (n ! : R) * y = x ^ n) :
    y ∈ factorialDvdPowIdeal R := by
  refine mem_factorialDvdPowIdeal.mpr fun m ↦ ?_
  obtain ⟨c, hc⟩ := mem_factorialDvdPowIdeal.mp hx (m * n)
  refine ⟨Nat.uniformBell m n * c, (hreg.pow m) ?_⟩
  have hbell : (Nat.uniformBell m n * n ! ^ m * m ! : R) = ((m * n)! : R) := by
    simpa using congrArg (Nat.cast : ℕ → R) (Nat.uniformBell_mul_eq m hn)
  simp only [smul_eq_mul]
  calc (n ! : R) ^ m * y ^ m = ((n ! : R) * y) ^ m := (mul_pow _ _ m).symm
    _ = x ^ (m * n) := by rw [hxy, ← pow_mul, mul_comm m n]
    _ = ((m * n)! : R) * c := hc
    _ = (n ! : R) ^ m * ((m ! : R) * (Nat.uniformBell m n * c)) := by rw [← hbell]; ring

/-- If $`x \in \mathfrak{d}(R)` and $`n \ne 0`, then $`x^n \in n R`, since {lean}`n` divides $`n!`.
For a commutative ring {lean}`R` and a prime $`p`, this is the hypothesis under which
{name (scope := "TauCeti.RingTheory.Ideal.Quotient.Frobenius")}`Ideal.frobeniusQuot` is a ring map
$`R / \mathfrak{d}(R) \to R / p`, $`x \mapsto x^p`. -/
theorem pow_mem_span_natCast_of_mem_factorialDvdPowIdeal {x : R}
    (hx : x ∈ factorialDvdPowIdeal R) {n : ℕ} (hn : n ≠ 0) : x ^ n ∈ Ideal.span {(n : R)} :=
  Ideal.mem_span_singleton.mpr <|
    (Nat.cast_dvd_cast (Nat.dvd_factorial (Nat.pos_of_ne_zero hn) le_rfl)).trans (hx n)

/-- If {lean}`x` is regular on {lean}`R` and lies in {lean}`factorialDvdPowIdeal R`, then every
factorial {lean}`n !` is regular on {lean}`R` (since {forward_lean}`n ! ∣ x ^ n` in {lean}`R`). -/
theorem _root_.IsSMulRegular.factorial_of_mem_factorialDvdPowIdeal {x : R}
    (hx_reg : IsSMulRegular R x) (hx_dp : x ∈ factorialDvdPowIdeal R) (n : ℕ) :
    IsSMulRegular R (n ! : R) := by
  obtain ⟨c, hc⟩ := mem_factorialDvdPowIdeal.mp hx_dp n
  have hpow : IsSMulRegular R (x ^ n) := hx_reg.pow n
  rw [hc, mul_comm] at hpow
  exact hpow.of_mul

end Semiring

/-- *An ideal with divided powers consists of elements with divided powers*:
$`x^n = n! \gamma_n(x)`. -/
theorem _root_.DividedPowers.le_factorialDvdPowIdeal {A : Type*} [CommSemiring A] {I : Ideal A}
    (hI : DividedPowers I) : I ≤ factorialDvdPowIdeal A :=
  fun _ hx n ↦ ⟨hI.dpow n _, (hI.factorial_mul_dpow_eq_pow hx).symm⟩

section Jacobson

variable {S : Type*} [CommRing S] {n : ℕ}

/-- *{lean}`n` has divided powers when it lies in the Jacobson radical*, for instance in an
{lean}`n`-adically complete ring. For every $`k`, write $`k! = g m` with $`g = \gcd(k!, n^k)`. A
prime $`q` dividing {lean}`n` divides $`k!` at most $`k` times by Legendre's formula, hence divides
$`g` as often as $`k!`, and does not divide $`m`. So $`m` is prime to {lean}`n`, hence a unit, and
$`k! \mid n^k`. -/
theorem natCast_mem_factorialDvdPowIdeal (h : (n : S) ∈ Ring.jacobson S) :
    (n : S) ∈ factorialDvdPowIdeal S := by
  intro k
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left (k !) (n ^ k)
  have hcop : Nat.Coprime n m := Nat.coprime_of_dvd fun q hq hqn hqm ↦ by
    -- `q ^ v ∣ gcd(k!, nᵏ)` for the multiplicity `v ≤ k` of `q` in `k!`, so `q ^ (v + 1) ∣ k!`.
    have hv : q ^ (k !).factorization q ∣ Nat.gcd (k !) (n ^ k) :=
      Nat.dvd_gcd (Nat.ordProj_dvd _ _) <| (Nat.pow_dvd_pow q <|
        (Nat.factorization_factorial_le_div_pred hq k).trans (Nat.div_le_self _ _)).trans
          (pow_dvd_pow_of_dvd hqn k)
    refine Nat.pow_succ_factorization_not_dvd (Nat.factorial_ne_zero k) hq ?_
    rw [pow_succ]
    exact (mul_dvd_mul hv hqm).trans (dvd_of_eq hm.symm)
  -- `m` is prime to `n`, hence a unit since `n` lies in the Jacobson radical.
  rw [hm, Nat.cast_mul, (Ring.isUnit_natCast_of_coprime_of_mem_jacobson h hcop).mul_right_dvd,
    ← Nat.cast_pow]
  exact Nat.cast_dvd_cast (Nat.gcd_dvd_right _ _)

/-- If a nonzero {lean}`n` lies in the Jacobson radical, so does $`\mathfrak{d}(S)`: every
$`x \in \mathfrak{d}(S)` has $`x^n \in n S`. -/
theorem factorialDvdPowIdeal_le_jacobson (hn : n ≠ 0) (h : (n : S) ∈ Ring.jacobson S) :
    factorialDvdPowIdeal S ≤ Ring.jacobson S := fun _ hx ↦
  Ring.isRadical_jacobson S ⟨n, (Ideal.span_singleton_le_iff_mem _).mpr h
    (pow_mem_span_natCast_of_mem_factorialDvdPowIdeal hx hn)⟩

/-- If a nonzero {lean}`n` lies in the Jacobson radical, then $`S \to S / \mathfrak{d}(S)` is a
local homomorphism: an element is a unit as soon as its class modulo $`\mathfrak{d}(S)` is. -/
theorem isLocalHom_mk_factorialDvdPowIdeal (hn : n ≠ 0) (h : (n : S) ∈ Ring.jacobson S) :
    IsLocalHom (Ideal.Quotient.mk (factorialDvdPowIdeal S)) :=
  isLocalHom_of_le_jacobson (factorialDvdPowIdeal_le_jacobson hn h)

variable (S n) in
/-- *{lean}`n` has divided powers in an {lean}`n`-adically complete ring*:
$`n S \le \mathfrak{d}(S)`, so the reduction $`S / n \to S / \mathfrak{d}(S)` is
{name}`Ideal.Quotient.factor` applied to {forward}`TauCeti.span_natCast_le_factorialDvdPowIdeal` at
{lean}`S` and {lean}`n`. -/
theorem span_natCast_le_factorialDvdPowIdeal [IsAdicComplete (Ideal.span {(n : S)}) S] :
    Ideal.span {(n : S)} ≤ factorialDvdPowIdeal S :=
  (Ideal.span_singleton_le_iff_mem _).mpr <| natCast_mem_factorialDvdPowIdeal <|
    IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _)

/-- In an {lean}`n`-adically complete ring {lean}`S`, any multiple of {lean}`n` vanishes in
{lean}`S ⧸ factorialDvdPowIdeal S`. -/
theorem mk_factorialDvdPowIdeal_eq_zero_of_natCast_dvd [IsAdicComplete (Ideal.span {(n : S)}) S]
    {x : S} (h : (n : S) ∣ x) :
    Ideal.Quotient.mk (factorialDvdPowIdeal S) x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr <|
    Ideal.mem_of_dvd _ h (span_natCast_le_factorialDvdPowIdeal S n (Ideal.subset_span rfl))

end Jacobson

section Perfect

variable {S : Type*} [CommRing S] {p : ℕ} [hp : Fact p.Prime]
  [IsAdicComplete (Ideal.span {(p : S)}) S]

/-- *Teichmüller lifts modulo $`\mathfrak{d}`.* Let {lean}`S` be {lean}`p`-adically complete and
{lean}`M` a commutative monoid on which $`x \mapsto x^p` is bijective. Then composition with
$`S \to S / \mathfrak{d}(S)` is a bijection from monoid maps {lean}`M →* S` to monoid maps
$`M \to S / \mathfrak{d}(S)`. -/
theorem bijective_mk_factorialDvdPowIdeal_comp_monoidHom {M : Type*} [CommMonoid M]
    [PerfectRing M p] :
    Function.Bijective fun f : M →* S ↦
      (Ideal.Quotient.mk (factorialDvdPowIdeal S) : S →* S ⧸ factorialDvdPowIdeal S).comp f :=
  IsAdicComplete.bijective_mk_comp_monoidHom
    (span_natCast_le_factorialDvdPowIdeal S p (Ideal.mem_span_singleton_self _))
    (span_natCast_le_factorialDvdPowIdeal S p) fun _ hx ↦
      pow_mem_span_natCast_of_mem_factorialDvdPowIdeal hx hp.out.ne_zero

/-- *Witt vector lifts modulo $`\mathfrak{d}`.* Let {lean}`S` be {lean}`p`-adically complete and
{lean}`k` a perfect ring of characteristic {lean}`p`. Every ring map
$`f : k \to S / \mathfrak{d}(S)` has exactly one lift $`g : \mathbb{W}(k) \to S` with
$`g x \equiv f x_0` modulo $`\mathfrak{d}(S)`, where $`x_0` is the $`0`-th Witt coordinate of $`x`.
-/
theorem WittVector.existsUnique_mk_factorialDvdPowIdeal_comp_eq_comp_constantCoeff
    {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
    (f : k →+* S ⧸ factorialDvdPowIdeal S) :
    ∃! g : _root_.WittVector p k →+* S,
      (Ideal.Quotient.mk (factorialDvdPowIdeal S)).comp g =
        f.comp _root_.WittVector.constantCoeff :=
  existsUnique_mk_comp_eq_comp_constantCoeff (I := Ideal.span {(p : S)})
    (span_natCast_le_factorialDvdPowIdeal S p)
    (fun _ hx ↦ pow_mem_span_natCast_of_mem_factorialDvdPowIdeal hx hp.out.ne_zero) f

namespace WittVector

variable (p) {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The reduction modulo $`\mathfrak{d}(S)` of a ring homomorphism $`g : \mathbb{W}(k) \to S` into a
{lean}`p`-adically complete ring {lean}`S` (using {name}`span_natCast_le_factorialDvdPowIdeal` for
$`p \in \mathfrak{d}(S)`), factoring through the ring homomorphism
{name}`WittVector.constantCoeff` from $`\mathbb{W}(k)` to $`k`. -/
noncomputable def factorialDvdPowReduction (g : _root_.WittVector p k →+* S) :
    k →+* S ⧸ factorialDvdPowIdeal S :=
  residueHom (span_natCast_le_factorialDvdPowIdeal S p (Ideal.mem_span_singleton_self _)) g

/-- Precomposing {lean}`factorialDvdPowReduction p g` with {name}`WittVector.constantCoeff` recovers
{lean}`g` reduced modulo $`\mathfrak{d}(S)`. -/
theorem factorialDvdPowReduction_comp_constantCoeff (g : _root_.WittVector p k →+* S) :
    (factorialDvdPowReduction p g).comp _root_.WittVector.constantCoeff =
      (Ideal.Quotient.mk (factorialDvdPowIdeal S)).comp g :=
  residueHom_comp_constantCoeff _ g

/-- Evaluating {lean}`factorialDvdPowReduction p g` at $`x : k` agrees with applying {lean}`g` to
the Teichmüller representative $`[x]` and reducing modulo $`\mathfrak{d}(S)`. -/
@[simp]
theorem factorialDvdPowReduction_apply (g : _root_.WittVector p k →+* S) (x : k) :
    factorialDvdPowReduction p g x =
      Ideal.Quotient.mk (factorialDvdPowIdeal S) (g (_root_.WittVector.teichmuller p x)) :=
  residueHom_apply _ g x

/-- Naturality of {name}`factorialDvdPowReduction` in the target ring along {lean}`h : S →+* T`. -/
theorem quotientMap_comp_factorialDvdPowReduction {T : Type*} [CommRing T]
    [IsAdicComplete (Ideal.span {(p : T)}) T]
    (h : S →+* T) (g : _root_.WittVector p k →+* S) :
    (Ideal.quotientMap (factorialDvdPowIdeal T) h (factorialDvdPowIdeal_le_comap h)).comp
        (factorialDvdPowReduction p g) =
      factorialDvdPowReduction p (h.comp g) := by
  ext x
  simp only [RingHom.comp_apply, factorialDvdPowReduction_apply, Ideal.quotientMap_mk]

/-- Naturality of {name}`factorialDvdPowReduction` in the source ring along {lean}`f : k →+* k'`. -/
theorem factorialDvdPowReduction_comp_map {k' : Type*} [CommRing k'] [CharP k' p]
    [PerfectRing k' p] (f : k →+* k') (g : _root_.WittVector p k' →+* S) :
    factorialDvdPowReduction p (g.comp (_root_.WittVector.map f)) =
      (factorialDvdPowReduction p g).comp f := by
  ext x
  simp only [RingHom.comp_apply, factorialDvdPowReduction_apply, _root_.WittVector.map_teichmuller]

/-- For a perfect ring {lean}`k` of characteristic {lean}`p` and a {lean}`p`-adically complete ring
{lean}`S`, ring homomorphisms $`\mathbb{W}(k) \to S` correspond bijectively to ring homomorphisms
$`k \to S / \mathfrak{d}(S)`. -/
noncomputable def factorialDvdPowReductionEquiv :
    (_root_.WittVector p k →+* S) ≃ (k →+* S ⧸ factorialDvdPowIdeal S) :=
  residueHomEquiv
    (span_natCast_le_factorialDvdPowIdeal S p (Ideal.mem_span_singleton_self _))
    (span_natCast_le_factorialDvdPowIdeal S p)
    fun _ hx ↦ pow_mem_span_natCast_of_mem_factorialDvdPowIdeal hx hp.out.ne_zero

/-- Evaluating {name}`factorialDvdPowReductionEquiv` at {lean}`p` gives
{name}`factorialDvdPowReduction` at {lean}`p`. -/
@[simp]
theorem factorialDvdPowReductionEquiv_apply (g : _root_.WittVector p k →+* S) :
    factorialDvdPowReductionEquiv p g = factorialDvdPowReduction p g :=
  residueHomEquiv_apply _ _ _ g

/-- Reducing the unique lift {lean}`(factorialDvdPowReductionEquiv p).symm f` modulo
$`\mathfrak{d}(S)` recovers {name}`RingHom.comp` of {lean}`f` with {name}`WittVector.constantCoeff`.
-/
theorem mk_comp_factorialDvdPowReductionEquiv_symm (f : k →+* S ⧸ factorialDvdPowIdeal S) :
    (Ideal.Quotient.mk (factorialDvdPowIdeal S)).comp ((factorialDvdPowReductionEquiv p).symm f) =
      f.comp _root_.WittVector.constantCoeff :=
  mk_comp_residueHomEquiv_symm _ _ _ f

/-- On a Teichmüller representative $`[x]`, the unique lift
{lean}`(factorialDvdPowReductionEquiv p).symm f` reduces modulo $`\mathfrak{d}(S)` to {lean}`f x`.
-/
@[simp]
theorem mk_factorialDvdPowReductionEquiv_symm_teichmuller (f : k →+* S ⧸ factorialDvdPowIdeal S)
    (x : k) :
    Ideal.Quotient.mk (factorialDvdPowIdeal S)
        ((factorialDvdPowReductionEquiv p).symm f (_root_.WittVector.teichmuller p x)) =
      f x :=
  mk_residueHomEquiv_symm_teichmuller _ _ _ f x

end WittVector

end Perfect

section TorsionFree

variable {p : ℕ} {B : Type*} [CommRing B]

/-- *A {lean}`p`-torsion-free ring with {lean}`p` in its Jacobson radical is
$`\mathbb{Z}`-torsion-free.* This covers {lean}`p`-adically complete {lean}`p`-torsion-free rings,
by {name}`IsAdicComplete.le_jacobson`. -/
theorem isTorsionFree_int_of_isSMulRegular (hp : (p : B) ∈ Ring.jacobson B)
    (hreg : IsSMulRegular B (p : B)) : Module.IsTorsionFree ℤ B := by
  -- If `n • x = 0` with `n ≠ 0`, then `N = n.natAbs` divides `N !`, which divides `p ^ N`
  -- because `p ∈ 𝔡(B)`; so `p ^ N • x = 0`, and `p`-torsion-freeness gives `x = 0`.
  refine Module.IsTorsionFree.of_smul_eq_zero fun n x hx ↦ or_iff_not_imp_left.mpr fun hn ↦ ?_
  obtain ⟨c, hc⟩ := (Nat.cast_dvd_cast (Nat.dvd_factorial (Int.natAbs_pos.mpr hn) le_rfl)).trans
    (mem_factorialDvdPowIdeal.mp (natCast_mem_factorialDvdPowIdeal hp) n.natAbs)
  have hNx : (n.natAbs : B) * x = 0 := by
    rcases Int.natAbs_eq n with h | h <;> rw [h, zsmul_eq_mul] at hx <;> simpa using hx
  refine hreg.pow n.natAbs ?_
  simp only [smul_eq_mul, mul_zero, hc, mul_right_comm _ c, hNx, zero_mul]

end TorsionFree

end TauCeti
