/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Graded
public import TauCeti.RingTheory.FormalGroup.Curve.Typical
public import TauCeti.RingTheory.FormalGroup.Hazewinkel.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# $`p`-typical formal group laws and canonical $`p`-typicalization

Let $`F(X, Y)` be a one-dimensional commutative formal group law over a commutative ring $`R`, and
fix a natural number $`p` (in applications a prime). Following Cartier (1967) and Quillen (1969),
$`F` is *$`p`-typical* ({forward}`FormalGroup.IsPTypical`) if its tautological curve $`T` is
$`p`-typical, i.e., Cartier's Frobenius operator $`f_q` kills $`T` for every prime $`q \ne p`.
Transporting $`F` along a formal coordinate $`c` yields a $`p`-typical formal group law precisely
when the inverse coordinate $`c^{-1}` defines a $`p`-typical curve on $`F`
({forward}`FormalGroup.isPTypical_smul_iff`).

Over any commutative ring (including rings with $`p`-torsion and prime characteristic), the additive
formal group law $`\mathbb{G}_a` and Hazewinkel's integral formal group law
{name}`TauCeti.hazewinkelIntegralFormalGroup` for $`p` and $`v` are $`p`-typical. Over a
$`\mathbb{Q}`-algebra and for $`p` prime, $`F` is $`p`-typical if and only if its logarithm has no
terms outside the degrees $`p^n`, so the $`p`-typical formal group laws are precisely the laws
{name}`TauCeti.hazewinkelFormalGroup` for $`p` and $`v`, each for a unique generator family $`v`
({forward}`FormalGroup.isPTypical_iff_exists_eq_hazewinkelFormalGroup` and
{forward}`FormalGroup.IsPTypical.existsUnique_eq_hazewinkelFormalGroup`).

When every prime $`q \ne p` is invertible in $`R`, applying Cartier's curve projector
{name}`FormalGroup.pTypicalProjectorCurve` to {name}`FormalGroup.tautologicalCurve` of $`F` produces
a $`p`-typical curve with linear coefficient $`1`. Its compositional inverse
{forward}`FormalGroup.pTypicalCoordinate` is Cartier and Quillen's canonical strict coordinate
transporting $`F` via the strict isomorphism {forward}`FormalGroup.pTypicalIso` to the $`p`-typical
formal group law {forward}`FormalGroup.pTypicalFormalGroup`. Canonical $`p`-typicalization fixes
$`p`-typical formal group laws, is idempotent, and commutes with base change; over a
$`\mathbb{Q}`-algebra, the logarithm of {forward}`FormalGroup.pTypicalFormalGroup` of $`F` is
obtained from {name}`FormalGroup.log` of $`F` by deleting all degrees divisible by a prime
$`q \ne p` and, when $`p` is prime, keeping the $`p^n`-th coefficients unchanged
({forward}`FormalGroup.coeff_log_pTypicalFormalGroup` and
{forward}`FormalGroup.coeff_pow_log_pTypicalFormalGroup`). Canonical $`p`-typicalization commutes
with transport along homotheties $`X \mapsto u X` (which conjugate
{forward}`FormalGroup.pTypicalCoordinate` of $`F`), and hence preserves $`\mathbb{N}`-gradings of
formal group laws ({forward}`FormalGroup.coeff_pTypicalFormalGroup_mem`).

## Main definitions

* {forward}`FormalGroup.IsPTypical`: predicate that a commutative formal group law has $`p`-typical
  tautological curve.
* {forward}`FormalGroup.pTypicalCoordinate`: Cartier–Quillen's canonical strict formal coordinate
  whose inverse is the $`p`-typical projection of
  {name}`FormalGroup.tautologicalCurve` of $`F`.
* {forward}`FormalGroup.pTypicalFormalGroup`: canonical $`p`-typicalization $`\varphi \cdot F`,
  where $`\varphi` is {forward}`FormalGroup.pTypicalCoordinate` applied to $`F`, $`p` and the
  hypothesis hunit, when every prime $`q \ne p` is invertible in $`R`.
* {forward}`FormalGroup.pTypicalIso`: canonical strict isomorphism from $`F` to
  {forward}`FormalGroup.pTypicalFormalGroup` of $`F`.

## Main results

* {forward}`FormalGroup.IsPTypical.monomialCurve_pow`: monomial curves in prime-power degrees on a
  $`p`-typical law are $`p`-typical.
* {forward}`FormalGroup.isPTypical_smul_iff`: {forward}`FormalGroup.IsPTypical` at $`p` for
  $`c \cdot F` holds if and only if $`c^{-1}` is a $`p`-typical curve on $`F`.
* {forward}`FormalGroup.isPTypical_iff_exists_eq_hazewinkelFormalGroup` and
  {forward}`TauCeti.isPTypical_hazewinkelIntegralFormalGroup`: rational classification by
  Hazewinkel's laws and unconditional $`p`-typicality of Hazewinkel's integral law over any
  commutative ring.
* {forward}`FormalGroup.isPTypical_pTypicalFormalGroup`,
  {forward}`FormalGroup.pTypicalFormalGroup_eq_self_iff`, and
  {forward}`FormalGroup.pTypicalFormalGroup_pTypicalFormalGroup`: $`p`-typicality, fixed-point
  characterization, and idempotence of canonical $`p`-typicalization.
* {forward}`FormalGroup.eq_pTypicalCoordinate_iff`: {forward}`FormalGroup.pTypicalCoordinate` of
  $`F` is the unique formal coordinate $`\varphi` with $`\varphi \cdot F` $`p`-typical and
  $`T - \varphi^{-1}(T)` in the kernel of Cartier's projector.
* {forward}`FormalGroup.coeff_log_pTypicalFormalGroup` and
  {forward}`FormalGroup.coeff_pow_log_pTypicalFormalGroup`: Quillen's logarithm formula for
  {forward}`FormalGroup.pTypicalFormalGroup` of $`F`.
* {forward}`FormalGroup.existsUnique_pTypicalFormalGroup_eq_hazewinkelFormalGroup` and
  {forward}`TauCeti.hazewinkelLogCoeff_of_pTypicalFormalGroup_eq`: over a $`\mathbb{Q}`-algebra,
  {forward}`FormalGroup.pTypicalFormalGroup` of $`F` is
  {name}`TauCeti.hazewinkelFormalGroup` at $`p` and $`v` for a unique $`v`, with
  $`m_n(v) = [X^{p^n}] \log_F(X)`.
* {forward}`FormalGroup.isPTypical_homothety_smul_iff`,
  {forward}`FormalGroup.pTypicalCoordinate_homothety_smul`,
  {forward}`FormalGroup.pTypicalFormalGroup_homothety_smul`,
  {forward}`FormalGroup.pTypicalCoordinate_mem_gradedSubgroup`, and
  {forward}`FormalGroup.coeff_pTypicalFormalGroup_mem`: homothety equivariance and preservation of
  grading.

## References

* P. Cartier, _Modules associés à un groupe formel commutatif. Courbes typiques_, C. R. Acad. Sci.
  Paris Sér. A-B 265 (1967), A129–A132.
* D. Quillen, _On the formal group laws of unoriented and complex cobordism theory_, Bull. Amer.
  Math. Soc. 75 (1969), 1293–1298.
* {cite "hazewinkel1978"}[M. Hazewinkel, _Formal Groups and Applications_], Chapter III, §16.
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Academic Press (1986),
  Appendix A2.1.20–A2.1.26.
-/

public section

namespace FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### $`p`-typical formal group laws and Hazewinkel comparison -/

section IsPTypicalLaw

/-- A commutative formal group law {lean}`F` is *{lean}`p`-typical* if its tautological curve $`T`
is {lean}`p`-typical, i.e. $`f_q T = 0` for every prime $`q \ne p`. -/
def IsPTypical (F : FormalGroup R) [F.IsComm] (p : ℕ) : Prop :=
  F.tautologicalCurve.IsPTypical p

/-- Unfold {name}`FormalGroup.IsPTypical`. -/
theorem isPTypical_def (F : FormalGroup R) [F.IsComm] (p : ℕ) :
    F.IsPTypical p ↔ F.tautologicalCurve.IsPTypical p :=
  ⟨id, id⟩

/-- Equal commutative formal group laws have equivalent {lean}`p`-typicality predicates. -/
theorem isPTypical_congr {F G : FormalGroup R} [F.IsComm] [G.IsComm] (h : F = G) (p : ℕ) :
    F.IsPTypical p ↔ G.IsPTypical p := by
  subst h
  rfl

/-- The tautological curve of a {lean}`p`-typical formal group law is {lean}`p`-typical. -/
theorem IsPTypical.tautologicalCurve {F : FormalGroup R} [F.IsComm] {p : ℕ}
    (hF : F.IsPTypical p) : F.tautologicalCurve.IsPTypical p :=
  hF

/-- A monomial curve of prime-power degree on a {lean}`p`-typical law is {lean}`p`-typical. -/
theorem IsPTypical.monomialCurve_pow {F : FormalGroup R} [F.IsComm] {p : ℕ}
    (hF : F.IsPTypical p) (hp : p.Prime) (n : ℕ) (c : R) :
    (F.monomialCurve (p ^ n) (pow_ne_zero n hp.ne_zero) c).IsPTypical p := by
  rw [monomialCurve_eq_verschiebungCurve_homothetyCurve]
  exact (hF.tautologicalCurve.homothetyCurve c).verschiebungCurve_pow hp n

/-- A finite formal-group sum $`\sum^F_{j \in s} t_j X^{p^j}` of monomial curves in prime-power
degrees on a {lean}`p`-typical law is {lean}`p`-typical. -/
theorem IsPTypical.sum_monomialCurve_pow {F : FormalGroup R} [F.IsComm] {p : ℕ}
    (hF : F.IsPTypical p) (hp : p.Prime) (s : Finset ℕ) (t : ℕ → R) :
    (∑ j ∈ s, F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero) (t j)).IsPTypical p :=
  (F.mem_pTypicalCurveSubgroup p _).mp <| sum_mem fun j _ ↦
    by simpa using hF.monomialCurve_pow hp j _

/-- Base change along a ring homomorphism preserves {lean}`p`-typicality of formal group laws. -/
theorem IsPTypical.map {F : FormalGroup R} [F.IsComm] {p : ℕ} (hF : F.IsPTypical p)
    (φ : R →+* S) : (F.map φ).IsPTypical p := by
  rw [isPTypical_def, ← F.map_tautologicalCurve φ]
  exact Curve.IsPTypical.map hF φ

/-- Base change along an injective ring homomorphism preserves and reflects {lean}`p`-typicality of
formal group laws. -/
theorem isPTypical_map_iff {F : FormalGroup R} [F.IsComm] {φ : R →+* S}
    (hφ : Function.Injective φ) (p : ℕ) :
    (F.map φ).IsPTypical p ↔ F.IsPTypical p := by
  rw [isPTypical_def, isPTypical_def, ← F.map_tautologicalCurve φ, Curve.isPTypical_map_iff hφ]

/-- Transporting {lean}`F` along a formal coordinate {lean}`c` produces a {lean}`p`-typical formal
group law if and only if the inverse coordinate $`c^{-1}` is a {lean}`p`-typical curve on {lean}`F`.
-/
theorem isPTypical_smul_iff (F : FormalGroup R) [F.IsComm] (c : TauCeti.FormalCoordinate R)
    (p : ℕ) :
    (c • F).IsPTypical p ↔
      (⟨c⁻¹.toPowerSeries, c⁻¹.constantCoeff_toPowerSeries⟩ : F.Curve).IsPTypical p := by
  have htaut : (smulIso c F).invHom.mapCurve (c • F).tautologicalCurve =
      ⟨c⁻¹.toPowerSeries, c⁻¹.constantCoeff_toPowerSeries⟩ := by
    ext1
    simp
  rw [isPTypical_def, ← Curve.isPTypical_invHom_mapCurve_iff (smulIso c F) p, htaut]

/-- Transporting {lean}`F` along the inverse $`c^{-1}` of a formal coordinate produces a
{lean}`p`-typical formal group law if and only if {lean}`c` is a {lean}`p`-typical curve on
{lean}`F`. -/
theorem isPTypical_inv_smul_iff (F : FormalGroup R) [F.IsComm] (c : TauCeti.FormalCoordinate R)
    (p : ℕ) : (c⁻¹ • F).IsPTypical p ↔ (c.toCurve F).IsPTypical p := by
  have hc : c.toCurve F = ⟨c.toPowerSeries, c.constantCoeff_toPowerSeries⟩ :=
    Curve.ext (TauCeti.FormalCoordinate.toPowerSeries_toCurve c F)
  rw [isPTypical_smul_iff, inv_inv, hc]

/-- A commutative formal group law is {lean}`p`-typical if and only if $`f_n T = 0` for every
nonzero $`n` not of the form $`p^k`. -/
theorem isPTypical_iff_forall_ne_pow (F : FormalGroup R) [F.IsComm] (p : ℕ) :
    F.IsPTypical p ↔
      ∀ n : ℕ, (hn : n ≠ 0) → (∀ k, n ≠ p ^ k) →
        F.frobeniusCurve n hn F.tautologicalCurve = 0 :=
  Curve.isPTypical_iff_forall_ne_pow p F.tautologicalCurve

/-- For {lean}`p` prime, a commutative formal group law is {lean}`p`-typical if and only if
$`f_n T = 0` for every $`n > 1` coprime to {lean}`p`. -/
theorem isPTypical_iff_forall_coprime (F : FormalGroup R) [F.IsComm] {p : ℕ} (hp : p.Prime) :
    F.IsPTypical p ↔
      ∀ n : ℕ, (hn : 1 < n) → n.Coprime p →
        F.frobeniusCurve n (Nat.ne_zero_of_lt hn) F.tautologicalCurve = 0 :=
  Curve.isPTypical_iff_forall_coprime hp F.tautologicalCurve

/-- The additive formal group law {name}`𝔾ₐ` is {lean}`p`-typical over every commutative ring and
for every $`p : \mathbb{N}`. -/
@[simp]
theorem isPTypical_𝔾ₐ (p : ℕ) : (𝔾ₐ (R := R)).IsPTypical p := by
  refine Curve.isPTypical_𝔾ₐ_of_coeff_eq_zero p fun q hq _ k _ hqk ↦ ?_
  rw [toPowerSeries_tautologicalCurve, PowerSeries.coeff_X]
  exact ite_eq_right fun hk1 : k = 1 ↦ hq.not_dvd_one (hk1 ▸ hqk)

/-- Over a $`\mathbb{Q}`-algebra, a commutative formal group law {lean}`F` is {lean}`p`-typical if
and only if {lean}`F.log` has zero coefficient in every nonzero degree divisible by a prime
$`q \ne p`. -/
theorem isPTypical_iff_coeff_log_eq_zero [Algebra ℚ R] (F : FormalGroup R) [F.IsComm] (p : ℕ) :
    F.IsPTypical p ↔
      ∀ q : ℕ, q.Prime → q ≠ p → ∀ k : ℕ, k ≠ 0 → q ∣ k → PowerSeries.coeff k F.log = 0 := by
  rw [isPTypical_def, Curve.isPTypical_iff_coeff_subst_log_eq_zero,
    toPowerSeries_tautologicalCurve, PowerSeries.X_subst]

/-- Over a $`\mathbb{Q}`-algebra and for {lean}`p` prime, a commutative formal group law {lean}`F`
is {lean}`p`-typical if and only if its logarithm has no terms outside the degrees $`p^n`. -/
theorem isPTypical_iff_coeff_log_eq_zero_of_prime [Algebra ℚ R] (F : FormalGroup R) [F.IsComm]
    {p : ℕ} (hp : p.Prime) :
    F.IsPTypical p ↔ ∀ k : ℕ, (∀ n : ℕ, p ^ n ≠ k) → PowerSeries.coeff k F.log = 0 := by
  rw [isPTypical_def, Curve.isPTypical_iff_coeff_subst_log_eq_zero_of_prime hp,
    toPowerSeries_tautologicalCurve, PowerSeries.X_subst]

/-- Over a $`\mathbb{Q}`-algebra, the logarithm of a {lean}`p`-typical formal group law vanishes
outside the degrees $`p^n`. -/
theorem IsPTypical.coeff_log_eq_zero [Algebra ℚ R] {F : FormalGroup R} [F.IsComm] {p : ℕ}
    (hF : F.IsPTypical p) {k : ℕ} (hk : ∀ n, p ^ n ≠ k) : PowerSeries.coeff k F.log = 0 := by
  simpa only [toPowerSeries_tautologicalCurve, PowerSeries.X_subst] using
    hF.tautologicalCurve.coeff_subst_log_eq_zero hk

/-- Over a $`\mathbb{Q}`-algebra, Hazewinkel's formal group law
{lean}`TauCeti.hazewinkelFormalGroup p v` is {lean}`p`-typical for every prime {lean}`p` and
generator family {lean}`v`. -/
@[simp]
theorem _root_.TauCeti.isPTypical_hazewinkelFormalGroup [Algebra ℚ R] {p : ℕ} (hp : p.Prime)
    (v : ℕ+ → R) : (TauCeti.hazewinkelFormalGroup p v).IsPTypical p := by
  rw [isPTypical_iff_coeff_log_eq_zero_of_prime _ hp, TauCeti.log_hazewinkelFormalGroup]
  exact fun _ hk ↦ TauCeti.coeff_hazewinkelLog_eq_zero v hk

/-- *Classification of {lean}`p`-typical formal group laws over $`\mathbb{Q}`-algebras*: for
{lean}`p` prime, a commutative formal group law over a $`\mathbb{Q}`-algebra is {lean}`p`-typical if
and only if it is Hazewinkel's formal group law of some generator family $`v`. -/
theorem isPTypical_iff_exists_eq_hazewinkelFormalGroup [Algebra ℚ R] (F : FormalGroup R) [F.IsComm]
    {p : ℕ} (hp : p.Prime) :
    F.IsPTypical p ↔ ∃ v : ℕ+ → R, F = TauCeti.hazewinkelFormalGroup p v :=
  ⟨fun hF ↦ (TauCeti.existsUnique_eq_hazewinkelFormalGroup hp.one_lt
      ((isPTypical_iff_coeff_log_eq_zero_of_prime F hp).mp hF)).exists,
    fun ⟨v, hv⟩ ↦ (isPTypical_congr hv p).mpr (TauCeti.isPTypical_hazewinkelFormalGroup hp v)⟩

/-- Every {lean}`p`-typical formal group law over a $`\mathbb{Q}`-algebra (with {lean}`p` prime)
arises from a unique family of Hazewinkel generators. -/
theorem IsPTypical.existsUnique_eq_hazewinkelFormalGroup [Algebra ℚ R] {F : FormalGroup R}
    [F.IsComm] {p : ℕ} (hp : p.Prime) (hF : F.IsPTypical p) :
    ∃! v : ℕ+ → R, F = TauCeti.hazewinkelFormalGroup p v :=
  TauCeti.existsUnique_eq_hazewinkelFormalGroup hp.one_lt
    ((isPTypical_iff_coeff_log_eq_zero_of_prime F hp).mp hF)

/-- Hazewinkel's universal integral formal group law over $`\mathbb{Z}[v_1, v_2, \ldots]` is
{lean}`p`-typical. -/
@[simp]
theorem _root_.TauCeti.isPTypical_universalHazewinkelIntegralFormalGroup (p : ℕ)
    [hp : Fact p.Prime] :
    (TauCeti.universalHazewinkelIntegralFormalGroup p).IsPTypical p := by
  rw [← isPTypical_map_iff (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective) p]
  exact (isPTypical_congr (TauCeti.map_intCast_universalHazewinkelIntegralFormalGroup p) p).mpr
    (TauCeti.isPTypical_hazewinkelFormalGroup hp.out MvPolynomial.X)

/-- Hazewinkel's integral formal group law {lean}`TauCeti.hazewinkelIntegralFormalGroup p v` is
{lean}`p`-typical over any commutative ring {lean}`R` (including rings with torsion and prime
characteristic). -/
@[simp]
theorem _root_.TauCeti.isPTypical_hazewinkelIntegralFormalGroup (p : ℕ) [Fact p.Prime]
    (v : ℕ+ → R) : (TauCeti.hazewinkelIntegralFormalGroup p v).IsPTypical p :=
  (isPTypical_congr (TauCeti.hazewinkelIntegralFormalGroup_def p v) p).mpr
    ((TauCeti.isPTypical_universalHazewinkelIntegralFormalGroup p).map _)

end IsPTypicalLaw

/-! ### Cartier–Quillen canonical strict $`p`-typicalization -/

section CanonicalTypicalization

variable (F : FormalGroup R) [F.IsComm]

/-- The strict formal coordinate whose power series is the Cartier {lean}`p`-typicalization of the
tautological curve $`T`. -/
private noncomputable def pTypicalCurveCoord (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) : TauCeti.FormalCoordinate R where
  toPowerSeries := (F.pTypicalProjectorCurve p hunit F.tautologicalCurve).toPowerSeries
  constantCoeff_toPowerSeries :=
    (F.pTypicalProjectorCurve p hunit F.tautologicalCurve).constantCoeff_toPowerSeries
  isUnit_coeff_one := by
    rw [F.coeff_one_pTypicalProjectorCurve p hunit, toPowerSeries_tautologicalCurve,
      PowerSeries.coeff_one_X]
    exact isUnit_one

/-- *Cartier–Quillen's canonical {lean}`p`-typicalization coordinate*: the strict formal coordinate
whose inverse is the {lean}`p`-typical projection of {lean}`F.tautologicalCurve`, transporting
{lean}`F` to a {lean}`p`-typical formal group law. -/
noncomputable def pTypicalCoordinate (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) : TauCeti.FormalCoordinate R :=
  (pTypicalCurveCoord F p hunit)⁻¹

/-- The inverse of {lean}`F.pTypicalCoordinate` has underlying series equal to the {lean}`p`-typical
projection of the tautological curve $`T`. -/
theorem inv_pTypicalCoordinate_toPowerSeries (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalCoordinate p hunit)⁻¹.toPowerSeries =
      (F.pTypicalProjectorCurve p hunit F.tautologicalCurve).toPowerSeries := by
  rw [pTypicalCoordinate, inv_inv]
  rfl

/-- {lean}`F.pTypicalCoordinate` is a strict formal coordinate: its linear coefficient is $`1`. -/
@[simp]
theorem linearCoeff_pTypicalCoordinate (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    TauCeti.FormalCoordinate.linearCoeff (F.pTypicalCoordinate p hunit) = 1 := by
  rw [pTypicalCoordinate, map_inv, inv_eq_one]
  ext
  simp [pTypicalCurveCoord]

/-- The linear power-series coefficient of {lean}`F.pTypicalCoordinate` is $`1`. -/
@[simp]
theorem coeff_one_pTypicalCoordinate (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    PowerSeries.coeff 1 (F.pTypicalCoordinate p hunit).toPowerSeries = 1 := by
  rw [← TauCeti.FormalCoordinate.val_linearCoeff, linearCoeff_pTypicalCoordinate, Units.val_one]

/-- {lean}`F.pTypicalCoordinate` lies in the subgroup of strict formal coordinates. -/
theorem pTypicalCoordinate_mem_ker_linearCoeff (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    F.pTypicalCoordinate p hunit ∈ (TauCeti.FormalCoordinate.linearCoeff (R := R)).ker :=
  MonoidHom.mem_ker.mpr (F.linearCoeff_pTypicalCoordinate p hunit)

/-- Equal commutative formal group laws have equal canonical {lean}`p`-typicalization coordinates.
-/
theorem pTypicalCoordinate_congr {F G : FormalGroup R} [F.IsComm] [G.IsComm] (h : F = G) (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    F.pTypicalCoordinate p hunit = G.pTypicalCoordinate p hunit := by
  subst h
  rfl

/-- Base change commutes with {lean}`F.pTypicalCoordinate`. -/
theorem map_pTypicalCoordinate (φ : R →+* S) (p : ℕ)
    (hR : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    TauCeti.FormalCoordinate.map φ (F.pTypicalCoordinate p hR) =
      (F.map φ).pTypicalCoordinate p
        (fun q hq hqp ↦ by simpa only [map_natCast] using (hR q hq hqp).map φ) := by
  rw [pTypicalCoordinate, pTypicalCoordinate, map_inv]
  congr 1
  ext1
  simp only [TauCeti.FormalCoordinate.toPowerSeries_map, pTypicalCurveCoord]
  rw [← Curve.toPowerSeries_map, F.map_pTypicalProjectorCurve φ p hR, F.map_tautologicalCurve]

/-- *Cartier–Quillen's canonical {lean}`p`-typicalization* of a commutative formal group law
{lean}`F` over a ring in which every prime $`q \ne p` is invertible, obtained by transporting
{lean}`F` along {lean}`F.pTypicalCoordinate`. -/
noncomputable def pTypicalFormalGroup (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) : FormalGroup R :=
  F.pTypicalCoordinate p hunit • F

/-- Unfold {name}`FormalGroup.pTypicalFormalGroup` as coordinate transport along
{lean}`F.pTypicalCoordinate`. -/
theorem pTypicalFormalGroup_def (p : ℕ) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    F.pTypicalFormalGroup p hunit = F.pTypicalCoordinate p hunit • F :=
  (rfl)

/-- Equal commutative formal group laws have equal canonical {lean}`p`-typicalizations. -/
theorem pTypicalFormalGroup_congr {F G : FormalGroup R} [F.IsComm] [G.IsComm] (h : F = G) (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    F.pTypicalFormalGroup p hunit = G.pTypicalFormalGroup p hunit := by
  subst h
  rfl

/-- Canonical {lean}`p`-typicalization preserves commutativity of formal group laws. -/
instance (p : ℕ) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalFormalGroup p hunit).IsComm := by
  rw [pTypicalFormalGroup_def]
  infer_instance

/-- *Cartier–Quillen's canonical strict isomorphism* from {lean}`F` to its {lean}`p`-typicalization
{lean}`F.pTypicalFormalGroup`. -/
noncomputable def pTypicalIso (p : ℕ) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    TauCeti.FormalGroupIso F (F.pTypicalFormalGroup p hunit) :=
  smulIso (F.pTypicalCoordinate p hunit) F

/-- {lean}`F.pTypicalIso` is a strict isomorphism of formal group laws. -/
instance (p : ℕ) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalIso p hunit).IsStrict :=
  (isStrict_smulIso_iff (F.pTypicalCoordinate p hunit) F).mpr
    (F.linearCoeff_pTypicalCoordinate p hunit)

/-- The forward homomorphism of {lean}`F.pTypicalIso` has power series {lean}`F.pTypicalCoordinate`.
-/
@[simp]
theorem pTypicalIso_toHom_toPowerSeries (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalIso p hunit).toHom.toPowerSeries =
      (F.pTypicalCoordinate p hunit).toPowerSeries :=
  smulIso_toHom_toPowerSeries _ _

/-- The inverse homomorphism of {lean}`F.pTypicalIso` has power series given by the
{lean}`p`-typical projection of {lean}`F.tautologicalCurve`. -/
@[simp]
theorem pTypicalIso_invHom_toPowerSeries (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalIso p hunit).invHom.toPowerSeries =
      (F.pTypicalProjectorCurve p hunit F.tautologicalCurve).toPowerSeries := by
  rw [pTypicalIso, smulIso_invHom_toPowerSeries, inv_pTypicalCoordinate_toPowerSeries]

/-- Pushing the {lean}`p`-typical projection of {lean}`F.tautologicalCurve` forward along
{lean}`(F.pTypicalIso p hunit).toHom` yields the tautological curve of
{lean}`F.pTypicalFormalGroup`. -/
@[simp]
theorem pTypicalIso_toHom_mapCurve_pTypicalProjectorCurve_tautologicalCurve (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalIso p hunit).toHom.mapCurve (F.pTypicalProjectorCurve p hunit F.tautologicalCurve) =
      (F.pTypicalFormalGroup p hunit).tautologicalCurve := by
  rw [← TauCeti.FormalGroupIso.curveEquiv_apply, ← AddEquiv.eq_symm_apply]
  ext1
  simp

/-- The canonical {lean}`p`-typicalization {lean}`F.pTypicalFormalGroup` is a {lean}`p`-typical
formal group law. -/
@[simp]
theorem isPTypical_pTypicalFormalGroup (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalFormalGroup p hunit).IsPTypical p := by
  rw [(isPTypical_congr (F.pTypicalFormalGroup_def p hunit) p), isPTypical_smul_iff]
  simpa only [inv_pTypicalCoordinate_toPowerSeries] using
    F.isPTypical_pTypicalProjectorCurve p hunit F.tautologicalCurve

/-- When {lean}`F` is already {lean}`p`-typical, its canonical {lean}`p`-typicalization coordinate
is the identity coordinate $`1`. -/
theorem pTypicalCoordinate_eq_one_of_isPTypical (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (hF : F.IsPTypical p) :
    F.pTypicalCoordinate p hunit = 1 := by
  apply inv_injective
  ext1
  rw [inv_one, inv_pTypicalCoordinate_toPowerSeries, F.pTypicalProjectorCurve_eq_self p hunit hF,
    toPowerSeries_tautologicalCurve, TauCeti.FormalCoordinate.toPowerSeries_one]

/-- {lean}`F.pTypicalCoordinate` is the identity coordinate if and only if {lean}`F` is
{lean}`p`-typical. -/
@[simp]
theorem pTypicalCoordinate_eq_one_iff (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    F.pTypicalCoordinate p hunit = 1 ↔ F.IsPTypical p := by
  refine ⟨fun h ↦ ?_, F.pTypicalCoordinate_eq_one_of_isPTypical p hunit⟩
  have h1 : F.pTypicalFormalGroup p hunit = F := by
    rw [pTypicalFormalGroup_def, h, one_smul]
  exact (isPTypical_congr h1 p).mp (F.isPTypical_pTypicalFormalGroup p hunit)

/-- *Uniqueness characterization of Cartier's canonical {lean}`p`-typical coordinate*: a formal
coordinate {lean}`φ` equals {lean}`F.pTypicalCoordinate p hunit` if and only if $`\varphi \cdot F`
is {lean}`p`-typical and the difference between {lean}`F.tautologicalCurve` and the curve
$`\varphi^{-1}(T)` lies in the kernel of Cartier's {lean}`p`-typicalization projector. -/
theorem eq_pTypicalCoordinate_iff (p : ℕ) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
    (φ : TauCeti.FormalCoordinate R) :
    φ = F.pTypicalCoordinate p hunit ↔
      (φ • F).IsPTypical p ∧
        F.pTypicalProjectorCurve p hunit
          (F.tautologicalCurve - ⟨φ⁻¹.toPowerSeries, φ⁻¹.constantCoeff_toPowerSeries⟩) = 0 := by
  rw [isPTypical_smul_iff, ← AddMonoidHom.mem_ker]
  have heq : φ = F.pTypicalCoordinate p hunit ↔
      F.pTypicalProjectorCurve p hunit F.tautologicalCurve =
        ⟨φ⁻¹.toPowerSeries, φ⁻¹.constantCoeff_toPowerSeries⟩ := by
    rw [← inv_inj, TauCeti.FormalCoordinate.ext_iff, inv_pTypicalCoordinate_toPowerSeries,
      Curve.ext_iff, eq_comm]
  rw [heq, F.pTypicalProjectorCurve_eq_iff p hunit]

/-- When {lean}`F` is already {lean}`p`-typical, its canonical {lean}`p`-typicalization is {lean}`F`
itself. -/
theorem pTypicalFormalGroup_eq_self_of_isPTypical (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (hF : F.IsPTypical p) :
    F.pTypicalFormalGroup p hunit = F := by
  rw [pTypicalFormalGroup_def, F.pTypicalCoordinate_eq_one_of_isPTypical p hunit hF, one_smul]

/-- A commutative formal group law is fixed by canonical {lean}`p`-typicalization if and only if it
is {lean}`p`-typical. -/
@[simp]
theorem pTypicalFormalGroup_eq_self_iff (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    F.pTypicalFormalGroup p hunit = F ↔ F.IsPTypical p :=
  ⟨fun h ↦ (isPTypical_congr h p).mp (F.isPTypical_pTypicalFormalGroup p hunit),
    F.pTypicalFormalGroup_eq_self_of_isPTypical p hunit⟩

/-- The canonical {lean}`p`-typicalization coordinate of {lean}`F.pTypicalFormalGroup` is the
identity coordinate $`1`. -/
@[simp]
theorem pTypicalCoordinate_pTypicalFormalGroup (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalFormalGroup p hunit).pTypicalCoordinate p hunit = 1 :=
  (F.pTypicalFormalGroup p hunit).pTypicalCoordinate_eq_one_of_isPTypical p hunit
    (F.isPTypical_pTypicalFormalGroup p hunit)

/-- Canonical {lean}`p`-typicalization of formal group laws is idempotent. -/
@[simp]
theorem pTypicalFormalGroup_pTypicalFormalGroup (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalFormalGroup p hunit).pTypicalFormalGroup p hunit =
      F.pTypicalFormalGroup p hunit :=
  (F.pTypicalFormalGroup p hunit).pTypicalFormalGroup_eq_self_of_isPTypical p hunit
    (F.isPTypical_pTypicalFormalGroup p hunit)

/-- The canonical {lean}`p`-typicalization coordinate of the additive formal group law is the
identity coordinate. -/
@[simp]
theorem pTypicalCoordinate_𝔾ₐ (p : ℕ) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (𝔾ₐ (R := R)).pTypicalCoordinate p hunit = 1 :=
  (𝔾ₐ (R := R)).pTypicalCoordinate_eq_one_of_isPTypical p hunit (isPTypical_𝔾ₐ p)

/-- The additive formal group law is its own canonical {lean}`p`-typicalization. -/
@[simp]
theorem pTypicalFormalGroup_𝔾ₐ (p : ℕ) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (𝔾ₐ (R := R)).pTypicalFormalGroup p hunit = 𝔾ₐ :=
  (𝔾ₐ (R := R)).pTypicalFormalGroup_eq_self_of_isPTypical p hunit (isPTypical_𝔾ₐ p)

/-- Base change commutes with canonical {lean}`p`-typicalization of formal group laws. -/
theorem map_pTypicalFormalGroup (φ : R →+* S) (p : ℕ)
    (hR : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalFormalGroup p hR).map φ =
      (F.map φ).pTypicalFormalGroup p
        (fun q hq hqp ↦ by simpa only [map_natCast] using (hR q hq hqp).map φ) := by
  rw [pTypicalFormalGroup_def, pTypicalFormalGroup_def, map_smul, F.map_pTypicalCoordinate φ p hR]

/-- Over a $`\mathbb{Q}`-algebra, the logarithm of {lean}`F.pTypicalFormalGroup` is the logarithm of
{lean}`F` evaluated at the {lean}`p`-typical projection of the tautological curve. -/
theorem log_pTypicalFormalGroup [Algebra ℚ R] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    (F.pTypicalFormalGroup p hunit).log =
      PowerSeries.subst (F.pTypicalProjectorCurve p hunit F.tautologicalCurve).toPowerSeries
        F.log := by
  rw [pTypicalFormalGroup_def, log_smul, linearCoeff_pTypicalCoordinate, Units.val_one, one_smul,
    inv_pTypicalCoordinate_toPowerSeries]

open scoped Classical in
/-- *Quillen's logarithm formula*: over a $`\mathbb{Q}`-algebra, the logarithm of
{lean}`F.pTypicalFormalGroup` is obtained from {lean}`F.log` by deleting every degree divisible by a
prime $`q \ne p` and leaving all other coefficients unchanged. -/
theorem coeff_log_pTypicalFormalGroup [Algebra ℚ R] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (k : ℕ) :
    PowerSeries.coeff k (F.pTypicalFormalGroup p hunit).log =
      if ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ k then 0 else PowerSeries.coeff k F.log := by
  rw [F.log_pTypicalFormalGroup p hunit, F.coeff_subst_pTypicalProjectorCurve_log p hunit k,
    toPowerSeries_tautologicalCurve, PowerSeries.X_subst]

/-- Over a $`\mathbb{Q}`-algebra and for {lean}`p` prime, the logarithm of
{lean}`F.pTypicalFormalGroup` keeps precisely the $`p^n`-th degree terms of {lean}`F.log`. -/
theorem coeff_log_pTypicalFormalGroup_of_prime [Algebra ℚ R] {p : ℕ} (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (k : ℕ) :
    PowerSeries.coeff k (F.pTypicalFormalGroup p hunit).log =
      if p ^ Nat.log p k = k then PowerSeries.coeff k F.log else 0 := by
  rw [F.log_pTypicalFormalGroup p hunit,
    F.coeff_subst_pTypicalProjectorCurve_log_of_prime hp hunit k,
    toPowerSeries_tautologicalCurve, PowerSeries.X_subst]

/-- Over a $`\mathbb{Q}`-algebra and for {lean}`p` prime, {lean}`F.pTypicalFormalGroup` has the same
$`p^n`-th logarithm coefficients as {lean}`F`. -/
@[simp]
theorem coeff_pow_log_pTypicalFormalGroup [Algebra ℚ R] {p : ℕ} (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (n : ℕ) :
    PowerSeries.coeff (p ^ n) (F.pTypicalFormalGroup p hunit).log =
      PowerSeries.coeff (p ^ n) F.log := by
  rw [F.log_pTypicalFormalGroup p hunit, F.coeff_pow_subst_pTypicalProjectorCurve_log hp hunit n,
    toPowerSeries_tautologicalCurve, PowerSeries.X_subst]

/-- Over a $`\mathbb{Q}`-algebra, the logarithm of {lean}`F.pTypicalFormalGroup` vanishes outside
the degrees $`p^n`. -/
theorem coeff_log_pTypicalFormalGroup_eq_zero [Algebra ℚ R] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {k : ℕ} (hk : ∀ n, p ^ n ≠ k) :
    PowerSeries.coeff k (F.pTypicalFormalGroup p hunit).log = 0 :=
  (F.isPTypical_pTypicalFormalGroup p hunit).coeff_log_eq_zero hk

/-- Over a $`\mathbb{Q}`-algebra and for {lean}`p` prime, the canonical {lean}`p`-typicalization of
{lean}`F` is Hazewinkel's formal group law {name}`TauCeti.hazewinkelFormalGroup` at {lean}`p` and
$`v` for a unique generator family $`v`. -/
theorem existsUnique_pTypicalFormalGroup_eq_hazewinkelFormalGroup [Algebra ℚ R] {p : ℕ}
    (hp : p.Prime) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    ∃! v : ℕ+ → R, F.pTypicalFormalGroup p hunit = TauCeti.hazewinkelFormalGroup p v :=
  (F.isPTypical_pTypicalFormalGroup p hunit).existsUnique_eq_hazewinkelFormalGroup hp

variable {F} in
/-- Over a $`\mathbb{Q}`-algebra and for {lean}`p` prime, if the canonical {lean}`p`-typicalization
of {lean}`F` is {lean}`TauCeti.hazewinkelFormalGroup p v`, then the {lean}`n`-th Hazewinkel
logarithm coefficient $`m_n(v)` is the $`X^{p^n}` coefficient of {lean}`F.log`. -/
theorem _root_.TauCeti.hazewinkelLogCoeff_of_pTypicalFormalGroup_eq [Algebra ℚ R] {p : ℕ}
    (hp : p.Prime) {hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)} {v : ℕ+ → R}
    (hv : F.pTypicalFormalGroup p hunit = TauCeti.hazewinkelFormalGroup p v) (n : ℕ) :
    TauCeti.hazewinkelLogCoeff p v n = PowerSeries.coeff (p ^ n) F.log := by
  rw [← TauCeti.coeff_hazewinkelLog_pow v hp.one_lt n, ← TauCeti.log_hazewinkelFormalGroup, ← hv,
    F.coeff_pow_log_pTypicalFormalGroup hp hunit n]

end CanonicalTypicalization

/-! ### Homothety equivariance and preservation of grading -/

section Graded

open TauCeti (FormalCoordinate FormalGroupHom)

private theorem mapCurve_homothety_tautologicalCurve (F : FormalGroup R) (u : Rˣ) :
    (smulIso (FormalCoordinate.homothety u) F).toHom.mapCurve
        (F.homothetyCurve (↑u⁻¹ : R) F.tautologicalCurve) =
      (FormalCoordinate.homothety u • F).tautologicalCurve :=
  Curve.ext <| by
    rw [FormalGroupHom.toPowerSeries_mapCurve, smulIso_toHom_toPowerSeries,
      FormalCoordinate.toPowerSeries_homothety,
      PowerSeries.subst_smul (F.homothetyCurve (↑u⁻¹ : R) F.tautologicalCurve).hasSubst,
      PowerSeries.subst_X (F.homothetyCurve (↑u⁻¹ : R) F.tautologicalCurve).hasSubst,
      toPowerSeries_homothetyCurve, toPowerSeries_tautologicalCurve,
      toPowerSeries_tautologicalCurve, PowerSeries.rescale_X, PowerSeries.smul_eq_C_mul,
      ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

/-- Transporting a commutative formal group law along a homothety $`X \mapsto u X` preserves and
reflects {lean}`p`-typicality. -/
@[simp]
theorem isPTypical_homothety_smul_iff (F : FormalGroup R) [F.IsComm] (p : ℕ) (u : Rˣ) :
    (FormalCoordinate.homothety u • F).IsPTypical p ↔ F.IsPTypical p := by
  have key (G : FormalGroup R) [G.IsComm] (v : Rˣ) (hG : G.IsPTypical p) :
      (FormalCoordinate.homothety v • G).IsPTypical p := by
    rw [isPTypical_def, ← mapCurve_homothety_tautologicalCurve G v]
    exact (hG.tautologicalCurve.homothetyCurve _).mapCurve _
  refine ⟨fun h ↦ ?_, key F u⟩
  have hsmul : FormalCoordinate.homothety u⁻¹ • FormalCoordinate.homothety u • F = F := by
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  exact (isPTypical_congr hsmul p).mp (key (FormalCoordinate.homothety u • F) u⁻¹ h)

/-- Transporting {lean}`F` along the homothety $`X \mapsto u X` conjugates its canonical
{lean}`p`-typicalization coordinate by that homothety. -/
theorem pTypicalCoordinate_homothety_smul (F : FormalGroup R) [F.IsComm] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (u : Rˣ) :
    (FormalCoordinate.homothety u • F).pTypicalCoordinate p hunit =
      FormalCoordinate.homothety u * F.pTypicalCoordinate p hunit *
        (FormalCoordinate.homothety u)⁻¹ := by
  let δ := F.homothetyCurve (↑u⁻¹ : R) (F.pTypicalProjectorCurve p hunit F.tautologicalCurve)
  have hproj := (smulIso (FormalCoordinate.homothety u) F).toHom.mapCurve_pTypicalProjectorCurve
    p hunit (F.homothetyCurve (↑u⁻¹ : R) F.tautologicalCurve)
  rw [mapCurve_homothety_tautologicalCurve, F.pTypicalProjectorCurve_homothetyCurve] at hproj
  have hinv : ((FormalCoordinate.homothety u • F).pTypicalCoordinate p hunit)⁻¹ =
      FormalCoordinate.homothety u * (F.pTypicalCoordinate p hunit)⁻¹ *
        (FormalCoordinate.homothety u)⁻¹ := by
    refine FormalCoordinate.ext <| PowerSeries.ext fun k ↦ ?_
    rw [inv_pTypicalCoordinate_toPowerSeries, ← hproj, FormalGroupHom.toPowerSeries_mapCurve,
      smulIso_toHom_toPowerSeries, FormalCoordinate.toPowerSeries_homothety,
      PowerSeries.subst_smul δ.hasSubst, PowerSeries.subst_X δ.hasSubst,
      toPowerSeries_homothetyCurve, ← inv_pTypicalCoordinate_toPowerSeries]
    have hconj := FormalCoordinate.coeff_homothety_inv_mul_mul_homothety u⁻¹
      (F.pTypicalCoordinate p hunit)⁻¹ k
    rw [inv_inv, map_inv] at hconj
    rw [hconj, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, smul_eq_mul, mul_assoc]
  rw [← inv_inv ((FormalCoordinate.homothety u • F).pTypicalCoordinate p hunit), hinv,
    mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]

/-- Transporting a commutative formal group law along a homothety commutes with canonical
{lean}`p`-typicalization. -/
theorem pTypicalFormalGroup_homothety_smul (F : FormalGroup R) [F.IsComm] (p : ℕ)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (u : Rˣ) :
    (FormalCoordinate.homothety u • F).pTypicalFormalGroup p hunit =
      FormalCoordinate.homothety u • F.pTypicalFormalGroup p hunit := by
  rw [pTypicalFormalGroup_def, pTypicalFormalGroup_def, pTypicalCoordinate_homothety_smul,
    mul_smul, mul_smul, inv_smul_smul]

section GradedRing

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ}
  [GradedRing 𝒜] (F : FormalGroup A) [F.IsComm] (w p : ℕ)
  (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : A))
  (hF : ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d F.toPowerSeries ∈ 𝒜 (w * (d.degree - 1)))
include hF

/-- For a graded commutative formal group law over {lean}`A`, whose coefficient of $`X^i Y^j` lies
in degree $`w \cdot (i + j - 1)`, the canonical {lean}`p`-typicalization coordinate
{lean}`F.pTypicalCoordinate p hunit` lies in {lean}`TauCeti.FormalCoordinate.gradedSubgroup 𝒜 w`. -/
theorem pTypicalCoordinate_mem_gradedSubgroup :
    F.pTypicalCoordinate p hunit ∈ FormalCoordinate.gradedSubgroup 𝒜 w := by
  rw [FormalCoordinate.mem_gradedSubgroup, ← FormalCoordinate.map_toLaurent_eq_conjugate_iff,
    F.map_pTypicalCoordinate _ p hunit,
    pTypicalCoordinate_congr ((F.map_toLaurent_eq_homothety_smul_iff w).mpr hF) p _,
    pTypicalCoordinate_homothety_smul, ← F.map_pTypicalCoordinate LaurentPolynomial.C p hunit,
    ← map_inv, inv_inv]

/-- *Canonical {lean}`p`-typicalization preserves grading*: if the coefficient of $`X^i Y^j` in
{lean}`F` lies in degree $`w \cdot (i + j - 1)`, then so does the coefficient of $`X^i Y^j` in
{lean}`F.pTypicalFormalGroup p hunit`. -/
theorem coeff_pTypicalFormalGroup_mem (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (F.pTypicalFormalGroup p hunit).toPowerSeries ∈
      𝒜 (w * (d.degree - 1)) :=
  F.coeff_smul_mem w (F.pTypicalCoordinate p hunit)
    (F.pTypicalCoordinate_mem_gradedSubgroup w p hunit hF) hF d

end GradedRing

end Graded

end FormalGroup
