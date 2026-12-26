/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Orientation
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Two.Even.PadicExponent.Basic
public import TauCeti.Algebra.Group.CrossedHom.LabuteComm
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CrossedHom
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Prescription.Presentation
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical characters of the Demushkin normal forms

Labute's classification attaches to a Demushkin group $`G` its canonical character, the unique
continuous $`\chi : G \to \mathbb{Z}_p^x` with the prescription property
({name}`TauCeti.HasPrescriptionProperty`): every reduction
$`H^1(G, I(\chi)/p^i) \to H^1(G, I(\chi)/p)` of the twisted coefficients is surjective. This file
computes that character on each of the normal-form presentations of
{module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Basic` and on the
presentation by the even dyadic word with a $`2`-adic exponent of
{module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Two.Even.PadicExponent.Basic`,
proving Labute's Theorem 4 for the presented groups: *each normal form has exactly one continuous
character with the prescription property*, the standard orientation of
{module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Orientation`, whose values on
the generators are

* $`q \ne 2`, relator $`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)`:
  $`\chi(x_2) = (1 - q)^{-1}`, all other $`\chi(x_i) = 1`;
* $`q = 2`, $`n` odd, relator $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)`:
  $`\chi(x_1) = -1`, $`\chi(x_3) = (1 - 2^f)^{-1}`, all other $`\chi(x_i) = 1`; at level
  $`f = \infty`, on the relator $`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)`, $`\chi(x_1) = -1` and all
  other $`\chi(x_i) = 1`;
* $`q = 2`, $`n` even, relator $`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)`
  with a $`2`-adic exponent $`\alpha` and tail exponent $`q`: $`\chi(x_2) = -(1 + \alpha)^{-1}`,
  $`\chi(x_4) = (1 - q)^{-1}` whenever the factor $`x_3^q` is present ($`2 < n`), all other
  $`\chi(x_i) = 1`; the natural-exponent relator
  $`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)` is the case $`\alpha = a`,
  $`q = 2^f`, with $`\chi(x_2) = -(1 + a)^{-1}` and $`\chi(x_4) = (1 - 2^f)^{-1}`; in rank two, on
  the word $`x_1^{2+a} (x_1, x_2)` with no level, $`\chi(x_1) = 1` and $`\chi(x_2) = -(1 + a)^{-1}`.

The values are stated as equations in $`\mathbb{Z}_p`, $`\chi(x_2) (1 - q) = 1` and so on, so that
no inverse has to be formed to state them.

The proof is the *forced computation on a derivation*. For a presented pro-$`p` group the
prescription property of $`\chi` says that every continuous crossed homomorphism $`F` of the free
group for $`\chi \circ mk`, a continuous $`F` with $`F(x \cdot y) = \chi(x) \cdot F(y) + F(x)`,
kills the relator
({name}`TauCeti.presentedProP.hasPrescriptionProperty_iff_forall_isCrossedHom_eq_zero`). On a
relator word, $`F` is computed from $`F (x^k) = (1 + \chi x + \cdots + \chi x^{k-1}) F x` and
$`\chi(x) \cdot \chi(y) \cdot F(x, y) = (1 - \chi(y))(F, x) + (\chi(x) - 1)(F, y)` on Labute's
commutator $`(x, y) = x^{-1}y^{-1}xy`: its value is an $`\mathbb{Z}_p`-linear form in the values
$`F (x_i)`, with coefficients polynomial in the $`\chi(x_i)`. Since $`F` takes any prescribed values
on the generators, the form must vanish identically. Reading off its coefficients, one generator at
a time, forces the values of $`\chi` above: the commutator factor $`(x_a, x_b)` containing $`x_j`
gives $`\chi(x_b) = 1` or $`\chi(x_a) = 1`, and the generator carrying the $`p`-th power gives the
equation $`q + \chi(x_2)^{-1} - 1 = 0`, respectively $`1 + \chi(x_1) = 0` or
$`2 + a + \chi(x_2)^{-1} - 1 = 0`. Conversely, at the tabulated values the form vanishes, so the
standard orientation has the prescription property.

## Main results

* {forward}`TauCeti.HasPrescriptionProperty.apply_presentedProPGen_eq_one_of_partner`: the partner
  step, a character with the prescription property is trivial at a generator whose partner in a
  commutator factor of the relators is covered by a vanishing hypothesis.
* {forward}`TauCeti.IsCrossedHom.map_demushkinWordNeTwo`,
  {forward}`TauCeti.IsCrossedHom.map_demushkinWordTwoOdd`,
  {forward}`TauCeti.IsCrossedHom.map_demushkinWordTwoEven`,
  {forward}`TauCeti.IsCrossedHom.map_demushkinWordTwoRankTwo`,
  {forward}`TauCeti.IsCrossedHom.map_demushkinWordTwoOddTop`: the value of a crossed homomorphism on
  the five normal-form words (built on {name}`TauCeti.IsCrossedHom.mul_mul_map_labuteComm`, its
  value on Labute's commutator); {forward}`TauCeti.IsCrossedHom.map_demushkinWordTwoEvenPadic`: its
  value on the even dyadic word with a $`2`-adic exponent;
  {forward}`TauCeti.IsCrossedHom.map_demushkinWordNeTwo_eq_zero`: at the tabulated character values
  the $`q \ne 2` word is killed, on any tuple.
* {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordNeTwo_iff`,
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_iff`,
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoEven_iff`,
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo_iff`,
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoOddTop_iff`,
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoEvenPadic_iff`: a
  continuous character of a normal-form presentation has the prescription property exactly when it
  takes the tabulated values. The existence halves, without the minimality and rank hypotheses,
  are
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordNeTwo_of_apply_eq`,
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_of_apply_eq`,
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoEven_of_apply_eq`,
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo_of_apply_eq`,
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoOddTop_of_apply_eq`
  and
  {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoEvenPadic_of_apply_eq`.
  The two theorems for the even dyadic word with natural exponent
  are the case $`\alpha = a`, $`q = 2^f` of those for the word with a $`2`-adic exponent.
* {forward}`TauCeti.hasPrescriptionProperty_orientationNeTwo`,
  {forward}`TauCeti.hasPrescriptionProperty_orientationTwoOdd`,
  {forward}`TauCeti.hasPrescriptionProperty_orientationTwoEven`,
  {forward}`TauCeti.hasPrescriptionProperty_orientationTwoRankTwo`,
  {forward}`TauCeti.hasPrescriptionProperty_orientationTwoOddTop`: the standard orientations have
  the prescription property; {forward}`TauCeti.eq_orientationNeTwo_of_hasPrescriptionProperty`,
  {forward}`TauCeti.eq_orientationTwoOdd_of_hasPrescriptionProperty`,
  {forward}`TauCeti.eq_orientationTwoEven_of_hasPrescriptionProperty`,
  {forward}`TauCeti.eq_orientationTwoRankTwo_of_hasPrescriptionProperty`,
  {forward}`TauCeti.eq_orientationTwoOddTop_of_hasPrescriptionProperty`: a character with the
  prescription property is the orientation with its own marked values.
* {forward}`TauCeti.existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordNeTwo`,
  {forward}`TauCeti.existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd`,
  {forward}`TauCeti.existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoEven`,
  {forward}`TauCeti.existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo`,
  {forward}`TauCeti.existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoOddTop`: each
  normal form has exactly one continuous character with the prescription property; for the odd word
  at $`f = \infty` this holds in every odd rank, including rank one. For the even dyadic word with a
  $`2`-adic exponent, the orientation and the uniqueness statement are in
  {module -checked}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Two.Even.PadicExponent.Character`.
* {forward}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_one_iff` and
  {forward}`TauCeti.existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_one`: in
  rank one, where the odd word reads $`x_1^2` and the group is $`\mathbb{Z}/2`, the prescription
  property means $`\chi(x_1) = -1`, and the sign character is the unique character with it.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §2,
  Proposition 6 and Theorem 4, and Remark 2.
* J.-P. Serre, _Structure de certains pro-p-groupes_, Séminaire Bourbaki 252 (1962/63).
-/

public section

namespace TauCeti

open Finset

/-! ### Crossed homomorphisms on the normal-form words -/

section Words

variable {H : Type*} [Group H] {R : Type*} [CommRing R] {F' : Type*} [FunLike F' H Rˣ]
  [MonoidHomClass F' H Rˣ] {χ : F'} {F : H → R} (hF : IsCrossedHom χ F)
include hF

/-- The value of a crossed homomorphism on the $`q \ne 2` normal-form word
$`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)`. -/
theorem IsCrossedHom.map_demushkinWordNeTwo (q n : ℕ) (x : ℕ → H) :
    F (demushkinWordNeTwo q n x) =
      (χ (x 0) : R) ^ q * ∑ i ∈ range (n / 2), F (labuteComm (x (2 * i)) (x (2 * i + 1))) +
        (∑ j ∈ range q, (χ (x 0) : R) ^ j) * F (x 0) := by
  rw [demushkinWordNeTwo_def, hF.map_mul, hF.map_pow, _root_.map_pow, Units.val_pow_eq_pow_val,
    hF.map_list_range_prod_labuteComm]

/-- A crossed homomorphism vanishing at every entry vanishes on the $`q \ne 2` normal-form word
$`x_1^q (x_1, x_2)(x_3, x_4) \cdots`. -/
theorem IsCrossedHom.map_demushkinWordNeTwo_eq_zero_of_forall_eq_zero (q n : ℕ)
    {x : ℕ → H} (h : ∀ j, F (x j) = 0) : F (demushkinWordNeTwo q n x) = 0 := by
  rw [hF.map_demushkinWordNeTwo, Finset.sum_eq_zero fun i _ ↦
    hF.map_labuteComm_eq_zero_of_eq_zero (h _) (h _), mul_zero, h 0, mul_zero, add_zero]

/-- A crossed homomorphism vanishing at every entry $`x(j)` of the $`q \ne 2` normal-form word
except $`x (2 i_0)` and $`x (2 i_0 + 1)` ($`0`-based) sees only the commutator factor
$`(x (2 i_0), x (2 i_0 + 1))` and the {lean}`q`-th power of {lean}`x 0`. -/
theorem IsCrossedHom.map_demushkinWordNeTwo_of_forall_eq_zero_of_ne (q : ℕ)
    {n i₀ : ℕ} (hi₀ : i₀ < n / 2) {x : ℕ → H}
    (h : ∀ j, j ≠ 2 * i₀ → j ≠ 2 * i₀ + 1 → F (x j) = 0) :
    F (demushkinWordNeTwo q n x) =
      (χ (x 0) : R) ^ q * F (labuteComm (x (2 * i₀)) (x (2 * i₀ + 1))) +
        (∑ j ∈ Finset.range q, (χ (x 0) : R) ^ j) * F (x 0) := by
  rw [hF.map_demushkinWordNeTwo, Finset.sum_eq_single i₀ (fun i _ hi ↦
    hF.map_labuteComm_eq_zero_of_eq_zero (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))
    fun h' ↦ absurd (Finset.mem_range.2 hi₀) h']

/-- *A crossed homomorphism kills the $`q \ne 2` word at the tabulated character values.* For
$`n \ge 2` and a tuple {lean}`x` with $`\chi(x(1)) \cdot (1 - q) = 1` and $`\chi(x(i)) = 1` for
$`i \ne 1` (the $`0`-based indices of the tuple: $`\chi(x_2) = (1 - q)^{-1}` and $`\chi(x_i) = 1`
for $`i \ne 2`), the value of a crossed homomorphism {lean}`F` on
$`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)` is $`(q + \chi(x_2)^{-1} - 1) F (x_1) = 0`. -/
theorem IsCrossedHom.map_demushkinWordNeTwo_eq_zero {q n : ℕ} (hn : 2 ≤ n) {x : ℕ → H}
    (h₁ : (χ (x 1) : R) * (1 - q) = 1) (h : ∀ i, i ≠ 1 → χ (x i) = 1) :
    F (demushkinWordNeTwo q n x) = 0 := by
  rw [hF.map_demushkinWordNeTwo, h 0 zero_ne_one, Units.val_one, one_pow, one_mul,
    Finset.sum_eq_single 0 (fun i _ hi ↦ hF.map_labuteComm_eq_zero_of_eq_one
      (h _ (by omega)) (h _ (by omega))) fun h0 ↦ absurd (mem_range.2 (by omega)) h0]
  -- The word evaluates to `F (x₁, x₂) + q F x₁`, and `χ(x₂) F (x₁, x₂) = (1 - χ(x₂)) F x₁`.
  have hc := hF.mul_mul_map_labuteComm (x 0) (x 1)
  rw [h 0 zero_ne_one, Units.val_one, one_mul, sub_self, zero_mul, add_zero] at hc
  simp only [Nat.mul_zero, Nat.zero_add, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  refine (Units.mul_right_eq_zero (χ (x 1))).1 ?_
  linear_combination hc - F (x 0) * h₁

/-- The value of a crossed homomorphism on the $`q = 2`, {lean}`n` odd normal-form word
$`x_1^2 x_2^{2^f} (x_2, x_3)(x_4, x_5) \cdots (x_{n-1}, x_n)`. -/
theorem IsCrossedHom.map_demushkinWordTwoOdd (f n : ℕ) (x : ℕ → H) :
    F (demushkinWordTwoOdd f n x) =
      (χ (x 0) : R) ^ 2 * (χ (x 1) : R) ^ 2 ^ f *
          ∑ i ∈ range (n / 2), F (labuteComm (x (2 * i + 1)) (x (2 * i + 2))) +
        (χ (x 0) : R) ^ 2 * ((∑ j ∈ range (2 ^ f), (χ (x 1) : R) ^ j) * F (x 1)) +
        ((χ (x 0) : R) + 1) * F (x 0) := by
  rw [demushkinWordTwoOdd_def]
  simp only [hF.map_mul, hF.map_pow, _root_.map_mul, _root_.map_pow, Units.val_mul,
    Units.val_pow_eq_pow_val, hF.map_list_range_prod_labuteComm, geom_sum_two]
  ring

/-- The value of a crossed homomorphism on the $`q = 2`, {lean}`n` odd normal-form word at level
$`f = \infty`, $`x_1^2 (x_2, x_3)(x_4, x_5) \cdots (x_{n-1}, x_n)`. -/
theorem IsCrossedHom.map_demushkinWordTwoOddTop (n : ℕ) (x : ℕ → H) :
    F (demushkinWordTwoOddTop n x) =
      (χ (x 0) : R) ^ 2 * ∑ i ∈ range (n / 2), F (labuteComm (x (2 * i + 1)) (x (2 * i + 2))) +
        ((χ (x 0) : R) + 1) * F (x 0) := by
  rw [demushkinWordTwoOddTop_def, hF.map_mul, hF.map_pow, _root_.map_pow,
    Units.val_pow_eq_pow_val, hF.map_list_range_prod_labuteComm, geom_sum_two]

/-- The value of a crossed homomorphism on the $`q = 2`, {lean}`n` even normal-form word
$`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)`. -/
theorem IsCrossedHom.map_demushkinWordTwoEven (a f n : ℕ) (x : ℕ → H) :
    F (demushkinWordTwoEven a f n x) =
      (χ (x 0) : R) ^ (2 + a) * (χ (x 2) : R) ^ 2 ^ f *
          ∑ i ∈ range (n / 2 - 1), F (labuteComm (x (2 * i + 2)) (x (2 * i + 3))) +
        (χ (x 0) : R) ^ (2 + a) * ((∑ j ∈ range (2 ^ f), (χ (x 2) : R) ^ j) * F (x 2)) +
        (χ (x 0) : R) ^ (2 + a) * F (labuteComm (x 0) (x 1)) +
        (∑ j ∈ range (2 + a), (χ (x 0) : R) ^ j) * F (x 0) := by
  rw [demushkinWordTwoEven_def]
  simp only [hF.map_mul, hF.map_pow, _root_.map_mul, _root_.map_pow, Units.val_mul,
    Units.val_pow_eq_pow_val, hF.map_list_range_prod_labuteComm, map_labuteComm,
    labuteComm_eq_one, Units.val_one]
  ring

/-- *A crossed homomorphism kills the $`q = 2`, {lean}`n` even word at the tabulated character
values.* For $`n \ge 4` and a tuple {lean}`x` with $`\chi(x(1)) \cdot (1 + a) = -1`,
$`\chi(x(3)) \cdot (1 - 2^f) = 1` and $`\chi(x(i)) = 1` for $`i \ne 1, 3` (the $`0`-based indices of
the tuple: $`\chi(x_2) = -(1 + a)^{-1}`, $`\chi(x_4) = (1 - 2^f)^{-1}` and $`\chi(x_i) = 1`
otherwise), the value of a crossed homomorphism {lean}`F` on
$`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)` is
$`(2 + a + \chi(x_2)^{-1} - 1) F (x_1) + (2^f + \chi(x_4)^{-1} - 1) F (x_3) = 0`. -/
theorem IsCrossedHom.map_demushkinWordTwoEven_eq_zero {a f n : ℕ} (hn : 4 ≤ n) {x : ℕ → H}
    (h₁ : (χ (x 1) : R) * (1 + a) = -1) (h₃ : (χ (x 3) : R) * (1 - 2 ^ f) = 1)
    (h : ∀ i, i ≠ 1 → i ≠ 3 → χ (x i) = 1) : F (demushkinWordTwoEven a f n x) = 0 := by
  have h0 := h 0 zero_ne_one (by omega)
  have h2 := h 2 (by omega) (by omega)
  -- `χ(x₂) F (x₁, x₂) = (1 - χ(x₂)) F x₁` and `χ(x₄) F (x₃, x₄) = (1 - χ(x₄)) F x₃`.
  have hc01 := hF.mul_mul_map_labuteComm (x 0) (x 1)
  rw [h0, Units.val_one, one_mul, sub_self, zero_mul, add_zero] at hc01
  have hc23 := hF.mul_mul_map_labuteComm (x 2) (x 3)
  rw [h2, Units.val_one, one_mul, sub_self, zero_mul, add_zero] at hc23
  rw [hF.map_demushkinWordTwoEven, h0, h2, Units.val_one, Finset.sum_eq_single 0 (fun i _ hi ↦
      hF.map_labuteComm_eq_zero_of_eq_one (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))
    fun h0' ↦ absurd (mem_range.2 (by omega)) h0']
  simp only [Nat.mul_zero, Nat.zero_add, one_pow, one_mul, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  refine (Units.mul_right_eq_zero (χ (x 3))).1 ((Units.mul_right_eq_zero (χ (x 1))).1 ?_)
  linear_combination (χ (x 1) : R) * hc23 + (χ (x 3) : R) * hc01 -
    (χ (x 1) : R) * F (x 2) * h₃ + (χ (x 3) : R) * F (x 0) * h₁

/-- The value of a crossed homomorphism on the rank-two $`q = 2` normal-form word
$`x_1^{2+a} (x_1, x_2)`. -/
theorem IsCrossedHom.map_demushkinWordTwoRankTwo (a : ℕ) (x : ℕ → H) :
    F (demushkinWordTwoRankTwo a x) =
      (χ (x 0) : R) ^ (2 + a) * F (labuteComm (x 0) (x 1)) +
        (∑ j ∈ range (2 + a), (χ (x 0) : R) ^ j) * F (x 0) := by
  rw [demushkinWordTwoRankTwo_def, hF.map_mul, hF.map_pow, _root_.map_pow,
    Units.val_pow_eq_pow_val]

end Words

/-! ### The partner step -/

namespace HasPrescriptionProperty

section Partner

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {rels : Set (freeProP p (Fin n))}
  {χ : presentedProP p (Fin n) rels →ₜ* ℤ_[p]ˣ}

/-- *The partner step.* If every crossed homomorphism with $`F (x_i) = \delta_{ij}` (for
$`t \le j < n`) killing the relators vanishes on the commutator factor $`(x_a, x_{a+1})`,
$`a \equiv s \bmod 2`, containing $`x_j`, then a character with the prescription property is trivial
at every $`x_i`, $`s \le i`, whose partner in its factor lies in that range. -/
theorem apply_presentedProPGen_eq_one_of_partner
    (hχ : HasPrescriptionProperty χ) (hrels : rels ⊆ proPFrattini p (freeProP p (Fin n)))
    {s t : ℕ} (hval : ∀ j, t ≤ j → j < n → ∀ F : freeProP p (Fin n) → ℤ_[p], Continuous F →
      IsCrossedHom (χ.comp (presentedProP.mk p rels)) F →
      (∀ i, F (freeProPGen p n i) = if i = j then 1 else 0) → (∀ r ∈ rels, F r = 0) →
      F (labuteComm (freeProPGen p n (2 * ((j - s) / 2) + s))
        (freeProPGen p n (2 * ((j - s) / 2) + s + 1))) = 0)
    {i : ℕ} (hsi : s ≤ i) (heven : Even (i - s) → t ≤ i + 1 ∧ i + 1 < n)
    (hodd : Odd (i - s) → t + 1 ≤ i ∧ i < n) :
    χ (presentedProPGen p n rels i) = 1 := by
  rw [← presentedProP.comp_mk_freeProPGen]
  rcases Nat.even_or_odd (i - s) with he | ho
  · obtain ⟨ht, hi⟩ := heven he
    obtain ⟨m, hm⟩ := he
    obtain ⟨F, hFc, hF, hFv, hFr⟩ :=
      hχ.exists_continuous_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels hi
    have hc := hval (i + 1) ht hi F hFc hF hFv hFr
    rw [(by omega : 2 * ((i + 1 - s) / 2) + s = i)] at hc
    exact hF.eq_one_of_map_labuteComm_eq_zero_right (by rw [hFv, ite_eq_right (by omega)])
      (by rw [hFv, ite_eq_left rfl]) hc
  · obtain ⟨ht, hi⟩ := hodd ho
    obtain ⟨m, hm⟩ := ho
    obtain ⟨F, hFc, hF, hFv, hFr⟩ :=
      hχ.exists_continuous_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels
        (by omega : i - 1 < n)
    have hc := hval (i - 1) (by omega) (by omega) F hFc hF hFv hFr
    rw [(by omega : 2 * ((i - 1 - s) / 2) + s = i - 1), (by omega : i - 1 + 1 = i)] at hc
    exact hF.eq_one_of_map_labuteComm_eq_zero_left (by rw [hFv, ite_eq_left rfl])
      (by rw [hFv, ite_eq_right (by omega)]) hc

end Partner

end HasPrescriptionProperty

/-! ### Crossed homomorphisms on the even dyadic word with a $`2`-adic exponent -/

section PadicWord

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H] (hH : IsProP 2 H) (α : ℤ_[2]) (q n : ℕ) (x : ℕ → H)

/-- The value of a crossed homomorphism on the word
$`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)`, with the $`2`-adic power
$`x_1^{2+\alpha}` kept as a single letter. -/
theorem IsCrossedHom.map_demushkinWordTwoEvenPadic {F' : Type*} [FunLike F' H ℤ_[2]ˣ]
    [MonoidHomClass F' H ℤ_[2]ˣ] {χ : F'} {F : H → ℤ_[2]} (hF : IsCrossedHom χ F) :
    F (demushkinWordTwoEvenPadic hH α q n x) =
      (χ (hH.padicPow (x 0) (2 + α)) : ℤ_[2]) * (χ (x 2) : ℤ_[2]) ^ q *
          ∑ i ∈ range (n / 2 - 1), F (labuteComm (x (2 * i + 2)) (x (2 * i + 3))) +
        (χ (hH.padicPow (x 0) (2 + α)) : ℤ_[2]) *
          ((∑ j ∈ range q, (χ (x 2) : ℤ_[2]) ^ j) * F (x 2)) +
        (χ (hH.padicPow (x 0) (2 + α)) : ℤ_[2]) * F (labuteComm (x 0) (x 1)) +
        F (hH.padicPow (x 0) (2 + α)) := by
  rw [demushkinWordTwoEvenPadic_def]
  simp only [hF.map_mul, hF.map_pow, _root_.map_mul, _root_.map_pow, Units.val_mul,
    Units.val_pow_eq_pow_val, hF.map_list_range_prod_labuteComm, map_labuteComm, labuteComm_eq_one,
    Units.val_one]
  ring

section DeltaValue

variable {hH α q n x}

/-- For {lean}`n` even and a continuous crossed homomorphism {lean}`F` with $`F (x_i) = \delta_{ij}`
for some $`3 \le j < n` (so $`x_j` is $`x_4` or a later generator) which kills the word
$`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)`, the value of {lean}`F` on the
commutator factor containing $`x_j` is $`0`. -/
theorem IsCrossedHom.map_labuteComm_eq_zero_of_map_demushkinWordTwoEvenPadic_eq_zero
    {χ : H →ₜ* ℤ_[2]ˣ} {F : H → ℤ_[2]} (hF : IsCrossedHom χ F) (hFc : Continuous F) (hn : Even n)
    {j : ℕ} (hj₃ : 3 ≤ j) (hj : j < n)
    (hFv : ∀ i, F (x i) = if i = j then 1 else 0)
    (hFr : F (demushkinWordTwoEvenPadic hH α q n x) = 0) :
    F (labuteComm (x (2 * ((j - 2) / 2) + 2)) (x (2 * ((j - 2) / 2) + 2 + 1))) = 0 := by
  have h0j : (0 : ℕ) ≠ j := by omega
  have h1j : (1 : ℕ) ≠ j := by omega
  have h2j : (2 : ℕ) ≠ j := by omega
  rw [hF.map_demushkinWordTwoEvenPadic,
    hF.sum_map_labuteComm_eq_of_forall_eq_ite (s := 2) (m := n / 2 - 1) (by omega)
      (by obtain ⟨k, hk⟩ := hn; omega) hFv,
    hF.map_labuteComm_eq_zero_of_eq_zero (x := x 0) (y := x 1)
      (by rw [hFv, ite_eq_right h0j]) (by rw [hFv, ite_eq_right h1j]),
    hF.map_padicPow_eq_zero_of_eq_zero hFc _ (by rw [hFv, ite_eq_right h0j])] at hFr
  simp only [hFv 2, ite_eq_right h2j, mul_zero, add_zero, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul] at hFr
  exact (Units.mul_right_eq_zero _).1 hFr

end DeltaValue

end PadicWord

/-! ### The $`q \ne 2` normal form -/

section NeTwo

variable {p : ℕ} [Fact p.Prime] (q n : ℕ)
  (χ : presentedProP p (Fin n) {demushkinWordNeTwo q n (freeProPGen p n)} →ₜ* ℤ_[p]ˣ)

/-- *The tabulated values give the prescription property, $`q \ne 2`* (Labute, Theorem 4,
existence). A continuous character of the pro-{lean}`p` group presented by
$`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)` with $`\chi(x_2) (1 - q) = 1` and
$`\chi(x_i) = 1` for $`i \ne 2` has the prescription property: on the relator, every crossed
homomorphism for $`\chi \circ mk` takes the value $`(q + \chi(x_2)^{-1} - 1) F(x_1) = 0`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordNeTwo_of_apply_eq
    (h₁ : (χ (presentedProPGen p n _ 1) : ℤ_[p]) * (1 - q) = 1)
    (h : ∀ i, i ≠ 1 → χ (presentedProPGen p n _ i) = 1) : HasPrescriptionProperty χ := by
  refine presentedProP.hasPrescriptionProperty_of_forall_isCrossedHom_eq_zero
    fun F hFc hF r hr ↦ ?_
  rw [Set.mem_singleton_iff.mp hr]
  rcases le_or_gt 2 n with hn | hn
  · exact hF.map_demushkinWordNeTwo_eq_zero hn
      (by rw [presentedProP.comp_mk_freeProPGen]; exact h₁)
      fun i hi ↦ by rw [presentedProP.comp_mk_freeProPGen]; exact h i hi
  · -- For `n ≤ 1` the generator `x₂` is `1`, so `1 - q = 1` forces `q = 0` and the word is `1`.
    have hq : q = 0 := by
      rw [← presentedProP.comp_mk_freeProPGen, freeProPGen_eq_one_of_le p (by omega : n ≤ 1),
        map_one, Units.val_one, one_mul, sub_eq_self] at h₁
      exact_mod_cast h₁
    subst hq
    rw [demushkinWordNeTwo_def, pow_zero, one_mul, Nat.div_eq_of_lt hn, List.range_zero,
      List.map_nil, List.prod_nil, hF.map_one]

/-- *The prescription property forces the tabulated values, $`q \ne 2`* (Labute, Theorem 4, the
forced computation on a derivation). For $`p \mid q` and $`n \ge 2` even, a continuous character of
the pro-{lean}`p` group presented by $`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)` has the
prescription property exactly when $`\chi(x_2) (1 - q) = 1` and $`\chi(x_i) = 1` for every
$`i \ne 2`. Evaluating the crossed homomorphism with values $`\delta_{ij}` on the generators on the
relator gives, for $`j \ge 3`, the vanishing of $`1 - \chi(x_k)` for the partner $`x_k` of $`x_j` in
the commutator part; for $`j = 2` the vanishing of $`\chi(x_1) - 1`; and for $`j = 1` the equation
$`q + \chi(x_2)^{-1} - 1 = 0`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordNeTwo_iff (hq : p ∣ q) (hn : Even n)
    (hn₁ : 1 < n) :
    HasPrescriptionProperty χ ↔
      (χ (presentedProPGen p n _ 1) : ℤ_[p]) * (1 - q) = 1 ∧
        ∀ i, i ≠ 1 → χ (presentedProPGen p n _ i) = 1 := by
  refine ⟨fun hχ ↦ ?_, fun h ↦
    hasPrescriptionProperty_presentedProP_demushkinWordNeTwo_of_apply_eq q n χ h.1 h.2⟩
  have hrels : ({demushkinWordNeTwo q n (freeProPGen p n)} : Set (freeProP p (Fin n))) ⊆
      proPFrattini p (freeProP p (Fin n)) :=
    Set.singleton_subset_iff.2 (demushkinWordNeTwo_mem_proPFrattini Fact.out hq n _)
  obtain ⟨k, hk⟩ := hn
  -- For the crossed homomorphism `F` with `F (x_i) = δ_{ij}`, only the commutator factor
  -- containing `x_j` contributes to the value on the relator.
  -- The value of `F` on the relator, for `F (x_i) = δ_{ij}` and `j ≠ 0`, is `χ(x₁)^q F (x_a, x_b)`
  -- for the commutator factor `(x_a, x_b)` containing `x_j`.
  have hval : ∀ j, 0 < j → j < n → ∀ F : freeProP p (Fin n) → ℤ_[p],
      IsCrossedHom (χ.comp (presentedProP.mk p _)) F →
      (∀ i, F (freeProPGen p n i) = if i = j then 1 else 0) →
      F (demushkinWordNeTwo q n (freeProPGen p n)) = 0 →
      F (labuteComm (freeProPGen p n (2 * (j / 2))) (freeProPGen p n (2 * (j / 2) + 1))) = 0 := by
    intro j hj₀ hj F hF hFv hFr
    have hsum := hF.sum_map_labuteComm_eq_of_forall_eq_ite (s := 0) (m := n / 2) (Nat.zero_le _)
      (by omega) hFv
    simp only [add_zero, Nat.sub_zero] at hsum
    rw [hF.map_demushkinWordNeTwo, hsum, hFv 0, ite_eq_right (by omega), mul_zero,
      add_zero, ← Units.val_pow_eq_pow_val] at hFr
    exact (Units.mul_right_eq_zero _).1 hFr
  -- The partner of `x_i`, `i ≠ 1`, in its commutator factor has `χ = 1`.
  have hpartner : ∀ i, i ≠ 1 → i < n → χ (presentedProPGen p n _ i) = 1 := fun i hi hin ↦
    hχ.apply_presentedProPGen_eq_one_of_partner hrels (s := 0) (t := 1)
      (fun j hj hjn F _ hF hFv hFr ↦ by
        simpa only [Nat.sub_zero, add_zero] using hval j hj hjn F hF hFv (hFr _ rfl))
      (Nat.zero_le i) (fun ⟨m, hm⟩ ↦ ⟨by omega, by omega⟩) fun ⟨m, hm⟩ ↦ ⟨by omega, hin⟩
  have hx0 := hpartner 0 zero_ne_one (by omega)
  refine ⟨?_, fun i hi ↦ ?_⟩
  · -- `j = 1`: `q + χ(x₂)⁻¹ - 1 = 0`.
    obtain ⟨F₀, hF₀, hF₀v, hF₀r⟩ :=
      hχ.exists_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels (by omega : 0 < n)
    have hr := hF₀r _ rfl
    have hsum := hF₀.sum_map_labuteComm_eq_of_forall_eq_ite (s := 0) (m := n / 2) (Nat.zero_le _)
      (by omega) hF₀v
    simp only [add_zero, Nat.sub_zero] at hsum
    rw [hF₀.map_demushkinWordNeTwo, hsum,
      presentedProP.comp_mk_freeProPGen, hx0, Units.val_one, one_pow, one_mul] at hr
    simp only [Nat.zero_div, Nat.mul_zero, Nat.zero_add, hF₀v, ite_eq_left, one_pow, sum_const,
      card_range, nsmul_eq_mul, mul_one] at hr
    have hc := hF₀.mul_mul_map_labuteComm (freeProPGen p n 0) (freeProPGen p n 1)
    rw [presentedProP.comp_mk_freeProPGen, presentedProP.comp_mk_freeProPGen, hx0, Units.val_one,
      one_mul, sub_self, zero_mul, add_zero, hF₀v, ite_eq_left rfl, mul_one] at hc
    linear_combination hc - (χ (presentedProPGen p n _ 1) : ℤ_[p]) * hr
  · by_cases hin : i < n
    · exact hpartner i hi hin
    · rw [presentedProPGen_eq_one_of_le p n _ (not_lt.1 hin), map_one]

/-- *The standard orientation of the $`q \ne 2` normal form has the prescription property*: for
$`1 < n`, the character with $`\chi(x_2) = u`, $`u(1 - q) = 1`, and $`\chi(x_i) = 1` otherwise. -/
theorem hasPrescriptionProperty_orientationNeTwo (hn₁ : 1 < n) (u : ℤ_[p]ˣ)
    (hu : u ∈ unitsPrincipal p 1) (hu' : (u : ℤ_[p]) * (1 - q) = 1) :
    HasPrescriptionProperty (orientationNeTwo q n u hu) :=
  hasPrescriptionProperty_presentedProP_demushkinWordNeTwo_of_apply_eq q n _
    (by rw [orientationNeTwo_presentedProPGen_one q n u hu hn₁]; exact hu')
    fun _ hi ↦ orientationNeTwo_presentedProPGen_of_ne q n u hu hi

/-- *Uniqueness of the canonical character of the $`q \ne 2` normal form*: for $`p \mid q` and
{lean}`n` even (for $`n = 0` the group is trivial), a character with the prescription property is
the orientation with marked value its value $`\chi(x_2)`. -/
theorem eq_orientationNeTwo_of_hasPrescriptionProperty (hq : p ∣ q) (hn : Even n)
    (hχ : HasPrescriptionProperty χ) :
    χ = orientationNeTwo q n (χ (presentedProPGen p n _ 1))
      ((presentedProP.isProP p _ _).mem_unitsPrincipal_one χ _) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · exact presentedProP.hom_ext_of fun i ↦ i.elim0
  have hn₁ : 1 < n := by obtain ⟨k, hk⟩ := hn; omega
  obtain ⟨-, h⟩ :=
    (hasPrescriptionProperty_presentedProP_demushkinWordNeTwo_iff q n χ hq hn hn₁).1 hχ
  refine presentedProP.hom_ext_of fun i ↦ ?_
  rw [orientationNeTwo_of, ← presentedProPGen_val]
  split_ifs with hi
  · rw [hi]
  · exact h i hi

/-- *The $`q \ne 2` normal form has exactly one character with the prescription property* (Labute,
Theorem 4, for the normal form $`x_1^q (x_1, x_2)(x_3, x_4) \cdots (x_{n-1}, x_n)` with $`p \mid q`
and {lean}`n` even; for $`n = 0` the group is trivial and its only character is the trivial one):
the standard orientation, which for $`n \ge 2` has $`\chi(x_2) = (1 - q)^{-1}` and $`\chi(x_i) = 1`
otherwise. -/
theorem existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordNeTwo (hq : p ∣ q)
    (hn : Even n) :
    ∃! χ : presentedProP p (Fin n) {demushkinWordNeTwo q n (freeProPGen p n)} →ₜ* ℤ_[p]ˣ,
      HasPrescriptionProperty χ := by
  obtain ⟨m, rfl⟩ := hq
  have hunit : IsUnit (1 - ((p * m : ℕ) : ℤ_[p])) := by
    rw [sub_eq_add_neg]
    exact PadicInt.isUnit_one_add_of_dvd (dvd_neg.mpr (Nat.cast_dvd_cast (dvd_mul_right p m)))
  have hu' : ((hunit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (1 - ((p * m : ℕ) : ℤ_[p])) = 1 :=
    hunit.val_inv_mul
  have hu : hunit.unit⁻¹ ∈ unitsPrincipal p 1 := by
    rw [mem_unitsPrincipal_iff, pow_one]
    refine ⟨(hunit.unit⁻¹ : ℤ_[p]ˣ) * m, ?_⟩
    push_cast at hu' ⊢
    linear_combination hu'
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · -- The group is trivial: the relator is `1`.
    refine ⟨orientationNeTwo _ 0 _ hu, ?_, fun χ _ ↦ presentedProP.hom_ext_of fun i ↦ i.elim0⟩
    refine presentedProP.hasPrescriptionProperty_of_forall_isCrossedHom_eq_zero
      fun F _ hF r hr ↦ ?_
    rw [Set.mem_singleton_iff.mp hr, demushkinWordNeTwo_zero,
      freeProPGen_eq_one_of_le p le_rfl, one_pow, hF.map_one]
  have hn₁ : 1 < n := by obtain ⟨k, hk⟩ := hn; omega
  refine ⟨orientationNeTwo _ n _ hu, hasPrescriptionProperty_orientationNeTwo _ n hn₁ _ hu hu',
    fun χ hχ ↦ ?_⟩
  obtain ⟨h₁, h⟩ := (hasPrescriptionProperty_presentedProP_demushkinWordNeTwo_iff _ n χ
    (dvd_mul_right p m) hn hn₁).1 hχ
  refine presentedProP.hom_ext_of fun i ↦ ?_
  rw [orientationNeTwo_of, ← presentedProPGen_val]
  split_ifs with hi
  · rw [hi]
    exact Units.val_inj.1 (by linear_combination ((hunit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * h₁ -
      (χ (presentedProPGen p n _ 1) : ℤ_[p]) * hu')
  · exact h i hi

end NeTwo

/-! ### The $`q = 2`, $`n` odd normal form -/

section TwoOdd

variable (f n : ℕ)
  (χ : presentedProP 2 (Fin n) {demushkinWordTwoOdd f n (freeProPGen 2 n)} →ₜ* ℤ_[2]ˣ)

/-- *The tabulated values give the prescription property, $`q = 2` and {lean}`n` odd* (Labute,
Theorem 4, existence). A continuous character of the pro-$`2` group presented by
$`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` with $`\chi(x_1) = -1`,
$`\chi(x_3) (1 - 2^f) = 1` and $`\chi(x_i) = 1` otherwise has the prescription property. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_of_apply_eq
    (h₀ : χ (presentedProPGen 2 n _ 0) = -1)
    (h₂ : (χ (presentedProPGen 2 n _ 2) : ℤ_[2]) * (1 - 2 ^ f) = 1)
    (h : ∀ i, i ≠ 0 → i ≠ 2 → χ (presentedProPGen 2 n _ i) = 1) : HasPrescriptionProperty χ := by
  refine presentedProP.hasPrescriptionProperty_of_forall_isCrossedHom_eq_zero
    fun F _ hF r hr ↦ ?_
  have h1 := h 1 one_ne_zero (by omega)
  rw [Set.mem_singleton_iff.mp hr, hF.map_demushkinWordTwoOdd, presentedProP.comp_mk_freeProPGen,
    presentedProP.comp_mk_freeProPGen, h₀, h1, Units.val_neg, Units.val_one,
    Finset.sum_eq_single 0 (fun i _ hi ↦
      hF.map_labuteComm_eq_zero_of_eq_one
        (by rw [presentedProP.comp_mk_freeProPGen]; exact h _ (by omega) (by omega))
        (by rw [presentedProP.comp_mk_freeProPGen]; exact h _ (by omega) (by omega))) fun h0' ↦ ?_]
  · -- The relator evaluates to `F (x₂, x₃) + 2^f F x₂`, and `χ(x₃) F (x₂, x₃) = (1 - χ(x₃)) F x₂`.
    have hc := hF.mul_mul_map_labuteComm (freeProPGen 2 n 1) (freeProPGen 2 n 2)
    rw [presentedProP.comp_mk_freeProPGen, presentedProP.comp_mk_freeProPGen, h1, Units.val_one,
      one_mul, sub_self, zero_mul, add_zero] at hc
    simp only [Nat.mul_zero, Nat.zero_add, neg_one_sq, one_pow, one_mul, mul_one, neg_add_cancel,
      zero_mul, add_zero, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine (Units.mul_right_eq_zero (χ (presentedProPGen 2 n _ 2))).1 ?_
    linear_combination hc - F (freeProPGen 2 n 1) * h₂
  · -- For `n ≤ 1` the generator `x₂` is `1`, and `(1, x₃) = 1`.
    rw [mem_range, not_lt, Nat.le_zero] at h0'
    rw [freeProPGen_eq_one_of_le 2 (by omega : n ≤ 2 * 0 + 1)]
    simp [labuteComm_def, hF.map_one]

/-- *The prescription property forces $`\chi(x_1) = -1` on the $`q = 2`, {lean}`n` odd normal form*,
for $`n \ge 1`, whenever the relator $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` lies in the
Frattini subgroup, as it does for $`f \ge 1` ({name}`TauCeti.demushkinWordTwoOdd_mem_proPFrattini`)
and at rank one for every {lean}`f`, where it reads $`x_1^2`: the crossed homomorphism with
$`F(x_1) = 1` and $`F(x_i) = 0` otherwise takes the value $`\chi(x_1) + 1` on the relator. This is
the one clause of the forced computation that survives at rank one. -/
theorem apply_presentedProPGen_zero_eq_neg_one_of_hasPrescriptionProperty_demushkinWordTwoOdd
    (hr : demushkinWordTwoOdd f n (freeProPGen 2 n) ∈ proPFrattini 2 (freeProP 2 (Fin n)))
    (hn : 0 < n) (hχ : HasPrescriptionProperty χ) : χ (presentedProPGen 2 n _ 0) = -1 := by
  have hrels : ({demushkinWordTwoOdd f n (freeProPGen 2 n)} : Set (freeProP 2 (Fin n))) ⊆
      proPFrattini 2 (freeProP 2 (Fin n)) :=
    Set.singleton_subset_iff.2 hr
  obtain ⟨F, hF, hFv, hFr⟩ := hχ.exists_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels hn
  have hr := hFr _ rfl
  rw [hF.map_demushkinWordTwoOdd, Finset.sum_eq_zero fun i _ ↦
    hF.map_labuteComm_eq_zero_of_eq_zero (by rw [hFv, ite_eq_right (by omega)])
      (by rw [hFv, ite_eq_right (by omega)])] at hr
  simp only [hFv 0, hFv 1, ite_eq_left, ite_eq_right one_ne_zero, mul_zero, add_zero, zero_add,
    mul_one] at hr
  rw [← presentedProP.comp_mk_freeProPGen]
  exact Units.val_inj.1 (by rw [Units.val_neg, Units.val_one]; linear_combination hr)

/-- *The prescription property forces the tabulated values, $`q = 2` and {lean}`n` odd* (Labute,
Theorem 4, the forced computation on a derivation). For $`f \ge 1` and $`n \ge 3` odd, a continuous
character of the pro-$`2` group presented by $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` has
the prescription property exactly when $`\chi(x_1) = -1`, $`\chi(x_3) (1 - 2^f) = 1` and
$`\chi(x_i) = 1` for every other $`i`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_iff (hf : 0 < f) (hn : Odd n)
    (hn₂ : 2 < n) :
    HasPrescriptionProperty χ ↔
      χ (presentedProPGen 2 n _ 0) = -1 ∧
        (χ (presentedProPGen 2 n _ 2) : ℤ_[2]) * (1 - 2 ^ f) = 1 ∧
        ∀ i, i ≠ 0 → i ≠ 2 → χ (presentedProPGen 2 n _ i) = 1 := by
  refine ⟨fun hχ ↦ ?_, fun h ↦
    hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_of_apply_eq f n χ h.1 h.2.1 h.2.2⟩
  have hrels : ({demushkinWordTwoOdd f n (freeProPGen 2 n)} : Set (freeProP 2 (Fin n))) ⊆
      proPFrattini 2 (freeProP 2 (Fin n)) :=
    Set.singleton_subset_iff.2 (demushkinWordTwoOdd_mem_proPFrattini hf n _)
  obtain ⟨k, hk⟩ := hn
  -- For `j ≥ 3` that factor `(x_a, x_b)` has `F (x_a, x_b) = 0`.
  have hval : ∀ j, 2 ≤ j → j < n → ∀ F : freeProP 2 (Fin n) → ℤ_[2],
      IsCrossedHom (χ.comp (presentedProP.mk 2 _)) F →
      (∀ i, F (freeProPGen 2 n i) = if i = j then 1 else 0) →
      F (demushkinWordTwoOdd f n (freeProPGen 2 n)) = 0 →
      F (labuteComm (freeProPGen 2 n (2 * ((j - 1) / 2) + 1))
        (freeProPGen 2 n (2 * ((j - 1) / 2) + 1 + 1))) = 0 := by
    intro j hj₂ hj F hF hFv hFr
    rw [hF.map_demushkinWordTwoOdd,
      hF.sum_map_labuteComm_eq_of_forall_eq_ite (s := 1) (m := n / 2) (by omega) (by omega)
        hFv] at hFr
    simp only [hFv 0, hFv 1, ite_eq_right (show (0 : ℕ) ≠ j by omega),
      ite_eq_right (show (1 : ℕ) ≠ j by omega), mul_zero, add_zero, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul] at hFr
    exact (Units.mul_right_eq_zero _).1 hFr
  -- `j = 1`: `χ(x₁) = -1`.
  have hx0 := apply_presentedProPGen_zero_eq_neg_one_of_hasPrescriptionProperty_demushkinWordTwoOdd
    f n χ (demushkinWordTwoOdd_mem_proPFrattini hf n _) (by omega) hχ
  -- The partner of `x_i`, `i ≠ 0, 2`, in its commutator factor has `χ = 1`.
  have hpartner : ∀ i, i ≠ 0 → i ≠ 2 → i < n → χ (presentedProPGen 2 n _ i) = 1 :=
    fun i hi₀ hi₂ hin ↦ hχ.apply_presentedProPGen_eq_one_of_partner hrels (s := 1) (t := 2)
      (fun j hj hjn F _ hF hFv hFr ↦ hval j hj hjn F hF hFv (hFr _ rfl)) (by omega)
      (fun ⟨m, hm⟩ ↦ ⟨by omega, by omega⟩) fun ⟨m, hm⟩ ↦ ⟨by omega, hin⟩
  have hx1 := hpartner 1 one_ne_zero (by omega) (by omega)
  refine ⟨hx0, ?_, fun i hi₀ hi₂ ↦ ?_⟩
  · -- `j = 2`: `2^f + χ(x₃)⁻¹ - 1 = 0`.
    obtain ⟨F, hF, hFv, hFr⟩ :=
      hχ.exists_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels (by omega : 1 < n)
    have hr := hFr _ rfl
    rw [hF.map_demushkinWordTwoOdd,
      hF.sum_map_labuteComm_eq_of_forall_eq_ite (s := 1) (m := n / 2) le_rfl (by omega) hFv,
      presentedProP.comp_mk_freeProPGen, presentedProP.comp_mk_freeProPGen, hx0, hx1] at hr
    simp only [Nat.sub_self, Nat.zero_div, Nat.zero_add, hFv 0, hFv 1, ite_eq_left,
      ite_eq_right zero_ne_one, Units.val_neg, Units.val_one, neg_one_sq, one_pow, one_mul,
      mul_one, mul_zero, add_zero, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat] at hr
    have hc := hF.mul_mul_map_labuteComm (freeProPGen 2 n 1) (freeProPGen 2 n 2)
    rw [presentedProP.comp_mk_freeProPGen, presentedProP.comp_mk_freeProPGen, hx1, Units.val_one,
      one_mul, sub_self, zero_mul, add_zero, hFv 1, ite_eq_left rfl, mul_one] at hc
    linear_combination hc - (χ (presentedProPGen 2 n _ 2) : ℤ_[2]) * hr
  · by_cases hin : i < n
    · exact hpartner i hi₀ hi₂ hin
    · rw [presentedProPGen_eq_one_of_le 2 n _ (not_lt.1 hin), map_one]

/-- *The standard orientation of the $`q = 2`, {lean}`n` odd normal form has the prescription
property*: for $`2 < n`, the character with $`\chi(x_1) = -1`, $`\chi(x_3) = u`, $`u (1 - 2^f) = 1`,
and $`\chi(x_i) = 1` otherwise. -/
theorem hasPrescriptionProperty_orientationTwoOdd (hn₂ : 2 < n) (u : ℤ_[2]ˣ)
    (hu : (u : ℤ_[2]) * (1 - 2 ^ f) = 1) : HasPrescriptionProperty (orientationTwoOdd f n u) :=
  hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_of_apply_eq f n _
    (orientationTwoOdd_presentedProPGen_zero f n u (by omega))
    (by rw [orientationTwoOdd_presentedProPGen_two f n u hn₂]; exact hu)
    fun _ hi₀ hi₂ ↦ orientationTwoOdd_presentedProPGen_of_ne f n u hi₀ hi₂

/-- *The prescription property in rank one* (Labute, Remark 2 (iii)). On one generator the $`q = 2`,
$`n` odd word $`x_1^2 x_2^{2^f}` reads $`x_1^2` for every level {lean}`f`, the presented group is
$`\mathbb{Z}/2`, and a continuous character has the prescription property exactly when
$`\chi(x_1) = -1`: on the relator $`x_1^2` every crossed homomorphism takes the value
$`(\chi(x_1) + 1) F(x_1)`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_one_iff
    (χ : presentedProP 2 (Fin 1) {demushkinWordTwoOdd f 1 (freeProPGen 2 1)} →ₜ* ℤ_[2]ˣ) :
    HasPrescriptionProperty χ ↔ χ (presentedProPGen 2 1 _ 0) = -1 := by
  have hmem : demushkinWordTwoOdd f 1 (freeProPGen 2 1) ∈ proPFrattini 2 (freeProP 2 (Fin 1)) := by
    rw [demushkinWordTwoOdd_one f _ (freeProPGen_eq_one_of_le 2 le_rfl)]
    exact pow_mem_proPFrattini _
  refine ⟨apply_presentedProPGen_zero_eq_neg_one_of_hasPrescriptionProperty_demushkinWordTwoOdd
    f 1 χ hmem one_pos, fun h₀ ↦ ?_⟩
  refine presentedProP.hasPrescriptionProperty_of_forall_isCrossedHom_eq_zero
    fun F _ hF r hr ↦ ?_
  rw [Set.mem_singleton_iff.mp hr, hF.map_demushkinWordTwoOdd, presentedProP.comp_mk_freeProPGen,
    h₀, freeProPGen_eq_one_of_le 2 le_rfl, hF.map_one, map_one]
  simp

/-- *$`\mathbb{Z}/2`, presented on one generator by $`x_1^2`, has exactly one character with the
prescription property*, the sign character $`\chi(x_1) = -1`, for every level {lean}`f`. -/
theorem existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_one :
    ∃! χ : presentedProP 2 (Fin 1) {demushkinWordTwoOdd f 1 (freeProPGen 2 1)} →ₜ* ℤ_[2]ˣ,
      HasPrescriptionProperty χ := by
  refine ⟨orientationTwoOdd f 1 1,
    (hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_one_iff f _).2
      (orientationTwoOdd_presentedProPGen_zero f 1 1 one_pos), fun χ hχ ↦ ?_⟩
  refine presentedProP.hom_ext_of fun i ↦ ?_
  obtain rfl := Subsingleton.elim i 0
  rw [← presentedProPGen_val, Fin.val_zero,
    (hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_one_iff f χ).1 hχ,
    orientationTwoOdd_presentedProPGen_zero f 1 1 one_pos]

/-- *Uniqueness of the canonical character of the $`q = 2`, {lean}`n` odd normal form*: for
$`f \ge 1` and {lean}`n` odd (for $`n = 1` the group is $`\mathbb{Z}/2`), a character with the
prescription property is the orientation with marked value its value $`\chi(x_3)`. -/
theorem eq_orientationTwoOdd_of_hasPrescriptionProperty (hf : 0 < f) (hn : Odd n)
    (hχ : HasPrescriptionProperty χ) :
    χ = orientationTwoOdd f n (χ (presentedProPGen 2 n _ 2)) := by
  by_cases hn₂ : 2 < n
  swap
  · obtain rfl : n = 1 := by obtain ⟨k, hk⟩ := hn; omega
    exact (existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_one
      (f := f)).unique hχ ((hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_one_iff f _).2
        (orientationTwoOdd_presentedProPGen_zero f 1 _ one_pos))
  obtain ⟨h₀, -, h⟩ :=
    (hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_iff f n χ hf hn hn₂).1 hχ
  refine presentedProP.hom_ext_of fun i ↦ ?_
  rw [orientationTwoOdd_of, ← presentedProPGen_val]
  split_ifs with hi₀ hi₂
  · rw [hi₀]
    exact h₀
  · rw [hi₂]
  · exact h i hi₀ hi₂

/-- *The $`q = 2`, {lean}`n` odd normal form has exactly one character with the prescription
property* (Labute, Theorem 4, for the normal form
$`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` with $`f \ge 1` and $`n \ge 3` odd): the
standard orientation, with $`\chi(x_1) = -1`, $`\chi(x_3) = (1 - 2^f)^{-1}` and $`\chi(x_i) = 1`
otherwise. -/
theorem existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd (hf : 0 < f)
    (hn : Odd n) (hn₂ : 2 < n) :
    ∃! χ : presentedProP 2 (Fin n) {demushkinWordTwoOdd f n (freeProPGen 2 n)} →ₜ* ℤ_[2]ˣ,
      HasPrescriptionProperty χ := by
  obtain ⟨u, hu⟩ := exists_val_mul_one_sub_pow_eq_one 2 hf
  have hu' : (u : ℤ_[2]) * (1 - 2 ^ f) = 1 := by exact_mod_cast hu
  refine ⟨orientationTwoOdd f n u, hasPrescriptionProperty_orientationTwoOdd f n hn₂ u hu',
    fun χ hχ ↦ ?_⟩
  obtain ⟨h₀, h₂, h⟩ :=
    (hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_iff f n χ hf hn hn₂).1 hχ
  refine presentedProP.hom_ext_of fun i ↦ ?_
  rw [orientationTwoOdd_of, ← presentedProPGen_val]
  split_ifs with hi₀ hi₂
  · rw [hi₀]
    exact h₀
  · rw [hi₂]
    exact Units.val_inj.1 (by linear_combination (u : ℤ_[2]) * h₂ -
      (χ (presentedProPGen 2 n _ 2) : ℤ_[2]) * hu')
  · exact h i hi₀ hi₂

end TwoOdd

/-! ### The $`q = 2`, $`n` odd normal form at level $`f = \infty` -/

section TwoOddTop

variable (n : ℕ)
  (χ : presentedProP 2 (Fin n) {demushkinWordTwoOddTop n (freeProPGen 2 n)} →ₜ* ℤ_[2]ˣ)

/-- *The tabulated values give the prescription property, $`q = 2` and {lean}`n` odd, at level
$`f = \infty`* (Labute, Theorem 4, existence). A continuous character of the pro-$`2` group
presented by $`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)` with $`\chi(x_1) = -1` and $`\chi(x_i) = 1`
otherwise has the prescription property: on the relator, every crossed homomorphism for
$`\chi \circ mk` takes the value $`(\chi(x_1) + 1) F(x_1) = 0`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoOddTop_of_apply_eq
    (h₀ : χ (presentedProPGen 2 n _ 0) = -1)
    (h : ∀ i, i ≠ 0 → χ (presentedProPGen 2 n _ i) = 1) : HasPrescriptionProperty χ := by
  refine presentedProP.hasPrescriptionProperty_of_forall_isCrossedHom_eq_zero
    fun F _ hF r hr ↦ ?_
  rw [Set.mem_singleton_iff.mp hr, hF.map_demushkinWordTwoOddTop,
    presentedProP.comp_mk_freeProPGen, h₀, Finset.sum_eq_zero fun i _ ↦
      hF.map_labuteComm_eq_zero_of_eq_one
        (by rw [presentedProP.comp_mk_freeProPGen]; exact h _ (by omega))
        (by rw [presentedProP.comp_mk_freeProPGen]; exact h _ (by omega))]
  simp

/-- *The prescription property forces $`\chi(x_1) = -1` on the $`q = 2`, {lean}`n` odd normal form
at level $`f = \infty`*, for $`n \ge 1`: the crossed homomorphism with $`F(x_1) = 1` and
$`F(x_i) = 0` otherwise takes the value $`\chi(x_1) + 1` on the relator
$`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)`. -/
theorem apply_presentedProPGen_zero_eq_neg_one_of_hasPrescriptionProperty_demushkinWordTwoOddTop
    (hn : 0 < n) (hχ : HasPrescriptionProperty χ) : χ (presentedProPGen 2 n _ 0) = -1 := by
  have hrels : ({demushkinWordTwoOddTop n (freeProPGen 2 n)} : Set (freeProP 2 (Fin n))) ⊆
      proPFrattini 2 (freeProP 2 (Fin n)) :=
    Set.singleton_subset_iff.2 (demushkinWordTwoOddTop_mem_proPFrattini n _)
  obtain ⟨F, hF, hFv, hFr⟩ := hχ.exists_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels hn
  have hr := hFr _ rfl
  rw [hF.map_demushkinWordTwoOddTop, Finset.sum_eq_zero fun i _ ↦
    hF.map_labuteComm_eq_zero_of_eq_zero (by rw [hFv, ite_eq_right (by omega)])
      (by rw [hFv, ite_eq_right (by omega)])] at hr
  simp only [hFv 0, ite_eq_left, mul_zero, zero_add, mul_one] at hr
  rw [← presentedProP.comp_mk_freeProPGen]
  exact Units.val_inj.1 (by rw [Units.val_neg, Units.val_one]; linear_combination hr)

/-- *The prescription property forces the tabulated values, $`q = 2` and {lean}`n` odd, at level
$`f = \infty`* (Labute, Theorem 4, the forced computation on a derivation). For {lean}`n` odd, a
continuous character of the pro-$`2` group presented by $`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)`
has the prescription property exactly when $`\chi(x_1) = -1` and $`\chi(x_i) = 1` for every other
$`i`. At $`n = 1` this is the rank-one statement for $`\mathbb{Z}/2`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoOddTop_iff (hn : Odd n) :
    HasPrescriptionProperty χ ↔
      χ (presentedProPGen 2 n _ 0) = -1 ∧ ∀ i, i ≠ 0 → χ (presentedProPGen 2 n _ i) = 1 := by
  refine ⟨fun hχ ↦ ?_, fun h ↦
    hasPrescriptionProperty_presentedProP_demushkinWordTwoOddTop_of_apply_eq n χ h.1 h.2⟩
  have hrels : ({demushkinWordTwoOddTop n (freeProPGen 2 n)} : Set (freeProP 2 (Fin n))) ⊆
      proPFrattini 2 (freeProP 2 (Fin n)) :=
    Set.singleton_subset_iff.2 (demushkinWordTwoOddTop_mem_proPFrattini n _)
  obtain ⟨k, hk⟩ := hn
  -- For the crossed homomorphism `F` with `F (x_i) = δ_{ij}`, `j ≥ 1`, only the commutator factor
  -- `(x_a, x_b)` containing `x_j` contributes to the value `χ(x₁)² F (x_a, x_b)` on the relator,
  -- so `F (x_a, x_b) = 0`.
  have hval : ∀ j, 0 < j → j < n → ∀ F : freeProP 2 (Fin n) → ℤ_[2],
      IsCrossedHom (χ.comp (presentedProP.mk 2 _)) F →
      (∀ i, F (freeProPGen 2 n i) = if i = j then 1 else 0) →
      F (demushkinWordTwoOddTop n (freeProPGen 2 n)) = 0 →
      F (labuteComm (freeProPGen 2 n (2 * ((j - 1) / 2) + 1))
        (freeProPGen 2 n (2 * ((j - 1) / 2) + 1 + 1))) = 0 := by
    intro j hj₀ hj F hF hFv hFr
    rw [hF.map_demushkinWordTwoOddTop,
      hF.sum_map_labuteComm_eq_of_forall_eq_ite (s := 1) (m := n / 2) hj₀ (by omega) hFv, hFv 0,
      ite_eq_right (by omega), mul_zero, add_zero, ← Units.val_pow_eq_pow_val] at hFr
    exact (Units.mul_right_eq_zero _).1 hFr
  refine ⟨apply_presentedProPGen_zero_eq_neg_one_of_hasPrescriptionProperty_demushkinWordTwoOddTop
    n χ (by omega) hχ, fun i hi₀ ↦ ?_⟩
  by_cases hin : i < n
  · exact hχ.apply_presentedProPGen_eq_one_of_partner hrels (s := 1) (t := 1)
      (fun j hj hjn F _ hF hFv hFr ↦ hval j hj hjn F hF hFv (hFr _ rfl)) (by omega)
      (fun ⟨m, hm⟩ ↦ ⟨by omega, by omega⟩) fun ⟨m, hm⟩ ↦ ⟨by omega, hin⟩
  · rw [presentedProPGen_eq_one_of_le 2 n _ (not_lt.1 hin), map_one]

/-- *The standard orientation of the $`q = 2`, {lean}`n` odd normal form at level $`f = \infty` has
the prescription property*; for $`n = 0` the group is trivial. -/
theorem hasPrescriptionProperty_orientationTwoOddTop :
    HasPrescriptionProperty (orientationTwoOddTop n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine presentedProP.hasPrescriptionProperty_of_forall_isCrossedHom_eq_zero
      fun F _ hF r hr ↦ ?_
    rw [Set.mem_singleton_iff.mp hr,
      demushkinWordTwoOddTop_zero, freeProPGen_eq_one_of_le 2 le_rfl, one_pow, hF.map_one]
  · exact hasPrescriptionProperty_presentedProP_demushkinWordTwoOddTop_of_apply_eq n _
      (orientationTwoOddTop_presentedProPGen_zero n hn)
      fun _ hi₀ ↦ orientationTwoOddTop_presentedProPGen_of_ne n hi₀

/-- *Uniqueness of the canonical character of the $`q = 2`, {lean}`n` odd normal form at level
$`f = \infty`*: for {lean}`n` odd, a character with the prescription property is the standard
orientation. -/
theorem eq_orientationTwoOddTop_of_hasPrescriptionProperty (hn : Odd n)
    (hχ : HasPrescriptionProperty χ) : χ = orientationTwoOddTop n := by
  obtain ⟨h₀, h⟩ :=
    (hasPrescriptionProperty_presentedProP_demushkinWordTwoOddTop_iff n χ hn).1 hχ
  refine presentedProP.hom_ext_of fun i ↦ ?_
  rw [orientationTwoOddTop_of, ← presentedProPGen_val]
  split_ifs with hi₀
  · rw [hi₀]
    exact h₀
  · exact h i hi₀

/-- *The $`q = 2`, {lean}`n` odd normal form at level $`f = \infty` has exactly one character with
the prescription property* (Labute, Theorem 4, for the normal form
$`x_1^2 (x_2, x_3) \cdots (x_{n-1}, x_n)` with {lean}`n` odd): the standard orientation, with
$`\chi(x_1) = -1` and $`\chi(x_i) = 1` otherwise. -/
theorem existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoOddTop (hn : Odd n) :
    ∃! χ : presentedProP 2 (Fin n) {demushkinWordTwoOddTop n (freeProPGen 2 n)} →ₜ* ℤ_[2]ˣ,
      HasPrescriptionProperty χ :=
  ⟨orientationTwoOddTop n, hasPrescriptionProperty_orientationTwoOddTop n,
    fun χ hχ ↦ eq_orientationTwoOddTop_of_hasPrescriptionProperty n χ hn hχ⟩

end TwoOddTop

/-! ### The $`q = 2`, $`n` even normal form with a $`2`-adic exponent -/

section TwoEvenPadic

variable {n : ℕ} (α : ℤ_[2]) (q : ℕ)
  (χ : presentedProP 2 (Fin n)
    {demushkinWordTwoEvenPadic (isProP_freeProP 2 (Fin n)) α q n (freeProPGen 2 n)} →ₜ* ℤ_[2]ˣ)

/-- *The tabulated values give the prescription property* (Labute, Theorem 4, existence). A
continuous character of the pro-$`2` group presented by
$`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)` with
$`\chi(x_2) (1 + \alpha) = -1`, with $`\chi(x_4) (1 - q) = 1` when the factor $`x_3^q` is present
($`2 < n`), and with $`\chi(x_i) = 1` otherwise has the prescription property. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoEvenPadic_of_apply_eq
    (h₁ : (χ (presentedProPGen 2 n _ 1) : ℤ_[2]) * (1 + α) = -1)
    (h₃ : 2 < n → (χ (presentedProPGen 2 n _ 3) : ℤ_[2]) * (1 - q) = 1)
    (h : ∀ i, i ≠ 1 → i ≠ 3 → χ (presentedProPGen 2 n _ i) = 1) : HasPrescriptionProperty χ := by
  refine presentedProP.hasPrescriptionProperty_of_forall_isCrossedHom_eq_zero
    fun F hFc hF r hr ↦ ?_
  rw [Set.mem_singleton_iff.mp hr]
  have h0 : (χ.comp (presentedProP.mk 2 _)) (freeProPGen 2 n 0) = 1 := by
    rw [presentedProP.comp_mk_freeProPGen]
    exact h 0 zero_ne_one (by omega)
  have h2 : (χ.comp (presentedProP.mk 2 _)) (freeProPGen 2 n 2) = 1 := by
    rw [presentedProP.comp_mk_freeProPGen]
    exact h 2 (by omega) (by omega)
  -- The character is trivial on `x₁^{2+α}`, and `F (x₁^{2+α}) = (2 + α) F (x₁)`.
  have hχpp := (isProP_freeProP 2 (Fin n)).map_padicPow_eq_one_of_eq_one
    (χ.comp (presentedProP.mk 2 _)) h0 (2 + α)
  have hpp := hF.map_padicPow_of_eq_one hFc (isProP_freeProP 2 (Fin n)) h0 (2 + α)
  -- `χ(x₂) F (x₁, x₂) = (1 - χ(x₂)) F x₁`.
  have hc01 := hF.mul_mul_map_labuteComm (freeProPGen 2 n 0) (freeProPGen 2 n 1)
  rw [h0, Units.val_one, one_mul, sub_self, zero_mul, add_zero] at hc01
  rw [hF.map_demushkinWordTwoEvenPadic, hχpp, hpp, h2, Units.val_one, one_pow, one_mul,
    one_mul, one_mul]
  rcases le_or_gt 4 n with hn | hn
  · -- `χ(x₄) F (x₃, x₄) = (1 - χ(x₄)) F x₃`, and the other commutator factors are killed.
    have hc23 := hF.mul_mul_map_labuteComm (freeProPGen 2 n 2) (freeProPGen 2 n 3)
    rw [h2, Units.val_one, one_mul, sub_self, zero_mul, add_zero] at hc23
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ hF.map_labuteComm_eq_zero_of_eq_one
        (by rw [presentedProP.comp_mk_freeProPGen]; exact h _ (by omega) (by omega))
        (by rw [presentedProP.comp_mk_freeProPGen]; exact h _ (by omega) (by omega)))
      fun h0' ↦ absurd (mem_range.2 (by omega)) h0']
    simp only [Nat.mul_zero, Nat.zero_add, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [presentedProP.comp_mk_freeProPGen] at hc01 hc23
    refine (Units.mul_right_eq_zero (χ (presentedProPGen 2 n _ 3))).1
      ((Units.mul_right_eq_zero (χ (presentedProPGen 2 n _ 1))).1 ?_)
    linear_combination (χ (presentedProPGen 2 n _ 1) : ℤ_[2]) * hc23 +
      (χ (presentedProPGen 2 n _ 3) : ℤ_[2]) * hc01 -
      (χ (presentedProPGen 2 n _ 1) : ℤ_[2]) * F (freeProPGen 2 n 2) * h₃ (by omega) +
      (χ (presentedProPGen 2 n _ 3) : ℤ_[2]) * F (freeProPGen 2 n 0) * h₁
  · -- For `n ≤ 3` the word is `x₁^{2+α} (x₁, x₂) x₃^q`, and the factor `x₃^q` contributes nothing:
    -- at `n = 3` the generator `x₄` is `1`, so the clause `χ(x₄)(1 - q) = 1` forces `q = 0`, and
    -- for `n ≤ 2` the generator `x₃` is `1`.
    have hterm : (∑ j ∈ range q, (1 : ℤ_[2]) ^ j) * F (freeProPGen 2 n 2) = 0 := by
      rcases le_or_gt 3 n with hn₃ | hn₃
      · have hq : q = 0 := by
          have h₃' := h₃ (by omega)
          rw [presentedProPGen_eq_one_of_le 2 n _ (by omega), map_one, Units.val_one, one_mul,
            sub_eq_self] at h₃'
          exact_mod_cast h₃'
        rw [hq, sum_range_zero, zero_mul]
      · rw [freeProPGen_eq_one_of_le 2 (by omega), hF.map_one, mul_zero]
    rw [presentedProP.comp_mk_freeProPGen] at hc01
    rw [(by omega : n / 2 - 1 = 0), sum_range_zero, zero_add, hterm, zero_add, one_mul]
    refine (Units.mul_right_eq_zero (χ (presentedProPGen 2 n _ 1))).1 ?_
    linear_combination hc01 + F (freeProPGen 2 n 0) * h₁

/-- *The prescription property forces $`\chi(x_1) = 1`* (Labute, Theorem 4, the forced computation
on a derivation) for $`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)`,
$`n \ge 2`. -/
theorem apply_presentedProPGen_zero_eq_one_of_hasPrescriptionProperty_demushkinWordTwoEvenPadic
    (hχ : HasPrescriptionProperty χ)
    (hrels : ({demushkinWordTwoEvenPadic (isProP_freeProP 2 (Fin n)) α q n (freeProPGen 2 n)} :
      Set (freeProP 2 (Fin n))) ⊆ proPFrattini 2 (freeProP 2 (Fin n))) (hn₁ : 1 < n) :
    χ (presentedProPGen 2 n _ 0) = 1 := by
  obtain ⟨F, hFc, hF, hFv, hFr⟩ :=
    hχ.exists_continuous_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels hn₁
  have hr := hFr _ rfl
  rw [hF.map_demushkinWordTwoEvenPadic,
    hF.sum_map_labuteComm_eq_zero_of_forall_eq_ite (s := 2) (m := n / 2 - 1) one_lt_two hFv,
    hF.map_padicPow_eq_zero_of_eq_zero hFc _ (by rw [hFv, ite_eq_right zero_ne_one])] at hr
  simp only [hFv 2, ite_eq_right (by omega : (2 : ℕ) ≠ 1), mul_zero, add_zero, zero_add] at hr
  rw [← presentedProP.comp_mk_freeProPGen]
  exact hF.eq_one_of_map_labuteComm_eq_zero_right (by rw [hFv, ite_eq_right zero_ne_one])
    (by rw [hFv, ite_eq_left rfl]) ((Units.mul_right_eq_zero _).1 hr)

/-- *The prescription property forces $`\chi(x_2) (1 + \alpha) = -1`* (Labute, Theorem 4, the forced
computation on a derivation) for $`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)`
once $`\chi(x_1) = 1`. -/
theorem
    apply_presentedProPGen_one_mul_eq_neg_one_of_hasPrescriptionProperty_demushkinWordTwoEvenPadic
    (hχ : HasPrescriptionProperty χ)
    (hrels : ({demushkinWordTwoEvenPadic (isProP_freeProP 2 (Fin n)) α q n (freeProPGen 2 n)} :
      Set (freeProP 2 (Fin n))) ⊆ proPFrattini 2 (freeProP 2 (Fin n))) (hn₀ : 0 < n)
    (hx0 : χ (presentedProPGen 2 n _ 0) = 1) :
    (χ (presentedProPGen 2 n _ 1) : ℤ_[2]) * (1 + α) = -1 := by
  have hx0' : (χ.comp (presentedProP.mk 2 _)) (freeProPGen 2 n 0) = 1 := by
    rw [presentedProP.comp_mk_freeProPGen]
    exact hx0
  obtain ⟨F, hFc, hF, hFv, hFr⟩ :=
    hχ.exists_continuous_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels hn₀
  have hr := hFr _ rfl
  have hχpp := (isProP_freeProP 2 (Fin n)).map_padicPow_eq_one_of_eq_one
    (χ.comp (presentedProP.mk 2 _)) hx0' (2 + α)
  rw [hF.map_demushkinWordTwoEvenPadic,
    hF.sum_map_labuteComm_eq_zero_of_forall_eq_ite (s := 2) (m := n / 2 - 1) two_pos hFv, hχpp,
    hF.map_padicPow_of_eq_one hFc _ hx0', Units.val_one] at hr
  simp only [hFv 0, hFv 2, ite_eq_left, ite_eq_right (by omega : (2 : ℕ) ≠ 0), one_mul, mul_one,
    mul_zero, zero_add, add_zero] at hr
  have hc := hF.mul_mul_map_labuteComm (freeProPGen 2 n 0) (freeProPGen 2 n 1)
  rw [presentedProP.comp_mk_freeProPGen, presentedProP.comp_mk_freeProPGen, hx0, Units.val_one,
    one_mul, sub_self, zero_mul, add_zero, hFv 0, ite_eq_left rfl, mul_one] at hc
  linear_combination (χ (presentedProPGen 2 n _ 1) : ℤ_[2]) * hr - hc

/-- *The prescription property forces $`\chi(x_4) (1 - q) = 1`* (Labute, Theorem 4, the forced
computation on a derivation) for
$`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)`, $`n > 2` even, once
$`\chi(x_3) = 1`. -/
theorem apply_presentedProPGen_three_mul_eq_one_of_hasPrescriptionProperty_demushkinWordTwoEvenPadic
    (hχ : HasPrescriptionProperty χ)
    (hrels : ({demushkinWordTwoEvenPadic (isProP_freeProP 2 (Fin n)) α q n (freeProPGen 2 n)} :
      Set (freeProP 2 (Fin n))) ⊆ proPFrattini 2 (freeProP 2 (Fin n))) (hn : Even n) (hn₂ : 2 < n)
    (hx2 : χ (presentedProPGen 2 n _ 2) = 1) :
    (χ (presentedProPGen 2 n _ 3) : ℤ_[2]) * (1 - q) = 1 := by
  obtain ⟨F, hFc, hF, hFv, hFr⟩ :=
    hχ.exists_continuous_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels hn₂
  have hr := hFr _ rfl
  rw [hF.map_demushkinWordTwoEvenPadic,
    hF.sum_map_labuteComm_eq_of_forall_eq_ite (s := 2) (m := n / 2 - 1) le_rfl
      (by obtain ⟨k, hk⟩ := hn; omega) hFv,
    hF.map_labuteComm_eq_zero_of_eq_zero (x := freeProPGen 2 n 0) (y := freeProPGen 2 n 1)
      (by rw [hFv, ite_eq_right (by omega)]) (by rw [hFv, ite_eq_right (by omega)]),
    hF.map_padicPow_eq_zero_of_eq_zero hFc _ (by rw [hFv, ite_eq_right (by omega)]),
    presentedProP.comp_mk_freeProPGen, hx2, Units.val_one] at hr
  simp only [Nat.sub_self, Nat.zero_div, Nat.zero_add, hFv 2, ite_eq_left, one_pow, mul_one,
    mul_zero, add_zero, sum_const, card_range, nsmul_eq_mul, ← mul_add] at hr
  replace hr := (Units.mul_right_eq_zero _).1 hr
  have hc := hF.mul_mul_map_labuteComm (freeProPGen 2 n 2) (freeProPGen 2 n 3)
  rw [presentedProP.comp_mk_freeProPGen, presentedProP.comp_mk_freeProPGen, hx2,
    Units.val_one, one_mul, sub_self, zero_mul, add_zero, hFv 2, ite_eq_left rfl, mul_one] at hc
  linear_combination hc - (χ (presentedProPGen 2 n _ 3) : ℤ_[2]) * hr

/-- *The prescription property forces the tabulated values* (Labute, Theorem 4). For {lean}`α` even,
$`n \ge 2` even and {lean}`q` even whenever the factor $`x_3^q` is present ($`2 < n`), a continuous
character of the pro-$`2` group presented by
$`x_1^{2+\alpha} (x_1, x_2) x_3^q (x_3, x_4) \cdots (x_{n-1}, x_n)` has the prescription property
exactly when $`\chi(x_2) (1 + \alpha) = -1`, $`\chi(x_4) (1 - q) = 1` when the factor $`x_3^q` is
present, and $`\chi(x_i) = 1` for every other $`i`. At $`n = 2` the relator is
$`x_1^{2+\alpha} (x_1, x_2)` whatever {lean}`q` is, and the conditions read
$`\chi(x_2) (1 + \alpha) = -1` and $`\chi(x_1) = 1`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoEvenPadic_iff (hα : 2 ∣ α)
    (hq : 2 < n → 2 ∣ q) (hn : Even n) (hn₁ : 1 < n) :
    HasPrescriptionProperty χ ↔
      (χ (presentedProPGen 2 n _ 1) : ℤ_[2]) * (1 + α) = -1 ∧
        (2 < n → (χ (presentedProPGen 2 n _ 3) : ℤ_[2]) * (1 - q) = 1) ∧
        ∀ i, i ≠ 1 → i ≠ 3 → χ (presentedProPGen 2 n _ i) = 1 := by
  refine ⟨fun hχ ↦ ?_, fun h ↦
    hasPrescriptionProperty_presentedProP_demushkinWordTwoEvenPadic_of_apply_eq α q χ h.1 h.2.1
      h.2.2⟩
  have hrels := demushkinWordTwoEvenPadic_singleton_subset_proPFrattini α q hα hq hn₁
  have ⟨k, hk⟩ := hn
  have hx0 :=
    apply_presentedProPGen_zero_eq_one_of_hasPrescriptionProperty_demushkinWordTwoEvenPadic α q χ
      hχ hrels hn₁
  -- The partner of `x_i`, `i ≥ 2`, `i ≠ 3`, in its commutator factor has `χ = 1`.
  have hpartner : ∀ i, 2 ≤ i → i ≠ 3 → i < n → χ (presentedProPGen 2 n _ i) = 1 :=
    fun i hi₂ hi₃ hin ↦ hχ.apply_presentedProPGen_eq_one_of_partner hrels (s := 2) (t := 3)
      (fun j hj hjn F hFc hF hFv hFr ↦
        hF.map_labuteComm_eq_zero_of_map_demushkinWordTwoEvenPadic_eq_zero hFc hn hj hjn hFv
          (hFr _ rfl)) hi₂ (fun ⟨m, hm⟩ ↦ ⟨by omega, by omega⟩) fun ⟨m, hm⟩ ↦ ⟨by omega, hin⟩
  -- At `n = 2` the generator `x₃` is `1`.
  have hx2 : χ (presentedProPGen 2 n _ 2) = 1 := by
    rcases le_or_gt 4 n with hn₄ | hn₄
    · exact hpartner 2 le_rfl (by omega) (by omega)
    · rw [presentedProPGen_eq_one_of_le 2 n _ (by omega), map_one]
  refine ⟨
    apply_presentedProPGen_one_mul_eq_neg_one_of_hasPrescriptionProperty_demushkinWordTwoEvenPadic
      α q χ hχ hrels (by omega) hx0, fun hn₂ ↦
    apply_presentedProPGen_three_mul_eq_one_of_hasPrescriptionProperty_demushkinWordTwoEvenPadic
      α q χ hχ hrels hn hn₂ hx2, fun i hi₁ hi₃ ↦ ?_⟩
  by_cases hin : i < n
  · rcases Nat.lt_or_ge i 2 with h2 | h2
    · obtain rfl : i = 0 := by omega
      exact hx0
    exact hpartner i h2 hi₃ hin
  · rw [presentedProPGen_eq_one_of_le 2 n _ (not_lt.1 hin), map_one]

end TwoEvenPadic

/-! ### The $`q = 2`, $`n` even normal form -/

section TwoEven

variable (a f n : ℕ)
  (χ : presentedProP 2 (Fin n) {demushkinWordTwoEven a f n (freeProPGen 2 n)} →ₜ* ℤ_[2]ˣ)

/-- *The tabulated values give the prescription property, $`q = 2` and {lean}`n` even* (Labute,
Theorem 4, existence). A continuous character of the pro-$`2` group presented by
$`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)` with $`\chi(x_2) (1 + a) = -1`,
$`\chi(x_4) (1 - 2^f) = 1` and $`\chi(x_i) = 1` otherwise has the prescription property. This is the
case $`\alpha = a`, $`q = 2^f` of
{name}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoEvenPadic_of_apply_eq`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoEven_of_apply_eq
    (h₁ : (χ (presentedProPGen 2 n _ 1) : ℤ_[2]) * (1 + a) = -1)
    (h₃ : (χ (presentedProPGen 2 n _ 3) : ℤ_[2]) * (1 - 2 ^ f) = 1)
    (h : ∀ i, i ≠ 1 → i ≠ 3 → χ (presentedProPGen 2 n _ i) = 1) : HasPrescriptionProperty χ := by
  revert χ
  rw [← demushkinWordTwoEvenPadic_natCast (isProP_freeProP 2 (Fin n)) n (freeProPGen 2 n) a f]
  intro χ h₁ h₃ h
  exact hasPrescriptionProperty_presentedProP_demushkinWordTwoEvenPadic_of_apply_eq (a : ℤ_[2])
    (2 ^ f) χ h₁ (fun _ ↦ by exact_mod_cast h₃) h

/-- *The prescription property forces the tabulated values, $`q = 2` and {lean}`n` even* (Labute,
Theorem 4). For $`2 \mid a`, $`f \ge 1` and $`n \ge 4` even, a continuous character of the pro-$`2`
group presented by $`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)` has the
prescription property exactly when $`\chi(x_2) (1 + a) = -1`, $`\chi(x_4) (1 - 2^f) = 1` and
$`\chi(x_i) = 1` for every other $`i`. This is the case $`\alpha = a`, $`q = 2^f` of
{name}`TauCeti.hasPrescriptionProperty_presentedProP_demushkinWordTwoEvenPadic_iff`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoEven_iff (ha : 2 ∣ a) (hf : 0 < f)
    (hn : Even n) (hn₃ : 3 < n) :
    HasPrescriptionProperty χ ↔
      (χ (presentedProPGen 2 n _ 1) : ℤ_[2]) * (1 + a) = -1 ∧
        (χ (presentedProPGen 2 n _ 3) : ℤ_[2]) * (1 - 2 ^ f) = 1 ∧
        ∀ i, i ≠ 1 → i ≠ 3 → χ (presentedProPGen 2 n _ i) = 1 := by
  revert χ
  rw [← demushkinWordTwoEvenPadic_natCast (isProP_freeProP 2 (Fin n)) n (freeProPGen 2 n) a f]
  intro χ
  rw [hasPrescriptionProperty_presentedProP_demushkinWordTwoEvenPadic_iff (a : ℤ_[2]) (2 ^ f) χ
    (by simpa using (Nat.cast_dvd_cast ha : ((2 : ℕ) : ℤ_[2]) ∣ (a : ℤ_[2])))
    (fun _ ↦ dvd_pow_self 2 hf.ne') hn (by omega),
    imp_iff_right (by omega : 2 < n), Nat.cast_pow, Nat.cast_ofNat]

/-- *The standard orientation of the $`q = 2`, {lean}`n` even normal form has the prescription
property*: for $`3 < n`, the character with $`\chi(x_2) = v`, $`v(1 + a) = -1`, $`\chi(x_4) = u`,
$`u (1 - 2^f) = 1`, and $`\chi(x_i) = 1` otherwise. -/
theorem hasPrescriptionProperty_orientationTwoEven (hn₃ : 3 < n) (v u : ℤ_[2]ˣ)
    (hv : (v : ℤ_[2]) * (1 + a) = -1) (hu : (u : ℤ_[2]) * (1 - 2 ^ f) = 1) :
    HasPrescriptionProperty (orientationTwoEven a f n v u) :=
  hasPrescriptionProperty_presentedProP_demushkinWordTwoEven_of_apply_eq a f n _
    (by rw [orientationTwoEven_presentedProPGen_one a f n v u (by omega)]; exact hv)
    (by rw [orientationTwoEven_presentedProPGen_three a f n v u hn₃]; exact hu)
    fun _ hi₁ hi₃ ↦ orientationTwoEven_presentedProPGen_of_ne a f n v u hi₁ hi₃

/-- *Uniqueness of the canonical character of the $`q = 2`, {lean}`n` even normal form*: for
$`2 \mid a`, $`f \ge 1` and $`n \ge 4` even, a character with the prescription property is the
orientation with marked values its values $`\chi(x_2)`, $`\chi(x_4)`. -/
theorem eq_orientationTwoEven_of_hasPrescriptionProperty (ha : 2 ∣ a) (hf : 0 < f) (hn : Even n)
    (hn₃ : 3 < n) (hχ : HasPrescriptionProperty χ) :
    χ = orientationTwoEven a f n (χ (presentedProPGen 2 n _ 1)) (χ (presentedProPGen 2 n _ 3)) := by
  obtain ⟨-, -, h⟩ :=
    (hasPrescriptionProperty_presentedProP_demushkinWordTwoEven_iff a f n χ ha hf hn hn₃).1 hχ
  refine presentedProP.hom_ext_of fun i ↦ ?_
  rw [orientationTwoEven_of, ← presentedProPGen_val]
  split_ifs with hi₁ hi₃
  · rw [hi₁]
  · rw [hi₃]
  · exact h i hi₁ hi₃

/-- *The $`q = 2`, {lean}`n` even normal form has exactly one character with the prescription
property* (Labute, Theorem 4, for the normal form
$`x_1^{2+a} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)` with $`2 \mid a`, $`f \ge 1` and
$`n \ge 4` even): the standard orientation, with $`\chi(x_2) = -(1 + a)^{-1}`,
$`\chi(x_4) = (1 - 2^f)^{-1}` and $`\chi(x_i) = 1` otherwise. -/
theorem existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoEven (ha : 2 ∣ a)
    (hf : 0 < f) (hn : Even n) (hn₃ : 3 < n) :
    ∃! χ : presentedProP 2 (Fin n) {demushkinWordTwoEven a f n (freeProPGen 2 n)} →ₜ* ℤ_[2]ˣ,
      HasPrescriptionProperty χ := by
  obtain ⟨v, hv⟩ := exists_val_mul_one_add_eq_neg_one (a := (a : ℤ_[2]))
    (by simpa using (Nat.cast_dvd_cast ha : ((2 : ℕ) : ℤ_[2]) ∣ (a : ℤ_[2])))
  obtain ⟨u, hu⟩ := exists_val_mul_one_sub_pow_eq_one 2 hf
  have hu' : (u : ℤ_[2]) * (1 - 2 ^ f) = 1 := by exact_mod_cast hu
  refine ⟨orientationTwoEven a f n v u,
    hasPrescriptionProperty_orientationTwoEven a f n hn₃ v u hv hu', fun χ hχ ↦ ?_⟩
  obtain ⟨h₁, h₃, h⟩ :=
    (hasPrescriptionProperty_presentedProP_demushkinWordTwoEven_iff a f n χ ha hf hn hn₃).1 hχ
  refine presentedProP.hom_ext_of fun i ↦ ?_
  rw [orientationTwoEven_of, ← presentedProPGen_val]
  split_ifs with hi₁ hi₃
  · rw [hi₁]
    exact Units.val_inj.1 (by linear_combination (χ (presentedProPGen 2 n _ 1) : ℤ_[2]) * hv -
      (v : ℤ_[2]) * h₁)
  · rw [hi₃]
    exact Units.val_inj.1 (by linear_combination (u : ℤ_[2]) * h₃ -
      (χ (presentedProPGen 2 n _ 3) : ℤ_[2]) * hu')
  · exact h i hi₁ hi₃

end TwoEven

/-! ### The $`q = 2` normal form of rank two

On two generators the even normal form is the rank-two word $`x_1^{2+a} (x_1, x_2)`, with no level:
only the marked value on $`x_2` remains. -/

section TwoRankTwo

variable (a : ℕ)
  (χ : presentedProP 2 (Fin 2) {demushkinWordTwoRankTwo a (freeProPGen 2 2)} →ₜ* ℤ_[2]ˣ)

/-- *The tabulated values give the prescription property in rank two, $`q = 2`*: a continuous
character of the pro-$`2` group presented by $`x_1^{2+a} (x_1, x_2)` with $`\chi(x_1) = 1` and
$`\chi(x_2) (1 + a) = -1` has the prescription property. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo_of_apply_eq
    (h₀ : χ (presentedProPGen 2 2 _ 0) = 1)
    (h₁ : (χ (presentedProPGen 2 2 _ 1) : ℤ_[2]) * (1 + a) = -1) : HasPrescriptionProperty χ := by
  refine presentedProP.hasPrescriptionProperty_of_forall_isCrossedHom_eq_zero
    fun F _ hF r hr ↦ ?_
  have hc01 := hF.mul_mul_map_labuteComm (freeProPGen 2 2 0) (freeProPGen 2 2 1)
  rw [presentedProP.comp_mk_freeProPGen, presentedProP.comp_mk_freeProPGen, h₀, Units.val_one,
    one_mul, sub_self, zero_mul, add_zero] at hc01
  rw [Set.mem_singleton_iff.mp hr, hF.map_demushkinWordTwoRankTwo,
    presentedProP.comp_mk_freeProPGen, h₀]
  simp only [Units.val_one, one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_ofNat]
  refine (Units.mul_right_eq_zero (χ (presentedProPGen 2 2 _ 1))).1 ?_
  linear_combination hc01 + F (freeProPGen 2 2 0) * h₁

/-- *The prescription property forces the tabulated values in rank two, $`q = 2`* (Labute, Theorem 4
and Remark, the case $`n = 2`). For $`2 \mid a`, a continuous character of the pro-$`2` group
presented by $`x_1^{2+a} (x_1, x_2)` has the prescription property exactly when $`\chi(x_1) = 1` and
$`\chi(x_2) (1 + a) = -1`. -/
theorem hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo_iff (ha : 2 ∣ a) :
    HasPrescriptionProperty χ ↔
      χ (presentedProPGen 2 2 _ 0) = 1 ∧ (χ (presentedProPGen 2 2 _ 1) : ℤ_[2]) * (1 + a) = -1 := by
  refine ⟨fun hχ ↦ ?_, fun h ↦
    hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo_of_apply_eq a χ h.1 h.2⟩
  have hrels : ({demushkinWordTwoRankTwo a (freeProPGen 2 2)} : Set (freeProP 2 (Fin 2))) ⊆
      proPFrattini 2 (freeProP 2 (Fin 2)) :=
    Set.singleton_subset_iff.2 (demushkinWordTwoRankTwo_mem_proPFrattini ha _)
  -- `j = 2`: `χ(x₁) = 1`.
  have hx0 : χ (presentedProPGen 2 2 _ 0) = 1 := by
    obtain ⟨F, hF, hFv, hFr⟩ :=
      hχ.exists_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels (by norm_num : 1 < 2)
    have hr := hFr _ rfl
    rw [hF.map_demushkinWordTwoRankTwo] at hr
    simp only [hFv 0, ite_eq_right zero_ne_one, mul_zero, add_zero,
      ← Units.val_pow_eq_pow_val] at hr
    rw [← presentedProP.comp_mk_freeProPGen]
    exact hF.eq_one_of_map_labuteComm_eq_zero_right (by rw [hFv, ite_eq_right zero_ne_one])
      (by rw [hFv, ite_eq_left rfl]) ((Units.mul_right_eq_zero _).1 hr)
  refine ⟨hx0, ?_⟩
  -- `j = 1`: `2 + a + χ(x₂)⁻¹ - 1 = 0`.
  obtain ⟨F, hF, hFv, hFr⟩ :=
    hχ.exists_isCrossedHom_comp_mk_forall_freeProPGen_eq_ite hrels (by norm_num : 0 < 2)
  have hr := hFr _ rfl
  rw [hF.map_demushkinWordTwoRankTwo, presentedProP.comp_mk_freeProPGen, hx0, Units.val_one] at hr
  simp only [hFv 0, ite_eq_left, one_pow, one_mul, mul_one, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_ofNat] at hr
  have hc := hF.mul_mul_map_labuteComm (freeProPGen 2 2 0) (freeProPGen 2 2 1)
  rw [presentedProP.comp_mk_freeProPGen, presentedProP.comp_mk_freeProPGen, hx0, Units.val_one,
    one_mul, sub_self, zero_mul, add_zero, hFv 0, ite_eq_left rfl, mul_one] at hc
  linear_combination (χ (presentedProPGen 2 2 _ 1) : ℤ_[2]) * hr - hc

/-- *The standard orientation of the rank-two $`q = 2` normal form has the prescription property*:
the character with $`\chi(x_1) = 1` and $`\chi(x_2) = v`, $`v(1 + a) = -1`. -/
theorem hasPrescriptionProperty_orientationTwoRankTwo (v : ℤ_[2]ˣ)
    (hv : (v : ℤ_[2]) * (1 + a) = -1) : HasPrescriptionProperty (orientationTwoRankTwo a v) :=
  hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo_of_apply_eq a _
    (orientationTwoRankTwo_presentedProPGen_zero a v)
    (by rw [orientationTwoRankTwo_presentedProPGen_one]; exact hv)

/-- *Uniqueness of the canonical character of the rank-two $`q = 2` normal form*: for $`2 \mid a`, a
character with the prescription property is the orientation with marked value its value
$`\chi(x_2)`. -/
theorem eq_orientationTwoRankTwo_of_hasPrescriptionProperty (ha : 2 ∣ a)
    (hχ : HasPrescriptionProperty χ) :
    χ = orientationTwoRankTwo a (χ (presentedProPGen 2 2 _ 1)) := by
  obtain ⟨h₀, -⟩ :=
    (hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo_iff a χ ha).1 hχ
  refine presentedProP.hom_ext_of fun i ↦ ?_
  rw [orientationTwoRankTwo_of, ← presentedProPGen_val]
  split_ifs with hi₁
  · rw [hi₁]
  · rw [(by omega : (i : ℕ) = 0)]
    exact h₀

/-- *The rank-two $`q = 2` normal form has exactly one character with the prescription property*
(Labute, Theorem 4, for the normal form $`x_1^{2+a} (x_1, x_2)` with $`2 \mid a`): the standard
orientation, with $`\chi(x_1) = 1` and $`\chi(x_2) = -(1 + a)^{-1}`. -/
theorem existsUnique_hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo (ha : 2 ∣ a) :
    ∃! χ : presentedProP 2 (Fin 2) {demushkinWordTwoRankTwo a (freeProPGen 2 2)} →ₜ* ℤ_[2]ˣ,
      HasPrescriptionProperty χ := by
  obtain ⟨v, hv⟩ := exists_val_mul_one_add_eq_neg_one (a := (a : ℤ_[2]))
    (by simpa using (Nat.cast_dvd_cast ha : ((2 : ℕ) : ℤ_[2]) ∣ (a : ℤ_[2])))
  refine ⟨orientationTwoRankTwo a v, hasPrescriptionProperty_orientationTwoRankTwo a v hv,
    fun χ hχ ↦ ?_⟩
  obtain ⟨h₀, h₁⟩ :=
    (hasPrescriptionProperty_presentedProP_demushkinWordTwoRankTwo_iff a χ ha).1 hχ
  refine presentedProP.hom_ext_of fun i ↦ ?_
  rw [orientationTwoRankTwo_of, ← presentedProPGen_val]
  split_ifs with hi₁
  · rw [hi₁]
    exact Units.val_inj.1 (by linear_combination (χ (presentedProPGen 2 2 _ 1) : ℤ_[2]) * hv -
      (v : ℤ_[2]) * h₁)
  · rw [(by omega : (i : ℕ) = 0)]
    exact h₀

end TwoRankTwo

end TauCeti
