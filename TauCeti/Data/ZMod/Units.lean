/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude, Wentao Li
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Data.ZMod.OrderOf
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import TauCeti.Data.Nat.GCD
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.OrderOfElement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Units and coprimality over {forward_lean}`ZMod d`

Results connecting unit and coprimality data over {forward_lean}`ZMod d`, independent of one
another:

* {forward}`Int.isUnit_intCast_iff_gcd_eq_one` — an integer is a _unit_ mod $`d` exactly when it is
  coprime to $`d`. Its consumers are the Atkin-Lehner and bad-prime double-coset arguments in the
  modules under TauCeti.NumberTheory.HeckeRing.GL2.Gamma0, which need the {name}`Int.gcd` form of
  the unit condition carried by membership of $`\Delta_0(N)`, and
  {name (scope := "TauCeti.Data.Int.LinearCongruence")}`Int.exists_nonneg_lt_and_dvd_mul_sub` in
  {module -checked}`TauCeti.Data.Int.LinearCongruence`, which needs the other direction.
* {forward}`ZMod.isUnit_intCast_natAbs_iff_isCoprime`: an integer is a unit modulo the absolute
  value of an integer exactly when those integers are coprime.
* {forward}`ZMod.isCoprime_of_intCast_eq_unit` — an integer lifting a unit of {forward_lean}`ZMod d`
  is coprime to $`d`. Its consumer is the comparison of the lens space region system with the
  straight genus-one diagram in
  {module -checked}`TauCeti.LowDimTopology.Heegaard.LensSpace.StraightDiagram`.
* {forward}`ZMod.isUnit_intCast_two_pow_of_odd` — an odd integer is a unit modulo every power
  of two, including the trivial modulus at exponent zero.
* {forward}`ZMod.natAbs_cast` — the absolute value of the integer cast of a residue is its
  {name}`ZMod.val`, at every level including $`0`; its consumer is the Eisenstein series lifting
  lemma
  {name (scope := "TauCeti.NumberTheory.ModularForms.EisensteinSeries.GammaSet")}`TauCeti.EisensteinSeries.nonempty_gammaSet_iff_coprime_val`.
* {forward}`IsCoprime.exists_int_lifts` — a _pair_ of coprime residues mod $`d` lifts to a coprime
  pair of integers. Ported from the AINTLIB LeanModularForms project
  ([LeanModularForms/HeckeRIngs/GLn/SL2Surjection.lean][SL2Surjection], Chris Birkbeck); its
  consumers include
  {name (scope := "TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1")}`TauCeti.gamma1CuspLabel_surjective`
  in {module -checked}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1`, and
  {name (scope := "TauCeti.NumberTheory.ModularForms.EisensteinSeries.GammaSet")}`TauCeti.EisensteinSeries.nonempty_gammaSet_intCast_iff`
  in {module -checked}`TauCeti.NumberTheory.ModularForms.EisensteinSeries.GammaSet`.
* {forward}`ZMod.comp_unitsMap_eq_comp_unitsMap_of_comp_mul_left` — a lowered unit homomorphism
  stays lowered after restricting to a multiple of its modulus.
* {forward}`ZMod.exists_unitOfCoprime_eq` — every unit of {forward_lean}`ZMod d` is
  {name}`ZMod.unitOfCoprime` of a natural number coprime to $`d`, so a statement about all units may
  be checked on those, and {forward}`ZMod.exists_odd_unitOfCoprime_eq` refines it to an odd such
  number. The odd form is what a statement about the Kronecker symbol, which agrees with the Jacobi
  symbol only at odd arguments, needs: its consumer is
  {name (scope := "TauCeti.NumberTheory.DirichletCharacter.Basic")}`DirichletCharacter.conductor_dvd_iff_forall_odd`.
* {forward}`ZMod.exists_isCoprime_mul_intCast_eq` — a unit modulo $`d` lifts to an integer coprime
  to $`n d`, for every $`n \ne 0`. Its consumers move a diamond label across
  $`\operatorname{diag}(1, n)` in
  {module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets` and
  {module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeMul`.
* {forward}`IsCoprime.exists_isCoprime_sub_mul` — if the integers $`a` and $`c` are coprime, some
  translate $`a - i c` is coprime to a prescribed integer $`l \ne 0`; it is
  {forward}`ZMod.exists_isCoprime_mul_intCast_eq` at the modulus $`|l|`, read at the class of $`a`
  modulo $`|c|`. Its consumer is the $`T`-factorisation of $`\Gamma_0(N / l)`,
  {name (scope := "TauCeti.NumberTheory.ModularForms.Degeneracy")}`TauCeti.exists_eq_T_zpow_mul_conjScale_mul_T_zpow`,
  in {module -checked}`TauCeti.NumberTheory.ModularForms.Degeneracy`. The statement is the source's
  coprime-shift lemma (:430) of the AINTLIB LeanModularForms project
  ([LeanModularForms/HeckeRIngs/GL2/LevelRaise.lean][LevelRaise], Chris Birkbeck, Apache-2.0,
  {url}`https://github.com/CBirkbeck/AINTLIB` @
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]); the source proves it through a
  product of primes of $`l` (the source's prime-product construction and two supports), which is not
  ported.
* {forward}`ZMod.unitOfCoprime_mul` — {name}`ZMod.unitOfCoprime` is multiplicative in its numerator.
* {forward}`ZMod.val_mul_unitOfCoprime` — the least nonnegative representative of $`c b` is
  $`b c_0 \bmod d` for a unit $`c` and the class of $`b`. Its consumer is the positive smoothing of
  the Stickelberger element in
  {module -checked}`TauCeti.NumberTheory.Cyclotomic.Stickelberger.Smoothing`.
* {forward}`ZMod.unitsMap_unitOfCoprime` — {name}`ZMod.unitsMap` sends the class of $`a` modulo $`n`
  to the class of $`a` modulo a divisor of $`n`.
* {forward}`ZMod.unitsMap_neg` — {name}`ZMod.unitsMap` commutes with negation. Its consumer is the
  signed Frobenius criterion in
  {module -checked}`TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield`.
* {forward}`ZMod.unitOfCoprime_mem_ker_unitsMap_iff` — the class of $`a` prime to $`n` lies in the
  kernel of {name}`ZMod.unitsMap` to a divisor $`m` of $`n` exactly when
  $`a \equiv 1 (\operatorname{mod}(m))`. Its consumer is the group form of the Jacobi symbol on the
  class of $`1` in {module -checked}`TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ClassOfOne`.
* {forward}`ZMod.eq_comp_unitsMap_of_comp_unitsMap_eq` — a unit homomorphism that agrees with a
  lowered one after restriction along {name}`ZMod.unitsMap` is itself that lowered one, read at the
  smaller modulus. Its consumers are the descent arguments of the modules under
  TauCeti.NumberTheory.ModularForms.Newforms.Descent, which carry a nebentypus lowered modulo
  $`M / p` along a chain of divisibilities.
* {forward}`ZMod.unitsMap_eq_inv_unitOfCoprime_of_intCast_mul_eq` and
  {forward}`ZMod.unitsMap_eq_one_of_intCast_eq` — a unit that is the class of an integer $`c` with
  $`c n \equiv 1`, respectively $`c \equiv 1`, modulo a divisor $`Q` of the modulus reduces to
  {forward_lean}`ZMod.unitOfCoprime n` inverted, respectively to $`1`, modulo $`Q`. Their consumer
  is the diamond label of the Atkin-Lehner matrices in
  {module -checked}`TauCeti.NumberTheory.ModularForms.AtkinLehner.Hecke`.
* {forward}`ZMod.unit_mul_eq_self_of_mem_ker_unitsMap` — a unit that reduces to $`1` modulo
  $`N / \gcd(t, N)` fixes $`t`. Its consumer is the vanishing of the Dirichlet convolution at a
  nonunit in {module -checked}`TauCeti.NumberTheory.DirichletCharacter.Basic`.
* {forward}`ZMod.zmultiples_coe_unit_eq_top` — a unit of {forward_lean}`ZMod d` generates
  {forward_lean}`ZMod d` additively, so that translation by it is a single cycle; its consumer is
  the genus-one Heegaard diagram of a lens space in
  {module -checked}`TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram`.
* {forward}`ZMod.eq_of_cast_eq_of_coprime` — the uniqueness half of the Chinese remainder theorem:
  two residues modulo $`a \cdot b`, with $`a` and $`b` coprime, that agree modulo $`a` and modulo
  $`b` are equal. Its consumer is the cyclotomic normalization of the local Artin map in
  {module -checked}`TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap`.
  {forward}`ZMod.eq_one_of_unitsMap_eq_one_of_coprime` is its form for units: a unit modulo
  $`a \cdot b` that reduces to $`1` modulo $`a` and modulo $`b` is $`1`. Its consumer is the inertia
  argument for $`l`-adic characters of $`G_{\mathbb{Q}}` in
  {module -checked}`TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PadicCharacter`.
* {forward}`ZMod.orderOf_unitOfCoprime_pow_sub_one` — for $`q > 1` and $`N > 0`, the class of $`q`
  in {forward_lean}`(ZMod (q ^ N - 1))ˣ` has exact order $`N`, by
  {name}`TauCeti.ZMod.orderOf_natCast_pow_sub_one`; the coprimality it needs is
  {name}`Nat.coprime_pow_sub_one` from {module}`TauCeti.Data.Nat.GCD`. Its consumers are the
  cyclotomic input to global class field theory in
  {module -checked}`TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Input` and the
  cyclotomic normalization of the local Artin map in
  {module -checked}`TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap`.
* {forward}`ZMod.unitOfIsCoprime_div_eq_iff` — two quotients $`a / b` and $`a' / b'` of integer
  units modulo $`n` agree exactly when $`n \mid a b' - a' b`. Its consumer is the cusp label of
  $`\Gamma_0(N)` in
  {module -checked}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count`.
* {forward}`ZMod.mul_val_inv_modEq_one` — for $`m` coprime to $`n`,
  {forward_lean}`(m⁻¹ : ZMod n).val` is an inverse of $`m` modulo $`n`, as a {name}`Nat.ModEq`. Its
  consumer is the distribution relation for $`1 - \zeta` in
  {module -checked}`TauCeti.NumberTheory.Cyclotomic.DistributionRelation`.
* {forward}`ZMod.mul_inv_eq_iff_eq_mul_of_isUnit`: for a unit $`a` of {forward_lean}`ZMod d`,
  $`b a^{-1} = c` exactly when $`b = c a`. Its consumer is the moment identities of the
  multiplicative energy in {module -checked}`TauCeti.NumberTheory.Burgess.MultiplicativeEnergy`.
* {forward}`ZMod.mem_of_pow_mem_of_odd`: a unit modulo $`2^{n + 1}` lies in a subgroup as soon as an
  odd power of it does, since the unit group has order $`2^n`. Its consumers are the dyadic
  sign arguments in {module -checked}`TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield` and
  {module -checked}`TauCeti.NumberTheory.NumberField.Cyclotomic.CMDyadicSplitting`.
* {forward}`ZMod.natCast_val_intCast_mul_eq` and {forward}`ZMod.castHom_unitsMap`: reducing the
  value of $`\varepsilon u` as a natural number, and the {name}`ZMod.castHom` image of the
  {name}`ZMod.unitsMap` image of a unit $`u`, to {forward_lean}`ZMod m` along a divisibility
  $`m \mid n`.
* {forward}`ZMod.castHom_unit_val`: {name}`ZMod.castHom` applied to the value of a unit is the value
  of its image under {name}`ZMod.unitsMap`.

[SL2Surjection]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GLn/SL2Surjection.lean
[LevelRaise]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/LevelRaise.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

variable {d : ℕ}

/-- An integer is a unit modulo the absolute value of {lean}`d` exactly when it is coprime to
{lean}`d`. This includes negative and zero moduli. -/
theorem ZMod.isUnit_intCast_natAbs_iff_isCoprime (n d : ℤ) :
    IsUnit (n : ZMod d.natAbs) ↔ IsCoprime n d := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]
  simp only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]

/-- An integer lifting a unit of {lean}`ZMod d` is coprime to {lean}`d`. -/
theorem ZMod.isCoprime_of_intCast_eq_unit {q : (ZMod d)ˣ} {m : ℤ} (hm : (m : ZMod d) = q) :
    IsCoprime m d :=
  ((ZMod.isUnit_intCast_iff_isCoprime m d).1 (hm ▸ q.isUnit)).symm

/-- *An integer is a unit mod {lean}`d` exactly when it is coprime to {lean}`d`.* The
{name}`Int.gcd` form is what consumers of {name}`Nat.Coprime` want;
{name}`ZMod.isUnit_intCast_iff_isCoprime` states the same equivalence with {name}`IsCoprime` over
$`\mathbb{Z}` on the right, in the opposite argument order. -/
theorem Int.isUnit_intCast_iff_gcd_eq_one {a : ℤ} :
    IsUnit (a : ZMod d) ↔ Int.gcd a d = 1 :=
  (ZMod.isUnit_intCast_iff_isCoprime _ _).trans
    (isCoprime_comm.trans Int.isCoprime_iff_gcd_eq_one)

/-- An odd integer is a unit modulo any power of two, including exponent zero. -/
theorem ZMod.isUnit_intCast_two_pow_of_odd (n : ℕ) {a : ℤ} (ha : Odd a) :
    IsUnit (a : ZMod (2 ^ n)) := by
  apply (ZMod.isUnit_intCast_iff_isCoprime a (2 ^ n)).mpr
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ha.isCoprime_two.pow_right (n := n)).symm

/-- The absolute value of the integer {name}`ZMod.cast` of a residue is its {name}`ZMod.val`: for
$`d \ne 0` the cast is the least nonnegative representative, and at level $`0` the cast is the
identity on $`\mathbb{Z}` and {name}`ZMod.val` is {name}`Int.natAbs`. -/
@[simp]
theorem ZMod.natAbs_cast (x : ZMod d) : (ZMod.cast x : ℤ).natAbs = x.val := by
  rcases d with _ | d
  · -- level `0`: `ZMod 0` is `ℤ` by definition, `ZMod.cast` is the identity and `ZMod.val` is
    -- `Int.natAbs`
    rfl
  · rw [ZMod.cast_eq_val, Int.natAbs_natCast]

/-- For {lean}`m` coprime to {lean}`n`, {lean}`(m⁻¹ : ZMod n).val` is an inverse of {lean}`m` modulo
{lean}`n`: the {name}`Nat.ModEq` form of Mathlib's {name}`ZMod.mul_val_inv`. -/
theorem ZMod.mul_val_inv_modEq_one {m n : ℕ} (h : m.Coprime n) :
    m * ((m : ZMod n)⁻¹).val ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv h

/-- *Division by a unit modulo {lean}`d`.* For a unit {lean}`a` of {lean}`ZMod d`, $`b a^{-1} = c`
exactly when $`b = c a`, where $`a^{-1}` is the inverse of {name}`ZMod`. -/
theorem ZMod.mul_inv_eq_iff_eq_mul_of_isUnit {a : ZMod d} (ha : IsUnit a) {b c : ZMod d} :
    b * a⁻¹ = c ↔ b = c * a := by
  obtain ⟨u, rfl⟩ := ha
  rw [ZMod.inv_coe_unit, Units.mul_inv_eq_iff_eq_mul]

private lemma isCoprime_emod {a₁ c₁ : ℤ}
    (hac : IsCoprime (a₁ : ZMod d) (c₁ : ZMod d)) :
    IsCoprime (c₁ : ZMod d) ((a₁ % c₁ : ℤ) : ZMod d) := by
  have h : (a₁ % c₁ : ℤ) = a₁ + c₁ * (-(a₁ / c₁)) := by rw [Int.emod_def]; ring
  rw [h]
  push_cast
  exact hac.symm.add_mul_left_right _

/-- *A lowered unit homomorphism is determined at the smaller modulus.* If {lean}`χM` is pulled back
from {lean}`χ₀` modulo $`M / p`, and {lean}`χ'` modulo {lean}`N'` agrees with {lean}`χM` after
restriction to the units modulo a common multiple {lean}`M'`, then {lean}`χ'` is itself pulled back
from {lean}`χ₀`, along $`N' / p`. {name}`ZMod.unitsMap` is surjective onto the units of a divisor,
so the restriction can be cancelled. -/
theorem ZMod.eq_comp_unitsMap_of_comp_unitsMap_eq {G : Type*} [MulOne G] {p M M' N' : ℕ}
    [NeZero M'] (hpM : p ∣ M) (hMN' : M ∣ N') (hN'M' : N' ∣ M')
    {χM : (ZMod M)ˣ →* G} {χ₀ : (ZMod (M / p))ˣ →* G}
    (hcomp : χM = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpM))) {χ' : (ZMod N')ˣ →* G}
    (h : χ'.comp (ZMod.unitsMap hN'M') = χM.comp (ZMod.unitsMap (hMN'.trans hN'M'))) :
    χ' = (χ₀.comp (ZMod.unitsMap
        ((Nat.div_dvd_div_iff_right hpM (hpM.trans hMN')).mpr hMN'))).comp
      (ZMod.unitsMap (Nat.div_dvd_of_dvd (hpM.trans hMN'))) := by
  rw [hcomp, MonoidHom.comp_assoc, ZMod.unitsMap_comp] at h
  refine (MonoidHom.cancel_right (ZMod.unitsMap_surjective hN'M')).mp (h.trans ?_)
  rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, ZMod.unitsMap_comp, ZMod.unitsMap_comp]

/-- *A lowered unit homomorphism stays lowered after restricting to a multiple.* If {lean}`χ` modulo
{lean}`N` is pulled back from {lean}`χ₀` modulo $`N / p`, then restricting {lean}`χ` to the units
modulo $`N \cdot L` is again a pull-back of {lean}`χ₀`, now along $`N \cdot L / p`. Both sides
collapse to one {name}`ZMod.unitsMap` by {name}`ZMod.unitsMap_comp`. -/
theorem ZMod.comp_unitsMap_eq_comp_unitsMap_of_comp_mul_left {G : Type*} [MulOne G]
    {p N L : ℕ} (hpN : p ∣ N) {χ : (ZMod N)ˣ →* G} {χ₀ : (ZMod (N / p))ˣ →* G}
    (hcomp : χ = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN))) :
    χ.comp (ZMod.unitsMap (dvd_mul_left N L)) =
      (χ₀.comp (ZMod.unitsMap (Nat.mul_div_assoc L hpN ▸ dvd_mul_left (N / p) L))).comp
        (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_mul_of_dvd_right hpN L))) := by
  rw [hcomp, MonoidHom.comp_assoc, ZMod.unitsMap_comp, MonoidHom.comp_assoc, ZMod.unitsMap_comp]


/-- Coprime residues modulo {lean}`d` lift to coprime integers: if {lean}`a` and {lean}`c` are
coprime in {lean}`ZMod d`, there are integers $`a_0`, $`c_0` reducing to {lean}`a`, {lean}`c` with
$`\operatorname{IsCoprime}(a_0, c_0)`. -/
theorem IsCoprime.exists_int_lifts {a c : ZMod d}
    (hac : IsCoprime a c) :
    ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a ∧ (c₀ : ZMod d) = c ∧ IsCoprime a₀ c₀ := by
  obtain ⟨a₁, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨c₁, rfl⟩ := ZMod.intCast_surjective c
  suffices h : ∀ n, ∀ a₁ c₁ : ℤ, c₁.natAbs ≤ n →
      IsCoprime (a₁ : ZMod d) (c₁ : ZMod d) →
      ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = c₁ ∧ IsCoprime a₀ c₀ from
    h c₁.natAbs a₁ c₁ le_rfl hac
  have zero_case : ∀ a₁ : ℤ, IsCoprime (a₁ : ZMod d) 0 →
      ∃ a₀ c₀ : ℤ,
        (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = 0 ∧ IsCoprime a₀ c₀ := by
    intro a₁ hac
    have hunit : IsUnit (a₁ : ZMod d) := by rwa [isCoprime_zero_right] at hac
    rw [ZMod.isUnit_intCast_iff_isCoprime] at hunit
    exact ⟨a₁, d, rfl, by simp, hunit.symm⟩
  intro n
  induction n with
  | zero =>
    intro a₁ c₁ hle hac
    have hc₁ : c₁ = 0 := by omega
    subst hc₁
    simpa using zero_case a₁ (by simpa using hac)
  | succ n ih =>
    intro a₁ c₁ hle hac
    by_cases hc₁ : c₁ = 0
    · subst hc₁; simpa using zero_case a₁ (by simpa using hac)
    obtain ⟨c₀, r₀, hc₀, hr₀, hcop⟩ := ih c₁ (a₁ % c₁)
      (Nat.lt_succ_iff.mp ((EuclideanDomain.remainder_lt a₁ hc₁).trans_le hle)) (isCoprime_emod hac)
    refine ⟨r₀ + a₁ / c₁ * c₀, c₀, ?_, hc₀, hcop.symm.add_mul_right_left _⟩
    conv_rhs => rw [← Int.emod_add_ediv_mul a₁ c₁]
    push_cast
    rw [hr₀, hc₀]

/-- *Every unit of {lean}`ZMod d` is {name}`ZMod.unitOfCoprime` of a natural number coprime to
{lean}`d`.* A property of all units may therefore be checked on the units of this shape. -/
theorem ZMod.exists_unitOfCoprime_eq [NeZero d] (u : (ZMod d)ˣ) :
    ∃ (m : ℕ) (hm : Nat.Coprime m d), ZMod.unitOfCoprime m hm = u :=
  ⟨(u : ZMod d).val, ZMod.val_coe_unit_coprime u, ZMod.unitsEquivCoprime.symm_apply_apply u⟩

/-- *Every unit of {lean}`ZMod d` is {name}`ZMod.unitOfCoprime` of an odd natural number.* For even
{lean}`d` every number coprime to {lean}`d` is odd; for odd {lean}`d`, one of $`m` and $`m + d` is
odd. -/
theorem ZMod.exists_odd_unitOfCoprime_eq [NeZero d] (u : (ZMod d)ˣ) :
    ∃ (m : ℕ) (hm : Nat.Coprime m d), Odd m ∧ ZMod.unitOfCoprime m hm = u := by
  obtain ⟨m, hm, rfl⟩ := ZMod.exists_unitOfCoprime_eq u
  by_cases hmo : Odd m
  · exact ⟨m, hm, hmo, rfl⟩
  -- `m` is even, so `d` is odd and `m + d` is an odd representative of the same class.
  have hme : Even m := Nat.not_odd_iff_even.mp hmo
  have hd : Odd d := Nat.not_even_iff_odd.mp fun hd ↦
    Nat.not_coprime_of_dvd_of_dvd one_lt_two hme.two_dvd hd.two_dvd hm
  refine ⟨m + d, Nat.coprime_add_self_left.mpr hm, hme.add_odd hd, Units.ext ?_⟩
  simp [ZMod.coe_unitOfCoprime]

/-- *A unit modulo {lean}`d` lifts to an integer coprime to $`n d`*, for every $`n \ne 0`. For
$`d \ne 0` this is the surjectivity of {name}`ZMod.unitsMap` from {lean}`ZMod (n * d)`; for $`d = 0`
the unit is $`\pm1`. -/
theorem ZMod.exists_isCoprime_mul_intCast_eq (n : ℕ) [NeZero n] (u : (ZMod d)ˣ) :
    ∃ t : ℤ, IsCoprime t ((n * d : ℕ) : ℤ) ∧ ((t : ℤ) : ZMod d) = u := by
  rcases eq_or_ne d 0 with rfl | hd
  · obtain ⟨t, ht⟩ := ZMod.intCast_surjective (u : ZMod 0)
    refine ⟨t, ?_, ht⟩
    rw [mul_zero]
    exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.isUnit_intCast_iff_gcd_eq_one.mp (ht ▸ u.isUnit))
  · have : NeZero d := ⟨hd⟩
    obtain ⟨e, he⟩ := ZMod.unitsMap_surjective (Dvd.intro_left n rfl : d ∣ n * d) u
    refine ⟨(e : ZMod (n * d)).val,
      Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime e), ?_⟩
    have := congrArg Units.val he
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
      ZMod.cast_eq_val] at this
    rw [Int.cast_natCast]
    exact this

/-- *A coprime shift.* If {lean}`a` and {lean}`c` are coprime integers, then some translate
$`a - i \cdot c` is coprime to a prescribed nonzero integer {lean}`l`: an integer $`t` lifting the
unit {lean}`a` modulo $`|c|` and coprime to $`|l| \cdot |c|`
({name}`ZMod.exists_isCoprime_mul_intCast_eq`) is such a translate. The hypothesis $`l \ne 0` is
needed: for $`a = 2`, $`c = 5` and $`l = 0` no $`2 - 5 i` is a unit. -/
theorem IsCoprime.exists_isCoprime_sub_mul {a c l : ℤ} (hac : IsCoprime a c) (hl : l ≠ 0) :
    ∃ i : ℤ, IsCoprime (a - i * c) l := by
  have : NeZero l.natAbs := ⟨Int.natAbs_ne_zero.mpr hl⟩
  obtain ⟨t, ht, hta⟩ := ZMod.exists_isCoprime_mul_intCast_eq l.natAbs
    (ZMod.unitOfIsCoprime a (by rw [Int.natCast_natAbs]; exact hac.abs_right))
  rw [ZMod.coe_unitOfIsCoprime, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natAbs_dvd] at hta
  obtain ⟨i, hi⟩ := hta
  refine ⟨i, ?_⟩
  rw [show a - i * c = t by linear_combination hi, ← IsCoprime.abs_right_iff, ← Int.natCast_natAbs]
  exact (Nat.cast_mul (α := ℤ) l.natAbs c.natAbs ▸ ht).of_mul_right_left

-- Deliberately not `@[simp]`: the right-hand side needs coprimality proofs for `m` and `n`
-- separately, which `simp` cannot synthesise from the left-hand side, so Mathlib's `simpNF`
-- linter reports that the lemma would never apply.
/-- *{name}`ZMod.unitOfCoprime` is multiplicative in its numerator.* -/
theorem ZMod.unitOfCoprime_mul {m n : ℕ} (hm : Nat.Coprime m d) (hn : Nat.Coprime n d) :
    ZMod.unitOfCoprime (m * n) (Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩)
      = ZMod.unitOfCoprime m hm * ZMod.unitOfCoprime n hn :=
  Units.ext (by push_cast [ZMod.coe_unitOfCoprime]; ring)

/-- *The representative of a unit times {lean}`ZMod.unitOfCoprime b`.* The least nonnegative
representative of $`c b` is $`b c_0 \bmod d`, where $`c_0` is that of {lean}`c`. -/
theorem ZMod.val_mul_unitOfCoprime {b : ℕ} (hb : b.Coprime d) (c : (ZMod d)ˣ) :
    ((c * ZMod.unitOfCoprime b hb : (ZMod d)ˣ) : ZMod d).val = b * (c : ZMod d).val % d := by
  simp [mul_comm, ZMod.coe_unitOfCoprime, ZMod.val_mul, ZMod.val_natCast]

/-- *Reducing {name}`ZMod.unitOfCoprime` to a divisor of the modulus.* The class of {lean}`a` modulo
{lean}`n` reduces to the class of {lean}`a` modulo {lean}`m` for $`m \mid n`. -/
@[simp]
theorem ZMod.unitsMap_unitOfCoprime {m n : ℕ} (hmn : m ∣ n) {a : ℕ} (ha : Nat.Coprime a n) :
    ZMod.unitsMap hmn (ZMod.unitOfCoprime a ha) =
      ZMod.unitOfCoprime a (ha.coprime_dvd_right hmn) :=
  Units.ext (by rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast hmn])

/-- *Reduction of units commutes with negation.* -/
theorem ZMod.unitsMap_neg {m n : ℕ} (hmn : m ∣ n) (u : (ZMod n)ˣ) :
    ZMod.unitsMap hmn (-u) = -ZMod.unitsMap hmn u := by
  rw [ZMod.unitsMap_def, Units.map_neg]

/-- For $`m \mid n` and {lean}`a` prime to {lean}`n`, the class of $`-a` reduces to a sign modulo
{lean}`m` exactly when $`a \equiv \pm1 (\operatorname{mod}(m))`. -/
theorem ZMod.unitsMap_neg_unitOfCoprime_eq_one_or_neg_one_iff {m n : ℕ} (hmn : m ∣ n) {a : ℕ}
    (ha : Nat.Coprime a n) :
    (ZMod.unitsMap hmn (-ZMod.unitOfCoprime a ha) = 1 ∨
        ZMod.unitsMap hmn (-ZMod.unitOfCoprime a ha) = -1) ↔
      (a : ZMod m) = 1 ∨ (a : ZMod m) = -1 := by
  rw [ZMod.unitsMap_neg, ZMod.unitsMap_unitOfCoprime, Units.ext_iff, Units.ext_iff]
  simp only [Units.val_neg, ZMod.coe_unitOfCoprime, Units.val_one, neg_eq_iff_eq_neg, neg_neg,
    or_comm]

/-- For $`m \mid n`, the class of a natural number {lean}`a` prime to {lean}`n` lies in the kernel
of the reduction {lean}`ZMod.unitsMap : (ZMod n)ˣ →* (ZMod m)ˣ` exactly when
$`a \equiv 1 (\operatorname{mod}(m))`. -/
theorem ZMod.unitOfCoprime_mem_ker_unitsMap_iff {m n : ℕ} (hmn : m ∣ n) {a : ℕ}
    (ha : Nat.Coprime a n) :
    ZMod.unitOfCoprime a ha ∈ (ZMod.unitsMap hmn).ker ↔ a ≡ 1 [MOD m] := by
  rw [MonoidHom.mem_ker, ZMod.unitsMap_unitOfCoprime, Units.ext_iff, ZMod.coe_unitOfCoprime,
    Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

/-- *A unit with an integer lift {lean}`c`, $`c n \equiv 1` modulo a divisor {lean}`Q`, reduces to
$`n^{-1}`.* If the unit {lean}`u` of {lean}`ZMod N` is the class of an integer {lean}`c` with
{lean}`c * n = 1 + Q * t`, where $`Q \mid N` and {lean}`n` is coprime to {lean}`Q`, then {lean}`u`
reduces modulo {lean}`Q` to the inverse of {lean}`ZMod.unitOfCoprime n`. -/
theorem ZMod.unitsMap_eq_inv_unitOfCoprime_of_intCast_mul_eq {N Q n : ℕ} (hQN : Q ∣ N)
    (hn : n.Coprime Q) {u : (ZMod N)ˣ} {c t : ℤ} (hu : (u : ZMod N) = c)
    (hc : c * n = 1 + Q * t) : ZMod.unitsMap hQN u = (ZMod.unitOfCoprime n hn)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
  rw [Units.val_mul, ZMod.unitsMap_val, hu, ZMod.cast_intCast hQN, ZMod.coe_unitOfCoprime,
    Units.val_one]
  have := congrArg (Int.cast : ℤ → ZMod Q) hc
  push_cast [ZMod.natCast_self] at this
  simpa using this

/-- *A unit with an integer lift $`c \equiv 1` modulo a divisor {lean}`d` reduces to $`1`.* If the
unit {lean}`u` of {lean}`ZMod N` is the class of an integer {lean}`c` with {lean}`c = 1 + d * t` and
$`d \mid N`, then {lean}`u` reduces to the trivial unit modulo {lean}`d`. -/
theorem ZMod.unitsMap_eq_one_of_intCast_eq {N d : ℕ} (hdN : d ∣ N) {u : (ZMod N)ˣ} {c t : ℤ}
    (hu : (u : ZMod N) = c) (hc : c = 1 + (d : ℤ) * t) : ZMod.unitsMap hdN u = 1 := by
  refine Units.ext ?_
  rw [ZMod.unitsMap_val, hu, ZMod.cast_intCast hdN, Units.val_one, hc]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
    Int.cast_one]

/-- *A unit $`u \equiv 1` modulo $`N / \gcd(t, N)` fixes {lean}`t`.* If the unit {lean}`u` of
{lean}`ZMod N` reduces to $`1` modulo $`N / \gcd(t, N)`, then {lean}`(u : ZMod N) * t = t`. -/
theorem ZMod.unit_mul_eq_self_of_mem_ker_unitsMap {N : ℕ} {t : ZMod N} {u : (ZMod N)ˣ}
    (hu : u ∈ (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right t.val N))).ker) :
    (u : ZMod N) * t = t := by
  have hg : t.val.gcd N ∣ N := Nat.gcd_dvd_right _ _
  rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one] at hu
  -- `t` is `gcd(t, N)` times a class `a` modulo `N / gcd(t, N)`, and `u` reduces to `1` there.
  obtain ⟨a, ha⟩ := (ZMod.exact_mulCastHom_castHom _ (Nat.div_mul_cancel hg) t).mp
    ((t.dvd_gcd_val_iff_castHom_eq_zero hg).mp dvd_rfl)
  rw [← ha, ← ZMod.mulCastHom_castHom_mul, ZMod.castHom_apply, hu, one_mul]

/-- A unit of {lean}`ZMod d` generates {lean}`ZMod d` as an additive group. -/
theorem ZMod.zmultiples_coe_unit_eq_top (u : (ZMod d)ˣ) :
    AddSubgroup.zmultiples (u : ZMod d) = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).mpr fun y => ?_
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (y * ((u⁻¹ : (ZMod d)ˣ) : ZMod d))
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [zsmul_eq_mul, hk, Units.inv_mul_cancel_right]⟩

/-- *Chinese remainder uniqueness.* If {lean}`a` and {lean}`b` are coprime, two elements of
{lean}`ZMod (a * b)` with the same reductions modulo {lean}`a` and modulo {lean}`b` are equal. -/
theorem ZMod.eq_of_cast_eq_of_coprime {a b : ℕ} (h : a.Coprime b) {x y : ZMod (a * b)}
    (ha : (x.cast : ZMod a) = y.cast) (hb : (x.cast : ZMod b) = y.cast) : x = y := by
  refine (ZMod.chineseRemainder h).injective (Prod.ext ?_ ?_)
  · simpa [ZMod.chineseRemainder] using ha
  · simpa [ZMod.chineseRemainder] using hb

/-- *Chinese remainder uniqueness for units.* If {lean}`a` and {lean}`b` are coprime, a unit of
{lean}`ZMod (a * b)` whose reductions modulo {lean}`a` and modulo {lean}`b` are $`1` is $`1`. -/
theorem ZMod.eq_one_of_unitsMap_eq_one_of_coprime {a b : ℕ} (h : a.Coprime b)
    {u : (ZMod (a * b))ˣ} (ha : ZMod.unitsMap (dvd_mul_right a b) u = 1)
    (hb : ZMod.unitsMap (dvd_mul_left b a) u = 1) : u = 1 := by
  refine Units.ext (ZMod.eq_of_cast_eq_of_coprime h ?_ ?_) <;>
    simp [← ZMod.unitsMap_val, ha, hb]

namespace ZMod

/-- *Equality of quotients of integer units.* For integers {lean}`a`, {lean}`b`, {lean}`a'` and
{lean}`b'` prime to {lean}`n`, the units $`a / b` and $`a' / b'` of {lean}`ZMod n` agree exactly
when $`n \mid a b' - a' b`. -/
theorem unitOfIsCoprime_div_eq_iff {n : ℕ} {a b a' b' : ℤ} (ha : IsCoprime a n)
    (hb : IsCoprime b n) (ha' : IsCoprime a' n) (hb' : IsCoprime b' n) :
    ZMod.unitOfIsCoprime a ha / ZMod.unitOfIsCoprime b hb =
        ZMod.unitOfIsCoprime a' ha' / ZMod.unitOfIsCoprime b' hb' ↔
      (n : ℤ) ∣ a * b' - a' * b := by
  rw [div_eq_div_iff_mul_eq_mul, Units.ext_iff]
  simp only [Units.val_mul, ZMod.coe_unitOfIsCoprime, ← Int.cast_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]

/-- *The order of the residue-cardinality class.* If $`q > 1` and $`N > 0`, the class of {lean}`q`
in {lean}`(ZMod (q ^ N - 1))ˣ` has exact order {lean}`N`. This is the elementary arithmetic behind
the choice of cyclotomic modulus in Milne's global existence argument. -/
theorem orderOf_unitOfCoprime_pow_sub_one (q N : ℕ) (hq : 1 < q) (hN : N ≠ 0) :
    orderOf (ZMod.unitOfCoprime q (Nat.coprime_pow_sub_one (Nat.ne_zero_of_lt hq) hN)) = N := by
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, TauCeti.ZMod.orderOf_natCast_pow_sub_one hq]

end ZMod

/-- Two units {lean}`a`, {lean}`r` of $`\mathbb{Z}/m\mathbb{Z}`, with {lean}`r` a power of
{lean}`a`, which both reduce to the class of {lean}`p` modulo $`N = p^f - 1`, where
$`f = \varphi(p^n)`, agree modulo $`p^n`: modulo $`N` the class of {lean}`p` has order exactly $`f`,
and $`a^f = 1` modulo $`p^n`. -/
theorem ZMod.unitsMap_eq_of_zpow_of_unitsMap_eq {p m n : ℕ} (hp : 1 < p)
    (hdN : p ^ (p ^ n).totient - 1 ∣ m) (hdP : p ^ n ∣ m) {r a : (ZMod m)ˣ} {k : ℤ}
    (hra : r = a ^ k) (hqN : (a : ZMod m).cast = (p : ZMod (p ^ (p ^ n).totient - 1)))
    (hqN' : (r : ZMod m).cast = (p : ZMod (p ^ (p ^ n).totient - 1))) :
    ZMod.unitsMap hdP r = ZMod.unitsMap hdP a := by
  have hf : (p ^ n).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos (zero_lt_one.trans hp) n)).ne'
  have hpN : p.Coprime (p ^ (p ^ n).totient - 1) :=
    Nat.coprime_pow_sub_one (Nat.ne_zero_of_lt hp) hf
  have hqN₁ : ZMod.unitsMap hdN a = ZMod.unitOfCoprime p hpN :=
    Units.ext (by rw [ZMod.unitsMap_val, hqN, ZMod.coe_unitOfCoprime])
  have hqN₂ : ZMod.unitsMap hdN r = ZMod.unitOfCoprime p hpN :=
    Units.ext (by rw [ZMod.unitsMap_val, hqN', ZMod.coe_unitOfCoprime])
  obtain ⟨j, hj⟩ : ((p ^ n).totient : ℤ) ∣ k - 1 := by
    rw [← ZMod.orderOf_unitOfCoprime_pow_sub_one p _ hp hf,
      orderOf_dvd_iff_zpow_eq_one, zpow_sub_one, mul_inv_eq_one]
    convert (hqN₂.symm.trans (by rw [hra, map_zpow, hqN₁])).symm
  have hkj : k = (p ^ n).totient * j + 1 := by omega
  rw [hra, map_zpow, hkj, zpow_add_one, zpow_mul, zpow_natCast, ZMod.pow_totient, one_zpow,
    one_mul]

/-- *Odd powers detect subgroup membership modulo $`2^{n + 1}`.* The unit group of
{lean}`ZMod (2 ^ (n + 1))` has order $`2^n`, so raising to an odd power is a bijection on it, and a
unit lies in a subgroup {lean}`H` as soon as an odd power of it does. -/
theorem ZMod.mem_of_pow_mem_of_odd {n i : ℕ} (H : Subgroup (ZMod (2 ^ (n + 1)))ˣ)
    {v : (ZMod (2 ^ (n + 1)))ˣ} (hi : Odd i) (hv : v ^ i ∈ H) : v ∈ H := by
  have hcard : Nat.card (ZMod (2 ^ (n + 1)))ˣ = 2 ^ n := by
    simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_two, Nat.reduceSub, mul_one]
  exact Subgroup.mem_of_pow_mem_of_coprime_index
    ((hi.coprime_two_right.pow_right n).symm.coprime_dvd_left (H.index_dvd_card.trans hcard.dvd)) hv

/-- Reducing the canonical representative of $`\varepsilon \cdot u` in {lean}`ZMod n` modulo a
divisor $`m \mid n` gives {lean}`(ε : ZMod m) * (ZMod.unitsMap hm u : ZMod m)`. -/
theorem ZMod.natCast_val_intCast_mul_eq {n m : ℕ} [NeZero n] (hm : m ∣ n)
    (ε : ℤ) (u : (ZMod n)ˣ) :
    (((ε * (u : ZMod n)).val : ℕ) : ZMod m) = (ε : ZMod m) * (ZMod.unitsMap hm u : ZMod m) := by
  rw [← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hm), map_mul, map_intCast,
    ZMod.castHom_apply, ← ZMod.unitsMap_val hm]

/-- Applying {name}`ZMod.castHom` after {name}`ZMod.unitsMap` along $`m \mid k \mid n` agrees with
{name}`ZMod.unitsMap` directly to {lean}`ZMod m`. -/
theorem ZMod.castHom_unitsMap {n k m : ℕ} (hmk : m ∣ k) (hkn : k ∣ n) (u : (ZMod n)ˣ) :
    ZMod.castHom hmk (ZMod m) (ZMod.unitsMap hkn u : ZMod k) =
      (ZMod.unitsMap (hmk.trans hkn) u : ZMod m) := by
  rw [ZMod.castHom_apply, ← ZMod.unitsMap_val hmk, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]

/-- Applying {name}`ZMod.castHom` to the value of a unit agrees with the value of its image under
{name}`ZMod.unitsMap`. -/
theorem ZMod.castHom_unit_val {m n : ℕ} (h : n ∣ m) (u : (ZMod m)ˣ) :
    ZMod.castHom h (ZMod n) (u : ZMod m) = (ZMod.unitsMap h u : ZMod n) := by
  rw [ZMod.castHom_apply, ZMod.unitsMap_val]
