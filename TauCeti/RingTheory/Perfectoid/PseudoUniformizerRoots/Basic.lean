/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfection
public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Ideal.Flat
import Mathlib.Algebra.CharP.Reduced
import TauCeti.RingTheory.Perfect.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudouniformisers with compatible $`p`-power roots

Let $`R` be a nonarchimedean topological ring, for instance a Tate ring, and $`p` a natural number.
A _pseudouniformiser with compatible $`p`-power roots_ is an element
$`\varpi^\flat = (\varpi^{1 / p^n})_n` of the multiplicative monoid $`\lim_{x \mapsto x^p} R`
(Mathlib's {name}`Perfection` of $`R` and $`p`) whose zeroth term $`\varpi` is a pseudouniformiser
of $`R` with $`\varpi^p \mid p` in the power-bounded subring $`R^\circ`. Every perfectoid Tate ring
admits one (Scholze, *Étale cohomology of diamonds*, Lemma 3.10), and they are the parameters with
which the tilt $`R^\flat`, the sharp map and the spectral norm of a perfectoid Tate ring are set up:
the roots give a pseudouniformiser of the tilt, and the powers $`\varpi^q` with
$`q \in \mathbb{Z}[1/p]` measure elements of $`R`.

This file sets up the root system. Every root $`\varpi^{1 / p^n}` is again a pseudouniformiser in
$`R^\circ`
({forward (full := TauCeti.Perfectoid.PseudoUniformizerRoots.isPseudoUniformizer_root)}`PseudoUniformizerRoots.isPseudoUniformizer_root`),
and its $`p`-th power still divides $`p` in $`R^\circ`. For $`m : \mathbb{Z}` and $`n : \mathbb{N}`
the unit
{forward (full := TauCeti.Perfectoid.PseudoUniformizerRoots.zpow)}`PseudoUniformizerRoots.zpow`
applied to ϖ, m and n, that is $`\varpi^{m / p^n}` depends only on the fraction $`m / p^n`
({forward (full := TauCeti.Perfectoid.PseudoUniformizerRoots.zpow_eq_zpow)}`PseudoUniformizerRoots.zpow_eq_zpow`),
is additive in the exponent, lies in $`R^\circ` for $`m \ge 0` and is a pseudouniformiser for
$`m > 0`.

In characteristic $`p` the roots are determined by $`\varpi` as soon as $`R` is reduced, as
perfectoid Tate rings are; if $`R` is moreover perfect, every pseudouniformiser has compatible
roots, so the structure is equivalent to the choice of a pseudouniformiser
({forward (full := TauCeti.Perfectoid.PseudoUniformizerRoots.equivOfPerfectRing)}`PseudoUniformizerRoots.equivOfPerfectRing`).

## Main definitions

* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots` p R: pseudouniformisers of $`R` with
  compatible $`p`-power roots whose $`p`-th power divides $`p` in $`R^\circ`.
* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.ofPowerBounded`: the structure given by a
  compatible system of $`p`-power roots in $`R^\circ`.
* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.root`: the root $`\varpi^{1 / p^n}`, and
  {forward (full := TauCeti.Perfectoid.PseudoUniformizerRoots.rootPB)}`PseudoUniformizerRoots.rootPB`:
  the same root as an element of $`R^\circ`.
* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.rootsPB`: the roots as a compatible system in
  $`R^\circ`.
* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.zpow`: the unit $`\varpi^{m / p^n}` of $`R`.
* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.equivOfPerfectRing`: in a perfect ring of
  characteristic $`p`, the structure is the choice of a pseudouniformiser.

## Main results

* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.isPseudoUniformizer_root`: every root is a
  pseudouniformiser.
* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.rootPB_pow_dvd`: the $`p`-th power of every
  root divides $`p` in $`R^\circ`.
* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.flat_span_range_rootPB`: the ideal generated
  by the roots in $`R^\circ` is flat, even when $`R` has zero divisors.
* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.zpow_eq_zpow`: $`\varpi^{m / p^n}` depends
  only on $`m / p^n`.
* {forward}`TauCeti.Perfectoid.PseudoUniformizerRoots.eq_of_root_zero_eq`: in a reduced ring of
  characteristic $`p`, the roots of $`\varpi` are unique.

## References

* P. Scholze, _Étale cohomology of diamonds_, §3, Lemma 3.10 and its proof.
* P. Scholze, _Perfectoid spaces_, Remark 3.5.
* B. Bhatt, _Lecture notes for a class on perfectoid spaces_, Lemma 6.2.2 and its proof.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid

variable (p : ℕ) (R : Type*) [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]

/-- A _pseudouniformiser with compatible {lean}`p`-power roots_ of a nonarchimedean topological ring
{lean}`R`: a compatible system $`\varpi^\flat = (\varpi^{1 / p^n})_n` of {lean}`p`-power roots, an
element of Mathlib's {lean}`Perfection R p`, whose zeroth term $`\varpi` is a pseudouniformiser with
$`\varpi^p \mid p` in $`R^\circ`. The pseudouniformiser $`\varpi` lies in $`R^\circ`, being
topologically nilpotent. -/
structure PseudoUniformizerRoots where
  /-- The compatible system $`(\varpi^{1 / p^n})_n` of {lean}`p`-power roots. -/
  roots : Perfection R p
  /-- The zeroth term $`\varpi` of the system is a pseudouniformiser. -/
  isPseudoUniformizer : IsPseudoUniformizer (Perfection.coeffMonoidHom R p 0 roots)
  /-- The {lean}`p`-th power of $`\varpi` divides {lean}`p` in $`R^\circ`. -/
  pow_dvd : (⟨Perfection.coeffMonoidHom R p 0 roots, mem_powerBoundedSubring.mpr <|
    .of_isTopologicallyNilpotent isPseudoUniformizer.isTopologicallyNilpotent⟩ :
      powerBoundedSubring R) ^ p ∣ (p : powerBoundedSubring R)

namespace PseudoUniformizerRoots

variable {p R} (ϖ : PseudoUniformizerRoots p R)

/-- The root $`\varpi^{1 / p^n}`: the {lean}`n`-th term of the compatible system. The
pseudouniformiser itself is {lean}`ϖ.root 0`. -/
def root (n : ℕ) : R :=
  Perfection.coeffMonoidHom R p n ϖ.roots

/-- The coordinates of the compatible system are the roots. -/
@[simp]
theorem coeffMonoidHom_roots (n : ℕ) : Perfection.coeffMonoidHom R p n ϖ.roots = ϖ.root n :=
  (rfl)

/-- A pseudouniformiser with compatible roots is determined by its roots. -/
@[ext]
theorem ext {ϖ ϖ' : PseudoUniformizerRoots p R} (h : ∀ n, ϖ.root n = ϖ'.root n) : ϖ = ϖ' := by
  have hr : ϖ.roots = ϖ'.roots := Perfection.extMonoid h
  cases ϖ
  cases ϖ'
  cases hr
  rfl

/-- Each root is the {lean}`p`-th power of the next one. -/
@[simp]
theorem root_succ_pow (n : ℕ) : ϖ.root (n + 1) ^ p = ϖ.root n :=
  Perfection.coeffMonoidHom_pow_p' ϖ.roots n

/-- $`(\varpi^{1 / p^{m + n}})^{p^n} = \varpi^{1 / p^m}`. -/
@[simp]
theorem root_add_pow (m n : ℕ) : ϖ.root (m + n) ^ p ^ n = ϖ.root m :=
  Perfection.coeffMonoidHom_pow_p_pow' ϖ.roots m n

/-- $`(\varpi^{1 / p^n})^{p^n} = \varpi`. -/
@[simp]
theorem root_pow (n : ℕ) : ϖ.root n ^ p ^ n = ϖ.root 0 :=
  Perfection.coeffMonoidHom_pow_p_pow_self ϖ.roots n

/-- The zeroth root is the pseudouniformiser {lean}`ϖ`. -/
theorem isPseudoUniformizer_root_zero : IsPseudoUniformizer (ϖ.root 0) :=
  ϖ.isPseudoUniformizer

section OfPowerBounded

variable (ψ : Perfection (powerBoundedSubring R) p)
  (hψ : IsPseudoUniformizer (Perfection.coeffMonoidHom (powerBoundedSubring R) p 0 ψ : R))
  (hdvd : Perfection.coeffMonoidHom (powerBoundedSubring R) p 0 ψ ^ p ∣ (p : powerBoundedSubring R))

/-- The pseudouniformiser with compatible roots given by a compatible system {lean}`ψ` of
{lean}`p`-power roots in $`R^\circ` whose zeroth term is a pseudouniformiser with {lean}`p`-th power
dividing {lean}`p` in $`R^\circ`. -/
def ofPowerBounded : PseudoUniformizerRoots p R where
  roots := Perfection.mapMonoidHom p
    ((powerBoundedSubring R).subtype : powerBoundedSubring R →* R) ψ
  isPseudoUniformizer := hψ
  pow_dvd := hdvd

/-- The roots of {lean}`ofPowerBounded ψ` are the terms of {lean}`ψ`. -/
@[simp]
theorem root_ofPowerBounded (n : ℕ) :
    (ofPowerBounded ψ hψ hdvd).root n =
      (Perfection.coeffMonoidHom (powerBoundedSubring R) p n ψ : R) :=
  (rfl)

end OfPowerBounded

/-- *Every root $`\varpi^{1 / p^n}` is a pseudouniformiser*: its $`p^n`-th power {lean}`ϖ` is a
topologically nilpotent unit. For $`p = 0` every root is $`\varpi = 1`. -/
theorem isPseudoUniformizer_root (n : ℕ) : IsPseudoUniformizer (ϖ.root n) := by
  rcases eq_or_ne p 0 with rfl | hp
  · have h1 (m : ℕ) : ϖ.root m = 1 := by simpa using (ϖ.root_succ_pow m).symm
    simpa [h1] using ϖ.isPseudoUniformizer_root_zero
  have hn : p ^ n ≠ 0 := pow_ne_zero n hp
  have h := ϖ.isPseudoUniformizer_root_zero
  rw [← ϖ.root_pow n] at h
  exact isPseudoUniformizer_iff.mpr ⟨(isUnit_pow_iff hn).mp h.isUnit,
    (isTopologicallyNilpotent_pow_iff hn).mp h.isTopologicallyNilpotent⟩

/-- The root $`\varpi^{1 / p^n}` as an element of the power-bounded subring $`R^\circ`. -/
def rootPB (n : ℕ) : powerBoundedSubring R :=
  ⟨ϖ.root n, mem_powerBoundedSubring.mpr <|
    .of_isTopologicallyNilpotent (ϖ.isPseudoUniformizer_root n).isTopologicallyNilpotent⟩

/-- The root in $`R^\circ` has underlying element the root in {lean}`R`. -/
@[simp, norm_cast]
theorem coe_rootPB (n : ℕ) : (ϖ.rootPB n : R) = ϖ.root n :=
  (rfl)

/-- In $`R^\circ`, the roots of {lean}`ofPowerBounded ψ` are the terms of {lean}`ψ`. -/
@[simp]
theorem rootPB_ofPowerBounded (ψ : Perfection (powerBoundedSubring R) p)
    (hψ : IsPseudoUniformizer (Perfection.coeffMonoidHom (powerBoundedSubring R) p 0 ψ : R))
    (hdvd : Perfection.coeffMonoidHom (powerBoundedSubring R) p 0 ψ ^ p ∣
      (p : powerBoundedSubring R)) (n : ℕ) :
    (ofPowerBounded ψ hψ hdvd).rootPB n = Perfection.coeffMonoidHom (powerBoundedSubring R) p n ψ :=
  (rfl)

/-- In $`R^\circ`, each root is the {lean}`p`-th power of the next one. -/
@[simp]
theorem rootPB_succ_pow (n : ℕ) : ϖ.rootPB (n + 1) ^ p = ϖ.rootPB n :=
  Subtype.ext (by simp)

/-- In $`R^\circ`, $`(\varpi^{1 / p^{m + n}})^{p^n} = \varpi^{1 / p^m}`. -/
@[simp]
theorem rootPB_add_pow (m n : ℕ) : ϖ.rootPB (m + n) ^ p ^ n = ϖ.rootPB m :=
  Subtype.ext (by simp)

/-- In $`R^\circ`, $`(\varpi^{1 / p^n})^{p^n} = \varpi`. -/
@[simp]
theorem rootPB_pow (n : ℕ) : ϖ.rootPB n ^ p ^ n = ϖ.rootPB 0 :=
  Subtype.ext (by simp)

/-- In $`R^\circ`, a deeper root divides a shallower one: $`\varpi^{1 / p^n} \mid \varpi^{1 / p^m}`
for $`m \le n`. -/
theorem rootPB_dvd_rootPB {m n : ℕ} (h : m ≤ n) : ϖ.rootPB n ∣ ϖ.rootPB m :=
  dvd_of_compatible_roots (r := ϖ.rootPB) ϖ.rootPB_succ_pow h

/-- *The {lean}`p`-th power of every root divides {lean}`p` in $`R^\circ`.* -/
theorem rootPB_pow_dvd (n : ℕ) : ϖ.rootPB n ^ p ∣ (p : powerBoundedSubring R) :=
  (pow_dvd_pow_of_dvd (ϖ.rootPB_dvd_rootPB n.zero_le) p).trans ϖ.pow_dvd

/-- The roots $`\varpi^{1 / p^n}` as a compatible system in $`R^\circ`, an element of
{lean}`Perfection (powerBoundedSubring R) p`. -/
def rootsPB : Perfection (powerBoundedSubring R) p :=
  ⟨ϖ.rootPB, ϖ.rootPB_succ_pow⟩

/-- The coordinates of the compatible system in $`R^\circ` are the roots in $`R^\circ`. -/
@[simp]
theorem coeffMonoidHom_rootsPB (n : ℕ) :
    Perfection.coeffMonoidHom (powerBoundedSubring R) p n ϖ.rootsPB = ϖ.rootPB n :=
  (rfl)

/-- Every coordinate of the compatible system in $`R^\circ` is a pseudouniformiser. -/
theorem isPseudoUniformizer_coeffMonoidHom_rootsPB (n : ℕ) :
    IsPseudoUniformizer (Perfection.coeffMonoidHom (powerBoundedSubring R) p n ϖ.rootsPB : R) :=
  ϖ.isPseudoUniformizer_root n

/-- The ideal of $`R^\circ` generated by the compatible roots of a pseudouniformiser is flat. No
uniformity, completeness or reducedness hypothesis is needed: each root is a unit in {lean}`R`, and
therefore a nonzerodivisor in $`R^\circ`. For $`p = 0` every root is $`1`, and the ideal is the unit
ideal. -/
theorem flat_span_range_rootPB :
    Module.Flat (powerBoundedSubring R) (Ideal.span (Set.range ϖ.rootPB)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- at `p = 0` every root is `1`, so the ideal is the unit ideal
    have h1 : ϖ.rootPB 0 = 1 := by simpa using (ϖ.rootPB_succ_pow 0).symm
    have htop : Ideal.span (Set.range ϖ.rootPB) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) (h1 ▸ isUnit_one)
    rw [htop]
    exact Module.Flat.of_linearEquiv Submodule.topEquiv
  have : NeZero p := ⟨hp⟩
  have hreg : IsSMulRegular (powerBoundedSubring R) (ϖ.rootPB 0) := by
    intro x y h
    apply Subtype.ext
    exact (ϖ.isPseudoUniformizer_root_zero.isUnit.isRegular.left)
      (congrArg (Subtype.val : powerBoundedSubring R → R) h)
  exact ϖ.rootsPB.flat_span_range_of_isSMulRegular hreg

/-- The root $`\varpi^{1 / p^n}` as a unit of {lean}`R`. -/
noncomputable def unitRoot (n : ℕ) : Rˣ :=
  (ϖ.isPseudoUniformizer_root n).isUnit.unit

/-- The root as a unit has underlying element the root. -/
@[simp, norm_cast]
theorem coe_unitRoot (n : ℕ) : (ϖ.unitRoot n : R) = ϖ.root n :=
  (ϖ.isPseudoUniformizer_root n).isUnit.unit_spec

/-- As units, each root is the {lean}`p`-th power of the next one. -/
@[simp]
theorem unitRoot_succ_pow (n : ℕ) : ϖ.unitRoot (n + 1) ^ p = ϖ.unitRoot n :=
  Units.ext (by simp)

/-- The unit $`\varpi^{m / p^n}` of {lean}`R`, the {lean}`m`-th power of the root
$`\varpi^{1 / p^n}`. It depends only on the fraction $`m / p^n \in \mathbb{Z}[1/p]`
({forward}`zpow_eq_zpow`). -/
noncomputable def zpow (m : ℤ) (n : ℕ) : Rˣ :=
  ϖ.unitRoot n ^ m

/-- Unfolding lemma for {name}`zpow`. -/
theorem zpow_def (m : ℤ) (n : ℕ) : ϖ.zpow m n = ϖ.unitRoot n ^ m :=
  (rfl)

/-- For a natural exponent, $`\varpi^{m / p^n}` is the {lean}`m`-th power of the root. -/
@[simp, norm_cast]
theorem coe_zpow_natCast (m n : ℕ) : (ϖ.zpow m n : R) = ϖ.root n ^ m := by
  simp [zpow_def]

/-- $`\varpi^{0 / p^n} = 1`. -/
@[simp]
theorem zpow_zero (n : ℕ) : ϖ.zpow 0 n = 1 :=
  _root_.zpow_zero _

/-- $`\varpi^{1 / p^n}` is the root. -/
@[simp]
theorem zpow_one (n : ℕ) : ϖ.zpow 1 n = ϖ.unitRoot n :=
  _root_.zpow_one _

/-- $`\varpi^{(m + m') / p^n} = \varpi^{m / p^n} \cdot \varpi^{m' / p^n}`. -/
theorem zpow_add (m m' : ℤ) (n : ℕ) : ϖ.zpow (m + m') n = ϖ.zpow m n * ϖ.zpow m' n :=
  _root_.zpow_add _ m m'

/-- $`\varpi^{-m / p^n}` is the inverse of $`\varpi^{m / p^n}`. -/
@[simp]
theorem zpow_neg (m : ℤ) (n : ℕ) : ϖ.zpow (-m) n = (ϖ.zpow m n)⁻¹ :=
  _root_.zpow_neg _ m

/-- Passing to the next root: $`\varpi^{m p / p^{n + 1}} = \varpi^{m / p^n}`. -/
@[simp]
theorem zpow_mul_p (m : ℤ) (n : ℕ) : ϖ.zpow (m * p) (n + 1) = ϖ.zpow m n := by
  rw [zpow_def, zpow_def, mul_comm, zpow_mul, zpow_natCast, unitRoot_succ_pow]

/-- Passing to deeper roots: $`\varpi^{m p^k / p^{n + k}} = \varpi^{m / p^n}`. -/
theorem zpow_mul_pow (m : ℤ) (n k : ℕ) : ϖ.zpow (m * p ^ k) (n + k) = ϖ.zpow m n := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pow_succ, ← mul_assoc, zpow_mul_p, ih]

/-- *$`\varpi^{m / p^n}` depends only on the fraction $`m / p^n`.* -/
theorem zpow_eq_zpow {m m' : ℤ} {n n' : ℕ} (h : m * p ^ n' = m' * p ^ n) :
    ϖ.zpow m n = ϖ.zpow m' n' := by
  rw [← ϖ.zpow_mul_pow m n n', ← ϖ.zpow_mul_pow m' n' n, h, add_comm]

/-- $`(\varpi^{m / p^n})^{p^n} = \varpi^m`. -/
@[simp]
theorem zpow_pow (m : ℤ) (n : ℕ) : ϖ.zpow m n ^ p ^ n = ϖ.zpow m 0 := by
  rw [zpow_def, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_def]
  simpa using ϖ.zpow_mul_pow m 0 n

/-- For $`m \ge 0`, $`\varpi^{m / p^n}` lies in $`R^\circ`. -/
theorem zpow_mem_powerBoundedSubring {m : ℤ} (hm : 0 ≤ m) (n : ℕ) :
    (ϖ.zpow m n : R) ∈ powerBoundedSubring R := by
  lift m to ℕ using hm
  rw [coe_zpow_natCast, ← coe_rootPB]
  exact pow_mem (ϖ.rootPB n).property m

/-- For $`m > 0`, $`\varpi^{m / p^n}` is a pseudouniformiser. -/
theorem isPseudoUniformizer_zpow {m : ℤ} (hm : 0 < m) (n : ℕ) :
    IsPseudoUniformizer (ϖ.zpow m n : R) := by
  lift m to ℕ using hm.le
  refine isPseudoUniformizer_iff.mpr ⟨Units.isUnit _, ?_⟩
  rw [coe_zpow_natCast]
  exact (ϖ.isPseudoUniformizer_root n).isTopologicallyNilpotent.pow (by omega)

end PseudoUniformizerRoots

section Frobenius

namespace PseudoUniformizerRoots

variable {p R}

/-- *In a reduced ring of exponential characteristic {lean}`p`, the compatible roots of {lean}`ϖ`
are unique*: Frobenius is injective, so each root is determined by the previous one. This applies to
perfectoid Tate rings of characteristic {lean}`p`, which are reduced. -/
theorem eq_of_root_zero_eq [ExpChar R p] [IsReduced R] {ϖ ϖ' : PseudoUniformizerRoots p R}
    (h : ϖ.root 0 = ϖ'.root 0) : ϖ = ϖ' := by
  ext n
  induction n with
  | zero => exact h
  | succ n ih =>
    refine frobenius_inj R p ?_
    simpa [frobenius_def] using ih

variable (p R) [Fact p.Prime] [CharP R p] [PerfectRing R p]

/-- *In a perfect ring of characteristic {lean}`p`, a pseudouniformiser with compatible roots is the
choice of a pseudouniformiser*: every pseudouniformiser $`\varpi` has the unique compatible system
$`(\varpi^{1 / p^n})_n` of {lean}`p`-power roots given by inverting Frobenius, and
$`\varpi^p \mid p = 0` holds automatically. -/
noncomputable def equivOfPerfectRing :
    PseudoUniformizerRoots p R ≃ {ϖ : R // IsPseudoUniformizer ϖ} where
  toFun ϖ := ⟨ϖ.root 0, ϖ.isPseudoUniformizer⟩
  invFun ϖ :=
    { roots := Perfection.liftMonoidHom p R R (MonoidHom.id R) ϖ
      isPseudoUniformizer := by simpa using ϖ.property
      pow_dvd := by
        have hp : (p : powerBoundedSubring R) = 0 := Subtype.ext (CharP.cast_eq_zero R p)
        rw [hp]
        exact dvd_zero _ }
  left_inv ϖ := by
    have := isReduced_of_perfectRing R p
    exact eq_of_root_zero_eq (by simp [← coeffMonoidHom_roots])
  right_inv ϖ := Subtype.ext (by simp [← coeffMonoidHom_roots])

/-- The pseudouniformiser chosen by {name}`equivOfPerfectRing` is the zeroth root. -/
@[simp]
theorem coe_equivOfPerfectRing_apply (ϖ : PseudoUniformizerRoots p R) :
    (equivOfPerfectRing p R ϖ : R) = ϖ.root 0 :=
  (rfl)

/-- The compatible roots attached to a pseudouniformiser {lean}`ϖ` by {name}`equivOfPerfectRing`
start at {lean}`ϖ`. -/
@[simp]
theorem root_zero_equivOfPerfectRing_symm_apply (ϖ : {ϖ : R // IsPseudoUniformizer ϖ}) :
    ((equivOfPerfectRing p R).symm ϖ).root 0 = ϖ := by
  rw [← coe_equivOfPerfectRing_apply, Equiv.apply_symm_apply]

end PseudoUniformizerRoots

end Frobenius

end TauCeti.Perfectoid
