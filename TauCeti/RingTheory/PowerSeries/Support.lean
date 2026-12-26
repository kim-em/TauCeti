/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
import scripts.DocRoles

set_option doc.verso true

/-!
# Power series supported on multiples of $`d`

A power series is _supported on multiples of $`d`_ when every coefficient at an index not
divisible by $`d` vanishes. The condition is preserved by the module operations, so the series
satisfying it form a submodule, and — over a commutative ring — they are exactly what the
substitution $`q \mapsto q^d` ({name}`PowerSeries.expand`) produces.

That last statement is an equality of submodules, proved in both directions. The inclusion the
modular-form applications actually use is the easy one, that a level-raise _is_ supported; the
converse recovers the series substituted into, as {name}`PowerSeries.mk` of
$`n \mapsto \operatorname{coeff}(P, d n)`, and is what makes the description of the supported
submodule complete rather than one-sided.

Nothing here mentions a modular form: the predicate is about power series over any type with a zero,
and the modular-form consequences live in
{module -checked}`TauCeti.NumberTheory.ModularForms.Degeneracy` and
{module -checked}`TauCeti.NumberTheory.ModularForms.Newforms.QSupport`, the latter obtaining its
submodule of cusp forms by pulling {forward}`PowerSeries.supportedOnDvdSubmodule` back along the
$`q`-expansion.

## Main definitions

* {forward}`PowerSeries.IsSupportedOnDvd`: the support condition on a power series.
* {forward}`PowerSeries.supportedOnDvdSubmodule`: the same condition bundled as a submodule.

## Main results

* {forward}`PowerSeries.IsSupportedOnDvd.add`, {forward}`PowerSeries.IsSupportedOnDvd.smul`,
  {forward}`PowerSeries.IsSupportedOnDvd.neg`, {forward}`PowerSeries.IsSupportedOnDvd.sub`: the
  condition is preserved by the module operations, and {forward}`PowerSeries.IsSupportedOnDvd.one`,
  {forward}`PowerSeries.IsSupportedOnDvd.mul` by the ring ones.
* {forward}`PowerSeries.isSupportedOnDvd_expand`: the substitution $`q \mapsto q^d` lands in the
  supported series. This is the direction the modular-form applications use, so every
  $`q \mapsto q^d` statement about a $`q`-expansion reduces to it.
* {forward}`PowerSeries.IsSupportedOnDvd.expand_mk_coeff_mul` and
  {forward}`PowerSeries.isSupportedOnDvd_iff_exists_expand`: the converse, with the series
  substituted into given explicitly, and the resulting characterisation — a series is supported on
  multiples of $`d` exactly when it is a $`q \mapsto q^d` substitution.
* {forward}`PowerSeries.range_expand_eq_supportedOnDvdSubmodule`: the same characterisation in
  submodule form, an equality rather than a containment.

## Typeclass assumptions

Each declaration assumes only what its own operation needs, which is worth recording because the
coefficient condition invites a uniform {forward_lean}`[Semiring R]`:

* the predicate and {forward (full := PowerSeries.IsSupportedOnDvd.zero)}`zero` need only
  {forward_lean}`[Zero R]`. {forward_lean}`PowerSeries R` is {forward_lean}`(Unit →₀ ℕ) → R`, so the
  condition is stated by evaluating that function. Going through {name}`PowerSeries.coeff` instead —
  a bundled $`R`-linear map — would force a semiring here and on every lemma below;
* {forward (full := PowerSeries.IsSupportedOnDvd.add)}`add` needs {forward_lean}`[AddMonoid R]` and
  {forward (full := PowerSeries.IsSupportedOnDvd.neg)}`neg`,
  {forward (full := PowerSeries.IsSupportedOnDvd.sub)}`sub` need {forward_lean}`[AddGroup R]`: those
  are exactly where Mathlib puts $`+` and $`-` on {forward_lean}`MvPowerSeries σ R`;
* {forward (full := PowerSeries.IsSupportedOnDvd.smul)}`smul` needs {name}`Semiring` $`S`,
  {name}`AddCommMonoid` $`R` and {name}`Module` $`S` $`R`, Mathlib's only scalar action on power
  series;
* {forward (full := PowerSeries.IsSupportedOnDvd.one)}`one` and
  {forward (full := PowerSeries.IsSupportedOnDvd.mul)}`mul` need {forward_lean}`[Semiring R]`,
  since they are about the ring operations, and the {name (full := PowerSeries.expand)}`expand`
  lemmas need {forward_lean}`[CommRing R]`, since {name}`PowerSeries.expand` is an $`R`-algebra
  homomorphism defined only there.

{forward (full := PowerSeries.isSupportedOnDvd_iff)}`isSupportedOnDvd_iff` restates the predicate
through {name (full := PowerSeries.coeff)}`coeff` for the semiring consumers, which is how every use
site spells it.

## Provenance

{forward (full := PowerSeries.IsSupportedOnDvd)}`IsSupportedOnDvd` and its closure lemmas
{forward (full := PowerSeries.IsSupportedOnDvd.zero)}`zero`,
{forward (full := PowerSeries.IsSupportedOnDvd.add)}`add`,
{forward (full := PowerSeries.IsSupportedOnDvd.smul)}`smul`,
{forward (full := PowerSeries.IsSupportedOnDvd.neg)}`neg`,
{forward (full := PowerSeries.IsSupportedOnDvd.sub)}`sub`,
{forward (full := PowerSeries.IsSupportedOnDvd.one)}`one` are adapted from the AINTLIB
LeanModularForms project (Chris Birkbeck, [github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at
commit [2baa76f74][AINTLIB-2baa76f], file
[projects/LeanModularForms/LeanModularForms/Eigenforms/AtkinLehner.lean][AtkinLehner]. The source
states them over $`\mathbb{C}`, inside its HeckeRing.GL2.AtkinLehner namespace; here each is
stated over the weakest coefficient structure its own operation needs — the predicate and
{forward (full := PowerSeries.IsSupportedOnDvd.zero)}`zero` over {forward_lean}`[Zero R]`,
{forward (full := PowerSeries.IsSupportedOnDvd.add)}`add` over {forward_lean}`[AddMonoid R]`,
{forward (full := PowerSeries.IsSupportedOnDvd.neg)}`neg` and
{forward (full := PowerSeries.IsSupportedOnDvd.sub)}`sub` over {forward_lean}`[AddGroup R]`,
{forward (full := PowerSeries.IsSupportedOnDvd.smul)}`smul` over a module,
{forward (full := PowerSeries.IsSupportedOnDvd.one)}`one` and
{forward (full := PowerSeries.IsSupportedOnDvd.mul)}`mul` over {forward_lean}`[Semiring R]` — and
they are placed in the {name}`PowerSeries` namespace under RingTheory/ accordingly, since nothing
in them mentions a modular form. The modular-form consequences the source draws from them are in
{module -checked}`TauCeti.NumberTheory.ModularForms.Degeneracy`.

The {name (full := PowerSeries.expand)}`expand` characterisation has no counterpart in the source,
which reaches the same conclusions by a coefficient computation at each use site.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[AtkinLehner]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/Eigenforms/AtkinLehner.lean
-/

public section

namespace PowerSeries

/-! # Pointwise evaluation

{forward_lean}`PowerSeries R` unfolds to {forward_lean}`(Unit →₀ ℕ) → R` and carries exactly the
pointwise algebraic structure, but it is a semireducible definition, so Mathlib's
{name}`Pi.add_apply` and its siblings do not match against it. The four lemmas below record that
pointwise behaviour once and for all, so the closure proofs further down are ordinary rewrites
instead of restating the same definitional equality inline at each use. They are private: a consumer
with a semiring available works through {name}`PowerSeries.coeff`, whose {tactic}`simp` lemmas cover
this already. -/

private theorem apply_add {R : Type*} [AddMonoid R] (P Q : PowerSeries R) (x : Unit →₀ ℕ) :
    (P + Q) x = P x + Q x := rfl

private theorem apply_smul {R S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] (c : S)
    (P : PowerSeries R) (x : Unit →₀ ℕ) : (c • P) x = c • P x := rfl

private theorem apply_neg {R : Type*} [AddGroup R] (P : PowerSeries R) (x : Unit →₀ ℕ) :
    (-P) x = -P x := rfl

private theorem apply_sub {R : Type*} [AddGroup R] (P Q : PowerSeries R) (x : Unit →₀ ℕ) :
    (P - Q) x = P x - Q x := rfl

/-- A power series is *supported on multiples of {lean}`d`* when its coefficient at every index
not divisible by {lean}`d` vanishes.

Stated by evaluating the underlying coefficient function — {lean}`PowerSeries R` is
{lean}`(Unit →₀ ℕ) → R` — rather than through {name}`PowerSeries.coeff`, which is a bundled
{lean}`R`-linear map and would impose {lean}`[Semiring R]` on the predicate and on every closure
lemma below. Only the operation each lemma is about is then assumed: {lean}`[AddMonoid R]` for
{forward (full := PowerSeries.IsSupportedOnDvd.add)}`add`, {lean}`[AddGroup R]` for
{forward (full := PowerSeries.IsSupportedOnDvd.neg)}`neg` and
{forward (full := PowerSeries.IsSupportedOnDvd.sub)}`sub`, a semiring only where multiplication
genuinely enters. {forward}`isSupportedOnDvd_iff` is the {name}`coeff` form, for use once there is a
semiring to state it in. -/
def IsSupportedOnDvd {R : Type*} [Zero R] (d : ℕ) (P : PowerSeries R) : Prop :=
  ∀ n : ℕ, ¬ d ∣ n → P (Finsupp.single () n) = 0

/-- {name}`IsSupportedOnDvd` in the {name}`PowerSeries.coeff` spelling, which is how every consumer
states it. Definitionally the same condition: {name (full := PowerSeries.coeff)}`coeff` at $`n` is
evaluation at {name}`Finsupp.single` applied to $`()` and $`n`. -/
theorem isSupportedOnDvd_iff {R : Type*} [Semiring R] {d : ℕ} {P : PowerSeries R} :
    IsSupportedOnDvd d P ↔ ∀ n : ℕ, ¬ d ∣ n → P.coeff n = 0 := (Iff.rfl)

namespace IsSupportedOnDvd

variable {R S : Type*} {d : ℕ} {P Q : PowerSeries R}

@[simp]
theorem zero [Zero R] (d : ℕ) : IsSupportedOnDvd d (0 : PowerSeries R) := fun _ _ ↦ rfl

theorem add [AddMonoid R] (hP : IsSupportedOnDvd d P) (hQ : IsSupportedOnDvd d Q) :
    IsSupportedOnDvd d (P + Q) := fun n hn ↦ by
  rw [apply_add, hP n hn, hQ n hn, zero_add]

theorem smul [Semiring S] [AddCommMonoid R] [Module S R] (c : S) (hP : IsSupportedOnDvd d P) :
    IsSupportedOnDvd d (c • P) := fun n hn ↦ by
  rw [apply_smul, hP n hn, smul_zero]

theorem neg [AddGroup R] (hP : IsSupportedOnDvd d P) : IsSupportedOnDvd d (-P) := fun n hn ↦ by
  rw [apply_neg, hP n hn, neg_zero]

theorem sub [AddGroup R] (hP : IsSupportedOnDvd d P) (hQ : IsSupportedOnDvd d Q) :
    IsSupportedOnDvd d (P - Q) := fun n hn ↦ by
  rw [apply_sub, hP n hn, hQ n hn, sub_zero]

/-- The constant power series $`1` is supported on multiples of any {lean}`d`: its only nonzero
coefficient sits at $`0`, which every {lean}`d` divides. -/
@[simp]
theorem one [Semiring R] (d : ℕ) : IsSupportedOnDvd d (1 : PowerSeries R) :=
  isSupportedOnDvd_iff.2 fun n hn ↦ by
    simp [coeff_one, show n ≠ 0 by rintro rfl; exact hn (dvd_zero d)]

/-- *The condition is closed under multiplication.*

Both hypotheses are needed, and one-sidedness fails already over $`\mathbb{N}`: $`1` is supported on
multiples of $`2` while $`1 \cdot X = X` is not. The coefficient semiring has to be named — over the
trivial one $`X = 0`, which _is_ supported. -/
theorem mul [Semiring R] (hP : IsSupportedOnDvd d P) (hQ : IsSupportedOnDvd d Q) :
    IsSupportedOnDvd d (P * Q) :=
  isSupportedOnDvd_iff.2 fun n hn ↦ by
    -- In each term `aᵢ · bⱼ` with `i + j = n`, if `d ∣ i` then `d ∤ j`, since otherwise `d ∣ n`.
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hi : d ∣ x.1
    · rw [isSupportedOnDvd_iff.1 hQ x.2 fun hj ↦ hn (hx ▸ hi.add hj), mul_zero]
    · rw [isSupportedOnDvd_iff.1 hP x.1 hi, zero_mul]

end IsSupportedOnDvd

/-- The submodule of power series supported on multiples of {lean}`d`. This is the bundled form of
{name}`IsSupportedOnDvd`; its closure proofs are exactly the lemmas above. -/
def supportedOnDvdSubmodule (R : Type*) [Semiring R] (d : ℕ) : Submodule R (PowerSeries R) where
  carrier := {P | IsSupportedOnDvd d P}
  zero_mem' := IsSupportedOnDvd.zero d
  add_mem' hP hQ := hP.add hQ
  smul_mem' c _ hP := hP.smul c

@[simp]
theorem mem_supportedOnDvdSubmodule {R : Type*} [Semiring R] {d : ℕ} {P : PowerSeries R} :
    P ∈ supportedOnDvdSubmodule R d ↔ IsSupportedOnDvd d P := (Iff.rfl)

section Expand

variable {R : Type*} [CommRing R] {d : ℕ}

/-- *Substituting $`q \mapsto q^d` lands in the supported series.* Every coefficient of
{name}`PowerSeries.expand` with $`d` sits at a multiple of {lean}`d`, which is the defining
condition. This is the bridge that turns a $`q \mapsto q^d` description of a series into the support
condition, so the support statements downstream never repeat the coefficient computation. -/
theorem isSupportedOnDvd_expand (hd : d ≠ 0) (P : PowerSeries R) :
    IsSupportedOnDvd d (P.expand d hd) := fun _ hn ↦ coeff_expand_of_not_dvd d hd P hn

/-- *Every supported series is a substitution $`q \mapsto q^d`*, the converse of
{name}`PowerSeries.isSupportedOnDvd_expand`, with the series substituted into given explicitly: it
is {lean}`PowerSeries.mk fun n ↦ P.coeff (d * n)`, the series of the coefficients of {lean}`P` at
multiples of {lean}`d`. -/
theorem IsSupportedOnDvd.expand_mk_coeff_mul (hd : d ≠ 0) {P : PowerSeries R}
    (hP : IsSupportedOnDvd d P) : expand d hd (mk fun n ↦ P.coeff (d * n)) = P := by
  ext n
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_expand_mul, coeff_mk]
  · rw [coeff_expand_of_not_dvd d hd _ h, isSupportedOnDvd_iff.1 hP n h]

/-- *Being supported on multiples of {lean}`d` is exactly being a substitution $`q \mapsto q^d`.*
The two directions are {name}`PowerSeries.IsSupportedOnDvd.expand_mk_coeff_mul` and
{name}`PowerSeries.isSupportedOnDvd_expand`. -/
theorem isSupportedOnDvd_iff_exists_expand (hd : d ≠ 0) (P : PowerSeries R) :
    IsSupportedOnDvd d P ↔ ∃ Q, expand d hd Q = P :=
  ⟨fun hP ↦ ⟨_, hP.expand_mk_coeff_mul hd⟩, fun ⟨_, hQ⟩ ↦ hQ ▸ isSupportedOnDvd_expand hd _⟩

/-- *The range of {name}`PowerSeries.expand` with $`d` is the supported submodule*, the bundled form
of {name}`PowerSeries.isSupportedOnDvd_iff_exists_expand`. {name}`expand` is an {name}`AlgHom`, so
the range is taken of its underlying linear map. -/
theorem range_expand_eq_supportedOnDvdSubmodule (hd : d ≠ 0) :
    LinearMap.range (expand (R := R) d hd).toLinearMap = supportedOnDvdSubmodule R d :=
  SetLike.ext fun P ↦ (isSupportedOnDvd_iff_exists_expand hd P).symm

end Expand

end PowerSeries

end
