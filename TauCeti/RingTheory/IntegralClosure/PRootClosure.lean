/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import TauCeti.RingTheory.Perfection
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-root closure and the complete integral closure away from an element

Let $`S` be an $`R`-algebra and $`p` a natural number. A subalgebra $`A` of $`S` is _$`p`-root
closed_ if $`s^p \in A` forces $`s \in A`, and the _$`p`-root closure_ $`R^\dagger_S` of $`R` in
$`S` is the smallest $`p`-root closed subalgebra. For an element $`g \in R`, the _complete integral
closure away from $`g`_ $`R^*_S` consists of the $`s \in S` with $`g^m \cdot s^n \in R` for one $`m`
and all $`n`. For $`S = R[1/g]` these sit in the chain

```
R ⊆ R^†_S ⊆ R^+_S ⊆ R^*_S ⊆ completeIntegralClosure R S,
```

where $`R^+_S` is the integral closure, the second inclusion needs $`p > 0` and the last needs $`g`
to be a nonzerodivisor.
$`R^*_S` is the set of elements whose powers lie in one finitely generated $`R`-submodule of $`S`,
which is André's complete integral closure; Mathlib's {name}`completeIntegralClosure` allows any
nonzerodivisor of $`R` as multiplier.

For $`p > 1`, if $`t = t 0 \in R` carries compatible $`p`-power roots $`t (k + 1)^p = t k`, the
*root saturation* of a subalgebra $`A` is
$`t^{-1/p^\infty}A = \{s \mid t(k) \cdot s \in A \text{ for every } k\}`. For a $`p`-root closed
$`A` the root saturation is the complete integral closure of $`A` away from $`t`; in general
$`R^*_S \subseteq t^{-1/p^\infty}R^\dagger_S`, with equality as soon as $`t^N` maps $`R^\dagger_S`
into $`R`. Neither statement needs $`t` to be a nonzerodivisor or $`S` to be a localisation.

For a nonzerodivisor $`\varpi \in R`, $`R` is $`p`-root closed in $`R[1/\varpi]` exactly when
$`\varpi^p \mid x^p` forces $`\varpi \mid x` for every $`x \in R`: a $`p`-th root $`x / \varpi^n` of
an element of $`R` is rewritten with a smaller exponent $`n` by dividing $`x` by $`\varpi`. When
moreover $`\varpi^p \mid p`, this is Česnavičius–Scholze's criterion for injectivity of the
well-defined map $`R / (\varpi) \to R / (\varpi^p)`, $`x \mapsto x^p` (see
{name (scope := "TauCeti.RingTheory.Ideal.Quotient.Frobenius")}`TauCeti.frobeniusModPow_injective_iff_isPRootClosed`).

These closures are the ring-theoretic input of André's dictionary between uniform Banach algebras
and their unit balls, where $`p`-root closedness, integral closedness and complete integral
closedness of the unit ball are compared, and of the root saturation $`g^{-1/p^\infty}B^\circ` of
the unit ball of such an algebra.

## Main definitions

* {forward}`Subalgebra.IsPRootClosed`: a subalgebra is $`p`-root closed.
* {forward}`TauCeti.pRootClosure` $`p` $`R` $`S`: the $`p`-root closure of $`R` in $`S`.
* {forward}`TauCeti.awayCompleteIntegralClosure` $`g` $`S`: the complete integral closure of $`R` in
  $`S` away from $`g`.
* {forward}`Subalgebra.rootSaturation`: the root saturation of a subalgebra along compatible roots.

## Main results

* {forward}`TauCeti.pRootClosure_eq_perfectClosure`: in characteristic $`p` the $`p`-root closure
  consists of the $`s` with $`s^{p^n} \in R` for some $`n`.
* {forward}`TauCeti.pRootClosure_le_integralClosure`,
  {forward}`TauCeti.integralClosure_le_awayCompleteIntegralClosure` and
  {forward}`TauCeti.awayCompleteIntegralClosure_le_completeIntegralClosure`: the chain of
  inclusions.
* {forward}`TauCeti.mem_awayCompleteIntegralClosure_iff_exists_fg`: over $`S = R[1/g]`, membership
  in the complete integral closure away from $`g` means that all powers lie in one finitely
  generated submodule.
* {forward}`TauCeti.isPRootClosed_bot_iff_of_isLocalizationAway`: for a nonzerodivisor $`\varpi`,
  $`R` is $`p`-root closed in $`R[1/\varpi]` iff $`\varpi^p \mid x^p` forces $`\varpi \mid x` for
  every $`x \in R`.
* {forward}`TauCeti.map_pRootClosure_le` and {forward}`TauCeti.map_awayCompleteIntegralClosure_le`:
  functoriality along commutative squares.
* {forward}`Subalgebra.IsPRootClosed.restrictScalars_awayCompleteIntegralClosure_eq_rootSaturation`:
  a $`p`-root closed subalgebra has the root saturation as its complete integral closure away from
  $`t`.
* {forward}`TauCeti.awayCompleteIntegralClosure_le_rootSaturation_pRootClosure` and
  {forward}`TauCeti.awayCompleteIntegralClosure_eq_rootSaturation_pRootClosure`:
  $`R^*_S \subseteq t^{-1/p^\infty}R^\dagger_S`, with equality when
  $`R^\dagger_S \subseteq t^{-N}R`.

## References

* Y. André, _Le lemme d'Abhyankar perfectoïde_, Publ. Math. IHÉS 127 (2018), §2.3.1 (p. 15),
  §2.5.5 and Remarque 2.5.6 (pp. 26–27).
* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, arXiv:1912.10932v3, §2.1.7 and
  (2.1.7.1), p. 13.
* The proof of {forward}`TauCeti.awayCompleteIntegralClosure` being a subalgebra follows Mathlib's
  {name}`completeIntegralClosure`.
-/

public section

open scoped nonZeroDivisors

/-! ### $`p`-root closed subalgebras -/

namespace Subalgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : ℕ}

/-- A subalgebra {lean}`A` of {lean}`S` is {lean}`p`-root closed in {lean}`S` if $`s^p \in A`
implies $`s \in A` (André, _Le lemme d'Abhyankar perfectoïde_, §2.3.1). -/
def IsPRootClosed (A : Subalgebra R S) (p : ℕ) : Prop :=
  ∀ ⦃s : S⦄, s ^ p ∈ A → s ∈ A

/-- Unfolding {name}`IsPRootClosed`. -/
theorem isPRootClosed_iff {A : Subalgebra R S} :
    A.IsPRootClosed p ↔ ∀ s : S, s ^ p ∈ A → s ∈ A :=
  Iff.rfl

/-- A {lean}`p`-root closed subalgebra contains every {lean}`p`-th root of its elements. -/
theorem IsPRootClosed.mem_of_pow_mem {A : Subalgebra R S} (hA : A.IsPRootClosed p) {s : S}
    (hs : s ^ p ∈ A) : s ∈ A :=
  hA hs

/-- A {lean}`p`-root closed subalgebra contains every $`p^n`-th root of its elements. -/
theorem IsPRootClosed.mem_of_pow_pow_mem {A : Subalgebra R S} (hA : A.IsPRootClosed p) {s : S}
    {n : ℕ} (hs : s ^ p ^ n ∈ A) : s ∈ A := by
  induction n generalizing s with
  | zero => simpa using hs
  | succ n ih => exact hA (ih (by rwa [← pow_mul, ← pow_succ']))

/-- The whole algebra is {lean}`p`-root closed. -/
theorem isPRootClosed_top : (⊤ : Subalgebra R S).IsPRootClosed p :=
  fun _ _ ↦ Algebra.mem_top

/-- An intersection of {lean}`p`-root closed subalgebras is {lean}`p`-root closed. -/
theorem isPRootClosed_sInf {𝒜 : Set (Subalgebra R S)} (h𝒜 : ∀ A ∈ 𝒜, A.IsPRootClosed p) :
    (sInf 𝒜).IsPRootClosed p := fun _ hs ↦
  Algebra.mem_sInf.mpr fun A hA ↦ h𝒜 A hA (Algebra.mem_sInf.mp hs A hA)

/-- An indexed intersection of {lean}`p`-root closed subalgebras is {lean}`p`-root closed. -/
theorem isPRootClosed_iInf {ι : Sort*} {A : ι → Subalgebra R S}
    (hA : ∀ i, (A i).IsPRootClosed p) : (⨅ i, A i).IsPRootClosed p := fun _ hs ↦
  Algebra.mem_iInf.mpr fun i ↦ hA i (Algebra.mem_iInf.mp hs i)

/-- The intersection of two {lean}`p`-root closed subalgebras is {lean}`p`-root closed. -/
theorem IsPRootClosed.inf {A B : Subalgebra R S} (hA : A.IsPRootClosed p)
    (hB : B.IsPRootClosed p) : (A ⊓ B).IsPRootClosed p := fun _ hs ↦
  ⟨hA hs.1, hB hs.2⟩

/-- The preimage of a {lean}`p`-root closed subalgebra is {lean}`p`-root closed. -/
theorem IsPRootClosed.comap {T : Type*} [CommRing T] [Algebra R T] {A : Subalgebra R S}
    (hA : A.IsPRootClosed p) (f : T →ₐ[R] S) : (A.comap f).IsPRootClosed p := fun s hs ↦ by
  rw [mem_comap, map_pow] at hs
  exact hA hs

/-- Restricting scalars does not change {lean}`p`-root closedness. -/
@[simp]
theorem isPRootClosed_restrictScalars {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' S]
    [IsScalarTower R R' S] {A : Subalgebra R' S} :
    (A.restrictScalars R).IsPRootClosed p ↔ A.IsPRootClosed p :=
  Iff.rfl

/-- For $`p > 0` the integral closure is {lean}`p`-root closed. -/
theorem isPRootClosed_integralClosure (hp : 0 < p) : (integralClosure R S).IsPRootClosed p :=
  fun _ hs ↦ IsIntegral.of_pow hp hs

end Subalgebra

/-! ### The $`p`-root closure -/

namespace TauCeti

open Subalgebra

section PRootClosure

variable (p : ℕ) (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The {lean}`p`-root closure $`R^\dagger_S` of {lean}`R` in {lean}`S`: the smallest {lean}`p`-root
closed subalgebra of {lean}`S` (André, _Le lemme d'Abhyankar perfectoïde_, §2.3.1). -/
def pRootClosure : Subalgebra R S :=
  sInf {A | A.IsPRootClosed p}

variable {p R S}

/-- The {lean}`p`-root closure is {lean}`p`-root closed. -/
theorem isPRootClosed_pRootClosure : (pRootClosure p R S).IsPRootClosed p :=
  isPRootClosed_sInf fun _ hA ↦ hA

/-- The {lean}`p`-root closure lies in every {lean}`p`-root closed subalgebra. -/
theorem pRootClosure_le {A : Subalgebra R S} (hA : A.IsPRootClosed p) : pRootClosure p R S ≤ A :=
  sInf_le hA

/-- {lean}`R` is {lean}`p`-root closed in {lean}`S` iff it equals its {lean}`p`-root closure. -/
theorem pRootClosure_eq_bot_iff :
    pRootClosure p R S = ⊥ ↔ (⊥ : Subalgebra R S).IsPRootClosed p :=
  ⟨fun h ↦ h ▸ isPRootClosed_pRootClosure, fun h ↦ le_bot_iff.mp (pRootClosure_le h)⟩

/-- A {lean}`p`-radicial element, one with $`s^{p^n} \in R` for some {lean}`n`, lies in the
{lean}`p`-root closure. -/
theorem mem_pRootClosure_of_pow_pow_mem {s : S} {n : ℕ}
    (hs : s ^ p ^ n ∈ (algebraMap R S).range) : s ∈ pRootClosure p R S := by
  obtain ⟨r, hr⟩ := hs
  exact isPRootClosed_pRootClosure.mem_of_pow_pow_mem (hr ▸ algebraMap_mem _ r)

/-- In characteristic {lean}`p`, the {lean}`p`-radicial elements form a {lean}`p`-root closed
subalgebra, so they are the {lean}`p`-root closure. -/
theorem pRootClosure_eq_perfectClosure [ExpChar S p] :
    pRootClosure p R S = Subalgebra.perfectClosure R S p := by
  refine le_antisymm (pRootClosure_le fun s hs ↦ ?_) fun s hs ↦ ?_
  · obtain ⟨n, hn⟩ := (Subalgebra.mem_perfectClosure_iff).mp hs
    exact (Subalgebra.mem_perfectClosure_iff).mpr ⟨n + 1, by rwa [pow_succ', pow_mul]⟩
  · obtain ⟨n, r, hr⟩ := (Subalgebra.mem_perfectClosure_iff).mp hs
    exact mem_pRootClosure_of_pow_pow_mem ⟨r, hr⟩

/-- In characteristic {lean}`p`, {lean}`s` lies in the {lean}`p`-root closure iff $`s^{p^n} \in R`
for some $`n`. -/
theorem mem_pRootClosure_iff_of_expChar [ExpChar S p] {s : S} :
    s ∈ pRootClosure p R S ↔ ∃ n : ℕ, s ^ p ^ n ∈ (algebraMap R S).range := by
  rw [pRootClosure_eq_perfectClosure]
  exact Subalgebra.mem_perfectClosure_iff

/-- For $`p > 0` the {lean}`p`-root closure lies in the integral closure. -/
theorem pRootClosure_le_integralClosure (hp : 0 < p) : pRootClosure p R S ≤ integralClosure R S :=
  pRootClosure_le (isPRootClosed_integralClosure hp)

/-- A commutative square of rings $`R \to R'`, $`S \to S'` maps the {lean}`p`-root closure of
{lean}`R` in {lean}`S` into that of {lean}`R'` in {lean}`S'`. -/
theorem map_pRootClosure_le {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra R R']
    [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] (f : S →ₐ[R] S') :
    (pRootClosure p R S).map f ≤ (pRootClosure p R' S').restrictScalars R :=
  Subalgebra.map_le.mpr <| pRootClosure_le <|
    (isPRootClosed_restrictScalars.mpr isPRootClosed_pRootClosure).comap f

end PRootClosure

/-! ### $`p`-root closedness in a localization away from a nonzerodivisor -/

section Away

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ϖ : R}
  [IsLocalization.Away ϖ S]

/-- If $`\varpi^p \mid x^p` forces $`\varpi \mid x` for every $`x \in R`, and {lean}`ϖ` is a
nonzerodivisor, then {lean}`R` is {lean}`p`-root closed in $`S = R[1/\varpi]`. -/
theorem isPRootClosed_bot_of_isLocalizationAway (hϖ : ϖ ∈ R⁰)
    (hroot : ∀ x : R, ϖ ^ p ∣ x ^ p → ϖ ∣ x) : (⊥ : Subalgebra R S).IsPRootClosed p := by
  -- Write the root as `s = x / ϖ ^ n` and induct on `n`.
  intro s hs
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hs
  have hinj := IsLocalization.injective S (Submonoid.powers_le.mpr hϖ)
  have key (n : ℕ) :
      ∀ x : R, s * algebraMap R S ϖ ^ n = algebraMap R S x → s ∈ (⊥ : Subalgebra R S) := by
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero, mul_one] at hx
      exact hx ▸ Subalgebra.algebraMap_mem _ x
    | succ n ih =>
      intro x hx
      -- `x ^ p = ϖ ^ ((n + 1) p) a`, so `ϖ ∣ x`; dividing by `ϖ` lowers the exponent.
      have hxp : x ^ p = ϖ ^ p * (a * ϖ ^ (n * p)) := hinj <| by
        rw [map_pow, ← hx, map_mul, map_mul, map_pow, map_pow, ha]
        ring
      obtain ⟨y, rfl⟩ := hroot x ⟨_, hxp⟩
      refine ih y ((IsLocalization.Away.algebraMap_isUnit (S := S) ϖ).mul_left_cancel ?_)
      rw [map_mul] at hx
      linear_combination hx
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj ϖ s
  exact key n x hx

/-- If {lean}`R` is {lean}`p`-root closed in $`S = R[1/\varpi]` for a nonzerodivisor {lean}`ϖ`, then
$`\varpi^p \mid x^p` forces $`\varpi \mid x`. -/
theorem dvd_of_pow_dvd_pow_of_isPRootClosed_bot (hϖ : ϖ ∈ R⁰)
    (hcl : (⊥ : Subalgebra R S).IsPRootClosed p) {x : R} (hx : ϖ ^ p ∣ x ^ p) : ϖ ∣ x := by
  -- The `p`-th power of `x / ϖ` lies in `R`, so `x / ϖ` does too.
  obtain ⟨c, hc⟩ := hx
  set u := IsLocalization.Away.invSelf (S := S) ϖ
  have hinv : algebraMap R S ϖ * u = 1 := IsLocalization.Away.mul_invSelf ϖ
  have hc' := congrArg (algebraMap R S) hc
  simp only [map_mul, map_pow] at hc'
  have hinvp : (algebraMap R S ϖ * u) ^ p = 1 := by rw [hinv, one_pow]
  have hpow : algebraMap R S c = (algebraMap R S x * u) ^ p := by
    linear_combination -algebraMap R S c * hinvp - u ^ p * hc'
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hcl (Algebra.mem_bot.mpr ⟨c, hpow⟩))
  refine ⟨a, IsLocalization.injective S (Submonoid.powers_le.mpr hϖ) ?_⟩
  rw [map_mul]
  linear_combination -algebraMap R S ϖ * ha - algebraMap R S x * hinv

/-- *{lean}`p`-root closedness in $`R[1/\varpi]`* (Česnavičius–Scholze, _Purity for flat
cohomology_, §2.1.7). For a nonzerodivisor {lean}`ϖ` of {lean}`R`, the ring {lean}`R` is
{lean}`p`-root closed in $`S = R[1/\varpi]` if and only if $`\varpi^p \mid x^p` forces
$`\varpi \mid x` for every $`x \in R`. No relation between {lean}`ϖ` and {lean}`p` is needed. -/
theorem isPRootClosed_bot_iff_of_isLocalizationAway (hϖ : ϖ ∈ R⁰) :
    (⊥ : Subalgebra R S).IsPRootClosed p ↔ ∀ x : R, ϖ ^ p ∣ x ^ p → ϖ ∣ x :=
  ⟨fun hcl _ ↦ dvd_of_pow_dvd_pow_of_isPRootClosed_bot hϖ hcl,
    isPRootClosed_bot_of_isLocalizationAway hϖ⟩

end Away

/-! ### The complete integral closure away from an element -/

section AwayCompleteIntegralClosure

variable {R : Type*} [CommRing R] (g : R) (S : Type*) [CommRing S] [Algebra R S]

/-- The complete integral closure $`R^*_S` of {lean}`R` in {lean}`S` away from {lean}`g`: the
elements $`s` with $`g^m \cdot s^n \in R` for one $`m` and every $`n`. For $`S = R[1/g]` these are
the elements whose powers lie in one finitely generated {lean}`R`-submodule
({forward}`mem_awayCompleteIntegralClosure_iff_exists_fg`), the complete integral closure of André,
_Le lemme d'Abhyankar perfectoïde_, §2.5.5. -/
def awayCompleteIntegralClosure : Subalgebra R S where
  carrier := {s | ∃ m : ℕ, ∀ n : ℕ, g ^ m • s ^ n ∈ (algebraMap R S).range}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun n ↦ ?_⟩
    rw [mul_pow, pow_add, mul_smul_mul_comm]
    exact mul_mem (hm n) (hm' n)
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun n ↦ ?_⟩
    simp only [add_pow, Finset.smul_sum, pow_add, ← smul_mul_assoc _ (_ * _),
      ← smul_mul_smul_comm _ (a ^ _)]
    exact sum_mem fun i _ ↦ mul_mem (mul_mem (hm _) (hm' _)) (by simp)
  algebraMap_mem' r := ⟨0, fun n ↦ by simp [← map_pow]⟩

variable {g S}

/-- Unfolding {name}`awayCompleteIntegralClosure`. -/
@[simp]
theorem mem_awayCompleteIntegralClosure {s : S} :
    s ∈ awayCompleteIntegralClosure g S ↔
      ∃ m : ℕ, ∀ n : ℕ, g ^ m • s ^ n ∈ (algebraMap R S).range :=
  Iff.rfl

/-- For a nonzerodivisor {lean}`g`, the complete integral closure away from {lean}`g` lies in
Mathlib's complete integral closure, whose multipliers are all nonzerodivisors. -/
theorem awayCompleteIntegralClosure_le_completeIntegralClosure (hg : g ∈ R⁰) :
    awayCompleteIntegralClosure g S ≤ completeIntegralClosure R S :=
  fun _ ⟨m, hm⟩ ↦ ⟨g ^ m, pow_mem hg m, hm⟩

/-- Over $`S = R[1/g]`, an element lies in the complete integral closure away from {lean}`g` iff its
powers lie in one finitely generated {lean}`R`-submodule of {lean}`S`. -/
theorem mem_awayCompleteIntegralClosure_iff_exists_fg [IsLocalization.Away g S] {s : S} :
    s ∈ awayCompleteIntegralClosure g S ↔ ∃ M : Submodule R S, M.FG ∧ ∀ n : ℕ, s ^ n ∈ M := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨M, hM, hsM⟩ ↦ ?_⟩
  · refine ⟨Submodule.span R {IsLocalization.Away.invSelf g ^ m},
      Submodule.fg_span_singleton _, fun n ↦ ?_⟩
    obtain ⟨r, hr⟩ := hm n
    refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
    simp [Algebra.smul_def, hr, mul_right_comm _ (s ^ n), ← mul_pow,
      IsLocalization.Away.mul_invSelf]
  · obtain ⟨a, ⟨m, rfl⟩, ha⟩ := FractionalIdeal.isFractional_of_fg (S := Submonoid.powers g) hM
    exact ⟨m, fun n ↦ ha _ (hsM n)⟩

/-- Over $`S = R[1/g]`, the integral closure lies in the complete integral closure away from
{lean}`g`: the powers of an integral element lie in the finitely generated module it generates. -/
theorem integralClosure_le_awayCompleteIntegralClosure [IsLocalization.Away g S] :
    integralClosure R S ≤ awayCompleteIntegralClosure g S := fun s hs ↦
  mem_awayCompleteIntegralClosure_iff_exists_fg.mpr ⟨_, hs.fg_adjoin_singleton,
    fun n ↦ pow_mem (Algebra.self_mem_adjoin_singleton R s) n⟩

/-- Over $`S = R[1/g]` and for $`p > 0`, the {lean}`p`-root closure lies in the complete integral
closure away from {lean}`g`. -/
theorem pRootClosure_le_awayCompleteIntegralClosure [IsLocalization.Away g S] {p : ℕ}
    (hp : 0 < p) : pRootClosure p R S ≤ awayCompleteIntegralClosure g S :=
  (pRootClosure_le_integralClosure hp).trans integralClosure_le_awayCompleteIntegralClosure

/-- A commutative square of rings $`R \to R'`, $`S \to S'` maps the complete integral closure of
{lean}`R` in {lean}`S` away from {lean}`g` into that of {lean}`R'` in {lean}`S'` away from the image
of {lean}`g`. -/
theorem map_awayCompleteIntegralClosure_le {R' S' : Type*} [CommRing R'] [CommRing S']
    [Algebra R R'] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] (f : S →ₐ[R] S') :
    (awayCompleteIntegralClosure g S).map f ≤
      (awayCompleteIntegralClosure (algebraMap R R' g) S').restrictScalars R := by
  intro x hx
  obtain ⟨s, ⟨m, hm⟩, rfl⟩ := Subalgebra.mem_map.mp hx
  refine ⟨m, fun n ↦ ?_⟩
  obtain ⟨r, hr⟩ := hm n
  refine ⟨algebraMap R R' r, ?_⟩
  rw [← IsScalarTower.algebraMap_apply, ← map_pow, algebraMap_smul, ← f.commutes, hr]
  simp

end AwayCompleteIntegralClosure

end TauCeti

/-! ### Root saturation -/

namespace Subalgebra

open TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : ℕ} {t : ℕ → R}

/-- If $`t(k) \cdot s \in A` for every root $`t(k)` of {lean}`t 0`, then $`t(0) \cdot s^n \in A` for
every {lean}`n`. -/
theorem algebraMap_mul_pow_mem_of_forall_algebraMap_mul_mem (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) {A : Subalgebra R S} {s : S}
    (hs : ∀ k, algebraMap R S (t k) * s ∈ A) (n : ℕ) : algebraMap R S (t 0) * s ^ n ∈ A := by
  have hle : n ≤ p ^ n := (Nat.lt_pow_self hp).le
  rw [← pow_pow_of_succ_pow_eq ht 0 n, zero_add, map_pow, ← Nat.sub_add_cancel hle, pow_add,
    mul_assoc, ← mul_pow]
  exact mul_mem (pow_mem (algebraMap_mem A _) _) (pow_mem (hs n) n)

/-- If {lean}`A` is {lean}`p`-root closed and $`t(0)^m \cdot s^n \in A` for every $`n`, then
$`t(k) \cdot s \in A` for every root {lean}`t k` of {lean}`t 0`. -/
theorem IsPRootClosed.algebraMap_mul_mem_of_forall_pow_mul_pow_mem (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) {A : Subalgebra R S} (hA : A.IsPRootClosed p) {s : S}
    {m : ℕ} (hs : ∀ n, algebraMap R S (t 0) ^ m * s ^ n ∈ A) (k : ℕ) :
    algebraMap R S (t k) * s ∈ A := by
  -- `t (k + m) ^ m • s` has `p ^ (k + m)`-th power `t 0 ^ m • s ^ p ^ (k + m)`
  have hroot : algebraMap R S (t (k + m)) ^ m * s ∈ A := by
    refine hA.mem_of_pow_pow_mem (n := k + m) ?_
    have h0 := congrArg (algebraMap R S) (pow_pow_of_succ_pow_eq ht 0 (k + m))
    rw [zero_add, map_pow] at h0
    rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, h0]
    exact hs _
  -- and `t k = t (k + m) ^ p ^ m` with `m ≤ p ^ m`
  have hle : m ≤ p ^ m := (Nat.lt_pow_self hp).le
  rw [← pow_pow_of_succ_pow_eq ht k m, map_pow, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact mul_mem (pow_mem (algebraMap_mem A _) _) hroot

/-- The root saturation $`t^{-1/p^\infty}A = \{s \mid t(k) \cdot s \in A \text{ for every } k\}` of
a subalgebra {lean}`A` along compatible {lean}`p`-power roots $`t (k + 1)^p = t k`, where
$`t k \cdot s` is {lean}`algebraMap R S` applied to $`t(k)`, times $`s` (André, _Le lemme
d'Abhyankar perfectoïde_, §2.5.2). It is closed under products because $`p \ge 2`. -/
def rootSaturation (A : Subalgebra R S) (hp : 1 < p) (ht : ∀ k, t (k + 1) ^ p = t k) :
    Subalgebra R S where
  carrier := {s | ∀ k, algebraMap R S (t k) * s ∈ A}
  mul_mem' {a b} ha hb k := by
    -- `t k = t (k + 1) ^ q * t (k + 1) * t (k + 1)` where `p = q + 2`
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have h : algebraMap R S (t k) * (a * b) = algebraMap R S (t (k + 1)) ^ q *
        (algebraMap R S (t (k + 1)) * a) * (algebraMap R S (t (k + 1)) * b) := by
      rw [← ht k, map_pow]
      ring
    rw [h]
    exact mul_mem (mul_mem (pow_mem (algebraMap_mem A _) _) (ha _)) (hb _)
  add_mem' ha hb k := by
    rw [mul_add]
    exact add_mem (ha k) (hb k)
  algebraMap_mem' r k := by
    rw [← map_mul]
    exact algebraMap_mem A _

@[simp]
theorem mem_rootSaturation {A : Subalgebra R S} {hp : 1 < p} {ht : ∀ k, t (k + 1) ^ p = t k}
    {s : S} : s ∈ A.rootSaturation hp ht ↔ ∀ k, algebraMap R S (t k) * s ∈ A :=
  Iff.rfl

/-- A subalgebra lies in its root saturation. -/
theorem le_rootSaturation (A : Subalgebra R S) (hp : 1 < p) (ht : ∀ k, t (k + 1) ^ p = t k) :
    A ≤ A.rootSaturation hp ht :=
  fun _ hs _ ↦ mul_mem (algebraMap_mem A _) hs

/-- Root saturation is monotone. -/
theorem rootSaturation_mono {A B : Subalgebra R S} (hAB : A ≤ B) (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) : A.rootSaturation hp ht ≤ B.rootSaturation hp ht :=
  fun _ hs k ↦ hAB (hs k)

/-- The root saturation of a {lean}`p`-root closed subalgebra {lean}`A` is the complete integral
closure of {lean}`A` away from {lean}`t 0`. -/
theorem IsPRootClosed.restrictScalars_awayCompleteIntegralClosure_eq_rootSaturation (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) {A : Subalgebra R S} (hA : A.IsPRootClosed p) :
    (TauCeti.awayCompleteIntegralClosure (algebraMap R A (t 0)) S).restrictScalars R =
      A.rootSaturation hp ht := by
  ext s
  simp only [mem_restrictScalars, TauCeti.mem_awayCompleteIntegralClosure,
    range_algebraMap, mem_toSubring, smul_def, SubmonoidClass.coe_pow,
    SubalgebraClass.coe_algebraMap, smul_eq_mul, mem_rootSaturation]
  refine ⟨fun ⟨_, hm⟩ ↦ hA.algebraMap_mul_mem_of_forall_pow_mul_pow_mem hp ht hm,
    fun h ↦ ⟨1, fun n ↦ ?_⟩⟩
  rw [pow_one]
  exact algebraMap_mul_pow_mem_of_forall_algebraMap_mul_mem hp ht h n

end Subalgebra

namespace TauCeti

open Subalgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : ℕ} {t : ℕ → R}

/-- The complete integral closure of {lean}`R` in {lean}`S` away from $`t(0)` lies in the root
saturation of the {lean}`p`-root closure: $`R^*_S \subseteq t^{-1/p^\infty}R^\dagger_S` (André, _Le
lemme d'Abhyankar perfectoïde_, Remarque 2.5.6). -/
theorem awayCompleteIntegralClosure_le_rootSaturation_pRootClosure (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) :
    awayCompleteIntegralClosure (t 0) S ≤ (pRootClosure p R S).rootSaturation hp ht := by
  rintro s ⟨m, hm⟩
  refine mem_rootSaturation.mpr <|
    isPRootClosed_pRootClosure.algebraMap_mul_mem_of_forall_pow_mul_pow_mem hp ht (m := m)
      fun n ↦ ?_
  obtain ⟨r, hr⟩ := hm n
  rw [← map_pow, ← Algebra.smul_def, ← hr]
  exact algebraMap_mem _ r

/-- If {lean}`t 0 ^ N` maps the {lean}`p`-root closure into {lean}`R`, the complete integral closure
of {lean}`R` in {lean}`S` away from {lean}`t 0` is the root saturation of the {lean}`p`-root
closure: $`R^*_S = t^{-1/p^\infty}R^\dagger_S`. -/
theorem awayCompleteIntegralClosure_eq_rootSaturation_pRootClosure (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) {N : ℕ}
    (hN : ∀ a ∈ pRootClosure p R S, t 0 ^ N • a ∈ (algebraMap R S).range) :
    awayCompleteIntegralClosure (t 0) S = (pRootClosure p R S).rootSaturation hp ht := by
  refine le_antisymm (awayCompleteIntegralClosure_le_rootSaturation_pRootClosure hp ht) fun s hs ↦
    ⟨N + 1, fun n ↦ ?_⟩
  rw [pow_succ, mul_smul, Algebra.smul_def (t 0)]
  exact hN _ (algebraMap_mul_pow_mem_of_forall_algebraMap_mul_mem hp ht hs n)

/-- If {lean}`R` is {lean}`p`-root closed in {lean}`S`, the complete integral closure of {lean}`R`
in {lean}`S` away from {lean}`t 0` is the root saturation of {lean}`R`. -/
theorem awayCompleteIntegralClosure_eq_rootSaturation_bot (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) (hR : (⊥ : Subalgebra R S).IsPRootClosed p) :
    awayCompleteIntegralClosure (t 0) S = (⊥ : Subalgebra R S).rootSaturation hp ht := by
  have h := pRootClosure_eq_bot_iff.mpr hR
  rw [← h]
  refine awayCompleteIntegralClosure_eq_rootSaturation_pRootClosure hp ht (N := 0) fun a ha ↦ ?_
  rw [h] at ha
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp ha
  rw [pow_zero, one_smul]
  exact ⟨r, rfl⟩

end TauCeti
