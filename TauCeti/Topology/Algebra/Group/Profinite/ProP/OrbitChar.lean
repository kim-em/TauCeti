/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.AddChar
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import Mathlib.Topology.Algebra.Monoid.AddChar
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit characters of a pro-$`p` group

Let $`A` be a pro-$`p` group and $`\chi \colon A \to M` a homomorphism to a monoid. Every $`a \in A`
has $`p`-adic powers $`a^z`, $`z \in \mathbb{Z}_p`, forming the continuous homomorphism
{name}`TauCeti.IsProP.padicPowHom` of $`a`, from $`\operatorname{Multiplicative}(\mathbb{Z}_p)`
to $`A`. Composing it with $`\chi` gives the
*orbit character* of $`\chi` at $`a`, the additive character

```
z ↦ χ(a ^ z),   ℤ_p → M
```

({forward}`TauCeti.IsProP.orbitChar`). It is the restriction of $`\chi` to the one-parameter
subgroup through $`a`; it is continuous when $`\chi` is, and is then determined by its value
$`\chi(a)` at $`z = 1`.

When $`\chi` is a continuous character with values in a complete ultrametric normed ring $`R` over
$`\mathbb{Z}_p`, the orbit character is the Mahler series
$`z \mapsto \sum_n \binom{z}{n} t^n = (1 + t)^z` with $`t = \chi(a) - 1`
({forward}`TauCeti.IsProP.orbitChar_eq_addChar_of_value_at_one`); in particular $`t` is
topologically nilpotent ({forward}`TauCeti.IsProP.tendsto_apply_sub_one_pow`).

## Main definitions

* {forward}`TauCeti.IsProP.orbitChar`: the orbit character $`z \mapsto \chi(a^z)`.

## Main results

* {forward}`TauCeti.IsProP.orbitChar_natCast`, {forward}`TauCeti.IsProP.orbitChar_intCast`: on
  integers the orbit character is $`\chi(a^k)`, the sequence of powers of $`\chi(a)` on natural
  numbers.
* {forward}`TauCeti.IsProP.orbitChar_one`, {forward}`TauCeti.IsProP.orbitChar_mul_apply`: the orbit
  character is trivial at $`a = 1` and multiplicative in commuting elements.
* {forward}`TauCeti.IsProP.continuous_orbitChar`: the orbit character of a continuous $`\chi` is
  continuous.
* {forward}`TauCeti.IsProP.eq_orbitChar`: a continuous additive character of $`\mathbb{Z}_p` with
  value $`\chi(a)` at $`1` is the orbit character.
* {forward}`TauCeti.IsProP.tendsto_apply_sub_one_pow`: $`(\chi(a) - 1)^n \to 0`.
* {forward}`TauCeti.IsProP.orbitChar_eq_addChar_of_value_at_one`: the orbit character is the Mahler
  series $`(1 + (\chi(a) - 1))^z`.

## References

* F. Andreatta, A. Iovita, V. Pilloni, _The adic, cuspidal, Hilbert eigenvarieties_, Res. Math.
  Sci. 3 (2016), §2.
-/

public section

open Filter Topology

namespace TauCeti.IsProP

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [TotallyDisconnectedSpace A]

section Monoid

variable {M : Type*} [Monoid M]

/-- *The orbit character* of a homomorphism {lean}`χ : A →* M` from a pro-{lean}`p` group at
$`a \in A`: the additive character $`z \mapsto \chi(a^z)` of $`\mathbb{Z}_p`, the composite of
{lean}`χ` with the {lean}`p`-adic power map {lean}`TauCeti.IsProP.padicPowHom hA a`. -/
noncomputable def orbitChar (hA : IsProP p A) (χ : A →* M) (a : A) : AddChar ℤ_[p] M :=
  AddChar.toMonoidHomEquiv.symm (χ.comp (hA.padicPowHom a))

/-- The defining formula of the orbit character. -/
theorem orbitChar_apply (hA : IsProP p A) (χ : A →* M) (a : A) (z : ℤ_[p]) :
    hA.orbitChar χ a z = χ (hA.padicPow a z) := by
  simp [orbitChar]

/-- On natural numbers the orbit character is the sequence of powers $`\chi(a)^n`. -/
@[simp]
theorem orbitChar_natCast (hA : IsProP p A) (χ : A →* M) (a : A) (n : ℕ) :
    hA.orbitChar χ a n = χ a ^ n := by
  simp [orbitChar_apply]

/-- On numeric literals the orbit character is the corresponding power of $`\chi(a)`. -/
@[simp]
theorem orbitChar_ofNat (hA : IsProP p A) (χ : A →* M) (a : A) (n : ℕ) [n.AtLeastTwo] :
    hA.orbitChar χ a ofNat(n) = χ a ^ OfNat.ofNat n := by
  simpa using hA.orbitChar_natCast χ a (OfNat.ofNat n)

/-- The orbit character takes the value $`\chi(a)` at $`1`. -/
@[simp]
theorem orbitChar_apply_one (hA : IsProP p A) (χ : A →* M) (a : A) :
    hA.orbitChar χ a 1 = χ a := by
  simpa using hA.orbitChar_natCast χ a 1

/-- On integers the orbit character is $`\chi(a^k)`. -/
@[simp]
theorem orbitChar_intCast (hA : IsProP p A) (χ : A →* M) (a : A) (k : ℤ) :
    hA.orbitChar χ a k = χ (a ^ k) := by
  simp [orbitChar_apply]

/-- The orbit character at the identity is the trivial character. -/
@[simp]
theorem orbitChar_one (hA : IsProP p A) (χ : A →* M) : hA.orbitChar χ 1 = 1 :=
  DFunLike.ext _ _ fun z ↦ by simp [orbitChar_apply]

/-- The orbit character is multiplicative in commuting elements:
$`\chi((ab)^z) = \chi(a^z) \chi(b^z)` when {lean}`a` and {lean}`b` commute. -/
@[simp]
theorem orbitChar_mul_apply (hA : IsProP p A) (χ : A →* M) {a b : A} (hab : Commute a b)
    (z : ℤ_[p]) : hA.orbitChar χ (a * b) z = hA.orbitChar χ a z * hA.orbitChar χ b z := by
  simp [orbitChar_apply, hA.mul_padicPow a b hab]

/-- The orbit character of a continuous homomorphism is continuous. -/
theorem continuous_orbitChar [TopologicalSpace M] (hA : IsProP p A) {χ : A →* M}
    (hχ : Continuous χ) (a : A) : Continuous (hA.orbitChar χ a) :=
  hχ.comp ((hA.padicPowHom a).continuous.comp continuous_ofAdd)

/-- *Uniqueness of the orbit character.* A continuous additive character {lean}`ψ` of
$`\mathbb{Z}_p` with values in a Hausdorff monoid is the orbit character of a continuous {lean}`χ`
at {lean}`a` as soon as $`\psi(1) = \chi(a)`. -/
theorem eq_orbitChar [TopologicalSpace M] [T2Space M] (hA : IsProP p A) {χ : A →* M}
    (hχ : Continuous χ) {a : A} {ψ : AddChar ℤ_[p] M} (hψ : Continuous ψ) (h1 : ψ 1 = χ a) :
    ψ = hA.orbitChar χ a :=
  DenseRange.addChar_eq_of_eval_one_eq PadicInt.denseRange_natCast hψ (hA.continuous_orbitChar hχ a)
    (by simpa using h1)

end Monoid

section Mahler

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R]

/-- For a continuous character {lean}`χ` of a pro-{lean}`p` group with values in an ultrametric
normed ring over $`\mathbb{Z}_p`, the element $`\chi(a) - 1` is topologically nilpotent. -/
theorem tendsto_apply_sub_one_pow (hA : IsProP p A) {χ : A →* R} (hχ : Continuous χ) (a : A) :
    Tendsto (fun n ↦ (χ a - 1) ^ n) atTop (𝓝 0) := by
  simpa using AddChar.tendsto_eval_one_sub_pow (hA.continuous_orbitChar hχ a)

/-- *The orbit character is a Mahler series.* For {lean}`R` complete, the orbit character of a
continuous {lean}`χ` at {lean}`a` is the character $`z \mapsto (1 + t)^z = \sum_n \binom{z}{n} t^n`
with $`t = \chi(a) - 1`. -/
theorem orbitChar_eq_addChar_of_value_at_one [CompleteSpace R] (hA : IsProP p A) {χ : A →* R}
    (hχ : Continuous χ) (a : A) (hr : Tendsto (fun n ↦ (χ a - 1) ^ n) atTop (𝓝 0)) :
    hA.orbitChar χ a = PadicInt.addChar_of_value_at_one (χ a - 1) hr :=
  PadicInt.eq_addChar_of_value_at_one hr (hA.continuous_orbitChar hχ a) (by simp)

end Mahler

end TauCeti.IsProP
