/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Basic
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Analysis.Fourier.FiniteAbelian.ModuleDual
import TauCeti.NumberTheory.MulChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The first and second moments of Kloosterman sums

Let $`R` be a finite commutative ring and $`\psi` a primitive additive character of $`R` with values
in a domain. As a function of the second frequency $`b`, the Kloosterman sum
$`K(\chi, \psi; a, b) = \sum_{x \in R^\times} \chi(x) \psi(a x + b x^{-1})` is the finite Fourier
transform, at the linear form $`w \mapsto b w`, of the function supported on the units with value
$`\chi(x) \psi(a x)` at $`x^{-1}`. A product of two such sums is therefore the transform of a
convolution ({name}`AddChar.fourierTransform_convolution`), and summing over $`b` picks out the
convolution at $`0` ({name}`AddChar.sum_mulShift`), whose terms pair each unit with its opposite.
This gives the bilinear orthogonality

  $`\sum_{b \in R} K(\chi, \psi; a, b) K(\eta, \psi; c, b) = \#R \cdot \eta(-1) \cdot K(\chi \eta, \psi; a - c, 0)`.

Over a finite field $`F` with $`q` elements, a nontrivial $`\psi` is primitive,
$`K(1, \psi; 0, 0) = q - 1`, and $`K(1, \psi; a, 0) = -1` for $`a \ne 0`. With $`\chi = \eta = 1`
and $`c = a`, removing the term at $`b = 0` gives the second moment over the nonzero frequencies,

  $`\sum_{b \in F^\times} K(1, \psi; a, b)^2 = q (q - 1) - 1`

for every unit $`a`. Carlitz makes the same computation for $`q = 2^n` and
$`\psi(x) = (-1)^{\operatorname{Tr}(x)}` \[Car, §7\]; his (7.6) is the case $`a = 1`, with the two
frequencies exchanged. At $`a = 1` the identity says that the second symmetric-power moment
$`\sum_{b \in F^\times} (K(1, \psi; 1, b)^2 - q)` is $`-1` for every $`q`, which \[FSY, §1.1\]
records as $`Z_2(p; T) = 1 - T`. For $`F = \mathbb{F}_p` with the standard additive character it is
the identity $`\sum_{c \in \mathbb{F}_p^\times} K(1, c)^2 = p (p - 1) - 1` used to show that the
Kloosterman angle, defined through Weil's bound $`|K(1, c)| \le 2 \sqrt{p}` \[IK, §11.7\], never
reaches $`0` or $`\pi`.

The first moment is simpler: by the multiplicative transform in the second frequency at the trivial
characters, $`\sum_{b \in F^\times} K(1, \psi; a, b)` is the product of the Gauss sums $`g(1, \psi)`
and $`g(1, \psi_a)`, each equal to $`-1`, so it is $`1` for every unit $`a`.

## Main results

* {forward}`TauCeti.sum_kloostermanSum_mul_kloostermanSum`: for a primitive $`\psi` with values in a
  domain, $`\sum_b K(\chi; a, b) K(\eta; c, b) = \#R \cdot \eta(-1) \cdot K(\chi \eta; a - c, 0)`.
* {forward}`TauCeti.sum_kloostermanSum_one_units`: over a finite field, for $`\psi \ne 1` and
  $`a \ne 0`, $`\sum_{b \in F^\times} K(1; a, b) = 1`.
* {forward}`TauCeti.sum_sq_kloostermanSum_one_units`: over a finite field, for $`\psi \ne 1` and a
  unit $`a`, $`\sum_{b \in F^\times} K(1; a, b)^2 = q (q - 1) - 1`.

## References

* \[Car\] L. Carlitz, _Gauss sums over finite fields of order 2ⁿ_, Acta Arith. 15 (1969), 247–265,
  §7: the second moment (7.6) for $`q = 2^n`.
* \[FSY\] J. Fresán, C. Sabbah and J.-D. Yu, _Hodge theory of Kloosterman connections_, Duke Math.
  J. 171 (2022), 1649–1747, §1.1: the symmetric-power moments, with $`Z_2(p; T) = 1 - T`.
* \[IK\] H. Iwaniec and E. Kowalski, _Analytic Number Theory_, AMS Colloquium Publications 53, 2004,
  §11.7: Weil's bound for Kloosterman sums, background for the Kloosterman angle.
-/

public section

open Finset

namespace TauCeti

section Kernel

variable {R R' : Type*} [CommRing R] [CommSemiring R']

/-- The function $`t(\chi, a)` on {lean}`R` supported on the units, with value $`\chi(x) \psi(a x)`
at $`x^{-1}`. Its finite Fourier transform at the linear form $`w \mapsto b w` is
$`K(\chi, \psi; a, b)`.
-/
private noncomputable def kloostermanKernel (χ : MulChar R R') (ψ : AddChar R R') (a : R) :
    R → R' :=
  fun w ↦ χ⁻¹ w * ψ (a * Ring.inverse w)

/-- The finite Fourier transform of {lean}`kloostermanKernel χ ψ a` at $`w \mapsto b w` is
$`K(\chi, \psi; a, b)`. -/
private theorem fourierTransform_kloostermanKernel [Fintype R] (χ : MulChar R R')
    (ψ : AddChar R R') (a b : R) :
    ψ.fourierTransform (kloostermanKernel χ ψ a) (LinearMap.mul R R b) =
      kloostermanSum χ ψ a b := by
  classical
  -- the kernel vanishes off the units, and at a unit `u` its term is that of `K(χ⁻¹; b, a)`
  rw [← kloostermanSum_inv_comm, kloostermanSum_def, AddChar.fourierTransform_apply]
  simp only [kloostermanKernel, LinearMap.mul_apply', mul_assoc, MulChar.sum_mul_eq_sum_units,
    Ring.inverse_unit, ← AddChar.map_add_eq_mul, add_comm]

/-- The terms of the convolution of two kernels at $`0`:
$`t(\chi, a)(u) t(\eta, c)(-u) = \eta(-1) t(\chi \eta, a - c)(u)`. -/
private theorem kloostermanKernel_mul_kloostermanKernel_neg (χ η : MulChar R R')
    (ψ : AddChar R R') (a c u : R) :
    kloostermanKernel χ ψ a u * kloostermanKernel η ψ c (-u) =
      η (-1) * kloostermanKernel (χ * η) ψ (a - c) u := by
  have hη : η⁻¹ (-u) = η (-1) * η⁻¹ u := by
    simp only [MulChar.inv_apply, ringInverse_neg, ← map_mul, neg_one_mul]
  have hψ : ψ ((a - c) * Ring.inverse u) = ψ (a * Ring.inverse u) * ψ (c * -Ring.inverse u) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [kloostermanKernel, hη, hψ, ringInverse_neg, mul_inv, MulChar.coeToFun_mul,
    Pi.mul_apply]
  ring

end Kernel

variable {R R' : Type*} [CommRing R] [Fintype R] [CommRing R'] [IsDomain R']

/-- *Bilinear orthogonality in the second frequency.* For a primitive additive character {lean}`ψ`
of a finite commutative ring with values in a domain, and multiplicative characters {lean}`χ` and
{lean}`η`,
$`\sum_{b \in R} K(\chi, \psi; a, b) K(\eta, \psi; c, b) = \#R \cdot \eta(-1) \cdot K(\chi \eta, \psi; a - c, 0)`.
-/
theorem sum_kloostermanSum_mul_kloostermanSum {ψ : AddChar R R'} (hψ : ψ.IsPrimitive)
    (χ η : MulChar R R') (a c : R) :
    ∑ b : R, kloostermanSum χ ψ a b * kloostermanSum η ψ c b =
      (Nat.card R : R') * η (-1) * kloostermanSum (χ * η) ψ (a - c) 0 := by
  classical
  -- `K(χ η; a - c, 0)` is the transform of `t(χ η, a - c)` at the zero linear form
  have h0 := fourierTransform_kloostermanKernel (χ * η) ψ (a - c) 0
  rw [map_zero, AddChar.fourierTransform_apply_zero] at h0
  calc ∑ b : R, kloostermanSum χ ψ a b * kloostermanSum η ψ c b
      = ∑ b : R, ψ.fourierTransform
          (fun w ↦ ∑ u, kloostermanKernel χ ψ a u * kloostermanKernel η ψ c (w - u))
          (LinearMap.mul R R b) := by
        simp only [AddChar.fourierTransform_convolution, Pi.mul_apply,
          fourierTransform_kloostermanKernel]
    _ = ∑ w, (∑ u, kloostermanKernel χ ψ a u * kloostermanKernel η ψ c (w - u)) *
          ∑ b : R, ψ (b * w) := by
        simp only [AddChar.fourierTransform_apply, LinearMap.mul_apply', mul_sum]
        exact sum_comm
    -- only the convolution at `w = 0` survives
    _ = Nat.card R * ∑ u, kloostermanKernel χ ψ a u * kloostermanKernel η ψ c (-u) := by
        simp only [AddChar.sum_mulShift _ hψ, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero,
          sum_ite_eq', mem_univ, ite_true, zero_sub, Nat.card_eq_fintype_card]
        exact mul_comm _ _
    _ = Nat.card R * η (-1) * kloostermanSum (χ * η) ψ (a - c) 0 := by
        simp only [kloostermanKernel_mul_kloostermanKernel_neg, ← mul_sum, h0, mul_assoc]

/-- *The first moment.* Over a finite field, for a nontrivial additive character {lean}`ψ` with
values in a domain and $`a \ne 0`, $`\sum_{b \in F^\times} K(1, \psi; a, b) = 1`. -/
theorem sum_kloostermanSum_one_units {F : Type*} [Field F] [Finite F] [Fintype Fˣ]
    {ψ : AddChar F R'} (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    ∑ b : Fˣ, kloostermanSum 1 ψ a b = 1 := by
  have := Fintype.ofFinite F
  have h := sum_mulChar_mul_kloostermanSum 1 1 ψ a
  simp only [MulChar.one_apply_coe, one_mul, mul_one] at h
  rw [h, gaussSum_one_left hψ, gaussSum_one_left (AddChar.IsPrimitive.of_ne_one hψ ha)]
  norm_num

/-- *The second moment.* Over a finite field {lean}`F` with $`q` elements, for a nontrivial additive
character {lean}`ψ` with values in a domain and a unit {lean}`a`,
$`\sum_{b \in F^\times} K(1, \psi; a, b)^2 = q (q - 1) - 1`. -/
theorem sum_sq_kloostermanSum_one_units {F : Type*} [Field F] [Finite F] [Fintype Fˣ]
    {ψ : AddChar F R'} (hψ : ψ ≠ 1) (a : Fˣ) :
    ∑ b : Fˣ, kloostermanSum 1 ψ a b ^ 2 = (Nat.card F : R') * Nat.card Fˣ - 1 := by
  have := Fintype.ofFinite F
  have h := sum_kloostermanSum_mul_kloostermanSum (AddChar.IsPrimitive.of_ne_one hψ) 1 1 (a : F) a
  simp only [mul_one, sub_self, MulChar.one_apply isUnit_neg_one, kloostermanSum_one_zero_zero] at h
  -- split off the term at `b = 0`, where `K(1; a, 0) = -1`
  rw [Fintype.sum_eq_add_sum_units, kloostermanSum_one_zero_right hψ a.ne_zero] at h
  simp only [sq]
  linear_combination h

end TauCeti
