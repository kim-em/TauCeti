/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import scripts.DocRoles

set_option doc.verso true

/-!
# The field of definition of a Gauss sum and the Galois action on it

Let $`\chi` be a multiplicative and $`\psi` an additive character of a finite commutative ring $`R`,
with values in a domain $`R'`, such that $`\chi^m = 1` and $`\psi^n = 1`, and let $`\mu` and
$`\zeta` be primitive $`m`-th and $`n`-th roots of unity in $`R'`. Every value of $`\chi` is $`0` or
a power of $`\mu`, and every value of $`\psi` is a power of $`\zeta`, so the Gauss sum
$`g(\chi, \psi)` lies in $`\mathbb{Z}[\mu, \zeta]`. Over a finite field $`F` of characteristic $`p`,
with $`\psi` primitive and $`m` the order of $`\chi`, this is $`\mathbb{Z}[\zeta_m, \zeta_p]`, the
ring of integers of $`\mathbb{Q}(\zeta_{mp})` when $`R' = \mathbb{C}`.

A ring endomorphism $`\sigma` of $`R'` with $`\sigma \mu = \mu^t` and $`\sigma \zeta = \zeta^c` acts
on the values by $`\sigma \circ \chi = \chi^t` and $`\sigma \circ \psi = \psi^c`
({name}`MulChar.ringHomComp_eq_pow`, {name}`MonoidHom.compAddChar_eq_pow`), and $`\psi^c` is the
shift $`x \mapsto \psi(c x)`. So if $`c` is a unit of $`R`, then
$`\sigma (g(\chi, \psi)) = (\chi^t)^{-1} (c) g(\chi^t, \psi)`; this needs only the action on the two
characters, for values in any commutative ring ({name}`TauCeti.map_gaussSum_of_compAddChar_eq_pow`
in {module}`TauCeti.NumberTheory.GaussSum.Basic`). The two special cases are an endomorphism
$`\sigma_c` that fixes $`\mu`, which multiplies $`g(\chi, \psi)` by $`\chi^{-1} (c)`, and an
endomorphism $`\tau_t` that fixes $`\zeta`, which sends $`g(\chi, \psi)` to $`g(\chi^t, \psi)`.

Over a finite field, Mathlib's {name}`gaussSum_pow_eq_prod_jacobiSum` writes $`g(\chi, \psi)^m` for
a primitive $`\psi` and $`m = \operatorname{orderOf}(\chi) \ge 2` as $`\chi(-1) \cdot \#F` times a
product of Jacobi sums, all of which lie in $`\mathbb{Z}[\mu]`. So
$`g(\chi, \psi)^m \in \mathbb{Z}[\mu]` whenever $`\chi^m = 1`, and in particular every $`\sigma_c`
fixes $`g(\chi, \psi)^m`.

## Main results

* {forward}`TauCeti.gaussSum_mem_algebraAdjoin`: $`g(\chi, \psi) \in \mathbb{Z}[\mu, \zeta]`.
* {forward}`TauCeti.map_gaussSum_of_apply_eq_pow`:
  $`\sigma (g(\chi, \psi)) = (\chi^t)^{-1} (c) g(\chi^t, \psi)` if $`\sigma \mu = \mu^t`,
  $`\sigma \zeta = \zeta^c` and $`c` is a unit of $`R`.
* {forward}`TauCeti.map_gaussSum_eq_inv_apply_mul`:
  $`\sigma_c (g(\chi, \psi)) = \chi^{-1} (c) g(\chi, \psi)` if $`\sigma` fixes $`\mu`.
* {forward}`TauCeti.map_gaussSum_eq_gaussSum_pow_left`: $`\tau_t (g(\chi, \psi)) = g(\chi^t, \psi)`
  if $`\sigma` fixes $`\zeta`.
* {forward}`AddChar.gaussSum_pow_mem_algebraAdjoin`: over a finite field,
  $`g(\chi, \psi)^m \in \mathbb{Z}[\mu]`.

## References

* K. Ireland and M. Rosen, _A Classical Introduction to Modern Number Theory_, 2nd ed.,
  Chapters 8 and 14.
-/

public section

namespace TauCeti

section FiniteRing

variable {R R' : Type*} [CommRing R] [Fintype R] [CommRing R'] [IsDomain R']

/-- *The field of definition of a Gauss sum.* If $`\chi^m = 1` and $`\psi^n = 1`, and {lean}`μ` and
{lean}`ζ` are primitive {lean}`m`-th and {lean}`n`-th roots of unity, then
$`g(\chi, \psi) \in \mathbb{Z}[\mu, \zeta]`. -/
theorem gaussSum_mem_algebraAdjoin {χ : MulChar R R'} {ψ : AddChar R R'} {m n : ℕ} [NeZero m]
    [NeZero n] (hχ : χ ^ m = 1) (hψ : ψ ^ n = 1) {μ ζ : R'} (hμ : IsPrimitiveRoot μ m)
    (hζ : IsPrimitiveRoot ζ n) : gaussSum χ ψ ∈ Algebra.adjoin ℤ {μ, ζ} := by
  refine Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.mul_mem _ ?_ ?_
  · by_cases hx : IsUnit x
    · refine Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert μ {ζ})) ?_
      refine hμ.mem_algebraAdjoin_of_pow_eq_one ?_
      rw [← hx.unit_spec, ← MulChar.pow_apply_coe, hχ, MulChar.one_apply_coe]
    · rw [χ.map_nonunit hx]
      exact Subalgebra.zero_mem _
  · refine Algebra.adjoin_mono (Set.subset_insert μ {ζ}) ?_
    refine hζ.mem_algebraAdjoin_of_pow_eq_one ?_
    rw [← pow_apply, hψ, one_apply]

/-- *The Galois action on a Gauss sum, read on roots of unity.* Let $`\chi^m = 1` and $`\psi^n = 1`,
and let {lean}`μ` and {lean}`ζ` be primitive {lean}`m`-th and {lean}`n`-th roots of unity. If a ring
endomorphism {lean}`σ` sends {lean}`μ` to $`\mu^t` and {lean}`ζ` to $`\zeta^c`, and {lean}`c` is a
unit, then $`\sigma (g(\chi, \psi)) = (\chi^t)^{-1} (c) g(\chi^t, \psi)`. -/
theorem map_gaussSum_of_apply_eq_pow {χ : MulChar R R'} {ψ : AddChar R R'} {m n : ℕ} [NeZero m]
    [NeZero n] (hχ : χ ^ m = 1) (hψ : ψ ^ n = 1) {μ ζ : R'} (hμ : IsPrimitiveRoot μ m)
    (hζ : IsPrimitiveRoot ζ n) {σ : R' →+* R'} {t c : ℕ} (hσμ : σ μ = μ ^ t)
    (hσζ : σ ζ = ζ ^ c) (hc : IsUnit (c : R)) :
    σ (gaussSum χ ψ) = (χ ^ t)⁻¹ c * gaussSum (χ ^ t) ψ :=
  map_gaussSum_of_compAddChar_eq_pow (MulChar.ringHomComp_eq_pow hχ hμ hσμ)
    (MonoidHom.compAddChar_eq_pow hψ hζ (σ := σ.toMonoidHom) hσζ) hc

/-- *The endomorphism $`\sigma_c`.* If {lean}`σ` fixes the primitive {lean}`m`-th root of unity
{lean}`μ`, with $`\chi^m = 1`, and sends {lean}`ζ` to $`\zeta^c` for a unit {lean}`c`, then
$`\sigma (g(\chi, \psi)) = \chi^{-1} (c) g(\chi, \psi)`. -/
theorem map_gaussSum_eq_inv_apply_mul {χ : MulChar R R'} {ψ : AddChar R R'} {m n : ℕ} [NeZero m]
    [NeZero n] (hχ : χ ^ m = 1) (hψ : ψ ^ n = 1) {μ ζ : R'} (hμ : IsPrimitiveRoot μ m)
    (hζ : IsPrimitiveRoot ζ n) {σ : R' →+* R'} {c : ℕ} (hσμ : σ μ = μ) (hσζ : σ ζ = ζ ^ c)
    (hc : IsUnit (c : R)) : σ (gaussSum χ ψ) = χ⁻¹ c * gaussSum χ ψ := by
  simpa using map_gaussSum_of_apply_eq_pow hχ hψ hμ hζ (t := 1) (by rw [hσμ, pow_one]) hσζ hc

/-- *The endomorphism $`\tau_t`.* If {lean}`σ` sends the primitive {lean}`m`-th root of unity
{lean}`μ` to $`\mu^t`, with $`\chi^m = 1`, and fixes {lean}`ζ`, then
$`\sigma (g(\chi, \psi)) = g(\chi^t, \psi)`. -/
theorem map_gaussSum_eq_gaussSum_pow_left {χ : MulChar R R'} {ψ : AddChar R R'} {m n : ℕ}
    [NeZero m] [NeZero n] (hχ : χ ^ m = 1) (hψ : ψ ^ n = 1) {μ ζ : R'} (hμ : IsPrimitiveRoot μ m)
    (hζ : IsPrimitiveRoot ζ n) {σ : R' →+* R'} {t : ℕ} (hσμ : σ μ = μ ^ t) (hσζ : σ ζ = ζ) :
    σ (gaussSum χ ψ) = gaussSum (χ ^ t) ψ := by
  simpa using map_gaussSum_of_apply_eq_pow hχ hψ hμ hζ (c := 1) hσμ (by rw [hσζ, pow_one])
    (by simp)

end FiniteRing

/-- *The {lean}`m`-th power of a Gauss sum.* Over a finite field, if $`\chi^m = 1` and {lean}`μ` is
a primitive {lean}`m`-th root of unity, then $`g(\chi, \psi)^m \in \mathbb{Z}[\mu]`. -/
theorem _root_.AddChar.gaussSum_pow_mem_algebraAdjoin {F R : Type*} [Field F] [Fintype F]
    [CommRing R] [IsDomain R] {χ : MulChar F R} (ψ : AddChar F R) {m : ℕ}
    (hχ : χ ^ m = 1) {μ : R} (hμ : IsPrimitiveRoot μ m) :
    gaussSum χ ψ ^ m ∈ Algebra.adjoin ℤ {μ} := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact pow_zero (gaussSum χ ψ) ▸ Subalgebra.one_mem _
  have : NeZero m := ⟨hm⟩
  -- Reduce to the power `orderOf χ`, with `m = orderOf χ * a`.
  obtain ⟨a, ha⟩ := orderOf_dvd_of_pow_eq_one hχ
  rw [ha, pow_mul]
  refine Subalgebra.pow_mem _ ?_ a
  rcases eq_or_ne ψ 1 with rfl | hψ
  · refine Subalgebra.pow_mem _ (Subalgebra.sum_mem _ fun x _ ↦ ?_) _
    rw [one_apply, mul_one]
    exact MulChar.apply_mem_algebraAdjoin_of_pow_eq_one hχ hμ x
  rcases (Nat.one_le_iff_ne_zero.mpr χ.orderOf_pos.ne').eq_or_lt with h | h
  · -- For `χ = 1` the Gauss sum is `-1`.
    rw [← h, pow_one, orderOf_eq_one_iff.mp h.symm, gaussSum_one_left hψ]
    exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)
  · rw [gaussSum_pow_eq_prod_jacobiSum h (AddChar.IsPrimitive.of_ne_one hψ)]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (MulChar.apply_mem_algebraAdjoin_of_pow_eq_one hχ hμ _) (Subalgebra.natCast_mem _ _))
      (Subalgebra.prod_mem _ fun i _ ↦ ?_)
    exact jacobiSum_mem_algebraAdjoin_of_pow_eq_one hχ
      (by rw [← pow_mul, mul_comm, pow_mul, hχ, one_pow]) hμ

end TauCeti
