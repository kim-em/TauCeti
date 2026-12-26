/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Trunc
import scripts.DocRoles

set_option doc.verso true

/-!
# Adically separated homomorphisms out of power series

Two ring homomorphisms out of a formal power series ring $`R[\![X]\!]` that agree on constants and
on $`X` differ on any series $`g` by a multiple of $`\varphi X^n`
({forward}`RingHom.powerSeries_sub_eq_pow_mul_shift`). In particular, if the target is an
$`I`-adically Hausdorff commutative ring $`S` and $`\varphi X \in I`, then $`\varphi = \psi`
({forward}`RingHom.ext_powerSeries_of_isHausdorff`).

Similarly, for an $`S`-algebra homomorphism $`\operatorname{ev}` from $`S[\![X]\!]` to $`B` with
$`\operatorname{algebraMap}(S, B, z) = \operatorname{algebraMap}(S, B, q) \cdot \operatorname{ev}(X)`,
repeated truncation expresses $`q^D \cdot ev(G)` as an element of $`S` plus $`z^D \cdot ev(G')`
({forward}`AlgHom.exists_pow_mul_eval_eq_add_pow_mul`), implying that every $`S`-linear endomorphism
of $`B` fixing $`1` fixes $`\operatorname{ev}(G)` when $`q` is a unit in $`B` and $`B` is
$`z`-adically Hausdorff ({forward}`AlgHom.map_eval_eq_of_isUnit_of_isHausdorff`).

## Main results

* {forward}`RingHom.powerSeries_sub_eq_pow_mul_shift`: truncation-tail factorization of
  $`\varphi g - \psi g`.
* {forward}`RingHom.ext_powerSeries_of_isHausdorff`: adic uniqueness of ring homomorphisms
  from $`R[\![X]\!]` to $`S`.
* {forward}`AlgHom.exists_pow_mul_eval_eq_add_pow_mul`: denominator-clearing truncation of
  $`\operatorname{ev}(G)` at
  $`\operatorname{algebraMap}(S, B, z) = \operatorname{algebraMap}(S, B, q) \cdot \operatorname{ev}(X)`.
* {forward}`AlgHom.map_eval_eq_of_isUnit_of_isHausdorff`: every $`S`-linear endomorphism of $`B`
  fixing $`1` fixes $`\operatorname{ev}(G)` when $`q` is a unit in $`B` and $`B` is $`z`-adically
  Hausdorff.

## References

* M. Kisin, _Crystalline representations and F-crystals_, Progr. Math. 253 (2006), on Dwork-style
  Frobenius radius factorizations.
* Adapted from the source's extensionality lemma for ring homomorphisms out of power series into
  Hausdorff rings (in its namespace New.Lift.Chart) in src/Lib/PadicHodge/Kisin/Charts.lean of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), generalized from $`W(O_{C^\flat})` to any $`I`-adically Hausdorff
  commutative ring $`S` and semiring $`R`.
* Adapted from the source's lemma clearing powers of $`p` in $`\operatorname{ev}` against powers of
  $`z` (in its namespace New.Lift.Chart) and its lemma evaluating the extended coordinate at the
  one-index in src/Lib/PadicHodge/RadiusLemma.lean of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), generalized to $`S`-algebra homomorphisms $`\operatorname{ev}`
  from $`S[\![X]\!]` to $`B` satisfying
  $`\operatorname{algebraMap}(S, B, z) = \operatorname{algebraMap}(S, B, q) \cdot \operatorname{ev}(X)`.
-/

public section

open Ideal PowerSeries

namespace RingHom

/-- If two ring homomorphisms out of {lean}`R⟦X⟧` agree on constants and on {name}`X`, then the
difference of their images on any power series {lean}`g` factors through {lean}`φ X ^ n`. -/
theorem powerSeries_sub_eq_pow_mul_shift {R S : Type*} [Semiring R] [Ring S]
    {φ ψ : R⟦X⟧ →+* S} (hC : ∀ r, φ (C r) = ψ (C r)) (hX : φ X = ψ X) (g : R⟦X⟧) (n : ℕ) :
    φ g - ψ g = φ X ^ n *
      (φ (PowerSeries.mk fun i ↦ coeff (i + n) g) -
        ψ (PowerSeries.mk fun i ↦ coeff (i + n) g)) := by
  have hpoly : φ.comp Polynomial.coeToPowerSeries.ringHom =
      ψ.comp Polynomial.coeToPowerSeries.ringHom :=
    Polynomial.ringHom_ext (fun r ↦ by simpa using hC r) (by simpa using hX)
  have htrunc : φ (PowerSeries.trunc n g : _) = ψ (PowerSeries.trunc n g : _) :=
    RingHom.congr_fun hpoly (PowerSeries.trunc n g)
  conv_lhs => rw [g.eq_X_pow_mul_shift_add_trunc n]
  simp only [map_add, map_mul, map_pow, hX, htrunc, add_sub_add_right_eq_sub, mul_sub]

/-- Two ring homomorphisms out of a power-series ring {lean}`R⟦X⟧` into an {lean}`I`-adically
Hausdorff commutative ring {lean}`S` agree if they agree on constants and send {name}`X` to the same
element of {lean}`I`. -/
theorem ext_powerSeries_of_isHausdorff {R S : Type*} [Semiring R] [CommRing S] {I : Ideal S}
    [IsHausdorff I S] {φ ψ : R⟦X⟧ →+* S} (hC : ∀ r, φ (C r) = ψ (C r))
    (hX : φ X = ψ X) (hmem : φ X ∈ I) : φ = ψ := by
  ext g
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ SModEq.sub_mem.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top, powerSeries_sub_eq_pow_mul_shift hC hX g n]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem n)

end RingHom

namespace AlgHom

/-- Repeated denominator-clearing truncation of {lean}`ev : S⟦X⟧ →ₐ[S] B` when
{lean}`algebraMap S B z = algebraMap S B q * ev X`: at order {lean}`D`, $`q^D \cdot ev(G)` equals an
element of {lean}`S` plus $`z^D \cdot ev(G')`. -/
theorem exists_pow_mul_eval_eq_add_pow_mul {S B : Type*} [CommSemiring S] [CommSemiring B]
    [Algebra S B] (ev : S⟦X⟧ →ₐ[S] B) {q z : S} (hX : algebraMap S B z = algebraMap S B q * ev X)
    (D : ℕ) (G : S⟦X⟧) :
    ∃ (s : S) (G' : S⟦X⟧),
      algebraMap S B q ^ D * ev G = algebraMap S B s + algebraMap S B z ^ D * ev G' := by
  induction D with
  | zero => exact ⟨0, G, by simp⟩
  | succ D ih =>
    obtain ⟨s, G', hs⟩ := ih
    refine ⟨q * (s + constantCoeff G' * z ^ D), PowerSeries.mk fun i ↦ coeff (i + 1) G', ?_⟩
    have hsplit : ev G' = ev X * ev (PowerSeries.mk fun i ↦ coeff (i + 1) G') +
        algebraMap S B (constantCoeff G') := by
      simpa [map_add, map_mul, PowerSeries.C_eq_algebraMap] using
        congrArg ev G'.eq_X_mul_shift_add_const
    rw [pow_succ', mul_assoc, hs]
    simp only [hsplit, map_mul, map_add, map_pow, pow_succ', hX]
    ring

/-- If {lean}`ev : S⟦X⟧ →ₐ[S] B` satisfies {lean}`algebraMap S B z = algebraMap S B q * ev X`, where
{lean}`algebraMap S B q` is a unit in {lean}`B` and {lean}`B` is {lean}`(algebraMap S B z)`-adically
Hausdorff, then every {lean}`S`-linear endomorphism {lean}`π : B →ₗ[S] B` with {lean}`π 1 = 1` fixes
{lean}`ev G` for all {lean}`G : S⟦X⟧`. -/
theorem map_eval_eq_of_isUnit_of_isHausdorff {S B : Type*} [CommSemiring S] [CommRing B]
    [Algebra S B] (ev : S⟦X⟧ →ₐ[S] B) {q z : S} (hX : algebraMap S B z = algebraMap S B q * ev X)
    (hq : IsUnit (algebraMap S B q)) [IsHausdorff (Ideal.span {algebraMap S B z}) B]
    (π : B →ₗ[S] B) (hπ1 : π 1 = 1) (G : S⟦X⟧) :
    π (ev G) = ev G := by
  refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {algebraMap S B z})).mpr fun n ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  obtain ⟨s, G', hs⟩ := ev.exists_pow_mul_eval_eq_add_pow_mul hX n G
  have hπ_alg (a : S) : π (algebraMap S B a) = algebraMap S B a := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ1]
  have hπ_lhs : π (algebraMap S B q ^ n * ev G) = algebraMap S B q ^ n * π (ev G) := by
    simpa [map_pow] using π.map_algebraMap_mul (ev G) (q ^ n)
  have hπ_rhs : π (algebraMap S B z ^ n * ev G') = algebraMap S B z ^ n * π (ev G') := by
    simpa [map_pow] using π.map_algebraMap_mul (ev G') (z ^ n)
  have hπ_hs : algebraMap S B q ^ n * π (ev G) =
      algebraMap S B s + algebraMap S B z ^ n * π (ev G') := by
    simpa [hπ_lhs, hπ_rhs, map_add, hπ_alg] using congrArg π hs
  have hdiff : algebraMap S B q ^ n * (π (ev G) - ev G) =
      algebraMap S B z ^ n * (π (ev G') - ev G') := by
    rw [mul_sub, hπ_hs, hs]; ring
  rw [← (hq.pow n).dvd_mul_left, hdiff]
  exact dvd_mul_right _ _

end AlgHom
