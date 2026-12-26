/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import TauCeti.RingTheory.RingHom.Free
public import TauCeti.RingTheory.SplitAlgebra.Basic

import TauCeti.LinearAlgebra.Dual.Divisibility
import scripts.DocRoles

set_option doc.verso true

/-!
# Hochster's endomorphism criterion for splitting

Let $`(R, \mathfrak{m})` be a local ring and $`\sigma : R \to R` (a ring homomorphism) an
endomorphism over which $`R` is free ({name}`RingHom.Free` σ), and let $`S` be an $`R`-algebra with
a ring endomorphism $`\tau` restricting to $`\sigma` on $`R`. If some $`R`-linear functional
$`\lambda : S \to R` has $`\lambda(1) \notin \sigma^j(\mathfrak{m}) R` for some $`j`, then $`S` is
split over $`R`: writing $`\lambda(1)` in a basis of $`R` over $`\sigma^j`, one coordinate is a
unit, and the corresponding coordinate functional $`\mu`, which is linear along $`\sigma^j`, gives
the retraction $`\mu \circ \lambda \circ \tau^j`.

Hochster's criterion makes this applicable to every nonzero functional. Suppose that $`r \in R` is
$`0` or a nonzerodivisor with $`\bigcap_n r^n R = 0` and that
$`\bigcap_j \sigma^j(\mathfrak{m}) R \subseteq r R`. If every functional took its value at $`1` in
$`r R`, then, since $`\lambda(s)` is the value at $`1` of $`\lambda \circ (s \cdot {-})`, every
value of every functional would lie in $`r R`; dividing by $`r` repeatedly, it would lie in
$`\bigcap_n r^n R = 0`. So a nonzero functional yields one whose value at $`1` lies outside $`r R`,
hence outside some $`\sigma^j(\mathfrak{m}) R`, and $`S` is split over $`R` as soon as
$`\operatorname{Hom}_R(S, R) \ne 0`. With $`r = 0` and $`\sigma` the Frobenius this is the splitting
criterion behind the direct summand theorem in characteristic $`p`.

No injectivity is asked of $`\tau` or of the structure map $`R \to S`; the latter is injective once
$`S` is split.

## Main results

* {forward}`TauCeti.SplitAlgebra.of_map_one_notMem_map_maximalIdeal`: a functional $`\lambda` with
  $`\lambda(1) \notin \sigma(\mathfrak{m}) R`, for $`\sigma` free and compatible with an
  endomorphism of $`S`, gives a splitting.
* {forward}`TauCeti.exists_linearMap_map_one_notMem_span_singleton`: if $`r` is $`0` or a
  nonzerodivisor with $`\bigcap_n r^n R = 0`, every algebra with a nonzero functional to $`R` has a
  functional whose value at $`1` lies outside $`r R`.
* {forward}`TauCeti.SplitAlgebra.of_ne_zero_of_endomorphism`: Hochster's endomorphism criterion.
* {forward}`TauCeti.SplitAlgebra.of_ne_zero_of_frobenius`: the case $`r = 0`, $`\sigma` the
  Frobenius of a local ring of characteristic $`p` that is free over its Frobenius and has
  $`\bigcap_j \mathfrak{m}^{[p^j]} R = 0`.

## References

* M. Hochster, _Contracted ideals from integral extensions of regular rings_, Nagoya Math. J. 51
  (1973), §1, Theorem 2.
* Y. André, _La conjecture du facteur direct_, Publ. Math. IHÉS 127 (2018), Annexe A.3,
  Proposition A.3.1, implication (c) ⇒ (b).
-/

public section

open IsLocalRing

namespace TauCeti

variable {R : Type*} [CommSemiring R]

section Semiring

variable {S : Type*} [Semiring S] [Algebra R S]

/-- Let $`(R, \mathfrak{m})` be a local ring that is free over an endomorphism {lean}`φ`, and let
{lean}`τ` be an endomorphism of the {lean}`R`-algebra {lean}`S` restricting to {lean}`φ` on
{lean}`R`. If an {lean}`R`-linear functional $`l : S \to R` has
$`l 1 \notin \varphi(\mathfrak{m}) R`, then {lean}`S` is split over {lean}`R`. -/
theorem SplitAlgebra.of_map_one_notMem_map_maximalIdeal [IsLocalRing R] {φ : R →+* R}
    (hφ : φ.Free) {τ : S →+* S} (hτ : ∀ a, τ (algebraMap R S a) = algebraMap R S (φ a))
    {l : S →ₗ[R] R} (hl : l 1 ∉ (maximalIdeal R).map φ) : SplitAlgebra R S := by
  obtain ⟨μ, hμ, hμ1⟩ := hφ.exists_addMonoidHom_eq_one hl
  have hτs (a : R) (s : S) : τ (a • s) = φ a • τ s := by simp [Algebra.smul_def, hτ]
  refine .of_map_one { toFun s := μ (l (τ s)), map_add' := by simp, map_smul' := fun a s ↦ ?_ } ?_
  · rw [hτs, map_smul, smul_eq_mul, hμ, RingHom.id_apply, smul_eq_mul]
  · simpa using hμ1

/-- Let $`r \in R` be $`0` or a nonzerodivisor with $`\bigcap_n r^n R = 0`. If an {lean}`R`-algebra
{lean}`S` has a nonzero {lean}`R`-linear functional $`l : S \to R`, then some {lean}`R`-linear
functional takes at $`1` a value outside $`r R`. -/
theorem exists_linearMap_map_one_notMem_span_singleton {r : R}
    (hr : ⨅ n, Ideal.span {r} ^ n = ⊥) (hr' : r = 0 ∨ IsSMulRegular R r) {l : S →ₗ[R] R}
    (hl : l ≠ 0) : ∃ l' : S →ₗ[R] R, l' 1 ∉ Ideal.span {r} := by
  by_contra! h
  -- Every value `l' s = (l' ∘ (s * ·)) 1` lies in `r R`.
  have h' (l' : S →ₗ[R] R) (s : S) : l' s ∈ Ideal.span {r} := by
    simpa using h (l' ∘ₗ LinearMap.mulLeft R s)
  refine hl (LinearMap.ext fun s ↦ ?_)
  rcases hr' with rfl | hr'
  · simpa using h' l s
  -- Dividing by `r` repeatedly, every value of every functional lies in every `rⁿ R`.
  have hpow (n : ℕ) : ∀ (l' : S →ₗ[R] R) (s : S), l' s ∈ Ideal.span {r} ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro l' s
      obtain ⟨μ, rfl⟩ := LinearMap.exists_smul_eq_of_forall_dvd hr'.isLeftRegular
        fun x ↦ Ideal.mem_span_singleton.1 (h' l' x)
      rw [pow_succ', LinearMap.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self r) (ih μ s)
  simpa [← Ideal.mem_bot, ← hr] using fun n ↦ hpow n l s

/-- *Hochster's endomorphism criterion.* Let $`(R, \mathfrak{m})` be a local ring and {lean}`σ` an
endomorphism over which {lean}`R` is free, and let $`r \in R` be $`0` or a nonzerodivisor with
$`\bigcap_n r^n R = 0` and $`\bigcap_j \sigma^j(\mathfrak{m}) R \subseteq r R`. Let {lean}`S` be an
{lean}`R`-algebra with an endomorphism {lean}`τ` restricting to {lean}`σ` on {lean}`R`. If some
{lean}`R`-linear functional $`S \to R` is nonzero, then {lean}`S` is split over {lean}`R`. -/
theorem SplitAlgebra.of_ne_zero_of_endomorphism [IsLocalRing R] {r : R}
    (hr : ⨅ n, Ideal.span {r} ^ n = ⊥) (hr' : r = 0 ∨ IsSMulRegular R r) {σ : R →+* R}
    (hσ : σ.Free) (hσr : ⨅ j, (maximalIdeal R).map (σ ^ j) ≤ Ideal.span {r}) {τ : S →+* S}
    (hτ : ∀ a, τ (algebraMap R S a) = algebraMap R S (σ a)) {l : S →ₗ[R] R} (hl : l ≠ 0) :
    SplitAlgebra R S := by
  obtain ⟨l', hl'⟩ := exists_linearMap_map_one_notMem_span_singleton hr hr' hl
  obtain ⟨j, hj⟩ : ∃ j, l' 1 ∉ (maximalIdeal R).map (σ ^ j) := by
    by_contra! h
    exact hl' (hσr (Ideal.mem_iInf.2 h))
  refine of_map_one_notMem_map_maximalIdeal (hσ.pow j) (τ := τ ^ j) (fun a ↦ ?_) hj
  have hsemi : Function.Semiconj (algebraMap R S) σ τ := fun a ↦ (hτ a).symm
  simpa [RingHom.coe_pow] using (hsemi.iterate_right j a).symm

end Semiring

/-- *Hochster's criterion in characteristic {lean}`p`.* Let $`(R, \mathfrak{m})` be a local ring of
exponential characteristic {lean}`p` that is free over its Frobenius, with
$`\bigcap_j \mathfrak{m}^{[p^j]} R = 0`, where $`\mathfrak{m}^{[p^j]}` is generated by the $`p^j`-th
powers of elements of $`\mathfrak{m}`. Then every {lean}`R`-algebra {lean}`S` of exponential
characteristic {lean}`p` with a nonzero {lean}`R`-linear functional $`S \to R` is split over
{lean}`R`. -/
theorem SplitAlgebra.of_ne_zero_of_frobenius {S : Type*} [CommSemiring S] [Algebra R S]
    [IsLocalRing R] (p : ℕ) [ExpChar R p] [ExpChar S p] (hR : (frobenius R p).Free)
    (hm : ⨅ j, (maximalIdeal R).map (iterateFrobenius R p j) = ⊥) {l : S →ₗ[R] R}
    (hl : l ≠ 0) : SplitAlgebra R S :=
  of_ne_zero_of_endomorphism (r := 0) (le_bot_iff.1 (iInf_le_of_le 1 (by simp))) (.inl rfl) hR
    (by simpa [iterateFrobenius_eq_pow] using hm.le) (τ := frobenius S p)
    (fun a ↦ ((algebraMap R S).map_frobenius p a).symm) hl

end TauCeti
