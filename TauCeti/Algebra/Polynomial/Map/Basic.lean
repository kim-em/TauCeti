/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial coefficient maps

For a ring endomorphism $`\sigma`, a ring homomorphism from $`R` to $`R`, raising
{forward_lean (ns := Polynomial)}`Polynomial.mapRingHom (σ : ℤ →+* ℤ)` to the $`l`-th power
({forward}`Polynomial.mapRingHom_pow`) and iterating it $`l` times
({forward}`Polynomial.mapRingHom_iterate_apply`) both equal mapping coefficients by $`\sigma^l`.

An injective coefficient map detects constant polynomials: $`\operatorname{map}(f, p) = C(f(a))`
exactly when $`p = C(a)` ({forward}`Polynomial.map_eq_C_iff_of_injective`).

An injective coefficient map $`f` (a ring homomorphism from $`R` to $`S`) preserves the multiplicity
of every linear factor $`X - C(a)` ({forward}`Polynomial.multiplicity_X_sub_C_map`), in particular
of $`X` ({forward}`Polynomial.multiplicity_X_map`).

For a surjective coefficient map $`f` whose kernel consists of the multiples of $`m`, two
polynomials have coprime images exactly when they satisfy a Bézout relation modulo $`m`
({forward}`Polynomial.isCoprime_map_iff_exists_C_dvd`).
-/

public section

namespace Polynomial

/-- Raising {lean}`Polynomial.mapRingHom σ` to the {lean}`l`-th power maps coefficients by
$`\sigma^l`. -/
theorem mapRingHom_pow {R : Type*} [Semiring R] (σ : R →+* R) (l : ℕ) :
    mapRingHom σ ^ l = mapRingHom (σ ^ l) := by
  induction l with
  | zero => exact RingHom.ext fun f ↦ by simp [RingHom.one_def]
  | succ l ih =>
    exact RingHom.ext fun f ↦ by
      rw [pow_succ', pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, coe_mapRingHom,
        coe_mapRingHom, coe_mapRingHom, Polynomial.map_map, RingHom.mul_def]

/-- Iterating {lean}`Polynomial.mapRingHom σ` {lean}`l` times maps coefficients by $`\sigma^l`. -/
theorem mapRingHom_iterate_apply {R : Type*} [Semiring R] (σ : R →+* R) (l : ℕ) (f : R[X]) :
    (mapRingHom σ)^[l] f = f.map (σ ^ l) := by
  rw [← RingHom.coe_pow, mapRingHom_pow, coe_mapRingHom]

/-- An injective coefficient map detects constant polynomials: {lean}`p.map f = C (f a)` exactly
when {lean}`p = C a`. -/
theorem map_eq_C_iff_of_injective {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) {p : R[X]} {a : R} :
    p.map f = C (f a) ↔ p = C a := by
  rw [← map_C, (map_injective f hf).eq_iff]

section Multiplicity

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}

/-- An injective coefficient map preserves the multiplicity of the linear factor {lean}`X - C a`. -/
theorem multiplicity_X_sub_C_map (hf : Function.Injective f) (p : R[X]) (a : R) :
    multiplicity (X - C (f a)) (p.map f) = multiplicity (X - C a) p := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have h := eq_rootMultiplicity_map (p := p) hf a
  simpa [rootMultiplicity_eq_multiplicity, hp, Polynomial.map_eq_zero_iff hf, eq_comm] using h

/-- An injective coefficient map preserves the multiplicity of {name}`X`. -/
theorem multiplicity_X_map (hf : Function.Injective f) (p : R[X]) :
    multiplicity (X : S[X]) (p.map f) = multiplicity X p := by
  simpa using multiplicity_X_sub_C_map hf p 0

end Multiplicity

/-- Let {lean}`f : R →+* S` be surjective, with the multiples of {lean}`m` as its kernel. The images
of {lean}`g` and {lean}`h` in $`S[X]` are coprime exactly when $`s g + t h \equiv 1` modulo
{lean}`m` for some $`s` and $`t`. -/
theorem isCoprime_map_iff_exists_C_dvd {R S : Type*} [Ring R] [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) {m : R} (hm : ∀ a, f a = 0 ↔ m ∣ a) {g h : R[X]} :
    IsCoprime (g.map f) (h.map f) ↔ ∃ s t : R[X], C m ∣ s * g + t * h - 1 := by
  have hdvd (p : R[X]) : C m ∣ p - 1 ↔ p.map f = 1 := by
    have h0 : C m ∣ p - 1 ↔ (p - 1).map f = 0 := by
      -- `Polynomial.ext_iff` is deprecated in favour of `AddMonoidAlgebra.ext_iff`
      simp only [C_dvd_iff_dvd_coeff, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff, coeff_map,
        coeff_zero, hm]
    rw [h0, Polynomial.map_sub, Polynomial.map_one, sub_eq_zero]
  simp only [IsCoprime, hdvd, Polynomial.map_add, Polynomial.map_mul,
    (map_surjective f hf).exists]

end Polynomial
