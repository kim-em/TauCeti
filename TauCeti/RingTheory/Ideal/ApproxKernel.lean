/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility and kernel criteria under $`p`-power approximation

General commutative-semiring criteria for transferring divisibility and principal-ideal kernels
along a ring homomorphism $`h` from $`A` to $`B` when every element of $`B` admits $`p`-power
approximations from $`A` modulo an element $`\mu` in the kernel:

* {forward}`RingHom.dvd_of_forall_map_eq_zero`: transfers divisibility by $`h \nu` from a family of
  homomorphisms $`\theta_A` from $`A` to $`R` to a commuting family $`\theta_B` from $`B` to $`R`,
  both indexed by $`\iota`.
* {forward}`RingHom.dvd_of_forall_iterate_map_eq_zero`: specialization to iterated endomorphisms
  $`\theta_A \circ \varphi_A^{[s(j)]}` and $`\theta_B \circ \varphi_B^{[s(j)]}`.
* {forward}`RingHom.ker_eq_span_singleton_of_approx`: deduces $`\ker \theta_B = (h(\xi))` from
  $`\ker \theta_A = (\xi)` under $`p`-power approximation modulo $`\mu \in \ker \theta_A`.

## References

* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  *148* (1998), 485–571.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings] (the source's
  divisibility lemma for thetaBPlus along Frobenius iterates, the source's characterization of the
  kernel of thetaBPlus).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[CrystallineRings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
-/

public section

namespace RingHom

variable {A B R : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring R]

/-- Transfer of simultaneous-kernel divisibility from {lean}`A` to {lean}`B` along a {lean}`p`-power
approximation modulo an element {lean}`μ` killed by every $`\theta_A(j)`. -/
theorem dvd_of_forall_map_eq_zero {ι : Type*} (h : A →+* B) (θA : ι → A →+* R)
    (θB : ι → B →+* R) (hθ : ∀ (j : ι) (a : A), θB j (h a) = θA j a) {p μ ν : A}
    (hp : IsUnit (h p)) (hμ : ∀ j : ι, θA j μ = 0) {y : B}
    (happrox : ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h μ * z)
    (hν : ∀ a : A, (∀ j : ι, θA j a = 0) → ν ∣ a) (hy : ∀ j : ι, θB j y = 0) : h ν ∣ y := by
  obtain ⟨n, a, z, hyn⟩ := happrox
  have hνμ : ν ∣ μ := hν μ hμ
  have hνa : ν ∣ a := by
    refine hν a fun j ↦ ?_
    have heq := congrArg (θB j) hyn
    simpa only [map_mul, map_add, hθ, hy j, hμ j, mul_zero, zero_mul, add_zero] using heq.symm
  exact (hp.pow n).dvd_mul_left.mp
    (hyn ▸ dvd_add (map_dvd h hνa) ((map_dvd h hνμ).mul_right _))

/-- Transfer of iterated-endomorphism kernel divisibility from {lean}`A` to {lean}`B` along
{lean}`p`-power approximations modulo an element {lean}`μ` killed by all
$`\theta_A \circ \varphi_A^{[s(j)]}`. -/
theorem dvd_of_forall_iterate_map_eq_zero (h : A →+* B) (φA : A →+* A) (φB : B →+* B)
    (hφ : ∀ a : A, φB (h a) = h (φA a)) (θA : A →+* R) (θB : B →+* R)
    (hθ : ∀ a : A, θB (h a) = θA a) {p μ ν : A} (hp : IsUnit (h p)) {s : ℕ → ℕ}
    (hμ : ∀ j : ℕ, θA (φA^[s j] μ) = 0) {y : B}
    (happrox : ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h μ * z)
    (hν : ∀ a : A, (∀ j : ℕ, θA (φA^[s j] a) = 0) → ν ∣ a)
    (hy : ∀ j : ℕ, θB (φB^[s j] y) = 0) : h ν ∣ y := by
  let ψA (j : ℕ) : A →+* R := θA.comp (φA ^ s j)
  let ψB (j : ℕ) : B →+* R := θB.comp (φB ^ s j)
  refine h.dvd_of_forall_map_eq_zero ψA ψB (fun j a ↦ ?_) hp
    (fun j ↦ by simpa only [ψA, RingHom.comp_apply, RingHom.coe_pow] using hμ j) happrox
    (fun a ha ↦ hν a fun j ↦ by simpa only [ψA, RingHom.comp_apply, RingHom.coe_pow] using ha j)
    (fun j ↦ by simpa only [ψB, RingHom.comp_apply, RingHom.coe_pow] using hy j)
  have hcomm : φB^[s j] (h a) = h (φA^[s j] a) :=
    ((Function.Semiconj.iterate_right (f := h) (fun b ↦ (hφ b).symm) (s j)) a).symm
  simpa only [ψA, ψB, RingHom.comp_apply, RingHom.coe_pow] using
    (congrArg θB hcomm).trans (hθ _)

/-- Under {lean}`p`-power approximation modulo {lean}`μ ∈ ker θA`, $`\ker \theta_A = (\xi)` gives
$`\ker \theta_B = (h(\xi))`. -/
theorem ker_eq_span_singleton_of_approx (θB : B →+* R) (h : A →+* B) (θA : A →+* R)
    (hθ : ∀ a : A, θB (h a) = θA a) {p ξ μ : A} (hp : IsUnit (h p)) (hμ : θA μ = 0)
    (hker : ∀ a : A, θA a = 0 ↔ ξ ∣ a)
    (happrox : ∀ y : B, ∃ (n : ℕ) (a : A) (z : B), h p ^ n * y = h a + h μ * z) :
    _root_.RingHom.ker θB = Ideal.span {h ξ} := by
  ext y
  rw [_root_.RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨fun hy ↦ h.dvd_of_forall_map_eq_zero (ι := Unit) (fun _ ↦ θA) (fun _ ↦ θB)
    (fun _ ↦ hθ) hp (fun _ ↦ hμ) (happrox y) (fun a ha ↦ (hker a).mp (ha ())) (fun _ ↦ hy), ?_⟩
  rintro ⟨c, rfl⟩
  rw [map_mul, hθ, (hker ξ).mpr dvd_rfl, zero_mul]

end RingHom
