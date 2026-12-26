/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# Lengths of kernels and power torsion

The kernel of a composite sits in a short exact sequence with the kernel of the first map and the
intersection of its image with the kernel of the second. Iterating the resulting length bound
controls power torsion by the first torsion layer, even when the ambient module has infinite length.
For a scalar $`r` on a module of finite length, the kernel $`M[r]` and the cokernel $`M / rM` of
multiplication by $`r` have the same length
({forward}`TauCeti.length_quotSMulTop_eq_length_torsionBy`). Two comparisons of quotient lengths
along a linear map are also recorded: by a preimage, and modulo torsion along a surjection.

The scalar-power estimate is used in the length argument for the minus part of the wild kernel in
Levent Alpöge's Riemann hypothesis formalization (the module UpperTheory.V.Odd.StickBound of that
project, the file
Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZeroMemUnrHom.lean).
-/

public section

namespace LinearMap

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The extra length in the kernel of $`g \circ f`, beyond that of {lean}`ker f`, is the length
of the part of {lean}`ker g` in the image of {lean}`f`. -/
theorem length_ker_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Module.length R (ker (g ∘ₗ f)) =
      Module.length R (ker f) + Module.length R ↥(ker g ⊓ range f) := by
  have h := (f.submoduleComap (ker g)).length_eq_length_ker_add_length_range
  rw [ker_submoduleComap, range_submoduleComap, ← ker_comp,
    (Submodule.submoduleOfEquivOfLe (ker_le_ker_comp f g)).length_eq,
    (Submodule.submoduleOfEquivInf (range f) (ker g)).length_eq] at h
  exact h

/-- The kernel of a composite has length at most the sum of the two kernel lengths. -/
theorem length_ker_comp_le (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Module.length R (ker (g ∘ₗ f)) ≤ Module.length R (ker f) + Module.length R (ker g) := by
  rw [f.length_ker_comp g]
  exact add_le_add le_rfl (Submodule.length_mono inf_le_left)

/-- If {lean}`p` is the preimage of {lean}`q` under {lean}`f`, then $`M / p` is no longer than
$`N / q`. -/
theorem length_quotient_le_of_comap_eq (f : M →ₗ[R] N) {p : Submodule R M}
    {q : Submodule R N} (h : q.comap f = p) :
    Module.length R (M ⧸ p) ≤ Module.length R (N ⧸ q) := by
  subst h
  exact Module.length_le_of_injective (Submodule.mapQ _ _ f le_rfl)
    (ker_eq_bot.1 (by rw [Submodule.ker_mapQ, Submodule.mkQ_map_self]))

end LinearMap

namespace Module.End

/-- The kernel of the {lean}`n`th iterate has length at most {lean}`n` times the length of the
kernel of the original endomorphism. The ambient module need not have finite length. -/
theorem length_ker_pow_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : End R M) (n : ℕ) :
    Module.length R (LinearMap.ker (f ^ n)) ≤ n * Module.length R (LinearMap.ker f) := by
  induction n with
  | zero => simp [subsingleton_iff]
  | succ n ih =>
    rw [pow_succ', mul_eq_comp, Nat.cast_succ, add_mul, one_mul]
    exact ((f ^ n).length_ker_comp_le f).trans (add_le_add ih le_rfl)

end Module.End

namespace Submodule

/-- The elements killed by $`a^n` have length at most {lean}`n` times the length of the elements
killed by {lean}`a`, with lengths measured in {lean}`ℕ∞`. -/
theorem length_torsionBy_pow_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (n : ℕ) :
    Module.length R (torsionBy R M (a ^ n)) ≤ n * Module.length R (torsionBy R M a) := by
  have hker (r : R) : LinearMap.ker (algebraMap R (Module.End R M) r) = torsionBy R M r := by
    ext x
    simp [LinearMap.mem_ker, mem_torsionBy_iff]
  rw [← hker, ← hker, map_pow]
  exact Module.End.length_ker_pow_le _ n

/-- A submodule of the $`a^n`-torsion can be bounded using the {lean}`a`-torsion of the ambient
module; the ambient module itself need not be torsion. -/
theorem length_le_mul_length_torsionBy_of_le {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] (P : Submodule R M) {a : R} {n : ℕ}
    (hP : P ≤ torsionBy R M (a ^ n)) :
    Module.length R P ≤ n * Module.length R (torsionBy R M a) :=
  (length_mono hP).trans (length_torsionBy_pow_le a n)

/-- If {lean}`f` is surjective and $`C' \cdot f x = 0` implies $`C \cdot x = 0`, then {lean}`M`
modulo its {lean}`C`-torsion is no longer than {lean}`N` modulo its {lean}`C'`-torsion. -/
theorem length_quotient_torsionBy_le_of_surjective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) {C C' : R} (h : ∀ x, C' • f x = 0 → C • x = 0) :
    Module.length R (M ⧸ torsionBy R M C) ≤ Module.length R (N ⧸ torsionBy R N C') := by
  rw [← f.length_quotient_comap_of_surjective hf (torsionBy R N C')]
  exact TauCeti.length_quotient_anti fun x hx ↦
    (mem_torsionBy_iff _ _).2 (h x ((mem_torsionBy_iff _ _).1 (mem_comap.1 hx)))

end Submodule

namespace TauCeti

open Submodule

open scoped Pointwise

/-- *The kernel and the cokernel of a scalar on a module of finite length have the same length*:
$`\operatorname{length}(M / rM) = \operatorname{length}(M[r])` when {lean}`M` has finite length. -/
theorem length_quotSMulTop_eq_length_torsionBy {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (hM : Module.length R M ≠ ⊤) :
    Module.length R (QuotSMulTop r M) = Module.length R (torsionBy R M r) := by
  have hrange : LinearMap.range (DistribSMul.toLinearMap R M r) = r • ⊤ := by
    rw [pointwise_smul_def, Submodule.map_top]
  have hker : LinearMap.ker (DistribSMul.toLinearMap R M r) = torsionBy R M r := by
    ext x
    simp [mem_torsionBy_iff]
  rw [← (quotEquivOfEq _ _ hrange).length_eq,
    LinearMap.length_quotient_range_eq_length_ker _ hM, hker]

end TauCeti
