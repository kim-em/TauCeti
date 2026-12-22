/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Action.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded-denominator congruence transfer for semilinear endomorphisms

Elementary congruence transfer identities for a $`\varphi`-semilinear endomorphism $`\psi` of $`M`
over a commutative ring $`B`, together with the {name}`MulSemiringAction` specialization on an
arbitrary $`B`-submodule $`P`:

* {forward}`LinearMap.sq_smul_map_sub_eq`: exact displacement identity
  $`E^2 \cdot (\psi x - x) = v \cdot (E \cdot (\psi s - s) - (\varphi E - E) \cdot s)` when
  $`E = \varphi(E) \cdot v` and $`E \cdot x = s`.
* {forward}`LinearMap.sq_smul_map_sub_mem`: if $`\varphi E \mid E`, $`E \cdot x = s`, and both
  $`\psi s - s` and $`(\varphi E - E) \cdot s` lie in a $`B`-submodule $`P`, then
  $`E^2 \cdot (\psi x - x) \in P`.
* {forward}`LinearMap.pow_two_mul_smul_map_sub_mem`: power-denominator transfer—if
  $`\varphi E \mid E`, $`E^m \cdot x = s`, $`\psi s - s \in P`, and
  $`(\varphi E - E) \cdot s \in P`, then $`E^{2 \cdot m} \cdot (\psi x - x) \in P`.
* {forward}`TauCeti.pow_two_mul_smul_sub_mem`: {name}`MulSemiringAction` specialization of
  {forward}`LinearMap.pow_two_mul_smul_map_sub_mem` for an arbitrary $`B`-submodule $`P`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/FrameTheorem.lean][FrameTheorem] (the source's lemma in its
KummerChart jump-lattice namespace showing that a power times a Galois-difference smul lies in a
span under a divisibility hypothesis).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FrameTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean
-/

public section

namespace LinearMap

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

/-- Exact displacement identity for a {lean}`φ`-semilinear endomorphism {lean}`ψ : M →ₛₗ[φ] M` on an
element $`x : M` with bounded denominator $`E \cdot x = s` when {lean}`E = φ E * v`. -/
theorem sq_smul_map_sub_eq {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {E v : B} {x s : M}
    (hv : E = φ E * v) (hx : E • x = s) :
    E ^ 2 • (ψ x - x) = v • (E • (ψ s - s) - (φ E - E) • s) := by
  have h1 : E ^ 2 • ψ x = v • (E • ψ s) := by
    have hE2 : E ^ 2 = v * E * φ E := by linear_combination E * hv
    calc E ^ 2 • ψ x = (v * E) • (φ E • ψ x) := by rw [hE2, mul_smul]
      _ = v • (E • ψ (E • x)) := by rw [mul_smul, ψ.map_smulₛₗ]
      _ = v • (E • ψ s) := by rw [hx]
  have h2 : E ^ 2 • x = v • (φ E • s) := by
    calc E ^ 2 • x = E • (E • x) := by rw [sq, mul_smul]
      _ = (v * φ E) • s := by rw [hx, mul_comm v (φ E), ← hv]
      _ = v • (φ E • s) := mul_smul v (φ E) s
  calc E ^ 2 • (ψ x - x) = E ^ 2 • ψ x - E ^ 2 • x := smul_sub _ _ _
    _ = v • (E • ψ s) - v • (φ E • s) := by rw [h1, h2]
    _ = v • (E • (ψ s - s) - (φ E - E) • s) := by module

/-- If {lean}`ψ : M →ₛₗ[φ] M` is {lean}`φ`-semilinear, {lean}`φ E ∣ E`, $`E \cdot x = s`, and both
{lean}`ψ s - s` and {lean}`(φ E - E) • s` lie in a {lean}`B`-submodule {lean}`P`, then
{lean}`E ^ 2 • (ψ x - x) ∈ P`. -/
theorem sq_smul_map_sub_mem {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {P : Submodule B M} {E : B} {x s : M}
    (hE : φ E ∣ E) (hx : E • x = s) (hs : ψ s - s ∈ P) (hEs : (φ E - E) • s ∈ P) :
    E ^ 2 • (ψ x - x) ∈ P := by
  obtain ⟨v, hv⟩ := hE
  rw [ψ.sq_smul_map_sub_eq hv hx]
  exact P.smul_mem v (P.sub_mem (P.smul_mem E hs) hEs)

/-- Power-denominator congruence transfer for an arbitrary {lean}`B`-submodule {lean}`P`: if
{lean}`φ E ∣ E`, $`E^m \cdot x = s`, {lean}`ψ s - s ∈ P`, and {lean}`(φ E - E) • s ∈ P`, then
{lean}`E ^ (2 * m) • (ψ x - x) ∈ P`. -/
theorem pow_two_mul_smul_map_sub_mem {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {P : Submodule B M} {E : B}
    {m : ℕ} {x s : M} (hE : φ E ∣ E) (hx : E ^ m • x = s) (hs : ψ s - s ∈ P)
    (hEs : (φ E - E) • s ∈ P) :
    E ^ (2 * m) • (ψ x - x) ∈ P := by
  have hEm : φ (E ^ m) ∣ E ^ m := map_pow φ E m ▸ pow_dvd_pow_of_dvd hE m
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (φ E) E m
  have hEms : (φ (E ^ m) - E ^ m) • s ∈ P := by
    rw [map_pow, hc, mul_comm, mul_smul]
    exact P.smul_mem c hEs
  rw [mul_comm, pow_mul]
  exact ψ.sq_smul_map_sub_mem hEm hx hs hEms

end LinearMap

namespace TauCeti

/-- {name}`MulSemiringAction` version of {name}`LinearMap.pow_two_mul_smul_map_sub_mem` for an
arbitrary {lean}`B`-submodule {lean}`P`. -/
theorem pow_two_mul_smul_sub_mem {G B M : Type*} [Monoid G] [CommRing B] [MulSemiringAction G B]
    [AddCommGroup M] [Module B M] [DistribMulAction G M] [SMulDistribClass G B M] (g : G)
    {P : Submodule B M} {E : B} {m : ℕ} {x s : M} (hE : g • E ∣ E) (hx : E ^ m • x = s)
    (hs : g • s - s ∈ P) (hEs : (g • E - E) • s ∈ P) :
    E ^ (2 * m) • (g • x - x) ∈ P :=
  LinearMap.pow_two_mul_smul_map_sub_mem (φ := MulSemiringAction.toRingHom G B g)
    { toFun := (g • ·), map_add' := smul_add g, map_smul' := smul_distrib_smul g }
    hE hx hs hEs

end TauCeti
