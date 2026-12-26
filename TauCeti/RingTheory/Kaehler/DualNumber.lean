/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Kähler differentials of quotients of the dual numbers

Let $`k` be a commutative ring and let $`\psi : k[\varepsilon]/(\varepsilon^2) \to S` be a
surjective $`k`-algebra map. Every $`s = \psi(a + b\varepsilon)` has
$`d s = b \cdot d(\psi \varepsilon)`, so $`\Omega_{S/k}` is spanned by $`d(\psi \varepsilon)`.
Taking $`\psi` to be the identity, $`\Omega_{k[\varepsilon]/k}` is spanned by $`d\varepsilon`, so
its exterior powers of degree at least $`2` vanish.

Now let $`k` be a field in which $`2 \ne 0` and let $`\psi : k[\varepsilon]/(\varepsilon^2) \to S`
be a surjective $`k`-algebra map. The Kähler differentials $`\Omega_{S/k}` are spanned by
$`d(\psi \varepsilon)`, and $`2 \psi(\varepsilon) d(\psi \varepsilon) = d(\psi(\varepsilon^2)) = 0`,
so $`\psi \varepsilon` kills $`\Omega_{S/k}`. In particular, when $`\psi \varepsilon \ne 0`,
$`\Omega_{S/k}` has no free quotient of nonzero rank. Taking $`\psi` to be the identity, this
applies to $`k[\varepsilon]/(\varepsilon^2)` itself.

In characteristic $`2` this fails: $`a + b\varepsilon \mapsto b` is a derivation of
$`k[\varepsilon]/(\varepsilon^2)`.

## Main results

* {forward}`TauCeti.DualNumber.span_D_map_eps_eq_top_of_surjective`: $`\Omega_{S/k}` is spanned by
  $`d(\psi \varepsilon)`.
* {forward}`TauCeti.DualNumber.subsingleton_exteriorPower_kaehlerDifferential`:
  $`\bigwedge^n \Omega_{k[\varepsilon]/k} = 0` for $`n \ge 2`.
* {forward}`TauCeti.DualNumber.map_eps_smul_kaehlerDifferential_eq_zero_of_surjective`:
  $`\psi \varepsilon` kills $`\Omega_{S/k}`.
* {forward}`TauCeti.DualNumber.not_surjective_kaehlerDifferential_to_pi_of_surjective`: if
  $`\psi \varepsilon \ne 0`, no $`S`-linear map $`\Omega_{S/k} \to S^d` with $`d \ne 0` is
  surjective.
-/

public section

open KaehlerDifferential

namespace TauCeti.DualNumber

section CommRing

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- If $`\psi : k[\varepsilon]/(\varepsilon^2) \to S` is a surjective {lean}`k`-algebra map, then
every $`d s` is a multiple of $`d(\psi \varepsilon)`. -/
theorem D_mem_span_D_map_eps_of_surjective (ψ : DualNumber k →ₐ[k] S)
    (hψ : Function.Surjective ψ) (s : S) :
    D k S s ∈ Submodule.span S {D k S (ψ DualNumber.eps)} := by
  obtain ⟨a, rfl⟩ := hψ s
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a, DualNumber.inr_eq_smul_eps,
    ← TrivSqZeroExt.algebraMap_eq_inl]
  simpa using Submodule.smul_of_tower_mem _ a.snd (Submodule.mem_span_singleton_self _)

/-- If $`\psi : k[\varepsilon]/(\varepsilon^2) \to S` is a surjective {lean}`k`-algebra map, then
{lean}`Ω[S⁄k]` is spanned by $`d(\psi \varepsilon)`. -/
theorem span_D_map_eps_eq_top_of_surjective (ψ : DualNumber k →ₐ[k] S)
    (hψ : Function.Surjective ψ) :
    Submodule.span S {D k S (ψ DualNumber.eps)} = ⊤ :=
  eq_top_iff.mpr <| (span_range_derivation k S).ge.trans <|
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr <| D_mem_span_D_map_eps_of_surjective ψ hψ

variable (k) in
/-- $`\Omega_{k[\varepsilon]/k}` is spanned by $`d\varepsilon`. -/
theorem span_D_eps_eq_top :
    Submodule.span (DualNumber k) {D k (DualNumber k) DualNumber.eps} = ⊤ :=
  span_D_map_eps_eq_top_of_surjective (AlgHom.id k _) Function.surjective_id

variable (k) in
/-- The exterior powers $`\bigwedge^n \Omega_{k[\varepsilon]/k}` of degree $`n \ge 2` vanish, since
$`\Omega_{k[\varepsilon]/k}` is spanned by the single element $`d\varepsilon`. -/
theorem subsingleton_exteriorPower_kaehlerDifferential {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (⋀[DualNumber k]^n Ω[DualNumber k⁄k]) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt (fun _ : Unit ↦ D k _ DualNumber.eps)
    (by simpa using span_D_eps_eq_top k) n (by rw [Nat.card_unique]; exact hn)

end CommRing

variable {k S : Type*} [Field k] [CommRing S] [Algebra k S]

/-- If $`\psi : k[\varepsilon]/(\varepsilon^2) \to S` is a surjective {lean}`k`-algebra map and
$`2 \ne 0` in {lean}`k`, then $`\psi \varepsilon` kills the Kähler differentials {lean}`Ω[S⁄k]`:
they are spanned by $`d(\psi \varepsilon)`, and
$`2 \psi(\varepsilon) d(\psi \varepsilon) = d(\psi \varepsilon^2)` vanishes. -/
theorem map_eps_smul_kaehlerDifferential_eq_zero_of_surjective (h2 : (2 : k) ≠ 0)
    (ψ : DualNumber k →ₐ[k] S) (hψ : Function.Surjective ψ) (ω : Ω[S⁄k]) :
    ψ DualNumber.eps • ω = 0 := by
  set e := ψ DualNumber.eps
  -- `e • d e = 0`: twice it is `d (e²) = 0`, and `2` is invertible.
  have hee : e • D k S e = 0 := by
    have h : (2 : k) • (e • D k S e) = 0 := by
      rw [two_smul, ← Derivation.leibniz, ← map_mul, DualNumber.eps_mul_eps, map_zero,
        Derivation.map_zero]
    simpa [h2] using h
  have hω : ω ∈ Submodule.span S {D k S e} :=
    span_D_map_eps_eq_top_of_surjective ψ hψ ▸ Submodule.mem_top
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hω
  rw [smul_comm, hee, smul_zero]

/-- If $`\psi : k[\varepsilon]/(\varepsilon^2) \to S` is a surjective {lean}`k`-algebra map with
$`\psi \varepsilon \ne 0` and $`2 \ne 0` in {lean}`k`, then there is no surjective {lean}`S`-linear
map $`\Omega_{S/k} \to S^d` with $`d \ne 0`. -/
theorem not_surjective_kaehlerDifferential_to_pi_of_surjective (h2 : (2 : k) ≠ 0)
    (ψ : DualNumber k →ₐ[k] S) (hψ : Function.Surjective ψ) (hε : ψ DualNumber.eps ≠ 0)
    {d : ℕ} (hd : d ≠ 0) (g : Ω[S⁄k] →ₗ[S] (Fin d → S)) : ¬ Function.Surjective g := by
  intro hg
  obtain ⟨ω, hω⟩ := hg fun _ ↦ 1
  have := congrFun (congrArg g
    (map_eps_smul_kaehlerDifferential_eq_zero_of_surjective h2 ψ hψ ω))
    ⟨0, Nat.pos_of_ne_zero hd⟩
  rw [map_smul, hω, map_zero] at this
  exact hε (by simpa using this)

end TauCeti.DualNumber
