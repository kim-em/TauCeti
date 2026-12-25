/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclotomic trace phases

Let $`K` be a field of characteristic zero, $`A` and $`B` additive subgroups of $`K` (that is,
$`\mathbb{Z}`-submodules) and $`n` a natural number with $`n \cdot B \subseteq A`. For $`x` in the
trace dual
$`A^\vee = \{x \mid \operatorname{Tr}_{K/\mathbb{Q}}(x a) \in \mathbb{Z} \text{ for all } a \in A\}`
and $`\xi \in B`, the rational number $`n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)` is an
integer, since $`n \cdot \xi \in A`. This gives the $`\mathbb{Z}`-linear form
$`\operatorname{traceExponent}(hAB, x)`, a $`\mathbb{Z}`-linear map from $`B` to $`\mathbb{Z}`, and
for an element $`\zeta` of a group the additive character

$`\operatorname{tracePhase}(hAB, x, \zeta)`, an additive map from $`B` to
$`\operatorname{Additive}(G)`,
$`\xi \mapsto \zeta^{n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)}`.

No generator of $`B` is chosen. When $`\zeta^n = 1`, the character is unchanged when $`x` changes by
an element of the trace dual $`B^v`
({forward (full := TauCeti.CyclotomicPhase.tracePhase_eq_of_sub_mem)}`tracePhase_eq_of_sub_mem`),
since every exponent then changes by a multiple of $`n`
({forward (full := TauCeti.CyclotomicPhase.dvd_traceExponent_sub)}`dvd_traceExponent_sub`), but in
general not when $`x` changes by an element of $`A^v`. The root of unity $`\zeta` need not be
primitive, and the character is natural in group homomorphisms
({forward (full := TauCeti.CyclotomicPhase.tracePhase_map)}`tracePhase_map`), for instance in
{name}`Units.map` of a ring homomorphism.

At a cusp of a Hilbert modular variety, with $`K` a totally real field, $`A = ab`, $`B = ab'` for
fractional ideals $`b \subseteq b'` and $`n` the exponent of $`b'/b`, these are the phases
$`q^{\xi} \mapsto \zeta_n^{n \cdot \operatorname{Tr}(\xi x)} q^{\xi}` by which a change of the
uniformization $`x \in (ab)^\vee / (ab')^\vee` acts on the monomials of the completed cusp chart.

## Main definitions

* {forward}`TauCeti.CyclotomicPhase.traceExponent`: the integer
  $`n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)`, as a $`\mathbb{Z}`-linear form in
  $`\xi \in B`.
* {forward}`TauCeti.CyclotomicPhase.tracePhase`: the additive character
  $`\xi \mapsto \zeta^{n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)}`.

## Main statements

* {forward}`TauCeti.CyclotomicPhase.dvd_traceExponent_sub`: if $`x' - x \in B^v`, the two exponents
  at $`\xi \in B` differ by a multiple of $`n`.
* {forward}`TauCeti.CyclotomicPhase.tracePhase_eq_of_sub_mem`: if moreover $`\zeta^n = 1`, the two
  characters agree.
* {forward}`TauCeti.CyclotomicPhase.tracePhase_add_mul`: if $`a` preserves $`B`, the phase of
  $`x + a y` at $`\xi` is the phase of $`x` at $`\xi` times the phase of $`y` at $`a \xi`.

## References

* M. Dimitrov, *Compactifications arithmétiques des variétés de Hilbert et formes modulaires de
  Hilbert pour $`\Gamma_1(c, n)`*, in _Geometric aspects of Dwork theory_, de Gruyter (2004),
  Proposition 4.1(ii) and equation (5).
-/

public section

open Algebra Submodule

namespace TauCeti.CyclotomicPhase

variable {K : Type*} [Field K] [Algebra ℚ K] {A B : Submodule ℤ K} {n : ℕ}

/-- The integer $`n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)`, as a $`\mathbb{Z}`-linear form
in $`\xi \in B`, for {lean}`x` in the trace dual of {lean}`A` and $`n \cdot B \subseteq A`. It is
characterized by {forward}`intCast_traceExponent`. It is the pairing of Mathlib's
{name}`LinearMap.BilinForm.dualSubmoduleToDual` for the trace form, restricted along multiplication
by {lean}`n`. -/
noncomputable def traceExponent (hAB : ∀ ξ ∈ B, n • ξ ∈ A) (x : traceDual ℤ ℚ A) :
    B →ₗ[ℤ] ℤ :=
  ((traceForm ℚ K).dualSubmoduleToDual A ⟨x, (traceForm ℚ K).mem_dualSubmodule.mpr
    fun a ha ↦ mem_one.mpr (RingHom.mem_range.mp (mem_traceDual.mp x.property a ha))⟩).comp
    ((n • LinearMap.id).restrict hAB)

variable (hAB : ∀ ξ ∈ B, n • ξ ∈ A)

/-- The trace exponent is the integer $`n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)`. -/
@[simp]
theorem intCast_traceExponent (x : traceDual ℤ ℚ A) (ξ : B) :
    (traceExponent hAB x ξ : ℚ) = n * trace ℚ K (ξ * x) := by
  rw [traceExponent, LinearMap.comp_apply, LinearMap.BilinForm.dualSubmoduleToDual_apply_apply,
    ← eq_intCast (algebraMap ℤ ℚ), LinearMap.BilinForm.dualSubmodulePairing_spec]
  simp [traceForm_apply, mul_comm (x : K), ← nsmul_eq_mul]

/-- An integer is the trace exponent exactly when it equals
$`n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)`. -/
theorem traceExponent_eq_iff (x : traceDual ℤ ℚ A) (ξ : B) (m : ℤ) :
    traceExponent hAB x ξ = m ↔ (m : ℚ) = n * trace ℚ K (ξ * x) := by
  rw [← intCast_traceExponent hAB, eq_comm, Int.cast_inj]

/-- Changing {lean}`x` by an element of the trace dual of {lean}`B` changes the trace exponent at
every $`\xi \in B` by a multiple of {lean}`n`. The trace dual of {lean}`B`, not that of {lean}`A`,
is the relevant one. -/
theorem dvd_traceExponent_sub {x x' : traceDual ℤ ℚ A} (h : (x' : K) - x ∈ traceDual ℤ ℚ B)
    (ξ : B) : (n : ℤ) ∣ traceExponent hAB x' ξ - traceExponent hAB x ξ := by
  obtain ⟨k, hk⟩ := mem_traceDual.mp h ξ ξ.property
  rw [algebraMap_int_eq, eq_intCast, traceForm_apply] at hk
  refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
  push_cast
  rw [intCast_traceExponent, intCast_traceExponent, hk]
  simp only [sub_mul, map_sub, mul_comm (ξ : K)]
  ring

/-- The trace exponent of $`x + a y` at {lean}`ξ` is the exponent of {lean}`x` at {lean}`ξ` plus the
exponent of {lean}`y` at $`a \xi`, whenever {lean}`a` preserves {lean}`B`. -/
theorem traceExponent_add_mul {a : K} (ha : ∀ ξ ∈ B, a * ξ ∈ B) (x y : traceDual ℤ ℚ A)
    (hxy : (x : K) + a * y ∈ traceDual ℤ ℚ A) (ξ : B) :
    traceExponent hAB ⟨_, hxy⟩ ξ =
      traceExponent hAB x ξ + traceExponent hAB y ⟨a * ξ, ha ξ ξ.property⟩ := by
  refine Int.cast_injective (α := ℚ) ?_
  have h : (ξ : K) * ((x : K) + a * y) = ξ * x + a * ξ * y := by ring
  simp only [Int.cast_add, intCast_traceExponent, h, map_add, mul_add]

variable {G : Type*} [Group G]

/-- The cyclotomic trace phase
$`\xi \mapsto \zeta^{n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)}`, an additive character of
{lean}`B` with values in {lean}`G`, for {lean}`x` in the trace dual of {lean}`A`,
$`n \cdot B \subseteq A` and $`\zeta \in G`. When $`\zeta^n = 1` it depends on {lean}`x` only modulo
the trace dual of {lean}`B` ({forward}`tracePhase_eq_of_sub_mem`). -/
noncomputable def tracePhase (x : traceDual ℤ ℚ A) (ζ : G) : B →+ Additive G :=
  (zmultiplesHom (Additive G) (.ofMul ζ)).comp (traceExponent hAB x).toAddMonoidHom

/-- The trace phase at {lean}`ξ` is {lean}`ζ` raised to the trace exponent
$`n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)`. -/
@[simp]
theorem toMul_tracePhase (x : traceDual ℤ ℚ A) (ζ : G) (ξ : B) :
    (tracePhase hAB x ζ ξ).toMul = ζ ^ traceExponent hAB x ξ := by
  simp [tracePhase]

/-- The trace phase at {lean}`ξ` is $`\zeta^m` for any integer {lean}`m` equal to
$`n \cdot \operatorname{Tr}_{K/\mathbb{Q}}(\xi x)`. -/
theorem toMul_tracePhase_of_intCast_eq (x : traceDual ℤ ℚ A) (ζ : G) {ξ : B} {m : ℤ}
    (hm : (m : ℚ) = n * trace ℚ K (ξ * x)) : (tracePhase hAB x ζ ξ).toMul = ζ ^ m := by
  rw [toMul_tracePhase, (traceExponent_eq_iff hAB x ξ m).mpr hm]

/-- If $`\zeta^n = 1`, the trace phase depends on {lean}`x` only modulo the trace dual of {lean}`B`.
-/
theorem tracePhase_eq_of_sub_mem {x x' : traceDual ℤ ℚ A} (h : (x' : K) - x ∈ traceDual ℤ ℚ B)
    {ζ : G} (hζ : ζ ^ n = 1) : tracePhase hAB x ζ = tracePhase hAB x' ζ := by
  ext ξ
  obtain ⟨k, hk⟩ := dvd_traceExponent_sub hAB h ξ
  simp [sub_eq_iff_eq_add'.mp hk, zpow_add, zpow_mul, hζ]

/-- *The phase cocycle.* If {lean}`a` preserves {lean}`B`, the trace phase of $`x + a y` at
{lean}`ξ` is the phase of {lean}`x` at {lean}`ξ` times the phase of {lean}`y` at $`a \xi`. At a
Hilbert cusp, where {lean}`a` is the multiplier $`u^2 \varepsilon` of a stabilizer element and
{lean}`x`, {lean}`y` are translation classes, this is the composition law
$`\varphi_{gh}(\xi) = \varphi_g(\xi) \varphi_h(a_g \xi)` of the phases of stabilizer elements. -/
theorem tracePhase_add_mul {a : K} (ha : ∀ ξ ∈ B, a * ξ ∈ B) (x y : traceDual ℤ ℚ A)
    (hxy : (x : K) + a * y ∈ traceDual ℤ ℚ A) (ζ : G) (ξ : B) :
    tracePhase hAB ⟨_, hxy⟩ ζ ξ =
      tracePhase hAB x ζ ξ + tracePhase hAB y ζ ⟨a * ξ, ha ξ ξ.property⟩ := by
  apply Additive.toMul.injective
  simp [traceExponent_add_mul hAB ha, zpow_add]

/-- The trivial root of unity gives the trivial character. -/
@[simp]
theorem tracePhase_one (x : traceDual ℤ ℚ A) : tracePhase hAB x (1 : G) = 0 := by
  ext ξ
  simp

/-- The trace phase is natural in group homomorphisms. -/
theorem tracePhase_map {H : Type*} [Group H] (f : G →* H) (x : traceDual ℤ ℚ A) (ζ : G) :
    tracePhase hAB x (f ζ) = (MonoidHom.toAdditive f).comp (tracePhase hAB x ζ) := by
  ext ξ
  simp [map_zpow]

/-- The phase sees `x` modulo the trace dual of `B`, not of `A`: for `K = ℚ`, `A = ℤ`, `B = ¼ℤ`,
`n = 4` and `ζ = -1`, a fourth root of unity, the elements `x = 0` and `x′ = 1` differ by an
element of the trace dual `ℤ` of `A`, but their phases at `¼` are `1` and `-1`. -/
example : ∃ (hAB : ∀ ξ ∈ span ℤ {(1 / 4 : ℚ)}, (4 : ℕ) • ξ ∈ span ℤ {(1 : ℚ)})
    (h1 : (1 : ℚ) ∈ traceDual ℤ ℚ (span ℤ {(1 : ℚ)})),
    tracePhase hAB 0 (-1 : ℚˣ) ≠ tracePhase hAB ⟨1, h1⟩ (-1 : ℚˣ) := by
  have hAB : ∀ ξ ∈ span ℤ {(1 / 4 : ℚ)}, (4 : ℕ) • ξ ∈ span ℤ {(1 : ℚ)} := by
    intro ξ hξ
    obtain ⟨k, rfl⟩ := mem_span_singleton.mp hξ
    exact mem_span_singleton.mpr ⟨k, by ring⟩
  have h1 : (1 : ℚ) ∈ traceDual ℤ ℚ (span ℤ {(1 : ℚ)}) := by
    refine mem_traceDual.mpr fun a ha ↦ ?_
    obtain ⟨k, rfl⟩ := mem_span_singleton.mp ha
    exact ⟨k, by simp [traceForm_apply]⟩
  refine ⟨hAB, h1, fun h ↦ ?_⟩
  have := congr(($h ⟨1 / 4, mem_span_singleton_self _⟩).toMul)
  rw [toMul_tracePhase_of_intCast_eq hAB _ _ (m := 0) (by simp),
    toMul_tracePhase_of_intCast_eq hAB _ _ (m := 1) (by simp), Units.ext_iff] at this
  norm_num at this

end TauCeti.CyclotomicPhase
