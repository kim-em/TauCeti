/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import scripts.DocRoles

set_option doc.verso true

/-!
# Period-twisting of Hodge–Tate maps and jumps

Building on {module}`TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we establish how twisting
a representation $`\rho` by an eventually scalar factor $`a : \Gamma \to R` (meaning
$`\forall x,\ \forall^{\mathcal{F}} g \in \operatorname{comap}(j, \mathcal{N}(1)),\ \rho'(g)(x) = a(g) \cdot \rho(g)(x)`)
shifts Hodge–Tate weight spaces and jumps when accompanied by a nonzero period $`y : \mathbb{C}_p`
satisfying $`\gamma(a(g)) \cdot y = \operatorname{twist}(-v)(j(g)) \cdot (j(g) \cdot y)` near $`1`:

* {forward}`PadicComplex.smul_mem_hodgeTateMaps_iff`: scalar multiplication $`f \mapsto y \cdot f`
  sends $`f` into $`\operatorname{hodgeTateMaps}(j, \rho', \gamma, u + v)` iff
  $`f \in \operatorname{hodgeTateMaps}(j, \rho, \gamma, u)`.
* {forward}`PadicComplex.hodgeTateMaps.twistEquiv`: scalar multiplication by $`y` induces a
  $`\operatorname{PadicAlgCl}(p)`-linear equivalence from
  $`\operatorname{hodgeTateMaps}(j, \rho, \gamma, u)` to
  $`\operatorname{hodgeTateMaps}(j, \rho', \gamma, u + v)`.
* {forward}`PadicComplex.hodgeTateJump_twist_of_period`: under the same period-twisting hypothesis,
  $`\operatorname{hodgeTateJump}(j, \rho', \gamma, u + v) = \operatorname{hodgeTateJump}(j, \rho, \gamma, u)`.
* {forward}`PadicComplex.forall_count_map_add_hodgeTateJump_twist_iff_of_period`,
  {forward}`PadicComplex.hasHodgeTateJumps_twist_iff_of_period`, and
  {forward}`PadicComplex.hasHodgeTateJumps_twist_of_period`: twisting shifts pointwise jump-count
  relations and the Hodge–Tate jump multiset equivalently by $`(\cdot + v)`.
* {forward}`PadicComplex.hasHodgeTateJumps_of_period`: when
  $`\operatorname{range}(j) \in \mathcal{N}(1)`, $`T` is a finite free $`R`-module (with
  {name}`StrongRankCondition` for $`R`) with eventually fixed scalars $`\gamma r`, and $`\Gamma`
  acts via $`a(g)` admitting a nonzero period $`y` of weight $`v`, the jump multiset is
  $`\operatorname{replicate}(\operatorname{finrank}(R, T), v)`.
* {forward}`PadicComplex.hodgeTateJump_twist_of_cyclotomic`: the period-free cyclotomic
  specialization ($`y = 1`) when $`\gamma(a(g)) = \operatorname{twist}(c)(j(g))` near $`1`, shifting
  jumps by $`-c`.
* {forward}`PadicComplex.mem_Icc_of_hodgeTateJump_ne_zero_of_cyclotomic_twist`: when
  $`\gamma(a(g)) = \operatorname{twist}(-d)(j(g))` near $`1`, twisting by $`a` shifts Hodge–Tate
  jumps at $`\gamma` bounded by $`d` in absolute value into $`[0, 2d]`.
* {forward}`PadicComplex.hasHodgeTateJumps_of_cyclotomic`: when
  $`\operatorname{range}(j) \in \mathcal{N}(1)`, $`T` is a finite free $`R`-module with eventually
  fixed scalars $`\gamma r`, and $`\Gamma` acts via $`a(g)` with
  $`\gamma(a(g)) = \operatorname{twist}(c)(j(g))` near $`1`, the jump multiset is
  $`\operatorname{replicate}(\operatorname{finrank}(R, T), -c)`.

## References

* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994).
* O. Brinon and B. Conrad, _CMI summer school notes on $`p`-adic Hodge theory_ (2009), §2.
* Adapted and generalized from {lit}`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC):
  [src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean][HodgeTateJumps] (the source's period-twist
  jump lemma, the source's cyclotomic-twist jump lemma, the source's jump-multiset lemma for integer
  powers of the cyclotomic character) and [src/Lib/PadicHodge/Limit/TraceLimit.lean][TraceLimit] at
  commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (the source's crystalline
  Tate-twist lemma).

[HodgeTateJumps]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean
[TraceLimit]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/TraceLimit.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Topology Filter Module

namespace PadicComplex

section Twist

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ ρ' : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- Membership criterion for period-twisted Hodge–Tate maps: if $`\rho' g x = a g \cdot \rho g x`
near $`1` for each $`x` and a nonzero period $`y : \mathbb{C}_p` satisfies
$`\gamma(a(g)) \cdot y = \operatorname{twist}(-v)(j(g)) \cdot (j(g) \cdot y)` near $`1`, then
$`y \cdot f` is a Hodge–Tate map of weight $`u + v` for {lean}`ρ'` iff {lean}`f` is a Hodge–Tate map
of weight {lean}`u` for {lean}`ρ`. -/
theorem smul_mem_hodgeTateMaps_iff (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ)
    (f : T →ₛₗ[γ] ℂ_[p]) :
    y • f ∈ hodgeTateMaps j ρ' γ (u + v) ↔ f ∈ hodgeTateMaps j ρ γ u := by
  simp only [mem_hodgeTateMaps]
  refine forall_congr' fun x ↦
    eventually_congr ((h_period.and (h_twist x)).mono fun g ⟨hg, ht⟩ ↦ ?_)
  set c : ℂ_[p] := twist (-v) (j g).toRingEquiv * j g • y
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (twist_ne_zero (-v) (j g).toRingEquiv) ((smul_ne_zero_iff_ne (j g)).2 hy)
  have h_lhs : (y • f) (ρ' g x) = c * f (ρ g x) := by
    simp only [LinearMap.smul_apply, ht, map_smulₛₗ, smul_eq_mul, ← mul_assoc, hg, c]
  have h_rhs : twist (-(u + v)) (j g).toRingEquiv * j g • (y • f) x =
      c * (twist (-u) (j g).toRingEquiv * j g • f x) := by
    rw [neg_add_rev, twist_add]
    simp only [c, LinearMap.smul_apply, smul_eq_mul, algEquiv_smul_mul]
    ring
  rw [h_lhs, h_rhs, mul_right_inj' hc_ne]

/-- If $`\rho' g x = a g \cdot \rho g x` near $`1` for each $`x` and a nonzero period
$`y : \mathbb{C}_p` satisfies
$`\gamma(a(g)) \cdot y = \operatorname{twist}(-v)(j(g)) \cdot (j(g) \cdot y)` near $`1`, then scalar
multiplication $`f \mapsto y \cdot f` is a {lean}`PadicAlgCl p`-linear equivalence from
{lean}`hodgeTateMaps j ρ γ u` to {lean}`hodgeTateMaps j ρ' γ (u + v)`. -/
noncomputable def hodgeTateMaps.twistEquiv (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateMaps j ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ' γ (u + v) :=
  let e :=
    (LinearEquiv.smulOfNeZero ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) y hy).restrictScalars (PadicAlgCl p)
  have h_eq : hodgeTateMaps j ρ γ u = (hodgeTateMaps j ρ' γ (u + v)).comap e.toLinearMap := by
    ext f
    exact (smul_mem_hodgeTateMaps_iff a hy h_period h_twist u f).symm
  (LinearEquiv.ofEq _ _ h_eq).trans (e.ofSubmodule' (hodgeTateMaps j ρ' γ (u + v)))

@[simp]
theorem hodgeTateMaps.twistEquiv_apply (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ)
    (f : hodgeTateMaps j ρ γ u) :
    ((hodgeTateMaps.twistEquiv a hy h_period h_twist u f :
      hodgeTateMaps j ρ' γ (u + v)) : T →ₛₗ[γ] ℂ_[p]) = y • f.val := by
  rfl

@[simp]
theorem hodgeTateMaps.twistEquiv_symm_apply (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ)
    (f : hodgeTateMaps j ρ' γ (u + v)) :
    (((hodgeTateMaps.twistEquiv a hy h_period h_twist u).symm f :
      hodgeTateMaps j ρ γ u) : T →ₛₗ[γ] ℂ_[p]) = y⁻¹ • f.val := by
  rfl

/-- If $`\rho' g x = a g \cdot \rho g x` near $`1` for each $`x` and a nonzero period
$`y : \mathbb{C}_p` satisfies
$`\gamma(a(g)) \cdot y = \operatorname{twist}(-v)(j(g)) \cdot (j(g) \cdot y)` near $`1`, then
twisting shifts Hodge–Tate jumps by {lean}`v`:
{lean}`hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_twist_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.twistEquiv a hy h_period h_twist u).symm.finrank_eq

/-- Under the period-twisting hypothesis of {name}`hodgeTateJump_twist_of_period`, any pointwise
relation {lean}`P` between multiset counts and Hodge–Tate jumps transfers equivalently via
{lean}`fun J : Multiset ℤ => J.map (· + v)`. -/
theorem forall_count_map_add_hodgeTateJump_twist_iff_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]}
    (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x)
    (P : ℕ → ℕ → Prop) (J : Multiset ℤ) :
    (∀ w : ℤ, P ((J.map (· + v)).count w) (hodgeTateJump j ρ' γ w)) ↔
      ∀ w : ℤ, P (J.count w) (hodgeTateJump j ρ γ w) := by
  constructor
  · intro h w
    have hw := h (w + v)
    rwa [Multiset.count_map_eq_count' (· + v) J (add_left_injective v) w,
      hodgeTateJump_twist_of_period a hy h_period h_twist w] at hw
  · intro h w
    have hw : w = w - v + v := (sub_add_cancel w v).symm
    rw [hw, Multiset.count_map_eq_count' (· + v) J (add_left_injective v),
      hodgeTateJump_twist_of_period a hy h_period h_twist]
    exact h (w - v)

/-- Under the period-twisting hypothesis of {name}`hodgeTateJump_twist_of_period`,
{lean}`J.map (· + v)` is the multiset of Hodge–Tate jumps of {lean}`ρ'` iff {lean}`J` is the
multiset of Hodge–Tate jumps of {lean}`ρ`. -/
theorem hasHodgeTateJumps_twist_iff_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ (J.map (· + v)) ↔ HasHodgeTateJumps j ρ γ J := by
  simpa only [hasHodgeTateJumps_iff] using
    forall_count_map_add_hodgeTateJump_twist_iff_of_period a hy h_period h_twist
      (fun c k ↦ k = c) J

/-- Under the period-twisting hypothesis of {name}`hodgeTateJump_twist_of_period`, if {lean}`J` is
the multiset of Hodge–Tate jumps of {lean}`ρ`, then {lean}`J.map (· + v)` is the multiset of
Hodge–Tate jumps of {lean}`ρ'`. -/
theorem hasHodgeTateJumps_twist_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) {J : Multiset ℤ}
    (hJ : HasHodgeTateJumps j ρ γ J) :
    HasHodgeTateJumps j ρ' γ (J.map (· + v)) :=
  (hasHodgeTateJumps_twist_iff_of_period a hy h_period h_twist J).mpr hJ

/-- If {lean}`Set.range j ∈ 𝓝 1`, {lean}`T` is a finite free {lean}`R`-module (with
{lean}`StrongRankCondition R`), every scalar $`\gamma r` is eventually fixed by $`j(g)` near $`1`,
and {lean}`Γ` acts on {lean}`T` near $`1` through a scalar $`a : \Gamma \to R` admitting a nonzero
period $`y : \mathbb{C}_p` of weight {lean}`v`, then the multiset of Hodge–Tate jumps of {lean}`ρ`
at {lean}`γ` is {lean}`Multiset.replicate (Module.finrank R T) v`. -/
theorem hasHodgeTateJumps_of_period [Module.Free R T] [Module.Finite R T]
    [StrongRankCondition R] (hj : Set.range j ∈ 𝓝 1)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a g • x) :
    HasHodgeTateJumps j ρ γ (Multiset.replicate (Module.finrank R T) v) := by
  have htriv := hasHodgeTateJumps_trivial (j := j) (Γ := Γ) (R := R) (T := T) (γ := γ) hj hγ
  have htw := hasHodgeTateJumps_twist_of_period (ρ := Representation.trivial R Γ T) (ρ' := ρ)
    a hy h_period (fun x ↦ (h_act x).mono fun g hg ↦ by simpa using hg) htriv
  simpa only [Multiset.map_replicate, zero_add] using htw

/-- Period-free cyclotomic twist: if $`\rho' g x = a g \cdot \rho g x` near $`1` for each $`x` with
$`\gamma(a(g)) = \operatorname{twist}(c)(j(g))` near $`1`, then
{lean}`hodgeTateJump j ρ' γ (u - c) = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_twist_of_cyclotomic (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateJump j ρ' γ (u - c) = hodgeTateJump j ρ γ u := by
  rw [sub_eq_add_neg]
  exact hodgeTateJump_twist_of_period a one_ne_zero
    (h_char.mono fun g hg ↦ by simp [hg]) h_twist u

/-- If {lean}`ρ'` is the twist of {lean}`ρ` by {lean}`a` near $`1`, $`\gamma(a(g))` agrees with
$`\operatorname{twist}(-d)(j(g))` near $`1`, and every Hodge–Tate jump of {lean}`ρ` at {lean}`γ` has
{lean}`k.natAbs ≤ d`, then every Hodge–Tate jump of {lean}`ρ'` at that same {lean}`γ` lies in
$`[0, 2d]`. -/
theorem mem_Icc_of_hodgeTateJump_ne_zero_of_cyclotomic_twist {d : ℕ} (a : Γ → R)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist (-d : ℤ) (j g).toRingEquiv)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x)
    (h_bound : ∀ k : ℤ, hodgeTateJump j ρ γ k ≠ 0 → k.natAbs ≤ d)
    {k : ℤ} (hk : hodgeTateJump j ρ' γ k ≠ 0) : k ∈ Set.Icc 0 (2 * (d : ℤ)) := by
  have h := hodgeTateJump_twist_of_cyclotomic (j := j) (ρ := ρ) (ρ' := ρ') (γ := γ)
    a (-d : ℤ) h_char h_twist (k - d)
  rw [sub_neg_eq_add, sub_add_cancel] at h
  have habs := h_bound (k - d) (h ▸ hk)
  exact ⟨by omega, by omega⟩

/-- If {lean}`Set.range j ∈ 𝓝 1`, {lean}`T` is a finite free {lean}`R`-module (with
{lean}`StrongRankCondition R`), every scalar $`\gamma r` is eventually fixed by $`j(g)` near $`1`,
and {lean}`Γ` acts on {lean}`T` near $`1` through a scalar $`a : \Gamma \to R` with
$`\gamma(a(g)) = \operatorname{twist}(c)(j(g))`, then the multiset of Hodge–Tate jumps of {lean}`ρ`
at {lean}`γ` is {lean}`Multiset.replicate (Module.finrank R T) (-c)`. -/
theorem hasHodgeTateJumps_of_cyclotomic [Module.Free R T] [Module.Finite R T]
    [StrongRankCondition R] (hj : Set.range j ∈ 𝓝 1)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a g • x) :
    HasHodgeTateJumps j ρ γ (Multiset.replicate (Module.finrank R T) (-c)) :=
  hasHodgeTateJumps_of_period hj hγ a one_ne_zero (h_char.mono fun g hg ↦ by simp [hg]) h_act

end Twist

end PadicComplex
