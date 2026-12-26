/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# Semiconjugate endomorphisms and automorphisms of {name}`AdjoinRoot`

Let $`q : R[X]` be a polynomial over a commutative ring $`R`, and let $`g` be a ring endomorphism
(or $`E`-algebra automorphism) of {name}`AdjoinRoot` $`q` fixing {name}`AdjoinRoot.root` $`q` and
semiconjugate along {name}`AdjoinRoot.of` $`q` to an endomorphism (or $`E`-algebra automorphism)
$`\sigma` of $`R`.

Such a lift $`g` is uniquely determined by $`\sigma` and $`g` applied to {name}`AdjoinRoot.root`
$`q`, its iterates satisfy $`(g^n) (of q x) = of q ((\sigma^n) x)`, and whenever
{name}`AdjoinRoot.of` $`q` is injective (e.g., when $`R` is a domain and
$`\operatorname{degree}(q) \ne 0`), we have $`g^n = 1 \leftrightarrow \sigma^n = 1` and
$`\operatorname{orderOf}(g) = \operatorname{orderOf}(\sigma)`.

## Main results

* {forward}`AdjoinRoot.ringHom_eq_of_semiconj_of_root`,
  {forward}`AdjoinRoot.algEquiv_eq_of_semiconj_of_root`: uniqueness of a semiconjugate lift.
* {forward}`AdjoinRoot.ringHom_pow_apply_of`,
  {forward}`AdjoinRoot.ringHom_pow_eq_one_of_pow_eq_one`,
  {forward}`AdjoinRoot.ringHom_pow_eq_one_iff`,
  {forward}`AdjoinRoot.orderOf_ringHom_eq_of_semiconj`,
  {forward}`AdjoinRoot.orderOf_ringHom_eq_of_semiconj_of_degree_ne_zero`,
  {forward}`AdjoinRoot.orderOf_ringHom_eq_prime_of_semiconj`: iterates, power-triviality, and order
  equality for semiconjugate ring endomorphisms.
* {forward}`AdjoinRoot.map_pow_eq_one_of_pow_eq_one`, {forward}`AdjoinRoot.sum_map_pow_of`: for
  $`q \mid \operatorname{map}(\sigma, q)`, {name}`AdjoinRoot.map` $`\sigma` $`q` $`q` $`h` has
  period dividing that of $`\sigma`, and trace sums of its iterates on $`\operatorname{of}(q, a)`
  come from those of $`\sigma`.
* {forward}`AdjoinRoot.algEquiv_pow_apply_of`,
  {forward}`AdjoinRoot.algEquiv_pow_eq_one_of_pow_eq_one`,
  {forward}`AdjoinRoot.algEquiv_pow_eq_one_iff`,
  {forward}`AdjoinRoot.orderOf_algEquiv_eq_of_semiconj`,
  {forward}`AdjoinRoot.orderOf_algEquiv_eq_of_semiconj_of_degree_ne_zero`,
  {forward}`AdjoinRoot.orderOf_algEquiv_eq_prime_of_semiconj`: corresponding results for
  $`E`-algebra automorphisms of {name}`AdjoinRoot` $`q`, derived directly from the ring-endomorphism
  API.
* {forward}`AdjoinRoot.semiconj_mapAlgEquiv`, {forward}`AdjoinRoot.orderOf_mapAlgEquiv`:
  semiconjugacy and order preservation for
  {name}`AdjoinRoot.mapAlgEquiv` $`\sigma` $`q` $`q` $`h`.

Adapted and generalized from [New.orderOf\_eq\_of\_semiconj][GlobalRoot-560] in
[src/Lib/GaloisRep/BaseChange/GlobalRoot.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/GaloisRep/BaseChange/GlobalRoot.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
[cf8d579](https://github.com/lsernau/grh-lean/commit/cf8d57980d503952316f62ee86a46790e7d60e8c),
Apache 2.0, Copyright 2026 Anthropic, PBC).

[GlobalRoot-560]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/GlobalRoot.lean#L560
-/

public section

open Polynomial

namespace AdjoinRoot

section RingEndomorphisms

variable {R : Type*} [CommRing R] {q : R[X]}

/-- Two ring endomorphisms of {lean}`AdjoinRoot q` semiconjugate along {lean}`of q` to {lean}`σ` and
agreeing on {lean}`root q` are equal. -/
theorem ringHom_eq_of_semiconj_of_root {σ : R → R} {g₁ g₂ : AdjoinRoot q →+* AdjoinRoot q}
    (h₁ : Function.Semiconj (of q) σ g₁) (h₂ : Function.Semiconj (of q) σ g₂)
    (hroot : g₁ (root q) = g₂ (root q)) : g₁ = g₂ :=
  ringHom_ext (RingHom.ext fun x ↦ (h₁ x).symm.trans (h₂ x)) hroot

/-- If {lean}`g` is semiconjugate along {lean}`of q` to {lean}`σ`, then $`g^n` is semiconjugate to
$`\sigma^n`. -/
theorem ringHom_pow_apply_of {σ : R →+* R} {g : AdjoinRoot q →+* AdjoinRoot q}
    (hg : Function.Semiconj (of q) σ g) (n : ℕ) (x : R) :
    (g ^ n) (of q x) = of q ((σ ^ n) x) := by
  rw [RingHom.coe_pow, RingHom.coe_pow]
  exact (hg.iterate_right n x).symm

/-- If {lean}`g` is semiconjugate along {lean}`of q` to {lean}`σ`, fixes {lean}`root q`, and
$`\sigma^n = 1`, then $`g^n = 1`. -/
theorem ringHom_pow_eq_one_of_pow_eq_one {σ : R →+* R} {g : AdjoinRoot q →+* AdjoinRoot q}
    (hg : Function.Semiconj (of q) σ g) (hroot : g (root q) = root q) {n : ℕ}
    (hσ : σ ^ n = 1) : g ^ n = 1 :=
  ringHom_eq_of_semiconj_of_root (σ := id)
    (fun x ↦ by simp only [id_eq, ringHom_pow_apply_of hg, hσ, RingHom.one_def, RingHom.id_apply])
    (fun x ↦ by simp)
    (by simp only [RingHom.coe_pow, Function.iterate_fixed hroot, RingHom.one_def,
      RingHom.id_apply])

/-- If $`\sigma^n = 1` and {lean}`q ∣ q.map σ`, then the lifted endomorphism
{lean}`AdjoinRoot.map σ q q h` satisfies {lean}`map σ q q h ^ n = 1`. -/
theorem map_pow_eq_one_of_pow_eq_one {σ : R →+* R} {n : ℕ} (hσ : σ ^ n = 1) (h : q ∣ q.map σ) :
    map σ q q h ^ n = 1 :=
  ringHom_pow_eq_one_of_pow_eq_one (fun a ↦ (map_of σ q q h a).symm) (map_root _ _ _ _) hσ

/-- For {lean}`q ∣ q.map σ`, summing the iterates {lean}`AdjoinRoot.map σ q q h` to the power $`i`
applied to {lean}`of q a` equals {lean}`of q` applied to the corresponding sum of iterates of
{lean}`σ`. -/
theorem sum_map_pow_of {σ : R →+* R} (h : q ∣ q.map σ) (s : Finset ℕ) (a : R) :
    ∑ i ∈ s, (map σ q q h ^ i) (of q a) = of q (∑ i ∈ s, (σ ^ i) a) := by
  have hsemi : Function.Semiconj (of q) σ (map σ q q h) := fun x ↦ (map_of σ q q h x).symm
  simp only [ringHom_pow_apply_of hsemi, map_sum]

/-- When {lean}`of q` is injective, a ring endomorphism {lean}`g` semiconjugate along {lean}`of q`
to {lean}`σ` and fixing {lean}`root q` satisfies $`g^n = 1 \leftrightarrow \sigma^n = 1`. -/
theorem ringHom_pow_eq_one_iff (hof : Function.Injective (of q)) {σ : R →+* R}
    {g : AdjoinRoot q →+* AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) (n : ℕ) : g ^ n = 1 ↔ σ ^ n = 1 := by
  refine ⟨fun h ↦ RingHom.ext fun x ↦ hof ?_, ringHom_pow_eq_one_of_pow_eq_one hg hroot⟩
  have hx : (g ^ n) (of q x) = of q x := by rw [h, RingHom.one_def, RingHom.id_apply]
  rwa [ringHom_pow_apply_of hg] at hx

/-- When {lean}`of q` is injective, a ring endomorphism {lean}`g` semiconjugate along {lean}`of q`
to {lean}`σ` and fixing {lean}`root q` has {lean}`orderOf g = orderOf σ`. -/
theorem orderOf_ringHom_eq_of_semiconj (hof : Function.Injective (of q)) {σ : R →+* R}
    {g : AdjoinRoot q →+* AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_eq_orderOf_iff.mpr (ringHom_pow_eq_one_iff hof hg hroot)

/-- Over a domain {lean}`R` with {lean}`q.degree ≠ 0`, any ring endomorphism {lean}`g` of
{lean}`AdjoinRoot q` semiconjugate along {lean}`of q` to {lean}`σ` and fixing {lean}`root q` has
{lean}`orderOf g = orderOf σ`. -/
theorem orderOf_ringHom_eq_of_semiconj_of_degree_ne_zero [IsDomain R] (hq : q.degree ≠ 0)
    {σ : R →+* R} {g : AdjoinRoot q →+* AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_ringHom_eq_of_semiconj (of.injective_of_degree_ne_zero hq) hg hroot

/-- When {lean}`of q` is injective, if {lean}`σ : R →+* R` has prime order {lean}`p`, any ring
endomorphism {lean}`g` semiconjugate along {lean}`of q` to {lean}`σ` and fixing {lean}`root q` has
order {lean}`p`. -/
theorem orderOf_ringHom_eq_prime_of_semiconj (hof : Function.Injective (of q)) {p : ℕ}
    (hp : p.Prime) {σ : R →+* R} (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1)
    {g : AdjoinRoot q →+* AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [orderOf_ringHom_eq_of_semiconj hof hg hroot, orderOf_eq_prime hσ_pow hσ]

end RingEndomorphisms

section AlgEquivs

variable {E R : Type*} [CommRing E] [CommRing R] [Algebra E R] {q : R[X]}

/-- Two {lean}`E`-algebra automorphisms of {lean}`AdjoinRoot q` semiconjugate along {lean}`of q` to
{lean}`σ` and agreeing on {lean}`root q` are equal. -/
theorem algEquiv_eq_of_semiconj_of_root {σ : R → R} {g₁ g₂ : AdjoinRoot q ≃ₐ[E] AdjoinRoot q}
    (h₁ : Function.Semiconj (of q) σ g₁) (h₂ : Function.Semiconj (of q) σ g₂)
    (hroot : g₁ (root q) = g₂ (root q)) : g₁ = g₂ :=
  AlgEquiv.ext <| RingHom.congr_fun <|
    ringHom_eq_of_semiconj_of_root (g₁ := (g₁ : AdjoinRoot q →+* AdjoinRoot q))
      (g₂ := (g₂ : AdjoinRoot q →+* AdjoinRoot q))
      (fun x ↦ by simpa using h₁ x) (fun x ↦ by simpa using h₂ x) (by simpa using hroot)

/-- If {lean}`g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q` is semiconjugate along {lean}`of q` to
{lean}`σ : R ≃ₐ[E] R`, then {lean}`(g ^ n) (of q x) = of q ((σ ^ n) x)`. -/
theorem algEquiv_pow_apply_of {σ : R ≃ₐ[E] R} {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q}
    (hg : Function.Semiconj (of q) σ g) (n : ℕ) (x : R) :
    (g ^ n) (of q x) = of q ((σ ^ n) x) := by
  rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow]
  exact (hg.iterate_right n x).symm

/-- If {lean}`g` is semiconjugate along {lean}`of q` to {lean}`σ`, fixes {lean}`root q`, and
$`\sigma^n = 1`, then $`g^n = 1`. -/
theorem algEquiv_pow_eq_one_of_pow_eq_one {σ : R ≃ₐ[E] R} {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q}
    (hg : Function.Semiconj (of q) σ g) (hroot : g (root q) = root q) {n : ℕ}
    (hσ : σ ^ n = 1) : g ^ n = 1 := by
  have h := ringHom_pow_eq_one_of_pow_eq_one
    (σ := (σ : R →+* R)) (g := (g : AdjoinRoot q →+* AdjoinRoot q))
    (fun x ↦ by simpa using hg x) (by simpa using hroot)
    (RingHom.ext fun x ↦ by
      simpa [RingHom.coe_pow, AlgEquiv.coe_pow, RingHom.one_def] using AlgEquiv.congr_fun hσ x)
  exact AlgEquiv.ext fun x ↦ by
    simpa [RingHom.coe_pow, AlgEquiv.coe_pow, RingHom.one_def] using RingHom.congr_fun h x

/-- When {lean}`of q` is injective, an {lean}`E`-algebra automorphism {lean}`g` semiconjugate along
{lean}`of q` to {lean}`σ` and fixing {lean}`root q` satisfies
$`g^n = 1 \leftrightarrow \sigma^n = 1`. -/
theorem algEquiv_pow_eq_one_iff (hof : Function.Injective (of q)) {σ : R ≃ₐ[E] R}
    {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) (n : ℕ) : g ^ n = 1 ↔ σ ^ n = 1 :=
  ⟨fun h ↦ AlgEquiv.ext fun x ↦
      hof (by rw [← algEquiv_pow_apply_of hg, h, AlgEquiv.one_apply, AlgEquiv.one_apply]),
    algEquiv_pow_eq_one_of_pow_eq_one hg hroot⟩

/-- When {lean}`of q` is injective, an {lean}`E`-algebra automorphism {lean}`g` semiconjugate along
{lean}`of q` to {lean}`σ` and fixing {lean}`root q` has {lean}`orderOf g = orderOf σ`. -/
theorem orderOf_algEquiv_eq_of_semiconj (hof : Function.Injective (of q)) {σ : R ≃ₐ[E] R}
    {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_eq_orderOf_iff.mpr (algEquiv_pow_eq_one_iff hof hg hroot)

/-- {lean}`AdjoinRoot.mapAlgEquiv σ q q h` is semiconjugate along {lean}`of q` to {lean}`σ`. -/
theorem semiconj_mapAlgEquiv (σ : R ≃ₐ[E] R) (h : Associated (q.map (σ : R →+* R)) q) :
    Function.Semiconj (of q) σ (AdjoinRoot.mapAlgEquiv σ q q h) :=
  fun x ↦ by simp [AdjoinRoot.coe_mapAlgEquiv]

/-- When {lean}`of q` is injective, {lean}`AdjoinRoot.mapAlgEquiv σ q q h` has the same order as
{lean}`σ`. -/
theorem orderOf_mapAlgEquiv (hof : Function.Injective (of q)) (σ : R ≃ₐ[E] R)
    (h : Associated (q.map (σ : R →+* R)) q) :
    orderOf (AdjoinRoot.mapAlgEquiv σ q q h) = orderOf σ :=
  orderOf_algEquiv_eq_of_semiconj hof (semiconj_mapAlgEquiv σ h)
    (by rw [AdjoinRoot.coe_mapAlgEquiv, map_root])

/-- Over a domain {lean}`R` with {lean}`q.degree ≠ 0`, any {lean}`E`-algebra automorphism {lean}`g`
of {lean}`AdjoinRoot q` semiconjugate along {lean}`of q` to {lean}`σ` and fixing {lean}`root q` has
{lean}`orderOf g = orderOf σ`. -/
theorem orderOf_algEquiv_eq_of_semiconj_of_degree_ne_zero [IsDomain R] (hq : q.degree ≠ 0)
    {σ : R ≃ₐ[E] R} {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = orderOf σ :=
  orderOf_algEquiv_eq_of_semiconj (of.injective_of_degree_ne_zero hq) hg hroot

/-- When {lean}`of q` is injective, if {lean}`σ : R ≃ₐ[E] R` has prime order {lean}`p`, any
{lean}`E`-algebra automorphism {lean}`g` semiconjugate along {lean}`of q` to {lean}`σ` and fixing
{lean}`root q` has order {lean}`p`. -/
theorem orderOf_algEquiv_eq_prime_of_semiconj (hof : Function.Injective (of q)) {p : ℕ}
    (hp : p.Prime) {σ : R ≃ₐ[E] R} (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1)
    {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Function.Semiconj (of q) σ g)
    (hroot : g (root q) = root q) : orderOf g = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [orderOf_algEquiv_eq_of_semiconj hof hg hroot, orderOf_eq_prime hσ_pow hσ]

end AlgEquivs

end AdjoinRoot
