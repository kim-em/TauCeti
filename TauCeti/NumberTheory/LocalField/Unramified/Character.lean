/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Unramified characters of a local field

Let $`K` be a nonarchimedean local field with normalized valuation $`v_K : K^x \to \mathbb{Z}`, and
let $`a` be an element of a topological group $`G`, typically the unit group $`\Lambda^x` of a
topological ring. The _unramified character_ attached to $`a` is

```
μ_a : Kˣ → G,    μ_a(x) = a ^ v_K(x).
```

It is continuous because $`v_K` is locally constant, it is trivial on the units
$`U(K,0) = \mathcal{O}[K]^x` of the valuation ring, and it sends every uniformizer to $`a`.
Conversely a continuous character of $`K^x` that is trivial on $`U(K,0)` is the unramified character
of its value at any uniformizer. Over $`\mathbb{Q}_p` these are the characters written
$`\mu_\lambda` by Colmez; under local class field theory, normalized by geometric Frobenius, they
correspond to the unramified Galois characters sending a geometric Frobenius to $`\lambda`.

## Main definitions

* {forward}`TauCeti.unramifiedCharacter` applied to $`K` and $`a`: the continuous character
  $`x \mapsto a^v_K(x)` of $`K^x`.

## Main results

* {forward}`TauCeti.unramifiedCharacter_apply_of_isUniformizer`: $`\mu_a` sends every uniformizer to
  $`a`.
* {forward}`TauCeti.unramifiedCharacter_apply_of_valuation_eq_one`,
  {forward}`TauCeti.unitFiltration_zero_le_ker_unramifiedCharacter`: $`\mu_a` is trivial on
  $`U(K,0)`.
* {forward}`TauCeti.unramifiedCharacter_mul`, {forward}`TauCeti.unramifiedCharacter_inv`:
  $`\mu_{ab} = \mu_a \mu_b` and $`\mu_{a^{-1}} = (\mu_a)^{-1}` for a commutative group $`G`.
* {forward}`TauCeti.apply_eq_unramifiedCharacter_of_isUniformizer`: a homomorphism trivial on
  $`U(K,0)` is the unramified character of its value at a uniformizer.
* {forward}`TauCeti.exists_eq_unramifiedCharacter_iff`: a continuous character is unramified exactly
  when it is trivial on $`U(K,0)`.
* {forward}`TauCeti.unramifiedCharacter_injective`: $`a \mapsto \mu_a` is injective.
* {forward}`TauCeti.isSmoothCharacter_unramifiedCharacter`: $`\mu_t` with values in a unit group
  $`A^x` is a smooth character, whatever the topology on $`A^x`.

## References

* P. Colmez, _Représentations de $`\operatorname{GL}_2(\mathbb{Q}_p)` et
  $`(\varphi, \Gamma)`-modules_, Astérisque 330 (2010), Introduction §1.
* J. Tate, _Number theoretic background_, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The *unramified character* $`\mu_a : K^x \to G`, $`x \mapsto a^v_K(x)`, attached to an element
{lean}`a` of a topological group {lean}`G`. It is continuous because the normalized valuation is
locally constant. -/
def unramifiedCharacter (a : G) : Kˣ →ₜ* G where
  toMonoidHom := (zpowersHom G a).comp (normalizedValuation K)
  continuous_toFun := (continuous_of_discreteTopology (f := ⇑(zpowersHom G a))).comp
    (continuous_normalizedValuation K)

variable {K}

/-- The unramified character $`\mu_a` sends {lean}`x` to $`a^v_K(x)`. -/
@[simp]
theorem unramifiedCharacter_apply (a : G) (x : Kˣ) :
    unramifiedCharacter K a x = a ^ (normalizedValuation K x).toAdd :=
  zpowersHom_apply (α := G) a _

/-- The unramified character $`\mu_a` sends every uniformizer to {lean}`a`. -/
theorem unramifiedCharacter_apply_of_isUniformizer (a : G) {π : Kˣ} (hπ : IsUniformizer K π) :
    unramifiedCharacter K a π = a := by
  rw [unramifiedCharacter_apply, (isUniformizer_def π).1 hπ, toAdd_ofAdd, zpow_one]

/-- The unramified character is trivial on the units $`U(K,0)` of the valuation ring. -/
theorem unramifiedCharacter_apply_of_valuation_eq_one (a : G) {u : Kˣ}
    (hu : valuation K (u : K) = 1) : unramifiedCharacter K a u = 1 := by
  rw [unramifiedCharacter_apply, (normalizedValuation_eq_one_iff u).2 hu, toAdd_one, zpow_zero]

variable (K) in
/-- The units $`U(K,0)` of the valuation ring lie in the kernel of the unramified character. -/
theorem unitFiltration_zero_le_ker_unramifiedCharacter (a : G) :
    unitFiltration K 0 ≤ (unramifiedCharacter K a : Kˣ →* G).ker := fun u hu ↦
  unramifiedCharacter_apply_of_valuation_eq_one a ((mem_unitFiltration_zero u).1 hu)

variable (K) in
/-- The unramified character attached to $`1` is trivial. -/
@[simp]
theorem unramifiedCharacter_one : unramifiedCharacter K (1 : G) = 1 := by
  ext x
  simp

/-- *Unramified characters multiply.* For a commutative group {lean}`G`, $`\mu_{ab} = \mu_a \mu_b`.
-/
@[simp]
theorem unramifiedCharacter_mul {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ContinuousMul G] (a b : G) :
    unramifiedCharacter K (a * b) = unramifiedCharacter K a * unramifiedCharacter K b := by
  ext x
  simp [mul_zpow]

/-- *Unramified characters invert.* For a commutative topological group {lean}`G`,
$`\mu_{a^{-1}} = (\mu_a)^{-1}`. -/
@[simp]
theorem unramifiedCharacter_inv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a : G) :
    unramifiedCharacter K a⁻¹ = (unramifiedCharacter K a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← unramifiedCharacter_mul, inv_mul_cancel, unramifiedCharacter_one]

/-- *Characterization of unramified characters.* A homomorphism $`\delta : K^x \to G` that is
trivial on the units $`U(K,0)` of the valuation ring agrees with the unramified character of its
value at any uniformizer {lean}`π`: $`\delta(x) = \delta(\pi)^v_K(x)`. -/
theorem apply_eq_unramifiedCharacter_of_isUniformizer {δ : Kˣ →* G}
    (hδ : ∀ u : Kˣ, valuation K (u : K) = 1 → δ u = 1) {π : Kˣ} (hπ : IsUniformizer K π)
    (x : Kˣ) : δ x = unramifiedCharacter K (δ π) x := by
  set n := (normalizedValuation K x).toAdd
  have hu : valuation K ((x * π ^ (-n) : Kˣ) : K) = 1 := (mem_unitFiltration_zero _).1
    (mul_zpow_neg_mem_unitFiltration_zero ((isUniformizer_def π).1 hπ) x)
  calc δ x = δ (π ^ n * (x * π ^ (-n))) := by simp [zpow_neg, mul_left_comm]
    _ = unramifiedCharacter K (δ π) x := by
        rw [map_mul, map_zpow, hδ _ hu, mul_one, unramifiedCharacter_apply]

/-- A continuous character of $`K^x` is unramified, that is of the form $`\mu_a`, exactly when it is
trivial on the units $`U(K,0)` of the valuation ring. -/
theorem exists_eq_unramifiedCharacter_iff {δ : Kˣ →ₜ* G} :
    (∃ a : G, δ = unramifiedCharacter K a) ↔ ∀ u : Kˣ, valuation K (u : K) = 1 → δ u = 1 := by
  refine ⟨?_, fun hδ ↦ ?_⟩
  · rintro ⟨a, rfl⟩ u hu
    exact unramifiedCharacter_apply_of_valuation_eq_one a hu
  · obtain ⟨π, hπ⟩ := exists_isUniformizer K
    exact ⟨δ π, ContinuousMonoidHom.ext <| apply_eq_unramifiedCharacter_of_isUniformizer
      (δ := δ.toMonoidHom) hδ hπ⟩

variable (K) in
/-- An unramified character determines its value at a uniformizer, so $`a \mapsto \mu_a` is
injective. -/
theorem unramifiedCharacter_injective :
    Function.Injective (unramifiedCharacter K : G → Kˣ →ₜ* G) := by
  intro a b h
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  rw [← unramifiedCharacter_apply_of_isUniformizer a hπ,
    ← unramifiedCharacter_apply_of_isUniformizer b hπ, h]

variable (K) in
/-- The unramified character $`\mu_t` with values in a unit group $`A^x` is smooth, whatever the
topology on $`A^x`: its kernel contains the open subgroup $`U(K,0)` of units of valuation one. -/
theorem isSmoothCharacter_unramifiedCharacter {A : Type*} [Monoid A] [TopologicalSpace Aˣ]
    (t : Aˣ) : IsSmoothCharacter (unramifiedCharacter K t : Kˣ →* Aˣ) :=
  isSmoothCharacter_iff.2 (Subgroup.isOpen_mono
    (unitFiltration_zero_le_ker_unramifiedCharacter K t) (isOpen_unitFiltration 0))

end TauCeti
