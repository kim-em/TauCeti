/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.KrullTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign character of a square root

Let $`L/K` be a field extension and $`a \in L` a square root of an element of $`K`. Every
$`K`-automorphism $`g` of $`L` sends $`a` to $`a` or to $`-a`, so $`g a = \eta(g) \cdot a` for a
sign $`\eta(g) \in \mathbb{Z}^x`. The signs can be chosen to form a homomorphism
$`\eta : \operatorname{Gal}(L/K) \to \mathbb{Z}^x`, continuous for the Krull topology, because the
automorphisms fixing the finite extension $`K(a)` form an open subgroup on which $`\eta` is trivial.
When $`a \ne 0` and $`2 \ne 0` in $`L`, the signs are forced, so $`\eta` is unique.

For $`L` an algebraic closure this is the quadratic character of the absolute Galois group
attached to $`K(a)`, the character that describes a quadratic twist of an elliptic curve.

## Main results

* {forward}`TauCeti.exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq`: some continuous character
  $`\eta`, a continuous homomorphism from $`\operatorname{Gal}(L/K)` to $`\mathbb{Z}^\times`,
  satisfies $`g a = \eta(g) \cdot a` for every $`g`.
* {forward}`TauCeti.continuousMonoidHom_eq_of_apply_eq_zsmul`: two such characters agree when
  $`a \ne 0` and $`2 \ne 0` in $`L`.
* {forward}`TauCeti.eq_one_of_apply_eq_zsmul_of_apply_eq_self`: the sign of an automorphism fixing
  $`a` is $`1` when $`a \ne 0` and $`2 \ne 0` in $`L`.
* {forward}`TauCeti.apply_mul_eq_zsmul_of_apply_eq_zsmul`,
  {forward}`TauCeti.mul_eq_one_iff_apply_mul_eq_self`: action of $`g` on $`a \cdot b_1 \cdot b_2`
  and characterization of $`s_1 \cdot s_2 = 1`.
* {forward}`TauCeti.forall_mem_eq_one_iff_le_fixingSubgroup_adjoin`: the sign character is trivial
  on a subgroup exactly when the subgroup fixes $`K(a)`.

## Provenance

* {forward}`TauCeti.apply_mul_eq_zsmul_of_apply_eq_zsmul` and
  {forward}`TauCeti.mul_eq_one_iff_apply_mul_eq_self` are adapted from the source's lemma on when
  the symmetrised square-root character vanishes in
  [src/Lib/GaloisRep/Main/QuadraticStep.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GaloisRep/Main/QuadraticStep.lean)
  of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- *The sign character of a square root.* If $`a \in L` squares to an element of {lean}`K`, then
some continuous character $`\eta` of $`\operatorname{Gal}(L/K)`, for the Krull topology, with values
in $`\mathbb{Z}^x`, satisfies $`g a = \eta(g) \cdot a` for every $`g`. -/
theorem exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq {a : L} {c : K}
    (ha : a ^ 2 = algebraMap K L c) :
    ∃ η : (L ≃ₐ[K] L) →ₜ* ℤˣ, ∀ g : L ≃ₐ[K] L, g a = (η g : ℤ) • a := by
  classical
  have hpm (g : L ≃ₐ[K] L) : g a = a ∨ g a = -a := g.apply_eq_or_eq_neg_of_sq_eq ha
  let f : (L ≃ₐ[K] L) →* ℤˣ :=
    { toFun g := if g a = a then 1 else -1
      map_one' := by simp
      map_mul' g h := by
        by_cases hneg : -a = a
        · -- then `a` is fixed by every automorphism, and the sign is constantly `1`
          have hfix (k : L ≃ₐ[K] L) : k a = a := (hpm k).elim id fun h ↦ h.trans hneg
          simp [hfix]
        rcases hpm g with hg | hg <;> rcases hpm h with hh | hh <;>
          simp [AlgEquiv.mul_apply, hg, hh, hneg] }
  have hf (g : L ≃ₐ[K] L) : g a = (f g : ℤ) • a := by
    by_cases hg : g a = a
    · simp [f, hg]
    · simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right hg]
      simp [(hpm g).resolve_left hg]
  -- `f g` depends only on `g a`, and the orbit map of the integral element `a` is locally constant
  have hint : IsIntegral K a := ⟨Polynomial.X ^ 2 - Polynomial.C c,
    Polynomial.monic_X_pow_sub_C c two_ne_zero, by simp [ha]⟩
  exact ⟨⟨f, (hint.isLocallyConstant_apply.comp fun y ↦ if y = a then (1 : ℤˣ) else -1).continuous⟩,
    hf⟩

/-- *The sign character of a square root is unique.* If $`a \ne 0` and $`2 \ne 0` in {lean}`L`, two
characters $`\eta, \eta'` with $`g a = \eta(g) \cdot a = \eta'(g) \cdot a` for every automorphism
$`g` are equal. -/
theorem continuousMonoidHom_eq_of_apply_eq_zsmul {a : L} (ha : a ≠ 0) (h2 : (2 : L) ≠ 0)
    {η η' : (L ≃ₐ[K] L) →ₜ* ℤˣ} (h : ∀ g : L ≃ₐ[K] L, g a = (η g : ℤ) • a)
    (h' : ∀ g : L ≃ₐ[K] L, g a = (η' g : ℤ) • a) : η = η' := by
  ext g
  have hne : -a ≠ a := fun hn ↦ ha <|
    (mul_eq_zero.mp (by linear_combination -hn : (2 : L) * a = 0)).resolve_left h2
  have hg := (h g).symm.trans (h' g)
  rcases Int.units_eq_one_or (η g) with h1 | h1 <;>
    rcases Int.units_eq_one_or (η' g) with h1' | h1' <;> simp_all [Ne.symm hne]

/-- *An automorphism fixing a square root has sign $`1`.* If $`a \ne 0` and $`2 \ne 0` in {lean}`L`,
and the automorphism {lean}`g` fixes {lean}`a` and sends it to $`s \cdot a` for a sign {lean}`s`,
then $`s = 1`: otherwise $`a = -a`, so {lean}`2 * a = 0`. -/
theorem eq_one_of_apply_eq_zsmul_of_apply_eq_self {a : L} (ha : a ≠ 0) (h2 : (2 : L) ≠ 0)
    {g : L ≃ₐ[K] L} {s : ℤˣ} (hg : g a = (s : ℤ) • a) (hfix : g a = a) : s = 1 := by
  rcases Int.units_eq_one_or s with h1 | h1
  · exact h1
  · rw [hfix, h1, Units.val_neg, Units.val_one, neg_one_smul] at hg
    exact (ha ((mul_eq_zero.mp (by linear_combination hg : (2 : L) * a = 0)).resolve_left
      h2)).elim

/-- If {lean}`g : L ≃ₐ[K] L` scales {lean}`b₁` by {lean}`s₁` and {lean}`b₂` by {lean}`s₂`, then it
scales $`a \cdot b_1 \cdot b_2` by $`s_1 \cdot s_2` for every $`a \in K`.

Adapted from the source's lemma on when the symmetrised square-root character vanishes in
[src/Lib/GaloisRep/Main/QuadraticStep.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GaloisRep/Main/QuadraticStep.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem apply_mul_eq_zsmul_of_apply_eq_zsmul {g : L ≃ₐ[K] L} {b₁ b₂ : L} {s₁ s₂ : ℤˣ}
    (h₁ : g b₁ = (s₁ : ℤ) • b₁) (h₂ : g b₂ = (s₂ : ℤ) • b₂) (a : K) :
    g (algebraMap K L a * b₁ * b₂) = ((s₁ * s₂ : ℤˣ) : ℤ) • (algebraMap K L a * b₁ * b₂) := by
  simp [h₁, h₂, zsmul_eq_mul]
  ring

/-- For nonzero $`a \in K`, $`b_1, b_2 \in L` with $`2 \ne 0` in {lean}`L`, if {lean}`g` scales
{lean}`b₁` by {lean}`s₁` and {lean}`b₂` by {lean}`s₂`, then $`s_1 \cdot s_2 = 1` iff {lean}`g` fixes
$`a \cdot b_1 \cdot b_2`.

Adapted from the source's lemma on when the symmetrised square-root character vanishes in
[src/Lib/GaloisRep/Main/QuadraticStep.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GaloisRep/Main/QuadraticStep.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem mul_eq_one_iff_apply_mul_eq_self (h2 : (2 : L) ≠ 0) {a : K} (ha : a ≠ 0) {b₁ b₂ : L}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) {g : L ≃ₐ[K] L} {s₁ s₂ : ℤˣ}
    (h₁ : g b₁ = (s₁ : ℤ) • b₁) (h₂ : g b₂ = (s₂ : ℤ) • b₂) :
    s₁ * s₂ = 1 ↔ g (algebraMap K L a * b₁ * b₂) = algebraMap K L a * b₁ * b₂ := by
  have hact := apply_mul_eq_zsmul_of_apply_eq_zsmul h₁ h₂ a
  have hne : algebraMap K L a * b₁ * b₂ ≠ 0 := by simp [ha, hb₁, hb₂]
  exact ⟨fun h ↦ by rw [hact, h, Units.val_one, one_smul],
    eq_one_of_apply_eq_zsmul_of_apply_eq_self hne h2 hact⟩

/-- *The sign character is trivial exactly where $`K(a)` is fixed.* If $`a \ne 0` and $`2 \ne 0` in
{lean}`L` and $`g a = \eta(g) \cdot a` for every automorphism $`g`, then {lean}`η` is trivial on a
subgroup {lean}`H` exactly when {lean}`H` fixes $`K(a)`. -/
theorem forall_mem_eq_one_iff_le_fixingSubgroup_adjoin {a : L} (ha : a ≠ 0) (h2 : (2 : L) ≠ 0)
    {η : (L ≃ₐ[K] L) → ℤˣ} (hη : ∀ g : L ≃ₐ[K] L, g a = (η g : ℤ) • a)
    {H : Subgroup (L ≃ₐ[K] L)} :
    (∀ g ∈ H, η g = 1) ↔ H ≤ (IntermediateField.adjoin K {a}).fixingSubgroup := by
  rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup,
    IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
  exact forall₂_congr fun g _ ↦ ⟨fun h1 ↦ by rw [hη g, h1, Units.val_one, one_smul],
    eq_one_of_apply_eq_zsmul_of_apply_eq_self ha h2 (hη g)⟩

end TauCeti
