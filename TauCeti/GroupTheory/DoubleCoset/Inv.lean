/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import TauCeti.GroupTheory.DoubleCoset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverting a double coset

Inversion is an anti-automorphism of a group, so it carries the double coset $`\Gamma_1 g \Gamma_2`
to $`\Gamma_2 g^{-1} \Gamma_1`: the flanking subgroups are exchanged and the element is inverted.
This file records that, as a set identity, in membership form, and as a bijection between the double
coset spaces.

Exchanging the flanking subgroups is what makes inversion useful for comparing the two sides of a
double coset: it turns a right-coset decomposition into a left-coset one, which is how a count
indexed by right cosets is matched with one indexed by left cosets.

## Main definitions

* {forward}`DoubleCoset.quotientInvEquiv`: the bijection
  $`\Gamma_1 \backslash G / \Gamma_2 \simeq \Gamma_2 \backslash G / \Gamma_1`,
  $`\Gamma_1 g \Gamma_2 \mapsto \Gamma_2 g^{-1} \Gamma_1`, induced by inversion.

## Main results

* {forward}`DoubleCoset.doubleCoset_inv`: as sets,
  $`(\Gamma_1 g \Gamma_2)^{-1} = \Gamma_2 g^{-1} \Gamma_1`.
* {forward}`DoubleCoset.inv_mem_doubleCoset_inv_iff`: its membership form.
* {forward}`DoubleCoset.indicator_doubleCoset_inv_map`: precomposing the indicator of
  $`\Gamma_1 g \Gamma_2` with inversion and postcomposing with a zero- and one-preserving map yields
  the indicator of $`\Gamma_2 g^{-1} \Gamma_1`. The star specialization is
  {forward}`DoubleCoset.indicator_doubleCoset_star_inv`.
-/

public section

open Subgroup

open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G]

/-- *Inverting a double coset exchanges its flanking subgroups.* As sets,
$`(\Gamma_1 g \Gamma_2)^{-1} = \Gamma_2 g^{-1} \Gamma_1`. -/
@[simp]
lemma doubleCoset_inv (Γ₁ Γ₂ : Subgroup G) (g : G) :
    (doubleCoset g (Γ₁ : Set G) Γ₂)⁻¹ = doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁ := by
  rw [doubleCoset, doubleCoset, mul_inv_rev, mul_inv_rev, Set.inv_singleton, inv_coe_set,
    inv_coe_set, ← mul_assoc]

/-- *Inverting a double coset exchanges its flanking subgroups*: $`x \in \Gamma_1 g \Gamma_2` if and
only if $`x^{-1} \in \Gamma_2 g^{-1} \Gamma_1`. The membership form of {name}`doubleCoset_inv`.

Not {attr}`@[simp]`, unlike {name}`doubleCoset_inv`:
{name (scope := "TauCeti.GroupTheory.DoubleCoset.Orbits")}`DoubleCoset.mem_doubleCoset_iff_mk_mem_orbit`
already rewrites membership in a double coset to membership in a {name}`MulAction.orbit`, so this
left-hand side is not in simp normal form and
{name (full := Batteries.Linter.simpNF)}`simpNF` rejects it. Apply it by name. -/
lemma inv_mem_doubleCoset_inv_iff {Γ₁ Γ₂ : Subgroup G} {g x : G} :
    x⁻¹ ∈ doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁ ↔ x ∈ doubleCoset g (Γ₁ : Set G) Γ₂ := by
  rw [← doubleCoset_inv, Set.mem_inv, inv_inv]

/-- Inversion followed by a zero- and one-preserving coefficient map sends the indicator of
$`\Gamma_1 g \Gamma_2` to the indicator of $`\Gamma_2 g^{-1} \Gamma_1`. -/
theorem indicator_doubleCoset_inv_map {A B : Type*} [Zero A] [One A] [Zero B] [One B]
    (Γ₁ Γ₂ : Subgroup G) (g : G) (f : A → B) (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    (fun x ↦ f ((doubleCoset g (Γ₁ : Set G) Γ₂).indicator (1 : G → A) x⁻¹)) =
      (doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁).indicator (1 : G → B) := by
  classical
  funext x
  have hmem := inv_mem_doubleCoset_inv_iff (Γ₁ := Γ₁) (Γ₂ := Γ₂) (g := g) (x := x⁻¹)
  rw [inv_inv] at hmem
  simp only [Set.indicator_apply, Pi.one_apply, ← hmem, apply_ite f, h₀, h₁]

/-- The conjugate-inversion of the indicator function of a double coset $`\Gamma_1 g \Gamma_2`,
valued in a star semiring {lean}`A`, is the indicator function of the double coset
$`\Gamma_2 g^{-1} \Gamma_1`: inversion exchanges the flanking subgroups. -/
theorem indicator_doubleCoset_star_inv {A : Type*} [Semiring A] [StarRing A]
    (Γ₁ Γ₂ : Subgroup G) (g : G) :
    (fun x ↦ star ((doubleCoset g (Γ₁ : Set G) Γ₂).indicator (1 : G → A) x⁻¹)) =
      (doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁).indicator (1 : G → A) :=
  indicator_doubleCoset_inv_map Γ₁ Γ₂ g star (star_zero A) (star_one A)

/-- *Inversion exchanges the two double coset spaces.* The double cosets
$`\Gamma_1 \backslash G / \Gamma_2` correspond to the double cosets
$`\Gamma_2 \backslash G / \Gamma_1` by $`\Gamma_1 g \Gamma_2 \mapsto \Gamma_2 g^{-1} \Gamma_1`. -/
def quotientInvEquiv (Γ₁ Γ₂ : Subgroup G) :
    Quotient (Γ₁ : Set G) Γ₂ ≃ Quotient (Γ₂ : Set G) Γ₁ :=
  _root_.Quotient.congr (Equiv.inv G) fun a b => by
    simp only [Equiv.inv_apply, rel_iff]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y⁻¹, inv_mem hy, x⁻¹, inv_mem hx, by simp [mul_assoc]⟩
    · rintro ⟨x, hx, y, hy, h⟩
      refine ⟨y⁻¹, inv_mem hy, x⁻¹, inv_mem hx, ?_⟩
      rw [← inv_inv b, h]
      simp [mul_assoc]

/-- Inversion sends the double coset $`\Gamma_1 g \Gamma_2` to $`\Gamma_2 g^{-1} \Gamma_1`. -/
@[simp]
theorem quotientInvEquiv_mk (Γ₁ Γ₂ : Subgroup G) (g : G) :
    quotientInvEquiv Γ₁ Γ₂ (mk Γ₁ Γ₂ g) = mk Γ₂ Γ₁ g⁻¹ :=
  -- `Quotient.congr` applies the underlying equivalence to a representative.
  (rfl)

end DoubleCoset
