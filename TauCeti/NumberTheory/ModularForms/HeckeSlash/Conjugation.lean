/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Normalizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating a double-coset slash sum

Let $`g` normalize $`\Gamma_1` and $`\Gamma_2`, and suppose that conjugation by $`g` carries the
double coset $`\Gamma_1 \delta \Gamma_2` into itself, i.e.
$`g^{-1} \delta g \in \Gamma_1 \delta \Gamma_2`. Then conjugation by $`g` permutes the right cosets
$`\Gamma_1 a_v` that $`\Gamma_1 \delta \Gamma_2` decomposes into,
$`\Gamma_1 a_v \mapsto \Gamma_1 (g^{-1} a_v g)`, and so for a $`\Gamma_1`-invariant $`f`

$`\left(\sum_v f \mid_k a_v\right) \mid_k g = \sum_v (f \mid_k g) \mid_k (g^{-1} a_v g)`.

The right-hand side is again the slash sum of $`\Gamma_1 \delta \Gamma_2`, now applied to
$`f \mid[k] g`, which is $`\Gamma_1`-invariant because $`g` normalizes $`\Gamma_1`: the slash by
$`g` intertwines the Hecke operator $`[\Gamma_1 \delta \Gamma_2]` with itself. This is the mechanism
by which an operator given by an element of the normalizer — an Atkin–Lehner or Fricke involution of
$`\Gamma_0(N)`, say — commutes with the Hecke operators whose double cosets it fixes.

## Main results

* {forward}`HeckeRing.GL2.heckeSlashSum_slash_of_mem_normalizer`: for $`g` normalizing $`\Gamma_1`
  and $`\Gamma_2` with $`g^{-1} \delta g \in \Gamma_1 \delta \Gamma_2`,
  $`\operatorname{heckeSlashSum}(k, D, f) \mid_k g = \operatorname{heckeSlashSum}(k, D, f \mid_k g)`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4.
-/

public section

open Matrix UpperHalfPlane DoubleCoset

open scoped ModularForm Pointwise

namespace HeckeRing.GL2

variable (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)} {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ Γ₁ Γ₂) [Finite (DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹)]
  {g : GL (Fin 2) ℚ}

attribute [local instance] fintypeDecompQuotient

/-- *The slash by an element of the normalizers commutes with a Hecke operator whose double coset it
fixes.* If {lean}`g` normalizes {lean}`Γ₁` and {lean}`Γ₂` and
$`g^{-1} \delta g \in \Gamma_1 \delta \Gamma_2`, where $`\delta` represents {lean}`D`, then for
every {lean}`Γ₁`-invariant {lean}`f`,

{lean}`heckeSlashSum k D f ∣[k] g = heckeSlashSum k D (f ∣[k] g)`.

No positivity is asked of {lean}`g`: the slash action of $`\operatorname{GL}(2, \mathbb{Q})` is a
monoid action whatever the sign of the determinant, and that is all the comparison uses. -/
theorem heckeSlashSum_slash_of_mem_normalizer
    (hg₁ : g ∈ Subgroup.normalizer (Γ₁ : Set (GL (Fin 2) ℚ)))
    (hg₂ : g ∈ Subgroup.normalizer (Γ₂ : Set (GL (Fin 2) ℚ)))
    (hD : g⁻¹ * D.out * g ∈ doubleCoset (D.out : GL (Fin 2) ℚ) (Γ₁ : Set (GL (Fin 2) ℚ)) Γ₂)
    (f : ℍ → ℂ) (hf : ∀ γ ∈ Γ₁, f ∣[k] γ = f) :
    heckeSlashSum k D f ∣[k] g = heckeSlashSum k D (f ∣[k] g) := by
  classical
  have hdc : doubleCoset (g⁻¹ * D.out * g) (Γ₁ : Set (GL (Fin 2) ℚ)) Γ₂ =
      doubleCoset (D.out : GL (Fin 2) ℚ) (Γ₁ : Set (GL (Fin 2) ℚ)) Γ₂ :=
    doubleCoset_eq_of_mem hD
  -- `f ∣[k] g` is again `Γ₁`-invariant, since `g γ = (g γ g⁻¹) g`
  have hfg : ∀ γ ∈ Γ₁, (f ∣[k] g) ∣[k] γ = f ∣[k] g := fun γ hγ ↦ by
    have hmul : g * γ = g * γ * g⁻¹ * g := by group
    rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul,
      hf _ ((Subgroup.mem_normalizer_iff.mp hg₁ γ).mp hγ)]
  -- the conjugated representatives decompose the same double coset
  have hcover := (doubleCoset_conj_eq_iUnion_rightCosets_conj_iff hg₁ hg₂ (rightCosetRep D)).mpr
    (doubleCoset_eq_iUnion_rightCosetRep D)
  rw [hdc] at hcover
  have hinj := (injective_rightCoset_conj_iff (rightCosetRep D) hg₁).mpr
    (op_rightCosetRep_smul_injective D)
  rw [heckeSlashSum_eq_sum_of_rightCosets k D _ hcover hinj _ hfg, heckeSlashSum_def,
    SlashAction.sum_slash]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← SlashAction.slash_mul, ← SlashAction.slash_mul]
  exact congrArg (f ∣[k] ·) (by group)

end HeckeRing.GL2
