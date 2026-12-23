/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.MeasureTheory.Group.FundamentalDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental domains for the two groups acting on $`\mathbb{H}`

A congruence subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` reaches $`\mathbb{H}` two ways:
through its image in $`\operatorname{PSL}(2, \mathbb{Z})`, the group that acts faithfully and the
one every fundamental-domain statement about $`\mathbb{H}` is phrased for, and through the image of
$`\Gamma` under {name}`Matrix.SpecialLinearGroup.mapGL` over $`\mathbb{R}` (via
{name}`Subgroup.map`) inside $`\operatorname{GL}(2, \mathbb{R})`, the group a modular form is
slashed by and the only one large enough to contain a Hecke double-coset representative. This file
records when a fundamental domain for the first is one for the second.

There is no coercion $`\operatorname{PSL}(2, \mathbb{Z}) \to \operatorname{GL}(2, \mathbb{R})` to
read that along: opposite lifts $`\gamma` and $`-\gamma` of one class have distinct images under
$`\operatorname{mapGL}(\mathbb{R})`. What is true is that *each class acts as any of its lifts does*
— {name}`UpperHalfPlane.pslMk_smul` and {name}`Matrix.SpecialLinearGroup.pslMk_smul_set`.

## Main results

* {forward}`TauCeti.isFundamentalDomain_map_mapGL`: for
  $`\Gamma \sqcap \operatorname{center} = \bot` (with {name}`Subgroup.center`), a fundamental domain
  for the image of $`\Gamma` in $`\operatorname{PSL}(2, \mathbb{Z})` is one for its image in
  $`\operatorname{GL}(2, \mathbb{R})`.

The hypothesis is not a convenience. Without it the statement is false: if $`-I \in \Gamma` then
$`-I` is a _non-identity_ element of the image of $`\Gamma` under
{name}`Matrix.SpecialLinearGroup.mapGL` acting _trivially_ on $`\mathbb{H}`, so
$`(-I) \cdot S = S` and {name}`MeasureTheory.IsFundamentalDomain` fails its a.e.-disjointness
requirement for every $`S` of positive measure. Passing to $`\operatorname{PSL}(2, \mathbb{Z})` is
exactly what removes that element. $`\Gamma \sqcap \operatorname{center} = \bot` (with
{name}`Subgroup.center`) holds for $`\Gamma_1(N)` and $`\Gamma(N)` at every level except $`N = 1`
and $`N = 2`, the two where $`-1 \equiv 1` (so level $`0`, where the congruence is an equation in
$`\mathbb{Z}`, is on the good side alongside $`N \ge 3`); $`\operatorname{SL}(2, \mathbb{Z})` is the
case $`N = 1`, and $`\Gamma_0(N)` fails at every level.
-/

public section

open MeasureTheory Matrix ModularGroup UpperHalfPlane

open scoped MatrixGroups Pointwise

namespace TauCeti

/-- *A fundamental domain for the image of {lean}`Γ` in $`\operatorname{PSL}(2, \mathbb{Z})` is one
for its image in $`\operatorname{GL}(2, \mathbb{R})`*, provided {lean}`Γ` meets the centre of
$`\operatorname{SL}(2, \mathbb{Z})` trivially.

Without that hypothesis the statement is false: $`-I \in \Gamma` would put a non-identity element of
{lean}`Γ.map (SpecialLinearGroup.mapGL ℝ)` acting trivially on $`\mathbb{H}`, so
$`(-I) \cdot S = S` and a.e.-disjointness fails for every {name}`S` of positive measure. The module
docstring says where each side of the statement is used. -/
theorem isFundamentalDomain_map_mapGL {Γ : Subgroup SL(2, ℤ)} {μ : Measure ℍ}
    (hΓ : Γ ⊓ Subgroup.center SL(2, ℤ) = ⊥) {S : Set ℍ}
    (hS : IsFundamentalDomain (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S μ) :
    IsFundamentalDomain (Γ.map (SpecialLinearGroup.mapGL ℝ)) S μ := by
  refine ⟨hS.nullMeasurableSet, ?_, ?_⟩
  · filter_upwards [hS.ae_covers] with x hx
    obtain ⟨q, hq⟩ := hx
    obtain ⟨γ, hγΓ, hγq⟩ := q.property
    refine ⟨⟨SpecialLinearGroup.mapGL ℝ γ, ⟨γ, hγΓ, rfl⟩⟩, ?_⟩
    rw [MulAction.subgroup_smul_def] at hq ⊢
    rwa [← hγq, QuotientGroup.mk'_apply, pslMk_smul, sl_moeb] at hq
  · intro g₁ g₂ hne
    obtain ⟨γ₁, h₁Γ, h₁⟩ := g₁.property
    obtain ⟨γ₂, h₂Γ, h₂⟩ := g₂.property
    have hγne : γ₁ ≠ γ₂ := fun h ↦ hne (Subtype.ext (by rw [← h₁, ← h₂, h]))
    have hqne : (⟨QuotientGroup.mk γ₁, ⟨γ₁, h₁Γ, rfl⟩⟩ :
          Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) ≠
        ⟨QuotientGroup.mk γ₂, ⟨γ₂, h₂Γ, rfl⟩⟩ := by
      intro h
      have hmem : γ₁⁻¹ * γ₂ ∈ Γ ⊓ Subgroup.center SL(2, ℤ) :=
        ⟨Γ.mul_mem (Γ.inv_mem h₁Γ) h₂Γ, QuotientGroup.eq.mp (congrArg Subtype.val h)⟩
      rw [hΓ, Subgroup.mem_bot] at hmem
      exact hγne (inv_mul_eq_one.mp hmem)
    have hdisj := hS.aedisjoint hqne
    simp only [Function.onFun, MulAction.subgroup_smul_def,
      Matrix.SpecialLinearGroup.pslMk_smul_set, ModularGroup.sl_smul_set] at hdisj
    simp only [Function.onFun, MulAction.subgroup_smul_def, ← h₁, ← h₂]
    -- `sl_smul_set` leaves the `GL`-translate spelled with the coercion, the goal spells it
    -- `mapGL ℝ γ`; `mapGL` is defined as that coercion, so the two terms are the same.
    exact hdisj

end TauCeti
