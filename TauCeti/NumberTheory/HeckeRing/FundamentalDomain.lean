/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.HeckeRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke coset representatives tile a fundamental domain

If $`S` is a fundamental domain for $`\varphi(\Gamma_2)`, the translates of $`S` by the images of
the representatives $`a_v = \operatorname{rightCosetRep}(D, v) = \delta(\tau_v^{-1})` tile one for
$`\varphi(\Gamma_1) \sqcap \varphi(\delta) \varphi(\Gamma_2) \varphi(\delta)^{-1}`.

This is generic: the ambient group $`G`, the acting group $`P` and the space $`\alpha` acted on are
all arbitrary, and no step uses matrices, the upper half-plane, or a slash action. It sits here
beside {name}`DoubleCoset.rightCosetRep` rather than in the modular-forms layer that consumes it, so
a generic consumer need not import the slash action to reach it.

The statement is made along a homomorphism $`\varphi` because the double cosets frequently live in a
group that does not act on the space of interest. In the motivating instantiation $`\varphi` is
{name (scope := "TauCeti.Analysis.Complex.UpperHalfPlane.RatPSLAction")}`TauCeti.ratPosToPSL2R`,
whose source is the positive-determinant subgroup $`\operatorname{GL}(2, \mathbb{Q})^+` — that
restriction being forced for the _fractional-linear_ action specifically, since a
negative-determinant matrix carries $`\mathbb{H}` to the lower half-plane.

## Main results

* {forward}`DoubleCoset.isFundamentalDomain_iUnion_rightCosetRep_smul`: the tiling.

## Provenance

Adapted from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/AdjointTheory/FDTransport.lean][FDTransport],
{url}`https://github.com/CBirkbeck/AINTLIB`, commit
[6d87d596a5372d5b122c47b7082d4c3afa9b7c3b][AINTLIB-6d87d59], Apache-2.0, Chris Birkbeck). There the
transport is carried out at $`\operatorname{PSL}` level with the source group fixed at
$`\operatorname{SL}(2, \mathbb{Z})`: the source's finite-index decomposition lemma for fundamental
domains ([FDTransport.lean:128][FDTransport-128]) takes a monoid homomorphism $`\varphi` from
$`\operatorname{SL}(2, \mathbb{Z})` to an outer group $`G_{\mathrm{outer}}`, so it is generic in the
acting group but not in the source. The statement here is generic in the source group, the acting
group and the space acted on alike.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.5.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §4.5.

[FDTransport]: https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory/FDTransport.lean
[AINTLIB-6d87d59]: https://github.com/CBirkbeck/AINTLIB/tree/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b
[FDTransport-128]: https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory/FDTransport.lean#L128
-/

public section

open MeasureTheory ConjAct Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {Γ₁ Γ₂ : Subgroup G}
  (D : HeckeCoset Δ Γ₁ Γ₂)

/-- *The images of the Hecke coset representatives tile a fundamental domain.* If {lean}`S` is a
fundamental domain for $`\varphi(\Gamma_2)`, the translates of {lean}`S` by the images of the
representatives $`a_v = \operatorname{rightCosetRep}(D, v) = \delta(\tau_v^{-1})` tile one for
$`\varphi(\Gamma_1) \sqcap \varphi(\delta) \varphi(\Gamma_2) \varphi(\delta)^{-1}`.

Supply {lean}`H` rather than injectivity of {lean}`φ`: any subgroup containing {lean}`Γ₁`, receiving
the conjugate $`\delta \Gamma_2 \delta^{-1}`, and meeting $`\ker \varphi` inside {lean}`Γ₁` —
neither $`\Gamma_2 \le H` nor conjugation-stability of {lean}`H` is needed. The determinant-one
subgroup serves when {lean}`φ` collapses no more of it than $`\{\pm 1\}` and
$`\{\pm 1\} \le \Gamma_1` — both hold for
{name (scope := "TauCeti.Analysis.Complex.UpperHalfPlane.RatPSLAction")}`TauCeti.ratPosToPSL2R` over
any $`\Gamma_0(N)`, but neither follows from the statement, which constrains {lean}`φ` only through
{lean}`hker`.

Why injectivity is not the alternative, for the intended instantiation: {lean}`P` there acts
faithfully and is a matrix group modulo scalars, so with $`-I \in \Gamma_2` an injective {lean}`φ`
would make $`\varphi (-I)` a non-identity element of $`\varphi(\Gamma_2)` acting trivially, and
{lean}`hS` could then hold for no set of positive measure —
{name}`MeasureTheory.IsFundamentalDomain` demands a.e.-disjointness over distinct group elements.
Nothing in the statement itself forces this: the action is arbitrary here.

The acted-on space is an arbitrary measurable {lean}`α`, not $`\mathbb{H}`: no hypothesis and no
step of the proof uses upper-half-plane structure, and the tiling lemma underneath
({name}`MeasureTheory.IsFundamentalDomain.iUnion_mul_smul_of_transversal`) is already stated at that
generality. $`\mathbb{H}` is simply what the modular-forms consumers instantiate it at. -/
theorem isFundamentalDomain_iUnion_rightCosetRep_smul {P α : Type*} [Group P]
    [MeasurableSpace α] [MulAction P α]
    (φ : G →* P) {H : Subgroup G} [Countable (DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹)] {S : Set α}
    {μ : Measure α} (h₂ : Γ₁ ≤ H) (hconj : ∀ y ∈ Γ₂, (D.out : G) * y * (D.out : G)⁻¹ ∈ H)
    (hker : φ.ker ⊓ H ≤ Γ₁) (hS : IsFundamentalDomain (Γ₂.map φ : Subgroup P) S μ)
    (hδ : QuasiMeasurePreserving (fun x : α ↦ (φ (D.out : G))⁻¹ • x) μ μ)
    (hnull : ∀ v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹,
      NullMeasurableSet ((φ (v.out : G))⁻¹ • S) μ) :
    IsFundamentalDomain (Γ₁.map φ ⊓ toConjAct (φ (D.out : G)) • Γ₂.map φ : Subgroup P)
      (⋃ v, φ (rightCosetRep D v) • S) μ := by
  -- `e` matches the index of Shimura's decomposition of `Γ₁δΓ₂` with that of its image, so the
  -- canonical transversal `τᵥ⁻¹` upstairs maps onto one downstairs
  set e := decompQuotientEquivMapOfKerInfLe φ Γ₂ Γ₁ H (D.out : G)⁻¹ (map_inv φ _) h₂
    (by simpa using hconj) hker with he_def
  set r := fun v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹ ↦ (φ.subgroupMap Γ₂ v.out)⁻¹
  have heq : ∀ v, QuotientGroup.mk (r v)⁻¹ = e v := fun v ↦ by
    conv_rhs => rw [he_def, ← v.out_eq, decompQuotientEquivMapOfKerInfLe_mk]
    simp [r]
  simp only [rightCosetRep_def, map_mul, map_inv]
  -- `e` was built with its target supplied as `(φ δ)⁻¹` rather than `φ δ⁻¹`, so it already has
  -- the type asked for and only the underlying function needs transporting
  exact hS.iUnion_mul_smul_of_transversal (φ (D.out : G)) hδ hnull (funext heq ▸ e.bijective)

end DoubleCoset
