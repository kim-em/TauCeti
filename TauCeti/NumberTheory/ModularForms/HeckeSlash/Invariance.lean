/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Reindex
import scripts.DocRoles

set_option doc.verso true

/-!
# The slash sum of a $`\Gamma_1`-invariant function is $`\Gamma_2`-invariant

{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` is a sum over _chosen_ coset representatives,
and {module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic` records that on a general
$`f : \mathbb{H} \to \mathbb{C}` the value depends on those choices. This file proves the theorem
that repairs it: if $`f` is invariant under the weight-$`k` slash action of $`\Gamma_1`, then
$`\operatorname{heckeSlashSum}(k, D, f)` is invariant under that of $`\Gamma_2`.

That is the content of Shimura's Proposition 3.37 — right multiplication by $`\gamma \in \Gamma_2`
merely *permutes* the right cosets $`\Gamma_1 a_v` of the decomposition, so the sum is unchanged.
Concretely $`a_v \gamma = \delta \tau_v^{-1} \gamma = \delta (\gamma^{-1} \tau_v)^{-1}`, so the
permutation is $`v \mapsto \gamma^{-1} \cdot v` for the action of $`\Gamma_2` on
$`\Gamma_2 / (\Gamma_2 \cap \delta^{-1}\Gamma_1\delta)` — {name}`MulAction.toPerm` at $`\gamma^{-1}`
— and the per-summand step is
{name (full := HeckeRing.GL2.slash_rightCosetRep_of_mem_right)}`slash_rightCosetRep_of_mem_right`
from {module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Reindex`.

⚠ The two groups are different: the hypothesis is invariance under $`\Gamma_1` and the conclusion is
invariance under $`\Gamma_2`. They agree on a diagonal triple
$`\operatorname{HeckeCoset}(\Delta, \Gamma, \Gamma)`, which is where the Hecke operators live, but
nothing here needs them to.

## Main results

* {forward}`HeckeRing.GL2.heckeSlashSum_slash_invariant`: for $`\gamma \in \Gamma_2` and
  $`\Gamma_1`-invariant $`f`,
  $`\operatorname{heckeSlashSum}(k, D, f) \mid_k \gamma = \operatorname{heckeSlashSum}(k, D, f)`.

## Provenance

The statement corresponds to the source's slash-invariance theorem in the AINTLIB LeanModularForms
project ([LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean](https://github.com/CBirkbeck/AINTLIB),
commit [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck),
lines 198–246, together with its helper lemma on transposing coset representatives. No code is
transcribed: that proof permutes a _left_-coset index by transposing, so it holds only where every
group in sight is transpose-stable — level one — while the argument below is Shimura's own and
quantifies over $`\gamma \in \Gamma_2` at an arbitrary triple. As in
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Reindex`, invariance is carried under the
rational slash action rather than routed through a real subgroup, so AINTLIB's SL-membership bridge
is not needed.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4, Proposition 3.37.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane DoubleCoset HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)} {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ Γ₁ Γ₂) [Finite (DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹)]

attribute [local instance] fintypeDecompQuotient

/-- *The slash sum of a {lean}`Γ₁`-invariant function is {lean}`Γ₂`-invariant.* For {lean}`f`
invariant under the weight-{lean}`k` slash action of {lean}`Γ₁` and $`\gamma \in \Gamma_2`,
{lean}`heckeSlashSum k D f ∣[k] γ = heckeSlashSum k D f`.

The proof is Shimura's — right multiplication by {lean}`γ` permutes the summands — and the
permutation is {name}`MulAction.toPerm` applied to $`\gamma^{-1}`, acting on the right-coset index
$`\Gamma_2 / (\Gamma_2 \cap \delta^{-1}\Gamma_1\delta)`.

⚠ This proves invariance of the sum formed from the representatives {lean}`D.out` and
{name}`Quotient.out` of $`v` that {name}`heckeSlashSum` fixes. That sums formed from _different_
choices of representatives agree is a separate theorem,
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence")}`HeckeRing.GL2.heckeSlashSum_eq_sum_of_rightCosets`
in {Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence`. -/
theorem heckeSlashSum_slash_invariant (f : ℍ → ℂ) (hf : ∀ δ ∈ Γ₁, f ∣[k] δ = f)
    {γ : GL (Fin 2) ℚ} (hγ : γ ∈ Γ₂) :
    heckeSlashSum k D f ∣[k] γ = heckeSlashSum k D f := by
  -- Slashing the `v`-th summand by `γ` gives the summand at the permuted index.
  have hperm (v : DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹) :
      (f ∣[k] rightCosetRep D v) ∣[k] γ =
        f ∣[k] rightCosetRep D ((⟨γ, hγ⟩ : Γ₂)⁻¹ • v) := by
    -- `δ τᵥ⁻¹ γ = δ (γ⁻¹ τᵥ)⁻¹`: the right-hand factor is again the inverse of an element of `Γ₂`.
    have hmul : (D.out : GL (Fin 2) ℚ) * ((v.out : GL (Fin 2) ℚ))⁻¹ * γ =
        (D.out : GL (Fin 2) ℚ) * (γ⁻¹ * (v.out : GL (Fin 2) ℚ))⁻¹ := by group
    rw [← SlashAction.slash_mul k (rightCosetRep D v) γ f, rightCosetRep_def D v, hmul,
      slash_rightCosetRep_of_mem_right k D (mul_mem (inv_mem hγ) v.out.property) f hf]
    exact congrArg (f ∣[k] rightCosetRep D ·)
      (MulAction.Quotient.mk_smul_out _ (⟨γ, hγ⟩ : Γ₂)⁻¹ v)
  rw [heckeSlashSum_def, SlashAction.sum_slash]
  -- `MulAction.toPerm` of `γ⁻¹` is the reindexing bijection. Its compatibility hypothesis is
  -- `hperm` up to `toPerm_apply`, which is stated rather than left to defeq.
  exact Fintype.sum_equiv (MulAction.toPerm (⟨γ, hγ⟩ : Γ₂)⁻¹) _ _ fun v ↦ by
    simpa only [MulAction.toPerm_apply] using hperm v

end HeckeRing.GL2
