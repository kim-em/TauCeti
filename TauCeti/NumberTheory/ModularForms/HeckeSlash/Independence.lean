/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Reindex
import scripts.DocRoles

set_option doc.verso true

/-!
# The slash sum of an invariant function depends only on the double coset

$`\operatorname{heckeSlashSum}(k, D, f)` is a sum over the _chosen_ representatives, picked by
{name}`Quotient.out`, of the double coset $`D` and of its right cosets $`v`, and
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic` records that on a general
$`f : \mathbb{H} \to \mathbb{C}` the value moves with those choices. This file proves that for a
$`\Gamma_1`-invariant $`f` it does not: the sum is $`\sum_i f \mid[k] a_i` for *any* family $`(a_i)`
of representatives of the right cosets of $`\Gamma_1 \delta \Gamma_2`, whatever $`\delta` in the
double coset and whatever representatives are used to name them.

That is what makes the endomorphisms of
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm` operators attached to
the double coset rather than to a presentation of it, and it is Shimura's definition (§3.4,
(3.4.1)), which fixes no representatives at all.

## What the choice-freeness rests on

Two families of representatives of the same right cosets differ, coset by coset, by a factor of
$`\Gamma_1` on the *left*, and
$`f \mid[k] (\gamma_1 x) = (f \mid[k] \gamma_1) \mid[k] x = f \mid[k] x` for
$`\gamma_1 \in \Gamma_1` when $`f` is $`\Gamma_1`-invariant: that is
{name}`SlashAction.slash_eq_of_rightCoset_eq` (in
{module}`TauCeti.NumberTheory.ModularForms.Basic`), and it is the only place invariance is used.
Everything else is a comparison of two enumerations of the same finite set of right cosets:
{name}`DoubleCoset.doubleCoset_eq_iUnion_rightCosets` says the chosen representatives cover the
double coset and {name}`DoubleCoset.op_mul_out_inv_smul_injective` says they do so without
repetition, which are exactly the two hypotheses demanded of the family $`(a_i)`, so the two
enumerations are matched by a bijection and the sums agree term by term.

The hypotheses are stated with the pointwise action of $`\operatorname{op}(x)` on the set
$`\Gamma_1` (via {name}`MulOpposite.op`) — Mathlib's spelling of the right coset $`\Gamma_1 x` — so
that the two lemmas above are literally what a caller supplies. The double coset
$`\Gamma_1 \delta \Gamma_2` is named as the set {name}`DoubleCoset.doubleCoset` built from the
chosen representative of $`D` in $`\operatorname{GL}_2(\mathbb{Q})` and from $`\Gamma_1`,
$`\Gamma_2`; that _set_ depends on no choice, since {name}`DoubleCoset.doubleCoset_eq_of_mem` gives
the same set for every $`\delta` in it, and
{forward (full := HeckeRing.GL2.heckeSlashSum_eq_sum_of_mem_doubleCoset)}`heckeSlashSum_eq_sum_of_mem_doubleCoset`
is the resulting statement that any such $`\delta` may be used to form the sum.

## Repetition, and where it comes from

{forward (full := HeckeRing.GL2.heckeSlashSum_eq_sum_of_rightCosets)}`heckeSlashSum_eq_sum_of_rightCosets`
asks its family to name each right coset exactly once. The composite of two slash sums does not:
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Composition")}`HeckeRing.GL2.heckeSlashSum_heckeSlashSum_eq_sum_of_rightCosets`
({module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Composition`) presents that
composite as a sum over _pairs_ of representatives, and the products $`a_i b_j` landing in one
double coset name each of its right cosets not once but a fixed number of times — Shimura's
multiplicity, by
{name (scope := "TauCeti.NumberTheory.HeckeRing.Multiplicity.Handedness")}`DoubleCoset.card_pairs_mem_rightCoset_eq_multiplicity`
and
{name (scope := "TauCeti.NumberTheory.HeckeRing.Multiplicity.Handedness")}`DoubleCoset.card_pairs_mem_rightCoset_congr`.
So the last statement below trades injectivity for that uniform repetition count and concludes a
multiple of the slash sum, which is the form each double coset contributes to the
multiplicity-weighted composite $`\sum_D m(D_1, D_2; D) \cdot T_D`.

## Main results

* {forward}`HeckeRing.GL2.heckeSlashSum_eq_sum_of_rightCosets`: *the choice-free description of the
  slash sum.* For $`\Gamma_1`-invariant $`f`,
  $`\operatorname{heckeSlashSum}(k, D, f) = \sum_i f \mid[k] a_i` for any family $`(a_i)` whose
  right cosets $`\Gamma_1 a_i` are distinct and cover the double coset.
* {forward}`HeckeRing.GL2.heckeSlashSum_eq_sum_of_mem_doubleCoset`: the special case that fixes the
  choice of double-coset representative only: any
  $`\delta \in \Gamma_1 \operatorname{out}(D) \Gamma_2` gives the same sum.
* {forward}`HeckeRing.GL2.sum_slash_eq_nsmul_heckeSlashSum`: *the weighted collapse.* A family of
  elements of the double coset naming each of its right cosets exactly $`m` times — repetitions
  allowed, covering not assumed — sums to $`m \cdot \operatorname{heckeSlashSum}(k, D, f)`.
* {forward}`HeckeRing.GL2.sum_slash_coe_eq_nsmul_heckeSlashSum`: the weighted collapse for a form,
  whose slash-invariance discharges hf.
* {forward}`HeckeRing.GL2.heckeSlashSum_coe_eq_sum_of_rightCosets`: the same description for a form
  of level
  {lean}`fun G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) ↦ G.map (Matrix.SpecialLinearGroup.mapGL ℝ)`
  and right group $`\Gamma_2`, whose slash-invariance discharges the hypothesis hf. It is what
  {module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm` reads off the two
  exported endomorphisms with, in
  {name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm")}`HeckeRing.GL2.coe_heckeSlashModularFormEnd_eq_sum`
  and
  {name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm")}`HeckeRing.GL2.coe_heckeSlashCuspFormEnd_eq_sum`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4: (3.4.1) defines $`f \mid[\Gamma_1 \alpha \Gamma_2]_k` as the sum over a
  decomposition $`\Gamma_1 \alpha \Gamma_2 = \bigsqcup_v \Gamma_1 a_v`, and observes that it is
  independent of the decomposition chosen.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane DoubleCoset

open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)} {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ Γ₁ Γ₂)

variable [Finite (DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹)]

attribute [local instance] fintypeDecompQuotient

/-- *The slash sum of a {lean}`Γ₁`-invariant function is the sum over any decomposition of the
double coset into right cosets.* If the right cosets $`\Gamma_1 a_i` are pairwise distinct and cover
{lean}`doubleCoset (D.out : GL (Fin 2) ℚ) Γ₁ Γ₂`, then
$`\operatorname{heckeSlashSum}(k, D, f) = \sum_i f \mid[k] a_i`.

So the operator is attached to the double coset itself: the representatives {lean}`D.out` and
{name}`Quotient.out` of $`v` that {name}`heckeSlashSum` happens to pick are one such family
({name}`doubleCoset_eq_iUnion_rightCosets` and {name}`op_mul_out_inv_smul_injective`), and every
other family gives the same function.

Invariance of {lean}`f` under {lean}`Γ₁` is what the proof uses, once, through
{name}`SlashAction.slash_eq_of_rightCoset_eq`; on a general {lean}`f` the statement is false, as
{Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic` records. -/
theorem heckeSlashSum_eq_sum_of_rightCosets {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ)
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) Γ₁ Γ₂ =
      ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set (GL (Fin 2) ℚ)))
    (f : ℍ → ℂ) (hf : ∀ γ ∈ Γ₁, f ∣[k] γ = f) :
    heckeSlashSum k D f = ∑ i, f ∣[k] a i := by
  obtain ⟨φ, hbij, hφ⟩ := exists_bijective_rightCosetRep_smul_eq D a hcover hinj
  rw [heckeSlashSum_def]
  exact (Fintype.sum_bijective φ hbij _ _ fun i ↦
    SlashAction.slash_eq_of_rightCoset_eq k hf (hφ i)).symm

/-- *The slash sum may be formed from any representative of the double coset.* For {lean}`δ` in
{lean}`doubleCoset (D.out : GL (Fin 2) ℚ) Γ₁ Γ₂` and {lean}`Γ₁`-invariant {lean}`f`, summing
$`f \mid[k] (\delta \tau_v^{-1})` over $`\Gamma_2 / (\Gamma_2 \cap \delta^{-1}\Gamma_1\delta)` gives
{lean}`heckeSlashSum k D f` again — the representative {name}`heckeSlashSum` picks is in no way
distinguished.

This is {name}`heckeSlashSum_eq_sum_of_rightCosets` at the family Shimura's decomposition of
$`\Gamma_1 \delta \Gamma_2` provides, the double coset of {lean}`δ` being that of {lean}`D.out`
({name}`DoubleCoset.doubleCoset_eq_of_mem`). -/
theorem heckeSlashSum_eq_sum_of_mem_doubleCoset {δ : GL (Fin 2) ℚ}
    (hδ : δ ∈ doubleCoset (D.out : GL (Fin 2) ℚ) Γ₁ Γ₂)
    [Fintype (DecompQuotient Γ₂ Γ₁ δ⁻¹)] (f : ℍ → ℂ) (hf : ∀ γ ∈ Γ₁, f ∣[k] γ = f) :
    heckeSlashSum k D f =
      ∑ v : DecompQuotient Γ₂ Γ₁ δ⁻¹, f ∣[k] (δ * ((v.out : GL (Fin 2) ℚ))⁻¹) := by
  refine heckeSlashSum_eq_sum_of_rightCosets k D _ ?_
    (op_mul_out_inv_smul_injective Γ₁ Γ₂ δ) f hf
  rw [← doubleCoset_eq_of_mem hδ]
  exact doubleCoset_eq_iUnion_rightCosets Γ₁ Γ₂ δ

/-- *A family naming each right coset the same number of times sums to a multiple of the slash sum.*
In place of the injectivity of {name}`heckeSlashSum_eq_sum_of_rightCosets`, ask that every member of
the family lie in the double coset and that every right coset of the double coset be named by
exactly {lean}`m` members of the family: then the sum over the family is
{lean}`m • heckeSlashSum k D f`.

Covering is not a hypothesis. A right coset named by no member forces $`m = 0`, and then both
sides vanish; for $`m \ne 0` the family does cover, so nothing is lost by leaving it out and a user
holding only a set of products need not prove it.

This is the shape the composite of two slash sums arrives in. Grouping the products $`a_i b_j` of
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Composition")}`HeckeRing.GL2.heckeSlashSum_heckeSlashSum_eq_sum_of_rightCosets`
by the double coset they lie in, the group belonging to one double coset meets each of that coset's
right cosets the same number of times
({name (scope := "TauCeti.NumberTheory.HeckeRing.Multiplicity.Handedness")}`DoubleCoset.card_pairs_mem_rightCoset_congr`),
and that common count is Shimura's multiplicity
({name (scope := "TauCeti.NumberTheory.HeckeRing.Multiplicity.Handedness")}`DoubleCoset.card_pairs_mem_rightCoset_eq_multiplicity`)
— so each group contributes $`m(D_1, D_2; D) \cdot \operatorname{heckeSlashSum}(k, D, f)`. -/
theorem sum_slash_eq_nsmul_heckeSlashSum {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ) (m : ℕ)
    (hmem : ∀ i, a i ∈ doubleCoset (D.out : GL (Fin 2) ℚ) Γ₁ Γ₂)
    (hcard : ∀ x ∈ doubleCoset (D.out : GL (Fin 2) ℚ) Γ₁ Γ₂,
      Nat.card {i // MulOpposite.op (a i) • (Γ₁ : Set (GL (Fin 2) ℚ)) =
        MulOpposite.op x • (Γ₁ : Set (GL (Fin 2) ℚ))} = m)
    (f : ℍ → ℂ) (hf : ∀ γ ∈ Γ₁, f ∣[k] γ = f) :
    ∑ i, f ∣[k] a i = m • heckeSlashSum k D f := by
  classical
  choose g hg using fun i ↦ exists_rightCosetRep_smul_eq D (hmem i)
  rw [heckeSlashSum_def, Finset.smul_sum,
    ← Finset.sum_fiberwise Finset.univ g fun i ↦ f ∣[k] a i]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  -- On the fibre of `v` every term is the slash by `v`'s representative, so the fibre
  -- contributes its cardinality times that one value.
  rw [Finset.sum_congr rfl fun i hi ↦
      SlashAction.slash_eq_of_rightCoset_eq k hf ((Finset.mem_filter.mp hi).2 ▸ hg i),
    Finset.sum_const, card_filter_eq_of_rightCosetRep_smul_eq D hcard hg v]

section Form

variable {G : Subgroup SL(2, ℤ)} {F : Type*} [FunLike F ℍ ℂ]
  [SlashInvariantFormClass F (G.map (mapGL ℝ)) k]
  (D : HeckeCoset Δ (G.map (mapGL ℚ)) Γ₂)
  [Finite (DecompQuotient Γ₂ (G.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]

/-- *The slash sum of a form of level {lean}`G.map (mapGL ℝ)` is the sum over any decomposition of
the double coset into right cosets.* This is {name}`heckeSlashSum_eq_sum_of_rightCosets` with the
hypothesis hf discharged: a form of that level is slash-invariant under {lean}`G.map (mapGL ℚ)` by
{name}`ModularForm.slash_eq_of_mem_map_mapGL`, the $`\mathbb{Q}`/$`\mathbb{R}` bridge.

{lean}`F` is any type of slash-invariant forms, so this covers {name}`SlashInvariantForm`,
{name}`ModularForm` and {name}`CuspForm` at once; combined with the lemmas
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Form")}`HeckeRing.GL2.coe_heckeSlashEnd`,
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm")}`HeckeRing.GL2.coe_heckeSlashModularFormEnd`,
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm")}`HeckeRing.GL2.coe_heckeSlashCuspFormEnd`
and their analogues it describes the endomorphisms built from a double coset, at any level, without
reference to the representatives they are assembled from. -/
theorem heckeSlashSum_coe_eq_sum_of_rightCosets {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ)
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) (G.map (mapGL ℚ)) Γ₂ =
      ⋃ i, MulOpposite.op (a i) • (G.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      MulOpposite.op (a i) • (G.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (f : F) : heckeSlashSum k D ⇑f = ∑ i, ⇑f ∣[k] a i :=
  heckeSlashSum_eq_sum_of_rightCosets k D a hcover hinj ⇑f fun _ hγ ↦
    SlashInvariantFormClass.slash_eq_of_mem_map_mapGL f hγ

/-- *The weighted collapse for a form of level {lean}`G.map (mapGL ℝ)`.* This is
{name}`sum_slash_eq_nsmul_heckeSlashSum` with the hypothesis hf discharged, exactly as
{name}`heckeSlashSum_coe_eq_sum_of_rightCosets` discharges it for the unweighted statement: a form
of that level is slash-invariant under {lean}`G.map (mapGL ℚ)` by
{name}`ModularForm.slash_eq_of_mem_map_mapGL`.

{lean}`F` is any type of slash-invariant forms, so this covers {name}`SlashInvariantForm`,
{name}`ModularForm` and {name}`CuspForm` at once, and a consumer working on a character space need
not rebuild the invariance bridge. -/
theorem sum_slash_coe_eq_nsmul_heckeSlashSum {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ)
    (m : ℕ)
    (hmem : ∀ i, a i ∈ doubleCoset (D.out : GL (Fin 2) ℚ) (G.map (mapGL ℚ)) Γ₂)
    (hcard : ∀ x ∈ doubleCoset (D.out : GL (Fin 2) ℚ) (G.map (mapGL ℚ)) Γ₂,
      Nat.card {i // MulOpposite.op (a i) • (G.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
        MulOpposite.op x • (G.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))} = m)
    (f : F) : ∑ i, ⇑f ∣[k] a i = m • heckeSlashSum k D ⇑f :=
  sum_slash_eq_nsmul_heckeSlashSum k D a m hmem hcard ⇑f fun _ hγ ↦
    SlashInvariantFormClass.slash_eq_of_mem_map_mapGL f hγ

end Form

end HeckeRing.GL2

end
