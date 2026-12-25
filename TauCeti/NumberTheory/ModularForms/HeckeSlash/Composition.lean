/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
public import TauCeti.NumberTheory.HeckeRing.GL2.PairCoset
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.CuspRing
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Composing the slash sums of two double cosets

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic` attaches to a double coset
$`\Gamma_1 \delta \Gamma_2 = \bigsqcup_v \Gamma_1 a_v` the slash sum
$`f \mid [\Gamma_1 \delta \Gamma_2]_k = \sum_v f \mid [k]\, a_v`, and
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance` shows the result is
$`\Gamma_2`-invariant, so a second double coset $`\Gamma_2 \delta_2 \Gamma_3` may be applied to it.
This file computes that composite: it is the double sum over the products of the two families of
representatives,

$`(f \mid[\Gamma_1 \delta_1 \Gamma_2]_k) \mid[\Gamma_2 \delta_2 \Gamma_3]_k = \sum_{i, j} f \mid[k] (a_i b_j)`,

which is the multiplicative half of Shimura's §3.4 and the engine behind his Proposition 3.37.
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Ring` and
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.CuspRing` both record that its absence is what
confines the action of the abstract Hecke ring on $`M_k(\Gamma_1(N))` and $`S_k(\Gamma_1(N))` to a
$`\mathbb{Z}`-linear map rather than a ring homomorphism.

## The two statements, and what each costs

The identity above is proved twice, because two different things are being asserted.

_With the chosen representatives_
({forward (full := HeckeRing.GL2.heckeSlashSum_heckeSlashSum)}`heckeSlashSum_heckeSlashSum`) it is
pure bookkeeping and needs no hypothesis on $`f` at all: slashing distributes over a finite sum
({name}`SlashAction.sum_slash`) and $`f \mid[k] (a b) = (f \mid[k] a) \mid[k] b` is
{name}`SlashAction.slash_mul`.

_With arbitrary representatives_
({forward (full := HeckeRing.GL2.heckeSlashSum_heckeSlashSum_eq_sum_of_rightCosets)}`heckeSlashSum_heckeSlashSum_eq_sum_of_rightCosets`)
it needs $`f` to be $`\Gamma_1`-invariant, twice over: once so that the inner sum may be read off
the family $`(a_i)`
({name (full := HeckeRing.GL2.heckeSlashSum_eq_sum_of_rightCosets)}`heckeSlashSum_eq_sum_of_rightCosets`),
and once more because the _outer_ sum is read off $`(b_j)`, which requires the inner sum to be
$`\Gamma_2`-invariant — that is
{name (full := HeckeRing.GL2.heckeSlashSum_slash_invariant)}`heckeSlashSum_slash_invariant`, and it
is the only place the two flanking groups have to be matched.

Which right cosets the products $`a_i b_j` run over is a set-level question with no slash action in
it, so it is answered where the rest of the double-coset vocabulary lives: they cover the *product
set* $`\Gamma_1 \delta_1 \Gamma_2 \cdot \Gamma_2 \delta_2 \Gamma_3`, by
{name}`DoubleCoset.doubleCoset_mul_doubleCoset_eq_iUnion_rightCosets`
({module}`TauCeti.NumberTheory.HeckeRing.Basic`). They do so with repetition, which is why the
criterion below has to be told separately that the cosets are distinct. How often each right coset
is met is counted by {name}`DoubleCoset.card_pairs_mem_rightCoset_eq_multiplicity`, which identifies
that count with {name}`DoubleCoset.multiplicity`. Since the multiplicity counts _left_-coset
representatives, the identification inverts all three arguments and exchanges the two factors; the
group-theoretic content of it is a statement about the group alone, proved with the multiplicity API
itself.

## What this does and does not give

Putting these together gives the criterion
{forward (full := HeckeRing.GL2.heckeSlashSum_heckeSlashSum_eq_heckeSlashSum)}`heckeSlashSum_heckeSlashSum_eq_heckeSlashSum`:
if the product set is a _single_ double coset $`\Gamma_1 \delta_3 \Gamma_3` and the pairs $`(i, j)`
do meet each of its right cosets exactly once, then the composite operator is the operator of
$`\Gamma_1 \delta_3 \Gamma_3`. At $`\Gamma_1 = \Gamma_2 = \Gamma_3 = \Gamma_1(N)` this is
{forward (full := HeckeRing.GL2.heckeSlashGamma1ModularFormEnd_mul_of_doubleCoset_eq_mul)}`heckeSlashGamma1ModularFormEnd_mul_of_doubleCoset_eq_mul`
and its cusp-form companion. The criterion is formally analogous to the ring-side
single-basis-element criterion {name}`HeckeCosetModule.mul_single_single_of_mulMap_eq`, and the two
are combined here: {name}`HeckeCoset.mulMap_eq_of_mul_subset_doubleCoset` derives only the
{name (full := HeckeCoset.mulMap)}`mulMap` (single-coset) hypothesis of the ring-side criterion from
the product-set equation hD₃. The multiplicity bound hmul (multiplicity $`\le 1`) of the ring-side
criterion is not derived from hD₃, and neither is the right-coset injectivity hinj₃ of the
operator-side criterion: both stay as hypotheses of
{forward (full := HeckeRing.GL2.heckeSlashGamma1RingModularFormLinearMap_mul_single_single)}`heckeSlashGamma1RingModularFormLinearMap_mul_single_single`
and its cusp-form companion.

The general multiplicity-weighted statement — the composite as $`\sum_D m(D_1, D_2; D) \cdot T_D` —
is
{forward (full := HeckeRing.GL2.heckeSlashSum_heckeSlashSum_eq_sum_nsmul)}`heckeSlashSum_heckeSlashSum_eq_sum_nsmul`.
It partitions the pairs $`(v, w)` by the double coset their product lies in, which is what
{name}`HeckeRing.GL2.pairCoset` ({module}`TauCeti.NumberTheory.HeckeRing.GL2.PairCoset`) names; the
double cosets met are the image of the finite type of pairs under that map, so no finiteness beyond
that of the two index types is needed. Its counting ingredient is
{name}`HeckeRing.GL2.card_pairs_pairCoset_rightCoset_eq_multiplicity` from the same file: each right
coset of a fixed $`D` is met by the same number of pairs, and that number is the multiplicity. The
bookkeeping is shared with the Hecke operators on modular symbols, which is why it is not here.

⚠ The ring homomorphism from $`\mathbb{T}` to {name}`Module.End` is still not built here, and the
remaining gap is wider than a change of notation. {name}`HeckeCosetModule.structureConstants`
weights $`D` by
$`\operatorname{multiplicity}(\Gamma_1, \Gamma_2, \Gamma_3, \delta_1, \delta_2, \delta_3)`, whereas
the sum below weights it by
$`\operatorname{multiplicity}(\Gamma_3, \Gamma_2, \Gamma_1, \delta_2^{-1}, \delta_1^{-1}, \delta_3^{-1})`
— the factors exchanged and all three arguments inverted, which is what the right-coset indexing of
a slash sum forces. *These are not equal*, and no symmetry of {name}`multiplicity` identifies them:
the two counts run over $`\Gamma / (\Gamma \cap g\Gamma'g^{-1})` and
$`\Gamma / (\Gamma \cap g^{-1}\Gamma'g)`, the two degrees of a double coset, and those differ in
general. Closing the gap needs an anti-involution rather than a rewriting of coefficients;
{module -checked}`TauCeti.NumberTheory.HeckeRing.GLn.TransposeAntiInvolution` supplies one at level
$`\operatorname{SL}_n(\mathbb{Z})`, and it is what makes the Hecke ring commutative there (Shimura's
Proposition 3.8).

## Main results

* {forward}`HeckeRing.GL2.heckeSlashSum_slash`: slashing a slash sum by $`x` multiplies each
  representative by $`x` on the right.
* {forward}`HeckeRing.GL2.heckeSlashSum_heckeSlashSum`: the composite of two slash sums, over the
  chosen representatives, with no hypothesis on $`f`.
* {forward}`HeckeRing.GL2.heckeSlashSum_heckeSlashSum_eq_sum_of_rightCosets`: *the multiplicativity
  of the slash sum*, over arbitrary representatives, for a $`\Gamma_1`-invariant $`f`.
* {forward}`HeckeRing.GL2.heckeSlashSum_heckeSlashSum_eq_heckeSlashSum`: the composite is the slash
  sum of a third double coset, when the product set is that coset and the pairs are in bijection
  with its right cosets.
* {forward}`HeckeRing.GL2.heckeSlashGamma1RingModularFormLinearMap_mul_single_single` and
  {forward}`HeckeRing.GL2.heckeSlashGamma1CuspRingLinearMap_mul_single_single`: the ring-level
  reading of those two — on basis elements $`\operatorname{single}(\mathbb{Z}, D_1, 1)` and
  $`\operatorname{single}(\mathbb{Z}, D_2, 1)` whose product set is the single double coset $`D_3`,
  and under the injectivity hypothesis hinj₃ and the multiplicity bound hmul (multiplicity
  $`\le 1`), the ring product maps to the composite of the operators in the opposite order, since
  {name}`Module.End` composes.
* {forward}`HeckeRing.GL2.heckeSlashSum_heckeSlashSum_eq_sum_nsmul`: *the multiplicity-weighted
  composite*,
  $`(f \mid [\Gamma_1 \delta_1 \Gamma_2]_k) \mid [\Gamma_2 \delta_2 \Gamma_3]_k = \sum_D m(D_1, D_2; D) \cdot (f \mid [\Gamma_1 \delta_3 \Gamma_3]_k)`,
  for a $`\Gamma_1`-invariant $`f`.
* {forward}`HeckeRing.GL2.heckeSlashGamma1ModularFormEnd_mul_of_doubleCoset_eq_mul` and
  {forward}`HeckeRing.GL2.heckeSlashGamma1CuspFormEnd_mul_of_doubleCoset_eq_mul`: the same criterion
  for the Hecke operators of level $`\Gamma_1(N)`, as an equation between endomorphisms.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4: (3.4.1) defines $`f \mid[\Gamma_1 \alpha \Gamma_2]_k`, and the displayed
  computation preceding Proposition 3.37 is the composite below.

## Provenance

{forward (full := HeckeRing.GL2.heckeSlashSum_heckeSlashSum_eq_sum_nsmul)}`heckeSlashSum_heckeSlashSum_eq_sum_nsmul`
and its fibre argument follow the corresponding result in the AINTLIB LeanModularForms project
(Chris Birkbeck, Apache-2.0), {url}`https://github.com/CBirkbeck/AINTLIB` @
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f],
[LeanModularForms/HeckeRIngs/GL2/HeckeActionGeneral.lean][HeckeActionGeneral]: the source's
composition-sum lemma and the source's fibre-sum lemma. That version is stated for a single Hecke
pair $`P` (so $`\Gamma_1 = \Gamma_2 = \Gamma_3`), indexed by _left_ cosets through the adjugate
anti-involution its Hecke-pair action supplies, and weighted by {name}`Finsupp.sum` over Hecke-ring
structure constants. The version here is at a general Hecke triple, right-coset indexed as
{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` is, needs no anti-involution or determinant
hypothesis, and takes its coefficient from {name}`DoubleCoset.multiplicity`.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[HeckeActionGeneral]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/HeckeActionGeneral.lean
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset
  HeckeRing.GLn

open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)} {Γ₁ Γ₂ Γ₃ : Subgroup (GL (Fin 2) ℚ)}

attribute [local instance] Fintype.ofFinite

section Chosen

variable (D : HeckeCoset Δ Γ₁ Γ₂) [Finite (DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹)]

/-- *Slashing a slash sum multiplies the representatives on the right.* No hypothesis on {lean}`f`
is needed: the slash action is additive in the function and
$`f \mid[k] (a x) = (f \mid[k] a) \mid[k] x`. -/
theorem heckeSlashSum_slash (f : ℍ → ℂ) (x : GL (Fin 2) ℚ) :
    heckeSlashSum k D f ∣[k] x = ∑ v, f ∣[k] (rightCosetRep D v * x) := by
  rw [heckeSlashSum_def, SlashAction.sum_slash]
  exact Finset.sum_congr rfl fun v _ ↦ (SlashAction.slash_mul k (rightCosetRep D v) x f).symm

end Chosen

section Composite

variable (D₁ : HeckeCoset Δ Γ₁ Γ₂) (D₂ : HeckeCoset Δ Γ₂ Γ₃)
  [Finite (DecompQuotient Γ₂ Γ₁ (D₁.out : GL (Fin 2) ℚ)⁻¹)]
  [Finite (DecompQuotient Γ₃ Γ₂ (D₂.out : GL (Fin 2) ℚ)⁻¹)]

/-- *The composite of two slash sums, over the representatives they are defined with.* The statement
holds for an arbitrary $`f : \mathbb{H} \to \mathbb{C}`; it is the choice-dependent form of the
identity, and {forward}`heckeSlashSum_heckeSlashSum_eq_sum_of_rightCosets` is the statement that
matters. -/
theorem heckeSlashSum_heckeSlashSum (f : ℍ → ℂ) :
    heckeSlashSum k D₂ (heckeSlashSum k D₁ f) =
      ∑ v, ∑ w, f ∣[k] (rightCosetRep D₁ v * rightCosetRep D₂ w) := by
  rw [heckeSlashSum_def k D₂, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ heckeSlashSum_slash k D₁ f (rightCosetRep D₂ w)

end Composite

section Free

variable (D₁ : HeckeCoset Δ Γ₁ Γ₂) (D₂ : HeckeCoset Δ Γ₂ Γ₃)
  [Finite (DecompQuotient Γ₂ Γ₁ (D₁.out : GL (Fin 2) ℚ)⁻¹)]
  [Finite (DecompQuotient Γ₃ Γ₂ (D₂.out : GL (Fin 2) ℚ)⁻¹)]
  {ι κ : Type*} (a : ι → GL (Fin 2) ℚ) (b : κ → GL (Fin 2) ℚ)
  (hcover₁ : doubleCoset (D₁.out : GL (Fin 2) ℚ) (Γ₁ : Set (GL (Fin 2) ℚ)) Γ₂ =
    ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set (GL (Fin 2) ℚ)))
  (hinj₁ : Function.Injective fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set (GL (Fin 2) ℚ)))
  (hcover₂ : doubleCoset (D₂.out : GL (Fin 2) ℚ) (Γ₂ : Set (GL (Fin 2) ℚ)) Γ₃ =
    ⋃ j, MulOpposite.op (b j) • (Γ₂ : Set (GL (Fin 2) ℚ)))
  (hinj₂ : Function.Injective fun j ↦ MulOpposite.op (b j) • (Γ₂ : Set (GL (Fin 2) ℚ)))

include hcover₁ hinj₁ hcover₂ hinj₂ in
/-- *The multiplicativity of the slash sum.* For a {lean}`Γ₁`-invariant {lean}`f`, and any families
$`(a_i)`, $`(b_j)` of representatives of the right cosets of $`\Gamma_1 \delta_1 \Gamma_2` and of
$`\Gamma_2 \delta_2 \Gamma_3`,

$`(f \mid[\Gamma_1 \delta_1 \Gamma_2]_k) \mid[\Gamma_2 \delta_2 \Gamma_3]_k = \sum_{i, j} f \mid[k] (a_i b_j)`.

This is the identity Shimura computes in §3.4 on the way to Proposition 3.37, and the engine the
ring homomorphism from the abstract Hecke ring is missing.

Invariance is used twice: once to evaluate the inner slash sum on the family $`(a_i)`, and once —
through {name}`heckeSlashSum_slash_invariant` — to know that the inner sum is {lean}`Γ₂`-invariant,
which is what lets the outer one be evaluated on $`(b_j)`. -/
theorem heckeSlashSum_heckeSlashSum_eq_sum_of_rightCosets [Fintype ι] [Fintype κ] (f : ℍ → ℂ)
    (hf : ∀ γ ∈ Γ₁, f ∣[k] γ = f) :
    heckeSlashSum k D₂ (heckeSlashSum k D₁ f) = ∑ i, ∑ j, f ∣[k] (a i * b j) := by
  rw [heckeSlashSum_eq_sum_of_rightCosets k D₂ b hcover₂ hinj₂ _
      (fun γ hγ ↦ heckeSlashSum_slash_invariant k D₁ f hf hγ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [heckeSlashSum_eq_sum_of_rightCosets k D₁ a hcover₁ hinj₁ f hf, SlashAction.sum_slash]
  exact Finset.sum_congr rfl fun i _ ↦ (SlashAction.slash_mul k (a i) (b j) f).symm

variable [Finite ι] [Finite κ] (D₃ : HeckeCoset Δ Γ₁ Γ₃)
  [Finite (DecompQuotient Γ₃ Γ₁ (D₃.out : GL (Fin 2) ℚ)⁻¹)]

include hcover₁ hinj₁ hcover₂ hinj₂ in
/-- *The composite is the operator of a single double coset*, when the product set
$`\Gamma_1 \delta_1 \Gamma_2 \cdot \Gamma_2 \delta_2 \Gamma_3` is that coset and the products
$`a_i b_j` meet each of its right cosets exactly once.

The two hypotheses are formally analogous to those of
{name}`HeckeCosetModule.mul_single_single_of_mulMap_eq`: {lean}`hD₃` says that the product set is
the single coset {lean}`D₃`, while {lean}`hinj₃` says that the products have no right-coset
collisions. {lean}`hinj₃` is left as the bare injectivity it is used as; the collision count it
rules out is identified with {name}`DoubleCoset.multiplicity` by
{name}`DoubleCoset.card_pairs_mem_rightCoset_eq_multiplicity`. The covering half of the hypothesis
{name}`heckeSlashSum_eq_sum_of_rightCosets` would otherwise need is automatic, by
{name}`doubleCoset_mul_doubleCoset_eq_iUnion_rightCosets`. -/
theorem heckeSlashSum_heckeSlashSum_eq_heckeSlashSum
    (hD₃ : doubleCoset (D₃.out : GL (Fin 2) ℚ) (Γ₁ : Set (GL (Fin 2) ℚ)) Γ₃ =
      doubleCoset (D₁.out : GL (Fin 2) ℚ) (Γ₁ : Set (GL (Fin 2) ℚ)) Γ₂ *
        doubleCoset (D₂.out : GL (Fin 2) ℚ) (Γ₂ : Set (GL (Fin 2) ℚ)) Γ₃)
    (hinj₃ : Function.Injective
      fun p : ι × κ ↦ MulOpposite.op (a p.1 * b p.2) • (Γ₁ : Set (GL (Fin 2) ℚ)))
    (f : ℍ → ℂ) (hf : ∀ γ ∈ Γ₁, f ∣[k] γ = f) :
    heckeSlashSum k D₂ (heckeSlashSum k D₁ f) = heckeSlashSum k D₃ f := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [heckeSlashSum_eq_sum_of_rightCosets k D₃ (fun p : ι × κ ↦ a p.1 * b p.2)
      (hD₃.trans (doubleCoset_mul_doubleCoset_eq_iUnion_rightCosets a b hcover₁ hcover₂))
      hinj₃ f hf,
    heckeSlashSum_heckeSlashSum_eq_sum_of_rightCosets k D₁ D₂ a b hcover₁ hinj₁ hcover₂ hinj₂ f hf,
    Fintype.sum_prod_type]

end Free

section Assembly

variable [IsHeckeTriple Δ Γ₁ Γ₂] [IsHeckeTriple Δ Γ₂ Γ₃]
  (D₁ : HeckeCoset Δ Γ₁ Γ₂) (D₂ : HeckeCoset Δ Γ₂ Γ₃)

open Classical in
/-- *The multiplicity-weighted composite*, and with it the general form of the composition law. For
a {lean}`Γ₁`-invariant {lean}`f`, the composite of the two slash sums is the sum, over the double
cosets met by the products $`a_v b_w`, of Shimura's multiplicity times the slash sum of that coset:

$`(f \mid [\Gamma_1 \delta_1 \Gamma_2]_k) \mid [\Gamma_2 \delta_2 \Gamma_3]_k = \sum_D m(D_1, D_2; D) \cdot (f \mid [\Gamma_1 \delta_3 \Gamma_3]_k)`.

{name}`heckeSlashSum_heckeSlashSum_eq_heckeSlashSum` is the special case where the products meet a
single double coset and meet each of its right cosets exactly once.

This is a composition formula for the slash action, not yet the Hecke-ring homomorphism. Its
coefficient is
$`\operatorname{multiplicity}(\Gamma_3, \Gamma_2, \Gamma_1, \delta_2^{-1}, \delta_1^{-1}, \delta_3^{-1})`,
with the factors exchanged and all three arguments inverted relative to
{name}`HeckeCosetModule.structureConstants`; as the module docstring records, the two are not equal,
and comparing them needs an anti-involution.

No finiteness is assumed beyond the two input Hecke triples. The double cosets met are the image of
a finite type under {name}`pairCoset`, and the finiteness of each output coset's own decomposition
quotient — which $`\operatorname{heckeSlashSum}(k, D, f)` sums over — comes from the composite
triple {lean}`IsHeckeTriple Δ Γ₁ Γ₃`, which {name}`IsHeckeTriple.trans` derives from the two given
ones. -/
theorem heckeSlashSum_heckeSlashSum_eq_sum_nsmul
    (f : ℍ → ℂ) (hf : ∀ γ ∈ Γ₁, f ∣[k] γ = f) :
    letI : IsHeckeTriple Δ Γ₁ Γ₃ := IsHeckeTriple.trans (H₂ := Γ₂)
    heckeSlashSum k D₂ (heckeSlashSum k D₁ f) =
      ∑ D ∈ Finset.univ.image (pairCoset D₁ D₂),
        DoubleCoset.multiplicity Γ₃ Γ₂ Γ₁ (D₂.out : GL (Fin 2) ℚ)⁻¹ (D₁.out : GL (Fin 2) ℚ)⁻¹
          (D.out : GL (Fin 2) ℚ)⁻¹ • heckeSlashSum k D f := by
  -- the same composite triple the statement derives; `IsHeckeTriple.trans` cannot be an
  -- instance, since `Γ₂` does not occur in `IsHeckeTriple Δ Γ₁ Γ₃`, so it is named at both
  -- points rather than found by synthesis
  let _ : IsHeckeTriple Δ Γ₁ Γ₃ := IsHeckeTriple.trans (H₂ := Γ₂)
  rw [heckeSlashSum_heckeSlashSum, ← Fintype.sum_prod_type',
    TauCeti.sum_eq_sum_image_fiber (pairCoset D₁ D₂)
      fun q ↦ f ∣[k] (rightCosetRep D₁ q.1 * rightCosetRep D₂ q.2)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  exact sum_slash_eq_nsmul_heckeSlashSum k D _ _ (fun i ↦ pairCoset_eq_iff.mp i.property)
    (fun _ hx ↦ card_pairs_pairCoset_rightCoset_eq_multiplicity hx) f hf

end Assembly

section Gamma1

variable {N : ℕ} [NeZero N]
  (D₁ D₂ D₃ : HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)))
  {ι κ : Type*} [Finite ι] [Finite κ] (a : ι → GL (Fin 2) ℚ) (b : κ → GL (Fin 2) ℚ)
  (hcover₁ : doubleCoset (D₁.out : GL (Fin 2) ℚ) ((Gamma1 N).map (mapGL ℚ) :
      Set (GL (Fin 2) ℚ)) ((Gamma1 N).map (mapGL ℚ)) =
    ⋃ i, MulOpposite.op (a i) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
  (hinj₁ : Function.Injective
    fun i ↦ MulOpposite.op (a i) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
  (hcover₂ : doubleCoset (D₂.out : GL (Fin 2) ℚ) ((Gamma1 N).map (mapGL ℚ) :
      Set (GL (Fin 2) ℚ)) ((Gamma1 N).map (mapGL ℚ)) =
    ⋃ j, MulOpposite.op (b j) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
  (hinj₂ : Function.Injective
    fun j ↦ MulOpposite.op (b j) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
  (hD₃ : doubleCoset (D₃.out : GL (Fin 2) ℚ) ((Gamma1 N).map (mapGL ℚ) :
      Set (GL (Fin 2) ℚ)) ((Gamma1 N).map (mapGL ℚ)) =
    doubleCoset (D₁.out : GL (Fin 2) ℚ) ((Gamma1 N).map (mapGL ℚ) :
        Set (GL (Fin 2) ℚ)) ((Gamma1 N).map (mapGL ℚ)) *
      doubleCoset (D₂.out : GL (Fin 2) ℚ) ((Gamma1 N).map (mapGL ℚ) :
        Set (GL (Fin 2) ℚ)) ((Gamma1 N).map (mapGL ℚ)))
  (hinj₃ : Function.Injective fun p : ι × κ ↦
    MulOpposite.op (a p.1 * b p.2) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))

include hcover₁ hinj₁ hcover₂ hinj₂ hD₃ hinj₃

/-- *The Hecke operators of level $`\Gamma_1(N)` multiply*, when the product set is the single
double coset {lean}`D₃` and the products of the chosen right-coset representatives have no
collisions.

{name}`Module.End` multiplies by composition, so {lean}`D₁` acts first on the right-hand side of the
underlying identity $`(f \mid D_1) \mid D_2 = f \mid D_3`; that is the order recorded here. -/
theorem heckeSlashGamma1ModularFormEnd_mul_of_doubleCoset_eq_mul :
    heckeSlashGamma1ModularFormEnd k D₂ * heckeSlashGamma1ModularFormEnd k D₁ =
      heckeSlashGamma1ModularFormEnd k D₃ := by
  ext f τ
  have hf : ∀ γ ∈ (Gamma1 N).map (mapGL ℚ), ⇑f ∣[k] γ = ⇑f := fun _ hγ ↦
    SlashInvariantFormClass.slash_eq_of_mem_map_mapGL f hγ
  have := heckeSlashSum_heckeSlashSum_eq_heckeSlashSum k D₁ D₂ a b hcover₁ hinj₁ hcover₂ hinj₂
    D₃ hD₃ hinj₃ ⇑f hf
  simpa [coe_heckeSlashGamma1ModularFormEnd] using congrFun this τ

/-- *The Hecke operators of level $`\Gamma_1(N)` multiply on cusp forms*, when the product set is
the single double coset {lean}`D₃` and the products of the chosen right-coset representatives have
no collisions. -/
theorem heckeSlashGamma1CuspFormEnd_mul_of_doubleCoset_eq_mul :
    heckeSlashGamma1CuspFormEnd k D₂ * heckeSlashGamma1CuspFormEnd k D₁ =
      heckeSlashGamma1CuspFormEnd k D₃ := by
  ext f τ
  have hf : ∀ γ ∈ (Gamma1 N).map (mapGL ℚ), ⇑f ∣[k] γ = ⇑f := fun _ hγ ↦
    SlashInvariantFormClass.slash_eq_of_mem_map_mapGL f hγ
  have := heckeSlashSum_heckeSlashSum_eq_heckeSlashSum k D₁ D₂ a b hcover₁ hinj₁ hcover₂ hinj₂
    D₃ hD₃ hinj₃ ⇑f hf
  simpa [coe_heckeSlashGamma1CuspFormEnd] using congrFun this τ

/-- *Anti-multiplicativity of the Hecke ring action on modular forms, on basis elements.* If the
product set of {lean}`D₁` and {lean}`D₂` is the single double coset {lean}`D₃` ({lean}`hD₃`), the
right cosets are met exactly once ({lean}`hinj₃`), and the multiplicity is at most one
({lean}`hmul`), then the image of
{lean}`HeckeCosetModule.single ℤ D₁ 1 * HeckeCosetModule.single ℤ D₂ 1` is the composite of the
images of $`\operatorname{single}(\mathbb{Z}, D_2, 1)` and
$`\operatorname{single}(\mathbb{Z}, D_1, 1)`, in that order. The modular-form half of the pair; see
{forward}`heckeSlashGamma1CuspRingLinearMap_mul_single_single` for cusp forms.

The two are parallel rather than one specialising the other: the operators are
{name}`Module.End` endomorphisms of {name}`ModularForm` and {name}`CuspForm` spaces
respectively, so neither equation transports to the other, and each is proved from its own
composition theorem. -/
theorem heckeSlashGamma1RingModularFormLinearMap_mul_single_single
    (hmul : multiplicity ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
      (D₁.rep : GL (Fin 2) ℚ) (D₂.rep : GL (Fin 2) ℚ) (D₃.rep : GL (Fin 2) ℚ) ≤ 1) :
    heckeSlashGamma1RingModularFormLinearMap k
        (HeckeCosetModule.single ℤ D₁ 1 * HeckeCosetModule.single ℤ D₂ 1) =
      heckeSlashGamma1RingModularFormLinearMap k (HeckeCosetModule.single ℤ D₂ 1) *
        heckeSlashGamma1RingModularFormLinearMap k (HeckeCosetModule.single ℤ D₁ 1) := by
  have hprod : HeckeCosetModule.single ℤ D₁ 1 * HeckeCosetModule.single ℤ D₂ 1
      = HeckeCosetModule.single ℤ D₃ 1 :=
    HeckeCosetModule.mul_single_single_of_mulMap_eq ℤ D₁ D₂ D₃
      (fun p ↦ (HeckeCoset.mulMap_eq_of_mul_subset_doubleCoset
        (by simpa only [HeckeCoset.rep_def] using hD₃.symm.subset) p).trans (HeckeCoset.mk_rep D₃))
      hmul
  rw [hprod, heckeSlashGamma1RingModularFormLinearMap_single,
    heckeSlashGamma1RingModularFormLinearMap_single,
    heckeSlashGamma1RingModularFormLinearMap_single, one_smul, one_smul, one_smul]
  exact (heckeSlashGamma1ModularFormEnd_mul_of_doubleCoset_eq_mul k D₁ D₂ D₃ a b
    hcover₁ hinj₁ hcover₂ hinj₂ hD₃ hinj₃).symm

/-- *Anti-multiplicativity of the Hecke ring action on cusp forms, on basis elements.* The
ring-level reading of {name}`heckeSlashGamma1CuspFormEnd_mul_of_doubleCoset_eq_mul`: under the
product-set hypothesis {lean}`hD₃`, the right-coset injectivity {lean}`hinj₃` and the multiplicity
bound hmul (multiplicity $`\le 1`), the image of
{lean}`HeckeCosetModule.single ℤ D₁ 1 * HeckeCosetModule.single ℤ D₂ 1` is the composite of the
images of $`\operatorname{single}(\mathbb{Z}, D_2, 1)` and
$`\operatorname{single}(\mathbb{Z}, D_1, 1)`, in that order.

{name}`Module.End` multiplies by composition and the slash acts on the right, so the basis element
{lean}`D₁` of the _left_ factor gives the operator applied _first_.

The multiplicity-weighted statement for products spreading over several double cosets is
{name}`heckeSlashSum_heckeSlashSum_eq_sum_nsmul`; turning it into a ring statement is blocked by the
mismatch of left and right multiplicities described in the module docstring. -/
theorem heckeSlashGamma1CuspRingLinearMap_mul_single_single
    (hmul : multiplicity ((Gamma1 N).map (mapGL ℚ))
      ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
      (D₁.rep : GL (Fin 2) ℚ) (D₂.rep : GL (Fin 2) ℚ) (D₃.rep : GL (Fin 2) ℚ) ≤ 1) :
    heckeSlashGamma1CuspRingLinearMap k
        (HeckeCosetModule.single ℤ D₁ 1 * HeckeCosetModule.single ℤ D₂ 1) =
      heckeSlashGamma1CuspRingLinearMap k (HeckeCosetModule.single ℤ D₂ 1) *
        heckeSlashGamma1CuspRingLinearMap k (HeckeCosetModule.single ℤ D₁ 1) := by
  have hprod : HeckeCosetModule.single ℤ D₁ 1 * HeckeCosetModule.single ℤ D₂ 1
      = HeckeCosetModule.single ℤ D₃ 1 :=
    HeckeCosetModule.mul_single_single_of_mulMap_eq ℤ D₁ D₂ D₃
      (fun p ↦ (HeckeCoset.mulMap_eq_of_mul_subset_doubleCoset
        (by simpa only [HeckeCoset.rep_def] using hD₃.symm.subset) p).trans (HeckeCoset.mk_rep D₃))
      hmul
  rw [hprod, heckeSlashGamma1CuspRingLinearMap_single,
    heckeSlashGamma1CuspRingLinearMap_single, heckeSlashGamma1CuspRingLinearMap_single,
    one_smul, one_smul, one_smul]
  exact (heckeSlashGamma1CuspFormEnd_mul_of_doubleCoset_eq_mul k D₁ D₂ D₃ a b
    hcover₁ hinj₁ hcover₂ hinj₂ hD₃ hinj₃).symm

end Gamma1

end HeckeRing.GL2

end
