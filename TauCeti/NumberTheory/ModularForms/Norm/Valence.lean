/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula
public import TauCeti.NumberTheory.ModularForms.Order.SubgroupOrbits
import scripts.DocRoles

set_option doc.verso true

/-!
# The valence formula at general level, transported along the norm map

For a finite-index subgroup $`\Gamma \le \mathrm{SL}(2, \mathbb{Z})`, the norm
$`\operatorname{Nm} f = \prod_{\gamma \in \mathrm{SL}(2, \mathbb{Z}) / \Gamma} f \mid_k \gamma`
(the norm {name}`ModularForm.norm` taken from $`\Gamma` to level one) of a weight-$`k` form on
$`\Gamma` is a level-one form of weight $`k \cdot [\mathrm{SL}(2, \mathbb{Z}) : \Gamma]`, and its
divisor is the $`\Gamma`-divisor of $`f` pushed forward.
This file carries out that push-forward on the *interior* of the upper half-plane and reads the
level-one valence formula back as the general-level one:

$$`\sum_{P \in \Gamma \backslash \mathbb{H}} \frac{2}{|\mathrm{Stab}_\Gamma P|} \operatorname{ord}_P f + \operatorname{ord}_\infty(\operatorname{Nm} f) = \frac{k \cdot [\mathrm{SL}(2, \mathbb{Z}) : \Gamma]}{12}.`

The bookkeeping is the orbit–stabiliser count already available in
{name}`TauCeti.card_fiber_orbitOfCosetTranslate_mul_cardStabilizerOnOrbit`: the cosets of
$`\Gamma` that translate a point $`p` into a given $`\Gamma`-orbit $`P` number
$`|\mathrm{Stab}_{\mathrm{SL}(2, \mathbb{Z})} p| / |\mathrm{Stab}_\Gamma P|`, and
$`|\mathrm{Stab}_{\mathrm{SL}(2, \mathbb{Z})} p| = 2 e_p` is twice the level-one elliptic order.
Dividing the count by $`e_p` therefore turns the level-one weight $`1 / e_p` into the
general-level weight $`2 / |\mathrm{Stab}_\Gamma P|`, uniformly in $`P`, with no case split on
the elliptic points.

The index is the *full* coset index $`[\mathrm{SL}(2, \mathbb{Z}) : \Gamma]`, not the projective
one, and correspondingly the weight is read on the matrix stabiliser rather than on the projective
order $`e_P`. That is the only choice under which both sides are correct in odd weight with
$`-I \notin \Gamma`, where the projective norm is not even well defined; the projective statement

$$`\sum_P \frac{1}{e_P} \operatorname{ord}_P f + \frac{|\{\pm I\} \cap \Gamma|}{2} \operatorname{ord}_\infty(\operatorname{Nm} f) = \frac{k \cdot [\mathrm{SL}(2, \mathbb{Z}) : \pm\Gamma]}{12}`

is obtained by multiplying this identity by $`|\{\pm I\} \cap \Gamma| / 2`. See
{forward}`TauCeti.ModularForm.weightedOrderOfVanishingOnSubgroupOrbit`.

## Main declarations

* {forward}`TauCeti.ModularForm.weightedOrderOfVanishingOnSubgroupOrbit`: the general-level
  weighted vanishing order $`2 \operatorname{ord}_P f / |\mathrm{Stab}_\Gamma P|`, with
  {forward}`TauCeti.ModularForm.weightedOrderOfVanishingOnOrbit_eq_two_mul_div` identifying the
  level-one weight $`\operatorname{ord}_P f / e_P` as the same expression.
* {forward}`TauCeti.ModularForm.weightedOrderOfVanishingOnOrbit_norm_eq_finsum_mem`: the local
  redistribution — the level-one weight of the norm at one $`\mathrm{SL}(2, \mathbb{Z})`-orbit is
  the sum of the general-level weights of $`f` over the $`\Gamma`-orbits inside it.
* {forward}`TauCeti.ModularForm.finsum_weightedOrderOfVanishingOnSubgroupOrbit_eq_finsum_norm`:
  the global form of the same statement, the two divisor sums being equal.
* {forward}`TauCeti.ModularForm.valence_formula_finiteIndex_norm`: *the norm-intermediate
  general-level valence formula*, with the cusp term still read at level one on the norm.
* {forward (full := TauCeti.ModularForm.twentyFour_mul_orderOfVanishingOnSubgroupOrbit_le_weight_mul_index_mul_cardStabilizer)}`twentyFour_mul_orderOfVanishingOnSubgroupOrbit_le_weight_mul_index_mul_cardStabilizer`
  and
  {forward (full := TauCeti.ModularForm.orderOfVanishingOnSubgroupOrbit_eq_zero_of_weight_mul_index_mul_cardStabilizer_lt_twentyFour)}`orderOfVanishingOnSubgroupOrbit_eq_zero_of_weight_mul_index_mul_cardStabilizer_lt_twentyFour`:
  the single-orbit consequences, bounding the mass at one orbit by the total.

## Implementation notes

The *cusp* half — distributing $`\operatorname{ord}_\infty(\operatorname{Nm} f)` over the cusps
of $`\Gamma`, each read in its width parameter — is carried out in
{module -checked}`TauCeti.NumberTheory.ModularForms.Norm.Cusps`, which combines it with the
identity below into the full general-level valence formula
{name (scope := "TauCeti.NumberTheory.ModularForms.Norm.Cusps")}`TauCeti.ModularForm.valence_formula_finiteIndex`.
The norm is decomposed orbitwise by
{name (scope := "TauCeti.NumberTheory.ModularForms.Norm.Cusps")}`TauCeti.ModularForm.slashInvariantForm_norm_apply_eq_prod_galoisProd`
and the resulting orders are summed in
{name (scope := "TauCeti.NumberTheory.ModularForms.Norm.Cusps")}`TauCeti.ModularForm.qExpansionOrderAtCusp_one_norm_eq_sum_orderAtCuspTranslationOrbit`

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §3.
* [AINTLIB, project LeanModularForms](https://github.com/CBirkbeck/AINTLIB) — the norm-map route to
  general level, used there for the finite-index Sturm bound (via its dimension formula for general
  congruence levels); the redistribution of the _exact_ level-one identity carried out here is new.
-/

public section

open UpperHalfPlane MulAction

open scoped ModularForm MatrixGroups Modular

namespace TauCeti

namespace ModularForm

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]

/-- *The weighted vanishing order of a form on a {lean}`Γ`-orbit*:
$`2 \cdot \operatorname{ord}_P f / |\operatorname{Stab}_{\Gamma} P|`, the summand of the valence
formula at general level.

The weight is written through the *matrix* stabiliser order, not through the projective one:
$`|\operatorname{Stab}_\Gamma(P)| = |Z(\operatorname{SL}(2, \mathbb{Z})) \cap \Gamma| \cdot e_P` by
{name}`TauCeti.card_stabilizer_eq_card_subgroupOf_mul_card_stabilizer_map`, so the weight is
$`1 / e_P` when $`-I \in \Gamma` and $`2 / e_P` when $`-I \notin \Gamma`. That is the right
normalisation for the norm map, whose weight is
$`k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \Gamma]` for the *full* coset index: both sides of the
general-level formula double when $`-I \notin \Gamma`, and dividing by $`2` there recovers the
projective statement
$`\sum_P (1 / e_P) \cdot \operatorname{ord}_P(f) + (|\{\pm I\} \cap \Gamma| / 2) \cdot \operatorname{ord}_\infty(\operatorname{Nm}(f)) = k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \pm\Gamma] / 12`.

At level one this is the same weight: {forward}`weightedOrderOfVanishingOnOrbit_eq_two_mul_div`
below. -/
noncomputable def weightedOrderOfVanishingOnSubgroupOrbit
    [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F)
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) : ℚ :=
  2 * (orderOfVanishingOnSubgroupOrbit f o : ℚ) / (cardStabilizerOnOrbit o : ℚ)

/-- The defining equation of {name}`weightedOrderOfVanishingOnSubgroupOrbit`. -/
lemma weightedOrderOfVanishingOnSubgroupOrbit_def
    [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F)
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) :
    weightedOrderOfVanishingOnSubgroupOrbit f o =
      2 * (orderOfVanishingOnSubgroupOrbit f o : ℚ) / (cardStabilizerOnOrbit o : ℚ) :=
  (rfl)

/-- Evaluating the weighted order on the orbit of {lean}`p` recovers twice the pointwise order
divided by the order of its stabiliser in {lean}`Γ`. -/
@[simp]
lemma weightedOrderOfVanishingOnSubgroupOrbit_mk
    [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F) (p : ℍ) :
    weightedOrderOfVanishingOnSubgroupOrbit f (Quotient.mk'' p) =
      2 * (orderOfVanishingAt ⇑f p : ℚ) /
        (Nat.card (stabilizer (Γ : Subgroup (GL (Fin 2) ℝ)) p) : ℚ) := by
  rw [weightedOrderOfVanishingOnSubgroupOrbit_def, orderOfVanishingOnSubgroupOrbit_mk,
    cardStabilizerOnOrbit_mk]

/-- Multiplying the weighted order by the stabiliser order recovers twice the plain vanishing
order. -/
lemma cardStabilizerOnOrbit_mul_weightedOrderOfVanishingOnSubgroupOrbit
    [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F)
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) :
    (cardStabilizerOnOrbit o : ℚ) * weightedOrderOfVanishingOnSubgroupOrbit f o =
      2 * (orderOfVanishingOnSubgroupOrbit f o : ℚ) := by
  rw [weightedOrderOfVanishingOnSubgroupOrbit_def]
  exact mul_div_cancel₀ _ (by exact_mod_cast cardStabilizerOnOrbit_ne_zero o)

/-- *The level-one weight is the same weight.* $`\operatorname{ord}_P f / e_P` is
$`2 \cdot \operatorname{ord}_P f` divided by the order of the matrix stabiliser, because $`-I` lies
in $`\operatorname{SL}(2, \mathbb{Z})` and fixes every point. This is what makes
{name}`weightedOrderOfVanishingOnSubgroupOrbit` the general-level form of
{name}`weightedOrderOfVanishingOnOrbit` rather than a second convention. -/
lemma weightedOrderOfVanishingOnOrbit_eq_two_mul_div [SlashInvariantFormClass F 𝒮ℒ k] (f : F)
    (q : orbitRel.Quotient SL(2, ℤ) ℍ) :
    weightedOrderOfVanishingOnOrbit f q =
      2 * (orderOfVanishingOnOrbit f q : ℚ) / (cardStabilizerOnOrbit q : ℚ) := by
  have he : (ModularGroup.ellipticOrder q : ℚ) ≠ 0 := by
    exact_mod_cast (ModularGroup.ellipticOrder_pos q).ne'
  rw [weightedOrderOfVanishingOnOrbit_def,
    ModularGroup.cardStabilizerOnOrbit_eq_two_mul_ellipticOrder]
  push_cast
  field_simp

/-- *One {lean}`Γ`-orbit's share of the level-one weight.* The summand of the level-one weighted
order at the $`\operatorname{SL}(2, \mathbb{Z})`-orbit of {lean}`p` — the number of cosets
translating {lean}`p` into the {lean}`Γ`-orbit {lean}`o`, times the order there, scaled by the
level-one elliptic order — is the general-level weighted order at {lean}`o`, and vanishes off the
fibre. -/
private lemma card_fiber_smul_orderOfVanishingOnSubgroupOrbit_mul_ellipticOrder_inv_eq_indicator
    [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F) (p : ℍ)
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) :
    ((Nat.card {q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ //
          orbitOfCosetTranslate p q = o} • orderOfVanishingOnSubgroupOrbit f o : ℤ) : ℚ) *
        (ModularGroup.ellipticOrder (Quotient.mk'' p : orbitRel.Quotient SL(2, ℤ) ℍ) : ℚ)⁻¹ =
      Set.indicator (slOrbitOfSubgroupOrbit (Γ := Γ) ⁻¹'
          {(Quotient.mk'' p : orbitRel.Quotient SL(2, ℤ) ℍ)})
        (weightedOrderOfVanishingOnSubgroupOrbit f) o := by
  have he : (ModularGroup.ellipticOrder
      (Quotient.mk'' p : orbitRel.Quotient SL(2, ℤ) ℍ) : ℚ) ≠ 0 := by
    exact_mod_cast (ModularGroup.ellipticOrder_pos _).ne'
  by_cases ho : slOrbitOfSubgroupOrbit o = (Quotient.mk'' p : orbitRel.Quotient SL(2, ℤ) ℍ)
  · rw [Set.indicator_of_mem (by simpa using ho), weightedOrderOfVanishingOnSubgroupOrbit_def]
    have hprod := card_fiber_orbitOfCosetTranslate_mul_cardStabilizerOnOrbit_eq p ho
    have hc : (cardStabilizerOnOrbit o : ℚ) ≠ 0 := by
      exact_mod_cast cardStabilizerOnOrbit_ne_zero o
    have hprod' : (Nat.card {q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ //
        orbitOfCosetTranslate p q = o} : ℚ) * (cardStabilizerOnOrbit o : ℚ) =
        2 * (ModularGroup.ellipticOrder
          (Quotient.mk'' p : orbitRel.Quotient SL(2, ℤ) ℍ) : ℚ) := by
      exact_mod_cast congrArg (fun n : ℕ ↦ (n : ℚ)) hprod
    rw [nsmul_eq_mul]
    push_cast
    field_simp
    linear_combination (orderOfVanishingOnSubgroupOrbit f o : ℚ) * hprod'
  · rw [Set.indicator_of_notMem (by simpa using ho),
      card_fiber_orbitOfCosetTranslate_eq_zero p ho]
    simp

/-- *The level-one weight at a point redistributes over the {lean}`Γ`-orbits above it.* The weighted
vanishing order of the norm at the $`\operatorname{SL}(2, \mathbb{Z})`-orbit of $`p` is the sum of
the general-level weighted orders of {lean}`f` over the {lean}`Γ`-orbits inside that orbit.

This is the local form of the general-level valence formula: each coset of {lean}`Γ` in
$`\operatorname{SL}(2, \mathbb{Z})` contributes one factor to the norm, the cosets landing in one
{lean}`Γ`-orbit are counted by the orbit-stabiliser identity, and the stabiliser weight is exactly
what converts that count into the weight $`2 / |\operatorname{Stab}_{\Gamma} P|`. -/
lemma weightedOrderOfVanishingOnOrbit_norm_eq_finsum_mem
    [(Γ : Subgroup (GL (Fin 2) ℝ)).IsFiniteRelIndex 𝒮ℒ]
    [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (P : orbitRel.Quotient SL(2, ℤ) ℍ) :
    weightedOrderOfVanishingOnOrbit (_root_.ModularForm.norm 𝒮ℒ f) P =
      ∑ᶠ o ∈ slOrbitOfSubgroupOrbit (Γ := Γ) ⁻¹' {P},
        weightedOrderOfVanishingOnSubgroupOrbit f o := by
  induction P using Quotient.inductionOn with
  | h p =>
    have hcast : ((∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
          Nat.card {q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ //
            orbitOfCosetTranslate p q = o} • orderOfVanishingOnSubgroupOrbit f o : ℤ) : ℚ) =
        ∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
          ((Nat.card {q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ //
            orbitOfCosetTranslate p q = o} • orderOfVanishingOnSubgroupOrbit f o : ℤ) : ℚ) :=
      AddMonoidHom.map_finsum_of_injective (Int.castAddHom ℚ) Int.cast_injective _
    rw [weightedOrderOfVanishingOnOrbit_mk, orderOfVanishingAt_norm_eq_finsum_orbit f hf p,
      finsum_mem_def, div_eq_mul_inv, hcast, finsum_mul]
    exact finsum_congr
      (card_fiber_smul_orderOfVanishingOnSubgroupOrbit_mul_ellipticOrder_inv_eq_indicator f p)

/-- The general-level weighted order is nonnegative: a modular form is holomorphic and the
weight is positive. -/
lemma weightedOrderOfVanishingOnSubgroupOrbit_nonneg
    [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F)
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) :
    0 ≤ weightedOrderOfVanishingOnSubgroupOrbit f o := by
  rw [weightedOrderOfVanishingOnSubgroupOrbit_def]
  refine div_nonneg ?_ (by positivity)
  have := orderOfVanishingOnSubgroupOrbit_nonneg f o
  positivity

/-- Only finitely many {lean}`Γ`-orbits carry nonzero weighted order: the weight cannot create
support where the order has none. -/
lemma hasFiniteSupport_weightedOrderOfVanishingOnSubgroupOrbit [Γ.FiniteIndex]
    [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F) :
    Function.HasFiniteSupport (weightedOrderOfVanishingOnSubgroupOrbit (Γ := Γ) (k := k) f) := by
  refine (hasFiniteSupport_orderOfVanishingOnSubgroupOrbit f).subset fun o ho ↦ ?_
  simp only [Function.mem_support, ne_eq] at ho ⊢
  exact fun h0 ↦ ho (by rw [weightedOrderOfVanishingOnSubgroupOrbit_def, h0]; simp)

/-- *The interior mass of the norm, redistributed over the {lean}`Γ`-orbits.* The level-one weighted
divisor sum of {lean}`ModularForm.norm 𝒮ℒ f` is the general-level weighted divisor sum of {lean}`f`.

Each $`\operatorname{SL}(2, \mathbb{Z})`-orbit splits into finitely many {lean}`Γ`-orbits, and
{name}`weightedOrderOfVanishingOnOrbit_norm_eq_finsum_mem` evaluates the level-one weight at that
orbit as the sum of the general-level weights over the pieces. -/
theorem finsum_weightedOrderOfVanishingOnSubgroupOrbit_eq_finsum_norm [Γ.FiniteIndex]
    [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
        weightedOrderOfVanishingOnSubgroupOrbit f o) =
      ∑ᶠ P : orbitRel.Quotient SL(2, ℤ) ℍ,
        weightedOrderOfVanishingOnOrbit (_root_.ModularForm.norm 𝒮ℒ f) P := by
  have hsupp : (Function.support
      (weightedOrderOfVanishingOnSubgroupOrbit (Γ := Γ) (k := k) f)).Finite :=
    hasFiniteSupport_weightedOrderOfVanishingOnSubgroupOrbit f
  set I := slOrbitOfSubgroupOrbit (Γ := Γ) ''
    Function.support (weightedOrderOfVanishingOnSubgroupOrbit (Γ := Γ) (k := k) f) with hIdef
  -- the orbits carrying mass are covered by the fibres above their own image
  have hrestrict : (∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
        weightedOrderOfVanishingOnSubgroupOrbit f o) =
      ∑ᶠ o ∈ ⋃ P ∈ I, slOrbitOfSubgroupOrbit (Γ := Γ) ⁻¹' {P},
        weightedOrderOfVanishingOnSubgroupOrbit f o := by
    rw [finsum_mem_def, hIdef, Set.biUnion_preimage_singleton,
      Set.indicator_eq_self.mpr (Set.subset_preimage_image _ _)]
  rw [hrestrict,
    finsum_mem_biUnion (Set.pairwiseDisjoint_fiber (slOrbitOfSubgroupOrbit (Γ := Γ)) I)
      (hsupp.image _)
      fun P _ ↦ finite_preimage_slOrbitOfSubgroupOrbit P,
    finsum_mem_congr rfl fun P _ ↦
      (weightedOrderOfVanishingOnOrbit_norm_eq_finsum_mem f hf P).symm, finsum_mem_def]
  -- and every `SL(2, ℤ)`-orbit carrying mass in the norm is one of them
  refine congrArg finsum (Set.indicator_eq_self.mpr fun P hP ↦ ?_)
  rw [Function.mem_support, weightedOrderOfVanishingOnOrbit_norm_eq_finsum_mem f hf P] at hP
  by_contra hPI
  refine hP (finsum_mem_of_eqOn_zero fun o ho ↦ ?_)
  by_contra hne
  exact hPI ⟨o, hne, by simpa using ho⟩

/-- *The valence formula at general level, interior part.* For a nonzero weight-{lean}`k` modular
form on a finite-index subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, the weighted divisor
sum over $`\Gamma \backslash \mathbb{H}`, together with the cusp order of the level-one norm, is
$`k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \Gamma] / 12`.

$`\sum_{P \in \Gamma \backslash \mathbb{H}} (2 / |\operatorname{Stab}_\Gamma(P)|) \cdot \operatorname{ord}_P(f) + \operatorname{ord}_\infty(\operatorname{Nm}(f)) = k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \Gamma] / 12`.

This is {name}`valence_formula_weighted` transported along the norm map: the interior mass is
already indexed by the {lean}`Γ`-orbits, weighted as the level-one $`1 / e_P` up to the factor
$`|\operatorname{Stab}_\Gamma(P)| = |\{\pm I\} \cap \Gamma| \cdot e_P` (see
{name}`weightedOrderOfVanishingOnSubgroupOrbit`), and the index is the *full* coset index, as it
must be for odd weight with $`-I \notin \Gamma`.

The cusp term is still read at level one, on the norm. Distributing it over the cusps of {lean}`Γ`,
each weighted by its width, is the remaining step of the general-level formula; the norm's
$`q`-expansion order at $`\infty` is decomposed in
{name (scope := "TauCeti.NumberTheory.ModularForms.Norm.Trace")}`TauCeti.ModularForm.qExpansion_one_norm_order_eq`.
-/
theorem valence_formula_finiteIndex_norm [Γ.FiniteIndex]
    [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
          weightedOrderOfVanishingOnSubgroupOrbit f o) +
        (qExpansionOrderAtCusp 1 ⇑(_root_.ModularForm.norm 𝒮ℒ f) : ℚ) =
      (k : ℚ) * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) / 12 := by
  have hf' : (⇑(_root_.ModularForm.norm 𝒮ℒ f) : ℍ → ℂ) ≠ 0 := fun h0 ↦
    _root_.ModularForm.norm_ne_zero 𝒮ℒ hf (by ext τ; simpa using congrFun h0 τ)
  rw [finsum_weightedOrderOfVanishingOnSubgroupOrbit_eq_finsum_norm f hf,
    valence_formula_weighted _ hf']
  push_cast
  ring

/-! # Consequences for a single orbit -/

/-- *The mass at one orbit is bounded by the total mass.* Every other term of the general-level
valence formula is nonnegative, so
$`24 \cdot \operatorname{ord}_P f \le k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \Gamma] \cdot |\operatorname{Stab}_{\Gamma} P|`
for a nonzero form — the general-level counterpart of
{name}`TauCeti.ModularForm.twelve_mul_orderOfVanishingOnOrbit_le_weight_mul_ellipticOrder`, with the
$`24` in place of $`12` because the weight is read on the matrix stabiliser. -/
theorem twentyFour_mul_orderOfVanishingOnSubgroupOrbit_le_weight_mul_index_mul_cardStabilizer
    [Γ.FiniteIndex]
    [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) :
    24 * orderOfVanishingOnSubgroupOrbit f o ≤
      k * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) *
        cardStabilizerOnOrbit o := by
  have hc : (0 : ℚ) < (cardStabilizerOnOrbit o : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (cardStabilizerOnOrbit_ne_zero o)
  have hsingle := single_le_finsum o (hasFiniteSupport_weightedOrderOfVanishingOnSubgroupOrbit f)
    (weightedOrderOfVanishingOnSubgroupOrbit_nonneg f)
  have hcusp : (0 : ℚ) ≤ (qExpansionOrderAtCusp 1 ⇑(_root_.ModularForm.norm 𝒮ℒ f) : ℚ) := by
    exact_mod_cast qExpansionOrderAtCusp_nonneg 1 ⇑(_root_.ModularForm.norm 𝒮ℒ f)
  have htotal := valence_formula_finiteIndex_norm f hf
  have hle : weightedOrderOfVanishingOnSubgroupOrbit f o ≤
      (k : ℚ) * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) / 12 := by linarith
  rw [weightedOrderOfVanishingOnSubgroupOrbit_def, div_le_iff₀ hc] at hle
  have hq : (24 : ℚ) * (orderOfVanishingOnSubgroupOrbit f o : ℚ) ≤
      (k : ℚ) * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) *
        (cardStabilizerOnOrbit o : ℚ) := by linarith
  exact_mod_cast hq

/-- *A small enough weighted degree forces vanishing order zero at an orbit.* If {lean}`f` is
nonzero this says that {lean}`f` does not vanish there; the statement also covers the zero form,
whose vanishing order is zero by convention. -/
theorem
    orderOfVanishingOnSubgroupOrbit_eq_zero_of_weight_mul_index_mul_cardStabilizer_lt_twentyFour
    [Γ.FiniteIndex]
    [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F)
    {o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ}
    (hk : k * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) *
      cardStabilizerOnOrbit o < 24) :
    orderOfVanishingOnSubgroupOrbit f o = 0 := by
  rcases eq_or_ne (⇑f : ℍ → ℂ) 0 with hf | hf
  · induction o using Quotient.inductionOn with
    | _ p => simp [hf]
  · have hbound :=
      twentyFour_mul_orderOfVanishingOnSubgroupOrbit_le_weight_mul_index_mul_cardStabilizer
        f hf o
    have := orderOfVanishingOnSubgroupOrbit_nonneg f o
    omega

end ModularForm

end TauCeti

end
