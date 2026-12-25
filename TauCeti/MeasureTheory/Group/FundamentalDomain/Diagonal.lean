/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals over the orbit space of a diagonal action

Let a group $`\Lambda` act on measure spaces $`(X, \nu)` and $`(Y, \mu)`, both s-finite, and
diagonally on $`X \times Y`. Mathlib's quotient measure on an orbit space $`\Lambda \backslash Z`
for a measure $`m` on $`Z` is a measure $`m'` with $`m' = \pi_* (m|_s)` for every fundamental domain
$`s` ({name}`MeasureTheory.QuotientMeasureEqMeasurePreimage` for $`m` and $`m'`, $`\pi` the quotient
map). If $`s` is a fundamental domain in $`Y`, then $`X \times s` is one in $`X \times Y`, so an
integral over $`\Lambda \backslash (X \times Y)` is an integral over $`X \times s`; by Fubini's
theorem it is the integral over $`\Lambda \backslash Y` of the integral over $`X` of the fibres:
$`\int_{\Lambda \backslash (X \times Y)} F = \int_{\Lambda \backslash Y} \int_X F(x, y) \, d\nu(x) \, dy`,
and in the same way, when $`\Lambda` has a fundamental domain in $`X`,
$`\int_{\Lambda \backslash (X \times Y)} F = \int_{\Lambda \backslash X} \int_Y F(x, y) \, d\mu(y) \, dx`.
These identities take the quotient measures as hypotheses (a quotient measure need not exist: the
images of the restrictions to two fundamental domains can differ) and the inner integral as a
function on the orbit space. Both are supplied by invariance: for a countable $`\Lambda` acting
measurably and measures invariant under $`\Lambda` the images agree
({name}`MeasureTheory.IsFundamentalDomain.quotientMeasure_eq`), and the fibre integral over a factor
with an invariant measure is constant on orbits ({forward}`MeasureTheory.integral_mk_smul_snd`,
{forward}`MeasureTheory.integral_mk_smul_fst`). For a subgroup $`\Lambda` of a second countable
locally compact Hausdorff group $`R`, discrete in $`R` and mapped injectively onto a discrete
subgroup of a second such group $`G`, both fundamental domains exist, and the quotient can be moved
from $`G` to $`R`:
$`\int_{\Lambda \backslash G} \int_R F(s, x) \, d\nu(s) \, dx = \int_{\Lambda \backslash (R \times G)} F = \int_{\Lambda \backslash R} \int_G F(s, x) \, d\mu(x) \, ds`;
for measures invariant under $`\Lambda`, such as left Haar measures, the two inner integrals descend
to the orbit spaces. This covers a continuous injective homomorphism $`\iota` from $`R` to $`G` and
a subgroup $`\Lambda` of $`R` with $`\iota(\Lambda)` discrete in $`G`: then $`\Lambda` is discrete
in $`R` ({name}`DiscreteTopology.of_continuous_injective`), and $`\Lambda` acts on $`G` through
$`\iota` composed with {name}`Subgroup.subtype` of $`\Lambda`.

The same identity for integrals over orbit spaces computed by orbit cutoffs, with $`R` a subgroup of
$`G` and left invariant measures, is
{name (scope := "TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete")}`MeasureTheory.integral_cutoff_swap`;
for a discrete subgroup the two kinds of integral agree by
{name (scope := "TauCeti.MeasureTheory.Group.OrbitCutoff.QuotientMeasure")}`MeasureTheory.IsOrbitCutoff.measurePreserving_quotient_mk`.

The integrands are functions on the orbit spaces, so they are invariant by construction: $`F` is a
function on $`\Lambda \backslash (X \times Y)`, and the fibre integral
$`y \mapsto \int_X F(\pi(x, y)) \, d\nu(x)` is given as a function $`G` on $`\Lambda \backslash Y`
through its composite $`G \circ \pi`.

## Main results

* {forward}`MeasureTheory.integral_quotient_snd_eq_integral_quotient_prod`: for a fundamental domain
  of $`\Lambda` in $`Y`,
  $`\int_{\Lambda \backslash Y} \int_X F(x, y) \, d\nu(x) \, dy = \int_{\Lambda \backslash (X \times Y)} F`,
  with the inner integral integrable over $`\Lambda \backslash Y`, for every strongly measurable
  $`F` integrable over $`\Lambda \backslash (X \times Y)`.
* {forward}`MeasureTheory.integral_quotient_fst_eq_integral_quotient_prod`: the same with the roles
  of the factors exchanged.
* {forward}`MeasureTheory.integral_mk_smul_snd`, {forward}`MeasureTheory.integral_mk_smul_fst`: for
  an invariant measure on one factor, the fibre integral over that factor is constant on orbits.
* {forward}`Subgroup.integral_quotient_snd_eq_integral_quotient_fst`: moving the quotient from one
  factor to the other, for a subgroup $`\Lambda` of $`R` acting on $`G` through an injective
  homomorphism with discrete image, given the inner integrals as functions on the orbit spaces.
* {forward}`Subgroup.exists_integral_quotient_snd_eq_integral_quotient_fst`: the same for measures
  invariant under $`\Lambda`, with the descent of the inner integrals proved.
-/

public section

open MeasureTheory Measure MulAction Set

namespace MeasureTheory

section Invariance

variable {Λ X Y E : Type*} [Group Λ] [MulAction Λ X] [MulAction Λ Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (F : orbitRel.Quotient Λ (X × Y) → E)

/-- For a measure {lean}`ν` on {lean}`X` invariant under {lean}`Λ` and {lean}`F` on
$`\Lambda \backslash (X \times Y)` (diagonal action), the fibre integral
$`\int_X F(\Lambda (x, y)) \, d\nu(x)` is constant on the orbits of {lean}`Λ` in {lean}`Y`. -/
theorem integral_mk_smul_snd [MeasurableSpace X] [MeasurableConstSMul Λ X] {ν : Measure X}
    [SMulInvariantMeasure Λ X ν] (l : Λ) (y : Y) :
    ∫ x, F (Quotient.mk _ (x, l • y)) ∂ν = ∫ x, F (Quotient.mk _ (x, y)) ∂ν := by
  rw [← integral_smul_eq_self (fun x ↦ F (Quotient.mk _ (x, l • y))) (g := l)]
  -- `(l • x, l • y)` and `(x, y)` lie in one orbit of the diagonal action
  exact integral_congr_ae (.of_forall fun x ↦ congrArg F (Quotient.sound ⟨l, rfl⟩))

/-- For a measure {lean}`μ` on {lean}`Y` invariant under {lean}`Λ` and {lean}`F` on
$`\Lambda \backslash (X \times Y)` (diagonal action), the fibre integral
$`\int_Y F(\Lambda (x, y)) \, d\mu(y)` is constant on the orbits of {lean}`Λ` in {lean}`X`. -/
theorem integral_mk_smul_fst [MeasurableSpace Y] [MeasurableConstSMul Λ Y] {μ : Measure Y}
    [SMulInvariantMeasure Λ Y μ] (l : Λ) (x : X) :
    ∫ y, F (Quotient.mk _ (l • x, y)) ∂μ = ∫ y, F (Quotient.mk _ (x, y)) ∂μ := by
  rw [← integral_smul_eq_self (fun y ↦ F (Quotient.mk _ (l • x, y))) (g := l)]
  -- `(l • x, l • y)` and `(x, y)` lie in one orbit of the diagonal action
  exact integral_congr_ae (.of_forall fun y ↦ congrArg F (Quotient.sound ⟨l, rfl⟩))

end Invariance

variable {Λ X Y E : Type*} [Group Λ] [MulAction Λ X] [MulAction Λ Y] [MeasurableSpace X]
  [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y} [SFinite ν] [SFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : Measure (orbitRel.Quotient Λ (X × Y)))
  [QuotientMeasureEqMeasurePreimage (ν.prod μ) ρ] {F : orbitRel.Quotient Λ (X × Y) → E}

/-- *Integrating out the first factor over an orbit space.* Let {lean}`Λ` act on s-finite measure
spaces $`(X, \nu)` and $`(Y, \mu)`, with a fundamental domain in {lean}`Y`, and let {lean}`ρ`,
{lean}`μ'` be the quotient measures on $`\Lambda \backslash (X \times Y)` (diagonal action) and on
$`\Lambda \backslash Y`. For {lean}`F` on $`\Lambda \backslash (X \times Y)` strongly measurable and
{lean}`ρ`-integrable, the function {lean}`G` on $`\Lambda \backslash Y` with
$`G(\Lambda y) = \int_X F(\Lambda (x, y)) \, d\nu(x)` is {lean}`μ'`-integrable and
$`\int G \, d\mu' = \int F \, d\rho`. -/
theorem integral_quotient_snd_eq_integral_quotient_prod [HasFundamentalDomain Λ Y μ]
    (μ' : Measure (orbitRel.Quotient Λ Y)) [QuotientMeasureEqMeasurePreimage μ μ']
    (hF : StronglyMeasurable F) (hFi : Integrable F ρ) {G : orbitRel.Quotient Λ Y → E}
    (hG : ∀ y, G (Quotient.mk _ y) = ∫ x, F (Quotient.mk _ (x, y)) ∂ν) :
    Integrable G μ' ∧ ∫ y, G y ∂μ' = ∫ p, F p ∂ρ := by
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Λ) (α := Y) (ν := μ)
  -- `X × s` is a fundamental domain of the diagonal action, and `ρ` is the image of `ν × μ|_s`
  have hs' : IsFundamentalDomain Λ (Prod.snd ⁻¹' s) (ν.prod μ) :=
    hs.preimage_of_equiv (quasiMeasurePreserving_snd (μ := ν)) Function.bijective_id
      fun l p ↦ Prod.smul_snd l p
  have hπ := hs'.measurePreserving_quotient_mk ρ
  rw [← univ_prod, ← prod_restrict, restrict_univ] at hπ
  have hπY := hs.measurePreserving_quotient_mk μ'
  have hFπ := (hπ.integrable_comp hFi.1).2 hFi
  have hGπ : G ∘ Quotient.mk'' = fun y ↦ ∫ x, F (Quotient.mk _ (x, y)) ∂ν := funext hG
  have hGm : StronglyMeasurable G := stronglyMeasurable_from_quotient.2 <| hGπ ▸
    (hF.comp_measurable measurable_quotient_mk'').integral_prod_left'
  refine ⟨(hπY.integrable_comp hGm.aestronglyMeasurable).1 (hGπ ▸ hFπ.integral_prod_right), ?_⟩
  rw [← hπY.map_eq, ← hπ.map_eq, integral_map hπY.measurable.aemeasurable hGm.aestronglyMeasurable,
    integral_map hπ.measurable.aemeasurable hF.aestronglyMeasurable]
  simp only [hG]
  exact (integral_prod_symm _ hFπ).symm

/-- *Integrating out the second factor over an orbit space.* Let {lean}`Λ` act on s-finite measure
spaces $`(X, \nu)` and $`(Y, \mu)`, with a fundamental domain in {lean}`X`, and let {lean}`ρ`,
{lean}`ν'` be the quotient measures on $`\Lambda \backslash (X \times Y)` (diagonal action) and on
$`\Lambda \backslash X`. For {lean}`F` on $`\Lambda \backslash (X \times Y)` strongly measurable and
{lean}`ρ`-integrable, the function {lean}`G` on $`\Lambda \backslash X` with
$`G(\Lambda x) = \int_Y F(\Lambda (x, y)) \, d\mu(y)` is {lean}`ν'`-integrable and
$`\int G \, d\nu' = \int F \, d\rho`. -/
theorem integral_quotient_fst_eq_integral_quotient_prod [HasFundamentalDomain Λ X ν]
    (ν' : Measure (orbitRel.Quotient Λ X)) [QuotientMeasureEqMeasurePreimage ν ν']
    (hF : StronglyMeasurable F) (hFi : Integrable F ρ) {G : orbitRel.Quotient Λ X → E}
    (hG : ∀ x, G (Quotient.mk _ x) = ∫ y, F (Quotient.mk _ (x, y)) ∂μ) :
    Integrable G ν' ∧ ∫ x, G x ∂ν' = ∫ p, F p ∂ρ := by
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Λ) (α := X) (ν := ν)
  -- `s × Y` is a fundamental domain of the diagonal action, and `ρ` is the image of `ν|_s × μ`
  have hs' : IsFundamentalDomain Λ (Prod.fst ⁻¹' s) (ν.prod μ) :=
    hs.preimage_of_equiv (quasiMeasurePreserving_fst (ν := μ)) Function.bijective_id
      fun l p ↦ Prod.smul_fst l p
  have hπ := hs'.measurePreserving_quotient_mk ρ
  rw [← prod_univ, ← prod_restrict, restrict_univ] at hπ
  have hπX := hs.measurePreserving_quotient_mk ν'
  have hFπ := (hπ.integrable_comp hFi.1).2 hFi
  have hGπ : G ∘ Quotient.mk'' = fun x ↦ ∫ y, F (Quotient.mk _ (x, y)) ∂μ := funext hG
  have hGm : StronglyMeasurable G := stronglyMeasurable_from_quotient.2 <| hGπ ▸
    (hF.comp_measurable measurable_quotient_mk'').integral_prod_right'
  refine ⟨(hπX.integrable_comp hGm.aestronglyMeasurable).1 (hGπ ▸ hFπ.integral_prod_left), ?_⟩
  rw [← hπX.map_eq, ← hπ.map_eq, integral_map hπX.measurable.aemeasurable hGm.aestronglyMeasurable,
    integral_map hπ.measurable.aemeasurable hF.aestronglyMeasurable]
  simp only [hG]
  exact (integral_prod _ hFπ).symm

end MeasureTheory

namespace Subgroup

variable {R G E : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R] [MeasurableSpace R]
  [OpensMeasurableSpace R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [OpensMeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *Moving the quotient.* Let {lean}`R`, {lean}`G` be second countable locally compact Hausdorff
groups with s-finite measures {lean}`ν`, {lean}`μ`, and let {lean}`Λ` be a discrete subgroup of
{lean}`R` acting on {lean}`G` by $`l \cdot x = j(l) \cdot x` through an injective homomorphism
{lean}`j : Λ →* G` with discrete image. Let {lean}`ν'`, {lean}`μ'`, {lean}`ρ` be the quotient
measures on $`\Lambda \backslash R`, $`\Lambda \backslash G` and $`\Lambda \backslash (R \times G)`
(diagonal action). For {lean}`F` on $`\Lambda \backslash (R \times G)` strongly measurable and
{lean}`ρ`-integrable, let {lean}`Fg` on $`\Lambda \backslash G` and {lean}`Fr` on
$`\Lambda \backslash R` be given by $`\mathit{Fg}(\Lambda x) = \int_R F(\Lambda (s, x)) \, d\nu(s)`
and $`\mathit{Fr}(\Lambda s) = \int_G F(\Lambda (s, x)) \, d\mu(x)`. Then
$`\int \mathit{Fg} \, d\mu' = \int F \, d\rho = \int \mathit{Fr} \, d\nu'`. -/
theorem integral_quotient_snd_eq_integral_quotient_fst (Λ : Subgroup R) [DiscreteTopology Λ]
    [MulAction Λ G] (j : Λ →* G) (hj : Function.Injective j) [DiscreteTopology j.range]
    (h_smul : ∀ (l : Λ) (x : G), l • x = j l * x) {ν : Measure R} [SFinite ν] {μ : Measure G}
    [SFinite μ] (ν' : Measure (orbitRel.Quotient Λ R)) [QuotientMeasureEqMeasurePreimage ν ν']
    (μ' : Measure (orbitRel.Quotient Λ G)) [QuotientMeasureEqMeasurePreimage μ μ']
    (ρ : Measure (orbitRel.Quotient Λ (R × G))) [QuotientMeasureEqMeasurePreimage (ν.prod μ) ρ]
    {F : orbitRel.Quotient Λ (R × G) → E} (hF : StronglyMeasurable F) (hFi : Integrable F ρ)
    {Fg : orbitRel.Quotient Λ G → E}
    (hFg : ∀ x, Fg (Quotient.mk _ x) = ∫ s, F (Quotient.mk _ (s, x)) ∂ν)
    {Fr : orbitRel.Quotient Λ R → E}
    (hFr : ∀ s, Fr (Quotient.mk _ s) = ∫ x, F (Quotient.mk _ (s, x)) ∂μ) :
    ∫ x, Fg x ∂μ' = ∫ p, F p ∂ρ ∧ ∫ p, F p ∂ρ = ∫ s, Fr s ∂ν' := by
  have := Λ.hasFundamentalDomain_mul_left ν
  have := j.hasFundamentalDomain_mul_left hj h_smul μ
  exact ⟨(integral_quotient_snd_eq_integral_quotient_prod (ν := ν) (μ := μ) ρ μ' hF hFi hFg).2,
    (integral_quotient_fst_eq_integral_quotient_prod (ν := ν) (μ := μ) ρ ν' hF hFi hFr).2.symm⟩

/-- *Moving the quotient, for invariant measures.* Let {lean}`R`, {lean}`G`, {lean}`Λ`, {lean}`j`,
{lean}`ν'`, {lean}`μ'`, {lean}`ρ` be as in
{name}`Subgroup.integral_quotient_snd_eq_integral_quotient_fst`, with left multiplication measurable
on {lean}`R` and {lean}`G`, and let the s-finite measures {lean}`ν` on {lean}`R` and {lean}`μ` on
{lean}`G` be invariant under {lean}`Λ` (for instance left invariant). For {lean}`F` on
$`\Lambda \backslash (R \times G)` strongly measurable and {lean}`ρ`-integrable, the fibre integrals
$`x \mapsto \int_R F(\Lambda (s, x)) \, d\nu(s)` and
$`s \mapsto \int_G F(\Lambda (s, x)) \, d\mu(x)` are constant on orbits, so they are functions
$`\mathit{Fg}` on $`\Lambda \backslash G` and $`\mathit{Fr}` on $`\Lambda \backslash R`, and
$`\int \mathit{Fg} \, d\mu' = \int F \, d\rho = \int \mathit{Fr} \, d\nu'`. -/
theorem exists_integral_quotient_snd_eq_integral_quotient_fst [MeasurableMul R] [MeasurableMul G]
    (Λ : Subgroup R) [DiscreteTopology Λ] [MulAction Λ G] (j : Λ →* G)
    (hj : Function.Injective j) [DiscreteTopology j.range]
    (h_smul : ∀ (l : Λ) (x : G), l • x = j l * x)
    {ν : Measure R} [SFinite ν] [SMulInvariantMeasure Λ R ν] {μ : Measure G} [SFinite μ]
    [SMulInvariantMeasure Λ G μ] (ν' : Measure (orbitRel.Quotient Λ R))
    [QuotientMeasureEqMeasurePreimage ν ν'] (μ' : Measure (orbitRel.Quotient Λ G))
    [QuotientMeasureEqMeasurePreimage μ μ'] (ρ : Measure (orbitRel.Quotient Λ (R × G)))
    [QuotientMeasureEqMeasurePreimage (ν.prod μ) ρ] {F : orbitRel.Quotient Λ (R × G) → E}
    (hF : StronglyMeasurable F) (hFi : Integrable F ρ) :
    ∃ (Fg : orbitRel.Quotient Λ G → E) (Fr : orbitRel.Quotient Λ R → E),
      (∀ x, Fg (Quotient.mk _ x) = ∫ s, F (Quotient.mk _ (s, x)) ∂ν) ∧
      (∀ s, Fr (Quotient.mk _ s) = ∫ x, F (Quotient.mk _ (s, x)) ∂μ) ∧
      ∫ x, Fg x ∂μ' = ∫ p, F p ∂ρ ∧ ∫ p, F p ∂ρ = ∫ s, Fr s ∂ν' := by
  have : MeasurableConstSMul Λ G :=
    ⟨fun l ↦ by simpa only [h_smul] using measurable_const_mul (j l)⟩
  refine ⟨Quotient.lift (fun x ↦ ∫ s, F (Quotient.mk _ (s, x)) ∂ν) ?_,
    Quotient.lift (fun s ↦ ∫ x, F (Quotient.mk _ (s, x)) ∂μ) ?_, fun _ ↦ rfl, fun _ ↦ rfl,
    Λ.integral_quotient_snd_eq_integral_quotient_fst j hj h_smul ν' μ' ρ hF hFi
      (fun _ ↦ rfl) fun _ ↦ rfl⟩
  · rintro _ x ⟨l, rfl⟩
    exact MeasureTheory.integral_mk_smul_snd F l x
  · rintro _ s ⟨l, rfl⟩
    exact MeasureTheory.integral_mk_smul_fst F l s

end Subgroup
