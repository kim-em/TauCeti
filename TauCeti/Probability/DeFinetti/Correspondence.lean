/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DeFinetti.Barycenter
-- Public: the correspondence's point masses are characterized by extremality.
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Extreme
-- Public: the bundled convex combinations in which the affinity of the correspondence is stated,
-- on exchangeable path laws and, through this module's own public import, on mixing laws.
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Convex
-- Non-public: used only inside proofs — injectivity of the mixture is what makes the
-- correspondence injective.
import TauCeti.MeasureTheory.Measure.Mixture.Injective
import scripts.DocRoles

set_option doc.verso true

/-!
# The de Finetti correspondence

De Finetti's theorem says that the barycenter map
$`\pi \mapsto \int P^{\otimes \mathbb{N}} \, d\pi(P)` is a bijection from mixing laws onto
exchangeable path laws. This file packages that bijection as an equivalence
{forward}`TauCeti.Probability.deFinettiEquiv`,

$$`\operatorname{ProbabilityMeasure}(\operatorname{ProbabilityMeasure}(\alpha)) \simeq
\{\rho : \operatorname{ProbabilityMeasure}(\mathbb{N} \to \alpha) \mid
\operatorname{ExchangeableLaw}(\rho)\}`

for a standard Borel state space $`\alpha`, and identifies its point masses.

Injectivity is
{name (full := TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq)}`Measure.ext_of_bind_infinitePi_eq`,
surjectivity is
{name (full := TauCeti.Probability.ExchangeableLaw.existsUnique_mixingLaw)}`ExchangeableLaw.existsUnique_mixingLaw`
— de Finetti's theorem in path-law form. The inverse
{forward}`TauCeti.Probability.deFinettiEquiv.symm` is therefore a genuine construction: it reads the
mixing law off an exchangeable law.

The correspondence is affine,
{name (full := MeasureTheory.Measure.deFinettiBarycenter_add)}`Measure.deFinettiBarycenter_add` and
{name (full := MeasureTheory.Measure.deFinettiBarycenter_smul)}`Measure.deFinettiBarycenter_smul`
giving the mixture identity on the barycenter side and
{forward (full := TauCeti.Probability.deFinettiEquiv_convexComb)}`deFinettiEquiv_convexComb` /
{forward (full := TauCeti.Probability.deFinettiEquiv_symm_convexComb)}`deFinettiEquiv_symm_convexComb`
stating it for the bundled objects on both sides of the equivalence; and it takes the point masses
of $`\operatorname{ProbabilityMeasure}(\alpha)` exactly to the extreme exchangeable laws
({forward (full := TauCeti.Probability.deFinettiBarycenter_mem_extremePoints_iff)}`deFinettiBarycenter_mem_extremePoints_iff`,
{forward (full := TauCeti.Probability.deFinettiEquiv_dirac)}`deFinettiEquiv_dirac`). Reading
{name (full := MeasureTheory.Measure.deFinettiBarycenter)}`Measure.deFinettiBarycenter` as
{name (full := MeasureTheory.Measure.deFinettiBarycenter_eq_join_map)}`Measure.deFinettiBarycenter_eq_join_map`
does, this is the canonical decomposition of an exchangeable law over the extreme — equivalently the
i.i.d. — exchangeable laws: the mixing law is unique, and the path laws it averages are extreme.

Together with
{name (full := TauCeti.Probability.exchangeableSigma_trivial_iff_iid)}`exchangeableSigma_trivial_iff_iid`,
{name (full := TauCeti.Probability.exchangeableSigma_trivial_iff_ergodicSMul)}`exchangeableSigma_trivial_iff_ergodicSMul`
and {name (full := TauCeti.Probability.exchangeable_extreme_iff_iid)}`exchangeable_extreme_iff_iid`,
this correspondence gives the affine and ergodic decomposition of exchangeable laws: it identifies
the product — equivalently extreme — components with the ergodic components for the finitely
supported permutation action. Those equivalences compose directly, so no separate declaration states
the combination.

⚠ The action is the finitely supported permutations of the _time index_. Ergodicity for it is a
different statement from ergodicity of the one-sided shift, which concerns the smaller σ-algebra of
shift-invariant events; see the file on ergodicity of exchangeable path laws.

## Main results

* {forward (full := TauCeti.Probability.deFinettiEquiv)}`deFinettiEquiv` — mixing laws correspond
  bijectively to exchangeable path laws.
* {forward (full := TauCeti.Probability.measurable_deFinettiEquiv)}`measurable_deFinettiEquiv` — the
  correspondence is measurable for the Giry measurable spaces.
* {forward (full := TauCeti.Probability.deFinettiEquiv_dirac)}`deFinettiEquiv_dirac`,
  {forward (full := TauCeti.Probability.deFinettiEquiv_symm_eq_dirac)}`deFinettiEquiv_symm_eq_dirac`
  — a point mass corresponds to an i.i.d. law, in both directions.
* {forward (full := TauCeti.Probability.deFinettiEquiv_convexComb)}`deFinettiEquiv_convexComb`,
  {forward (full := TauCeti.Probability.deFinettiEquiv_symm_convexComb)}`deFinettiEquiv_symm_convexComb`
  — the correspondence and its inverse are affine, stated at the bundled level with
  {name (full := MeasureTheory.ProbabilityMeasure.convexComb)}`ProbabilityMeasure.convexComb` and
  {name (full := TauCeti.Probability.exchangeableLawConvexComb)}`exchangeableLawConvexComb`.
* {forward (full := TauCeti.Probability.deFinettiBarycenter_mem_extremePoints_iff)}`deFinettiBarycenter_mem_extremePoints_iff`
  — a barycenter is an extreme exchangeable law exactly when its mixing law is a point mass.

## References

* Olav Kallenberg, _Probabilistic Symmetries and Invariance Principles_, Springer, 2005,
  Chapter 1, Theorem 1.1.
* David Aldous, _Exchangeability and related topics_, École d'Été de Probabilités de Saint-Flour
  XIII, 1983, §3, for the affine and extreme-point reading of the representation.

No material is adapted from
[cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability), which does not
package the representation as a correspondence.
-/

public section

noncomputable section

open MeasureTheory Set

open scoped ENNReal

namespace TauCeti

namespace Probability

variable {α : Type*} [MeasurableSpace α]

/-- *The de Finetti correspondence.* Over a standard Borel state space, the de Finetti barycenter is
a bijection from mixing laws — probability measures on {lean}`ProbabilityMeasure α` — onto
exchangeable probability measures on $`\mathbb{N} \to \alpha`.

The forward map is {name}`Measure.deFinettiBarycenter`; the inverse sends an exchangeable law to its
mixing law.
Injectivity is uniqueness of the mixing law and surjectivity is de Finetti's theorem, so the
equivalence is exactly the content of {name}`ExchangeableLaw.existsUnique_mixingLaw` in bijective
form. -/
def deFinettiEquiv [StandardBorelSpace α] :
    ProbabilityMeasure (ProbabilityMeasure α) ≃
      {ρ : ProbabilityMeasure (ℕ → α) // ExchangeableLaw (ρ : Measure (ℕ → α))} :=
  Equiv.ofBijective
    (fun π : ProbabilityMeasure (ProbabilityMeasure α) =>
      ⟨⟨Measure.deFinettiBarycenter π.toMeasure, inferInstance⟩,
        exchangeableLaw_deFinettiBarycenter⟩)
    ⟨fun π₁ π₂ h => by
      have h' : Measure.deFinettiBarycenter π₁.toMeasure =
          Measure.deFinettiBarycenter π₂.toMeasure :=
        congrArg (fun r : {ρ : ProbabilityMeasure (ℕ → α) // ExchangeableLaw ρ.toMeasure} =>
          ProbabilityMeasure.toMeasure r.val) h
      simp only [Measure.deFinettiBarycenter_def] at h'
      exact ProbabilityMeasure.toMeasure_injective
        (TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq h'),
      fun ρ => by
        obtain ⟨π, hπ, -⟩ := ρ.property.existsUnique_mixingLaw
        exact ⟨π, Subtype.ext (ProbabilityMeasure.toMeasure_injective hπ.symm)⟩⟩

@[simp]
theorem deFinettiEquiv_apply_coe [StandardBorelSpace α]
    (π : ProbabilityMeasure (ProbabilityMeasure α)) :
    ((deFinettiEquiv π : ProbabilityMeasure (ℕ → α)) : Measure (ℕ → α)) =
      Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure α)) :=
  (rfl)

/-- *De Finetti's correspondence is measurable* for the Giry measurable spaces, the exchangeable
path laws carrying the subspace structure. -/
@[fun_prop]
theorem measurable_deFinettiEquiv [StandardBorelSpace α] :
    Measurable (deFinettiEquiv (α := α)) :=
  ((Measure.measurable_deFinettiBarycenter.comp measurable_subtypeVal).subtype_mk).subtype_mk

/-- The inverse of the correspondence really is the mixing law: the barycenter of the mixing law
of an exchangeable law recovers that law. -/
@[simp]
theorem deFinettiBarycenter_deFinettiEquiv_symm [StandardBorelSpace α]
    (ρ : {ρ : ProbabilityMeasure (ℕ → α) // ExchangeableLaw (ρ : Measure (ℕ → α))}) :
    Measure.deFinettiBarycenter
      ((deFinettiEquiv.symm ρ : ProbabilityMeasure (ProbabilityMeasure α)) :
        Measure (ProbabilityMeasure α)) = (ρ : ProbabilityMeasure (ℕ → α)) := by
  rw [← deFinettiEquiv_apply_coe, deFinettiEquiv.apply_symm_apply]

/-- The mixing law is characterized by its barycenter: a mixing law whose barycenter is {lean}`ρ` is
_the_ mixing law of {lean}`ρ`. -/
theorem deFinettiEquiv_symm_eq [StandardBorelSpace α]
    {ρ : {ρ : ProbabilityMeasure (ℕ → α) // ExchangeableLaw (ρ : Measure (ℕ → α))}}
    {π : ProbabilityMeasure (ProbabilityMeasure α)}
    (h : ((ρ : ProbabilityMeasure (ℕ → α)) : Measure (ℕ → α)) =
      Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure α))) :
    deFinettiEquiv.symm ρ = π :=
  deFinettiEquiv.symm_apply_eq.2 (Subtype.ext (Subtype.ext h))

/-- *Point masses correspond to i.i.d. laws.* A mixing law concentrated at {lean}`P` corresponds to
the i.i.d. law $`P^{\otimes\mathbb{N}}`. -/
@[simp]
theorem deFinettiEquiv_dirac [StandardBorelSpace α] (P : ProbabilityMeasure α) :
    ((deFinettiEquiv ⟨Measure.dirac P, inferInstance⟩ : ProbabilityMeasure (ℕ → α)) :
        Measure (ℕ → α)) = Measure.infinitePi fun _ : ℕ => (P : Measure α) :=
  Measure.deFinettiBarycenter_dirac P

/-- *The mixing law of an i.i.d. law is a point mass*, the inverse reading of
{name}`deFinettiEquiv_dirac`: an exchangeable law that happens to be $`P^{\otimes\mathbb{N}}` has
$`\delta_P` as its mixing law. -/
theorem deFinettiEquiv_symm_eq_dirac [StandardBorelSpace α] (P : ProbabilityMeasure α)
    {ρ : {ρ : ProbabilityMeasure (ℕ → α) // ExchangeableLaw (ρ : Measure (ℕ → α))}}
    (hρ : ((ρ : ProbabilityMeasure (ℕ → α)) : Measure (ℕ → α))
      = Measure.infinitePi fun _ : ℕ => (P : Measure α)) :
    deFinettiEquiv.symm ρ = ⟨Measure.dirac P, inferInstance⟩ :=
  deFinettiEquiv_symm_eq (π := ⟨Measure.dirac P, inferInstance⟩)
    (by rw [hρ]; exact (Measure.deFinettiBarycenter_dirac P).symm)

/-! ### Affinity

The correspondence is affine, and this section says so at the bundled level, with no coercion to
{name}`Measure` on either side of the equations.

There is no {name}`AffineMap` or {name}`AffineEquiv` to be had: {name}`ProbabilityMeasure` is not a
module over anything, carrying neither addition nor a scalar action, only the convex structure
inherited from the ambient {name}`Measure` cone. {name}`ProbabilityMeasure.convexComb` names that
convex structure, and {name}`exchangeableLawConvexComb` carries it to the subtype of exchangeable
laws; both are generic, so they live outside this module. Affinity is then two equations between
bundled objects.

Weights are arbitrary elements of $`\mathbb{R}\ge0\infty` summing to $`1`. Normalization is not
decorative: without it the combination is not a probability measure, so neither side of either
equation would typecheck. The unbundled statements without it are
{name}`Measure.deFinettiBarycenter_add` and {name}`Measure.deFinettiBarycenter_smul`. -/

/-- *The correspondence is affine.* It carries the convex combination of two mixing laws to the
convex combination, with the same weights, of their exchangeable path laws. -/
@[simp]
theorem deFinettiEquiv_convexComb [StandardBorelSpace α] {a b : ℝ≥0∞} (hab : a + b = 1)
    (π₁ π₂ : ProbabilityMeasure (ProbabilityMeasure α)) :
    deFinettiEquiv (ProbabilityMeasure.convexComb hab π₁ π₂)
      = exchangeableLawConvexComb hab (deFinettiEquiv π₁) (deFinettiEquiv π₂) :=
  Subtype.ext (ProbabilityMeasure.toMeasure_injective (by
    simp only [deFinettiEquiv_apply_coe, toMeasure_exchangeableLawConvexComb,
      ProbabilityMeasure.toMeasure_convexComb, Measure.deFinettiBarycenter_add,
      Measure.deFinettiBarycenter_smul]))

/-- *The inverse correspondence is affine*: decomposing an exchangeable law as a convex
combination decomposes its mixing law the same way.

Formally this is the previous theorem read through the bijection, but the bijection is where
de Finetti's theorem sits: surjectivity of {name}`deFinettiEquiv` is the representation theorem, and
injectivity is uniqueness of the mixing law. -/
@[simp]
theorem deFinettiEquiv_symm_convexComb [StandardBorelSpace α] {a b : ℝ≥0∞} (hab : a + b = 1)
    (ρ₁ ρ₂ : {ρ : ProbabilityMeasure (ℕ → α) // ExchangeableLaw (ρ : Measure (ℕ → α))}) :
    deFinettiEquiv.symm (exchangeableLawConvexComb hab ρ₁ ρ₂)
      = ProbabilityMeasure.convexComb hab
          (deFinettiEquiv.symm ρ₁) (deFinettiEquiv.symm ρ₂) := by
  rw [Equiv.symm_apply_eq, deFinettiEquiv_convexComb, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- *The extreme fibres of the correspondence are exactly the point masses.* The de Finetti
barycenter of a mixing law is an extreme exchangeable probability law if and only if that mixing
law is a Dirac mass.

Combined with {name}`Measure.deFinettiBarycenter_eq_join_map`, this is the canonical decomposition
an exchangeable law admits: it is the barycenter of a unique law on path laws, and that law is
carried by the extreme — equivalently i.i.d. — exchangeable laws
({name}`infinitePi_mem_extremePoints_exchangeable`), degenerating exactly on the extreme points
themselves. -/
theorem deFinettiBarycenter_mem_extremePoints_iff [StandardBorelSpace α]
    {π : Measure (ProbabilityMeasure α)} :
    Measure.deFinettiBarycenter π ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α) ↔
      ∃ P : ProbabilityMeasure α, π = Measure.dirac P := by
  refine ⟨fun h => ?_, fun ⟨P, hP⟩ => ?_⟩
  · have hπ : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_deFinettiBarycenter_iff π).1
      (mem_exchangeableProbabilityMeasures_iff.1 h.1).2
    obtain ⟨P, hP⟩ := exchangeable_extreme_iff_iid.1 h
    exact ⟨P, TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq (by
      simp only [← Measure.deFinettiBarycenter_def, hP, Measure.deFinettiBarycenter_dirac])⟩
  · rw [hP, Measure.deFinettiBarycenter_dirac]
    exact infinitePi_mem_extremePoints_exchangeable P

end Probability

end TauCeti
