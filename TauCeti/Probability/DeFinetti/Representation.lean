/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DeFinetti.Mixture
public import TauCeti.Probability.DeFinetti.Theorem
import scripts.DocRoles

set_option doc.verso true

/-!
# The unique de Finetti mixture representation

De Finetti's theorem identifies an exchangeable sequence with a unique mixture of i.i.d. sequence
laws. In path-law form, there is a unique probability measure $`\pi` on
$`\operatorname{ProbabilityMeasure}(\alpha)` such that

```
pathLaw μ X = ∫ P^{⊗ℕ} dπ(P).
```

The conditional theorem
{name (full := TauCeti.Probability.conditionallyIID_of_exchangeable)}`conditionallyIID_of_exchangeable`
supplies a directing measure, hence a mixed-i.i.d. witness after integrating out the directing
coordinate.
{name (full := TauCeti.Probability.MixedIID.existsUnique_mixingLaw)}`MixedIID.existsUnique_mixingLaw`
then packages the witness's law intrinsically: the injectivity of the infinite-product mixture makes
$`\pi` independent of the chosen directing measure.

{forward (full := TauCeti.Probability.deFinetti_mixture)}`deFinetti_mixture` is the
mixture-of-product-measures form of de Finetti's theorem, with the unique law of the directing
measure. Unlike the sample-space-specific {name}`TauCeti.Probability.deFinettiMeasure`, the
statement needs a standard Borel structure only on the state space $`\alpha`; the sample space
$`\Omega` remains an arbitrary measurable space.

The mathematical statement follows Kallenberg, *Probabilistic Symmetries and Invariance
Principles* (2005), Theorem 1.1. The proof is an assembly of Tau Ceti's conditional de Finetti
theorem, infinite-product mixture representation, and mixing-law injectivity; no formalization is
ported or adapted here.

## Main result

* {forward (full := TauCeti.Probability.deFinetti_mixture)}`deFinetti_mixture` — an exchangeable
  sequence has a unique mixing law in its infinite-product representation.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- *De Finetti's theorem, unique mixture form.* An exchangeable process under a probability law,
with a.e. measurable coordinates in a standard Borel state space, has a unique probability mixing
law $`\pi` for which its path law is the $`\pi`-mixture of the i.i.d. infinite product laws.

No nonemptiness hypothesis on {lean}`α` is needed, although the directing-measure construction
behind the proof requires one: a probability measure on {lean}`Ω` exhibits a point of {lean}`Ω`,
which {lean}`X 0` carries into {lean}`α`. That step is why the coordinates appear here at all —
everything else in the statement, both {lean}`pathLaw μ X` and the uniqueness endpoint
{name}`MixedIID.existsUnique_mixingLaw`, sees {lean}`X` only up to a.e. equality. -/
theorem deFinetti_mixture [StandardBorelSpace α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α} (hX : Exchangeable μ X)
    (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    ∃! π : ProbabilityMeasure (ProbabilityMeasure α),
      pathLaw μ X = (π : Measure (ProbabilityMeasure α)).bind
        fun P => Measure.infinitePi fun _ : ℕ => (P : Measure α) := by
  have : Nonempty α := (nonempty_of_isProbabilityMeasure μ).map (X 0)
  exact (mixedIID_of_conditionallyIID (conditionallyIID_of_exchangeable hX hX_meas))
    |>.existsUnique_mixingLaw

end Probability

end TauCeti
