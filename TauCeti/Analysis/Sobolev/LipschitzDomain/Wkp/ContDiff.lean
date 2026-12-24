/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.Wkp.HolderRepresentative
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder derivatives up to the boundary

Let $`\Omega` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner product
space of dimension $`n`, and let $`n < p < \infty`. Every $`u \in W^{j+1,p}(\Omega)` agrees almost
everywhere on $`\Omega` with a function $`g` that is $`C^j` on $`\Omega` and whose derivatives of
every order $`i \le j` are bounded and Hölder of exponent $`1 - n/p` on $`\Omega`, with bounds
linear in the norm of $`u`. Since they are uniformly continuous, all these derivatives extend
continuously to $`\operatorname{closure}(\Omega)`. In the plane this is the $`C^{j,1-2/p}`
regularity up to the boundary of members of $`W^{j+1,p}` with $`p > 2`, on discs and half-discs
({module -checked}`TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Planar`).

## Method

Each derivative is controlled by Morrey's embedding at exponent $`q = p`, which applies to
$`W^{k+1,p}(\Omega)` for every $`k`. This gives the exponent $`1 - n/p` at every order, which the
Hölder embedding $`W^{k,p} \to C^{0,1-n/(k p)}` would not. The induction on $`j` uses only the
existence of these embeddings, and is the domain-independent
{name}`TauCeti.Wkp.exists_contDiffOn_holderOnWith_iteratedFDeriv_of_forall_holderSpaceL`
({module}`TauCeti.Analysis.Sobolev.Wkp.HolderRepresentative`).

## Main declarations

* {forward}`TauCeti.Wkp.exists_contDiffOn_holderOnWith_iteratedFDeriv_of_isLipschitzDomain`:
  $`W^{j+1,p}(\Omega) \subseteq C^{j,1-n/p}` for $`n < p`, on bounded Lipschitz domains.
* {forward}`TauCeti.Wkp.contDiffOn_of_value_ae_eq_of_isLipschitzDomain`: hence every
  representative of $`u \in W^{j+1,p}(\Omega)` that is continuous on $`\Omega` is $`C^j` there.

## References

* R. A. Adams, J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 4.12, Part II.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed.,
  Theorem B.1.11.
-/

public section

noncomputable section

namespace TauCeti

open Bornology MeasureTheory Module TopologicalSpace
open scoped ENNReal NNReal ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [Nontrivial F]

namespace Wkp

/-- *Hölder derivatives up to the boundary of a Lipschitz domain.* Let {lean}`Ω` be a bounded
Lipschitz domain in a nontrivial finite-dimensional real inner product space {lean}`F` of dimension
$`n`, and let $`n < p < \infty`. There is a constant $`K` such that every $`u \in W^{j+1,p}(\Omega)`
agrees almost everywhere on {lean}`Ω` with a function $`g` that is $`C^j` on {lean}`Ω`, and whose
derivatives of order $`i \le j` are bounded by $`K \|u\|` and Hölder of exponent $`1 - n/p` with
constant $`K \|u\|` on {lean}`Ω`. In particular they extend continuously to
$`\operatorname{closure}(\Omega)`. -/
theorem exists_contDiffOn_holderOnWith_iteratedFDeriv_of_isLipschitzDomain {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] {Ω : Opens F} (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (hp : (finrank ℝ F : ℝ≥0) < p) (j : ℕ) :
    ∃ K : ℝ≥0, ∀ u : Wkp volume Ω p (j + 1), ∃ g : F → ℝ, ContDiffOn ℝ j g Ω ∧
      (value (j + 1) u : F → ℝ) =ᵐ[volume.restrict Ω] g ∧ ∀ i ≤ j,
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ i g x‖ ≤ K * ‖u‖) ∧
          HolderOnWith (K * ‖u‖₊) (1 - finrank ℝ F / p) (iteratedFDeriv ℝ i g) Ω :=
  exists_contDiffOn_holderOnWith_iteratedFDeriv_of_forall_holderSpaceL
    (tsub_pos_of_lt ((div_lt_one (pos_of_gt hp)).2 hp))
    (fun k => exists_morreyEmbeddingL_of_isLipschitzDomain k hp le_self_add le_rfl hΩ hb) j

/-- *Continuous representatives are $`C^j`.* Let {lean}`Ω` be a bounded Lipschitz domain in a
nontrivial finite-dimensional real inner product space {lean}`F` of dimension $`n`, and let
$`n < p < \infty`. If the value of $`u \in W^{j+1,p}(\Omega)` agrees almost everywhere on {lean}`Ω`
with a function {lean}`g` continuous on {lean}`Ω`, then {lean}`g` is $`C^j` on {lean}`Ω`. -/
theorem contDiffOn_of_value_ae_eq_of_isLipschitzDomain {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {Ω : Opens F} (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hp : (finrank ℝ F : ℝ≥0) < p) {j : ℕ} (u : Wkp volume Ω p (j + 1)) {g : F → ℝ}
    (hg : ContinuousOn g Ω) (hug : (value (j + 1) u : F → ℝ) =ᵐ[volume.restrict Ω] g) :
    ContDiffOn ℝ j g Ω := by
  obtain ⟨K, hK⟩ := exists_contDiffOn_holderOnWith_iteratedFDeriv_of_isLipschitzDomain hΩ hb hp j
  obtain ⟨g', hg', hug', -⟩ := hK u
  exact hg'.congr (Measure.eqOn_open_of_ae_eq (hug.symm.trans hug') Ω.isOpen hg
    hg'.continuousOn)

end Wkp

end TauCeti
