/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage
public import TauCeti.Probability.DeFinetti.BlockFactorization
public import TauCeti.Probability.Exchangeability.MixedIID.Mixture
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.ToContractable
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero-one characterization of product laws

An exchangeable law on $`\mathbb{N} \to \alpha` has trivial exchangeable σ-algebra exactly when it
is an infinite product law:

{forward (full := TauCeti.Probability.exchangeableSigma_trivial_iff_iid)}`exchangeableSigma_trivial_iff_iid`.

## The two directions

The product-to-zero-one direction is Hewitt–Savage, packaged for the product law itself as
{name (full := TauCeti.Probability.exchangeableSigma_trivial_of_infinitePi)}`exchangeableSigma_trivial_of_infinitePi`.

The converse is the substantive half, and it runs at the level of the _mixing law_ rather than the
directing map. The canonical witness
{name (full := TauCeti.Probability.tailConditionalProbabilityMeasure)}`tailConditionalProbabilityMeasure`
is {name (full := TauCeti.Probability.tailProcess)}`tailProcess`-measurable, and
{name (full := TauCeti.Probability.pathTail_le_exchangeableSigma)}`pathTail_le_exchangeableSigma`
puts the path tail inside {forward_lean (ns := TauCeti.Probability)}`exchangeableSigma`, so every
preimage {forward_lean}`ν ⁻¹' A` is an exchangeable event. Triviality therefore makes the
pushforward {name}`MeasureTheory.Measure.map` of $`\rho` along $`\nu` a zero-one measure on
{name}`MeasureTheory.ProbabilityMeasure` $`\alpha`, hence a Dirac measure by
{name (full := TauCeti.MeasureTheory.IsZeroOneMeasure.exists_eq_dirac_probabilityMeasure)}`IsZeroOneMeasure.exists_eq_dirac_probabilityMeasure`,
and the de Finetti mixture representation
{name (full := TauCeti.Probability.pathLaw_eq_bind_infinitePi_of_mixedIIDWith)}`pathLaw_eq_bind_infinitePi_of_mixedIIDWith`
collapses to a single product.

Working at the mixing-law level avoids needing a general "measurable into
{name}`MeasureTheory.ProbabilityMeasure` $`\alpha` implies almost everywhere constant" interface: the Giry-specific Dirac theorem is exactly the tool
for this situation. Note that
{name (full := TauCeti.Probability.mixedIID_mixingLaw_unique)}`mixedIID_mixingLaw_unique` alone does
_not_ give the converse — uniqueness of the mixing law is not the same as its being a point mass.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

namespace Probability

variable {α : Type*} [MeasurableSpace α]

/-- *A trivial exchangeable σ-algebra forces an i.i.d. law.* If every exchangeable event has
probability $`0` or $`1` under an exchangeable law {lean}`ρ`, then {lean}`ρ` is an infinite product
$`P^{\otimes\mathbb{N}}`. -/
theorem infinitePi_of_exchangeableSigma_trivial [StandardBorelSpace α]
    {ρ : Measure (ℕ → α)} [IsProbabilityMeasure ρ] (hρ : ExchangeableLaw ρ)
    (htriv : ∀ s, MeasurableSet[exchangeableSigma α] s → ρ s = 0 ∨ ρ s = 1) :
    ∃ P : ProbabilityMeasure α, ρ = Measure.infinitePi fun _ : ℕ => (P : Measure α) := by
  have : Nonempty α := (nonempty_of_isProbabilityMeasure ρ).map fun x => x 0
  have hcoord : ∀ n, Measurable (fun x : ℕ → α => x n) := fun n => measurable_pi_apply n
  have hpath : pathLaw ρ (fun n (x : ℕ → α) => x n) = ρ := by simp [pathLaw_def]
  have hexch : Exchangeable ρ (fun n (x : ℕ → α) => x n) :=
    (exchangeable_iff_exchangeableLaw_pathLaw fun n => (hcoord n).aemeasurable).2
      (by simpa [pathLaw_def] using hρ)
  have hmix : MixedIIDWith ρ (fun n (x : ℕ → α) => x n)
      (tailConditionalProbabilityMeasure ρ fun n (x : ℕ → α) => x n) :=
    mixedIIDWith_of_contractable (hexch.contractable fun n => (hcoord n).aemeasurable) hcoord
  set ν := tailConditionalProbabilityMeasure ρ fun n (x : ℕ → α) => x n
  have hν_meas : Measurable ν := hmix.measurable_mixingRepresentative
  -- Preimages under the canonical witness are exchangeable events.
  have hpre : ∀ {A : Set (ProbabilityMeasure α)}, MeasurableSet A →
      MeasurableSet[exchangeableSigma α] (ν ⁻¹' A) := by
    intro A hA
    have htail : MeasurableSet[tailProcess fun n (x : ℕ → α) => x n] (ν ⁻¹' A) :=
      measurable_tailProcess_tailConditionalProbabilityMeasure hA
    exact pathTail_le_exchangeableSigma _ (by rwa [pathTail_eq_tailProcess])
  have hzo : IsZeroOneMeasure (ρ.map ν) :=
    ⟨fun A hA => by rw [Measure.map_apply hν_meas hA]; exact htriv _ (hpre hA)⟩
  obtain ⟨P, hP⟩ :=
    TauCeti.MeasureTheory.IsZeroOneMeasure.exists_eq_dirac_probabilityMeasure (π := ρ.map ν)
  refine ⟨P, ?_⟩
  calc ρ = pathLaw ρ (fun n (x : ℕ → α) => x n) := hpath.symm
    _ = (ρ.map ν).bind fun Q => Measure.infinitePi fun _ : ℕ => (Q : Measure α) :=
        pathLaw_eq_bind_infinitePi_of_mixedIIDWith hmix
    _ = Measure.infinitePi fun _ : ℕ => (P : Measure α) := by
        rw [hP, Measure.dirac_bind TauCeti.MeasureTheory.measurable_infinitePi_const]

/-- *The zero-one characterization of product laws.* For a standard Borel state space, an
exchangeable probability law on $`\mathbb{N} \to \alpha` has trivial exchangeable σ-algebra exactly
when it is an infinite product law. -/
theorem exchangeableSigma_trivial_iff_iid [StandardBorelSpace α]
    {ρ : Measure (ℕ → α)} [IsProbabilityMeasure ρ] (hρ : ExchangeableLaw ρ) :
    (∀ s, MeasurableSet[exchangeableSigma α] s → ρ s = 0 ∨ ρ s = 1) ↔
      ∃ P : ProbabilityMeasure α, ρ = Measure.infinitePi fun _ : ℕ => (P : Measure α) := by
  refine ⟨infinitePi_of_exchangeableSigma_trivial hρ, ?_⟩
  rintro ⟨P, rfl⟩ s hs
  exact exchangeableSigma_trivial_of_infinitePi P hs

end Probability

end TauCeti

end

end
