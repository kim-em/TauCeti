/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.MixedIID.Implications
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import scripts.DocRoles

set_option doc.verso true

/-!
# An i.i.d. sequence is mixed i.i.d., exchangeable, and contractable

For a sequence $`X : \mathbb{N} \to \Omega \to \alpha` on a probability space whose coordinates are
independent ($`\operatorname{iIndepFun}(X, \mu)`) and identically distributed
($`\forall i, \operatorname{IdentDistrib}(X(i), X(0), \mu, \mu)`), the constant random measure
$`\omega \mapsto \text{law of } X(0)` is a mixing representative:
{forward (full := TauCeti.Probability.MixedIIDWith.of_iIndepFun_identDistrib)}`MixedIIDWith.of_iIndepFun_identDistrib`.
Exchangeability and contractability then follow from the implications
{name (full := TauCeti.Probability.MixedIIDWith.exchangeable)}`MixedIIDWith.exchangeable` and
{name (full := TauCeti.Probability.MixedIIDWith.contractable)}`MixedIIDWith.contractable`.

Only the _conclusions_ {name (full := TauCeti.Probability.Exchangeable)}`Exchangeable` and
{name (full := TauCeti.Probability.Contractable)}`Contractable` need $`\mathbb{N}`. The mixed-i.i.d.
results hold for a family over an arbitrary index type:
{forward (full := TauCeti.Probability.MixedIIDWith.of_iIndepFun_map_eq)}`MixedIIDWith.of_iIndepFun_map_eq`
takes the common law as a parameter, and
{forward (full := TauCeti.Probability.MixedIIDWith.of_iIndepFun_identDistrib_at)}`MixedIIDWith.of_iIndepFun_identDistrib_at`
takes a caller-supplied reference coordinate in place of $`0`. The unsuffixed
{forward}`TauCeti.Probability.MixedIIDWith.of_iIndepFun_identDistrib`,
{forward}`TauCeti.Probability.MixedIID.of_iIndepFun_identDistrib`,
{forward}`TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib` and
{forward}`TauCeti.Probability.Contractable.of_iIndepFun_identDistrib` forms are their $`\mathbb{N}`
specializations.

The mathematical content is the block-law identity: along an injective selection
$`k : \operatorname{Fin}(m) \to \mathbb{N}` the coordinates $`X \circ k` are independent (a
subfamily of an independent family, {name}`ProbabilityTheory.iIndepFun.precomp`) with common law
$`X(0)_* \mu`, so their joint law is the $`m`-fold product $`(X(0)_* \mu)^{\otimes m}`, the
{name}`MeasureTheory.Measure.pi` of the constant family
({name}`ProbabilityTheory.iIndepFun.map_fun_eq_pi_map`); this is exactly the value of the mixture
against a constant mixing representative. The example validates the mixed-i.i.d. API on the
canonical i.i.d. case and needs no material from
[cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability).

The sharper statement that an i.i.d. sequence is genuinely
{name (scope := "TauCeti.Probability.Exchangeability.ConditionallyIID.Const")}`TauCeti.Probability.ConditionallyIID`,
with this constant measure as its _directing measure_, is
{name (scope := "TauCeti.Probability.Exchangeability.ConditionallyIID.Const")}`TauCeti.Probability.ConditionallyIIDWith.of_iIndepFun_identDistrib`,
in {module -checked}`TauCeti.Probability.Exchangeability.ConditionallyIID.Const`, which upgrades the
mixture form below; the same file records that a constant witness makes the two predicates
equivalent.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

namespace Probability

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- *Independent coordinates with a common named law are mixed i.i.d.*, at an arbitrary index
type. Naming the common law as a parameter avoids nominating a reference coordinate, which an
abstract index type does not supply; over $`\mathbb{N}` that reference is $`X(0)`, and
{forward}`MixedIIDWith.of_iIndepFun_identDistrib` recovers that form. -/
theorem MixedIIDWith.of_iIndepFun_map_eq {μ : Measure Ω} {X : ι → Ω → α}
    {p : ProbabilityMeasure α} (hindep : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hlaw : ∀ i, μ.map (X i) = (p : Measure α)) :
    MixedIIDWith μ X fun _ => p := by
  have := hindep.isProbabilityMeasure
  refine MixedIIDWith.intro hX measurable_const fun m k hk => ?_
  have hindep_k : iIndepFun (fun i : Fin m => X (k i)) μ := hindep.precomp hk
  have hblock : blockLaw μ X k = Measure.pi (fun _ : Fin m => (p : Measure α)) := by
    have h1 : blockLaw μ X k = Measure.pi (fun i : Fin m => μ.map (X (k i))) := by
      rw [blockLaw_def]
      exact hindep_k.map_fun_eq_pi_map fun i => hX (k i)
    rw [h1]
    exact congrArg Measure.pi (funext fun i => hlaw (k i))
  rw [hblock, Measure.bind_const, measure_univ, one_smul, ProbabilityMeasure.toMeasure_pi]

/-- *Independent, identically distributed coordinates are mixed i.i.d.*, at an arbitrary index
type, with the common law {lean}`μ.map (X i₀)` as constant mixing representative.

{lean}`i₀` is a caller-supplied reference coordinate: an abstract index type provides none, and
{name}`IdentDistrib` needs one to compare against. {name}`MixedIIDWith.of_iIndepFun_map_eq` avoids
it entirely by naming the law instead, and is the better entry point when the law is already known.
-/
theorem MixedIIDWith.of_iIndepFun_identDistrib_at {μ : Measure Ω}
    {X : ι → Ω → α} (i₀ : ι) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) :
    haveI := hindep.isProbabilityMeasure
    MixedIIDWith μ X
      (fun _ => (⟨μ.map (X i₀),
        inferInstance⟩ :
          ProbabilityMeasure α)) := by
  have := hindep.isProbabilityMeasure
  exact MixedIIDWith.of_iIndepFun_map_eq hindep (fun i => (hident i).aemeasurable_fst)
    fun i => (hident i).map_eq

/-- *An i.i.d. sequence is mixed i.i.d.*, with the common law {lean}`μ.map (X 0)` as constant mixing
representative. The $`\mathbb{N}`-indexed specialization of
{name}`MixedIIDWith.of_iIndepFun_identDistrib_at` at the reference coordinate $`0`. -/
theorem MixedIIDWith.of_iIndepFun_identDistrib {μ : Measure Ω}
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    haveI := hindep.isProbabilityMeasure
    MixedIIDWith μ X
      (fun _ => (⟨μ.map (X 0),
        inferInstance⟩ :
          ProbabilityMeasure α)) :=
  MixedIIDWith.of_iIndepFun_identDistrib_at 0 hindep hident

/-- *An i.i.d. family is mixed i.i.d.* (existential mixing-representative form), at an arbitrary
index type, with {lean}`i₀` the caller-supplied reference coordinate. -/
theorem MixedIID.of_iIndepFun_identDistrib_at {μ : Measure Ω}
    {X : ι → Ω → α} (i₀ : ι) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) :
    MixedIID μ X :=
  MixedIID.of_mixingRepresentative
    (MixedIIDWith.of_iIndepFun_identDistrib_at i₀ hindep hident)

/-- *An i.i.d. sequence is mixed i.i.d.* (existential form), the $`\mathbb{N}`-indexed
specialization at the reference coordinate $`0`. -/
theorem MixedIID.of_iIndepFun_identDistrib {μ : Measure Ω}
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    MixedIID μ X :=
  MixedIID.of_iIndepFun_identDistrib_at 0 hindep hident

/-- *An i.i.d. sequence is exchangeable.* Sequence-level, and necessarily so: {name}`Exchangeable`
is defined for $`X : \mathbb{N} \to \Omega \to \alpha`, so no reference-index parameter would
generalize it. The family-level statement is
{name (scope := "TauCeti.Probability.Exchangeability.Family")}`TauCeti.Probability.MixedIIDWith.exchangeableFamily`.
-/
theorem Exchangeable.of_iIndepFun_identDistrib {μ : Measure Ω}
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    Exchangeable μ X :=
  (MixedIIDWith.of_iIndepFun_identDistrib hindep hident).exchangeable

/-- *An i.i.d. sequence is contractable.* -/
theorem Contractable.of_iIndepFun_identDistrib {μ : Measure Ω}
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    Contractable μ X :=
  (MixedIIDWith.of_iIndepFun_identDistrib hindep hident).contractable

end Probability

end TauCeti
