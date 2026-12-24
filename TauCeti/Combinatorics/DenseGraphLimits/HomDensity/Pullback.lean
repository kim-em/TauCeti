/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Pullback
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homomorphism densities are invariant under measure-preserving pullback

If $`f : \Omega' \to \Omega` pushes a probability measure $`\nu` forward to $`\mu`, then a graphon
$`W` on $`(\Omega, \mu)` and its pullback {name}`TauCeti.DenseGraphLimits.Graphon.comap` $`W` $`f`
on $`(\Omega', \nu)` have the _same_ homomorphism densities:
$`t(F, \operatorname{comap}_f(W)) = t(F, W)` for every finite graph $`F`.

Unlike the corresponding statement for the cut norm
({name (scope := "TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback")}`TauCeti.DenseGraphLimits.cutNorm_comap`),
no cut-norm estimate or inequality is needed. The proof is instead a measure-theoretic
change-of-variables argument. A homomorphism density is an integral over vertex assignments
$`V \to \Omega`, and postcomposition with $`f` sends assignments upstairs to assignments downstairs;
{name}`MeasureTheory.measurePreserving_pi` says that this coordinatewise map is itself measure
preserving for the product measures, and the integrand transforms along it on the nose, because each
edge factor only ever evaluates $`W` at images of the assignment.

This is what makes homomorphism densities a _cross-carrier_ observable. Two graphons on different
carriers are compared through a coupling $`\pi`, which reads both as graphons on
$`(\Omega_1 \times \Omega_2, \pi)` by pulling back along the coordinate projections; those
projections are measure preserving precisely because $`\pi` is a coupling, so the pulled-back
densities are the original ones. That identification is the step turning the same-carrier counting
lemma into its coupling form,
{name (scope := "TauCeti.Combinatorics.DenseGraphLimits.Counting")}`TauCeti.DenseGraphLimits.counting_lemma_coupling`.

## Main results

* {forward}`TauCeti.DenseGraphLimits.edgeFactor_comap` — an edge factor of a pulled-back graphon is
  the edge factor of the graphon at the postcomposed assignment;
* {forward}`TauCeti.DenseGraphLimits.homDensity_comap` —
  $`t(F, \operatorname{comap}_f(W)) = t(F, W)` for a measure-preserving $`f`.

## References

* S. Janson, _Graphons, cut norm and distance, couplings and rearrangements_, NYJM Monographs 4
  (2013), §7 — homomorphism densities of a graphon read through a measure-preserving map.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace DenseGraphLimits

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {V : Type*} [Fintype V]

omit [Fintype V] in
/-- An edge factor of a pulled-back graphon is the edge factor of the original graphon, read at the
postcomposed vertex assignment. -/
@[simp]
theorem edgeFactor_comap (W : Graphon Ω μ) {f : Ω' → Ω} (hf : Measurable f) (x : V → Ω')
    (e : Sym2 V) : edgeFactor (W.comap f hf ν) x e = edgeFactor W (fun i => f (x i)) e := by
  induction e using Sym2.ind with | _ a b => simp

/-- *Homomorphism densities are invariant under measure-preserving pullback.* If {lean}`f` pushes
{lean}`ν` forward to {lean}`μ`, then $`t(F, \operatorname{comap}_f(W)) = t(F, W)`.

Postcomposition with {lean}`f` is a measure-preserving map
$`(V \to \Omega', \Pi\nu) \to (V \to \Omega, \Pi\mu)` by {name}`MeasureTheory.measurePreserving_pi`,
and by {name}`edgeFactor_comap` the integrand of the left-hand side is the integrand of the
right-hand side composed with it. -/
@[simp]
theorem homDensity_comap (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) {f : Ω' → Ω}
    (hf : MeasurePreserving f ν μ) :
    homDensity F (W.comap f hf.measurable ν) = homDensity F W := by
  have hpi : MeasurePreserving (fun (x : V → Ω') (i : V) => f (x i))
      (Measure.pi fun _ : V => ν) (Measure.pi fun _ : V => μ) :=
    measurePreserving_pi _ _ fun _ => hf
  rw [homDensity_def, homDensity_def, ← hpi.map_eq,
    integral_map hpi.measurable.aemeasurable
      (measurable_prod_edgeFactor F.edgeFinset fun _ => W).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    Finset.prod_congr rfl fun e _ => edgeFactor_comap W hf.measurable x e)

end DenseGraphLimits

end TauCeti
