/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# The connecting map of $`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0` on classes of closed
two-forms

Let $`B` be a manifold, let $`\Lambda(b) \le T^*_b B` be a family of additive subgroups of its
cotangent spaces, for instance the period lattices of a regular Lagrangian torus fibration over
$`B`, and let $`Z^1/\Lambda` be the sheaf of closed one-forms modulo $`\Lambda`
({forward_lean}`TauCeti.closedFormModPresheaf J Λ`), so that $`Z^1 = Z^1/0` is the sheaf of
closed one-forms. The short exact sequence of sheaves of abelian groups

$`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0`

is the sequence {forward_lean (ns := TauCeti)}`TauCeti.formModSequence J (closedAtForms J 1) Λ`
of local one-forms closed at each point ({name}`TauCeti.formModSequence_shortExact`). Its
connecting map $`H^1(B; Z^1/\Lambda) \to H^2(B; \Lambda)` relates Duistermaat's Lagrangian class
of a regular Lagrangian torus fibration with classes with coefficients in its period lattice.

On a paracompact Hausdorff manifold modelled on a finite-dimensional space (both in {lean}`Type`,
where Čech cohomology of sheaves of $`\mathbb{Z}`-modules has its connecting maps), for instance a
compact or a second-countable one, Čech cohomology turns the sequence into a long exact sequence.
The class $`[\eta]_{\Lambda} \in H^1(B; Z^1/\Lambda)` of a closed two-form
({name}`TauCeti.primitiveCechClass`), being the reduction of its class in $`H^1(B; Z^1)`, is killed
by the connecting map ({forward}`TauCeti.cechCohomologyδ_primitiveCechClass`).

## Main results

* {forward}`TauCeti.cechCohomologyδ_primitiveCechClass`: the connecting map kills the classes of
  closed two-forms.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the sequence $`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0`).
* R. Sjamaar, _Hans Duistermaat's contributions to Poisson geometry_, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The connecting map on classes of closed two-forms

The connecting map of Čech cohomology is available for sheaves of modules over a ring in the
universe of the space, so for $`\mathbb{Z}`-modules $`B` and its model space live in {lean}`Type`.
-/

section Connecting

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type*}
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H) {B : Type} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold J ∞ B] [T2Space B] [ParacompactSpace B]
  (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-- *The connecting map kills the classes of closed two-forms.* On a paracompact Hausdorff manifold,
the connecting map $`H^1(B; Z^1/\Lambda) \to H^2(B; \Lambda)` of
$`0 \to \Lambda \to Z^1 \to Z^1/\Lambda \to 0` sends the class $`[\eta]_{\Lambda}` of a closed
two-form {lean}`η` to zero: $`[\eta]_{\Lambda}` is the image of the class of {lean}`η` in
$`H^1(B; Z^1)`, and the connecting map vanishes on the image of $`H^1(B; Z^1)`. -/
@[simp]
theorem cechCohomologyδ_primitiveCechClass {η : SmoothForm J B ℝ 2} (hη : η.IsClosed) :
    (formModSequence_shortExact J (closedAtForms J 1) Λ).cechCohomologyδ 1
      (primitiveCechClass Λ η hη) = 0 := by
  rw [← cechCohomology_map_primitiveCechClass (fun _ ↦ ⊥) (fun b ↦ (bot_le : ⊥ ≤ Λ b)) hη]
  have h := ConcreteCategory.congr_hom
    ((formModSequence_shortExact J (closedAtForms J 1) Λ).cechCohomology_comp_δ 1)
    (primitiveCechClass (fun _ ↦ ⊥) η hη)
  simp only [ShortComplex.kernelSequence_g, formModSheafMap_hom] at h
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans (h.trans (LinearMap.zero_apply _))

end Connecting

end TauCeti
