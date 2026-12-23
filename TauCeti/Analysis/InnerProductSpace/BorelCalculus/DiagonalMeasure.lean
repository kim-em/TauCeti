/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.DiagonalMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal measure of a normal operator

Let $`a` be a normal bounded operator on a complex Hilbert space $`H` and let $`\xi \in H`. The
functional $`f \mapsto \langle \xi, f(a)\,\xi \rangle` on continuous functions on
$`\operatorname{spectrum}(\mathbb{C}, a)` is positive, because the continuous functional calculus
sends nonnegative functions to positive operators. By the Riesz–Markov–Kakutani theorem it is
integration against a unique finite Borel measure $`\mu_{\xi}` on the spectrum:

$`\langle \xi, f(a)\,\xi \rangle = \int f \, d\mu_{\xi}`.

This measure is the scalar spectral measure of $`a` at $`\xi`. Its total mass is $`\|\xi\|^2`, and
it computes $`\|f(a)\,\xi\|^2` as the squared $`L^2(\mu_{\xi})` norm of $`f`. Polarizing these
diagonal measures gives the matrix elements of the bounded Borel functional calculus, which extends
the continuous calculus from continuous to bounded Borel symbols.

The diagonal measure and its integration identities specialize
{name}`StarAlgHom.representationDiagMeasure` to the continuous functional calculus {name}`cfcHom`.

{name (scope := "TauCeti.Analysis.CStarAlgebra.CharacterSpaceMeasure")}`LinearMap.exists_isFiniteMeasure_integral_characterSpace_eq`
gives the analogous representation on the character space of a commutative C⋆-algebra, as an
existence statement. Here the measure lives on the spectrum itself and is a named definition, so
later constructions can refer to it.

## Main declarations

* {forward}`ContinuousLinearMap.diagMeasure` (applied to $`a` and $`\xi`): the diagonal measure of a
  normal operator $`a` at $`\xi`, a finite
  measure on $`\operatorname{spectrum}(\mathbb{C}, a)`.
* {forward}`ContinuousLinearMap.integral_diagMeasure_eq_inner_cfcHom`,
  {forward}`ContinuousLinearMap.integral_diagMeasure_eq_inner_cfc`:
  $`\int f \, d\mu_{\xi} = \langle \xi, f(a)\,\xi \rangle`.
* {forward}`ContinuousLinearMap.eq_diagMeasure_iff`: $`\mu_{\xi}` is the only finite measure with
  this property.
* {forward}`ContinuousLinearMap.diagMeasure_univ`: the total mass of $`\mu_{\xi}` is $`\|\xi\|^2`.
* {forward}`ContinuousLinearMap.integral_norm_sq_diagMeasure`:
  $`\int |f|^2 \, d\mu_{\xi} = \|f(a)\,\xi\|^2`.

## References

* M. Reed, B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_,
  rev. ed., Academic Press (1980), §VII.2.
* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Springer (1990), §IX.2.
-/

public section

noncomputable section

open MeasureTheory ContinuousMap
open scoped InnerProductSpace ComplexOrder CompactlySupported

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (a : H →L[ℂ] H) [IsStarNormal a]

/-- The *diagonal measure* $`\mu_{\xi}` of a normal operator {lean}`a` at a vector {lean}`ξ`: the
diagonal Riesz measure for its unital continuous functional calculus, characterized by the identity
$`\int f \, d\mu_{\xi} = \langle \xi, f(a)\,\xi \rangle`. -/
def diagMeasure (ξ : H) : Measure (spectrum ℂ a) :=
  (cfcHom (a := a) ‹_›).representationDiagMeasure ξ

instance (ξ : H) : IsFiniteMeasure (a.diagMeasure ξ) := by
  unfold diagMeasure
  infer_instance

/-- Integration against the diagonal measure $`\mu_{\xi}` computes the diagonal matrix element
of the continuous functional calculus: $`\int f \, d\mu_{\xi} = \langle \xi, f(a)\,\xi \rangle`. -/
theorem integral_diagMeasure_eq_inner_cfcHom (ξ : H) (f : C(spectrum ℂ a, ℂ)) :
    ∫ x, f x ∂(a.diagMeasure ξ) = ⟪ξ, cfcHom ‹_› f ξ⟫_ℂ :=
  (cfcHom (a := a) ‹_›).integral_representationDiagMeasure ξ f

/-- The {name}`cfc` form of {name}`integral_diagMeasure_eq_inner_cfcHom`: for {lean}`f` continuous
on the spectrum of a normal operator {lean}`a`,
$`\int f \, d\mu_{\xi} = \langle \xi, \operatorname{cfc}(f, a)\,\xi \rangle`. -/
theorem integral_diagMeasure_eq_inner_cfc (ξ : H) (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ a) := by cfc_cont_tac) :
    ∫ x, f x ∂(a.diagMeasure ξ) = ⟪ξ, cfc f a ξ⟫_ℂ := by
  rw [cfc_apply f a, ← integral_diagMeasure_eq_inner_cfcHom]
  simp

/-- The diagonal measure $`\mu_{\xi}` is the unique finite measure on the spectrum of a normal
operator {lean}`a` that represents $`f \mapsto \langle \xi, f(a)\,\xi \rangle` on continuous
functions. -/
theorem eq_diagMeasure_iff (ξ : H) (μ : Measure (spectrum ℂ a)) [IsFiniteMeasure μ] :
    μ = a.diagMeasure ξ ↔ ∀ f : C(spectrum ℂ a, ℂ), ∫ x, f x ∂μ = ⟪ξ, cfcHom ‹_› f ξ⟫_ℂ := by
  exact (cfcHom (a := a) ‹_›).eq_representationDiagMeasure_iff ξ μ

/-- The total mass of the diagonal measure $`\mu_{\xi}`, as a real number, is $`\|\xi\|^2`. -/
@[simp]
theorem diagMeasure_real_univ (ξ : H) : (a.diagMeasure ξ).real Set.univ = ‖ξ‖ ^ 2 :=
  (cfcHom (a := a) ‹_›).representationDiagMeasure_real_univ ξ

/-- The total mass of the diagonal measure $`\mu_{\xi}` is $`\|\xi\|^2`. -/
@[simp]
theorem diagMeasure_univ (ξ : H) : a.diagMeasure ξ Set.univ = ‖ξ‖ₑ ^ 2 :=
  (cfcHom (a := a) ‹_›).representationDiagMeasure_univ ξ

/-- The diagonal measure $`\mu_{\xi}` computes $`\|f(a)\,\xi\|^2` as the squared $`L^2(\mu_{\xi})`
norm of {lean}`f`: $`\int |f|^2 \, d\mu_{\xi} = \|f(a)\,\xi\|^2`. -/
theorem integral_norm_sq_diagMeasure (ξ : H) (f : C(spectrum ℂ a, ℂ)) :
    ∫ x, ‖f x‖ ^ 2 ∂(a.diagMeasure ξ) = ‖cfcHom ‹_› f ξ‖ ^ 2 :=
  (cfcHom (a := a) ‹_›).integral_norm_sq_representationDiagMeasure ξ f

end ContinuousLinearMap
