/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
import scripts.DocRoles

set_option doc.verso true

/-!
# Fredholm property of first-order operators on the cylinder along families

Let $`D \xi = M(\xi, \partial_s \xi, \partial_t \xi)` be a first-order operator on the cylinder
$`\mathbb{R} \times S^1` with an essentially bounded coefficient field $`M`, realized as
{name}`TauCeti.jetOperator` applied to $`2`, {name}`TauCeti.StripSobolev.stripMeasure` and $`M` on
the Sobolev space $`W^{1,2}(\mathbb{R} \times S^1, V)` with values in
$`L^2(\mathbb{R} \times S^1, W)`. Peetre's argument turns the semi-Fredholm estimate
({name}`TauCeti.CylinderSobolev.HasSemiFredholmEstimate`) into finite-dimensional kernel and closed
range, but not into a finite-dimensional cokernel. This file shows that the cokernel is controlled
along families. The operator depends continuously on $`M` in $`L^{\infty}`
({name}`TauCeti.continuousOn_jetOperator`), so for a family of coefficient fields $`M(x)`,
continuous in $`L^{\infty}` on a preconnected set $`s`, each satisfying a semi-Fredholm estimate,
Fredholmness and the index are constant on $`s`
({forward}`TauCeti.CylinderSobolev.isFredholm_and_index_eq_of_hasSemiFredholmEstimate`). This is the
abstract stability of operators with closed range and finite-dimensional kernel,
{name}`ContinuousOn.isFredholm_of_isPreconnected`, which needs the target
$`L^2(\mathbb{R} \times S^1, W)` to be a Hilbert space, so $`W` is an inner product space. It holds
for the realization of $`D` on any complete subspace of $`L^2` jets
({name}`TauCeti.StripSobolev.isFredholm_and_index_eq_of_isPreconnected`), which also serves the
strip with boundary conditions.

Semi-Fredholm estimates hold for the linearized Floer operators along cylinders asymptotic to
nondegenerate orbits ({module -checked}`TauCeti.Geometry.Symplectic.Floer.SemiFredholm`). By this
file, the Fredholm property and the index of such an operator follow from those of any operator
joined to it by a path of coefficient fields, continuous in $`L^{\infty}`, along which semi-Fredholm
estimates hold, without proving the regularity of weak cokernel elements.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of operators
  $`\partial s + J \partial t + S` on the cylinder.
* T. Kato, _Perturbation Theory for Linear Operators_, second edition, Chapter IV, §5.1.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (stripMeasure isFredholm_and_index_eq_of_isPreconnected)

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [TopologicalSpace X]

/-- *Fredholmness and the index along families of cylinder operators.* Let {lean}`M x` be
essentially bounded coefficient fields, depending continuously on {lean}`x` in $`L^{\infty}` on a
preconnected set {lean}`s`, whose first-order operators
$`D_x \xi = M(x)(\xi, \partial_s \xi, \partial_t \xi)` each satisfy a semi-Fredholm estimate. If the
realization $`D_{x_0} : W^{1,2}(\mathbb{R} \times S^1, V) \to L^2(\mathbb{R} \times S^1, W)` is
Fredholm for one $`x_0 \in s`, then every $`D_x` with $`x \in s` is Fredholm, with the same index.
-/
theorem isFredholm_and_index_eq_of_hasSemiFredholmEstimate [FiniteDimensional ℝ V] {s : Set X}
    (hs : IsPreconnected s) {M : X → ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : ∀ x ∈ s, MemLp (M x) ∞ stripMeasure)
    (hcont : ∀ x ∈ s, Tendsto (fun y ↦ eLpNorm (M y - M x) ∞ stripMeasure) (𝓝[s] x) (𝓝 0))
    (hest : ∀ x ∈ s, ∃ C T, HasSemiFredholmEstimate (M x) C T) {x₀ x : X} (hx₀ : x₀ ∈ s)
    (hx : x ∈ s) (h₀ : ((jetOperator 2 stripMeasure (M x₀)).comp (H1 V).subtypeL).IsFredholm) :
    ((jetOperator 2 stripMeasure (M x)).comp (H1 V).subtypeL).IsFredholm ∧
      ((jetOperator 2 stripMeasure (M x)).comp (H1 V).subtypeL).index =
        ((jetOperator 2 stripMeasure (M x₀)).comp (H1 V).subtypeL).index :=
  isFredholm_and_index_eq_of_isPreconnected hs hM hcont
    (fun z hz ↦ (hest z hz).elim fun _ ⟨_, h⟩ ↦
      finiteDimensional_ker_jetOperator_comp_subtypeL (hM z hz) h)
    (fun z hz ↦ (hest z hz).elim fun _ ⟨_, h⟩ ↦
      isClosed_range_jetOperator_comp_subtypeL (hM z hz) h) hx₀ hx h₀

end TauCeti.CylinderSobolev
