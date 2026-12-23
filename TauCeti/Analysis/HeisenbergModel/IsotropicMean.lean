/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Topology.Algebra.Group.Quotient.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# Means of invariant forms over isotropic quotients

Let $`\beta` be a Heisenberg datum on $`W` with a representation $`\varrho` on a complex normed
space $`X`, and let $`\varphi : A \to W` be a continuous homomorphism whose image is _isotropic_:
$`\beta(\varphi(a), \varphi(b)) = 1` for all $`a, b`. On the image the operators compose without a
phase, $`\varrho(\varphi(a + b)) = \varrho(\varphi(a)) \varrho(\varphi(b))`. For a subgroup
$`\Gamma` of $`A` and a bounded form $`\mathcal{l}` on $`X` with
$`\mathcal{l}(\varrho(\varphi(\gamma)) v) = \mathcal{l}(v)` for $`\gamma \in \Gamma`, the function
$`a \mapsto \mathcal{l}(\varrho(\varphi(a)) v)` is therefore continuous and $`\Gamma`-periodic, and
its mean over $`A / \Gamma` for a finite measure $`\nu` is again a bounded form, of norm at most
$`\nu(A / \Gamma) \|\mathcal{l}\|`. For a probability measure, $`\mathcal{l} - \mathcal{l}_0` at
$`v` is the mean of the differences $`\mathcal{l}(v) - \mathcal{l}(\varrho(\varphi(a)) v)`. For a
right-invariant $`\nu` the mean is invariant under all the operators $`\varrho(\varphi(a))`.

## Main definitions

* {forward}`TauCeti.HeisenbergDatum.Representation.isotropicMean`: the mean
  $`v \mapsto \int \mathcal{l}(\varrho(\varphi(a)) v) \, d\nu(a)` over $`A / \Gamma`, as a bounded
  form.

## Main results

* {forward}`TauCeti.HeisenbergDatum.Representation.map_add_apply`:
  $`\varrho(\varphi(a + b)) = \varrho(\varphi(a)) \varrho(\varphi(b))` on an isotropic image.
* {forward}`TauCeti.HeisenbergDatum.Representation.norm_isotropicMean_le`: the bound
  $`\|\mathcal{l}_0\| \le \nu(A / \Gamma) \|\mathcal{l}\|`.
* {forward}`TauCeti.HeisenbergDatum.Representation.integral_apply_map_out_apply_map`: for a
  right-invariant $`\nu`, finite or not,
  $`\int \mathcal{l}(\varrho(\varphi(a)) (\varrho(\varphi(b)) v)) \, d\nu(a) = \int \mathcal{l}(\varrho(\varphi(a)) v) \, d\nu(a)`.
* {forward}`TauCeti.HeisenbergDatum.Representation.isotropicMean_apply_map`: for a right-invariant
  $`\nu`, the mean $`\mathcal{l}_0` satisfies
  $`\mathcal{l}_0(\varrho(\varphi(a)) v) = \mathcal{l}_0(v)` for every $`a`.
* {forward}`TauCeti.HeisenbergDatum.Representation.norm_sub_isotropicMean_apply_le`: for a
  probability measure, any bound of the differences
  $`\|\mathcal{l} v - \mathcal{l} (\varrho (\varphi a) v)\|` bounds
  $`\|(\mathcal{l} - \mathcal{l}_0) v\|`.

## Provenance

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
https://github.com/lsernau/grh-lean), file
[src/Lib/Weil/DualPair/ShortIsotropicVectors.lean][ShortIsotropicVectors], lines 355-412 (the
source's lemma that rho is additive on adelic points,
[New.Space.isContPeriodic\_ratPoints][ShortIsotropicVectors-373], the
source's lemma producing the subspace mean as a bounded form, the source's lemma that the subspace
mean is invariant under rho) and lines 575-584 (the mean-of-differences step the source's auxiliary
fact writing the difference as a mean, the source's auxiliary fact on the shifted differences in the
proof of [New.Space.exists\_norm\_sub\_subspaceMean\_le][ShortIsotropicVectors-543], which is
{forward (full := TauCeti.HeisenbergDatum.Representation.norm_sub_isotropicMean_apply_le)}`norm_sub_isotropicMean_apply_le`
here). There the subgroup is the adelic points of an isotropic rational subspace of a hermitian
space and the measure is the Haar probability; here the statements are made for any continuous
homomorphism with isotropic image and any finite measure on the quotient.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[ShortIsotropicVectors]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean
[ShortIsotropicVectors-373]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean#L373
[ShortIsotropicVectors-543]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean#L543
-/

public section

open MeasureTheory

namespace TauCeti.HeisenbergDatum.Representation

variable {W A X : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (ϱ : β.Representation X)
  [AddCommGroup A] [TopologicalSpace A] {φ : A →ₜ+ W}

/-- On an isotropic image the operators compose without a phase:
{lean}`ϱ (φ (a + b)) v = ϱ (φ a) (ϱ (φ b) v)`. -/
theorem map_add_apply (hφ : ∀ a b, β (φ a) (φ b) = 1) (a b : A) (v : X) :
    ϱ (φ (a + b)) v = ϱ (φ a) (ϱ (φ b) v) := by
  rw [map_add, ϱ.apply_add_of_apply_eq_one (hφ a b)]

variable {Γ : AddSubgroup A} {ℓ : X →L[ℂ] ℂ}

/-- A form invariant under {lean}`ϱ (φ γ)` for $`\gamma \in \Gamma` gives functions
$`a \mapsto \mathcal{l}(\varrho(\varphi(a)) v)` that are {lean}`Γ`-periodic, on an isotropic image.
-/
theorem apply_map_add_of_mem (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) (a : A) {γ : A} (hγ : γ ∈ Γ) :
    ℓ (ϱ (φ (a + γ)) v) = ℓ (ϱ (φ a) v) := by
  rw [add_comm, ϱ.map_add_apply hφ, hℓ γ hγ]

/-- For a form invariant under $`\varrho(\varphi(\gamma))`, $`\gamma \in \Gamma`, on an isotropic
image, the function $`q \mapsto \mathcal{l}(\varrho(\varphi(a)) v)`, $`a` the representative of
$`q`, is continuous on $`A / \Gamma`. -/
theorem continuous_apply_map_out (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) :
    Continuous fun q : A ⧸ Γ ↦ ℓ (ϱ (φ (Quotient.out q)) v) :=
  QuotientAddGroup.continuous_apply_out
    (ℓ.continuous.comp (ϱ.continuous_apply_apply φ.continuous continuous_const))
    fun a _ hγ ↦ ϱ.apply_map_add_of_mem hφ hℓ v a hγ

variable [MeasurableSpace (A ⧸ Γ)] [OpensMeasurableSpace (A ⧸ Γ)] (ν : Measure (A ⧸ Γ))

section IsFiniteMeasure

variable [IsFiniteMeasure ν]

/-- On an isotropic image, the integrand $`q \mapsto \mathcal{l}(\varrho(\varphi(a)) v)` of the
mean, $`a` the representative of $`q`, is integrable for a finite measure on $`A / \Gamma`. -/
theorem integrable_apply_map_out (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) :
    Integrable (fun q : A ⧸ Γ ↦ ℓ (ϱ (φ (Quotient.out q)) v)) ν :=
  Integrable.of_bound (ϱ.continuous_apply_map_out hφ hℓ v).aestronglyMeasurable (‖ℓ‖ * ‖v‖)
    (.of_forall fun q ↦ (ℓ.le_opNorm _).trans_eq (by rw [ϱ.norm_apply]))

/-- The *mean of an invariant form over an isotropic quotient*: for a continuous homomorphism
$`\varphi : A \to W` with isotropic image, a subgroup {lean}`Γ` of {lean}`A`, a bounded form
{lean}`ℓ` with $`\mathcal{l}(\varrho(\varphi(\gamma)) v) = \mathcal{l}(v)` for $`\gamma \in \Gamma`
and a finite measure {lean}`ν` on $`A / \Gamma`, the bounded form
$`v \mapsto \int \mathcal{l}(\varrho(\varphi(a)) v) \, d\nu(a)`, the integrand being evaluated at a
representative $`a` of each class. -/
noncomputable def isotropicMean (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) : X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun v := ∫ q, ℓ (ϱ (φ (Quotient.out q)) v) ∂ν
      map_add' v w := by
        simp only [map_add]
        exact integral_add (ϱ.integrable_apply_map_out ν hφ hℓ v)
          (ϱ.integrable_apply_map_out ν hφ hℓ w)
      map_smul' c v := by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
    (ν.real Set.univ * ‖ℓ‖) fun v ↦ by
      refine (norm_integral_le_of_norm_le_const (C := ‖ℓ‖ * ‖v‖) (.of_forall fun q ↦
        (ℓ.le_opNorm _).trans_eq (by rw [ϱ.norm_apply]))).trans_eq (by ring)

/-- The mean of an invariant form is the integral
$`\int \mathcal{l}(\varrho(\varphi(a)) v) \, d\nu(a)` over $`A / \Gamma`. -/
@[simp]
theorem isotropicMean_apply (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) :
    ϱ.isotropicMean ν hφ hℓ v = ∫ q, ℓ (ϱ (φ (Quotient.out q)) v) ∂ν := by
  simp [isotropicMean]

/-- The mean of an invariant form has norm at most $`\nu(A / \Gamma) \|\mathcal{l}\|`. -/
theorem norm_isotropicMean_le (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) :
    ‖ϱ.isotropicMean ν hφ hℓ‖ ≤ ν.real Set.univ * ‖ℓ‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

omit [OpensMeasurableSpace (A ⧸ Γ)] [IsFiniteMeasure ν] in
/-- For a right-invariant measure {lean}`ν` on $`A / \Gamma`, finite or not, the integral
$`\int \mathcal{l}(\varrho(\varphi(a)) v) \, d\nu(a)` is unchanged when {lean}`v` is replaced by
{lean}`ϱ (φ b) v`. -/
theorem integral_apply_map_out_apply_map [MeasurableAdd (A ⧸ Γ)] [ν.IsAddRightInvariant]
    (hφ : ∀ a b, β (φ a) (φ b) = 1) (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (b : A) (v : X) :
    ∫ q, ℓ (ϱ (φ (Quotient.out q)) (ϱ (φ b) v)) ∂ν = ∫ q, ℓ (ϱ (φ (Quotient.out q)) v) ∂ν := by
  have h_shift (q : A ⧸ Γ) :
      ℓ (ϱ (φ (Quotient.out q)) (ϱ (φ b) v)) =
        ℓ (ϱ (φ (Quotient.out (q + (b : A ⧸ Γ)))) v) := by
    rw [← ϱ.map_add_apply hφ, QuotientAddGroup.add_mk_eq_mk_out_add,
      QuotientAddGroup.apply_out_mk (f := fun a ↦ ℓ (ϱ (φ a) v))
        fun a _ hγ ↦ ϱ.apply_map_add_of_mem hφ hℓ v a hγ]
  simp only [h_shift]
  exact integral_add_right_eq_self (fun q : A ⧸ Γ ↦ ℓ (ϱ (φ (Quotient.out q)) v)) _

/-- For a right-invariant measure on $`A / \Gamma`, the mean $`\mathcal{l}_0` of an invariant form
is invariant under every operator of the isotropic image:
$`\mathcal{l}_0(\varrho(\varphi(a)) v) = \mathcal{l}_0(v)`. -/
theorem isotropicMean_apply_map [MeasurableAdd (A ⧸ Γ)] [ν.IsAddRightInvariant]
    (hφ : ∀ a b, β (φ a) (φ b) = 1) (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (a : A) (v : X) :
    ϱ.isotropicMean ν hφ hℓ (ϱ (φ a) v) = ϱ.isotropicMean ν hφ hℓ v := by
  simp only [isotropicMean_apply]
  exact ϱ.integral_apply_map_out_apply_map ν hφ hℓ a v

end IsFiniteMeasure

/-- For a probability measure on $`A / \Gamma`, the difference $`\mathcal{l} - \mathcal{l}_0`
between an invariant form and its mean is bounded at {lean}`v` by any bound {lean}`B` of the norms
$`\|\mathcal{l} v - \mathcal{l} (\varrho (\varphi a) v)\|`, $`a \in A`: the complex number
$`(\mathcal{l} - \mathcal{l}_0) v` is the mean of the complex differences
$`\mathcal{l}(v) - \mathcal{l}(\varrho(\varphi(a)) v)`, so its norm is at most the mean of their
norms. -/
theorem norm_sub_isotropicMean_apply_le [IsProbabilityMeasure ν]
    (hφ : ∀ a b, β (φ a) (φ b) = 1) (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) {B : ℝ}
    (hB : ∀ a, ‖ℓ v - ℓ (ϱ (φ a) v)‖ ≤ B) :
    ‖(ℓ - ϱ.isotropicMean ν hφ hℓ) v‖ ≤ B := by
  have h_int : (ℓ - ϱ.isotropicMean ν hφ hℓ) v =
      ∫ q, (ℓ v - ℓ (ϱ (φ (Quotient.out q)) v)) ∂ν := by
    rw [integral_sub (integrable_const _) (ϱ.integrable_apply_map_out ν hφ hℓ v), integral_const,
      probReal_univ, one_smul, _root_.sub_apply, isotropicMean_apply]
  rw [h_int]
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall fun q ↦ hB (Quotient.out q))

end TauCeti.HeisenbergDatum.Representation
