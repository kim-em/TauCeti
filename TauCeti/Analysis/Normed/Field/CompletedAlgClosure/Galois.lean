/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Basic
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.Topology.Algebra.UniformRing

import TauCeti.FieldTheory.KrullTopology
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import Mathlib.Topology.MetricSpace.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois automorphisms of the completed algebraic closure

Let $`K` be a field complete for a nontrivial ultrametric absolute value, $`K^{\mathrm{alg}}` its
algebraic closure with the spectral norm and $`C` the completion of $`K^{\mathrm{alg}}`. Every
$`\sigma \in G_K` is an isometry of $`K^{\mathrm{alg}}` ({name}`AlgHom.isometry`), so it extends to
a continuous $`K`-algebra automorphism $`\sigma_C` of $`C`. This file proves that
$`\sigma \mapsto \sigma_C` identifies $`G_K` with the continuous $`K`-algebra automorphisms of $`C`,
compatibly with composition, and that the action map $`G_K \times C \to C` is jointly continuous for
the Krull topology.

## Main definitions

* {forward}`TauCeti.SpectralAlgClosure.absoluteGaloisGroupEquiv` applied to $`K`: $`G_K` as the
  $`K`-algebra automorphisms of $`K^{\mathrm{alg}}`, transported along
  {name}`TauCeti.SpectralAlgClosure.algEquiv` applied to $`K`.
* {forward}`Field.absoluteGaloisGroup.toContinuousAlgEquiv` applied to $`\sigma`: the extension
  $`\sigma_C` of $`\sigma \in G_K`, a continuous $`K`-algebra automorphism of $`C`
  ({name}`ContinuousAlgEquiv`).

## Main results

* {forward}`Field.absoluteGaloisGroup.toContinuousAlgEquiv_coe`: $`\sigma_C` extends $`\sigma`.
* {forward}`Field.absoluteGaloisGroup.eq_toContinuousAlgEquiv_of_continuous`: $`\sigma_C` is the
  unique continuous map $`C \to C` extending $`\sigma`.
* {forward}`Field.absoluteGaloisGroup.toContinuousAlgEquiv_mul`,
  {forward (full := Field.absoluteGaloisGroup.toContinuousAlgEquiv_one)}`toContinuousAlgEquiv_one`,
  {forward (full := Field.absoluteGaloisGroup.toContinuousAlgEquiv_symm)}`toContinuousAlgEquiv_symm`:
  $`(\sigma\tau)_C = \sigma_C \circ \tau_C`, $`1_C = id` and $`(\sigma_C)^{-1} = (\sigma^{-1})_C`.
* {forward}`Field.absoluteGaloisGroup.isometry_toContinuousAlgEquiv`: $`\sigma_C` is an isometry.
* {forward}`ContinuousAlgHom.exists_eq_absoluteGaloisGroup_toContinuousAlgEquiv`: every continuous
  $`K`-algebra endomorphism of $`C` is some $`\sigma_C`.
* {forward}`Field.absoluteGaloisGroup.continuous_toContinuousAlgEquiv_apply`:
  $`(\sigma, x) \mapsto \sigma_C x` is jointly continuous.
* {forward}`TauCeti.CompletedAlgClosure.exists_galois_continuousAut_equiv`:
  $`G_K \cong \operatorname{Aut}_{\mathrm{cont}}(C/K)`: the map $`\sigma \mapsto \sigma_C` extends
  $`\sigma`, respects composition, is bijective, and the action of $`G_K` on $`C` is jointly
  continuous.

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
-/

public section

noncomputable section

namespace TauCeti

universe u

/-- The group isomorphism between the absolute Galois group $`G_K` and the group of
{lean}`K`-algebra automorphisms of {lean}`SpectralAlgClosure K`. {lean}`Field.absoluteGaloisGroup K`
is by definition {lean}`AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`
({name}`Field.absoluteGaloisGroup.toAlgEquiv`), and this transports it along the canonical
isomorphism {lean}`SpectralAlgClosure.algEquiv K`. -/
def SpectralAlgClosure.absoluteGaloisGroupEquiv (K : Type u) [Field K] :
    Field.absoluteGaloisGroup K ≃* (SpectralAlgClosure K ≃ₐ[K] SpectralAlgClosure K) :=
  Field.absoluteGaloisGroup.toAlgEquiv.trans (AlgEquiv.autCongr (SpectralAlgClosure.algEquiv K))

/-- {lean}`SpectralAlgClosure.absoluteGaloisGroupEquiv K σ` acts as {lean}`σ` through the canonical
isomorphism {lean}`SpectralAlgClosure.algEquiv K`. -/
@[simp]
theorem SpectralAlgClosure.absoluteGaloisGroupEquiv_apply (K : Type u) [Field K]
    (σ : Field.absoluteGaloisGroup K) (x : SpectralAlgClosure K) :
    absoluteGaloisGroupEquiv K σ x = algEquiv K (σ.toAlgHom ((algEquiv K).symm x)) :=
  (rfl)

/-- The inverse of {lean}`SpectralAlgClosure.absoluteGaloisGroupEquiv K` transports an automorphism
of {lean}`SpectralAlgClosure K` back along {lean}`SpectralAlgClosure.algEquiv K`. -/
@[simp]
theorem SpectralAlgClosure.absoluteGaloisGroupEquiv_symm_apply (K : Type u) [Field K]
    (φ : SpectralAlgClosure K ≃ₐ[K] SpectralAlgClosure K) (x : AlgebraicClosure K) :
    ((absoluteGaloisGroupEquiv K).symm φ).toAlgHom x = (algEquiv K).symm (φ (algEquiv K x)) :=
  (rfl)

/-- {lean}`SpectralAlgClosure.absoluteGaloisGroupEquiv K σ` is {lean}`σ` on the underlying type of
{lean}`AlgebraicClosure K`, the boundary between $`G_K` and the automorphisms of the normed synonym.
-/
theorem SpectralAlgClosure.absoluteGaloisGroupEquiv_apply_eq_toAlgHom (K : Type u) [Field K]
    (σ : Field.absoluteGaloisGroup K) (x : SpectralAlgClosure K) :
    absoluteGaloisGroupEquiv K σ x = σ.toAlgHom x := by
  rw [absoluteGaloisGroupEquiv_apply, algEquiv_symm_apply, algEquiv_apply]

/-- {lean}`SpectralAlgClosure.absoluteGaloisGroupEquiv K` is continuous for the Krull topologies. -/
theorem SpectralAlgClosure.continuous_absoluteGaloisGroupEquiv (K : Type u) [Field K] :
    Continuous (absoluteGaloisGroupEquiv K) :=
  -- `Field.absoluteGaloisGroup K` carries the Krull topology of `AlgebraicClosure K / K`, so the
  -- first factor `Field.absoluteGaloisGroup.toAlgEquiv` is the identity.
  continuous_autCongr_algEquiv K

end TauCeti

namespace Field.absoluteGaloisGroup

open TauCeti UniformSpace SpectralAlgClosure

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- The extension $`\sigma_C`, a continuous $`K`-algebra automorphism of $`C`
({name}`ContinuousAlgEquiv`), of an element {lean}`σ` of the absolute Galois group of
{lean}`K` to the completed algebraic closure $`C` = {lean}`CompletedAlgClosure K`: the completion
{name}`AlgEquiv.completion` of {lean}`σ`, which is an isometry of $`K^{\mathrm{alg}}`
({name}`AlgHom.isometry`).
-/
def toContinuousAlgEquiv (σ : Field.absoluteGaloisGroup K) :
    CompletedAlgClosure K ≃A[K] CompletedAlgClosure K :=
  (absoluteGaloisGroupEquiv K σ).completion

/-- $`\sigma_C` is the completion {name}`AlgEquiv.completion` of {lean}`σ`, viewed as an
automorphism of {lean}`SpectralAlgClosure K`. -/
theorem toContinuousAlgEquiv_eq_completion (σ : Field.absoluteGaloisGroup K) :
    σ.toContinuousAlgEquiv = (absoluteGaloisGroupEquiv K σ).completion :=
  (rfl)

/-- $`\sigma_C` is the completion of {lean}`σ`. -/
theorem toContinuousAlgEquiv_apply (σ : Field.absoluteGaloisGroup K)
    (x : CompletedAlgClosure K) :
    σ.toContinuousAlgEquiv x = Completion.map (absoluteGaloisGroupEquiv K σ) x :=
  (absoluteGaloisGroupEquiv K σ).completion_apply x

/-- $`\sigma_C` extends {lean}`σ`. -/
@[simp]
theorem toContinuousAlgEquiv_coe (σ : Field.absoluteGaloisGroup K) (x : SpectralAlgClosure K) :
    σ.toContinuousAlgEquiv x = ((absoluteGaloisGroupEquiv K σ) x : CompletedAlgClosure K) :=
  (absoluteGaloisGroupEquiv K σ).completion_coe x

/-- *Uniqueness of the extension*: a continuous map $`C \to C` extending {lean}`σ` is $`\sigma_C`.
-/
theorem eq_toContinuousAlgEquiv_of_continuous (σ : Field.absoluteGaloisGroup K)
    {f : CompletedAlgClosure K → CompletedAlgClosure K} (hf : Continuous f)
    (h : ∀ x : SpectralAlgClosure K,
      f x = ((absoluteGaloisGroupEquiv K σ) x : CompletedAlgClosure K)) :
    f = σ.toContinuousAlgEquiv :=
  (absoluteGaloisGroupEquiv K σ).eq_completion_of_continuous hf h

/-- $`\sigma \mapsto \sigma_C` is compatible with composition:
$`(\sigma\tau)_C = \sigma_C \circ \tau_C`. -/
theorem toContinuousAlgEquiv_mul (σ τ : Field.absoluteGaloisGroup K) :
    (σ * τ).toContinuousAlgEquiv = τ.toContinuousAlgEquiv.trans σ.toContinuousAlgEquiv :=
  (congrArg AlgEquiv.completion (map_mul (absoluteGaloisGroupEquiv K) σ τ)).trans
    (AlgEquiv.completion_trans _ _)

/-- $`(\sigma\tau)_C(x) = \sigma_C(\tau_C(x))`. -/
@[simp]
theorem toContinuousAlgEquiv_mul_apply (σ τ : Field.absoluteGaloisGroup K)
    (x : CompletedAlgClosure K) :
    (σ * τ).toContinuousAlgEquiv x = σ.toContinuousAlgEquiv (τ.toContinuousAlgEquiv x) := by
  rw [toContinuousAlgEquiv_mul, ContinuousAlgEquiv.trans_apply]

/-- The extension of the identity is the identity. -/
@[simp]
theorem toContinuousAlgEquiv_one :
    (1 : Field.absoluteGaloisGroup K).toContinuousAlgEquiv =
      ContinuousAlgEquiv.refl K (CompletedAlgClosure K) :=
  (congrArg AlgEquiv.completion (map_one (absoluteGaloisGroupEquiv K))).trans
    AlgEquiv.completion_refl

/-- The inverse of $`\sigma_C` is the extension of $`\sigma^{-1}`. -/
@[simp]
theorem toContinuousAlgEquiv_symm (σ : Field.absoluteGaloisGroup K) :
    σ.toContinuousAlgEquiv.symm = σ⁻¹.toContinuousAlgEquiv :=
  ContinuousAlgEquiv.ext <| funext fun x ↦ by
    rw [ContinuousAlgEquiv.symm_apply_eq, ← toContinuousAlgEquiv_mul_apply, mul_inv_cancel,
      toContinuousAlgEquiv_one, ContinuousAlgEquiv.refl_apply]

/-- $`(\sigma_C)^{-1} x = (\sigma^{-1})_C x`. -/
theorem toContinuousAlgEquiv_symm_apply (σ : Field.absoluteGaloisGroup K)
    (x : CompletedAlgClosure K) :
    σ.toContinuousAlgEquiv.symm x = σ⁻¹.toContinuousAlgEquiv x := by
  rw [toContinuousAlgEquiv_symm]

/-- $`\sigma_C` is an isometry. -/
theorem isometry_toContinuousAlgEquiv (σ : Field.absoluteGaloisGroup K) :
    Isometry σ.toContinuousAlgEquiv :=
  (absoluteGaloisGroupEquiv K σ).isometry_completion

/-- $`\sigma_C` preserves the norm. -/
@[simp]
theorem norm_toContinuousAlgEquiv (σ : Field.absoluteGaloisGroup K) (x : CompletedAlgClosure K) :
    ‖σ.toContinuousAlgEquiv x‖ = ‖x‖ :=
  (absoluteGaloisGroupEquiv K σ).norm_completion x

/-- $`\sigma \mapsto \sigma_C` is injective: $`\sigma_C` restricts to $`\sigma` on
$`K^{\mathrm{alg}}`. -/
theorem toContinuousAlgEquiv_injective :
    Function.Injective (toContinuousAlgEquiv (K := K)) :=
  AlgEquiv.completion_injective.comp (absoluteGaloisGroupEquiv K).injective

/-- *Every continuous {lean}`K`-algebra endomorphism of $`C` is some $`\sigma_C`.* -/
theorem _root_.ContinuousAlgHom.exists_eq_absoluteGaloisGroup_toContinuousAlgEquiv
    (τ : CompletedAlgClosure K →A[K] CompletedAlgClosure K) :
    ∃ σ : Field.absoluteGaloisGroup K, ⇑τ = σ.toContinuousAlgEquiv :=
  -- `τ` preserves the normal subextension `K^alg` of `C / K`; its restriction is `σ`.
  ⟨(absoluteGaloisGroupEquiv K).symm
      ((τ : CompletedAlgClosure K →ₐ[K] CompletedAlgClosure K).restrictNormal'
        (SpectralAlgClosure K)),
    eq_toContinuousAlgEquiv_of_continuous _ τ.continuous fun a ↦ by
      rw [MulEquiv.apply_symm_apply]
      exact ((τ : CompletedAlgClosure K →ₐ[K] CompletedAlgClosure K).restrictNormal_commutes
        (SpectralAlgClosure K) a).symm⟩

/-- Every continuous {lean}`K`-algebra automorphism of $`C` is some $`\sigma_C`. -/
theorem toContinuousAlgEquiv_surjective :
    Function.Surjective (toContinuousAlgEquiv (K := K)) := fun τ ↦
  (ContinuousAlgHom.exists_eq_absoluteGaloisGroup_toContinuousAlgEquiv
    (τ : CompletedAlgClosure K →A[K] CompletedAlgClosure K)).imp
    fun _ h ↦ ContinuousAlgEquiv.ext h.symm

/-- $`\sigma \mapsto \sigma_C` is a bijection from $`G_K` onto the continuous {lean}`K`-algebra
automorphisms of $`C`. -/
theorem toContinuousAlgEquiv_bijective :
    Function.Bijective (toContinuousAlgEquiv (K := K)) :=
  ⟨toContinuousAlgEquiv_injective, toContinuousAlgEquiv_surjective⟩

/-- *Joint continuity*: the action map $`G_K \times C \to C`, $`(\sigma, x) \mapsto \sigma_C x`, is
continuous for the Krull topology. Each $`\sigma_C` is an isometry, and on the dense subset
$`K^{\mathrm{alg}}` the orbit maps are locally constant
({name}`IsIntegral.isLocallyConstant_apply`). -/
theorem continuous_toContinuousAlgEquiv_apply :
    Continuous fun p : Field.absoluteGaloisGroup K × CompletedAlgClosure K ↦
      p.1.toContinuousAlgEquiv p.2 := by
  refine continuous_prod_of_dense_continuous_lipschitzWith' _ 1 Completion.denseRange_coe
    (fun σ ↦ (isometry_toContinuousAlgEquiv σ).lipschitzWith) ?_
  rintro _ ⟨a, rfl⟩
  simp only [toContinuousAlgEquiv_coe]
  exact (Completion.continuous_coe _).comp <|
    (Algebra.IsIntegral.isIntegral (R := K) a).isLocallyConstant_apply.continuous.comp
      (continuous_absoluteGaloisGroupEquiv K)

end Field.absoluteGaloisGroup

namespace TauCeti.CompletedAlgClosure

open Field.absoluteGaloisGroup

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- *$`G_K \cong \operatorname{Aut}_{\mathrm{cont}}(C/K)`* (de Jong–van der Put, §3.6). Let
{lean}`K` be a field complete for a nontrivial ultrametric absolute value, of any characteristic.
The map $`\sigma \mapsto \sigma_C` from the absolute Galois group of {lean}`K` to the continuous
{lean}`K`-algebra automorphisms of the completed algebraic closure $`C` extends $`\sigma` on
$`K^{\mathrm{alg}}`, is compatible with composition and bijective, and the action map
$`G_K \times C \to C` is jointly continuous. Mathlib's {name}`ContinuousAlgEquiv` has no group
structure, so the group law is stated as composition. -/
theorem exists_galois_continuousAut_equiv :
    ∃ e : Field.absoluteGaloisGroup K → (CompletedAlgClosure K ≃A[K] CompletedAlgClosure K),
      (∀ (σ : Field.absoluteGaloisGroup K) (x : SpectralAlgClosure K),
        e σ (algebraMap (SpectralAlgClosure K) (CompletedAlgClosure K) x) =
          algebraMap (SpectralAlgClosure K) (CompletedAlgClosure K) (σ.toAlgHom x)) ∧
      (∀ (σ τ : Field.absoluteGaloisGroup K) (x : CompletedAlgClosure K),
        e (σ * τ) x = e σ (e τ x)) ∧
      Function.Bijective e ∧
      Continuous (fun p : Field.absoluteGaloisGroup K × CompletedAlgClosure K ↦ e p.1 p.2) :=
  ⟨toContinuousAlgEquiv, fun σ x ↦ by
      rw [UniformSpace.Completion.algebraMap_def, Algebra.algebraMap_self_apply,
        toContinuousAlgEquiv_coe, SpectralAlgClosure.absoluteGaloisGroupEquiv_apply_eq_toAlgHom]
      -- The right side is the coercion `K^alg → C` of `σ x`.
      rfl,
    toContinuousAlgEquiv_mul_apply,
    toContinuousAlgEquiv_bijective, continuous_toContinuousAlgEquiv_apply⟩

end TauCeti.CompletedAlgClosure
