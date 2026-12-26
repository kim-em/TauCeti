/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
public import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.LocalRing.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomology and base change over a local ring

Let $`R` be a local ring with residue field $`\kappa`, and let $`f : M \to N` (an $`R`-linear map)
be a linear map from a finite module to a finite projective module. This file proves the algebraic
theorem on cohomology and base change for the kernel of $`f`, the comparison maps being Mathlib's
{name}`LinearMap.tensorKer`, $`P \otimes_{R} \ker f \to \ker (P \otimes f)`:

* the comparison map for $`P = \kappa` is surjective exactly when the cokernel
  $`N / \operatorname{range} f` is free;
* if it is surjective for $`P = \kappa`, then it is bijective for every module $`P`;
* in that case $`M` is free exactly when $`\ker f` is free.

Applied to a complex $`K_0 \to K_1 \to K_2 \to K_3` with $`K_1` finite and $`K_2`, $`K_3` finite
projective, with $`f` the map $`K_2 / \operatorname{range} d_1 \to K_3` induced by the last
differential, $`\ker f` is the homology at $`K_2`, and $`\ker (P \otimes f)` is the homology of the
complex tensored with $`P` ({name}`LinearMap.map_ker_lTensor_liftQ`), so
{forward_lean (ns := LinearMap)}`tensorKer` is the base change map on homology. The results then
read as Hartshorne's Theorem III.12.11 for the homology of a complex of finite projective modules,
such as Mumford's complex computing the cohomology of the fibres of a proper flat family over the
spectrum of a local ring:

* if the base change map $`H^i \otimes \kappa \to H^i(K \otimes \kappa)` is surjective, then
  $`H^i \otimes P \to H^i(K \otimes P)` is an isomorphism for every $`P`;
* if this holds, the base change map $`H^{i-1} \otimes \kappa \to H^{i-1}(K \otimes \kappa)` is
  surjective exactly when $`H^i` is free
  ({forward}`LinearMap.surjective_tensorKer_residueField_liftQ_iff_free_ker_liftQ`).

No Noetherian hypothesis is needed: finite generation of the source of $`f` is what Nakayama's lemma
uses. The key input is Mathlib's {name}`Module.free_of_lTensor_residueField_injective`: over a local
ring, a module with a finite presentation
$`\operatorname{range} f \to N \to N / \operatorname{range} f` whose first map stays injective after
tensoring with $`\kappa` is free.

## Main results

* {forward}`LinearMap.surjective_tensorKer_residueField_iff_free_quotient_range`:
  $`\kappa \otimes \ker f \to \ker (\kappa \otimes f)` is surjective if and only if
  $`N / \operatorname{range} f` is free.
* {forward}`LinearMap.projective_range_of_surjective_tensorKer_residueField`: if it is surjective,
  then $`\operatorname{range} f` is projective.
* {forward}`LinearMap.bijective_tensorKer_of_surjective_tensorKer_residueField`: if
  $`\kappa \otimes \ker f \to \ker (\kappa \otimes f)` is surjective, then
  $`P \otimes \ker f \to \ker (P \otimes f)` is bijective for every $`P`.
* {forward}`LinearMap.free_iff_free_ker_of_surjective_tensorKer_residueField`: if
  $`\kappa \otimes \ker f \to \ker (\kappa \otimes f)` is surjective, then $`M` is free if and only
  if $`\ker f` is free.
* {forward}`LinearMap.surjective_tensorKer_residueField_liftQ_iff_free_ker_liftQ`: the second half
  of the theorem on cohomology and base change, for a complex of modules.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Theorem III.12.11.
* D. Mumford, _Abelian Varieties_, Tata Institute, 1970, §5.
-/

public section

open TensorProduct IsLocalRing

namespace LinearMap

variable {R : Type*} [CommRing R] [IsLocalRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N] [Module.Projective R N]
  (f : M →ₗ[R] N)

/-- *The base change map to the residue field is surjective exactly when the cokernel is free.* Over
a local ring {lean}`R` with residue field $`\kappa`, for a linear map $`f : M \to N` from a finite
module to a finite projective module, the comparison map
$`\kappa \otimes_{R} \ker f \to \ker (\kappa \otimes f)` is surjective if and only if the cokernel
{lean}`N ⧸ range f` is free. -/
theorem surjective_tensorKer_residueField_iff_free_quotient_range :
    Function.Surjective (f.tensorKer (ResidueField R) (ResidueField R)) ↔
      Module.Free R (N ⧸ range f) := by
  have : Module.Free R N := Module.free_of_projective_of_isLocalRing
  exact ⟨fun h ↦ Module.free_of_lTensor_residueField_injective _ _ (range f).mkQ_surjective
      (exact_subtype_mkQ _) ((surjective_tensorKer_iff _ _ f).mp h),
    fun _ ↦ surjective_tensorKer_of_flat _ _ f⟩

/-- *The image is projective when the base change map to the residue field is surjective.* Over a
local ring {lean}`R` with residue field $`\kappa`, for a linear map $`f : M \to N` from a finite
module to a finite projective module, if $`\kappa \otimes_{R} \ker f \to \ker (\kappa \otimes f)` is
surjective then {lean}`range f` is a direct summand of {lean}`N`, hence projective. -/
theorem projective_range_of_surjective_tensorKer_residueField
    (h : Function.Surjective (f.tensorKer (ResidueField R) (ResidueField R))) :
    Module.Projective R (range f) := by
  have : Module.Free R N := Module.free_of_projective_of_isLocalRing
  obtain ⟨r, hr⟩ := (split_injective_iff_lTensor_residueField_injective (range f).subtype).mpr
    ((surjective_tensorKer_iff _ _ f).mp h)
  exact Module.Projective.of_split _ r hr

/-- *Cohomology and base change: surjectivity at the residue field gives bijectivity.* Over a local
ring {lean}`R` with residue field $`\kappa`, let $`f : M \to N` be a linear map from a finite module
to a finite projective module. If the comparison map
$`\kappa \otimes_{R} \ker f \to \ker (\kappa \otimes f)` is surjective, then
$`P \otimes_{R} \ker f \to \ker (P \otimes f)` is bijective for every module {lean}`P`. -/
theorem bijective_tensorKer_of_surjective_tensorKer_residueField
    (h : Function.Surjective (f.tensorKer (ResidueField R) (ResidueField R)))
    (S P : Type*) [CommRing S] [Algebra R S] [AddCommGroup P] [Module R P] [Module S P]
    [IsScalarTower R S P] :
    Function.Bijective (f.tensorKer S P) := by
  have := (surjective_tensorKer_residueField_iff_free_quotient_range f).mp h
  have := projective_range_of_surjective_tensorKer_residueField f h
  exact bijective_tensorKer_of_flat S P f

/-- *Cohomology and base change: freeness of the kernel.* Over a local ring {lean}`R` with residue
field $`\kappa`, let $`f : M \to N` be a linear map from a finite module to a finite projective
module such that the comparison map $`\kappa \otimes_{R} \ker f \to \ker (\kappa \otimes f)` is
surjective. Then {lean}`M` is free if and only if {lean}`ker f` is free: the image of {lean}`f` is
projective, so $`M \cong \ker f \times \operatorname{range} f`. -/
theorem free_iff_free_ker_of_surjective_tensorKer_residueField
    (h : Function.Surjective (f.tensorKer (ResidueField R) (ResidueField R))) :
    Module.Free R M ↔ Module.Free R (ker f) := by
  have := projective_range_of_surjective_tensorKer_residueField f h
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := (projective_iff_projective_ker_of_projective_range f).mp inferInstance
    -- `ker f` is a direct summand of the finite module `M`, hence finite.
    obtain ⟨r, hr⟩ := exists_leftInverse_subtype_ker_of_projective_range f
    have : Module.Finite R (ker f) := .of_surjective r fun x ↦ ⟨x, LinearMap.congr_fun hr x⟩
    exact Module.free_of_projective_of_isLocalRing
  · have := (projective_iff_projective_ker_of_projective_range f).mpr inferInstance
    exact Module.free_of_projective_of_isLocalRing

variable {K₀ K₁ K₂ K₃ : Type*} [AddCommGroup K₀] [Module R K₀] [AddCommGroup K₁] [Module R K₁]
  [AddCommGroup K₂] [Module R K₂] [AddCommGroup K₃] [Module R K₃] [Module.Finite R K₁]
  [Module.Finite R K₂] [Module.Projective R K₂] [Module.Finite R K₃] [Module.Projective R K₃]
  (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂) (d₂ : K₂ →ₗ[R] K₃)

/-- *Cohomology and base change for a complex: the previous degree.* Over a local ring {lean}`R`
with residue field $`\kappa`, let $`K_0 \to K_1 \to K_2 \to K_3` be a complex with differentials
{lean}`d₀`, {lean}`d₁`, {lean}`d₂`, with {lean}`K₁` finite and {lean}`K₂`, {lean}`K₃` finite
projective. The homology at {lean}`K₂` is the kernel of the map {lean}`K₂ ⧸ range d₁ → K₃` induced
by {lean}`d₂`, and that at {lean}`K₁` the kernel of the map {lean}`K₁ ⧸ range d₀ → K₂` induced by
{lean}`d₁`; for each, {name}`LinearMap.tensorKer` is the base change map on homology. If the base
change map $`\kappa \otimes H(K_2) \to H(\kappa \otimes K_2)` is surjective, then the base change
map $`\kappa \otimes H(K_1) \to H(\kappa \otimes K_1)` is surjective if and only if the homology
$`H(K_2)` is free. -/
theorem surjective_tensorKer_residueField_liftQ_iff_free_ker_liftQ (h₀₁ : range d₀ ≤ ker d₁)
    (h₁₂ : range d₁ ≤ ker d₂)
    (h : Function.Surjective
      (((range d₁).liftQ d₂ h₁₂).tensorKer (ResidueField R) (ResidueField R))) :
    Function.Surjective
        (((range d₀).liftQ d₁ h₀₁).tensorKer (ResidueField R) (ResidueField R)) ↔
      Module.Free R (ker ((range d₁).liftQ d₂ h₁₂)) := by
  rw [surjective_tensorKer_residueField_iff_free_quotient_range, Submodule.range_liftQ,
    free_iff_free_ker_of_surjective_tensorKer_residueField _ h]

end LinearMap
