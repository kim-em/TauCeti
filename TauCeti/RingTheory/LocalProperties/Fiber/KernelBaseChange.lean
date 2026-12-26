/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.TensorKer
public import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

import TauCeti.LinearAlgebra.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomology and base change from the closed fibres

Let $`R` be a commutative ring and $`f \colon M \to N` a linear map from a finite module to a
projective module. For a maximal ideal $`m` with residue field $`\kappa(m)`, the base change map on
kernels is Mathlib's {name}`LinearMap.tensorKer`,
$`\kappa(m) \otimes_{R} \ker f \to \ker (\kappa(m) \otimes f)`. This file proves the theorem on
cohomology and base change over the whole spectrum, from the closed fibres:

* if the base change map is surjective at every maximal ideal, then it is bijective after tensoring
  with every module $`P`, over every $`R`-algebra;
* the base change map is surjective at every maximal ideal exactly when the cokernel
  $`N / \operatorname{range} f` is projective, and then the image $`\operatorname{range} f` is a
  direct summand of $`N`;
* in that case $`M` is projective exactly when $`\ker f` is.

Over a local ring these are
{name (scope := "TauCeti.RingTheory.LocalRing.KernelBaseChange")}`LinearMap.bijective_tensorKer_of_surjective_tensorKer_residueField`
and its companions in {module -checked}`TauCeti.RingTheory.LocalRing.KernelBaseChange`, where the
cokernel is free. Over an arbitrary ring the surjectivity at $`\kappa(m)` says that
$`\kappa(m) \otimes \operatorname{range} f \to \kappa(m) \otimes N` is injective
({name}`LinearMap.surjective_tensorKer_iff`), and the fibrewise splitting criterion
{name}`LinearMap.exists_leftInverse_iff_forall_injective_lTensor_residueField` turns injectivity at
every closed point into a global retraction $`N \to \operatorname{range} f`.

Applied to a complex $`K_0 \to K_1 \to K_2 \to K_3` with $`K_1` finite, $`K_2` finite projective and
$`K_3` projective, with $`f` the map $`K_2 / \operatorname{range} d_1 \to K_3` induced by $`d_2`,
$`\ker f` is the homology at $`K_2` and {forward_lean (ns := LinearMap)}`tensorKer` is the base
change map on homology ({name}`LinearMap.map_ker_lTensor_liftQ`). The results then read as
Hartshorne's Theorem III.12.11 over an affine base for the homology of a complex of finite
projective modules, such as Mumford's complex computing the cohomology of a proper flat family, with
the fibres at the closed points:

* if $`H^i \otimes \kappa(m) \to H^i(K \otimes \kappa(m))` is surjective for every maximal ideal
  $`m`, then $`H^i \otimes P \to H^i(K \otimes P)` is bijective for every $`P`;
* if this holds, the base change maps $`H^{i-1} \otimes \kappa(m) \to H^{i-1}(K \otimes \kappa(m))`
  are all surjective exactly when $`H^i` is projective.

## Main results

* {forward}`LinearMap.projective_quotient_range_of_forall_surjective_tensorKer_residueField` and
  {forward}`LinearMap.projective_range_of_forall_surjective_tensorKer_residueField`: surjectivity at
  every closed fibre makes the cokernel and the image projective.
* {forward}`LinearMap.forall_surjective_tensorKer_residueField_iff_projective_quotient_range`:
  surjectivity at every closed fibre is projectivity of the cokernel.
* {forward}`LinearMap.bijective_tensorKer_of_forall_surjective_tensorKer_residueField`: surjectivity
  at every closed fibre gives bijectivity for every $`P`.
* {forward}`LinearMap.projective_iff_projective_ker_of_forall_surjective_tensorKer_residueField`:
  then $`M` is projective exactly when $`\ker f` is.
* {forward}`LinearMap.forall_surjective_tensorKer_residueField_liftQ_iff_projective_ker_liftQ`: the
  second half of the theorem for a complex.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Theorem III.12.11.
* D. Mumford, _Abelian Varieties_, Tata Institute, 1970, §5.
-/

public section

open TensorProduct

namespace LinearMap

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Module.Finite R M] [Module.Projective R N] (f : M →ₗ[R] N)

/-- *A global retraction onto the image from the closed fibres.* For a linear map $`f : M \to N`
from a finite module to a projective module, if the base change map
$`\kappa(m) \otimes_{R} \ker f \to \ker (\kappa(m) \otimes f)` is surjective at every maximal ideal
$`m`, then the inclusion of {lean}`range f` into {lean}`N` has a left inverse. -/
theorem exists_leftInverse_subtype_range_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) :
    ∃ r : N →ₗ[R] range f, r ∘ₗ (range f).subtype = .id :=
  (exists_leftInverse_iff_forall_injective_lTensor_residueField (range f).subtype).mpr
    fun I _ ↦ (surjective_tensorKer_iff I.ResidueField I.ResidueField f).mp (h I)

/-- *The image is projective when the closed-fibre base change maps are surjective.* For a linear
map $`f : M \to N` from a finite module to a projective module, if
$`\kappa(m) \otimes_{R} \ker f \to \ker (\kappa(m) \otimes f)` is surjective at every maximal ideal
$`m`, then {lean}`range f` is a direct summand of {lean}`N`, hence projective. -/
theorem projective_range_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) :
    Module.Projective R (range f) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_subtype_range_of_forall_surjective_tensorKer_residueField f h
  exact .of_split _ r hr

/-- *The cokernel is projective when the closed-fibre base change maps are surjective.* For a linear
map $`f : M \to N` from a finite module to a projective module, if
$`\kappa(m) \otimes_{R} \ker f \to \ker (\kappa(m) \otimes f)` is surjective at every maximal ideal
$`m`, then {lean}`N ⧸ range f` is a direct summand of {lean}`N`, hence projective. -/
theorem projective_quotient_range_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) :
    Module.Projective R (N ⧸ range f) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_subtype_range_of_forall_surjective_tensorKer_residueField f h
  obtain ⟨s, hs⟩ := (((exact_subtype_mkQ (range f)).split_tfae (range f).injective_subtype
    (range f).mkQ_surjective).out 2 1).mp (Exists.intro r hr)
  exact .of_split s (range f).mkQ hs

/-- *Surjectivity at the closed fibres is projectivity of the cokernel.* For a linear map
$`f : M \to N` from a finite module to a projective module, the base change map
$`\kappa(m) \otimes_{R} \ker f \to \ker (\kappa(m) \otimes f)` is surjective at every maximal ideal
$`m` if and only if the cokernel {lean}`N ⧸ range f` is projective. -/
theorem forall_surjective_tensorKer_residueField_iff_projective_quotient_range :
    (∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) ↔
      Module.Projective R (N ⧸ range f) :=
  ⟨projective_quotient_range_of_forall_surjective_tensorKer_residueField f,
    fun _ _ _ ↦ surjective_tensorKer_of_flat _ _ f⟩

/-- *Cohomology and base change from the closed fibres.* Let $`f : M \to N` be a linear map from a
finite module to a projective module. If the base change map
$`\kappa(m) \otimes_{R} \ker f \to \ker (\kappa(m) \otimes f)` is surjective at every maximal ideal
$`m`, then $`P \otimes_{R} \ker f \to \ker (P \otimes f)` is bijective for every module {lean}`P`
over every {lean}`R`-algebra {lean}`S`. -/
theorem bijective_tensorKer_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField))
    (S P : Type*) [CommRing S] [Algebra R S] [AddCommGroup P] [Module R P] [Module S P]
    [IsScalarTower R S P] :
    Function.Bijective (f.tensorKer S P) := by
  have := projective_quotient_range_of_forall_surjective_tensorKer_residueField f h
  have := projective_range_of_forall_surjective_tensorKer_residueField f h
  exact bijective_tensorKer_of_flat S P f

/-- *Projectivity of the kernel.* Let $`f : M \to N` be a linear map from a finite module to a
projective module such that the base change map
$`\kappa(m) \otimes_{R} \ker f \to \ker (\kappa(m) \otimes f)` is surjective at every maximal ideal
$`m`. Then {lean}`M` is projective if and only if {lean}`ker f` is: the image of {lean}`f` is
projective ({name}`LinearMap.projective_iff_projective_ker_of_projective_range`). -/
theorem projective_iff_projective_ker_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) :
    Module.Projective R M ↔ Module.Projective R (ker f) := by
  have := projective_range_of_forall_surjective_tensorKer_residueField f h
  exact projective_iff_projective_ker_of_projective_range f

variable {K₀ K₁ K₂ K₃ : Type*} [AddCommGroup K₀] [Module R K₀] [AddCommGroup K₁] [Module R K₁]
  [AddCommGroup K₂] [Module R K₂] [AddCommGroup K₃] [Module R K₃] [Module.Finite R K₁]
  [Module.Finite R K₂] [Module.Projective R K₂] [Module.Projective R K₃]
  (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂) (d₂ : K₂ →ₗ[R] K₃)

/-- *Cohomology and base change for a complex, from the closed fibres: the previous degree.* Let
$`K_0 \to K_1 \to K_2 \to K_3` be a complex with differentials {lean}`d₀`, {lean}`d₁`, {lean}`d₂`,
with {lean}`K₁` finite, {lean}`K₂` finite projective and {lean}`K₃` projective. The homology at
{lean}`K₂` is the kernel of the map {lean}`K₂ ⧸ range d₁ → K₃` induced by {lean}`d₂`, and that at
{lean}`K₁` the kernel of the map {lean}`K₁ ⧸ range d₀ → K₂` induced by {lean}`d₁`; for each,
{name}`LinearMap.tensorKer` is the base change map on homology. If the base change maps
$`\kappa(m) \otimes H(K_2) \to H(\kappa(m) \otimes K_2)` are surjective at every maximal ideal $`m`,
then the base change maps $`\kappa(m) \otimes H(K_1) \to H(\kappa(m) \otimes K_1)` are all
surjective if and only if the homology $`H(K_2)` is projective. -/
theorem forall_surjective_tensorKer_residueField_liftQ_iff_projective_ker_liftQ
    (h₀₁ : range d₀ ≤ ker d₁) (h₁₂ : range d₁ ≤ ker d₂)
    (h : ∀ (I : Ideal R) [I.IsMaximal], Function.Surjective
      (((range d₁).liftQ d₂ h₁₂).tensorKer I.ResidueField I.ResidueField)) :
    (∀ (I : Ideal R) [I.IsMaximal], Function.Surjective
        (((range d₀).liftQ d₁ h₀₁).tensorKer I.ResidueField I.ResidueField)) ↔
      Module.Projective R (ker ((range d₁).liftQ d₂ h₁₂)) := by
  rw [forall_surjective_tensorKer_residueField_iff_projective_quotient_range,
    Submodule.range_liftQ,
    projective_iff_projective_ker_of_forall_surjective_tensorKer_residueField _ h]

end LinearMap
