/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.LinearAlgebra.TensorProduct.Homology.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Homology.Image

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology vanishing on every fibre

Let $`R` be a commutative ring, with no reducedness or Noetherian hypothesis, and let
$`M_1 --f-\to M_2 --g-\to M_3` be a complex of $`R`-modules with $`M_2` finite and $`M_3` flat.
Suppose that the homology of the fibre complex
$`\kappa(m) \otimes M_1 \to \kappa(m) \otimes M_2 \to \kappa(m) \otimes M_3` vanishes at every
maximal ideal $`m` of $`R`. Then:

* the map $`M_2 / \operatorname{range}(f) \to M_3` induced by $`g` is injective
  ({forward}`LinearMap.injective_liftQ_of_forall_subsingleton_fiber_homology`), so the homology
  $`H(M_1 \to M_2 \to M_3)` vanishes
  ({forward}`LinearMap.subsingleton_homology_of_forall_subsingleton_fiber_homology`), and so does
  the homology of $`S \otimes M_1 \to S \otimes M_2 \to S \otimes M_3` for every $`R`-algebra $`S`
  ({forward}`LinearMap.subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology`);
* both cokernels $`M_2 / \operatorname{range}(f)` and $`M_3 / \operatorname{range}(g)` are flat
  ({forward}`LinearMap.flat_quotient_range_of_forall_subsingleton_fiber_homology`,
  {forward}`LinearMap.flat_quotient_range_right_of_forall_subsingleton_fiber_homology`). For a
  longer complex $`M_0 \to M_1 \to M_2 \to M_3` with $`M_2` flat,
  {name}`LinearMap.homologyBaseChange_bijective` then shows that the homology at $`M_1` commutes
  with every base change;
* the homology at $`M_3` of a complex $`M_2 \to M_3 \to M_4` continuing it is torsion-free, and so
  is the image in it of a map on homology, since both lie in the flat module
  $`M_3 / \operatorname{range}(g)`
  ({forward}`LinearMap.isTorsionFree_homology_right_of_forall_subsingleton_fiber_homology`,
  {forward}`LinearMap.isTorsionFree_homologyImage_right_of_forall_subsingleton_fiber_homology`);
* the image of a map on homology at $`M_1`, into the homology of any other complex, maps onto the
  corresponding image after every base change
  ({forward}`LinearMap.homologyImageBaseChange_surjective_of_forall_subsingleton_fiber_homology`).

If $`M_3` is projective, the map $`M_2 / \operatorname{range}(f) \to M_3` induced by $`g` has a left
inverse ({forward}`LinearMap.exists_leftInverse_liftQ_of_forall_subsingleton_fiber_homology`), and
both cokernels are projective
({forward}`LinearMap.projective_quotient_range_of_forall_subsingleton_fiber_homology`,
{forward}`LinearMap.projective_quotient_range_right_of_forall_subsingleton_fiber_homology`).

This is the vanishing case of the theorem on cohomology and base change, without the reducedness
that Grauert's theorem ({module -checked}`TauCeti.RingTheory.Spectrum.Prime.Grauert`) needs: when a
bounded complex of finite projective modules computes the cohomology of a proper flat family and of
all its base changes, vanishing of $`H^i` on every fibre makes $`H^i` vanish after every base
change, and makes the formation of $`H^{i-1}` commute with every base change. If the fibres have no
cohomology below degree $`\mathcal{l}`, then $`H^i` vanishes for $`i < \mathcal{l}`, and $`H^l` is
torsion-free.

The key steps are {name}`LinearMap.injective_of_forall_lTensor_residueField_injective` and
{name}`LinearMap.flat_quotient_range_of_forall_lTensor_residueField_injective`: a linear map from a
finite module to a flat module that stays injective after tensoring with every residue field is
injective with flat cokernel. They are applied to the map $`M_2 / \operatorname{range}(f) \to M_3`
induced by $`g`, whose kernel is the homology and which stays injective on every fibre
({forward}`LinearMap.injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology`). For a
projective target, such a map even has a left inverse
({name}`LinearMap.exists_leftInverse_iff_forall_injective_lTensor_residueField`).

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, _Abelian Varieties_, Tata Institute, 1970, §5.
* G. Boxer, V. Pilloni, _Higher Coleman theory_, Proposition 6.9.5.
-/

public section

open TensorProduct Module

namespace LinearMap

section Homology

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂]
  {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

variable (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
  ((ker (g.baseChange I.ResidueField)).map (range (f.baseChange I.ResidueField)).mkQ))

include h

omit [Module.Finite R M₂] in
/-- If the fibre homology vanishes at the maximal ideal $`m`, the map {lean}`M₂ ⧸ range f → M₃`
induced by {lean}`g` stays injective after tensoring with $`\kappa(m)`: its kernel there is the
fibre homology. -/
theorem injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0)
    (I : Ideal R) [I.IsMaximal] :
    Function.Injective (((range f).liftQ g (range_le_ker_iff.2 hfg)).lTensor I.ResidueField) :=
  (injective_baseChange_liftQ_iff _ hfg).2 (h I)

section Flat

variable [Module.Flat R M₃]

/-- *Fibre vanishing: the induced map is injective.* For a complex $`M_1 \to M_2 \to M_3` with
{lean}`M₂` finite and {lean}`M₃` flat whose fibre homology vanishes at every maximal ideal, the map
{lean}`M₂ ⧸ range f → M₃` induced by {lean}`g` is injective. -/
theorem injective_liftQ_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Function.Injective ((range f).liftQ g (range_le_ker_iff.2 hfg)) :=
  injective_of_forall_lTensor_residueField_injective _
    (injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology h hfg)

/-- *Fibre vanishing: homology vanishes.* For a complex $`M_1 \to M_2 \to M_3` with {lean}`M₂`
finite and {lean}`M₃` flat whose fibre homology
$`H(\kappa(m) \otimes M_1 \to \kappa(m) \otimes M_2 \to \kappa(m) \otimes M_3)` vanishes at every
maximal ideal $`m`, the homology $`H(M_1 \to M_2 \to M_3)` vanishes. -/
theorem subsingleton_homology_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Subsingleton ((ker g).map (range f).mkQ) := by
  rw [Submodule.subsingleton_iff_eq_bot, ← Submodule.ker_liftQ _ _ (range_le_ker_iff.2 hfg),
    ker_eq_bot]
  exact injective_liftQ_of_forall_subsingleton_fiber_homology h hfg

/-- *Fibre vanishing: the outgoing cokernel is flat.* For a complex $`M_1 \to M_2 \to M_3` with
{lean}`M₂` finite and {lean}`M₃` flat whose fibre homology vanishes at every maximal ideal, the
cokernel {lean}`M₃ ⧸ range g` is flat. -/
theorem flat_quotient_range_right_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Module.Flat R (M₃ ⧸ range g) := by
  rw [← Submodule.range_liftQ (range f) g (range_le_ker_iff.2 hfg)]
  exact flat_quotient_range_of_forall_lTensor_residueField_injective _
    (injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology h hfg)

/-- *Fibre vanishing: the incoming cokernel is flat.* For a complex $`M_1 \to M_2 \to M_3` with
{lean}`M₂` finite and {lean}`M₃` flat whose fibre homology vanishes at every maximal ideal, the
cokernel {lean}`M₂ ⧸ range f` is flat: the map to {lean}`M₃` induced by {lean}`g` identifies it with
{lean}`range g`, a submodule of {lean}`M₃` with flat quotient. -/
theorem flat_quotient_range_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Module.Flat R (M₂ ⧸ range f) := by
  have := flat_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  have : Module.Flat R (range g) := (range g).flat_of_flat_quotient
  refine .of_linearEquiv (LinearEquiv.ofBijective (quotientRangeToRange hfg)
    ⟨ker_eq_bot.1 ?_, quotientRangeToRange_surjective hfg⟩)
  rw [ker_quotientRangeToRange, ← Submodule.subsingleton_iff_eq_bot]
  exact subsingleton_homology_of_forall_subsingleton_fiber_homology h hfg

/-- *Fibre vanishing: homology vanishes after every base change.* For a complex
$`M_1 \to M_2 \to M_3` with {lean}`M₂` finite and {lean}`M₃` flat whose fibre homology vanishes at
every maximal ideal, the homology of
$`S \otimes_{R} M_1 \to S \otimes_{R} M_2 \to S \otimes_{R} M_3` vanishes for every
{lean}`R`-algebra {lean}`S`. Over a field $`S = \kappa(m)` this is the hypothesis; no reducedness of
{lean}`R` is needed. -/
theorem subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0)
    (S : Type*) [CommRing S] [Algebra R S] :
    Subsingleton ((ker (g.baseChange S)).map (range (f.baseChange S)).mkQ) := by
  have := flat_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  have := subsingleton_homology_of_forall_subsingleton_fiber_homology h hfg
  exact (homologyBaseChange_bijective S hfg).2.subsingleton

/-- *Fibre vanishing: the next homology is torsion-free.* For a complex $`M_1 \to M_2 \to M_3` with
{lean}`M₂` finite and {lean}`M₃` flat whose fibre homology vanishes at every maximal ideal, the
homology at {lean}`M₃` of every complex $`M_2 \to M_3 \to M_4` continuing it is torsion-free: it
lies in the flat module {lean}`M₃ ⧸ range g`. If {lean}`M₃` is finite projective, then so is
{lean}`M₃ ⧸ range g`
({forward}`LinearMap.projective_quotient_range_right_of_forall_subsingleton_fiber_homology`). -/
theorem isTorsionFree_homology_right_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0)
    {M₄ : Type*} [AddCommGroup M₄] [Module R M₄] (k : M₃ →ₗ[R] M₄) :
    IsTorsionFree R ((ker k).map (range g).mkQ) := by
  have := flat_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  infer_instance

/-- *Fibre vanishing: images in the next homology are torsion-free.* For a complex
$`M_1 \to M_2 \to M_3` with {lean}`M₂` finite and {lean}`M₃` flat whose fibre homology vanishes at
every maximal ideal, and for linear maps $`\varphi : N \to M_3` and $`d : N \to N'`, the submodule
{lean}`(ker d).map ((range g).mkQ ∘ₗ φ)` of {lean}`M₃ ⧸ range g` is torsion-free. It is the image of
the map on homology induced by a map of complexes to $`M_2 \to M_3 \to M_4` with middle component
{lean}`φ` ({name}`LinearMap.map_mapQ_map_mkQ_ker`). -/
theorem isTorsionFree_homologyImage_right_of_forall_subsingleton_fiber_homology
    (hfg : g ∘ₗ f = 0) {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] (φ : N →ₗ[R] M₃) (d : N →ₗ[R] N') :
    IsTorsionFree R ((ker d).map ((range g).mkQ ∘ₗ φ)) := by
  have := flat_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  infer_instance

/-- *Fibre vanishing: images of homology specialize onto images.* Let $`M_1 \to M_2 \to M_3` be a
complex with {lean}`M₂` finite and {lean}`M₃` flat whose fibre homology vanishes at every maximal
ideal. For linear maps $`p : P_1 \to P_2` and $`\varphi : M_1 \to P_2`, and every {lean}`R`-algebra
{lean}`S`, the base change of the image {lean}`(ker f).map ((range p).mkQ ∘ₗ φ)` maps onto the image
formed after base change, since {lean}`M₂ ⧸ range f` is flat. For a map of complexes with component
{lean}`φ` from a complex ending in $`M_1 \to M_2` to a complex ending in $`P_1 \to P_2`, this image
is the image of the map on homology at {lean}`M₁` ({name}`LinearMap.map_mapQ_map_mkQ_ker`). -/
theorem homologyImageBaseChange_surjective_of_forall_subsingleton_fiber_homology
    (hfg : g ∘ₗ f = 0) (S : Type*) [CommRing S] [Algebra R S] {P₁ P₂ : Type*} [AddCommGroup P₁]
    [Module R P₁] [AddCommGroup P₂] [Module R P₂] (p : P₁ →ₗ[R] P₂) (φ : M₁ →ₗ[R] P₂) :
    Function.Surjective (homologyImageBaseChange S p φ f) := by
  have := flat_quotient_range_of_forall_subsingleton_fiber_homology h hfg
  exact homologyImageBaseChange_surjective S p φ f

end Flat

section Projective

variable [Module.Projective R M₃]

/-- *Fibre vanishing: the induced map splits.* For a complex $`M_1 \to M_2 \to M_3` with {lean}`M₂`
finite and {lean}`M₃` projective whose fibre homology vanishes at every maximal ideal, the map
{lean}`M₂ ⧸ range f → M₃` induced by {lean}`g` has a left inverse. -/
theorem exists_leftInverse_liftQ_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    ∃ r : M₃ →ₗ[R] M₂ ⧸ range f, r ∘ₗ (range f).liftQ g (range_le_ker_iff.2 hfg) = .id :=
  ((range f).liftQ g _).exists_leftInverse_iff_forall_injective_lTensor_residueField.2
    (injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology h hfg)

/-- *Fibre vanishing: the outgoing cokernel is projective.* For a complex $`M_1 \to M_2 \to M_3`
with {lean}`M₂` finite and {lean}`M₃` projective whose fibre homology vanishes at every maximal
ideal, the cokernel {lean}`M₃ ⧸ range g` is projective: it is a direct summand of {lean}`M₃`. -/
theorem projective_quotient_range_right_of_forall_subsingleton_fiber_homology
    (hfg : g ∘ₗ f = 0) : Module.Projective R (M₃ ⧸ range g) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_liftQ_of_forall_subsingleton_fiber_homology h hfg
  set ψ := (range f).liftQ g (range_le_ker_iff.2 hfg)
  obtain ⟨s, hs⟩ := ((ψ.exact_map_mkQ_range.split_tfae (injective_of_comp_eq_id _ _ hr)
    (range ψ).mkQ_surjective).out 1 2).mpr (show ∃ l, l ∘ₗ ψ = .id from ⟨r, hr⟩)
  have := Module.Projective.of_split s _ hs
  rwa [Submodule.range_liftQ] at this

/-- *Fibre vanishing: the incoming cokernel is projective.* For a complex $`M_1 \to M_2 \to M_3`
with {lean}`M₂` finite and {lean}`M₃` projective whose fibre homology vanishes at every maximal
ideal, the cokernel {lean}`M₂ ⧸ range f` is projective: the map to {lean}`M₃` induced by {lean}`g`
makes it a direct summand of {lean}`M₃`. -/
theorem projective_quotient_range_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Module.Projective R (M₂ ⧸ range f) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_liftQ_of_forall_subsingleton_fiber_homology h hfg
  exact Module.Projective.of_split _ r hr

end Projective

end Homology

end LinearMap
