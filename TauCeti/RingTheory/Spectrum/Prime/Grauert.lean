/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.LinearAlgebra.TensorProduct.Homology.Basic

import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.Reduced.Basic
import TauCeti.RingTheory.Flat.Reduced.ConstantRank
import TauCeti.RingTheory.Spectrum.Prime.Semicontinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Grauert's theorem for complexes of modules

Let $`R` be a reduced ring and $`M_1 --f-\to M_2 --g-\to M_3` a complex of $`R`-modules with $`M_2`
finite and $`M_3` finite projective. Suppose that the dimension of the fibre homology

$`p \mapsto \dim H(\kappa(p) \otimes M_1 \to \kappa(p) \otimes M_2 \to \kappa(p) \otimes M_3)`

is a locally constant function on $`\operatorname{Spec} R`. Then the homology
$`H = H(M_1 \to M_2 \to M_3)` is flat
({forward}`LinearMap.flat_homology_of_isLocallyConstant_finrank_fiber_homology`) and finite
({forward}`LinearMap.finite_homology_of_isLocallyConstant_finrank_fiber_homology`), and projective
when $`M_1` is finite and $`M_2` finitely presented
({forward}`LinearMap.projective_homology_of_isLocallyConstant_finrank_fiber_homology`). Its
formation commutes with every base change: for every $`R`-algebra $`S` the base change map
$`S \otimes_{R} H \to H(S \otimes_{R} M_1 \to S \otimes_{R} M_2 \to S \otimes_{R} M_3)` is bijective
({forward}`LinearMap.homologyBaseChange_bijective_of_isLocallyConstant_finrank_fiber_homology`). In
particular the rank of $`H` at $`p` is the dimension of the fibre homology at $`p`
({forward}`LinearMap.rankAtStalk_homology_eq_finrank_fiber_homology`).

Moreover the cokernel $`M_2 / \operatorname{range}(f)` is flat
({forward}`LinearMap.flat_quotient_range_of_isLocallyConstant_finrank_fiber_homology`). For a longer
complex $`M_0 \to M_1 \to M_2 \to M_3` with $`M_2` flat,
{name}`LinearMap.homologyBaseChange_bijective` then shows that the homology at $`M_1` also commutes
with every base change.

When a bounded complex of finite projective modules computes the cohomology of a proper flat family
over $`\operatorname{Spec} R` and of all its base changes, this is Grauert's theorem: if $`R` is
reduced and the dimension of $`H^i` on the fibres is locally constant, then the $`i`th higher direct
image is locally free and commutes with base change, and the $`(i - 1)`st higher direct image also
commutes with base change.

The proof: at each prime the fibre homology dimension plus $`\dim \kappa(p) \otimes M_3` is the sum
of the fibre dimensions of the two cokernels $`M_2 / \operatorname{range}(f)` and
$`M_3 / \operatorname{range}(g)` ({name}`LinearMap.finrank_fiber_homology_add_finrank_fiber`). The
rank of $`M_3` is locally constant, so the sum of these two upper semicontinuous functions is
locally constant, hence so is each summand
({name}`LinearMap.isLocallyConstant_finrank_fiber_quotient_range`). Over a reduced ring a finite
module with locally constant fibre dimension is flat
({name}`Module.flat_of_isLocallyConstant_finrank_fiber`), so both cokernels are flat, and the
results of {module}`TauCeti.LinearAlgebra.TensorProduct.Homology.Basic` apply.

## References

* D. Mumford, _Abelian Varieties_, §5, Corollary 2.
* R. Hartshorne, _Algebraic Geometry_, Theorem III.12.9.
-/

public section

open TensorProduct Module

namespace LinearMap

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂] [Module.Finite R M₃]
  [Module.Projective R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

variable [IsReduced R]

/-- *The incoming cokernel is flat.* Over a reduced ring, for a complex $`M_1 \to M_2 \to M_3` with
{lean}`M₂` finite and {lean}`M₃` finite projective whose fibre homology has locally constant
dimension, the cokernel {lean}`M₂ ⧸ range f` is flat. -/
theorem flat_quotient_range_of_isLocallyConstant_finrank_fiber_homology (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((ker (g.baseChange p.asIdeal.ResidueField)).map
        (range (f.baseChange p.asIdeal.ResidueField)).mkQ)) :
    Module.Flat R (M₂ ⧸ range f) :=
  flat_of_isLocallyConstant_finrank_fiber _ (isLocallyConstant_finrank_fiber_quotient_range hfg h).1

/-- Under the hypotheses of Grauert's theorem, the image {lean}`range g` is projective and finitely
presented, as a direct summand of {lean}`M₃`. -/
private theorem projective_range (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((ker (g.baseChange p.asIdeal.ResidueField)).map
        (range (f.baseChange p.asIdeal.ResidueField)).mkQ)) :
    Module.Projective R (range g) ∧ Module.FinitePresentation R (range g) := by
  have := Module.finitePresentation_of_projective R M₃
  have := g.projective_quotient_range_of_isLocallyConstant
    (isLocallyConstant_finrank_fiber_quotient_range hfg h).2
  have : Module.FinitePresentation R (range g) :=
    Module.finitePresentation_of_projective_of_exact _ _ (Submodule.injective_subtype _)
      (range g).mkQ_surjective (exact_subtype_mkQ _)
  have := (range g).flat_of_flat_quotient
  exact ⟨Module.Flat.projective_of_finitePresentation, inferInstance⟩

/-- *Grauert's theorem: homology is flat.* Over a reduced ring, for a complex $`M_1 \to M_2 \to M_3`
with {lean}`M₂` finite and {lean}`M₃` finite projective whose fibre homology has locally constant
dimension, the homology at {lean}`M₂` is flat. -/
theorem flat_homology_of_isLocallyConstant_finrank_fiber_homology (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((ker (g.baseChange p.asIdeal.ResidueField)).map
        (range (f.baseChange p.asIdeal.ResidueField)).mkQ)) :
    Module.Flat R ((ker g).map (range f).mkQ) :=
  have := flat_quotient_range_of_isLocallyConstant_finrank_fiber_homology hfg h
  have := (projective_range hfg h).1
  flat_homology hfg

/-- *Grauert's theorem: homology is finite.* Over a reduced ring, for a complex
$`M_1 \to M_2 \to M_3` with {lean}`M₂` finite and {lean}`M₃` finite projective whose fibre homology
has locally constant dimension, the homology at {lean}`M₂` is a finite module. -/
theorem finite_homology_of_isLocallyConstant_finrank_fiber_homology (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((ker (g.baseChange p.asIdeal.ResidueField)).map
        (range (f.baseChange p.asIdeal.ResidueField)).mkQ)) :
    Module.Finite R ((ker g).map (range f).mkQ) :=
  have := (projective_range hfg h).2
  finite_homology hfg

/-- *Grauert's theorem: homology commutes with base change.* Over a reduced ring, for a complex
$`M_1 \to M_2 \to M_3` with {lean}`M₂` finite and {lean}`M₃` finite projective whose fibre homology
has locally constant dimension, the base change map
$`S \otimes_{R} H(M_1 \to M_2 \to M_3) \to H(S \otimes_{R} M_1 \to S \otimes_{R} M_2 \to S \otimes_{R} M_3)`
is bijective for every {lean}`R`-algebra {lean}`S`. -/
theorem homologyBaseChange_bijective_of_isLocallyConstant_finrank_fiber_homology
    (S : Type*) [CommRing S] [Algebra R S] (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((ker (g.baseChange p.asIdeal.ResidueField)).map
        (range (f.baseChange p.asIdeal.ResidueField)).mkQ)) :
    Function.Bijective (homologyBaseChange S f g) :=
  have := g.projective_quotient_range_of_isLocallyConstant
    (isLocallyConstant_finrank_fiber_quotient_range hfg h).2
  homologyBaseChange_bijective S hfg

/-- *Grauert's theorem: the rank of homology.* Over a reduced ring, for a complex
$`M_1 \to M_2 \to M_3` with {lean}`M₂` finite and {lean}`M₃` finite projective whose fibre homology
has locally constant dimension, the rank of the homology at {lean}`M₂` at a prime {lean}`p` is the
dimension of the fibre homology at {lean}`p`. -/
theorem rankAtStalk_homology_eq_finrank_fiber_homology (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((ker (g.baseChange p.asIdeal.ResidueField)).map
        (range (f.baseChange p.asIdeal.ResidueField)).mkQ)) (p : PrimeSpectrum R) :
    rankAtStalk ((ker g).map (range f).mkQ) p = finrank p.asIdeal.ResidueField
      ((ker (g.baseChange p.asIdeal.ResidueField)).map
        (range (f.baseChange p.asIdeal.ResidueField)).mkQ) := by
  have := flat_homology_of_isLocallyConstant_finrank_fiber_homology hfg h
  have := finite_homology_of_isLocallyConstant_finrank_fiber_homology hfg h
  rw [rankAtStalk_eq]
  exact (LinearEquiv.ofBijective _
    (homologyBaseChange_bijective_of_isLocallyConstant_finrank_fiber_homology _ hfg h)).finrank_eq

omit [Module.Finite R M₂] in
/-- *Grauert's theorem: homology is projective.* Over a reduced ring, for a complex
$`M_1 \to M_2 \to M_3` with {lean}`M₁` finite, {lean}`M₂` finitely presented and {lean}`M₃` finite
projective whose fibre homology has locally constant dimension, the homology at {lean}`M₂` is
projective. It is also finite, by
{name}`LinearMap.finite_homology_of_isLocallyConstant_finrank_fiber_homology`, so it is a finite
projective module. -/
theorem projective_homology_of_isLocallyConstant_finrank_fiber_homology [Module.Finite R M₁]
    [Module.FinitePresentation R M₂] (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((ker (g.baseChange p.asIdeal.ResidueField)).map
        (range (f.baseChange p.asIdeal.ResidueField)).mkQ)) :
    Module.Projective R ((ker g).map (range f).mkQ) := by
  have := flat_homology_of_isLocallyConstant_finrank_fiber_homology hfg h
  have := (projective_range hfg h).1
  have := Module.FinitePresentation.quotient (Submodule.fg_range f)
  have := finitePresentation_homology hfg
  exact Module.Flat.projective_of_finitePresentation

end LinearMap
